import Mathlib.FieldTheory.KummerExtension

/-! # Part A: the reducible direction

If `4 ∣ n` and `a = -4 * b ^ 4`, then `X ^ n - C a` is not irreducible.
-/

open Polynomial

namespace Capelli

variable {K : Type*} [Field K]

-- Step 1: the factorisation of `X ^ (4m) + 4 b ^ 4`.
theorem X_pow_four_mul_add_factor (m : ℕ) (b : K) :
    X ^ (4 * m) + C (4 * b ^ 4) =
      (X ^ (2 * m) + C (2 * b) * X ^ m + C (2 * b ^ 2)) *
      (X ^ (2 * m) - C (2 * b) * X ^ m + C (2 * b ^ 2)) := by
  have h4 : (X : K[X]) ^ (4 * m) = (X ^ m) ^ 4 := by rw [← pow_mul, mul_comm]
  have h2 : (X : K[X]) ^ (2 * m) = (X ^ m) ^ 2 := by rw [← pow_mul, mul_comm]
  rw [h4, h2]
  simp only [map_mul, map_pow, map_ofNat]
  ring

-- Step 2: the first factor has degree `2m`.
theorem natDegree_factor_add {m : ℕ} (hm : 0 < m) (b : K) :
    (X ^ (2 * m) + C (2 * b) * X ^ m + C (2 * b ^ 2)).natDegree = 2 * m := by
  have hlt : (C (2 * b) * X ^ m : K[X]).natDegree < (X ^ (2 * m) : K[X]).natDegree := by
    rw [natDegree_X_pow]
    exact lt_of_le_of_lt (natDegree_C_mul_X_pow_le _ _) (by omega)
  rw [natDegree_add_C, natDegree_add_eq_left_of_natDegree_lt hlt, natDegree_X_pow]

-- Step 2: the second factor has degree `2m`.
theorem natDegree_factor_sub {m : ℕ} (hm : 0 < m) (b : K) :
    (X ^ (2 * m) - C (2 * b) * X ^ m + C (2 * b ^ 2)).natDegree = 2 * m := by
  have hlt : (C (2 * b) * X ^ m : K[X]).natDegree < (X ^ (2 * m) : K[X]).natDegree := by
    rw [natDegree_X_pow]
    exact lt_of_le_of_lt (natDegree_C_mul_X_pow_le _ _) (by omega)
  rw [natDegree_add_C, natDegree_sub_eq_left_of_natDegree_lt hlt, natDegree_X_pow]

/- Step 3: the reducible direction.
theorem not_irreducible_X_pow_sub_C_neg_four {n : ℕ} (hn : 4 ∣ n) (hn0 : n ≠ 0) (b : K) :
    ¬ Irreducible (X ^ n - C (-4 * b ^ 4)) := by
  obtain ⟨m, rfl⟩ := hn
  have hm : 0 < m := by omega
  have heq : (X ^ (4 * m) - C (-4 * b ^ 4) : K[X]) =
      (X ^ (2 * m) + C (2 * b) * X ^ m + C (2 * b ^ 2)) *
      (X ^ (2 * m) - C (2 * b) * X ^ m + C (2 * b ^ 2)) := by
    rw [← X_pow_four_mul_add_factor m b]
    simp only [map_neg, map_mul, map_pow, map_ofNat]
    ring
  rw [heq]
  intro hirr
  rcases hirr.isUnit_or_isUnit rfl with h | h
  · have h0 := natDegree_eq_zero_of_isUnit h
    rw [natDegree_factor_add hm] at h0
    omega
  · have h0 := natDegree_eq_zero_of_isUnit h
    rw [natDegree_factor_sub hm] at h0
    omega

end Capelli
