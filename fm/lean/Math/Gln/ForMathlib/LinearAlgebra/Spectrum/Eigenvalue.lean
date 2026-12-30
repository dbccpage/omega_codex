import Gln.ForMathlib.LinearAlgebra.MatrixPolynomial
import Gln.ForMathlib.LinearAlgebra.Rank.Basic

namespace Matrix

open Polynomial

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem exists_aeval_X_pow_mul_eq_zero (M : Matrix ι ι ℤ) {B : ℕ} (pos : 0 < B)
    (small : ∀ b ∈ spectrum ℂ (M.map ((↑) : ℤ → ℂ)), ‖b‖ ≤ B) :
    ∃ N ∈ Set.Icc 1 ((2 * B) ^ Fintype.card ι), ∃ (k : ℕ) (f : ℤ[X]),
      f.coeff 0 = N ∧ aeval M (X ^ k * f) = 0 := by
  obtain ⟨k, f, not_dvd, factor⟩ : ∃ (k : ℕ) (f : ℤ[X]), ¬ X ∣ f ∧ M.charpoly = X ^ k * f :=
    WfDvdMonoid.max_power_factor M.charpoly_monic.ne_zero irreducible_X
  set c := f.coeff 0
  set d := Fintype.card ι
  have roots : ∀ b ∈ (M.charpoly.map (Int.castRingHom ℂ)).roots, ‖b‖ ≤ B := fun b hb ↦
    small b (mem_spectrum_of_isRoot_charpoly (isRoot_of_mem_roots (by rwa [← charpoly_map] at hb)))
  have c_le := calc (c.natAbs : ℝ)
    _ = ‖(M.charpoly.map (Int.castRingHom ℂ)).coeff k‖ := by simp [factor, coeff_X_pow_mul', c]
    _ ≤ B ^ (d - k) * d.choose k := by
        simpa using coeff_le_of_roots_le k M.charpoly_monic (IsAlgClosed.splits _) roots
    _ ≤ B ^ d * (2 ^ d : ℕ) := by
        gcongr
        exacts [mod_cast pos, d.sub_le k, d.choose_le_two_pow k]
    _ = ((2 * B) ^ d : ℕ) := by simp [mul_pow, mul_comm]
  refine ⟨c.natAbs, ⟨Int.natAbs_pos.2 (mt X_dvd_iff.2 not_dvd), Nat.cast_le.1 c_le⟩, k, c.sign • f,
    c.sign_mul_self_eq_natAbs, ?_⟩
  rw [mul_smul_comm, ← factor, map_smul, aeval_self_charpoly, smul_zero]

end Matrix
