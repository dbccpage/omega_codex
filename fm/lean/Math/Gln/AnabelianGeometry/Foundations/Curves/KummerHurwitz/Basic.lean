import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenericTower.Defs
import Gln.AnabelianGeometry.Foundations.Curves.KummerPlaces.SimpleExtensionFunctionField

namespace PadicSections
namespace G

open B

section
variable {F E : Type} [Field F] [Field E] [Algebra F E]

theorem isIntegral_of_pow_prime_eq_algebraMap {l : ℕ} (hl : l.Prime) {f : F} {y : E} (hy : y ^ l = algebraMap F E f) :
    IsIntegral F y := by
  refine ⟨Polynomial.X ^ l - Polynomial.C f, Polynomial.monic_X_pow_sub_C f hl.ne_zero, ?_⟩
  simp [Polynomial.eval₂_sub, hy]

theorem minpoly_eq_X_pow_sub_C_of_prime {l : ℕ} (hl : l.Prime) {f : F} (hf : ∀ b : F, b ^ l ≠ f) {y : E}
    (hy : y ^ l = algebraMap F E f) : minpoly F y = Polynomial.X ^ l - Polynomial.C f :=
  (minpoly.eq_of_irreducible_of_monic (X_pow_sub_C_irreducible_of_prime hl hf)
    (by simp [hy]) (Polynomial.monic_X_pow_sub_C f hl.ne_zero)).symm

theorem finrank_eq_prime_of_adjoin_root {l : ℕ} (hl : l.Prime) {f : F} (hf : ∀ b : F, b ^ l ≠ f) {y : E}
    (hy : y ^ l = algebraMap F E f) (hadj : IntermediateField.adjoin F {y} = ⊤) :
    FiniteDimensional F E ∧ Module.finrank F E = l := by
  have hi := isIntegral_of_pow_prime_eq_algebraMap hl hy
  have h1 := IntermediateField.adjoin.finrank hi
  rw [minpoly_eq_X_pow_sub_C_of_prime hl hf hy, Polynomial.natDegree_X_pow_sub_C] at h1
  have h2 : Module.finrank F E = l := by
    rw [← h1, hadj, IntermediateField.finrank_top']
  exact ⟨Module.finite_of_finrank_pos (by rw [h2]; exact hl.pos), h2⟩

theorem pow_ne_of_not_mem_powers {l : ℕ} (hl : 0 < l) (f : Fˣ) (hf : f ∉ twPow F l) :
    ∀ b : F, b ^ l ≠ (f : F) := by
  intro b hb
  apply hf
  have hb0 : b ≠ 0 := by
    rintro rfl
    rw [zero_pow hl.ne'] at hb; exact f.ne_zero hb.symm
  refine ⟨Units.mk0 b hb0, ?_⟩
  ext
  simp [hb]

end

end G
end PadicSections
