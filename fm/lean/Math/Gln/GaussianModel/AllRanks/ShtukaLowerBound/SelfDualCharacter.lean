import Gln.GaussianModel.AllRanks.ShtukaLowerBound.SymmetricGenerators
import Gln.GaussianModel.AllRanks.RestrictionOfScalars.Adeles

noncomputable section
namespace Grand.Lower
open 𝔸 Matrix
variable {n : ℕ} [HasField n]

def dual : linearGL n →* linearGL n := .mk' (fun g => ⟨inverseTransposeOverField g.1, inverseTransposeOverField_mem g.2⟩) fun _ _ => Subtype.ext (map_mul ..)

theorem dual_dual (g : linearGL n) : dual (dual g) = g := Subtype.ext (inverseTransposeOverField_inverseTransposeOverField _)

theorem eq_one_of_dual (χ : linearGL n →* ℝ) (p : ∀ g, 0 ≤ χ g) (self : ∀ g, χ (dual g) = χ g) (g) : χ g = 1 := by
  obtain ⟨g, rfl⟩ := (resEquiv n).surjective g
  refine eq_one_of_symmetric (χ := χ.comp (resEquiv n).toMonoidHom) (fun g h => (pow_eq_one_iff_of_nonneg (p (resEquiv n g)) two_ne_zero).1 ?_) (isStableRing_adeles _) g
  have e : resEquiv n g = dual (resEquiv n g⁻¹) := Subtype.ext (by simpa only [val_resEquiv, dual, MonoidHom.mk'_apply] using restrictScalarsGL_dual (g := g⁻¹) h.symm)
  rw [sq]; nth_rw 2 [e]; rw [self, ← map_mul, map_inv, mul_inv_cancel, map_one]

end Grand.Lower
