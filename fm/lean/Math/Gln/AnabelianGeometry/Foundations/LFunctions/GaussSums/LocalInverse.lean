import Mathlib
import Gln.AnabelianGeometry.Foundations.LFunctions.GaussSums.ExtensionOfLocal

noncomputable section

open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots

theorem apply_neg_one_mul_gaussSum_mul_gaussSum_inv {F R' : Type} [Field F] [Fintype F] [CommRing R'] [IsDomain R']
    {χ : MulChar F R'} (hχ : χ ≠ 1) {ψ : AddChar F R'} (hψ : ψ.IsPrimitive) :
    χ (-1) * (gaussSum χ ψ * gaussSum χ⁻¹ ψ) = Fintype.card F := by
  have h := gaussSum_mul_gaussSum_eq_card hχ hψ
  have e : ψ⁻¹ = ψ.mulShift ((-1 : Fˣ) : F) := by
    rw [AddChar.inv_mulShift, Units.val_neg, Units.val_one]
  rw [e, gaussSum_mulShift_eq, inv_inv, Units.val_neg, Units.val_one] at h
  rw [← h]
  ring

variable {l : ℕ} [Fact l.Prime] {ka K : Type} [Field ka] [Field K] [Algebra ka K]

theorem ofUnitHom_heckeLocalUnitChar_inv {M : Finset (B.HPlace ka K)} {ch : Ide ka K →* (PadicAlgCl l)ˣ}
    (hch : IsHecke M ch) (v : B.HPlace ka K) :
    MulChar.ofUnitHom (heckeLocalUnitChar (isHecke_inv_char hch) v) =
      (MulChar.ofUnitHom (heckeLocalUnitChar hch v))⁻¹ := by
  ext a
  rw [MulChar.inv_apply_eq_inv', MulChar.ofUnitHom_coe, MulChar.ofUnitHom_coe]
  simp [heckeLocalUnitChar]

end FunctionFieldLFunctionRoots
end G
end PadicSections
