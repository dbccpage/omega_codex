import Gln.ArtinConjecture.GaloisFields.PadicGroups.LocalIdentity.Hypotheses
import Gln.ArtinConjecture.GaloisFields.PadicGroups.WhittakerInversion.InversionAtIdentity
set_option autoImplicit false
set_option linter.all false
open MeasureTheory Matrix Filter NumberField
open scoped ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.SplitInversionFormula
open ArtinGalois.EllipticWhittakerLocal
variable {F k : Type} [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k]
theorem tr {x : LocalCorrespondence.LF} {n : ℕ} {σ : LocalCorrespondence.Irr x n} {ψ : AddChar x.K Circle} {W : x.G n → ℂ} (h : W ∈ σ.Wh ψ) (g : x.G n) :
    (fun z => W (z * g)) ∈ σ.Wh ψ := by
  obtain ⟨Λ, a, hΛ, rfl⟩ := h
  exact ⟨Λ, σ.π g a, hΛ, funext fun z => by simp [map_mul]⟩
theorem splitWhittakerProductOfUnique' : SplitWhittakerProductOfUnique (F := F) (k := k) := by
  intro _ hSC G Q m hD hDy σ₁ σ₂ hs hdist W₁ h1 W₂ h2 g₁ g₂
  have h := at_one Q hSC hDy hs hdist (tr h1 g₁) (tr h2 g₂)
  simp only [one_mul] at h
  rw [← h, QS.SplitWhittakerOfTestFunction]
  congr 1; funext b
  congr 1
  have hd : (Q.uT b).det ≠ 0 := by
    rw [show Q.uT b = U b from rfl, U_det]; exact one_ne_zero
  obtain ⟨gu, hgu⟩ : ∃ gu : Q.x.G (m + 1), gu.val = Q.uT b := ⟨GeneralLinearGroup.mkOfDetNeZero _ hd, rfl⟩
  rw [← hgu, ← Matrix.coe_units_inv, ← Matrix.coe_units_inv, ← Units.val_mul, ← Units.val_mul]
  simp only [QS.SplitTestFunctionOfWhittaker, ← Units.val_mul, LocalCorrespondence.LocalFunctionalEquation.ev_val]
  obtain ⟨k₁, rfl⟩ := up_surj Q g₁
  rw [← hdist W₁ h1 _ (tr h2 ((Q.up k₁)⁻¹ * gu⁻¹ * g₂)) k₁]
  congr 1; funext z; group
end ArtinGaloisProofs.SplitInversionFormula
namespace ArtinGalois.EllipticWhittakerLocal
variable {F k : Type} [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k]
theorem splitWhittakerProductOfUnique_holds : SplitWhittakerProductOfUnique (F := F) (k := k) := ArtinGaloisProofs.SplitInversionFormula.splitWhittakerProductOfUnique'
end ArtinGalois.EllipticWhittakerLocal
