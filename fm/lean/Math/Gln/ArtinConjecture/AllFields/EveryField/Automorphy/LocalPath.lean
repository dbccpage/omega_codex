import Gln.ArtinConjecture.AllFields.EveryField.Automorphy.PotentialDiagonalisabilityDefs
import Gln.ArtinConjecture.AllFields.EveryField.Automorphy.LocalPathDefs
import Gln.ArtinConjecture.AllFieldsProofs.DeformationComponents.WeightChoice.PathConclusion
noncomputable section
namespace ArtinAllFields.EF.EveryFieldAutomorphy
open ArtinSoluble ArtinSoluble.L
variable {p : ℕ} [Fact p.Prime] (C : Const p)

theorem path (pd : ∀ w, PlainPotentiallyDiagonalisable C w) : ∃ w, 2 * (p ^ 2 - 1) ∣ w ∧ ∀ 𝒦₁ V, KPlain 𝒦₁ → Unbroken C w 𝒦₁ V →
    IsLiftQ (fun s : 𝒦₁.fixingSubgroup => (V s).val) →
    ∃ 𝒦₂, IsGaloisTower₂ 𝒦₁ 𝒦₂ ∧ Plain 𝒦₂ ∧ ∀ 𝒦 ≥ 𝒦₂, ∀ [FiniteDimensional ℚ_[p] 𝒦], Reaches C 𝒦 w fun s => (V s).val :=
  ArtinAllFieldsProofs.CrystallinePath.join C pd

end ArtinAllFields.EF.EveryFieldAutomorphy
