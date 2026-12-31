import Gln.ArtinConjecture.AllFields.EveryField.Automorphy.DomainFamiliesDefs
import Gln.Functoriality.SmallRank.PadicHodgeTheory.AdmissibleRepresentations.Defs
import Gln.ArtinConjecture.AllFieldsProofs.CrystallineLifting.TameRamificationKilling.Averaging
noncomputable section
namespace ArtinAllFieldsProofs.TameResiduallyTrivialRestriction
open ArtinAllFields.EF.EveryFieldAutomorphy ArtinSoluble ArtinSoluble.L

variable {p : ℕ} [Fact p.Prime]

theorem tame_kill (𝒦₁ : PField p) (h1 : Plain 𝒦₁) (B : ℕ) :
    ∃ 𝒦₂ : PField p, IsGaloisTower₂ 𝒦₁ 𝒦₂ ∧ Plain 𝒦₂ ∧
      ∀ (Q : Type) [Group Q] [Finite Q], Nat.card Q ≤ B → ∀ f : 𝒦₁.fixingSubgroup →* Q,
        IsOpen (f.ker : Set 𝒦₁.fixingSubgroup) → ∀ s : 𝒦₁.fixingSubgroup, s.1 ∈ 𝒦₂.fixingSubgroup →
          ∃ k : ℕ, f s ^ p ^ k = 1 :=
  ArtinAllFieldsProofs.TameRamificationKillingField.tame_kill' 𝒦₁ h1 B

end ArtinAllFieldsProofs.TameResiduallyTrivialRestriction
