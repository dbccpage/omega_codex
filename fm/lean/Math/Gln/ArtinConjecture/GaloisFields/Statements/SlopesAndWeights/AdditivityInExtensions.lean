import Gln.ArtinConjecture.GaloisFields.Statements.SlopesAndWeights.SlopesAndUnitCriterion
set_option autoImplicit false
open DworkFamily.St ArtinGalois.Data
noncomputable section
namespace ArtinGalois.AutomorphyLiftingGlobalData
def SlopesExt : Prop := ∀ (p k n : ℕ) [Fact p.Prime] (H : Subgroup (Γ p)) (U : LocalGaloisMatrixFunction p (k + n)) (U₁ : LocalGaloisMatrixFunction p k) (U₂ : LocalGaloisMatrixFunction p n)
  (X : GL (Fin (k + n)) (PadicAlgClosure p)), IsCrystallineRep H U →
  (∀ g ∈ H, ∃ c, (X * U g * X⁻¹).val = Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks (U₁ g).val c 0 (U₂ g).val)) →
  IsCrystallineRep H U₁ ∧ IsCrystallineRep H U₂ ∧ (∀ s₁ s₂, Slopes H U₁ s₁ → Slopes H U₂ s₂ → Slopes H U (s₁ + s₂)) ∧
    ∀ γ M₁ M₂, HasHodgeTateWeightMultiset H U₁ γ M₁ → HasHodgeTateWeightMultiset H U₂ γ M₂ → HasHodgeTateWeightMultiset H U γ (M₁ + M₂)
def SlopesAdditiveOfSlopesUnique : Prop := SlopesUniq → PotCrystallineHasWeilDeligne → SlopesExt
def CoinvariantsFreeOfSlopesAdditive : Prop := LemmaB1_4 → SlopesUniq → PotCrystallineHasWeilDeligne → SlopesExt → ArtinianInertiaCoinvariantsFree
end ArtinGalois.AutomorphyLiftingGlobalData
