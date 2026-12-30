import Gln.ArtinConjecture.GaloisFields.Statements.Families.DataSlopesBreaks
set_option autoImplicit false
open DworkFamily.St ArtinGalois.Data
namespace ArtinGalois.AutomorphyLiftingGlobalData
def SlNonneg : Prop := ∀ (p : ℕ) [Fact p.Prime] (n : ℕ) (H : Subgroup (Γ p)) (W : LocalGaloisMatrixFunction p n), IsCrystallineRep H W →
  (∀ γ M, HasHodgeTateWeightMultiset H W γ M → ∀ m ∈ M, m ≤ 0) → ∀ s, Slopes H W s → ∀ x ∈ s, 0 ≤ x
def SlCount : Prop := ∀ (p : ℕ) [Fact p.Prime] (n : ℕ) (H : Subgroup (Γ p)) (W : LocalGaloisMatrixFunction p n), IsCrystallineRep H W →
  (∀ γ M, HasHodgeTateWeightMultiset H W γ M → ∀ m ∈ M, m ≤ 0) → ∀ s, Slopes H W s → s.count 0 ≤ UnrQuot H W
def CrystallineSlopeLemmaOfCount : Prop := SlNonneg → SlCount → LemmaB1_4
end ArtinGalois.AutomorphyLiftingGlobalData
