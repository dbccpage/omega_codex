import Gln.ArtinConjecture.AllFieldsProofs.DeformationComponents.WeightChoice.Statements
import Gln.ArtinConjecture.AllFieldsProofs.CrystallineLifting.LocalGaloisRestriction.HodgeTateRestriction
import Gln.ArtinConjecture.AllFieldsProofs.CrystallineLifting.LocalGaloisRestriction.FrobeniusElements
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.ResiduallyTrivialTowers
open ArtinAllFields.EF ArtinAllFields.EF.EveryFieldAutomorphy ArtinSoluble ArtinSoluble.L ArtinAllFields.Gal
variable {p : ℕ} [Fact p.Prime]

theorem exists_hasDeg (K : PField p) [FiniteDimensional ℚ_[p] K] :
    ∃ f, 0 < f ∧ ∃ s ∈ K.fixingSubgroup, HasDeg s f :=
  ArtinAllFieldsProofs.LocalFrobeniusElements.exists_hasDeg K

theorem hasHodgeTate_restrict_open_subgroup {n : ℕ} {H H' : Subgroup (PadicHodge.Γ p)} {ρ : PadicHodge.LRep p n} {γ : PadicHodge.Γ p} {M : Multiset ℤ}
    (hc : PadicHodge.Crys H ρ) (h : PadicHodge.HasHT H ρ γ M) (le : H' ≤ H) (ho : IsOpen (H' : Set (PadicHodge.Γ p))) :
    PadicHodge.HasHT H' ρ γ M :=
  ArtinAllFieldsProofs.LocalFrobeniusElements.hasHodgeTate_restrict_of_crys hc h le ho

theorem resDeg_quadraticField_of_inert (C : Const p) : resDeg (ArtinAllFieldsProofs.CrystallinePath.UnramifiedQuadraticBase C) = 2 :=
  ArtinAllFieldsProofs.LocalFrobeniusElements.resDeg_quadraticField C

end ArtinAllFieldsProofs.ResiduallyTrivialTowers
