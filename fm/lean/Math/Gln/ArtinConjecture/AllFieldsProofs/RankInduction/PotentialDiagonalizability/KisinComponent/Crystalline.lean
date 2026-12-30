import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.PotentialDiagonalizability.KisinComponent.LocalSteps
import Gln.ArtinConjecture.AllFieldsProofs.PotentialDiagonalizability.CrystallineLocalRepresentations.Basic
noncomputable section
namespace ArtinAllFieldsProofs.PotentialDiagonalisability.KisinComponentConnection
open ArtinSoluble ArtinSoluble.L
variable {p : ℕ} [Fact p.Prime] {n : ℕ}

theorem crys (𝒦' : PField p) (k : CharactersWithLocalConditions.Fld) (P : Ideal CharactersWithLocalConditions.Zb) (j : CharactersWithLocalConditions.Qb →+* PadicAlgCl p) (hR : Realises 𝒦' k P j)
    (X : Type) (r : X → PadicHodge.LRep p n) (σ : X → AutomorphyLiftingStatement.Rep n (AutomorphyLiftingStatement.Ol p)) (Mw : PadicHodge.Γ p → Multiset ℤ)
    (hC : ∀ x, Carries j 𝒦'.fixingSubgroup (r x) (σ x))
    (hr : ∀ x, PadicHodge.Crys 𝒦'.fixingSubgroup (r x) ∧ PadicHodge.DeR 𝒦'.fixingSubgroup (r x) ∧
      ∀ γ, PadicHodge.HasHT 𝒦'.fixingSubgroup (r x) γ (Mw γ)) :
    ∃ h : LocalLiftingRing.HodgeTateWeightFamily p, ∀ x, PadicHodge.D.S k k P h (σ x) := by
  exact ArtinAllFieldsProofs.CrystallineOpenSubgroup.exists_hodgeTateType_of_crystalline_family k P j hR.ind hR.at'.1 𝒦'.fixingSubgroup hR.loc X r σ Mw hC hr

end ArtinAllFieldsProofs.PotentialDiagonalisability.KisinComponentConnection
