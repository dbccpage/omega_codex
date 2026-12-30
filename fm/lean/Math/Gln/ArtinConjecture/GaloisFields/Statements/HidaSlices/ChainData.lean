import Gln.ArtinConjecture.GaloisFields.Statements.HidaSlices.IwasawaFiniteness
set_option autoImplicit false
open NumberField Filter Topology
open ArtinGalois.Fam (CanP Datum ContainsBadPlacesAbove WeightGroup Arith IsForm IsCuspidalBaseChange₃ Toral)
open DworkFamily.St (Gal)
open ArtinGalois.Z (Under)
open scoped Classical
noncomputable section
namespace ArtinGalois.ChainDataNoPatchingPrimes
variable {J : ArtinGalois.Fam.Base}
structure LiesOverAwayFromR (D D' : Datum J) where
  hF : D.F ≤ D'.F
  reach : ArtinGalois.Fam.Reach D.K D'.K
  hP : ∀ v', v' ∈ D'.P ↔ ∃ v ∈ D.P, ArtinGalois.Fam.PlaceLiesAbove v' v
  ν : WeightGroup D' →* WeightGroup D
  cont : Continuous ν
def DatReach : Prop := ∀ [CanP] (J : ArtinGalois.Fam.Base) (D : Datum J) (A : ArtinGalois.Fam.F0 D) (R : ArtinGalois.ZW.Reached D A), D.SatisfiesStandingConditions →
  ∀ᶠ m in ArtinSoluble.NatHyperfilter, ∃ (D' : Datum J) (L : LiesOverAwayFromR D D'), D'.K = R.F R.m m ∧ D'.r = 0 ∧ ContainsBadPlacesAbove D D' ∧ D'.SatisfiesStandingConditions ∧ L.ν.range.FiniteIndex ∧
    (∀ v' i, ArtinGalois.Fam.PlaceLiesAbove v' (D.q i m) → v' ∈ D'.S0)
def BaseChangeFormOfDatum : Prop := ∀ (B : ArtinGalois.Fam.Base) (D D' : Datum B) (L : LiesOverAwayFromR D D'), ContainsBadPlacesAbove D D' → D.SatisfiesStandingConditions → D'.SatisfiesStandingConditions →
  ∃ nn hnn, nn ≤ D'.nn ∧ (D'.lv nn hnn).SatisfiesStandingConditions ∧ ∀ᶠ n in ArtinGalois.Fam.NatHyperfilter₂ ⊔ pure 0, ∀ (χ : Arith D) φ (φ' : RamanujanSelberg.G D'.K D'.N → ℂ),
    IsOfFinOrder χ.μ → IsForm n χ φ → IsCuspidalBaseChange₃ φ φ' →
    ∃ (χ' : Arith (D'.lv nn hnn)) (ψ : RamanujanSelberg.G D'.K D'.N → ℂ), IsCuspidalBaseChange₃ φ ψ ∧ (∀ g : WeightGroup D', χ'.μ g = χ.μ (L.ν g)) ∧ IsForm n χ' ψ
end ArtinGalois.ChainDataNoPatchingPrimes
