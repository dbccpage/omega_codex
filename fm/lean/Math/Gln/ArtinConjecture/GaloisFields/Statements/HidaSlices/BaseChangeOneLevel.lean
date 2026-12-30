import Gln.ArtinConjecture.GaloisFields.Statements.HidaSlices.CoefficientRingFinite
set_option autoImplicit false
open NumberField Filter Topology
open ArtinGalois.Fam (CanP Datum ContainsBadPlacesAbove WeightGroup Arith IsForm IsCuspidalBaseChange₃)
open ArtinGalois.HidaTowerFiniteness (DimPos NormFin SMOUnr)
open ArtinGalois.StrongMultiplicityOneWeights (SMOInf)
namespace ArtinGalois.BaseChangeAtOneLevel
def BaseChangeFormAtOneLevel : Prop := ∀ (B : ArtinGalois.Fam.Base) (D D' : Datum B) (L : ArtinGalois.ChainDataNoPatchingPrimes.LiesOverAwayFromR D D') (m : ℕ), D'.r = 0 →
  (∀ v' i, ArtinGalois.Fam.PlaceLiesAbove v' (D.q i m) → v' ∈ D'.S0) → ContainsBadPlacesAbove D D' → D.SatisfiesStandingConditions → D'.SatisfiesStandingConditions →
  ∃ nn hnn, nn ≤ D'.nn ∧ (D'.lv nn hnn).SatisfiesStandingConditions ∧ ∀ (χ : Arith D) φ (φ' : RamanujanSelberg.G D'.K D'.N → ℂ),
    IsOfFinOrder χ.μ → IsForm m χ φ → IsCuspidalBaseChange₃ φ φ' →
    ∃ (χ' : Arith (D'.lv nn hnn)) (ψ : RamanujanSelberg.G D'.K D'.N → ℂ), IsCuspidalBaseChange₃ φ ψ ∧ (∀ g : WeightGroup D', χ'.μ g = χ.μ (L.ν g)) ∧ IsForm 0 χ' ψ
def TowHidaN : Prop := ∀ [CanP], ArtinGalois.IwasawaAlgebraFiniteness.IwasawaFiniteOverFiniteIndex → ArtinGalois.IntegralGeneratorsFiniteness.CoefficientExtensionFiniteSpan → ArtinGalois.ReachedDataRamification.TowImFin → SMOInf → ArtinGalois.ReachedDataRamification.DatReach → ArtinGalois.HidaTowerFiniteness.DimPos → ArtinGalois.HidaTowerFiniteness.NormFin → ArtinGalois.HidaTowerFiniteness.SMOUnr → ArtinGalois.Fam.WeightRingProperties →
  ArtinGalois.FiniteOrderLevelPoints.TowHidaK → ArtinGalois.ZZ.TensoredComplexIsLevel → ArtinGalois.ZZ.CommensurableTensorLatticeExists → ArtinGalois.Fam.CanHyp → ArtinGalois.Fam.InterpolatingComplexExists → ArtinGalois.Fam.SpecializedCohomologyLowDegrees → ArtinGalois.Fam.CmpIn → ArtinGalois.Fam.CountIn →
  BaseChangeFormAtOneLevel → ArtinGalois.Fam.HidaFamilyLimitTheorem → ArtinGalois.ZV.ApproximantEulerConvergence → ArtinGalois.ZV.CuspidalBaseChangeIsForm → ArtinGalois.BaseChangeFormConverse.BaseChangeConverse → ArtinGalois.FiniteOrderLevelPoints.TowHida
end ArtinGalois.BaseChangeAtOneLevel
