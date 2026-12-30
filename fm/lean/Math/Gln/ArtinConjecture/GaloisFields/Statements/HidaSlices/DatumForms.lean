import Gln.ArtinConjecture.GaloisFields.Statements.HidaSlices.FixedBaseChange
set_option autoImplicit false
open NumberField Filter Topology
open ArtinGalois.Fam (CanP Datum ContainsBadPlacesAbove WeightGroup Arith IsForm IsCuspidalBaseChange₃)
open ArtinGalois.Z (Under)
open ArtinGalois.HidaTowerFiniteness (DimPos NormFin SMOUnr)
open ArtinGalois.StrongMultiplicityOneWeights (SMOInf)
open scoped Classical
noncomputable section
namespace ArtinGalois.HidaTowerDatumForms
def DatForm : Prop := ∀ [CanP] (J : ArtinGalois.Fam.Base) (D : Datum J) (A : ArtinGalois.Fam.F0 D) (R : ArtinGalois.ZW.Reached D A), D.SatisfiesStandingConditions →
  ∀ᶠ m in ArtinSoluble.NatHyperfilter, ∃ (D' : Datum J) (L : ArtinGalois.ChainDataNoPatchingPrimes.LiesOverAwayFromR D D'), D'.K = R.F R.m m ∧ D'.r = 0 ∧ ContainsBadPlacesAbove D D' ∧ D'.SatisfiesStandingConditions ∧
    L.ν.range.FiniteIndex ∧ (∀ v' i, ArtinGalois.Fam.PlaceLiesAbove v' (D.q i m) → v' ∈ D'.S0) ∧
    (∀ S : Set ArtinSoluble.QPlace, (∀ v ∉ S, ∀ w, Under D.K v w → ¬ D.LiesAbovePlaceSet₂ (↑D.S0 ∪ D.P ∪ D.AuxiliaryPlaceSet₂ m) w) →
      ∀ v ∉ S, ∀ w, Under D'.K v w → ¬ D'.LiesAbovePlaceSet₂ (↑D'.S0 ∪ D'.P) w) ∧
    ∃ nn hnn, nn ≤ D'.nn ∧ (D'.lv nn hnn).SatisfiesStandingConditions ∧ ∀ (χ : Arith D) φ (φ' : RamanujanSelberg.G D'.K D'.N → ℂ),
      IsOfFinOrder χ.μ → IsForm m χ φ → IsCuspidalBaseChange₃ φ φ' →
      ∃ (χ' : Arith (D'.lv nn hnn)) (ψ : RamanujanSelberg.G D'.K D'.N → ℂ), IsCuspidalBaseChange₃ φ ψ ∧ (∀ g : WeightGroup D', χ'.μ g = χ.μ (L.ν g)) ∧ IsForm 0 χ' ψ
def TowHidaN : Prop := ArtinGalois.Fam.BaseChangeTowerProperties → ArtinGalois.Fam.StrongMultiplicityOneHypothesis → ∀ [CanP], ArtinGalois.IwasawaAlgebraFiniteness.IwasawaFiniteOverFiniteIndex → ArtinGalois.IntegralGeneratorsFiniteness.CoefficientExtensionFiniteSpan → ArtinGalois.ReachedDataRamification.TowImFin → SMOInf → ArtinGalois.HidaTowerFiniteness.DimPos → ArtinGalois.HidaTowerFiniteness.NormFin → ArtinGalois.HidaTowerFiniteness.SMOUnr → ArtinGalois.Fam.WeightRingProperties →
  ArtinGalois.FiniteOrderLevelPoints.TowHidaK → ArtinGalois.ZZ.TensoredComplexIsLevel → ArtinGalois.ZZ.CommensurableTensorLatticeExists → ArtinGalois.Fam.CanHyp → ArtinGalois.Fam.InterpolatingComplexExists → ArtinGalois.Fam.SpecializedCohomologyLowDegrees → ArtinGalois.Fam.CmpIn → ArtinGalois.Fam.CountIn →
  DatForm → ArtinGalois.Fam.HidaFamilyLimitTheorem → ArtinGalois.ZV.ApproximantEulerConvergence → ArtinGalois.ZV.CuspidalBaseChangeIsForm → ArtinGalois.BaseChangeFormConverse.BaseChangeConverse → ArtinGalois.FiniteOrderLevelPoints.TowHida
end ArtinGalois.HidaTowerDatumForms
