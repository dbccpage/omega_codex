import Gln.ArtinConjecture.GaloisFields.Statements.RankinSelberg.CompletedLFunction
import Gln.ArtinConjecture.GaloisFields.Statements.RankinSelberg.EntireRank
set_option autoImplicit false
open NumberField
open scoped Classical
noncomputable section
namespace ArtinGalois.EulerProductMatch
def EntMatchD : Prop := ArtinGalois.InducedDatumApproximation.TemperedAtUnramifiedPlaces → ArtinGalois.AutomorphicAnalyticInputs.Tree → ArtinGalois.LocalGlobalCompatibilityInputs.Main → ArtinGalois.AutomorphicAnalyticInputs.GrunwaldWangSoluble → ArtinGalois.AutomorphicAnalyticInputs.MuellerSpehFixedFormBound →
  ArtinGalois.AutomorphicAnalyticInputs.TensorConductorInequality → ArtinGalois.EllipticWhittakerLocal.EllipticParameterPrimeRank → ArtinGalois.TwistedNonvanishingTowers₂.SumWeakBaseChangeLemma →
  ∀ (k k' L K : DworkFamily.St.Fld) [NumberField k] [IsCMField k] [NumberField K] [NumberField L]
  (hS : ArtinGalois.FieldTowers.Setting k k' L K) (T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS) (Tw : ArtinGalois.FieldTowers.Tower2 k), ArtinGalois.FieldTowers.BaseField' k → T.d < Tw.N →
  ∀ a ε r, LocalCorrespondence.IsLocalLanglandsData a ε r → ∃ e₁ : ℕ, ∀ e ≥ e₁, ∀ t, ArtinGalois.InducedOftenGood.IsMemberWithWeakBaseChange hS Tw e t →
    ∃ (SK : RamanujanSelberg.RealIsobaricSum K) (m : ℕ) (c : Fin m → Fin SK.r) (g : Fin m → RamanujanSelberg.Form K) (η : Fin m → ArtinGalois.Par.Fam K)
      (SKp : Finset (RamanujanSelberg.Pl K)), ArtinGalois.EntirenessBoundedConductor.IsBC (hS.le1.trans hS.le2) t SK ∧
      (∀ i, ArtinGalois.Aut.Sph (SK.f (c i)).φ ∧ ArtinGalois.Aut.Sph (g i).φ ∧ (g i).n = T.B.n ∧
        ArtinGalois.AutomorphicAnalyticInputs.IsRankinSelbergFamily r (SK.f (c i)) (g i) (η i)) ∧
      ∃ Sk : Finset (RamanujanSelberg.Pl k), ∃ Φ, ArtinGalois.Par.IsGeometricFrobeniusFamily Φ ∧ ∀ u : ℂ, 1 < u.re → ∃ x : Fin m → ℂ,
        (∀ i, HasProd (fun v : RamanujanSelberg.Pl K => (((η i).fin v).WeilDeligneLFactorInv (Φ v) (1 / 2 + u))⁻¹) (x i)) ∧
        ArtinGalois.TwistedNonvanishingTowers₂.TwistedPartialEulerProduct Tw.toTower (T.Sig ∪ Sk) T.φd t u = ∏ i, (x i * ∏ v ∈ SKp, ((η i).fin v).WeilDeligneLFactorInv (Φ v) (1 / 2 + u))
def EntirenessOfEulerMatch : Prop := EntMatchD → ArtinGalois.EntirenessBoundedConductor.EntRank → ArtinGalois.InducedOftenGood.EntirenessOfTempered
def BoundednessOfEulerMatch : Prop := ArtinGalois.AutomorphicAnalyticInputs.Tree → ArtinGalois.LocalGlobalCompatibilityInputs.Main → ArtinGalois.AutomorphicAnalyticInputs.GrunwaldWangSoluble → ArtinGalois.AutomorphicAnalyticInputs.MuellerSpehFixedFormBound → ArtinGalois.AutomorphicAnalyticInputs.TensorConductorInequality →
  ArtinGalois.EllipticWhittakerLocal.EllipticParameterPrimeRank → ArtinGalois.TwistedNonvanishingTowers₂.SumWeakBaseChangeLemma → ArtinGalois.InducedDatumApproximation.TemperedAtUnramifiedPlaces → ArtinGalois.AutomorphicAnalyticInputs.RankinSelbergFinitePart → EntMatchD → ArtinGalois.InducedOftenGood.EulerProductBound
def CompletedFEOfEulerMatch : Prop := ArtinGalois.AutomorphicAnalyticInputs.Tree → ArtinGalois.LocalGlobalCompatibilityInputs.Main → ArtinGalois.AutomorphicAnalyticInputs.GrunwaldWangSoluble → ArtinGalois.AutomorphicAnalyticInputs.MuellerSpehFixedFormBound → ArtinGalois.AutomorphicAnalyticInputs.TensorConductorInequality →
  ArtinGalois.EllipticWhittakerLocal.EllipticParameterPrimeRank → ArtinGalois.TwistedNonvanishingTowers₂.SumWeakBaseChangeLemma → ArtinGalois.InducedDatumApproximation.TemperedAtUnramifiedPlaces → ArtinGalois.AutomorphicAnalyticInputs.RankinSelbergFunctionalEq → ArtinGalois.DualConjugateEpsilonShape.DualConj → ArtinGalois.DualConjugateEpsilonShape.EpsShape →
  EntMatchD → ArtinGalois.CompletedLFunctionEquation.CompletedFunctionalEquation
def OftenGoodOfEulerMatch : Prop := ArtinGalois.AutomorphicAnalyticInputs.Tree → ArtinGalois.LocalGlobalCompatibilityInputs.Main → ArtinGalois.AutomorphicAnalyticInputs.GrunwaldWangSoluble → ArtinGalois.AutomorphicAnalyticInputs.MuellerSpehFixedFormBound → ArtinGalois.AutomorphicAnalyticInputs.TensorConductorInequality →
  ArtinGalois.EllipticWhittakerLocal.EllipticParameterPrimeRank → ArtinGalois.TwistedNonvanishingTowers₂.SumWeakBaseChangeLemma → ArtinGalois.InducedDatumApproximation.TemperedAtUnramifiedPlaces → ArtinGalois.AutomorphicAnalyticInputs.RankinSelbergFinitePart → ArtinGalois.AutomorphicAnalyticInputs.RankinSelbergFunctionalEq → ArtinGalois.DualConjugateEpsilonShape.DualConj →
  ArtinGalois.DualConjugateEpsilonShape.EpsShape → EntMatchD → ArtinGalois.TwistedNonvanishingTowers₂.TowerMembersOftenGood
def OftenGoodEulerMatchAssembly : Prop := ArtinGalois.InducedOftenGood.EntirenessOfTempered → BoundednessOfEulerMatch → CompletedFEOfEulerMatch → ArtinGalois.CompletedLFunctionEquation.CodiscreteFEOfCompletedFE → OftenGoodOfEulerMatch
end ArtinGalois.EulerProductMatch
