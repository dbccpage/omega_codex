import Gln.ArtinConjecture.GaloisFields.Statements.RankinSelberg.BoundednessTempered
import Gln.ArtinConjecture.GaloisFields.Statements.RankinSelberg.EulerProductTempered
import Gln.ArtinConjecture.GaloisFields.Statements.RankinSelberg.FunctionalEquation
import Gln.ArtinConjecture.GaloisFields.Statements.InducedDatum.Approximation
set_option autoImplicit false
open NumberField
noncomputable section
namespace ArtinGalois.DualConjugateEpsilonShape
open ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par
open LocalCorrespondence (lf WD)
def DualConj : Prop := AllL fun _ _ r => AllF fun F _ _ => ∀ (f g : RamanujanSelberg.Form F) (η η' : Fam F), Sph f.φ → Sph g.φ →
  ArtinGalois.AutomorphicAnalyticInputs.IsRankinSelbergFamily r f g η → Dual η η' →
    (∀ v Φ s, (η'.fin v).WeilDeligneLFactorInv Φ (starRingEnd ℂ s) = starRingEnd ℂ ((η.fin v).WeilDeligneLFactorInv Φ s)) ∧
    ∀ s, invLFactorInfinite η' (starRingEnd ℂ s) = starRingEnd ℂ (invLFactorInfinite η s)
def EpsShape : Prop := AllL fun _ ε _ => ∀ (x : LocalCorrespondence.LF) (D : LocalCorrespondence.Ms x) (n : ℕ) (V : WD x n) Φ (c : ℤ),
  LocalCorrespondence.LF.deg Φ = -1 → (∀ m : ℤ, (∀ y : x.K, ‖y‖ ≤ (x.q : ℝ) ^ m → D.ψ y = 1) ↔ m ≤ c) →
  ∃ b : ℂ, ∀ s, V.eps ε Φ D.ψ s = b * (x.q : ℂ) ^ (-((((ArtinGalois.AutomorphicAnalyticInputs.weilDeligneArtinConductor ε V : ℤ) + n * c : ℤ) : ℂ) * s))
def CodiscreteFEOfEpsilonShape : Prop := ArtinGalois.AutomorphicAnalyticInputs.Tree → ArtinGalois.LocalGlobalCompatibilityInputs.Main → ArtinGalois.AutomorphicAnalyticInputs.GrunwaldWangSoluble → ArtinGalois.AutomorphicAnalyticInputs.MuellerSpehFixedFormBound → ArtinGalois.AutomorphicAnalyticInputs.TensorConductorInequality →
  ArtinGalois.EllipticWhittakerLocal.EllipticParameterPrimeRank → ArtinGalois.TwistedNonvanishingTowers₂.SumWeakBaseChangeLemma → ArtinGalois.InducedDatumApproximation.TemperedAtUnramifiedPlaces → ArtinGalois.AutomorphicAnalyticInputs.RankinSelbergFunctionalEq → DualConj → EpsShape → ArtinGalois.InducedOftenGood.EntMatchT → ArtinGalois.CodiscreteFunctionalEquation.FEc
def FunctionalEquationOfEpsilonShape : Prop := ArtinGalois.AutomorphicAnalyticInputs.Tree → ArtinGalois.LocalGlobalCompatibilityInputs.Main → ArtinGalois.AutomorphicAnalyticInputs.GrunwaldWangSoluble → ArtinGalois.AutomorphicAnalyticInputs.MuellerSpehFixedFormBound → ArtinGalois.AutomorphicAnalyticInputs.TensorConductorInequality →
  ArtinGalois.EllipticWhittakerLocal.EllipticParameterPrimeRank → ArtinGalois.TwistedNonvanishingTowers₂.SumWeakBaseChangeLemma → ArtinGalois.InducedDatumApproximation.TemperedAtUnramifiedPlaces → ArtinGalois.AutomorphicAnalyticInputs.RankinSelbergFunctionalEq → DualConj → EpsShape → ArtinGalois.InducedOftenGood.EntMatchT → ArtinGalois.InducedOftenGood.RankinSelbergCompletedFunctionalEq
def FEOfCodiscreteFEEpsilonShape : Prop := CodiscreteFEOfEpsilonShape → FunctionalEquationOfEpsilonShape
def OftenGoodOfEpsilonShape : Prop := ArtinGalois.AutomorphicAnalyticInputs.Tree → ArtinGalois.LocalGlobalCompatibilityInputs.Main → ArtinGalois.AutomorphicAnalyticInputs.GrunwaldWangSoluble → ArtinGalois.AutomorphicAnalyticInputs.MuellerSpehFixedFormBound → ArtinGalois.AutomorphicAnalyticInputs.TensorConductorInequality →
  ArtinGalois.EllipticWhittakerLocal.EllipticParameterPrimeRank → ArtinGalois.TwistedNonvanishingTowers₂.SumWeakBaseChangeLemma → ArtinGalois.InducedDatumApproximation.TemperedAtUnramifiedPlaces → ArtinGalois.AutomorphicAnalyticInputs.RankinSelbergFinitePart → ArtinGalois.AutomorphicAnalyticInputs.RankinSelbergFunctionalEq → DualConj → EpsShape →
  ArtinGalois.InducedOftenGood.EntMatchT → ArtinGalois.TwistedNonvanishingTowers₂.TowerMembersOftenGood
def OftenGoodEpsilonShapeAssembly : Prop := ArtinGalois.InducedOftenGood.EntirenessOfTempered → ArtinGalois.InducedOftenGood.BoundednessOfTemperedMatch → FunctionalEquationOfEpsilonShape → OftenGoodOfEpsilonShape
end ArtinGalois.DualConjugateEpsilonShape
