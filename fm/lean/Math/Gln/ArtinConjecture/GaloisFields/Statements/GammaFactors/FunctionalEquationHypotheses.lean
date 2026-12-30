import Gln.ArtinConjecture.GaloisFields.Statements.ThetaSystems.EllipticParameterShape
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField
noncomputable section
open scoped Classical
namespace ArtinGalois.AutomorphicHeckeAnalysis.Tf
open ArtinGalois.AsaiFamilyMasses DworkFamily.St ArtinGalois.FieldTowers

def FunctionalEquationPremises : Prop := ArtinGalois.AutomorphicAnalyticInputs.Tree ∧ ArtinGalois.LocalGlobalCompatibilityInputs.CompTw ∧ SatakeBoundAndDual ∧ ArtinGalois.AutomorphicAnalyticInputs.TensorConductorInequality ∧ ArtinGalois.AutomorphicAnalyticInputs.CondDeep ∧ ArtinGalois.EllipticPrimeRank.E1 ∧
  ArtinGalois.EllipticWhittakerLocal.EllipticParameterPrimeRank ∧ ArtinGalois.DeligneLocalConstants.Loc ∧ WeilDeligneDictionary.Conductors ∧ ArtinGalois.PW.MemShape ∧ ArtinGalois.BaseChangeIntermediate.NearPar ∧ ArtinGalois.LocalGlobalCompatibilityInputs.One ∧
  ArtinGalois.BaseChangeLemmaOfInputs.FamCount ∧ ArtinGalois.BaseChangeLemmaOfInputs.SpanLoc ∧
  ArtinGalois.BaseChangeLemmaOfInputs.EllPar ∧ ArtinGalois.BaseChangeLemmaOfInputs.IrreducibleTensorLFactor ∧ ArtinGalois.BaseChangeLemmaOfInputs.SphericalCuspFormTranslate ∧ ArtinGalois.BaseChangeLemmaOfInputs.IsArtinConductorExponent

section dat
variable {k : Fld} [NumberField k] [IsCMField k] {k' L K : Fld} [NumberField K] [NumberField L] {hS : Setting k k' L K}
def Dat (T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS) (Tw : Tower2 k) (π : (ArtinGalois.PW.base T).Form) (i : ArtinGalois.PW.Fam Tw)
    (τ : ArtinGalois.PW.Mem Tw i) (a : LocalCorrespondence.ArtinMapFamily) (ε : LocalCorrespondence.EpsilonFactorFunction) (r : LocalCorrespondence.Rec) (f g : RamanujanSelberg.Form k) (η : ArtinGalois.Par.Fam k) : Prop :=
  LocalCorrespondence.IsLocalLanglandsData a ε r ∧ Tw.Member i.1 τ.1 f ∧ ArtinGalois.Aut.Sph g.φ ∧ ArtinGalois.Pair.EqAtAlmostAllPlaces (ArtinGalois.Pair.cuspFormDatum g) (star (ArtinGalois.Pair.cuspFormDatum π.out.1)) ∧
    ArtinGalois.AutomorphicAnalyticInputs.IsRankinSelbergFamily r f g η
end dat

def Match : Prop := FunctionalEquationPremises → ForallTwistData fun k _ _ _ _ _ _ _ _ T gc => ∀ (Tw : Tower2 k) n π, Tw.N = 2 * n + 1 →
  (ArtinGalois.PW.base T).rank π < Tw.N → ∀ i τ, ∃ (a : LocalCorrespondence.ArtinMapFamily) (ε : LocalCorrespondence.EpsilonFactorFunction) (r : LocalCorrespondence.Rec) (f g : RamanujanSelberg.Form k) (η : ArtinGalois.Par.Fam k),
    Dat T Tw π i τ a ε r f g η ∧ (∀ t, ¬ ArtinGalois.AutomorphicAnalyticInputs.Tw f g t) ∧ ∀ Φ : (∀ v : RamanujanSelberg.Pl k, (LocalCorrespondence.lf v).W), ArtinGalois.Par.IsGeometricFrobeniusFamily Φ →
      ∀ u : ℂ, 1 / 2 < u.re → HasProd (fun v => ((η.fin v).WeilDeligneLFactorInv (Φ v) (1 / 2 + u))⁻¹) (PartialRankinSelbergEulerProduct T Tw n gc i τ π u)

def MatchD : Prop := FunctionalEquationPremises → ForallTwistData fun k _ _ _ _ _ _ _ _ T gc => ∀ (Tw : Tower2 k) n π, Tw.N = 2 * n + 1 →
  (ArtinGalois.PW.base T).rank π < Tw.N → ∀ i τ (a : LocalCorrespondence.ArtinMapFamily) (ε : LocalCorrespondence.EpsilonFactorFunction) (r : LocalCorrespondence.Rec) (f g : RamanujanSelberg.Form k) (η : ArtinGalois.Par.Fam k),
    Dat T Tw π i τ a ε r f g η → ∀ (Φ : ∀ v : RamanujanSelberg.Pl k, (LocalCorrespondence.lf v).W) (φ' : ArtinGalois.Par.Fam k), ArtinGalois.Par.IsGeometricFrobeniusFamily Φ →
      ArtinGalois.Par.Dual η φ' → ∀ u : ℂ, 1 / 2 < u.re →
        HasProd (fun v => ((φ'.fin v).WeilDeligneLFactorInv (Φ v) (1 / 2 + u))⁻¹) (PartialRankinSelbergEulerProduct T Tw n gc i τ (ArtinGalois.PW.conjugateDualForm π) u)

def EpsFam : Prop := FunctionalEquationPremises → ForallTwistData fun k _ _ _ _ _ _ _ _ T gc => ∀ (Tw : Tower2 k) n π, Tw.N = 2 * n + 1 →
  (ArtinGalois.PW.base T).rank π < Tw.N → ∀ i τ (a : LocalCorrespondence.ArtinMapFamily) (ε : LocalCorrespondence.EpsilonFactorFunction) (r : LocalCorrespondence.Rec) (f g : RamanujanSelberg.Form k) (η : ArtinGalois.Par.Fam k),
    Dat T Tw π i τ a ε r f g η → ∀ (D : ∀ v : RamanujanSelberg.Pl k, LocalCorrespondence.Ms (LocalCorrespondence.lf v)) (Φ : ∀ v : RamanujanSelberg.Pl k, (LocalCorrespondence.lf v).W),
      ArtinGalois.Par.StdPsi D → ArtinGalois.Par.IsGeometricFrobeniusFamily Φ → ∀ u : ℂ, eps Tw i π u = ∏ᶠ v, (η.fin v).eps ε (Φ v) (D v).ψ (1 / 2 + u)

def GamId : Prop := FunctionalEquationPremises → ForallTwistData fun k _ _ _ _ _ _ _ _ T gc => ∀ (Tw : Tower2 k) n π, Tw.N = 2 * n + 1 →
  (ArtinGalois.PW.base T).rank π < Tw.N → ∀ i τ (a : LocalCorrespondence.ArtinMapFamily) (ε : LocalCorrespondence.EpsilonFactorFunction) (r : LocalCorrespondence.Rec) (f g : RamanujanSelberg.Form k) (η : ArtinGalois.Par.Fam k),
    Dat T Tw π i τ a ε r f g η → ∀ φ' : ArtinGalois.Par.Fam k, ArtinGalois.Par.Dual η φ' → ∀ u : ℂ,
      gam Tw π u * ArtinGalois.Par.invLFactorInfinite φ' (1 / 2 - u) = ArtinGalois.Par.epsilonInfinite η * ArtinGalois.Par.invLFactorInfinite η (1 / 2 + u)

def GamHol : Prop := FunctionalEquationPremises → ForallTwistData fun k _ _ _ _ _ _ _ _ T gc => ∀ (Tw : Tower2 k) n π, Tw.N = 2 * n + 1 →
  (ArtinGalois.PW.base T).rank π < Tw.N → ∃ δ : ℝ, 0 < δ ∧ DifferentiableOn ℂ (gam Tw π) {u : ℂ | u.re < δ}
def XMatch : Prop := Match

def XMatchD : Prop := Match → MatchD
def XEpsFam : Prop := EpsFam
def XGamId : Prop := GamId
def XGamHol : Prop := ArtinGalois.AsaiFamilyMasses.UniformEpsilonGammaBound → GamHol
def J : Prop := MatchD → EpsFam → GamId → GamHol → ArtinGalois.BaseChangeLemmaOfInputs.TowerFunEqOfEllipticParameter
end ArtinGalois.AutomorphicHeckeAnalysis.Tf
