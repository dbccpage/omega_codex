import Gln.ArtinConjecture.GaloisFields.Statements.GammaFactors.FunctionalEquationHypotheses
import Gln.ArtinConjecture.GaloisFields.Statements.ThetaSystems.ConjugateFormPolarization
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField
noncomputable section
open scoped Classical
namespace ArtinGalois.AutomorphicHeckeAnalysis.Tf
open ArtinGalois.AsaiFamilyMasses DworkFamily.St ArtinGalois.FieldTowers

def GamId2 : Prop := FunctionalEquationPremises → ForallTwistData fun k _ _ _ _ _ _ _ _ T gc => ∀ (Tw : Tower2 k) n π, Tw.N = 2 * n + 1 →
  (ArtinGalois.PW.base T).rank π < Tw.N → ∀ i τ (a : LocalCorrespondence.ArtinMapFamily) (ε : LocalCorrespondence.EpsilonFactorFunction) (r : LocalCorrespondence.Rec) (f g : RamanujanSelberg.Form k) (η : ArtinGalois.Par.Fam k),
    Dat T Tw π i τ a ε r f g η → ∀ φ' : ArtinGalois.Par.Fam k, ArtinGalois.Par.Dual η φ' → ∀ u : ℂ,
      ArtinGalois.Par.invLFactorInfinite φ' (1 / 2 - u) ≠ 0 → gam Tw π u * ArtinGalois.Par.invLFactorInfinite φ' (1 / 2 - u) = ArtinGalois.Par.epsilonInfinite η * ArtinGalois.Par.invLFactorInfinite η (1 / 2 + u)

def XGamId2 : Prop := GamId2
def J2 : Prop := ArtinGalois.PW.A4true → ArtinGalois.PW.PlAx → MatchD → EpsFam → GamId2 → GamHol → ArtinGalois.BaseChangeLemmaOfInputs.TowerFunEqOfEllipticParameter
def XMatch2 : Prop := ArtinGalois.PW.A4true → ArtinGalois.PW.PlAx → Match
def XMatchD2 : Prop := ArtinGalois.PW.A4true → ArtinGalois.PW.PlAx → ArtinGalois.BaseChangeLemmaOfInputs.ConjForm → ArtinGalois.BaseChangeLemmaOfInputs.ConjStd → Match → MatchD
end ArtinGalois.AutomorphicHeckeAnalysis.Tf
