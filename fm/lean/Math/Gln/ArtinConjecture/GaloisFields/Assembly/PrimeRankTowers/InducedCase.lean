import Gln.ArtinConjecture.GaloisFields.LFunctions.TwistedNonvanishing.Statements
import Gln.ArtinConjecture.GaloisFields.Statements.InducedDatum.HankelTransform
import Gln.ArtinConjecture.GaloisFields.Statements.InducedDatum.Approximation
set_option autoImplicit false
open NumberField
noncomputable section
namespace ArtinGalois.InducedPrimeRankCase
open DworkFamily.St ArtinGalois.FieldTowers
def TwistEx : Prop := ∀ (k k' L K : Fld) [NumberField k] [IsCMField k] [NumberField K] [NumberField L]
  (hS : Setting k k' L K) (B : RamanujanSelberg.Form K), ArtinGalois.Aut.Sph B.φ → ∃ T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS, T.B = B
def InducedEstimateOfTower : Prop := ArtinGalois.PW.PrimeRankTowerEstimates → (ArtinGalois.PW.PrimeRankTowerEstimates → ArtinGalois.PW.Export) → ArtinGalois.HankelTransformContinuation.PairContinuationOfOftenGood → ArtinGalois.PW.Bridge102 → TwistEx →
  ArtinGalois.InducedDatumApproximation.InducedContinuationUnderHyp
end ArtinGalois.InducedPrimeRankCase
