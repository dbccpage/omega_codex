import Gln.ArtinConjecture.GaloisFields.Assembly.PrimeRankTowers.BaseField
import Gln.ArtinConjecture.GaloisFields.Statements.InducedDatum.HankelTransform
import Gln.ArtinConjecture.GaloisFields.Statements.InducedDatum.Approximation
set_option autoImplicit false
open NumberField
noncomputable section
namespace ArtinGalois.PW
open DworkFamily.St ArtinGalois.FieldTowers

def Bridge102 : Prop := ∀ (k k' L K : Fld) [NumberField k] [IsCMField k] [NumberField K] [NumberField L]
  (hS : Setting k k' L K) (T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS), BaseField k → ArtinGalois.HankelTransformContinuation.HasPairContinuations (base T) →
    letI := ArtinGalois.alg (hS.le1.trans hS.le2); ArtinGalois.InducedDatumApproximation.InducedPairContinuation k T.B
end ArtinGalois.PW
