import Gln.AutomorphicForms.GeneralLinear.Background.SphericalAtRealPlace
import Gln.AutomorphicForms.GeneralLinear.WeakTransferTowers.Defs
import Gln.AutomorphicForms.GeneralLinear.Background.NearlyEquivalentForms
import Gln.AutomorphicForms.GeneralLinear.RecurrencesAndSeparation.PlacesInTowers

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg
open scoped Classical ComplexConjugate
noncomputable section
namespace GeneralLinearForms.EisensteinSums
open GeneralLinearForms.SatakeSystemBackground
def CompositumGaloisClosureExists : Prop := ∀ (k L E : Type) [Field k] [NumberField k] [Field L] [NumberField L] [Field E] [NumberField E] [Algebra k L] [Algebra k E] [IsGalois ℚ L], ∃ (M : Type) (_ : Field M) (_ : NumberField M) (_ : Algebra L M) (_ : Algebra E M), IsGalois ℚ M ∧
  (algebraMap E M).comp (algebraMap k E) = (algebraMap L M).comp (algebraMap k L) ∧ (∀ g : Gal(M/L), (∀ (j : E →+* M) x, g (j x) = j x) → g = 1) ∧ (IsTotallyReal L → IsTotallyReal E → IsTotallyReal M)
end GeneralLinearForms.EisensteinSums
