import Gln.ArtinConjecture.GaloisFields.TraceFormula.SplitOrbitalIntegrals.Folding
import Gln.ArtinConjecture.GaloisFields.TraceFormula.InertOrbitalIntegrals.FoldingSteps
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Filter
noncomputable section
namespace ArtinGalois.EllipticWhittakerLocal
def SplitContinuationOfGaugeBound : Prop := ∀ (F k : Type) [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k],
  WGaugeUSt → SplitZetaContinuation (F := F) (k := k)
end ArtinGalois.EllipticWhittakerLocal
