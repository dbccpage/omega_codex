import Gln.ArtinConjecture.AllFieldsProofs.LFunctions.KatzArtinFormalism.LValueStatements
import Gln.ArtinConjecture.AllFieldsProofs.LFunctions.KatzArtinFormalism.TwistProductStatement
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open NumberField IsDedekindDomain Filter Topology
open scoped Classical
namespace ArtinAllFieldsProofs.Z.B

def HeadGammaOff0 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (w : FinitePlaceType K) (c c' : w.adicCompletion K → ℂ),
    (∀ x, x ≠ 0 → c x = c' x) → gamma w c = gamma w c'

end ArtinAllFieldsProofs.Z.B
