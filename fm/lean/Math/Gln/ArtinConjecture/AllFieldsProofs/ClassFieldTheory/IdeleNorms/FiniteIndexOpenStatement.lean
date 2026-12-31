import Gln.ArtinConjecture.AllFieldsProofs.LFunctions.KatzArtinFormalism.LValueStatements
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open NumberField IsDedekindDomain Filter Topology
open scoped Classical
namespace ArtinAllFieldsProofs.Z.B

def HeadFinIndexOpen : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (w : FinitePlaceType K) (H : Subgroup (w.adicCompletion K)ˣ), H.FiniteIndex →
    IsOpen (H : Set (w.adicCompletion K)ˣ)

end ArtinAllFieldsProofs.Z.B
