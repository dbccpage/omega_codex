import Gln.ArtinConjecture.AllFieldsProofs.LFunctions.KatzArtinFormalism.LValueStatements
import Gln.ArtinConjecture.AllFieldsProofs.LFunctions.KatzArtinFormalism.TwistProductStatement
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open NumberField IsDedekindDomain Filter Topology
open scoped Classical
namespace ArtinAllFieldsProofs.Z.B

def HeadFrobSpec : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [NumberField K] (S : Set (FinitePlaceType K)) (w : FinitePlaceType K), w ∉ S →
    (∃ y, IsUnif K w y) ∧ ∀ (χ : Gal K S →* ℂ_[p]ˣ) y, IsUnif K w y → frob S χ w = (χ (cls K S y) : ℂ_[p])

end ArtinAllFieldsProofs.Z.B
