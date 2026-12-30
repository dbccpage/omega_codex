import Gln.ArtinConjecture.AllFieldsProofs.LFunctions.KatzArtinFormalism.LValueStatements
import Gln.ArtinConjecture.AllFieldsProofs.LFunctions.KatzArtinFormalism.TwistProductStatement
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open NumberField IsDedekindDomain Filter Topology
open scoped Classical
namespace ArtinAllFieldsProofs.Z.B

def HeadFrobNorm : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (K₁ : Type) [Field K₁] [NumberField K₁] [Algebra K K₁]
    (S : Set (FinitePlaceType K)) (N : Gal K₁ (above K K₁ S) →ₜ* Gal K S), IsNorm K K₁ S N →
      ∀ w, w ∉ S → ∀ Q, Over K K₁ Q w → ∀ y₁, IsUnif K₁ Q y₁ → ∀ y, IsUnif K w y →
        N (cls K₁ _ y₁) = cls K S y ^ Q.asIdeal.inertiaDeg (𝓞 K) ∧
        nrm K₁ Q = nrm K w ^ Q.asIdeal.inertiaDeg (𝓞 K)

end ArtinAllFieldsProofs.Z.B
