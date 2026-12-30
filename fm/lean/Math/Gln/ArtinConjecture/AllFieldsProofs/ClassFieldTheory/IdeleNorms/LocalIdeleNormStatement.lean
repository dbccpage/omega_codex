import Gln.ArtinConjecture.AllFieldsProofs.LFunctions.KatzArtinFormalism.LValueStatements
import Gln.ArtinConjecture.AllFieldsProofs.LFunctions.KatzArtinFormalism.TwistProductStatement
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open NumberField IsDedekindDomain Filter Topology
open scoped Classical
namespace ArtinAllFieldsProofs.Z.B

def HeadNormLocal : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (K₁ : Type) [Field K₁] [NumberField K₁] [Algebra K K₁] (S : Set (FinitePlaceType K)) (N : Gal K₁ (above K K₁ S) →ₜ* Gal K S),
    IsNorm K K₁ S N → ∀ Q w, Over K K₁ Q w → ∀ (y₁ : (FiniteAdeles₆ K₁)ˣ) (y : (FiniteAdeles₆ K)ˣ), (∀ Q', Q' ≠ Q → y₁.val Q' = 1) →
      y.val w = locNorm K K₁ Q w (y₁.val Q) → (∀ w', w' ≠ w → y.val w' = 1) → N (cls K₁ _ y₁) = cls K S y

end ArtinAllFieldsProofs.Z.B
