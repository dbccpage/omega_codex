import Gln.ArtinConjecture.AllFieldsProofs.LFunctions.KatzArtinFormalism.LValueStatements
import Gln.ArtinConjecture.AllFieldsProofs.LFunctions.KatzArtinFormalism.TwistProductStatement
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open NumberField IsDedekindDomain Filter Topology
open scoped Classical
namespace ArtinAllFieldsProofs.Z.B

def HeadFrobOrder : Prop :=
  InputRec → ∀ (K : Type) [Field K] [NumberField K] (K₁ : Type) [Field K₁] [NumberField K₁] [Algebra K K₁],
    IsAbelianGalois K K₁ → IsTotallyComplex K → ∀ S : Set (FinitePlaceType K), S.Finite → Unram K K₁ S →
    ∀ N : Gal K₁ (above K K₁ S) →ₜ* Gal K S, IsNorm K K₁ S N →
      ∀ w, w ∉ S → ∀ y, IsUnif K w y → ∀ Q, Over K K₁ Q w →
        orderOf (QuotientGroup.mk (s := N.toMonoidHom.range) (cls K S y)) = Q.asIdeal.inertiaDeg (𝓞 K) ∧
        Nat.card {Q' : FinitePlaceType K₁ // Over K K₁ Q' w} * Q.asIdeal.inertiaDeg (𝓞 K) = Module.finrank K K₁

end ArtinAllFieldsProofs.Z.B
