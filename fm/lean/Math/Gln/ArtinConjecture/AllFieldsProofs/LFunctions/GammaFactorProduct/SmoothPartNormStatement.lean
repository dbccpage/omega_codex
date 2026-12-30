import Gln.ArtinConjecture.AllFieldsProofs.LFunctions.KatzArtinFormalism.LValueStatements
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open NumberField IsDedekindDomain Filter Topology
open scoped Classical
namespace ArtinAllFieldsProofs.Z.B

def SmoothPartNormComp : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (ι : ℂ →+* ℂ_[p]) (K : Type) [Field K] [NumberField K] (K₁ : Type) [Field K₁]
    [NumberField K₁] [Algebra K K₁] (S : Set (FinitePlaceType K)) (N : Gal K₁ (above K K₁ S) →ₜ* Gal K S), IsNorm K K₁ S N →
      ∀ (χ : Gal K S →* ℂ_[p]ˣ) (k : (K →+* ℂ) → ℤ) (Q : FinitePlaceType K₁) (w : FinitePlaceType K), Over K K₁ Q w →
        ∀ x : Q.adicCompletion K₁, x ≠ 0 →
          smoothCharacterAt ι (above K K₁ S) (χ.comp N.toMonoidHom) (fun τ => k (τ.comp (algebraMap K K₁))) Q x =
            smoothCharacterAt ι S χ k w (locNorm K K₁ Q w x)

end ArtinAllFieldsProofs.Z.B
