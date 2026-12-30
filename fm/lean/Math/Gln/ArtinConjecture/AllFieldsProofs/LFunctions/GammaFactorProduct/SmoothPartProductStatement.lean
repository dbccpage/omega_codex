import Gln.ArtinConjecture.AllFieldsProofs.LFunctions.KatzArtinFormalism.LValueStatements
import Gln.ArtinConjecture.AllFieldsProofs.LFunctions.KatzArtinFormalism.TwistProductStatement
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open NumberField IsDedekindDomain Filter Topology
open scoped Classical
namespace ArtinAllFieldsProofs.Z.B

def SmoothPartMul : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (ι : ℂ →+* ℂ_[p]) (E : Type) [Field E] [NumberField E] (ιE : E →+* ℂ), Std ι E ιE →
    ∀ (K : Type) [Field K] [NumberField K] [Algebra E K] (S : Set (FinitePlaceType K)), IsLevel ι E ιE K S →
      ∀ (χ : Gal K S →* ℂ_[p]ˣ) k, Cont χ → IsCrit ι E ιE χ k →
        ∀ α : Gal K S →* ℂ_[p]ˣ, (∃ n : ℕ, 0 < n ∧ ∀ g, α g ^ n = 1) → ∀ (w : FinitePlaceType K) (x : w.adicCompletion K), x ≠ 0 →
          smoothCharacterAt ι S (χ * α) k w x = smoothCharacterAt ι S χ k w x * smoothCharacterAt ι S α (fun _ => 0) w x

end ArtinAllFieldsProofs.Z.B
