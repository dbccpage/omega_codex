import Gln.ArtinConjecture.AllFieldsProofs.LFunctions.KatzArtinFormalism.LValueStatements
import Gln.ArtinConjecture.AllFieldsProofs.LFunctions.KatzArtinFormalism.TwistProductStatement
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open NumberField IsDedekindDomain Filter Topology
open scoped Classical
namespace ArtinAllFieldsProofs.Z.B

def HeadFrobBound : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (ι : ℂ →+* ℂ_[p]) (E : Type) [Field E] [NumberField E] (ιE : E →+* ℂ), Std ι E ιE →
    ∀ (K : Type) [Field K] [NumberField K] [Algebra E K] (S : Set (FinitePlaceType K)), IsLevel ι E ιE K S →
      ∀ (χ : Gal K S →* ℂ_[p]ˣ) k, Cont χ → IsCrit ι E ιE χ k →
        ∃ M : ℝ, ∀ w : FinitePlaceType K, w ∉ S → frob S χ w ∈ Set.range ι ∧ ‖inv ι (frob S χ w)‖ ≤ (nrm K w : ℝ) ^ M

end ArtinAllFieldsProofs.Z.B
