import Mathlib
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open NumberField IsDedekindDomain Filter Topology
open scoped Classical
namespace ArtinAllFieldsProofs.Z.B

def HeadPlaceSum : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (σ : ℝ), 1 < σ →
    Summable fun w : HeightOneSpectrum (𝓞 K) => ((Ideal.absNorm w.asIdeal : ℕ) : ℝ) ^ (-σ)

end ArtinAllFieldsProofs.Z.B
