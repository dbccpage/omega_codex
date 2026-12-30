import Mathlib
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open NumberField IsDedekindDomain Filter Topology
open scoped Classical
namespace ArtinAllFieldsProofs.Z.B

def HeadTprodFiber : Prop :=
  ∀ (W V J : Type) [Finite J] (π : V → W), (∀ w, (π ⁻¹' {w}).Finite) →
    ∀ (a : V → ℂ) (b : J → W → ℂ), Summable (fun v => ‖a v‖) → (∀ j, Summable fun w => ‖b j w‖) →
      (∀ v, a v ≠ 1) → (∀ j w, b j w ≠ 1) →
      (∀ w, ∏ᶠ (v : V) (_ : π v = w), (1 - a v) = ∏ᶠ j, (1 - b j w)) →
        ∏' v, (1 - a v)⁻¹ = ∏ᶠ j, ∏' w, (1 - b j w)⁻¹

end ArtinAllFieldsProofs.Z.B
