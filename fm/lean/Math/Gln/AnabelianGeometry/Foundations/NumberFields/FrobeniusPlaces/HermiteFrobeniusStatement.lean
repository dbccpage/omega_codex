import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenusZeroFiniteness.Defs
import Gln.AnabelianGeometry.Foundations.FinitenessOfRationalPoints.LimitSections.UnramifiedLimit

noncomputable section

namespace PadicSections
namespace G

def HermiteFrobeniusOpenSubgroup : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (S : Set (ValuationSubring K)), S.Finite →
  ∀ W : Subgroup (HE.GK K), IsOpen (W : Set (HE.GK K)) →
  ∃ I : Set W,
    (∀ σ ∈ I, ∃ u : ValuationSubring (HE.Cl K), u ≠ ⊤ ∧ HE.below u ∉ S ∧
      HE.InertAt (σ : HE.GK K) u) ∧
    (∀ B : ℕ, ∃ W0 : Subgroup W, W0.Normal ∧ IsOpen (W0 : Set W) ∧ I ⊆ W0 ∧
      ∀ W' : Subgroup W, IsOpen (W' : Set W) → W'.index ≤ B → I ⊆ W' → W0 ≤ W') ∧
    (∀ W' U : Subgroup W, U.Normal → IsOpen (U : Set W) → U ≤ W' → ∀ g ∈ W',
      ∃ σ ∈ W', (∃ (p : ℕ) (u : ValuationSubring (HE.Cl K)), p.Prime ∧ u ≠ ⊤ ∧ HE.below u ∉ S ∧
        HE.Fr p (σ : HE.GK K) u 1) ∧
      ∃ τ ∈ W', ∃ n : ℤ, g⁻¹ * (τ * σ ^ n * τ⁻¹) ∈ U)

end G
end PadicSections
