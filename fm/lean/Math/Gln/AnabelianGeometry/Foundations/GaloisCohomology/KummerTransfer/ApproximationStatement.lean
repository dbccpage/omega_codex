import Mathlib
import Gln.AnabelianGeometry.Foundations.ProfiniteGroups.ClosedRelations.FieldStatements

namespace PadicSections
namespace G

def FixedFieldApproximation : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (N : Subgroup (HE.RatFuncZModGaloisGroup p)), IsOpenNormalSubgroup N →
  ∀ W : ValuationSubring (HE.RatFuncZModClosure p), (∃ x : HE.RatFuncZModGaloisGroup p, x ≠ 1 ∧ HE.InertAt x W) →
    (∀ c : HE.RatFuncZModGaloisGroup p, HE.CKeeps c W → c ∈ N) →
    ∃ r₁ : ℕ, ∀ r : ℕ, r.Prime → r₁ < r →
    ∀ N₁ : Subgroup (HE.RatFuncZModGaloisGroup p), IsOpenNormalSubgroup N₁ → N₁ ≤ N → N₁.relIndex N < r →
      (∀ σ ∈ N₁, ∀ z : HE.RatFuncZModClosure p, z ^ r = 1 → σ z = z) →
      ∃ c₀ f : HE.RatFuncZModClosure p, c₀ ∈ HE.kSet (K := RatFunc (ZMod p)) p ∧ c₀ ≠ 0 ∧
        (∀ (β : HE.RatFuncZModClosure p) (k : ℕ), β ^ r = c₀ → β ^ (p ^ k) = β → r ∣ k) ∧
        (∀ σ ∈ N₁, σ f = f) ∧ W.valuation (f - c₀) < 1 ∧
        ∀ h : HE.RatFuncZModGaloisGroup p, (∀ n ∈ N₁, ∀ s : HE.RatFuncZModGaloisGroup p, HE.CKeeps s W → h ≠ n * s) →
          (HE.act h W).valuation (f - 1) < 1

end G
end PadicSections
