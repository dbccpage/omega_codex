import Mathlib
import Gln.AnabelianGeometry.Foundations.Ordinarity.OrdinaryCover.OneOrbitStatement

universe u

namespace PadicSections
namespace O
open PadicSections.B

variable (q : ℕ)

def OrdinaryCoverSingleForm : Prop :=
  ∀ (k F : Type u) [Field k] [IsAlgClosed k] [CharP k q] [Field F] [Algebra k F],
    q.Prime → (∀ x : k, ∃ n : ℕ, 0 < n ∧ x ^ (q ^ n) = x) → IsFunField k F →
    ∀ g : ℤ, IsGenus k F g → 5 ≤ g → 2 * g + 1 < (q : ℤ) →
    ∀ (τ : ConstantPreservingAut₃ k F) (p : ℕ), p.Prime → Odd p →
      (∀ c : k, τ.σ (algebraMap k F c) = algebraMap k F c) → (∀ x : F, (τ.σ : F → F)^[p] x = x) →
      (∃ x : F, τ.σ x ≠ x) → (∀ V : HPlace k F, HPlace.push τ V ≠ V) →
    ∃ (N : ℕ) (M : HDiv k F) (f : F), 1 < N ∧ N.Coprime (2 * q) ∧ M.deg = 0 ∧ f ≠ 0 ∧
      IsDivOf k F f (N • M) ∧ (∀ n : ℕ, 0 < n → n < N → n • M ∉ Prin k F) ∧
      CartierInjectiveOnOrbit (k := k) q M ∧
      (∀ ι : ConstantPreservingAut₃ k F, (∀ c : k, ι.σ (algebraMap k F c) = algebraMap k F c) →
        (∀ x : F, ι.σ (ι.σ x) = x) → (∃ x : F, ι.σ x ≠ x) → ¬ ∃ h : F, ι.σ f = f * h ^ N) ∧
      (∀ κ : ℕ, 1 ≤ κ → κ ≤ 3 → ∀ β : ConstantPreservingAut₃ k F,
        (∀ c : k, β.σ (algebraMap k F c) = algebraMap k F (c ^ (q ^ κ))) →
        ¬ ∃ h : F, β.σ f = f ^ (q ^ κ) * h ^ N)

end O
end PadicSections
