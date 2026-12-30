import Gln.AnabelianGeometry.Foundations.Valuations.FrobeniusPlaces.FiniteFieldEndomorphisms
import Gln.AnabelianGeometry.Foundations.Valuations.FrobeniusExistence.AlgebraicClosure

noncomputable section

namespace PadicSections
namespace G
namespace FrobeniusIteration

open HE

variable {K : Type} [Field K]

theorem small_map (u : ValuationSubring (Cl K)) (ph : GK K) (hst : ∀ a, ph a ∈ u ↔ a ∈ u)
    {z : Cl K} (hz : u.valuation z < 1) : u.valuation (ph z) < 1 := by
  rw [valuation_lt_one_iff_eq_zero_or_inv_not_mem₇] at hz ⊢
  rcases hz with h | h
  · left; rw [h, map_zero]
  · right; rw [← map_inv₀, hst]; exact h

theorem fr_iter (u : ValuationSubring (Cl K)) (ph : GK K) (q : ℕ) (hst : ∀ a, ph a ∈ u ↔ a ∈ u)
    (hf : ∀ a ∈ u, u.valuation (ph a - a ^ q) < 1) :
    ∀ m : ℕ, ∀ a ∈ u, u.valuation ((ph ^ m) a - a ^ (q ^ m)) < 1 := by
  intro m
  induction m with
  | zero => intro a _; simp
  | succ m ih =>
    intro a ha
    have e : (ph ^ (m + 1)) a - a ^ (q ^ (m + 1)) =
        ph ((ph ^ m) a - a ^ (q ^ m)) + (ph (a ^ (q ^ m)) - (a ^ (q ^ m)) ^ q) := by
      rw [show (a ^ q ^ m) ^ q = a ^ q ^ (m + 1) by rw [← pow_mul, ← pow_succ], map_sub,
        show ph ^ (m + 1) = ph * ph ^ m from pow_succ' ph m, AlgEquiv.mul_apply]
      ring
    rw [e]
    exact Valuation.map_add_lt _ (small_map u ph hst (ih a ha)) (hf _ (u.pow_mem ha _))

theorem pow_iter {R : Type} [Monoid R] {x : R} {q : ℕ} (h : x ^ q = x) : ∀ m, x ^ (q ^ m) = x := by
  intro m
  induction m with
  | zero => simp
  | succ m ih => rw [pow_succ, pow_mul, ih, h]

end FrobeniusIteration
end G
end PadicSections
