import Mathlib
import Gln.AnabelianGeometry.Foundations.TraceFormula.CurveTraceFormula.FiniteZeros

noncomputable section

namespace PadicSections
namespace G
namespace FrobeniusIterates

open B PlaceZerosFinite

variable {k L E : Type} [Field k] [Field L] [Algebra k L] [Field E] [Algebra L E]

theorem iter_sub (ph : E ≃+* E) (m : ℕ) (a b : E) : ph^[m] (a - b) = ph^[m] a - ph^[m] b := by
  induction m with
  | zero => rfl
  | succ m ih => simp only [Function.iterate_succ_apply', ih, map_sub]

theorem iter_inv (ph : E ≃+* E) (m : ℕ) (a : E) : ph^[m] a⁻¹ = (ph^[m] a)⁻¹ := by
  induction m with
  | zero => rfl
  | succ m ih => simp only [Function.iterate_succ_apply', ih, map_inv₀]

theorem iter_fix (ph : E ≃+* E) (x : ValuationSubring L)
    (hL : ∀ a : L, ∃ b : L, ph (algebraMap L E a) = algebraMap L E b)
    (hx : ∀ a b : L, ph (algebraMap L E a) = algebraMap L E b → (a ∈ x ↔ b ∈ x)) :
    ∀ (m : ℕ) (a b : L), ph^[m] (algebraMap L E a) = algebraMap L E b → (a ∈ x ↔ b ∈ x) := by
  intro m
  induction m with
  | zero =>
    intro a b h
    have : a = b := (algebraMap L E).injective h
    rw [this]
  | succ m ih =>
    intro a b h
    obtain ⟨a', ha'⟩ := hL a
    rw [Function.iterate_succ_apply, ha'] at h
    exact (hx a a' ha').trans (ih a' b h)

theorem iter_const (ph : E ≃+* E) (Q : ℕ)
    (hc : ∀ c : k, ph (algebraMap L E (algebraMap k L c)) = algebraMap L E (algebraMap k L c) ^ Q) :
    ∀ (m : ℕ) (c : k), ph^[m] (algebraMap L E (algebraMap k L c)) =
      algebraMap L E (algebraMap k L (c ^ (Q ^ m))) := by
  intro m
  induction m with
  | zero => intro c; simp
  | succ m ih =>
    intro c
    rw [Function.iterate_succ_apply', ih, hc, ← map_pow, ← map_pow, ← pow_mul, pow_succ]

theorem iter_period (ph : E ≃+* E) (y : E) (hy : {z | ∃ m : ℕ, ph^[m] y = z}.Finite) :
    ∃ n : ℕ, 1 ≤ n ∧ ph^[n] y = y := by
  have hni : ¬ Function.Injective (fun m : ℕ => ph^[m] y) := fun hinj =>
    Set.infinite_range_of_injective hinj (hy.subset (by rintro _ ⟨m, rfl⟩; exact ⟨m, rfl⟩))
  rw [Function.not_injective_iff] at hni
  obtain ⟨a, b, hab, hne⟩ := hni
  have key : ∀ a b : ℕ, a < b → ph^[a] y = ph^[b] y → ∃ n : ℕ, 1 ≤ n ∧ ph^[n] y = y := by
    intro a b hlt h
    refine ⟨b - a, by omega, ?_⟩
    have e : b = a + (b - a) := by omega
    rw [e, Function.iterate_add_apply] at h
    exact ((ph.injective.iterate a) h).symm
  rcases Nat.lt_or_gt_of_ne hne with h | h
  · exact key a b h hab
  · exact key b a h hab.symm

end FrobeniusIterates
end G
end PadicSections
