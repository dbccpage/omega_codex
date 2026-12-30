import Mathlib
import Gln.AnabelianGeometry.Foundations.Combinatorics.BackAndForth.GradedEquivalence

namespace PadicSections
namespace G
namespace LevelMonotonicity₂

open GradedDefinability

variable {O : Type}

theorem lev_succ (Ext E0 : O → O → Prop) : ∀ r (o o' : O), Lev Ext E0 (r + 1) o o' → Lev Ext E0 r o o'
  | 0, _, _, h => h.1
  | r + 1, _, _, h => ⟨h.1, fun x hx => (h.2.1 x hx).imp fun _ hx' => ⟨hx'.1, lev_succ Ext E0 r _ _ hx'.2⟩,
      fun x hx => (h.2.2 x hx).imp fun _ hx' => ⟨hx'.1, lev_succ Ext E0 r _ _ hx'.2⟩⟩

theorem lev_mono (Ext E0 E0' : O → O → Prop) (h : ∀ o o', E0' o o' → E0 o o') :
    ∀ r (o o' : O), Lev Ext E0' r o o' → Lev Ext E0 r o o'
  | 0, _, _, h' => h _ _ h'
  | r + 1, _, _, h' => ⟨h _ _ h'.1,
      fun x hx => (h'.2.1 x hx).imp fun _ hx' => ⟨hx'.1, lev_mono Ext E0 E0' h r _ _ hx'.2⟩,
      fun x hx => (h'.2.2 x hx).imp fun _ hx' => ⟨hx'.1, lev_mono Ext E0 E0' h r _ _ hx'.2⟩⟩

theorem lev_le (Ext E0 : O → O → Prop) {r r' : ℕ} (hr : r ≤ r') (o o' : O)
    (h : Lev Ext E0 r' o o') : Lev Ext E0 r o o' := by
  induction hr with
  | refl => exact h
  | step _ ih => exact ih (lev_succ Ext E0 _ o o' h)

end LevelMonotonicity₂
end G
end PadicSections
