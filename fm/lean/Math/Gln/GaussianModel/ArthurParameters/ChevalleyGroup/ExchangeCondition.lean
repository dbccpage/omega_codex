import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Algebra.Group.Action.Basic
import Mathlib.Data.List.Induction
import Mathlib.Data.Nat.Init
import Mathlib.Tactic.Common

namespace ArthurParameters.Cartan
variable {S W X : Type} [Group W] [MulAction W X] {Pos : X → Prop} {r : S → X} {s : S → W}
  (h : ∀ i a, Pos a → a ≠ r i → Pos (s i • a))
include h

theorem exchange {a : X} (p : Pos a) {l : List S} (q : ¬Pos ((l.map s).prod • a)) :
    ∃ l₁ j l₂, l = l₁ ++ j :: l₂ ∧ (l₂.map s).prod • a = r j := by
  induction l with
  | nil => simp [p] at q
  | cons j l ih =>
    by_cases e : Pos ((l.map s).prod • a)
    · exact ⟨[], j, l, rfl, by_contra fun ne => q (by simpa [mul_smul] using h j _ e ne)⟩
    · obtain ⟨l₁, k, l₂, rfl, f⟩ := ih e
      exact ⟨j :: l₁, k, l₂, rfl, f⟩

theorem word_induction (p : ∀ i, Pos (r i)) {P : List S → Prop} (nil : P [])
    (up : ∀ l i, Pos ((l.map s).prod • r i) → P l → P (l ++ [i]))
    (down : ∀ l₁ j l₂ i, (l₂.map s).prod • r i = r j → P (l₁ ++ l₂) → P (l₁ ++ j :: l₂ ++ [i])) (l) : P l := by
  induction e : l.length using Nat.strongRecOn generalizing l with | _ k ih
  cases l using List.reverseRecOn with
  | nil => exact nil
  | append_singleton l i =>
    by_cases q : Pos ((l.map s).prod • r i)
    · exact up l i q (ih _ (by simp [← e]) _ rfl)
    · obtain ⟨l₁, j, l₂, rfl, f⟩ := exchange h (p i) q
      exact down _ _ _ _ f (ih _ (by simp [← e]; omega) _ rfl)

end ArthurParameters.Cartan
