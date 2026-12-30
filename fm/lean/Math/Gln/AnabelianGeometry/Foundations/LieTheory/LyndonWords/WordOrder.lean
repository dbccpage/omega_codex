import Gln.AnabelianGeometry.Foundations.LieTheory.LyndonWords.IntermediateStatementsKey

namespace PadicSections
namespace G

namespace LyndonPrefixOrder

variable {X : Type} [LinearOrder X]

theorem pre_le {a b : List X} (h : a <+: b) : a ≤ b := le_of_not_gt (List.IsPrefix.le h)

theorem app_lt : ∀ {a b : List X}, a < b → ¬ a <+: b → ∀ x y : List X, a ++ x < b ++ y
  | [], b, _, hp, _, _ => absurd (List.nil_prefix) hp
  | _ :: _, [], h, _, _, _ => absurd h (List.not_lt_nil _)
  | c :: a, d :: b, h, hp, x, y => by
    rcases List.cons_lt_cons_iff.mp h with h1 | ⟨rfl, h2⟩
    · exact List.cons_lt_cons_iff.mpr (Or.inl h1)
    · refine List.cons_lt_cons_iff.mpr (Or.inr ⟨rfl, app_lt h2 ?_ x y⟩)
      intro hq; exact hp (List.prefix_cons_inj c |>.mpr hq)

theorem lt_of_len {a b : List X} (h : a < b) (hl : b.length < a.length) (x y : List X) :
    a ++ x < b ++ y :=
  app_lt h (fun hp => absurd hp.length_le (by omega)) x y

theorem ne_nil {w : List X} (h : LyndonWordBrackets.IsLyndon w) : w ≠ [] := h.1

theorem app_lt_right {l m : List X} (hm : LyndonWordBrackets.IsLyndon m) (hl : l ≠ []) (h : l < m) :
    l ++ m < m := by
  by_cases hp : l <+: m
  · obtain ⟨m', rfl⟩ := hp
    have hm' : m' ≠ [] := by rintro rfl; simp at h
    have hlen : 0 < l.length := List.length_pos_iff.mpr hl
    have h2 := hm.2 l.length hlen (by simp; exact List.length_pos_iff.mpr hm')
    simp only [List.drop_left] at h2
    exact List.append_left_lt h2
  · simpa using app_lt h hp m []

end LyndonPrefixOrder

end G
end PadicSections
