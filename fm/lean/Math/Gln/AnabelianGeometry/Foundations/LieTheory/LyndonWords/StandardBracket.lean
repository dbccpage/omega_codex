import Gln.AnabelianGeometry.Foundations.LieTheory.LyndonWords.WordOrder
import Gln.AnabelianGeometry.Foundations.LieTheory.LyndonWords.StandardRightFactor

namespace PadicSections
namespace G

namespace LyndonStandardFactorisation

variable {X : Type} [LinearOrder X]

theorem isLyndon_append_of_lt {l m : List X} (hl : LyndonWordBrackets.IsLyndon l) (hm : LyndonWordBrackets.IsLyndon m) (h : l < m) :
    LyndonWordBrackets.IsLyndon (l ++ m) := by
  have hF3 := LyndonPrefixOrder.app_lt_right hm hl.1 h
  refine ⟨by simp [hl.1], ?_⟩
  intro k hk hkl
  simp only [List.length_append] at hkl
  rcases lt_trichotomy k l.length with h1 | h1 | h1
  · rw [List.drop_append_of_le_length (by omega)]
    exact LyndonPrefixOrder.lt_of_len (hl.2 k hk h1) (by simp; omega) m m
  · subst h1; simpa using hF3
  · obtain ⟨j, rfl⟩ : ∃ j, k = l.length + j := ⟨k - l.length, by omega⟩
    rw [show List.drop (l.length + j) (l ++ m) = List.drop j m by simp]
    exact lt_trans hF3 (hm.2 j (by omega) (by omega))

theorem split_app {l m : List X} (hl : LyndonWordBrackets.IsLyndon l) (hm : LyndonWordBrackets.IsLyndon m)
    (hc : l.length = 1 ∨ m ≤ l.drop (LyndonWordBrackets.split l)) : LyndonWordBrackets.split (l ++ m) = l.length := by
  have hl0 : 0 < l.length := List.length_pos_iff.mpr hl.1
  have hm0 : 0 < m.length := List.length_pos_iff.mpr hm.1
  have hlen : 2 ≤ (l ++ m).length := by simp; omega
  classical
  rw [LyndonMinimalSplit.split_eq _ hlen, Nat.find_eq_iff]
  refine ⟨⟨hl0, by simp; omega, by simpa using hm⟩, ?_⟩
  rintro n hn ⟨hn0, -, hly⟩
  have hl2 : 2 ≤ l.length := by omega
  have hv : m ≤ l.drop (LyndonWordBrackets.split l) := by
    rcases hc with hc | hc
    · omega
    · exact hc
  have h1 : m ≤ l.drop n := le_trans hv (LyndonMinimalSplit.split_min l hl2 n hn0 hn)
  have h2 : m ≤ l.drop n ++ m := le_trans h1 (LyndonPrefixOrder.pre_le (List.prefix_append _ _))
  rw [List.drop_append_of_le_length (by omega)] at hly
  have h3 := hly.2 (l.drop n).length (by simp; omega) (by simp; omega)
  rw [List.drop_left] at h3
  exact absurd h2 (not_le.mpr h3)

variable {L : Type} [LieRing L] (f : X → L)

theorem fuel : ∀ (n k : ℕ) (w : List X), w.length ≤ n → w.length ≤ k →
    LyndonWordBrackets.standardBracketAux f n w = LyndonWordBrackets.standardBracketAux f k w
  | 0, 0, _, _, _ => rfl
  | 0, _ + 1, w, h, _ => by
    cases w with
    | nil => rfl
    | cons _ _ => simp at h
  | _ + 1, 0, w, _, h => by
    cases w with
    | nil => rfl
    | cons _ _ => simp at h
  | n + 1, k + 1, [], _, _ => rfl
  | n + 1, k + 1, [_], _, _ => rfl
  | n + 1, k + 1, a :: b :: t, h1, h2 => by
    have hw : 2 ≤ (a :: b :: t).length := by simp
    obtain ⟨s1, s2⟩ := LyndonMinimalSplit.split_bounds _ hw
    simp only [LyndonWordBrackets.standardBracketAux]
    simp only [List.length_cons] at h1 h2 s2
    congr 1
    · exact fuel n k _ (by simp; omega) (by simp; omega)
    · exact fuel n k _ (by simp; omega) (by simp; omega)

theorem std_two (w : List X) (hw : 2 ≤ w.length) :
    LyndonWordBrackets.std f w = ⁅LyndonWordBrackets.std f (w.take (LyndonWordBrackets.split w)), LyndonWordBrackets.std f (w.drop (LyndonWordBrackets.split w))⁆ := by
  obtain ⟨s1, s2⟩ := LyndonMinimalSplit.split_bounds w hw
  match w, hw, s2 with
  | a :: b :: t, _, s2 =>
    simp only [List.length_cons] at s2
    show LyndonWordBrackets.standardBracketAux f (t.length + 1 + 1) _ = _
    simp only [LyndonWordBrackets.standardBracketAux]
    congr 1
    · exact fuel f _ _ _ (by simp; omega) le_rfl
    · exact fuel f _ _ _ (by simp; omega) le_rfl

theorem std_one (x : X) : LyndonWordBrackets.std f [x] = f x := rfl

end LyndonStandardFactorisation

end G
end PadicSections
