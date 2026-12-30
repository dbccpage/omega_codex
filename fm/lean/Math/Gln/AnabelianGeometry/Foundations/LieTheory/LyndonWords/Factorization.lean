import Gln.AnabelianGeometry.Foundations.LieTheory.LyndonWords.IntermediateStatementsKey

namespace PadicSections
namespace G

variable {X : Type} [LinearOrder X]

theorem LyndonLexOrder.lt_append (s a : List X) (ha : a ≠ []) : s < s ++ a := by
  induction s with
  | nil =>
    obtain ⟨x, t, rfl⟩ := List.exists_cons_of_ne_nil ha
    exact List.nil_lt_cons x t
  | cons b s ih =>
    show b :: s < b :: (s ++ a)
    exact List.cons_lt_cons_iff.2 (Or.inr ⟨rfl, ih⟩)

theorem LyndonLexOrder.lt_of_append_lt (s a b : List X) (h : s ++ a < s ++ b) : a < b := by
  induction s with
  | nil => simpa using h
  | cons c s ih =>
    have h' : c :: (s ++ a) < c :: (s ++ b) := h
    rcases List.cons_lt_cons_iff.1 h' with h1 | ⟨_, h2⟩
    · exact absurd h1 (lt_irrefl c)
    · exact ih h2

theorem LyndonLexOrder.lt_of_not_prefix : ∀ (u s z z' : List X), ¬ u <+: s → ¬ s <+: u →
    u ++ z < s ++ z' → u < s
  | [], s, _, _, h1, _, _ => absurd (List.nil_prefix) h1
  | _ :: _, [], _, _, _, h2, _ => absurd (List.nil_prefix) h2
  | a :: u, b :: s, z, z', h1, h2, h =>
    by
      have h' : a :: (u ++ z) < b :: (s ++ z') := h
      rcases List.cons_lt_cons_iff.1 h' with h3 | ⟨rfl, h4⟩
      · exact List.cons_lt_cons_iff.2 (Or.inl h3)
      · refine List.cons_lt_cons_iff.2 (Or.inr ⟨rfl, ?_⟩)
        refine LyndonLexOrder.lt_of_not_prefix u s z z' ?_ ?_ h4
        · intro hp; exact h1 (List.cons_prefix_cons.2 ⟨rfl, hp⟩)
        · intro hp; exact h2 (List.cons_prefix_cons.2 ⟨rfl, hp⟩)

theorem LyndonLexOrder.single (w : List X) (h : w.length = 1) : LyndonWordBrackets.IsLyndon w := by
  refine ⟨?_, fun k hk hk' => by omega⟩
  intro e; subst e; simp at h

theorem LyndonWordBrackets.fact : LyndonWordBrackets.FactSt := by
  intro X _ w hw hn
  classical
  set n := w.length with hndef
  have hex : ∃ k, 0 < k ∧ k < w.length ∧ LyndonWordBrackets.IsLyndon (w.drop k) :=
    ⟨n - 1, by omega, by omega, LyndonLexOrder.single _ (by simp; omega)⟩
  have hsplit : LyndonWordBrackets.split w = Nat.find hex := by
    unfold LyndonWordBrackets.split; rw [dif_pos hex]
  obtain ⟨hk0, hkn, hv⟩ := Nat.find_spec hex
  rw [hsplit]
  set k := Nat.find hex with hkdef
  obtain ⟨j0, hj0, hmin⟩ := Finset.exists_min_image (Finset.Ioo 0 n) (fun j => w.drop j)
    ⟨n - 1, by simp; omega⟩
  simp only [Finset.mem_Ioo] at hj0
  have hmin' : ∀ j, 0 < j → j < n → w.drop j0 ≤ w.drop j := fun j a b =>
    hmin j (by simp; omega)
  have hj0L : LyndonWordBrackets.IsLyndon (w.drop j0) := by
    refine ⟨?_, fun i hi hi' => ?_⟩
    · intro e; have := congrArg List.length e; simp at this; omega
    · simp only [List.length_drop] at hi'
      rw [List.drop_drop]
      refine lt_of_le_of_ne (hmin' _ (by omega) (by omega)) ?_
      intro e; have := congrArg List.length e; simp at this; omega
  have hkj : k ≤ j0 := Nat.find_min' hex ⟨hj0.1, hj0.2, hj0L⟩
  have hkeq : k = j0 := by
    by_contra hne
    have hlt : k < j0 := lt_of_le_of_ne hkj hne
    have h1 : w.drop k < (w.drop k).drop (j0 - k) :=
      hv.2 _ (by omega) (by simp; omega)
    rw [List.drop_drop, show k + (j0 - k) = j0 by omega] at h1
    exact absurd (hmin' k hk0 hkn) (not_le.2 h1)
  subst hkeq
  have hvmin : ∀ j, 0 < j → j < n → w.drop k < w.drop j ∨ w.drop k = w.drop j :=
    fun j a b => lt_or_eq_of_le (hmin' j a b)
  set u := w.take k with hu
  set v := w.drop k with hvdef
  have huv : u ++ v = w := List.take_append_drop k w
  have hul : u.length = k := by simp [hu]; omega
  have hwv : u ++ v < v := by rw [huv]; exact hw.2 k hk0 hkn
  refine ⟨hk0, hkn, ?_, hv, ?_⟩
  · refine ⟨?_, fun i hi hi' => ?_⟩
    · intro e; have := hul; rw [e, List.length_nil] at this; omega
    · set s := u.drop i with hs
      have hsv : s ++ v = w.drop i := by
        rw [← huv, List.drop_append_of_le_length (by omega)]
      have hL : u ++ v < s ++ v := by rw [hsv, huv]; exact hw.2 i (by omega) (by omega)
      have hsl : s.length = k - i := by simp [hs]; omega
      by_cases hp : s <+: u
      · obtain ⟨x, hx⟩ := hp
        have hxne : x ≠ [] := by
          intro e; subst e; have := congrArg List.length hx; simp at this; omega
        rw [← hx, List.append_assoc] at hL
        have h2 : x ++ v < v := LyndonLexOrder.lt_of_append_lt s _ _ hL
        have h3 : w.drop s.length = x ++ v := by
          rw [← huv, ← hx, List.append_assoc, List.drop_left]
        rcases hvmin s.length (by omega) (by omega) with h4 | h4
        · rw [h3] at h4; exact absurd (lt_trans h4 h2) (lt_irrefl _)
        · rw [h3] at h4; rw [← h4] at h2; exact absurd h2 (lt_irrefl _)
      · have hp2 : ¬ u <+: s := by
          intro h; have := h.length_le; omega
        exact LyndonLexOrder.lt_of_not_prefix u s v v hp2 hp hL
  · by_cases h1 : u <+: v
    · obtain ⟨y, hy⟩ := h1
      by_cases hy0 : y = []
      · subst hy0; simp at hy
        rw [← hy] at hwv
        exact absurd (lt_trans hwv (LyndonLexOrder.lt_append u u (by
          intro e; have := hul; rw [e, List.length_nil] at this; omega))) (lt_irrefl _)
      · rw [← hy]; exact LyndonLexOrder.lt_append u y hy0
    · by_cases h2 : v <+: u
      · obtain ⟨y, hy⟩ := h2
        rw [← hy, List.append_assoc] at hwv
        by_cases hyv : y ++ v = []
        · simp at hyv; rw [hyv.2] at hvdef; have := congrArg List.length hvdef; simp at this; omega
        · exact absurd (lt_trans hwv (LyndonLexOrder.lt_append v _ hyv)) (lt_irrefl _)
      · exact LyndonLexOrder.lt_of_not_prefix u v v [] h1 h2 (by simpa using hwv)

end G
end PadicSections
