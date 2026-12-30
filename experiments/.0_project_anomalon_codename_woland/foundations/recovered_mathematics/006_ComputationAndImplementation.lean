/-!
# Exact compositional summaries of word counts

Keys C12-013, C11-070, C11-080 (overlapping occurrence count) and C12-021, C11-076
(greedy non-overlapping `00`).  Core Lean only; no `Classical` choice is introduced by the proofs
beyond what the printed axiom lists show.

Related, not restated: `AlephIR.KernelCongruence.thetaFam_largest`
(`fm/lean/AlephIR/KernelCongruence.lean`) gives the general largest-congruence direction; it does
not identify that congruence with a transducer for the word count.
-/

namespace Recovered.Computation

section Occurrence

variable {α : Type} [DecidableEq α]

/-- Number of positions of `w` at which `p` starts; occurrences may overlap. -/
def occ (p : List α) : List α → Nat
  | [] => if p <+: [] then 1 else 0
  | x :: w => (if p <+: x :: w then 1 else 0) + occ p w

/-- Longest suffix of `w` that is a proper prefix of `p`: the matcher state after reading `w`. -/
def st (p : List α) : List α → List α
  | [] => []
  | x :: w => if (x :: w) <+: p ∧ (x :: w).length < p.length then x :: w else st p w

/-- The matcher states. -/
def IsState (p s : List α) : Prop := s <+: p ∧ s.length < p.length

/-- Transition map of the word `u`: end state and number of matches emitted from state `s`. -/
def T (p u s : List α) : List α × Nat := (st p (s ++ u), occ p (s ++ u))

/-- Equal transition maps on all states. -/
def SameT (p u v : List α) : Prop := ∀ s, IsState p s → T p u s = T p v s

/-- Equal counts under all two-sided contexts. -/
def SameCtx (p u v : List α) : Prop := ∀ L R, occ p (L ++ u ++ R) = occ p (L ++ v ++ R)

theorem st_isState {p : List α} (hp : p ≠ []) (w : List α) : IsState p (st p w) := by
  induction w with
  | nil =>
    exact ⟨List.nil_prefix, List.length_pos_iff.mpr hp⟩
  | cons x w ih =>
    simp only [st]
    split
    · assumption
    · exact ih

theorem st_of_isState {p s : List α} (h : IsState p s) : st p s = s := by
  cases s with
  | nil => rfl
  | cons x w => simp only [st]; rw [ite_eq_left ⟨h.1, h.2⟩]

theorem occ_short {p w : List α} (h : w.length < p.length) : occ p w = 0 := by
  induction w with
  | nil =>
    have : ¬ p <+: [] := fun hp => by
      have := hp.length_le; simp at h this; subst this; simp at h
    simp [occ, this]
  | cons x w ih =>
    have h' : ¬ p <+: x :: w := fun hp => by
      have := hp.length_le; omega
    simp only [occ, ite_eq_right h', Nat.zero_add]
    exact ih (by simp at h; omega)

/-- Reading `x` then `y` is the same as reading `y` from the state reached by `x`. -/
theorem st_append (p x y : List α) : st p (st p x ++ y) = st p (x ++ y) := by
  induction x with
  | nil => rfl
  | cons a x ih =>
    by_cases h : (a :: x) <+: p ∧ (a :: x).length < p.length
    · rw [st_of_isState (s := a :: x) h]
    · have h1 : st p (a :: x) = st p x := by simp only [st]; rw [ite_eq_right h]
      have h2 : ¬ ((a :: (x ++ y)) <+: p ∧ (a :: (x ++ y)).length < p.length) := by
        intro ⟨hpre, hlen⟩
        apply h
        refine ⟨?_, ?_⟩
        · exact (List.prefix_append (a :: x) y).trans hpre
        · simp at hlen ⊢; omega
      rw [h1, ih, List.cons_append]
      conv => rhs; simp only [st]
      rw [ite_eq_right h2]

theorem occ_append {p : List α} (hp : p ≠ []) (x y : List α) :
    occ p (x ++ y) = occ p x + occ p (st p x ++ y) := by
  induction x with
  | nil =>
    have h0 : occ p [] = 0 := occ_short (List.length_pos_iff.mpr hp)
    simp only [List.nil_append, st, h0, Nat.zero_add]
  | cons a x ih =>
    by_cases h : (a :: x) <+: p ∧ (a :: x).length < p.length
    · rw [st_of_isState (s := a :: x) h, occ_short h.2, Nat.zero_add]
    · have h1 : st p (a :: x) = st p x := by simp only [st]; rw [ite_eq_right h]
      have h2 : (p <+: a :: (x ++ y)) ↔ (p <+: a :: x) := by
        constructor
        · intro hp
          have hx : (a :: x) <+: a :: (x ++ y) := List.prefix_append (a :: x) y
          rcases Nat.lt_or_ge (a :: x).length p.length with hl | hl
          · exact absurd ⟨List.prefix_of_prefix_length_le hx hp (Nat.le_of_lt hl), hl⟩ h
          · exact List.prefix_of_prefix_length_le hp hx hl
        · intro hp
          exact hp.trans (List.prefix_append (a :: x) y)
      rw [h1, List.cons_append]
      simp only [occ, h2, ih]
      omega

/-- The summary `T` is compositional: the map of `u ++ v` is computed from those of `u` and `v`. -/
theorem T_append {p : List α} (hp : p ≠ []) (u v s : List α) :
    T p (u ++ v) s =
      ((T p v (T p u s).1).1, (T p u s).2 + (T p v (T p u s).1).2) := by
  simp only [T]
  rw [← List.append_assoc, st_append, occ_append hp (s ++ u) v]

theorem occ_context {p : List α} (hp : p ≠ []) (L u R : List α) :
    occ p (L ++ u ++ R) =
      occ p L + (T p u (st p L)).2 + occ p ((T p u (st p L)).1 ++ R) := by
  simp only [T]
  rw [List.append_assoc, occ_append hp L (u ++ R), ← List.append_assoc (st p L),
    occ_append hp (st p L ++ u) R]
  omega

/-- Distinct states are separated by a right context. -/
theorem state_separated {p q q' : List α} (hq : IsState p q) (hq' : IsState p q')
    (h : ∀ R, occ p (q ++ R) = occ p (q' ++ R)) : q = q' := by
  have key : ∀ a b : List α, IsState p a → b.length < a.length →
      occ p (a ++ p.drop a.length) ≠ occ p (b ++ p.drop a.length) := by
    intro a b ha hlt
    have hfull : a ++ p.drop a.length = p := by
      obtain ⟨t, ht⟩ := ha.1
      have hd : p.drop a.length = t := by rw [← ht]; simp
      rw [hd, ht]
    have hshort : (b ++ p.drop a.length).length < p.length := by
      have := ha.2; simp; omega
    have hpos : 0 < occ p p := by
      cases p with
      | nil => exact absurd ha.2 (by simp)
      | cons c p => simp only [occ, ite_eq_left (List.prefix_refl (c :: p))]; omega
    rw [hfull, occ_short hshort]
    omega
  rcases Nat.lt_trichotomy q.length q'.length with hl | hl | hl
  · exact absurd (h (p.drop q'.length)).symm (key q' q hq' hl)
  · rw [List.prefix_iff_eq_take.mp hq.1, List.prefix_iff_eq_take.mp hq'.1, hl]
  · exact absurd (h (p.drop q.length)) (key q q' hq hl)

/-- **C12-013 / C11-070 / C11-080.**  For every alphabet and every nonempty pattern, two words
have equal transition maps iff they have equal counts under all two-sided contexts. -/
theorem sameT_iff_sameCtx {p : List α} (hp : p ≠ []) (u v : List α) :
    SameT p u v ↔ SameCtx p u v := by
  constructor
  · intro h L R
    rw [occ_context hp L u R, occ_context hp L v R, h _ (st_isState hp L)]
  · intro h s hs
    have hcount : occ p (s ++ u) = occ p (s ++ v) := by
      have := h s []
      simpa using this
    have hstate : st p (s ++ u) = st p (s ++ v) := by
      refine state_separated (st_isState hp _) (st_isState hp _) (fun R => ?_)
      have := h s R
      rw [occ_append hp (s ++ u) R, occ_append hp (s ++ v) R] at this
      omega
    simp only [T, hcount, hstate]

/-- Every summary that is exact under all contexts refines the transition map. -/
theorem exact_summary_refines {S : Type} {p : List α} (hp : p ≠ []) (h : List α → S)
    (exact : ∀ u v, h u = h v → SameCtx p u v) (u v : List α) (e : h u = h v) :
    SameT p u v :=
  (sameT_iff_sameCtx hp u v).mpr (exact u v e)

end Occurrence

/-- Nonemptiness is needed: the empty pattern has no states, yet counts see the length. -/
theorem empty_pattern_counterexample :
    SameT ([] : List Bool) [true] [] ∧ ¬ SameCtx ([] : List Bool) [true] [] := by
  refine ⟨fun s hs => absurd hs.2 (by simp), fun h => ?_⟩
  have := h [] []
  revert this; decide

/-- Right contexts alone are not enough: the left context is needed. -/
theorem right_contexts_insufficient :
    (∀ R, occ [true, false] ([false] ++ R) = occ [true, false] ([] ++ R)) ∧
      ¬ SameCtx [true, false] [false] [] := by
  refine ⟨fun R => by simp [occ], fun h => ?_⟩
  have := h [true] []
  revert this; decide

/-! ## Greedy non-overlapping `00` (`false` is the letter `0`) -/

/-- Greedy left-to-right count of disjoint factors `00`. -/
def g : List Bool → Nat
  | false :: false :: r => g r + 1
  | _ :: r => g r
  | [] => 0

/-- The two-state transducer; the state records an unmatched `0`. -/
def run : Bool → List Bool → Bool × Nat
  | s, [] => (s, 0)
  | true, false :: r => ((run false r).1, (run false r).2 + 1)
  | false, false :: r => run true r
  | _, true :: r => run false r

theorem run_count (w : List Bool) : (run false w).2 = g w ∧ (run true w).2 = g (false :: w) := by
  induction w with
  | nil => exact ⟨rfl, rfl⟩
  | cons x r ih =>
    cases x
    · exact ⟨by simp only [run]; exact ih.2, by simp only [run, g]; rw [ih.1]⟩
    · exact ⟨by simp only [run, g]; exact ih.1, by simp only [run, g]; exact ih.1⟩

/-- The transducer is compositional. -/
theorem run_append (s : Bool) (u v : List Bool) :
    run s (u ++ v) =
      ((run (run s u).1 v).1, (run s u).2 + (run (run s u).1 v).2) := by
  induction u generalizing s with
  | nil => simp [run]
  | cons x u ih =>
    cases x <;> cases s <;> simp only [List.cons_append, run, ih]
    exact Prod.ext rfl (by simp only; omega)

/-- **Exactness** of the two-state summary: it is the two-sided quotient for `g`. -/
theorem run_eq_iff_contexts (u v : List Bool) :
    (∀ s, run s u = run s v) ↔ ∀ L R, g (L ++ u ++ R) = g (L ++ v ++ R) := by
  have hg : ∀ w, g w = (run false w).2 := fun w => (run_count w).1.symm
  constructor
  · intro h L R
    simp only [hg, List.append_assoc, run_append false L, run_append _ u R,
      run_append _ v R, h]
  · intro h s
    have reach : (run false (cond s [false] [])) = (s, 0) := by cases s <;> rfl
    have h1 := h (cond s [false] []) []
    have h2 := h (cond s [false] []) [false]
    simp only [hg, List.append_assoc, run_append false (cond s [false] []), reach,
      List.append_nil, Nat.zero_add] at h1 h2
    rw [run_append s u, run_append s v] at h2
    have read : ∀ q : Bool, (run q [false]).2 = cond q 1 0 := by intro q; cases q <;> rfl
    simp only [read] at h2
    refine Prod.ext ?_ h1
    revert h1 h2
    cases (run s u).1 <;> cases (run s v).1 <;> simp <;> omega

theorem g_zeros_even (n : Nat) : g (List.replicate (2 * n) false) = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [show 2 * (n + 1) = 2 * n + 1 + 1 by omega, List.replicate_succ, List.replicate_succ]
    simp only [g, ih]

theorem g_zeros_odd (n : Nat) : g (List.replicate (2 * n + 1) false) = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [show 2 * (n + 1) + 1 = 2 * n + 1 + 1 + 1 by omega, List.replicate_succ,
      List.replicate_succ]
    simp only [g, ih]

theorem g_ones (n : Nat) (r : List Bool) : g (List.replicate n true ++ r) = g r := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [List.replicate_succ, List.cons_append, g, ih]

/-- Border summary of width `k`: prefix, suffix, count and total length. -/
def border (k : Nat) (w : List Bool) : List Bool × List Bool × Nat × Nat :=
  (w.take k, w.drop (w.length - k), g w, w.length)

/-- **C12-021 / C11-076**, strengthened: even with the total length recorded, no fixed width `k`
border summary is compositional for the greedy count. -/
theorem no_border_summary (k : Nat) :
    ¬ ∃ F : List Bool × List Bool × Nat × Nat → List Bool × List Bool × Nat × Nat → Nat,
      ∀ u w, g (u ++ w) = F (border k u) (border k w) := by
  intro ⟨F, hF⟩
  let u := List.replicate k true ++ true :: List.replicate (2 * (k + 1)) false
  let v := List.replicate k true ++ List.replicate (2 * (k + 1) + 1) false
  have hlen : u.length = v.length := by simp [u, v]
  have hpre : u.take k = v.take k := by simp [u, v]
  have hsuf : u.drop (u.length - k) = v.drop (v.length - k) := by
    have hu : u.drop (u.length - k) = List.replicate k false := by
      have e : u = (List.replicate k true ++ true :: List.replicate (k + 2) false) ++
          List.replicate k false := by
        simp only [u, List.append_assoc, List.cons_append, List.replicate_append_replicate]
        rw [show k + 2 + k = 2 * (k + 1) by omega]
      rw [e]; exact List.drop_left' (by simp; omega)
    have hv : v.drop (v.length - k) = List.replicate k false := by
      have e : v = (List.replicate k true ++ List.replicate (k + 3) false) ++
          List.replicate k false := by
        simp only [v, List.append_assoc, List.replicate_append_replicate]
        rw [show k + 3 + k = 2 * (k + 1) + 1 by omega]
      rw [e]; exact List.drop_left' (by simp; omega)
    rw [hu, hv]
  have hgu : g u = k + 1 := by
    simp only [u, g_ones]
    simp only [g, g_zeros_even]
  have hgv : g v = k + 1 := by simp only [v, g_ones, g_zeros_odd]
  have hb : border k u = border k v := by
    unfold border
    rw [hpre, hsuf, hgu, hgv, hlen]
  have hu0 : g (u ++ [false]) = k + 1 := by
    have e : List.replicate (2 * (k + 1)) false ++ [false] =
        List.replicate (2 * (k + 1) + 1) false := by rw [List.replicate_succ']
    simp only [u, List.append_assoc, List.cons_append, g_ones, e]
    simp only [g, g_zeros_odd]
  have hv0 : g (v ++ [false]) = k + 2 := by
    have e : List.replicate (2 * (k + 1) + 1) false ++ [false] =
        List.replicate (2 * (k + 2)) false := by
      rw [show 2 * (k + 2) = 2 * (k + 1) + 1 + 1 by omega, List.replicate_succ' (n := 2 * (k+1)+1)]
    simp only [v, List.append_assoc, g_ones, e, g_zeros_even]
  have := hF u [false]
  rw [hb, ← hF v [false], hu0, hv0] at this
  omega

end Recovered.Computation

#print axioms Recovered.Computation.st_isState
#print axioms Recovered.Computation.st_of_isState
#print axioms Recovered.Computation.occ_short
#print axioms Recovered.Computation.st_append
#print axioms Recovered.Computation.occ_append
#print axioms Recovered.Computation.T_append
#print axioms Recovered.Computation.occ_context
#print axioms Recovered.Computation.state_separated
#print axioms Recovered.Computation.sameT_iff_sameCtx
#print axioms Recovered.Computation.exact_summary_refines
#print axioms Recovered.Computation.empty_pattern_counterexample
#print axioms Recovered.Computation.right_contexts_insufficient
#print axioms Recovered.Computation.run_count
#print axioms Recovered.Computation.run_append
#print axioms Recovered.Computation.run_eq_iff_contexts
#print axioms Recovered.Computation.g_zeros_even
#print axioms Recovered.Computation.g_zeros_odd
#print axioms Recovered.Computation.g_ones
#print axioms Recovered.Computation.no_border_summary
