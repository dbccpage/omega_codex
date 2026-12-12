import Aleph.«1.1.0.0.23.FeedbackRecordCost»

/-!
Absorbed from `fm/lean/AnomalonCosmos/WitnessedDifference/FeedbackTransport.lean` at `4d1e6e58264779eabeadda9fa27fa1a9e8c8d2f4`.
Declarations keep their statements. Imports of retired modules name the current owner.
-/


/-! OWE-26. Realize a prescribed transport and fit its multiplicities to the exact target
lists using only the five changes of the feedback system. -/
namespace WitnessedDifference.FeedbackTransport

open WitnessedDifference.PairExcessCost WitnessedDifference.FeedbackRecordCost

abbrev Pair := Nat × Nat
abbrev state (n : Nat) (A : List Atom) (L : List Pair) : RSt := ⟨⟨n, A⟩, L⟩
def occurrences {α : Type} [DecidableEq α] (L : List α) (x : α) := L.count x
def ends (a : Atom) : Pair := (a.x, a.y)
def ledger (s : RSt) : List Pair := (s.st.A.map ends).reverse ++ s.L
def carry (f : Nat → Nat) (p : Pair) : Pair := (f p.1, f p.2)
def Bounded (n : Nat) (L : List Pair) := ∀ p ∈ L, p.1 < n ∧ p.2 < n
abbrev Run (s t : RSt) := ∃ k, Reach16 s t k

theorem single {s t} (h : Step16 s t) : Run s t := ⟨_, reach16_single h⟩
theorem trans {s t u} (h : Run s t) (j : Run t u) : Run s u := by
  obtain ⟨_, h⟩ := h
  obtain ⟨_, j⟩ := j
  exact ⟨_, reach16_trans h j⟩

theorem ledger_bounded {s : RSt} (h : s.WF) : Bounded s.st.n (ledger s) := by
  intro p hp
  rcases List.mem_append.mp hp with ha | hl
  · have hm : p ∈ s.st.A.map ends := List.mem_reverse.mp ha
    obtain ⟨a, hin, he⟩ := List.mem_map.mp hm
    rw [← he]
    exact h.1 _ hin
  · exact h.2 _ hl

/-- Remove the head at every step. The reverse run admits the head pair with its original tag. -/
theorem normalize (n : Nat) (A : List Atom) (L : List Pair) :
    let s := state n A L
    let t := state n [] (ledger s)
    Run s t ∧ Run t s := by
  induction A generalizing L with
  | nil => exact ⟨⟨_, Reach16.refl _⟩, ⟨_, Reach16.refl _⟩⟩
  | cons a A ih =>
    let s := state n (a :: A) L
    let t := state n A (ends a :: L)
    have f := Step16.remove s a List.mem_cons_self
    have b := Step16.admitLeftover t a.q a.x a.y List.mem_cons_self
    have ft : s.remove a = t := by
      change state n (del a (a :: A)) _ = _
      rw [del_cons_self]
      rfl
    have bt : t.admitLeftover a.q a.x a.y = s := by
      change state n _ (del (ends a) (ends a :: L)) = _
      rw [del_cons_self]
    rw [ft] at f
    rw [bt] at b
    have e : ledger s = ledger t := by simp [s, t, ledger, List.append_assoc]
    change Run s (state n [] (ledger s)) ∧ Run (state n [] (ledger s)) s
    rw [e]
    exact ⟨trans (single f) (ih _).1, trans (ih _).2 (single b)⟩

theorem grow (n extra : Nat) (L : List Pair) : Run (state n [] L) (state (n + extra) [] L) := by
  induction extra with
  | zero => exact ⟨0, .refl _⟩
  | succ k ih => exact trans ih (single (.addTerm _))

theorem map_after {n : Nat} {L : List Pair} {f g : Nat → Nat} (hL : Bounded n L)
    (op : Nat → Nat) (h : ∀ x, x < n → op (f x) = g x) :
    (L.map (carry f)).map (carry op) = L.map (carry g) := by
  rw [List.map_map]
  apply List.map_congr_left
  intro p hp
  obtain ⟨hx, hy⟩ := hL p hp
  exact Prod.ext (h _ hx) (h _ hy)

/-- Increasing the term count by one supplies an unused last slot. Identifying at the old
count can then replace a single occupied label while fixing every other occupied label. -/
theorem replace_label {n B u v : Nat} {S : List Pair} {f g : Nat → Nat}
    (hs : Bounded n S) (hu : u < B) (hv : v < B) (hne : u ≠ v)
    (h : ∀ x, x < n → glue (B+1) u v (f x) = g x) :
    Run (state B [] (S.map (carry f))) (state B [] (S.map (carry g))) := by
  let a := state B [] (S.map (carry f))
  have step := Step16.identify a.addTerm u v (Nat.lt_succ_of_lt hu) (Nat.lt_succ_of_lt hv) hne
  have e : a.addTerm.identify u v = state B [] (S.map (carry g)) := by
    change state B [] ((S.map (carry f)).map (carry (glue (B+1) u v))) = _
    rw [map_after hs _ h]
  rw [e] at step
  exact trans (single (.addTerm a)) (single step)

def shifted (m k x : Nat) : Nat := if x < k then x else m+x
def assigned (m k : Nat) (f : Nat → Nat) (x : Nat) : Nat := if x < k then m+x else f x

/-- Shift the source labels upward in decreasing order, allowing the two ranges to overlap. -/
theorem shift_labels {n m : Nat} (hm : 0 < m) {S : List Pair} (hs : Bounded n S) (k : Nat)
    (hk : k ≤ n) : Run (state (m+n) [] (S.map (carry (shifted m k))))
      (state (m+n) [] (S.map (carry (shifted m 0)))) := by
  induction k with
  | zero => exact ⟨_, .refl _⟩
  | succ k ih =>
    apply trans _ (ih (by omega))
    apply replace_label hs (u := m+k) (v := k) (by omega) (by omega) (by omega)
    intro x hx
    simp only [shifted, glue, Nat.add_sub_cancel]
    split <;> split <;> split <;> split <;> omega

/-- Original label x, now at m+x, is the last slot when it is assigned to f x.
This also implements noninjective carrying maps. -/
theorem assign_labels {n m : Nat} {S : List Pair} (hs : Bounded n S) (f : Nat → Nat)
    (hf : ∀ x, x < n → f x < m) (k : Nat) (hk : k ≤ n) :
    Run (state (m+k) [] (S.map (carry (assigned m k f))))
      (state m [] (S.map (carry f))) := by
  induction k with
  | zero => exact ⟨_, .refl _⟩
  | succ k ih =>
    let a := state (m+(k+1)) [] (S.map (carry (assigned m (k+1) f)))
    have hfk := hf k (by omega)
    have step := Step16.identify a (f k) (m+k) (by change f k < m+(k+1); omega)
      (by change m+k < m+(k+1); omega) (by omega)
    have e : a.identify (f k) (m+k) = state (m+k) [] (S.map (carry (assigned m k f))) := by
      change state (m+(k+1)-1) [] ((S.map _).map (carry (glue _ (f k) (m+k)))) = _
      have hc : m+(k+1)-1 = m+k := by omega
      rw [hc]
      congr 1
      apply map_after hs
      intro x hx
      have hfx := hf x hx
      change glue (m+(k+1)) (f k) (m+k) (assigned m (k+1) f x) = assigned m k f x
      by_cases ex : x = k
      · subst x
        simp [glue, assigned, hc, Nat.ne_of_lt (Nat.lt_of_lt_of_le hfk (Nat.le_add_right m k))]
      · simp only [assigned, glue, hc]
        repeat' split
        all_goals omega
    rw [e] at step
    exact trans (single step) (ih (by omega))

theorem transport {n m : Nat} (hm : 0 < m) {S : List Pair} (hs : Bounded n S)
    (f : Nat → Nat) (hf : ∀ x, x < n → f x < m) :
    Run (state n [] S) (state m [] (S.map (carry f))) := by
  have start : S.map (carry (shifted m n)) = S := by
    apply Eq.trans _ (List.map_id S)
    apply List.map_congr_left
    intro p hp
    obtain ⟨hx, hy⟩ := hs p hp
    simp [carry, shifted, hx, hy]
  have meet : S.map (carry (shifted m 0)) = S.map (carry (assigned m n f)) := by
    apply List.map_congr_left
    intro p hp
    obtain ⟨hx, hy⟩ := hs p hp
    simp [carry, shifted, assigned, hx, hy]
  have first := shift_labels hm hs n (Nat.le_refl n)
  rw [start, meet] at first
  exact trans (by simpa [Nat.add_comm n m] using grow n m S)
    (trans first (assign_labels hs f hf n (Nat.le_refl n)))

theorem del_absent {p : Pair} {S : List Pair} (h : p ∉ S) : del p S = S := by
  induction S with
  | nil => rfl
  | cons q S ih =>
    have ne : q ≠ p := fun e => h (e ▸ List.mem_cons_self)
    rw [del_cons_ne _ ne, ih (fun hp => h (List.mem_cons_of_mem _ hp))]

/-- Consume a matching recorded pair when available, otherwise directly add it.
The temporary assertions are removed in reverse order to recover the exact target ledger. -/
theorem fit (n : Nat) (T : List Pair) (ht : Bounded n T) (A : List Atom) (S : List Pair)
    (hle : ∀ q, occurrences S q ≤ occurrences T q) :
    Run (state n A S) (state n [] ((A.map ends).reverse ++ T)) := by
  induction T generalizing A S with
  | nil =>
    cases S with
    | nil => exact (normalize n A []).1
    | cons p S =>
      have bad := hle p
      unfold occurrences at bad
      rw [count_cons_same] at bad
      exact False.elim (Nat.not_succ_le_zero _ bad)
  | cons p T ih =>
    let a : Atom := ⟨.r, p.1, p.2⟩
    have legal := ht p List.mem_cons_self
    have move : Step16 (state n A S) (state n (a::A) (del p S)) := by
      by_cases hp : p ∈ S
      · exact .admitLeftover _ .r _ _ hp
      · rw [del_absent hp]
        exact .addAssertion _ a legal.1 legal.2
    have remBound (q : Pair) : occurrences (del p S) q ≤ occurrences T q := by
      have hq := hle q
      unfold occurrences at hq ⊢
      by_cases he : p = q
      · subst q
        rw [count_del_self]
        rw [count_cons_same] at hq
        omega
      · rw [count_del_ne _ (Ne.symm he)]
        rwa [count_cons_diff _ he] at hq
    have rest := ih (fun q hq => ht q (List.mem_cons_of_mem p hq)) (a :: A) (del p S) remBound
    apply trans (single move)
    simpa [List.append_assoc, ends, a] using rest

/-- The multiplicity premise counts every source occurrence at its image, including records
and either assertion label. Values of f outside the source range are immaterial. -/
theorem reach_of_pair_capacity {g h : RSt} (hg : g.WF) (hh : h.WF)
    (criterion : g.st.n = 0 ∨ ∃ f : Nat → Nat,
      (∀ x, x < g.st.n → f x < h.st.n) ∧
      ∀ p, occurrences ((ledger g).map (carry f)) p ≤ occurrences (ledger h) p) :
    ∃ k, Reach16 g h k := by
  by_cases hz : g.st.n = 0
  · obtain ⟨⟨n,A⟩,L⟩ := g
    change n = 0 at hz
    subst n
    cases A with
    | cons a A => exact False.elim (Nat.not_lt_zero _ (hg.1 a List.mem_cons_self).1)
    | nil =>
      cases L with
      | cons p L => exact False.elim (Nat.not_lt_zero _ (hg.2 p List.mem_cons_self).1)
      | nil => exact ⟨_, reach16_by_additions hh⟩
  · obtain ⟨f, hf, hc⟩ := criterion.resolve_left hz
    have hm : 0 < h.st.n := Nat.lt_of_le_of_lt (Nat.zero_le _) (hf 0 (Nat.pos_of_ne_zero hz))
    exact trans (normalize g.st.n g.st.A g.L).1
      (trans (transport hm (ledger_bounded hg) f hf)
        (trans (fit h.st.n (ledger h) (ledger_bounded hh) [] _ hc)
          (normalize h.st.n h.st.A h.L).2))

end WitnessedDifference.FeedbackTransport
