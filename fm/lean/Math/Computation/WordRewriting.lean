import Computation.Rewriting

/-!
# Words and rewriting over admitted marks: separation, renaming, contexts, bounded reach, supply

Core-only reconstruction of TFQM@fdf9bbd6e793378f2fb11b0fc715c0a7fa3e1b4d
`lean4/GenesisComputation.lean` (sections C1 to C4: `GenesisCopy`, `UnarySep`,
`canonicalRegime`, `Step.map`/`Reach.of_map`, `GCtx`/`oneHole_iff_split`, `wordsLE`,
`succList`, `reachB_iff`, `decideReachB_iff`, `verdict`, `not_closed_of_unbounded`,
`replay_admitDatum_replicate`, `stepE_data_mono`, `supply_growth`), following the written
proofs of `atlas/090_computation_complexity_pvnp/computation_proofs.md` sections 1.0 to 1.5 and 1.10.
The legacy file uses Lean 4.35 with Mathlib (`Finset`, `Fintype`, `Relation.ReflTransGen`,
`Finset.card`); this module restates everything with lists and explicit enumerations over
Lean 4.33 core.  `Step`, `Reach` and `inRules` are imported from `Computation.Rewriting`.

Layer: operational specification (the event semantics, the rewriting relation, the bounded
search and its verdict), with one formal distinction (unary separation of data) and one
structural obstruction (a regime reaching every length is closed at no bound).

Admissions, by name:
* `S0_lean_core_host`: Lean 4.33 core as host.
* `EventSemantics`: the Genesis event semantics `stepE`, copied from the legacy custody copy
  (staged source named in the legacy docstring); it is declared, not derived.
* `DeclaredRules`: a declared rule relation `R`, or a finite rule list `RL`, over a declared
  mark type with decidable equality.
* `EnumeratedAlphabet`: a list `letters` of the marks; completeness (`∀ a, a ∈ letters`) is a
  hypothesis exactly where it is used, and absence of duplicates only for `wordsLE_nodup`.
* `DeclaredBound`: a word-length bound `L`.
* `SuppliedBirths`: in the supply recurrence the births `b n` are an input; nothing here
  produces them.  The unbounded supply of fresh marks is the declared property
  `UnboundedSupply`, never derived.

No minimum or lower bound is claimed.  The construction `canonicalRegime n` uses `n - 1` unary
forms and `n - 1` instances; that this is least is NOT stated.  The fuel of the decision
procedure (`(wordsLE letters L).length`, the number of words of length at most `L`) is a
sufficient bound, not a minimum; the procedure is not claimed efficient.

Differences from the legacy statement:
* `Finset` closure `reachN` with a stabilisation argument is replaced by a list search
  `layer` (all endpoints of walks with at most `n + 1` nodes) with fuel the number of bounded
  words; sufficiency is carried by loop removal (`Walk.nodup_shortcut`) and a constructive
  pigeonhole (`nodup_length_le_of_subset`; core's `List.Nodup.length_le_of_subset` depends on
  `Classical.choice`, so it is restated).
* The bounded successor map `succB` returns no successor for a word longer than `L` (the
  legacy `sB` does not test the source length), so `decideReachB_iff` holds with no
  hypothesis `a.length ≤ L` (legacy needs it): the search list is exactly the bounded reach
  set `ReachB`, which is unchanged from the legacy.
* The closure test `Closed` carries the start guard `a.length ≤ L`, so a start longer than
  `L` is never closed and its verdict is never `unreachable`.  Hence
  `verdict_unreachable_sound`, `closed_reach`, `closed_bounds_reach`,
  `not_closed_of_unbounded` and `verdict_ne_unreachable_of_unbounded` hold for every start,
  with no hypothesis `a.length ≤ L`.  The verdict differs from the legacy one only for
  starts longer than `L`: there it is `reachable` exactly when `b = a`, and `boundExceeded`
  otherwise.  On `[true, true] → [false]` at `L = 1` (fixture `long_start_shrink_verdict`)
  the new verdict for target `[false]` is `boundExceeded`, the legacy one `reachable` (a
  reach that is not a bounded reach); on the growing regime of `long_start_grow_verdict` the
  verdict is `boundExceeded` where a closure test without the start guard would report
  `unreachable` on a reachable target.  The price is that a long start gets no `unreachable`
  verdict even when it is in fact stuck.
* `verdict_reachable_sound` needs neither completeness of the alphabet nor `a.length ≤ L`
  (legacy carries the bound hypothesis); `verdict_boundExceeded_witness` gives either
  `L < a.length` or a word of the search list with a step leaving the bound.
* `canonicalRegime n` is reached by the event semantics: `canonicalRegime_replay` states that
  replaying `canonicalHistory n` (`n` datum admissions, `n - 1` unary forms, the `n - 1`
  diagonal instances) with `stepE` from `emptyRegime` gives it.  The legacy states the
  separation of the raw value only.
* The legacy `card_wordsLE` (a `Finset.card` with a `Finset.sum`) is restated as the length of
  an explicit list, `powSum k L = ∑_{i ≤ L} k^i` with `k = letters.length`, together with
  `wordsLE_nodup` for a duplicate-free alphabet.  The legacy `reachSet_card_le` is restated as
  `reachSet_subset_wordsLE` (the search list may repeat words).
* The legacy `supply_growth` carries a hypothesis `d n ≤ s n` that the conclusion does not
  need under truncated subtraction (if `d n > s n` then `s (n+1) = b n > d n > s n`).  It is
  dropped here; `d n ≤ s n` is used where it is needed, in the exact step law
  `supply_step_exact`, with a countermodel for each hypothesis.
* The legacy `Step.map`, `Reach.map`, `Step.exists_of_map`, `Reach.exists_of_map` are named
  `Step.map_step`, `Reach.map_reach`, `Step.exists_step_of_map`, `Reach.exists_reach_of_map`
  so that every theorem has a distinct short name; former private helper lemmas are public.
* Not carried: `Mark2`, `IdentityConvention`, `firstSeparationHistory`, the context counts
  `allCtxs`, the right-runner instance (slice C05) and the binary coding (slice C02).
-/

namespace OmegaCodex.Computation.WordRewriting

open OmegaCodex.Computation.Rewriting

universe u v

/-! ## C1: the event semantics and unary separation -/

/-- Instance: a form index and an argument list. -/
abbrev Inst := Nat × List Nat

/-- Append `a` unless it is already present. -/
def insertNew {γ : Type} [DecidableEq γ] (l : List γ) (a : γ) : List γ :=
  if a ∈ l then l else l ++ [a]

/-- A Genesis regime (legacy custody copy). -/
structure Regime where
  data  : Nat
  forms : List Nat
  insts : List Inst
  rules : List Nat
  reqs  : List (Nat × Nat)
deriving Repr, DecidableEq

/-- Genesis events (legacy custody copy). -/
inductive Event where
  | supply       (token : Nat)
  | admitDatum
  | admitForm    (arity : Nat)
  | admitInst    (form : Nat) (args : List Nat)
  | admitRuleAll (form : Nat)
  | impose       (i j : Nat)
deriving Repr, DecidableEq

/-- The event semantics (legacy custody copy, admission `EventSemantics`). -/
def stepE (r : Regime) : Event → Option Regime
  | .supply _ => some r
  | .admitDatum => some { r with data := r.data + 1 }
  | .admitForm a =>
      if 1 ≤ a then some { r with forms := r.forms ++ [a] } else none
  | .admitInst f args =>
      if f < r.forms.length ∧ args.length = r.forms.getD f 0 ∧
          (∀ x ∈ args, x < r.data) then
        some { r with insts := insertNew r.insts (f, args) }
      else none
  | .admitRuleAll f =>
      if f < r.forms.length then
        some { r with rules := insertNew r.rules f }
      else none
  | .impose i j =>
      if i < j ∧ j < r.data then
        some { r with reqs := insertNew r.reqs (i, j) }
      else none

/-- Replay a history of events. -/
def replayE (h : List Event) (base : Regime) : Option Regime :=
  h.foldlM stepE base

/-- The empty regime. -/
def emptyRegime : Regime := ⟨0, [], [], [], []⟩

/-- Data `i` and `j` are unarily separated: some admitted unary form has an instance at
exactly one of them. -/
def UnarySep (r : Regime) (i j : Nat) : Prop :=
  ∃ f, f < r.forms.length ∧ r.forms.getD f 0 = 1 ∧
    ((f, [i]) ∈ r.insts ∧ (f, [j]) ∉ r.insts ∨ (f, [j]) ∈ r.insts ∧ (f, [i]) ∉ r.insts)

/-- Unary separation is a search over the explicit list of form indices. -/
theorem unarySep_iff (r : Regime) (i j : Nat) :
    UnarySep r i j ↔ ∃ f ∈ List.range r.forms.length, r.forms.getD f 0 = 1 ∧
      ((f, [i]) ∈ r.insts ∧ (f, [j]) ∉ r.insts ∨ (f, [j]) ∈ r.insts ∧ (f, [i]) ∉ r.insts) := by
  constructor
  · rintro ⟨f, hf, h1, h2⟩; exact ⟨f, List.mem_range.2 hf, h1, h2⟩
  · rintro ⟨f, hf, h1, h2⟩; exact ⟨f, List.mem_range.1 hf, h1, h2⟩

instance (r : Regime) (i j : Nat) : Decidable (UnarySep r i j) :=
  @decidable_of_iff _ _ (unarySep_iff r i j).symm
    (@List.decidableBEx Nat _ (fun _ => inferInstance) (List.range r.forms.length))

/-- Neither direction is told apart. -/
def Collapsed (r : Regime) (i j : Nat) : Prop :=
  ¬ UnarySep r i j ∧ ¬ UnarySep r j i

instance (r : Regime) (i j : Nat) : Decidable (Collapsed r i j) := by
  unfold Collapsed; exact inferInstance

/-- Every two distinct admitted data are unarily separated. -/
def PairwiseSeparated (r : Regime) : Prop :=
  ∀ i j, i < r.data → j < r.data → i ≠ j → UnarySep r i j

theorem pairwiseSeparated_iff (r : Regime) :
    PairwiseSeparated r ↔
      ∀ i ∈ List.range r.data, ∀ j ∈ List.range r.data, i ≠ j → UnarySep r i j := by
  constructor
  · intro h i hi j hj hij; exact h i j (List.mem_range.1 hi) (List.mem_range.1 hj) hij
  · intro h i j hi hj hij; exact h i (List.mem_range.2 hi) j (List.mem_range.2 hj) hij

instance (r : Regime) : Decidable (PairwiseSeparated r) :=
  decidable_of_iff _ (pairwiseSeparated_iff r).symm

/-- The canonical regime on `n` data: `n - 1` unary forms and the instances `(i, [i])` for
`i < n - 1`. -/
def canonicalRegime (n : Nat) : Regime :=
  ⟨n, List.replicate (n - 1) 1, (List.range (n - 1)).map (fun i => (i, [i])), [], []⟩

theorem canonicalRegime_forms_length (n : Nat) :
    (canonicalRegime n).forms.length = n - 1 := List.length_replicate

theorem canonicalRegime_insts_length (n : Nat) :
    (canonicalRegime n).insts.length = n - 1 := by
  simp [canonicalRegime]

theorem getD_replicate_one : ∀ (m f : Nat), f < m → (List.replicate m 1).getD f 0 = 1
  | 0, _, h => absurd h (Nat.not_lt_zero _)
  | _ + 1, 0, _ => rfl
  | m + 1, f + 1, h => getD_replicate_one m f (Nat.lt_of_succ_lt_succ h)

theorem mem_diag {m a b : Nat} :
    (a, [b]) ∈ (List.range m).map (fun i => (i, [i])) ↔ a < m ∧ a = b := by
  rw [List.mem_map]
  constructor
  · rintro ⟨i, hi, h⟩
    have h1 : i = a := congrArg Prod.fst h
    have h2 : [i] = [b] := congrArg Prod.snd h
    have h3 : i = b := List.cons.inj h2 |>.1
    subst h1; exact ⟨List.mem_range.1 hi, h3⟩
  · rintro ⟨ha, rfl⟩; exact ⟨a, List.mem_range.2 ha, rfl⟩

/-- COMP-C1: in the canonical regime on `n` data every two distinct data are unarily
separated, for every `n`. -/
theorem canonicalRegime_pairwise (n : Nat) : PairwiseSeparated (canonicalRegime n) := by
  intro i j hi hj hij
  have hi' : i < n := hi
  have hj' : j < n := hj
  have key : ∀ a b, a < n - 1 → a ≠ b → UnarySep (canonicalRegime n) a b := by
    intro a b ha1 hab
    refine ⟨a, ?_, getD_replicate_one _ _ ha1, Or.inl ⟨mem_diag.2 ⟨ha1, rfl⟩, ?_⟩⟩
    · rw [canonicalRegime_forms_length]; exact ha1
    · intro hm; exact hab (mem_diag.1 hm).2
  by_cases h : i < n - 1
  · exact key i j h hij
  · have hj1 : j < n - 1 := by omega
    obtain ⟨f, hf1, hf2, hf3⟩ := key j i hj1 (fun e => hij e.symm)
    exact ⟨f, hf1, hf2, hf3.symm⟩

/-- Decided by the bounded search: the canonical regime on four data. -/
theorem canonicalRegime_four_pairwise_decide : PairwiseSeparated (canonicalRegime 4) := by
  decide

/-- With no forms, no two data are separated. -/
theorem collapsed_of_no_forms {r : Regime} (h : r.forms = []) (i j : Nat) : Collapsed r i j := by
  refine ⟨?_, ?_⟩ <;> rintro ⟨f, hf, _⟩ <;> rw [h] at hf <;> exact Nat.not_lt_zero _ hf

/-- Decided by the bounded search: two data with no forms are collapsed. -/
theorem two_data_without_forms_collapsed : Collapsed ⟨2, [], [], [], []⟩ 0 1 := by
  decide

/-- A separated pair is not collapsed. -/
theorem separated_not_collapsed {r : Regime} (h : PairwiseSeparated r) {i j : Nat}
    (hi : i < r.data) (hj : j < r.data) (hij : i ≠ j) : ¬ Collapsed r i j :=
  fun hc => hc.1 (h i j hi hj hij)

/-! ## C2: renaming letters commutes with rewriting -/

section Rename

variable {α : Type u} {β : Type v}

/-- The rule relation transported along a letter map. -/
def mapRule (f : α → β) (R : List α → List α → Prop) : List β → List β → Prop :=
  fun l' r' => ∃ l r, R l r ∧ l' = l.map f ∧ r' = r.map f

theorem Step.map_step (f : α → β) {R : List α → List α → Prop} {w w' : List α}
    (h : Step R w w') : Step (mapRule f R) (w.map f) (w'.map f) := by
  obtain ⟨u, v, l, r, hr, rfl, rfl⟩ := h
  exact ⟨u.map f, v.map f, l.map f, r.map f, ⟨l, r, hr, rfl, rfl⟩,
    by simp [List.map_append], by simp [List.map_append]⟩

theorem Reach.map_reach (f : α → β) {R : List α → List α → Prop} {w w' : List α}
    (h : Reach R w w') : Reach (mapRule f R) (w.map f) (w'.map f) := by
  induction h with
  | refl => exact Reach.refl _
  | tail _ hs ih => exact Reach.tail ih (Step.map_step f hs)

/-- For an injective letter map, every step from a renamed word is the image of a step. -/
theorem Step.exists_step_of_map {f : α → β} (hf : Function.Injective f)
    {R : List α → List α → Prop} {w : List α} {z : List β}
    (h : Step (mapRule f R) (w.map f) z) : ∃ w2, z = w2.map f ∧ Step R w w2 := by
  obtain ⟨u', v', l', r', ⟨l, r, hr, rfl, rfl⟩, h1, h2⟩ := h
  obtain ⟨a, v, hw, ha, hv⟩ := List.map_eq_append_iff.1 h1
  obtain ⟨u, l2, hw2, hu, hl⟩ := List.map_eq_append_iff.1 ha
  have hl2 : l2 = l := (List.map_inj_right (fun x y hxy => hf hxy)).1 hl
  subst hl2 hw2 hw hu hv
  exact ⟨u ++ r ++ v, by rw [h2]; simp [List.map_append], ⟨u, v, l2, r, hr, rfl, rfl⟩⟩

theorem Reach.exists_reach_of_map {f : α → β} (hf : Function.Injective f)
    {R : List α → List α → Prop} {w : List α} {y : List β}
    (h : Reach (mapRule f R) (w.map f) y) : ∃ w2, y = w2.map f ∧ Reach R w w2 := by
  induction h with
  | refl => exact ⟨w, rfl, Reach.refl w⟩
  | tail _ hs ih =>
      obtain ⟨w2, rfl, hw2⟩ := ih
      obtain ⟨w3, hz, hs3⟩ := Step.exists_step_of_map hf hs
      exact ⟨w3, hz, Reach.tail hw2 hs3⟩

/-- COMP-C2: for an injective letter map, a reach between renamed words comes from a reach. -/
theorem Reach.of_map {f : α → β} (hf : Function.Injective f) {R : List α → List α → Prop}
    {w w' : List α} (h : Reach (mapRule f R) (w.map f) (w'.map f)) : Reach R w w' := by
  obtain ⟨w2, h2, hw⟩ := Reach.exists_reach_of_map hf h
  have : w' = w2 := (List.map_inj_right (fun x y hxy => hf hxy)).1 h2
  subst this
  exact hw

/-- Countermodel: the converse needs injectivity.  The constant map sends `[true]` and
`[false]` to the same word, so the empty rule relation reaches the image, not the source. -/
theorem of_map_needs_injective :
    Reach (mapRule (fun _ : Bool => ()) (fun _ _ => False)) ([true].map (fun _ => ()))
      ([false].map (fun _ => ())) ∧
    ¬ Reach (fun _ _ : List Bool => False) [true] [false] := by
  refine ⟨Reach.refl _, ?_⟩
  intro h
  cases h with
  | tail _ hs => obtain ⟨_, _, _, _, hr, _⟩ := hs; exact hr

end Rename

/-! ## C2: one-hole contexts -/

section Contexts

variable {α : Type u}

/-- A Genesis context: slots, each a letter or a hole (`none`). -/
abbrev GCtx (α : Type u) := List (Option α)

/-- Plug one datum into every hole. -/
def plug1 (d : α) (c : GCtx α) : List α := c.map (fun o => o.getD d)

/-- Number of holes. -/
def holes (c : GCtx α) : Nat := c.countP Option.isNone

/-- Letters `u`, one hole, letters `v`. -/
def ofSplit (u v : List α) : GCtx α := u.map some ++ none :: v.map some

theorem plug1_ofSplit (d : α) (u v : List α) : plug1 d (ofSplit u v) = u ++ d :: v := by
  induction u with
  | nil =>
      show none.getD d :: (v.map some).map (fun o => o.getD d) = d :: v
      rw [List.map_map]
      show d :: v.map (fun x => x) = d :: v
      rw [List.map_id']
  | cons a u ih =>
      show (some a).getD d :: plug1 d (ofSplit u v) = a :: (u ++ d :: v)
      rw [ih]; rfl

theorem holes_map_some (l : List α) : (l.map some).countP Option.isNone = 0 := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.map_cons, List.countP_cons, ih]; rfl

theorem holes_ofSplit (u v : List α) : holes (ofSplit u v) = 1 := by
  unfold holes ofSplit
  rw [List.countP_append, holes_map_some, List.countP_cons, holes_map_some]
  rfl

theorem holes_cons_none (c : GCtx α) : holes (none :: c) = holes c + 1 := by
  unfold holes; rw [List.countP_cons]; rfl

theorem holes_cons_some (a : α) (c : GCtx α) : holes (some a :: c) = holes c := by
  unfold holes; rw [List.countP_cons]; rfl

theorem exists_allSome (c : GCtx α) (h : holes c = 0) : ∃ v : List α, c = v.map some := by
  induction c with
  | nil => exact ⟨[], rfl⟩
  | cons o c ih =>
      cases o with
      | none => rw [holes_cons_none] at h; exact absurd h (Nat.succ_ne_zero _)
      | some a =>
          rw [holes_cons_some] at h
          obtain ⟨v, rfl⟩ := ih h
          exact ⟨a :: v, rfl⟩

/-- COMP-C2: a context has exactly one hole iff it is `ofSplit u v`. -/
theorem oneHole_iff_split (c : GCtx α) : holes c = 1 ↔ ∃ u v : List α, c = ofSplit u v := by
  constructor
  · intro h
    induction c with
    | nil => exact absurd h (fun e => Nat.zero_ne_one e)
    | cons o c ih =>
        cases o with
        | none =>
            rw [holes_cons_none] at h
            obtain ⟨v, rfl⟩ := exists_allSome c (Nat.succ.inj h)
            exact ⟨[], v, rfl⟩
        | some a =>
            rw [holes_cons_some] at h
            obtain ⟨u, v, rfl⟩ := ih h
            exact ⟨a :: u, v, rfl⟩
  · rintro ⟨u, v, rfl⟩; exact holes_ofSplit u v

/-- The split of a one-hole context is unique. -/
theorem ofSplit_injective {u u' v v' : List α} (h : ofSplit u v = ofSplit u' v') :
    u = u' ∧ v = v' := by
  induction u generalizing u' with
  | nil =>
      cases u' with
      | nil =>
          have h2 : v.map some = v'.map some := (List.cons.inj h).2
          exact ⟨rfl, (List.map_inj_right (fun x y hxy => Option.some.inj hxy)).1 h2⟩
      | cons a u' => exact absurd (List.cons.inj h).1 (by intro e; cases e)
  | cons a u ih =>
      cases u' with
      | nil => exact absurd (List.cons.inj h).1 (by intro e; cases e)
      | cons a' u' =>
          have h1 := List.cons.inj h
          have ha : a = a' := Option.some.inj h1.1
          obtain ⟨h3, h4⟩ := ih h1.2
          exact ⟨by rw [ha, h3], h4⟩

/-- Plugging into a one-hole context is a word context around one letter. -/
theorem plug1_ofSplit_context (d : α) (u v : List α) :
    plug1 d (ofSplit u v) = u ++ [d] ++ v := by
  rw [plug1_ofSplit, List.append_assoc]; rfl

end Contexts

/-! ## C3: words of bounded length over an enumerated alphabet -/

section Words

variable {α : Type u}

/-- All words of length at most `n` over the letters of `letters`, as an explicit list. -/
def wordsLE (letters : List α) : Nat → List (List α)
  | 0 => [[]]
  | n + 1 => [] :: letters.flatMap (fun a => (wordsLE letters n).map (a :: ·))

theorem length_le_of_mem_wordsLE {letters : List α} :
    ∀ {n : Nat} {w : List α}, w ∈ wordsLE letters n → w.length ≤ n
  | 0, w, h => by
      have : w = [] := List.mem_singleton.1 h
      subst this; exact Nat.le_refl 0
  | n + 1, w, h => by
      rcases List.mem_cons.1 h with rfl | h
      · exact Nat.zero_le _
      · obtain ⟨a, _, hw⟩ := List.mem_flatMap.1 h
        obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hw
        exact Nat.succ_le_succ (length_le_of_mem_wordsLE hx)

theorem mem_wordsLE_of_length_le {letters : List α} (hall : ∀ a, a ∈ letters) :
    ∀ {n : Nat} {w : List α}, w.length ≤ n → w ∈ wordsLE letters n
  | 0, [], _ => List.mem_singleton.2 rfl
  | 0, _ :: _, h => absurd h (Nat.not_succ_le_zero _)
  | _ + 1, [], _ => List.mem_cons_self
  | _ + 1, a :: w, h =>
      List.mem_cons_of_mem _ (List.mem_flatMap.2 ⟨a, hall a,
        List.mem_map.2 ⟨w, mem_wordsLE_of_length_le hall (Nat.le_of_succ_le_succ h), rfl⟩⟩)

/-- COMP-C3: over a complete enumeration, `wordsLE letters n` lists exactly the words of
length at most `n`. -/
theorem mem_wordsLE {letters : List α} (hall : ∀ a, a ∈ letters) {n : Nat} {w : List α} :
    w ∈ wordsLE letters n ↔ w.length ≤ n :=
  ⟨length_le_of_mem_wordsLE, mem_wordsLE_of_length_le hall⟩

/-- `∑_{i ≤ n} k^i`. -/
def powSum (k : Nat) : Nat → Nat
  | 0 => 1
  | n + 1 => powSum k n + k ^ (n + 1)

theorem powSum_eq_sum (k n : Nat) :
    powSum k n = ((List.range (n + 1)).map (k ^ ·)).sum := by
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [List.range_succ, List.map_append, List.sum_append, ← ih]
      simp [powSum]

theorem one_add_mul_powSum (k n : Nat) : 1 + k * powSum k n = powSum k (n + 1) := by
  induction n with
  | zero => simp [powSum]
  | succ n ih =>
      show 1 + k * (powSum k n + k ^ (n + 1)) = powSum k (n + 1) + k ^ (n + 1 + 1)
      rw [Nat.mul_add, ← Nat.add_assoc, ih, Nat.pow_succ k (n + 1), Nat.mul_comm k]

theorem sum_map_const {γ : Type u} (l : List γ) (c : Nat) :
    (l.map (fun _ => c)).sum = l.length * c := by
  induction l with
  | nil => simp
  | cons a l ih => simp [ih, Nat.succ_mul, Nat.add_comm]

/-- COMP-C3: there are `∑_{i ≤ n} k^i` listed words, `k` the number of listed letters. -/
theorem length_wordsLE (letters : List α) (n : Nat) :
    (wordsLE letters n).length = powSum letters.length n := by
  induction n with
  | zero => rfl
  | succ n ih =>
      show ([] :: letters.flatMap (fun a => (wordsLE letters n).map (a :: ·))).length = _
      rw [List.length_cons, List.length_flatMap]
      simp only [List.length_map]
      rw [sum_map_const, ih, ← one_add_mul_powSum, Nat.add_comm]

theorem nodup_flatMap_cons {letters : List α} (hl : letters.Nodup) {S : List (List α)}
    (hS : S.Nodup) : (letters.flatMap (fun a => S.map (a :: ·))).Nodup := by
  induction letters with
  | nil => exact List.nodup_nil
  | cons a ls ih =>
      have ⟨ha, hls⟩ := List.nodup_cons.1 hl
      rw [List.flatMap_cons, List.nodup_append]
      refine ⟨?_, ih hls, ?_⟩
      · exact List.Pairwise.map _ (fun x y hxy e => hxy (List.cons.inj e).2) hS
      · intro x hx y hy hxy
        obtain ⟨x', _, rfl⟩ := List.mem_map.1 hx
        obtain ⟨b, hb, hy'⟩ := List.mem_flatMap.1 hy
        obtain ⟨y', _, rfl⟩ := List.mem_map.1 hy'
        have : a = b := (List.cons.inj hxy).1
        subst this; exact ha hb

/-- For a duplicate-free alphabet the word list has no duplicates. -/
theorem wordsLE_nodup {letters : List α} (hl : letters.Nodup) (n : Nat) :
    (wordsLE letters n).Nodup := by
  induction n with
  | zero => exact List.nodup_cons.2 ⟨List.not_mem_nil, List.nodup_nil⟩
  | succ n ih =>
      refine List.nodup_cons.2 ⟨?_, nodup_flatMap_cons hl ih⟩
      intro h
      obtain ⟨a, _, hw⟩ := List.mem_flatMap.1 h
      obtain ⟨x, _, e⟩ := List.mem_map.1 hw
      cases e

/-- Countermodel: with a repeated letter the list has duplicates. -/
theorem wordsLE_dup_letter : ¬ (wordsLE [true, true] 1).Nodup := by
  decide

end Words

/-! ## C3: bounded steps and a decided bounded reach -/

section Bounded

variable {α : Type u}

/-- Every word one step from `w` under the rule list, by scanning the positions of `w`. -/
def succList [DecidableEq α] (RL : List (List α × List α)) (w : List α) : List (List α) :=
  RL.flatMap fun p => (List.range (w.length + 1)).filterMap fun i =>
    if (w.drop i).take p.1.length = p.1 then
      some (w.take i ++ p.2 ++ (w.drop i).drop p.1.length)
    else none

/-- COMP-C3: the successor list is exactly the one-step relation of the rule list. -/
theorem mem_succList [DecidableEq α] {RL : List (List α × List α)} {w w' : List α} :
    w' ∈ succList RL w ↔ Step (inRules RL) w w' := by
  constructor
  · intro h
    obtain ⟨p, hp, hx⟩ := List.mem_flatMap.1 h
    obtain ⟨i, _, hx⟩ := List.mem_filterMap.1 hx
    by_cases hpre : (w.drop i).take p.1.length = p.1
    · rw [if_pos hpre] at hx
      have hw' : w' = w.take i ++ p.2 ++ (w.drop i).drop p.1.length := (Option.some.inj hx).symm
      refine ⟨w.take i, (w.drop i).drop p.1.length, p.1, p.2, hp, ?_, hw'⟩
      have e1 := List.take_append_drop i w
      have e2 := List.take_append_drop p.1.length (w.drop i)
      rw [hpre] at e2
      rw [List.append_assoc, e2, e1]
    · rw [if_neg hpre] at hx; cases hx
  · rintro ⟨u, v, l, r, hr, rfl, rfl⟩
    refine List.mem_flatMap.2 ⟨(l, r), hr, List.mem_filterMap.2 ⟨u.length, ?_, ?_⟩⟩
    · rw [List.mem_range, List.length_append, List.length_append]; omega
    · have h1 : (u ++ l ++ v).drop u.length = l ++ v := by
        rw [List.append_assoc, List.drop_left]
      have h2 : (u ++ l ++ v).take u.length = u := by
        rw [List.append_assoc, List.take_left]
      show (if ((u ++ l ++ v).drop u.length).take l.length = l then
        some ((u ++ l ++ v).take u.length ++ r ++ ((u ++ l ++ v).drop u.length).drop l.length)
        else none) = some (u ++ r ++ v)
      rw [h1, h2, List.take_left, if_pos rfl, List.drop_left]

/-- One bounded step: both words have length at most `L`. -/
def StepB (RL : List (List α × List α)) (L : Nat) (w w' : List α) : Prop :=
  w.length ≤ L ∧ w'.length ≤ L ∧ Step (inRules RL) w w'

/-- Bounded reach: reflexive-transitive closure of bounded steps. -/
inductive ReachB (RL : List (List α × List α)) (L : Nat) : List α → List α → Prop where
  | refl (w : List α) : ReachB RL L w w
  | tail {a b c : List α} : ReachB RL L a b → StepB RL L b c → ReachB RL L a c

theorem ReachB.trans_bounded {RL : List (List α × List α)} {L : Nat} {a b c : List α}
    (h1 : ReachB RL L a b) (h2 : ReachB RL L b c) : ReachB RL L a c := by
  induction h2 with
  | refl => exact h1
  | tail _ hs ih => exact ReachB.tail ih hs

theorem ReachB.head_bounded {RL : List (List α × List α)} {L : Nat} {a b c : List α}
    (hs : StepB RL L a b) (h : ReachB RL L b c) : ReachB RL L a c :=
  ReachB.trans_bounded (ReachB.tail (ReachB.refl a) hs) h

/-- Bounded reach is a reach. -/
theorem ReachB.reach {RL : List (List α × List α)} {L : Nat} {a b : List α}
    (h : ReachB RL L a b) : Reach (inRules RL) a b := by
  induction h with
  | refl => exact Reach.refl _
  | tail _ hs ih => exact Reach.tail ih hs.2.2

theorem ReachB.mono_bound {RL : List (List α × List α)} {L L' : Nat} (hL : L ≤ L')
    {a b : List α} (h : ReachB RL L a b) : ReachB RL L' a b := by
  induction h with
  | refl => exact ReachB.refl _
  | tail _ hs ih =>
      exact ReachB.tail ih ⟨Nat.le_trans hs.1 hL, Nat.le_trans hs.2.1 hL, hs.2.2⟩

theorem ReachB.length_le {RL : List (List α × List α)} {L : Nat} {a b : List α}
    (ha : a.length ≤ L) (h : ReachB RL L a b) : b.length ≤ L := by
  cases h with
  | refl => exact ha
  | tail _ hs => exact hs.2.1

/-- COMP-C3: every reach is a bounded reach at some bound at least the start length. -/
theorem Reach.exists_bound {RL : List (List α × List α)} {a b : List α}
    (h : Reach (inRules RL) a b) : ∃ L, a.length ≤ L ∧ ReachB RL L a b := by
  induction h with
  | refl => exact ⟨a.length, Nat.le_refl _, ReachB.refl _⟩
  | @tail b c _ hs ih =>
      obtain ⟨L, haL, hL⟩ := ih
      have hbL := ReachB.length_le haL hL
      refine ⟨max L c.length, Nat.le_trans haL (Nat.le_max_left _ _), ?_⟩
      exact ReachB.tail (hL.mono_bound (Nat.le_max_left _ _))
        ⟨Nat.le_trans hbL (Nat.le_max_left _ _), Nat.le_max_right _ _, hs⟩

/-- Bounded successors; a word longer than `L` has none. -/
def succB [DecidableEq α] (RL : List (List α × List α)) (L : Nat) (w : List α) : List (List α) :=
  if w.length ≤ L then (succList RL w).filter (fun x => decide (x.length ≤ L)) else []

theorem stepB_iff_mem_succB [DecidableEq α] {RL : List (List α × List α)} {L : Nat} {w w' : List α} :
    StepB RL L w w' ↔ w' ∈ succB RL L w := by
  unfold succB StepB
  by_cases hw : w.length ≤ L
  · rw [if_pos hw, List.mem_filter, mem_succList, decide_eq_true_iff]
    exact ⟨fun h => ⟨h.2.2, h.2.1⟩, fun h => ⟨hw, h.2, h.1⟩⟩
  · rw [if_neg hw]
    exact ⟨fun h => absurd h.1 hw, fun h => absurd h List.not_mem_nil⟩

end Bounded

/-! ### Walks, loop removal and the layered search (generic) -/

section Search

variable {β : Type u}

/-- A walk along a successor map, listing its nodes from start to end. -/
inductive Walk (succ : β → List β) : List β → β → β → Prop where
  | single (a : β) : Walk succ [a] a a
  | cons {a b c : β} {l : List β} : b ∈ succ a → Walk succ l b c → Walk succ (a :: l) a c

theorem Walk.snoc {succ : β → List β} {l : List β} {a b c : β} (h : Walk succ l a b)
    (hc : c ∈ succ b) : Walk succ (l ++ [c]) a c := by
  induction h with
  | single a => exact Walk.cons hc (Walk.single c)
  | cons hb _ ih => exact Walk.cons hb (ih hc)

theorem Walk.suffix {succ : β → List β} {x c : β} {q : List β} :
    ∀ (p : List β) {s : β}, Walk succ (p ++ x :: q) s c → Walk succ (x :: q) x c
  | [], s, h => by
      cases h with
      | single => exact Walk.single _
      | cons hb hw => exact Walk.cons hb hw
  | y :: p, s, h => by
      generalize hl : (y :: p) ++ x :: q = L at h
      rw [List.cons_append] at hl
      cases h with
      | single =>
          have := congrArg List.length (List.cons.inj hl).2
          rw [List.length_append, List.length_cons] at this
          exact absurd this (by intro e; cases e)
      | cons _ hw =>
          have := (List.cons.inj hl).2
          subst this
          exact Walk.suffix p hw

/-- Loop removal: every walk has a duplicate-free walk with the same ends on its nodes. -/
theorem Walk.nodup_shortcut [DecidableEq β] {succ : β → List β} {l : List β} {a c : β}
    (h : Walk succ l a c) :
    ∃ l', Walk succ l' a c ∧ l'.Nodup ∧ ∀ x, x ∈ l' → x ∈ l := by
  induction h with
  | single a =>
      exact ⟨[a], Walk.single a, List.nodup_cons.2 ⟨List.not_mem_nil, List.nodup_nil⟩,
        fun x hx => hx⟩
  | @cons a b c l hb _ ih =>
      obtain ⟨l', hw', hnd, hsub⟩ := ih
      by_cases ha : a ∈ l'
      · obtain ⟨p, q, rfl⟩ := List.append_of_mem ha
        refine ⟨a :: q, Walk.suffix p hw', hnd.sublist (List.sublist_append_right p _), ?_⟩
        intro x hx
        rcases List.mem_cons.1 hx with rfl | hx
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _
            (hsub x (List.mem_append.2 (Or.inr (List.mem_cons_of_mem _ hx))))
      · refine ⟨a :: l', Walk.cons hb hw', List.nodup_cons.2 ⟨ha, hnd⟩, ?_⟩
        intro x hx
        rcases List.mem_cons.1 hx with rfl | hx
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (hsub x hx)

theorem Walk.length_pos {succ : β → List β} {l : List β} {a c : β} (h : Walk succ l a c) :
    1 ≤ l.length := by
  cases h with
  | single => exact Nat.le_refl 1
  | cons => exact Nat.succ_le_succ (Nat.zero_le _)

/-- Constructive pigeonhole on lists (core's `List.Nodup.length_le_of_subset` depends on
`Classical.choice`). -/
theorem nodup_length_le_of_subset :
    ∀ {l1 l2 : List β}, l1.Nodup → (∀ x, x ∈ l1 → x ∈ l2) → l1.length ≤ l2.length
  | [], _, _, _ => Nat.zero_le _
  | a :: l1, l2, hnd, hsub => by
      have ⟨ha, hnd1⟩ := List.nodup_cons.1 hnd
      obtain ⟨s, t, rfl⟩ := List.append_of_mem (hsub a List.mem_cons_self)
      have hsub' : ∀ x, x ∈ l1 → x ∈ s ++ t := by
        intro x hx
        rcases List.mem_append.1 (hsub x (List.mem_cons_of_mem _ hx)) with h | h
        · exact List.mem_append.2 (Or.inl h)
        · rcases List.mem_cons.1 h with rfl | h
          · exact absurd hx ha
          · exact List.mem_append.2 (Or.inr h)
      have := nodup_length_le_of_subset hnd1 hsub'
      rw [List.length_append] at this
      rw [List.length_cons, List.length_append, List.length_cons]
      omega

/-- Endpoints of walks from `a` with at most `n + 1` nodes (repetitions allowed). -/
def layer (succ : β → List β) : Nat → β → List β
  | 0, a => [a]
  | n + 1, a => a :: (succ a).flatMap (layer succ n)

theorem mem_layer {succ : β → List β} :
    ∀ {n : Nat} {a b : β}, b ∈ layer succ n a ↔ ∃ l, Walk succ l a b ∧ l.length ≤ n + 1
  | 0, a, b => by
      constructor
      · intro h
        have : b = a := List.mem_singleton.1 h
        subst this; exact ⟨[b], Walk.single b, Nat.le_refl _⟩
      · rintro ⟨l, hw, hl⟩
        cases hw with
        | single => exact List.mem_singleton.2 rfl
        | cons _ hw' =>
            have h1 := hw'.length_pos
            rw [List.length_cons] at hl
            exact absurd (Nat.le_trans h1 (Nat.le_of_succ_le_succ hl)) (Nat.not_succ_le_zero 0)
  | n + 1, a, b => by
      constructor
      · intro h
        rcases List.mem_cons.1 h with rfl | h
        · exact ⟨[b], Walk.single b, Nat.succ_le_succ (Nat.zero_le _)⟩
        · obtain ⟨x, hx, hb⟩ := List.mem_flatMap.1 h
          obtain ⟨l, hw, hl⟩ := (mem_layer (n := n)).1 hb
          exact ⟨a :: l, Walk.cons hx hw, by rw [List.length_cons]; exact Nat.succ_le_succ hl⟩
      · rintro ⟨l, hw, hl⟩
        cases hw with
        | single => exact List.mem_cons_self
        | @cons _ x _ l' hx hw' =>
            refine List.mem_cons_of_mem _ (List.mem_flatMap.2 ⟨x, hx, ?_⟩)
            exact (mem_layer (n := n)).2 ⟨l', hw', by rw [List.length_cons] at hl; exact Nat.le_of_succ_le_succ hl⟩

end Search

/-! ### The decided bounded reach and the three-valued verdict -/

section Decide

variable {α : Type u} [DecidableEq α]

theorem reachB_iff_walk {RL : List (List α × List α)} {L : Nat} {a b : List α} :
    ReachB RL L a b ↔ ∃ l, Walk (succB RL L) l a b := by
  constructor
  · intro h
    induction h with
    | refl => exact ⟨[_], Walk.single _⟩
    | tail _ hs ih =>
        obtain ⟨l, hw⟩ := ih
        exact ⟨_, hw.snoc (stepB_iff_mem_succB.1 hs)⟩
  · rintro ⟨l, hw⟩
    induction hw with
    | single w => exact ReachB.refl w
    | cons hb _ ih => exact ReachB.head_bounded (stepB_iff_mem_succB.2 hb) ih

theorem walk_nodes_bounded {RL : List (List α × List α)} {L : Nat}
    {l : List (List α)} {a b : List α} (h : Walk (succB RL L) l a b) (ha : a.length ≤ L) :
    ∀ x, x ∈ l → x.length ≤ L := by
  induction h with
  | single w => intro x hx; rw [List.mem_singleton.1 hx]; exact ha
  | cons hb _ ih =>
      intro x hx
      rcases List.mem_cons.1 hx with rfl | hx
      · exact ha
      · exact ih (stepB_iff_mem_succB.2 hb).2.1 x hx

theorem walk_of_long {RL : List (List α × List α)} {L : Nat}
    {l : List (List α)} {a b : List α} (h : Walk (succB RL L) l a b) (ha : ¬ a.length ≤ L) :
    l = [a] := by
  cases h with
  | single => rfl
  | cons hb _ =>
      unfold succB at hb; rw [if_neg ha] at hb; exact absurd hb List.not_mem_nil

/-- The search list: endpoints of bounded walks from `a`, with fuel the number of words of
length at most `L`. -/
def reachSet (letters : List α) (RL : List (List α × List α)) (L : Nat) (a : List α) :
    List (List α) :=
  layer (succB RL L) (wordsLE letters L).length a

theorem reachB_of_mem_reachSet {letters : List α} {RL : List (List α × List α)} {L : Nat}
    {a b : List α} (h : b ∈ reachSet letters RL L a) : ReachB RL L a b := by
  obtain ⟨l, hw, _⟩ := mem_layer.1 h
  exact reachB_iff_walk.2 ⟨l, hw⟩

/-- COMP-C3: over a complete enumeration, the search list is exactly the bounded reach set. -/
theorem mem_reachSet {letters : List α} (hall : ∀ x, x ∈ letters)
    {RL : List (List α × List α)} {L : Nat} {a b : List α} :
    b ∈ reachSet letters RL L a ↔ ReachB RL L a b := by
  refine ⟨reachB_of_mem_reachSet, fun h => ?_⟩
  obtain ⟨l, hw⟩ := reachB_iff_walk.1 h
  obtain ⟨l', hw', hnd, _⟩ := hw.nodup_shortcut
  refine mem_layer.2 ⟨l', hw', ?_⟩
  by_cases ha : a.length ≤ L
  · have hsub : ∀ x, x ∈ l' → x ∈ wordsLE letters L :=
      fun x hx => mem_wordsLE_of_length_le hall (walk_nodes_bounded hw' ha x hx)
    exact Nat.le_succ_of_le (nodup_length_le_of_subset hnd hsub)
  · rw [walk_of_long hw' ha]; exact Nat.succ_le_succ (Nat.zero_le _)

/-- The decision procedure for bounded reach. -/
def decideReachB (letters : List α) (RL : List (List α × List α)) (L : Nat)
    (a b : List α) : Bool :=
  decide (b ∈ reachSet letters RL L a)

/-- COMP-C3: bounded reach is decided by the explicit procedure, both ways. -/
theorem decideReachB_iff {letters : List α} (hall : ∀ x, x ∈ letters)
    {RL : List (List α × List α)} {L : Nat} {a b : List α} :
    decideReachB letters RL L a b = true ↔ ReachB RL L a b := by
  unfold decideReachB
  rw [decide_eq_true_iff]
  exact mem_reachSet hall

/-- Inside the bound, the search list holds only listed words. -/
theorem reachSet_subset_wordsLE {letters : List α} (hall : ∀ x, x ∈ letters)
    {RL : List (List α × List α)} {L : Nat} {a : List α} (ha : a.length ≤ L) :
    ∀ x, x ∈ reachSet letters RL L a → x ∈ wordsLE letters L :=
  fun _ hx => mem_wordsLE_of_length_le hall (ReachB.length_le ha (reachB_of_mem_reachSet hx))

/-- The start is inside the bound and no word of the search list has a step leaving the
bound.  The start guard `a.length ≤ L` is part of the test, so a start longer than `L` is
never closed and its verdict is never `unreachable`. -/
def Closed (letters : List α) (RL : List (List α × List α)) (L : Nat) (a : List α) : Prop :=
  a.length ≤ L ∧ ∀ w, w ∈ reachSet letters RL L a → ∀ w', w' ∈ succList RL w → w'.length ≤ L

/-- The closure test as a Boolean. -/
def closedB (letters : List α) (RL : List (List α × List α)) (L : Nat) (a : List α) : Bool :=
  decide (a.length ≤ L) &&
    (reachSet letters RL L a).all fun w => (succList RL w).all fun w' => decide (w'.length ≤ L)

theorem closedB_iff {letters : List α} {RL : List (List α × List α)} {L : Nat} {a : List α} :
    closedB letters RL L a = true ↔ Closed letters RL L a := by
  unfold closedB Closed
  rw [Bool.and_eq_true, List.all_eq_true, decide_eq_true_iff]
  constructor
  · intro h
    refine ⟨h.1, fun w hw w' hw' => ?_⟩
    exact of_decide_eq_true (List.all_eq_true.1 (h.2 w hw) w' hw')
  · intro h
    exact ⟨h.1, fun w hw => List.all_eq_true.2 fun w' hw' => decide_eq_true (h.2 w hw w' hw')⟩

instance (letters : List α) (RL : List (List α × List α)) (L : Nat) (a : List α) :
    Decidable (Closed letters RL L a) :=
  decidable_of_iff _ closedB_iff

theorem exists_of_all_false {γ : Type u} {p : γ → Bool} :
    ∀ {l : List γ}, l.all p = false → ∃ x, x ∈ l ∧ p x = false
  | [], h => by cases h
  | x :: l, h => by
      cases hx : p x with
      | false => exact ⟨x, List.mem_cons_self, hx⟩
      | true =>
          rw [List.all_cons, hx, Bool.true_and] at h
          obtain ⟨y, hy, hpy⟩ := exists_of_all_false h
          exact ⟨y, List.mem_cons_of_mem _ hy, hpy⟩

/-- Verdicts on "is `b` reachable from `a`?". -/
inductive Verdict
  | reachable
  | unreachable
  | boundExceeded
  deriving DecidableEq, Repr

/-- The three-valued bounded decider. -/
def verdict (letters : List α) (RL : List (List α × List α)) (L : Nat) (a b : List α) :
    Verdict :=
  if decideReachB letters RL L a b then .reachable
  else if closedB letters RL L a then .unreachable
  else .boundExceeded

/-- If the search list is closed, every reachable word is on it. -/
theorem closed_reach {letters : List α} (hall : ∀ x, x ∈ letters)
    {RL : List (List α × List α)} {L : Nat} {a : List α}
    (hc : Closed letters RL L a) {b : List α} (h : Reach (inRules RL) a b) :
    b ∈ reachSet letters RL L a := by
  induction h with
  | refl => exact (mem_reachSet hall).2 (ReachB.refl _)
  | @tail x c _ hs ih =>
      have hlen : c.length ≤ L := hc.2 x ih c (mem_succList.2 hs)
      have hx : ReachB RL L a x := reachB_of_mem_reachSet ih
      exact (mem_reachSet hall).2 (ReachB.tail hx ⟨hx.length_le hc.1, hlen, hs⟩)

/-- When the search is closed, reach and bounded reach agree. -/
theorem reach_iff_reachB_of_closed {letters : List α} (hall : ∀ x, x ∈ letters)
    {RL : List (List α × List α)} {L : Nat} {a : List α}
    (hc : Closed letters RL L a) (b : List α) :
    Reach (inRules RL) a b ↔ ReachB RL L a b :=
  ⟨fun h => reachB_of_mem_reachSet (closed_reach hall hc h), ReachB.reach⟩

/-- COMP-C3 verdict: `reachable` is sound. -/
theorem verdict_reachable_sound {letters : List α} {RL : List (List α × List α)} {L : Nat}
    {a b : List α} (h : verdict letters RL L a b = .reachable) : Reach (inRules RL) a b := by
  unfold verdict at h
  cases hd : decideReachB letters RL L a b with
  | true =>
      exact (reachB_of_mem_reachSet (of_decide_eq_true hd)).reach
  | false =>
      rw [hd] at h
      cases hc : closedB letters RL L a <;> rw [hc] at h <;> cases h

/-- COMP-C3 verdict: `unreachable` is sound, at any length, for every start (a start longer
than `L` is never closed, so it never gets this verdict). -/
theorem verdict_unreachable_sound {letters : List α} (hall : ∀ x, x ∈ letters)
    {RL : List (List α × List α)} {L : Nat} {a b : List α}
    (h : verdict letters RL L a b = .unreachable) : ¬ Reach (inRules RL) a b := by
  unfold verdict at h
  cases hd : decideReachB letters RL L a b with
  | true => rw [hd] at h; cases h
  | false =>
      rw [hd] at h
      cases hc : closedB letters RL L a with
      | false => rw [hc] at h; cases h
      | true =>
          intro hr
          have hm := closed_reach hall (closedB_iff.1 hc) hr
          have : decideReachB letters RL L a b = true := decide_eq_true hm
          rw [hd] at this; cases this

/-- COMP-C3 verdict: `boundExceeded` means that the start is longer than `L`, or comes with a
word on the search list and a step from it to a word longer than `L`. -/
theorem verdict_boundExceeded_witness {letters : List α} {RL : List (List α × List α)}
    {L : Nat} {a b : List α} (h : verdict letters RL L a b = .boundExceeded) :
    L < a.length ∨ ∃ w, w ∈ reachSet letters RL L a ∧ ReachB RL L a w ∧
      ∃ w', Step (inRules RL) w w' ∧ L < w'.length := by
  unfold verdict at h
  cases hd : decideReachB letters RL L a b with
  | true => rw [hd] at h; cases h
  | false =>
      rw [hd] at h
      cases hc : closedB letters RL L a with
      | true => rw [hc] at h; cases h
      | false =>
          by_cases ha : a.length ≤ L
          · unfold closedB at hc
            rw [decide_eq_true ha, Bool.true_and] at hc
            obtain ⟨w, hw, hw2⟩ := exists_of_all_false hc
            obtain ⟨w', hw', hlen⟩ := exists_of_all_false hw2
            refine Or.inr ⟨w, hw, reachB_of_mem_reachSet hw, w', mem_succList.1 hw', ?_⟩
            have : ¬ w'.length ≤ L := fun e => by rw [decide_eq_true e] at hlen; cases hlen
            exact Nat.lt_of_not_le this
          · exact Or.inl (Nat.lt_of_not_le ha)

/-! ### Countermodels for the hypotheses of the decision -/

/-- An incomplete enumeration (no letters) with a two-step chain `[true] → [false] → []`. -/
def chainRules : List (List Bool × List Bool) := [([true], [false]), ([false], [])]

/-- Completeness of the alphabet is needed in `decideReachB_iff`: with the empty letter list
the fuel is one and the procedure misses a reach of two steps. -/
theorem decideReachB_needs_complete :
    decideReachB [] chainRules 1 [true] [] = false ∧ ReachB chainRules 1 [true] [] := by
  refine ⟨by decide, ?_⟩
  refine ReachB.tail (b := [false]) (ReachB.tail (b := [true]) (ReachB.refl _)
    ⟨Nat.le_refl 1, Nat.le_refl 1, ?_⟩) ⟨Nat.le_refl 1, Nat.zero_le 1, ?_⟩
  · exact ⟨[], [], [true], [false], List.mem_cons_self, rfl, rfl⟩
  · exact ⟨[], [], [false], [], List.mem_cons_of_mem _ List.mem_cons_self, rfl, rfl⟩

/-- Completeness is needed in `verdict_unreachable_sound`. -/
theorem verdict_unreachable_needs_complete :
    verdict [] chainRules 1 [true] [] = .unreachable ∧ Reach (inRules chainRules) [true] [] :=
  ⟨by decide, decideReachB_needs_complete.2.reach⟩

end Decide

/-! ## C3: a regime reaching every length is closed at no bound -/

section Unbounded

variable {α : Type u} [DecidableEq α]

/-- The regime reaches words longer than every bound (the declared shape of unbounded supply). -/
def UnboundedSupply (RL : List (List α × List α)) (a : List α) : Prop :=
  ∀ L, ∃ w, Reach (inRules RL) a w ∧ L < w.length

/-- A closed search bounds every reachable word. -/
theorem closed_bounds_reach {letters : List α} (hall : ∀ x, x ∈ letters)
    {RL : List (List α × List α)} {L : Nat} {a : List α}
    (hc : Closed letters RL L a) {w : List α} (h : Reach (inRules RL) a w) : w.length ≤ L :=
  ReachB.length_le hc.1 (reachB_of_mem_reachSet (closed_reach hall hc h))

/-- COMP-C3: a regime reaching words of every length from `a` is closed at no bound. -/
theorem not_closed_of_unbounded {letters : List α} (hall : ∀ x, x ∈ letters)
    {RL : List (List α × List α)} {a : List α} (hu : UnboundedSupply RL a)
    (L : Nat) : ¬ Closed letters RL L a := by
  intro hc
  obtain ⟨w, hw, hlen⟩ := hu L
  have := closed_bounds_reach hall hc hw
  omega

/-- At any bound the verdict for such a regime is never `unreachable`. -/
theorem verdict_ne_unreachable_of_unbounded {letters : List α} (hall : ∀ x, x ∈ letters)
    {RL : List (List α × List α)} {a : List α} (hu : UnboundedSupply RL a)
    (L : Nat) (b : List α) :
    verdict letters RL L a b ≠ .unreachable := by
  intro h
  unfold verdict at h
  cases hd : decideReachB letters RL L a b with
  | true => rw [hd] at h; cases h
  | false =>
      rw [hd] at h
      cases hc : closedB letters RL L a with
      | false => rw [hc] at h; cases h
      | true => exact not_closed_of_unbounded hall hu L (closedB_iff.1 hc)

end Unbounded

/-! ### Countermodels: a growing regime closed at a bound below or with too few letters -/

/-- The two letters of `Bool`, listed. -/
def boolLetters : List Bool := [false, true]

theorem boolLetters_complete : ∀ x : Bool, x ∈ boolLetters := by decide

theorem reach_replicate {γ : Type} {x : γ} {RL : List (List γ × List γ)}
    (hr : ([x], [x, x]) ∈ RL) :
    ∀ n, Reach (inRules RL) [x] (List.replicate (n + 1) x)
  | 0 => Reach.refl _
  | n + 1 => by
      refine Reach.tail (reach_replicate hr n) ⟨[], List.replicate n x, [x],
        [x, x], hr, ?_, ?_⟩
      · rfl
      · rfl

/-- Rules: `[true, true] → [false]`, and `[false] → [false, false]`. -/
def growRules : List (List Bool × List Bool) := [([true, true], [false]), ([false], [false, false])]

theorem growRules_unbounded : UnboundedSupply growRules [true, true] := by
  intro L
  refine ⟨List.replicate (L + 1) false, ?_, by rw [List.length_replicate]; omega⟩
  exact Reach.head ⟨[], [], [true, true], [false], List.mem_cons_self, rfl, rfl⟩
    (reach_replicate (List.mem_cons_of_mem _ List.mem_cons_self) L)

/-- Fixture for the start guard: at `L = 1 < |a| = 2` the growing regime has every successor
of its search list inside the bound, so without the start guard in `Closed` its verdict on
the reachable `[false, false]` would be `unreachable`; with the guard it is `boundExceeded`. -/
theorem long_start_grow_verdict :
    UnboundedSupply growRules [true, true] ∧
      (∀ w, w ∈ reachSet boolLetters growRules 1 [true, true] →
        ∀ w', w' ∈ succList growRules w → w'.length ≤ 1) ∧
      ¬ Closed boolLetters growRules 1 [true, true] ∧
      verdict boolLetters growRules 1 [true, true] [false, false] = .boundExceeded ∧
      Reach (inRules growRules) [true, true] [false, false] := by
  refine ⟨growRules_unbounded, ?_, fun hc => absurd hc.1 (by decide), by decide, ?_⟩
  · intro w hw w' hw'
    have hrs : reachSet boolLetters growRules 1 [true, true] = [[true, true]] := by decide
    rw [hrs, List.mem_singleton] at hw
    subst hw
    have hsl : succList growRules [true, true] = [[false]] := by decide
    rw [hsl, List.mem_singleton] at hw'
    subst hw'
    exact Nat.le_refl 1
  · exact Reach.head ⟨[], [], [true, true], [false], List.mem_cons_self, rfl, rfl⟩
      (reach_replicate (List.mem_cons_of_mem _ List.mem_cons_self) 1)

/-- One shrinking rule `[true, true] → [false]`. -/
def shrinkRules : List (List Bool × List Bool) := [([true, true], [false])]

/-- Fixture for the difference from the legacy `succB` (which does not test the source
length): at `L = 1` the start `[true, true]` reaches `[false]` in one step, but that step is
not a bounded step, so there is no bounded reach and the verdict is `boundExceeded`.  The
legacy verdict on this instance is `reachable`. -/
theorem long_start_shrink_verdict :
    verdict boolLetters shrinkRules 1 [true, true] [false] = .boundExceeded ∧
      Reach (inRules shrinkRules) [true, true] [false] ∧
      ¬ ReachB shrinkRules 1 [true, true] [false] := by
  refine ⟨by decide, Reach.single ⟨[], [], [true, true], [false], List.mem_cons_self, rfl, rfl⟩,
    fun h => ?_⟩
  have hd := (decideReachB_iff boolLetters_complete).2 h
  exact absurd hd (by decide)

/-- The start bound is needed in `reachSet_subset_wordsLE`: the start itself is on its
search list. -/
theorem reachSet_subset_needs_bound :
    [true, true] ∈ reachSet boolLetters shrinkRules 1 [true, true] ∧
      [true, true] ∉ wordsLE boolLetters 1 := by
  decide

/-- Rules over `Nat` marks: `[0] → [1]`, `[1] → [2]`, `[2] → [2, 2]`. -/
def growRules3 : List (List Nat × List Nat) :=
  [([0], [1]), ([1], [2]), ([2], [2, 2])]

/-- Completeness of the alphabet is needed in `not_closed_of_unbounded`: with no letters
listed the fuel is one, and the growing regime looks closed at `L = 1 ≥ |a|`. -/
theorem not_closed_needs_complete :
    UnboundedSupply growRules3 [0] ∧ Closed [] growRules3 1 [0] := by
  refine ⟨?_, closedB_iff.1 (by decide)⟩
  intro L
  refine ⟨List.replicate (L + 1) 2, ?_, by rw [List.length_replicate]; omega⟩
  refine Reach.head ⟨[], [], [0], [1], List.mem_cons_self, rfl, rfl⟩
    (Reach.head ⟨[], [], [1], [2], List.mem_cons_of_mem _ List.mem_cons_self, rfl, rfl⟩
      (reach_replicate
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)) L))

/-! ## C4: admission is uncapped; supply drives growth -/

theorem replayE_cons (e : Event) (h : List Event) (base : Regime) :
    replayE (e :: h) base = (stepE base e).bind (fun r => replayE h r) := rfl

/-- COMP-C4: `k` datum admissions raise the data count by `k`. -/
theorem replay_admitDatum_replicate (k : Nat) (base : Regime) :
    replayE (List.replicate k .admitDatum) base = some { base with data := base.data + k } := by
  induction k generalizing base with
  | zero => rfl
  | succ k ih =>
      show replayE (List.replicate k .admitDatum) { base with data := base.data + 1 } = _
      rw [ih]
      show some { base with data := base.data + 1 + k } = some { base with data := base.data + (k + 1) }
      rw [Nat.add_assoc, Nat.add_comm 1 k]

/-- Every number of data is reached from the empty regime. -/
theorem genesis_unbounded_admission (n : Nat) :
    ∃ h : List Event, ∃ r, replayE h emptyRegime = some r ∧ r.data = n :=
  ⟨List.replicate n .admitDatum, _, replay_admitDatum_replicate n emptyRegime, Nat.zero_add n⟩

/-- COMP-C4: no event lowers the data count. -/
theorem stepE_data_mono {r r' : Regime} {e : Event} (h : stepE r e = some r') :
    r.data ≤ r'.data := by
  cases e with
  | supply _ => cases h; exact Nat.le_refl _
  | admitDatum => cases h; exact Nat.le_succ _
  | admitForm a =>
      simp only [stepE] at h
      by_cases c : 1 ≤ a
      · rw [if_pos c] at h; cases h; exact Nat.le_refl _
      · rw [if_neg c] at h; cases h
  | admitInst f args =>
      simp only [stepE] at h
      by_cases c : f < r.forms.length ∧ args.length = r.forms.getD f 0 ∧ (∀ x ∈ args, x < r.data)
      · rw [if_pos c] at h; cases h; exact Nat.le_refl _
      · rw [if_neg c] at h; cases h
  | admitRuleAll f =>
      simp only [stepE] at h
      by_cases c : f < r.forms.length
      · rw [if_pos c] at h; cases h; exact Nat.le_refl _
      · rw [if_neg c] at h; cases h
  | impose i j =>
      simp only [stepE] at h
      by_cases c : i < j ∧ j < r.data
      · rw [if_pos c] at h; cases h; exact Nat.le_refl _
      · rw [if_neg c] at h; cases h

/-- No history lowers the data count. -/
theorem replayE_data_mono : ∀ {h : List Event} {r r' : Regime},
    replayE h r = some r' → r.data ≤ r'.data
  | [], r, r', hr => by cases hr; exact Nat.le_refl _
  | e :: h, r, r', hr => by
      rw [replayE_cons] at hr
      cases hs : stepE r e with
      | none => rw [hs] at hr; cases hr
      | some r1 =>
          rw [hs] at hr
          exact Nat.le_trans (stepE_data_mono hs) (replayE_data_mono hr)

theorem replayE_append (h1 h2 : List Event) (base : Regime) :
    replayE (h1 ++ h2) base = (replayE h1 base).bind (fun r => replayE h2 r) := by
  induction h1 generalizing base with
  | nil => rfl
  | cons e h1 ih =>
      rw [List.cons_append, replayE_cons, replayE_cons]
      cases stepE base e with
      | none => rfl
      | some r => exact ih r

/-- `k` admissions of a unary form append `k` unary forms. -/
theorem replay_admitForm_replicate (k : Nat) (base : Regime) :
    replayE (List.replicate k (.admitForm 1)) base =
      some { base with forms := base.forms ++ List.replicate k 1 } := by
  induction k generalizing base with
  | zero => show some base = _; rw [List.replicate_zero, List.append_nil]
  | succ k ih =>
      show replayE (List.replicate k (.admitForm 1)) { base with forms := base.forms ++ [1] } = _
      rw [ih]
      show some { base with forms := base.forms ++ [1] ++ List.replicate k 1 } = _
      rw [List.append_assoc]; rfl

/-- The diagonal instance admissions of the canonical history. -/
def diagEvents (k : Nat) : List Event := (List.range k).map (fun i => .admitInst i [i])

theorem replay_diag (base : Regime) (m : Nat) (hf : base.forms = List.replicate m 1)
    (hd : m ≤ base.data) (h0 : base.insts = []) :
    ∀ k, k ≤ m → replayE (diagEvents k) base =
      some { base with insts := (List.range k).map (fun i => (i, [i])) } := by
  intro k
  induction k with
  | zero =>
      intro _
      show some base = _
      rw [List.range_zero, List.map_nil, ← h0]
  | succ k ih =>
      intro hk
      unfold diagEvents
      rw [List.range_succ, List.map_append, replayE_append]
      have ih' := ih (Nat.le_of_succ_le hk)
      unfold diagEvents at ih'
      rw [ih']
      show (stepE { base with insts := (List.range k).map (fun i => (i, [i])) }
          (.admitInst k [k])).bind (fun r => replayE [] r) = _
      have hc : k < base.forms.length ∧ [k].length = base.forms.getD k 0 ∧
          (∀ x ∈ [k], x < base.data) := by
        refine ⟨?_, ?_, ?_⟩
        · rw [hf, List.length_replicate]; exact hk
        · rw [hf, getD_replicate_one m k hk]; rfl
        · intro x hx; rw [List.mem_singleton.1 hx]; exact Nat.lt_of_lt_of_le hk hd
      have hnm : (k, [k]) ∉ (List.range k).map (fun i => (i, [i])) :=
        fun hm => Nat.lt_irrefl k (mem_diag.1 hm).1
      simp only [stepE]
      rw [if_pos hc]
      show some { base with insts := insertNew ((List.range k).map (fun i => (i, [i]))) (k, [k]) } = _
      unfold insertNew
      rw [if_neg hnm, List.map_append, List.map_cons, List.map_nil]

/-- The canonical history: `n` datum admissions, `n - 1` unary form admissions and the
diagonal instances `(i, [i])` for `i < n - 1`. -/
def canonicalHistory (n : Nat) : List Event :=
  List.replicate n .admitDatum ++ List.replicate (n - 1) (.admitForm 1) ++ diagEvents (n - 1)

theorem canonicalHistory_length (n : Nat) :
    (canonicalHistory n).length = n + 2 * (n - 1) := by
  unfold canonicalHistory diagEvents
  rw [List.length_append, List.length_append, List.length_replicate, List.length_replicate,
    List.length_map, List.length_range]
  omega

/-- COMP-C1 under the event semantics: replaying the canonical history with `stepE` from the
empty regime reaches the canonical regime, for every `n`. -/
theorem canonicalRegime_replay (n : Nat) :
    replayE (canonicalHistory n) emptyRegime = some (canonicalRegime n) := by
  unfold canonicalHistory
  rw [replayE_append, replayE_append, replay_admitDatum_replicate]
  show (replayE (List.replicate (n - 1) (.admitForm 1))
    (Regime.mk (0 + n) [] [] [] [])).bind _ = _
  rw [replay_admitForm_replicate]
  show replayE (diagEvents (n - 1))
    (Regime.mk (0 + n) ([] ++ List.replicate (n - 1) 1) [] [] []) = _
  rw [replay_diag _ (n - 1) rfl (by show n - 1 ≤ 0 + n; omega) rfl (n - 1) (Nat.le_refl _)]
  show some (Regime.mk (0 + n) ([] ++ List.replicate (n - 1) 1)
    ((List.range (n - 1)).map (fun i => (i, [i]))) [] []) = _
  rw [Nat.zero_add, List.nil_append]; rfl

/-- The exact step of the demand accounting: with `d ≤ s` the subtraction is exact. -/
theorem supply_step_exact {s d b : Nat} (hd : d ≤ s) (hb : d ≤ b) : s - d + b = s + (b - d) := by
  omega

/-- Countermodel: without `d ≤ s` the step is not exact (`s = 0`, `d = b = 1`). -/
theorem supply_step_needs_discharge_bound : ¬ ((0 : Nat) - 1 + 1 = 0 + (1 - 1)) := by
  decide

/-- Countermodel: without `d ≤ b` the step is not exact (`s = 2`, `d = 1`, `b = 0`). -/
theorem supply_step_needs_births_cover : ¬ ((2 : Nat) - 1 + 0 = 2 + (0 - 1)) := by
  decide

/-- COMP-C4: if every round has more births than discharges, `s n ≥ s 0 + n`.  The births are
an input.  The legacy hypothesis `d n ≤ s n` is not needed under truncated subtraction. -/
theorem supply_growth (s d b : Nat → Nat) (hs : ∀ n, s (n + 1) = s n - d n + b n)
    (hb : ∀ n, d n < b n) : ∀ n, s 0 + n ≤ s n := by
  intro n
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih =>
      have h1 := hs n
      have h3 := hb n
      omega

/-- Countermodel: `d n < b n` is needed; with no births and no discharges the count stays. -/
theorem supply_growth_needs_births :
    ¬ ∀ (s d b : Nat → Nat), (∀ n, s (n + 1) = s n - d n + b n) → ∀ n, s 0 + n ≤ s n := by
  intro h
  have := h (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => rfl) 1
  exact absurd this (by decide)

end OmegaCodex.Computation.WordRewriting
