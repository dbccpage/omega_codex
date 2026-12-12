import WitnessedDifference.AdditiveReachContainment
import WitnessedDifference.IdentificationObstruction
import Aleph.«1.1.0.0.124.ObstructionReadings»

/-!
Absorbed from `fm/lean/AnomalonCosmos/WitnessedDifference/H3SeedBaseSecond.lean` at `4d1e6e58264779eabeadda9fa27fa1a9e8c8d2f4`.
Declarations keep their statements. Imports of retired modules name the current owner.
-/


/-!
# Base and second seeds: census, cost, answers, carrying maps

Pin: `dbccpage/H3V7N5QF` commit `e38945d146faaa2c60dcae96cb6b6c6c5123bf38`.

Source paths accounted for:
* `lean4/H3V7N5QF/Basic.lean`, `lean4/H3V7N5QF/Cost.lean`, `lean4/H3V7N5QF/Paths.lean`,
  `lean4/H3V7N5QF/Answers.lean`, `lean4/H3V7N5QF/Finite.lean`
* `paper/paper.md`, `paper/claim_ledger.md`
* `code/xry/orbits.py`, `code/xry/cost.py`, `code/xry/explore.py`, `code/xry/changes.py`,
  `code/xry/state.py`, `code/xry/follows.py`, `code/xry/evidence.py`
* `evidence/summary.json`, `evidence/counts.csv`
* `lean4/Second/Cost.lean`, `lean4/Second/Rename.lean`, `lean4/Second/Carry.lean`,
  `lean4/Second/Step.lean`, `lean4/Second/Answers.lean`
* `paper/second/paper.md`, `paper/second/claim_ledger.md`
* `code/second/reach.py`, `code/second/cost.py`, `code/second/changes.py`,
  `code/second/explore.py`, `code/second/evidence.py`
* `evidence/second/summary.json`, `evidence/second/reach_bound3_anchored_without_bra.csv`,
  `evidence/second/reach_bound3_anchored_with_bra.csv`,
  `evidence/second/reach_bound3_free_without_bra.csv`,
  `evidence/second/reach_bound3_free_with_bra.csv`

Live modules cited and not edited: `IdentificationObstruction` (DER-87),
`ObstructionReadings`, `AdditiveReachContainment`, `CarryingMapObstruction` (DER-147).

Each theorem carries one layer in its docstring. A lower bound states its task, comparison
class, and cost measure in the comment immediately above the theorem. The orbit census, the
explored-round cost check, the answer totals, and the bound-3 pair search are performed
witnessing in `code/rust/checks/checks_g10/src/h3_close_base_second.rs`, called from
`code/rust/checks/checks_g10/tests/h3_seed_base_second.rs`. Each proof is closed.
-/

set_option autoImplicit false

namespace WitnessedDifference.H3SeedBaseSecond

/-! ## Formal distinction: what is given -/

section Distinction

open IdentificationObstruction (Legal)

/-- Layer: formal distinction. `arb` in a legal asserting forces the two terms apart. -/
theorem given_distinct {T : Type} {R : T → T → Prop} (h : Legal R) {a b : T}
    (hab : R a b) : a ≠ b := by
  intro e
  subst e
  exact h a hab

/-- Layer: formal distinction. `bra` is not refuted: a legal asserting has both directions. -/
theorem bra_not_refuted :
    ∃ R : Bool → Bool → Prop, Legal R ∧ R false true ∧ R true false :=
  ⟨fun x y => x ≠ y, fun _ hx => hx rfl, Bool.false_ne_true, Ne.symm Bool.false_ne_true⟩

/-- Layer: formal distinction. `bra` is not derived: a legal asserting has `arb` alone. -/
theorem bra_not_derived :
    ∃ R : Bool → Bool → Prop, Legal R ∧ R false true ∧ ¬ R true false :=
  ⟨fun x y => x = false ∧ y = true, fun x hx => by
      cases x
      · exact Bool.false_ne_true hx.2
      · exact Ne.symm Bool.false_ne_true hx.1,
    ⟨rfl, rfl⟩, fun h => Ne.symm Bool.false_ne_true h.1⟩

/-- Layer: formal distinction. On the two given terms, a legal asserting that contains
`arb` is `arb` alone or both directions. -/
theorem two_states_on_given_terms (R : Bool → Bool → Prop) (h : Legal R)
    (hab : R false true) [Decidable (R true false)] :
    (∀ x y, R x y ↔ (x = false ∧ y = true)) ∨ (∀ x y, R x y ↔ x ≠ y) := by
  by_cases hba : R true false
  · refine Or.inr (fun x y => ?_)
    cases x <;> cases y
    · exact ⟨fun hr => absurd hr (h false), fun hne => absurd rfl hne⟩
    · exact ⟨fun _ => Bool.false_ne_true, fun _ => hab⟩
    · exact ⟨fun _ => Ne.symm Bool.false_ne_true, fun _ => hba⟩
    · exact ⟨fun hr => absurd hr (h true), fun hne => absurd rfl hne⟩
  · refine Or.inl (fun x y => ?_)
    cases x <;> cases y
    · exact ⟨fun hr => absurd hr (h false), fun hxy => False.elim (Bool.false_ne_true hxy.2)⟩
    · exact ⟨fun _ => ⟨rfl, rfl⟩, fun _ => hab⟩
    · exact ⟨fun hr => absurd hr hba, fun hxy => False.elim ((Ne.symm Bool.false_ne_true) hxy.1)⟩
    · exact ⟨fun hr => absurd hr (h true), fun hxy => False.elim (Bool.false_ne_true hxy.1.symm)⟩

/-- Layer: formal distinction. The two assertings on the given terms differ. -/
theorem two_states_differ :
    ¬ (∀ x y : Bool, (x = false ∧ y = true) ↔ x ≠ y) := by
  intro h
  have htf : true = false ∧ false = true :=
    (h true false).2 (Ne.symm Bool.false_ne_true)
  exact Bool.false_ne_true htf.1.symm

/-- Layer: formal distinction. If asserting passed on, `bra` could not be asserted. -/
theorem passing_on_refutes_bra {T : Type} {R : T → T → Prop} (h : Legal R)
    (pass : ∀ x y z, R x y → R y z → R x z) {a b : T} (hab : R a b) : ¬ R b a :=
  fun hba => h a (pass a b a hab hba)

open IdentificationObstruction (merge)

/-- Layer: formal distinction. An identification keeps every term other than `v`. -/
theorem merge_of_ne {u v x : Nat} (h : x ≠ v) : merge u v x = x := by
  unfold merge
  rw [if_neg h]

end Distinction

/-! ## Answer tables on the listed carrier -/

section Answers

open ObstructionReadings
open ObstructionReadings.St
open IdentificationObstruction (merge merge_self_left merge_self_right)

/-- Same listed content: membership of terms and of assertions, and the two names. -/
def SameContent (s t : St) : Prop :=
  (∀ z, z ∈ s.T ↔ z ∈ t.T) ∧ (∀ p, p ∈ s.A ↔ p ∈ t.A) ∧ s.a = t.a ∧ s.b = t.b

private theorem not_mem_remove_self (s : St) (p : Nat × Nat) : p ∉ (s.remove p).A := by
  intro h
  obtain ⟨_, hd⟩ := List.mem_filter.1 h
  rw [decide_eq_false (fun hne : p ≠ p => hne rfl)] at hd
  cases hd

private theorem not_mem_remove_absent {s : St} {p q : Nat × Nat} (h : p ∉ s.A) :
    p ∉ (s.remove q).A :=
  fun hm => h (List.mem_filter.1 hm).1

private theorem mem_remove_of_ne {s : St} {p q : Nat × Nat} (hp : p ∈ s.A) (hne : p ≠ q) :
    p ∈ (s.remove q).A :=
  List.mem_filter.2 ⟨hp, decide_eq_true hne⟩

/-- Layer: operational specification. Removing the one blocking assertion and then
identifying is two unobstructed changes. -/
theorem remove_answer_one_way {s : St} {u v : Nat} (hu : u ∈ s.T) (hv : v ∈ s.T)
    (hne : u ≠ v) (huv : (u, v) ∈ s.A) (hvu : (v, u) ∉ s.A) :
    Reach17 s ((s.remove (u, v)).identify u v) 2 := by
  have hclear : (u, v) ∉ (s.remove (u, v)).A ∧ (v, u) ∉ (s.remove (u, v)).A :=
    ⟨not_mem_remove_self s (u, v), not_mem_remove_absent hvu⟩
  exact Reach17.step
    (Reach17.step Reach17.refl (Step17.remove (u, v) huv) (fun h => h))
    (Step17.identify u v hu hv hne) (fun h => h.elim hclear.1 hclear.2)

/-- Layer: operational specification. Removing both blocking assertions and then
identifying is three unobstructed changes. -/
theorem remove_answer_two_way {s : St} {u v : Nat} (hu : u ∈ s.T) (hv : v ∈ s.T)
    (hne : u ≠ v) (huv : (u, v) ∈ s.A) (hvu : (v, u) ∈ s.A) :
    Reach17 s (((s.remove (u, v)).remove (v, u)).identify u v) 3 := by
  have hvu' : (v, u) ∈ (s.remove (u, v)).A :=
    mem_remove_of_ne hvu (fun h => hne (congrArg Prod.fst h).symm)
  let mid := (s.remove (u, v)).remove (v, u)
  have h1 : (u, v) ∉ mid.A := not_mem_remove_absent (not_mem_remove_self s (u, v))
  have h2 : (v, u) ∉ mid.A := not_mem_remove_self (s.remove (u, v)) (v, u)
  exact Reach17.step
    (Reach17.step
      (Reach17.step Reach17.refl (Step17.remove (u, v) huv) (fun h => h))
      (Step17.remove (v, u) hvu') (fun h => h))
    (Step17.identify u v hu hv hne) (fun h => h.elim h1 h2)

private theorem filter_drop_head {t : Nat} {T : List Nat} :
    (t :: T).filter (fun z => decide (z ≠ t)) = T.filter (fun z => decide (z ≠ t)) := by
  rw [List.filter_cons]
  have hnot : ¬ (decide (t ≠ t) = true) := by
    rw [decide_eq_false (fun h : t ≠ t => h rfl)]
    exact Bool.false_ne_true
  rw [if_neg hnot]

private theorem filter_skip_absent {t : Nat} {T : List Nat} (h : t ∉ T) :
    T.filter (fun z => decide (z ≠ t)) = T := by
  induction T with
  | nil => rfl
  | cons x xs ih =>
    have hx : x ≠ t := fun e => h (e ▸ List.mem_cons_self)
    rw [List.filter_cons, if_pos (decide_eq_true hx), ih (fun hm => h (List.mem_cons_of_mem _ hm))]

private theorem map_id_of {l : List (Nat × Nat)} {f : Nat × Nat → Nat × Nat}
    (h : ∀ p, p ∈ l → f p = p) : l.map f = l := by
  induction l with
  | nil => rfl
  | cons p ps ih =>
    rw [List.map_cons, h p List.mem_cons_self, ih (fun q hq => h q (List.mem_cons_of_mem _ hq))]

private theorem merge_fixes_pair {x t a b : Nat} (ha : a ≠ t) (hb : b ≠ t) :
    mergePair x t (a, b) = (a, b) := by
  unfold mergePair
  rw [merge_of_ne ha, merge_of_ne hb]

private theorem ends_ne_of_wf {s : St} (hs : s.WF) {p : Nat × Nat} (hp : p ∈ s.A) (t : Nat)
    (ht : t ∉ s.T) : p.1 ≠ t ∧ p.2 ≠ t :=
  ⟨fun e => ht (e ▸ (hs.1 p hp).1), fun e => ht (e ▸ (hs.1 p hp).2)⟩

private theorem name_ne_of_wf {s : St} (hs : s.WF) {t : Nat} (ht : t ∉ s.T) :
    s.a ≠ t ∧ s.b ≠ t :=
  ⟨fun e => ht (e ▸ hs.2.1), fun e => ht (e ▸ hs.2.2)⟩

private theorem dedup_cons_fresh {p : Nat × Nat} {l : List (Nat × Nat)}
    (hp : p ∉ l) (hl : l.Nodup) : dedup (p :: l) = p :: l := by
  have e : dedup (p :: l) = if p ∈ dedup l then dedup l else p :: dedup l := rfl
  rw [e, dedup_of_nodup hl, if_neg hp]

private theorem merge_lands_on {u v x : Nat} (h : merge u v x = u) (hne : u ≠ v) :
    x = u ∨ x = v := by
  by_cases hv : x = v
  · exact Or.inr hv
  · exact Or.inl ((merge_of_ne hv).symm.trans h)

private theorem pair_to_uu {u v x y : Nat} (hne : u ≠ v)
    (hx : merge u v x = u) (hy : merge u v y = u) :
    (x = u ∧ y = u) ∨ (x = u ∧ y = v) ∨ (x = v ∧ y = u) ∨ (x = v ∧ y = v) := by
  rcases merge_lands_on hx hne with hx | hx <;> rcases merge_lands_on hy hne with hy | hy
  · exact Or.inl ⟨hx, hy⟩
  · exact Or.inr (Or.inl ⟨hx, hy⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨hx, hy⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨hx, hy⟩))

/-- Layer: operational specification. Removing the obstruction, then identifying, has the
same terms, assertions, and names as identifying and then removing the loop that appears. -/
theorem remove_obstruction_first_or_last {s : St} (hs : LoopFree s) (u v : Nat)
    (hne : u ≠ v) :
    SameContent (((s.remove (u, v)).remove (v, u)).identify u v)
      ((s.identify u v).remove (u, u)) := by
  refine ⟨fun z => Iff.rfl, ?_, rfl, rfl⟩
  intro p
  constructor
  · intro hp
    dsimp [St.identify] at hp
    rw [mem_dedup, List.mem_map] at hp
    obtain ⟨q, hq, he⟩ := hp
    obtain ⟨hq1, hvu⟩ := List.mem_filter.1 hq
    obtain ⟨hq0, huv⟩ := List.mem_filter.1 hq1
    have hquv : q ≠ (u, v) := of_decide_eq_true huv
    have hqvu : q ≠ (v, u) := of_decide_eq_true hvu
    have hp_ne : p ≠ (u, u) := by
      intro e
      have hx : merge u v q.1 = u := (congrArg Prod.fst he).trans (congrArg Prod.fst e)
      have hy : merge u v q.2 = u := (congrArg Prod.snd he).trans (congrArg Prod.snd e)
      rcases pair_to_uu hne hx hy with h | h | h | h
      · have hq : (q.1, q.2) ∈ s.A := by cases q; exact hq0
        rw [h.1, h.2] at hq
        exact hs u hq
      · have hq : q = (q.1, q.2) := by cases q; rfl
        rw [h.1, h.2] at hq
        exact hquv hq
      · have hq : q = (q.1, q.2) := by cases q; rfl
        rw [h.1, h.2] at hq
        exact hqvu hq
      · have hq : (q.1, q.2) ∈ s.A := by cases q; exact hq0
        rw [h.1, h.2] at hq
        exact hs v hq
    exact List.mem_filter.2 ⟨mem_dedup.2 (List.mem_map.2 ⟨q, hq0, he⟩), decide_eq_true hp_ne⟩
  · intro hp
    obtain ⟨hm, hd⟩ := List.mem_filter.1 hp
    have hp_ne : p ≠ (u, u) := of_decide_eq_true hd
    dsimp [St.identify] at hm
    rw [mem_dedup, List.mem_map] at hm
    obtain ⟨q, hq, he⟩ := hm
    have hquv : q ≠ (u, v) := by
      intro e
      apply hp_ne
      rw [← he, e]
      unfold mergePair
      rw [merge_self_left, merge_self_right]
    have hqvu : q ≠ (v, u) := by
      intro e
      apply hp_ne
      rw [← he, e]
      unfold mergePair
      rw [merge_self_right, merge_self_left]
    exact mem_dedup.2 (List.mem_map.2
      ⟨q, List.mem_filter.2 ⟨List.mem_filter.2 ⟨hq, decide_eq_true hquv⟩, decide_eq_true hqvu⟩, he⟩)

/-- Layer: operational specification. The build `x r t` with `t` new is two unobstructed
changes. -/
theorem build_answer {s : St} {x t : Nat} (hs : s.WF) (hx : x ∈ s.T) (ht : t ∉ s.T) :
    Reach17 s ((s.addTerm t).addAssertion x t) 2 := by
  have hxt : x ≠ t := fun e => ht (e ▸ hx)
  have hx' : x ∈ (s.addTerm t).T := List.mem_cons_of_mem _ hx
  have ht' : t ∈ (s.addTerm t).T := List.mem_cons_self
  have hnew : (x, t) ∉ (s.addTerm t).A := fun h => ht (hs.1 _ h).2
  exact Reach17.step
    (Reach17.step Reach17.refl (Step17.addTerm t ht) (fun h => h))
    (Step17.addAssertion x t hx' ht' hnew) hxt

/-- Layer: operational specification. The build `t r x` with `t` new is two unobstructed
changes. -/
theorem build_answer_reverse {s : St} {x t : Nat} (hs : s.WF) (hx : x ∈ s.T) (ht : t ∉ s.T) :
    Reach17 s ((s.addTerm t).addAssertion t x) 2 := by
  have hxt : t ≠ x := fun e => ht (e ▸ hx)
  have hx' : x ∈ (s.addTerm t).T := List.mem_cons_of_mem _ hx
  have ht' : t ∈ (s.addTerm t).T := List.mem_cons_self
  have hnew : (t, x) ∉ (s.addTerm t).A := fun h => ht (hs.1 _ h).1
  exact Reach17.step
    (Reach17.step Reach17.refl (Step17.addTerm t ht) (fun h => h))
    (Step17.addAssertion t x ht' hx' hnew) hxt

private theorem fixed_map {s : St} (hs : s.WF) {x t : Nat} (ht : t ∉ s.T) :
    s.A.map (mergePair x t) = s.A :=
  map_id_of (fun p hp => merge_fixes_pair (ends_ne_of_wf hs hp t ht).1 (ends_ne_of_wf hs hp t ht).2)

/-- Layer: operational specification. Identifying the built term back with `x` restores the
terms, the assertions, and the names of adding `x r x`. -/
theorem build_gives_back {s : St} {x t : Nat} (hs : s.WF) (hx : x ∈ s.T) (ht : t ∉ s.T) :
    SameContent (((s.addTerm t).addAssertion x t).identify x t) (s.addAssertion x x) := by
  have hnames := name_ne_of_wf hs ht
  refine ⟨?_, ?_, merge_of_ne hnames.1, merge_of_ne hnames.2⟩
  · intro z
    show z ∈ ((t :: s.T).filter (fun w => decide (w ≠ t))) ↔ z ∈ s.T
    rw [filter_drop_head, filter_skip_absent ht]
  · intro p
    show p ∈ dedup (((x, t) :: s.A).map (mergePair x t)) ↔ p ∈ (x, x) :: s.A
    rw [List.map_cons, fixed_map hs ht]
    have : mergePair x t (x, t) = (x, x) := by
      unfold mergePair
      rw [merge_self_left, merge_self_right]
    rw [this, mem_dedup]

/-- Layer: operational specification. Under no repeated listing and a fresh loop, identifying
the built term back equals adding `x r x` as lists. -/
theorem build_gives_back_listed {s : St} {x t : Nat} (hs : s.WF) (hn : s.Nodup)
    (hx : x ∈ s.T) (ht : t ∉ s.T) (hloop : (x, x) ∉ s.A) :
    ((s.addTerm t).addAssertion x t).identify x t = s.addAssertion x x := by
  have hnames := name_ne_of_wf hs ht
  have hT : (t :: s.T).filter (fun z => decide (z ≠ t)) = s.T := by
    rw [filter_drop_head, filter_skip_absent ht]
  have hfix : ((x, t) :: s.A).map (mergePair x t) = (x, x) :: s.A := by
    rw [List.map_cons, fixed_map hs ht]
    unfold mergePair
    rw [merge_self_left, merge_self_right]
  have hA : dedup (((x, t) :: s.A).map (mergePair x t)) = (x, x) :: s.A := by
    rw [hfix, dedup_cons_fresh hloop hn.2]
  have ha : merge x t s.a = s.a := merge_of_ne hnames.1
  have hb : merge x t s.b = s.b := merge_of_ne hnames.2
  change (⟨(t :: s.T).filter (fun z => decide (z ≠ t)),
      dedup (((x, t) :: s.A).map (mergePair x t)), merge x t s.a, merge x t s.b⟩ : St) =
    ⟨s.T, (x, x) :: s.A, s.a, s.b⟩
  rw [hT, hA, ha, hb]

/-- Layer: operational specification. The reverse build, identified back, has the content of
adding `x r x`. -/
theorem build_reverse_gives_back {s : St} {x t : Nat} (hs : s.WF) (hx : x ∈ s.T)
    (ht : t ∉ s.T) :
    SameContent (((s.addTerm t).addAssertion t x).identify x t) (s.addAssertion x x) := by
  have hnames := name_ne_of_wf hs ht
  refine ⟨?_, ?_, merge_of_ne hnames.1, merge_of_ne hnames.2⟩
  · intro z
    show z ∈ ((t :: s.T).filter (fun w => decide (w ≠ t))) ↔ z ∈ s.T
    rw [filter_drop_head, filter_skip_absent ht]
  · intro p
    show p ∈ dedup (((t, x) :: s.A).map (mergePair x t)) ↔ p ∈ (x, x) :: s.A
    rw [List.map_cons, fixed_map hs ht, mem_dedup, List.mem_cons, List.mem_cons]
    have : mergePair x t (t, x) = (x, x) := by
      unfold mergePair
      rw [merge_self_right, merge_self_left]
    rw [this]

/-- Layer: operational specification. With no repeats and a fresh loop, the reverse build
identified back equals adding `x r x` as lists. -/
theorem build_reverse_gives_back_listed {s : St} {x t : Nat} (hs : s.WF) (hn : s.Nodup)
    (hx : x ∈ s.T) (ht : t ∉ s.T) (hloop : (x, x) ∉ s.A) :
    ((s.addTerm t).addAssertion t x).identify x t = s.addAssertion x x := by
  have hnames := name_ne_of_wf hs ht
  have hT : (t :: s.T).filter (fun z => decide (z ≠ t)) = s.T := by
    rw [filter_drop_head, filter_skip_absent ht]
  have hfix : ((t, x) :: s.A).map (mergePair x t) = (x, x) :: s.A := by
    rw [List.map_cons, fixed_map hs ht]
    unfold mergePair
    rw [merge_self_right, merge_self_left]
  have hA : dedup (((t, x) :: s.A).map (mergePair x t)) = (x, x) :: s.A := by
    rw [hfix, dedup_cons_fresh hloop hn.2]
  change (⟨(t :: s.T).filter (fun z => decide (z ≠ t)),
      dedup (((t, x) :: s.A).map (mergePair x t)), merge x t s.a, merge x t s.b⟩ : St) =
    ⟨s.T, (x, x) :: s.A, s.a, s.b⟩
  rw [hT, hA, merge_of_ne hnames.1, merge_of_ne hnames.2]

/-- Layer: operational specification. A legal state whose image under a map that fixes the
old terms asserts `x r x` has a new assertion mentioning a term that was not there. -/
theorem build_needs_term_and_assertion {s g : St} (hs : s.WF) (hg : LoopFree g)
    (q : Nat → Nat) (hq : ∀ t, t ∈ s.T → q t = t) {x : Nat}
    (himg : (x, x) ∈ g.A.map (renamePair q)) :
    ∃ p, p ∈ g.A ∧ p ∉ s.A ∧ (p.1 ∉ s.T ∨ p.2 ∉ s.T) := by
  obtain ⟨p, hp, he⟩ := List.mem_map.1 himg
  cases p with
  | mk y z =>
    have hy : q y = x := congrArg Prod.fst he
    have hz : q z = x := congrArg Prod.snd he
    have hyz : y ≠ z := by
      intro e
      exact hg y (e ▸ hp)
    have hout : y ∉ s.T ∨ z ∉ s.T := by
      by_cases hym : y ∈ s.T
      · by_cases hzm : z ∈ s.T
        · exact absurd
            ((hq y hym).symm.trans (hy.trans (hz.symm.trans (hq z hzm)))) hyz
        · exact Or.inr hzm
      · exact Or.inl hym
    refine ⟨(y, z), hp, ?_, hout⟩
    intro hmem
    rcases hout with h | h
    · exact h (hs.1 _ hmem).1
    · exact h (hs.1 _ hmem).2

end Answers

/-! ## Cost and carrying on the bounded Bool carrier -/

section Cost

open AdditiveReachContainment
open IdentificationObstruction (merge merge_self_left merge_self_right merge_eq_merge)

def offB (A : Nat → Nat → Bool) (v x y : Nat) : Bool :=
  (A x y && !(decide (x = v))) && !(decide (y = v))

def c1B (A : Nat → Nat → Bool) (u v x y : Nat) : Bool :=
  decide (x = u) && (!(decide (y = v)) && A v y)

def c2B (A : Nat → Nat → Bool) (u v x y : Nat) : Bool :=
  decide (y = u) && (!(decide (x = v)) && A x v)

def c3B (A : Nat → Nat → Bool) (u v x y : Nat) : Bool :=
  (decide (x = u) && decide (y = u)) && A v v

def imgB (A : Nat → Nat → Bool) (u v x y : Nat) : Bool :=
  ((offB A v x y || c1B A u v x y) || c2B A u v x y) || c3B A u v x y

def identifyB (s : St) (u v : Nat) : St where
  T := fun i => if i = v then false else s.T i
  A := fun x y => imgB s.A u v x y
  a := merge u v s.a
  b := merge u v s.b

def removeA (s : St) (x y : Nat) : St where
  T := s.T
  A := fun i j => if i = x ∧ j = y then false else s.A i j
  a := s.a
  b := s.b

def Named (s : St) : Prop := s.T s.a = true ∧ s.T s.b = true

def NamesIn (N : Nat) (s : St) : Prop := s.a < N ∧ s.b < N

def lostA (s : St) : Nat :=
  if s.a = s.b then 2 else if s.A s.a s.b = true then 0 else 1

def lostB (s : St) : Nat :=
  if s.a = s.b then 3 else
    (if s.A s.a s.b = true then 0 else 1) + (if s.A s.b s.a = true then 0 else 1)

def costA (N : Nat) (s : St) : Nat := size N s + 2 * lostA s

def costB (N : Nat) (s : St) : Nat := size N s + 2 * lostB s

inductive BStep (N : Nat) : St → St → Prop where
  | ofAdd (s t : St) : Step N s t → BStep N s t
  | ofRemove (s : St) (x y : Nat) (hx : x < N) (hy : y < N) (hA : s.A x y = true) :
      BStep N s (removeA s x y)
  | ofIdentify (s : St) (u v : Nat) (hu : u < N) (hv : v < N)
      (htu : s.T u = true) (htv : s.T v = true) (hne : u ≠ v)
      (huv : s.A u v = false) (hvu : s.A v u = false) :
      BStep N s (identifyB s u v)

inductive SStep (N : Nat) : St → St → Prop where
  | ofAdd (s t : St) : Step N s t → SStep N s t
  | ofIdentify (s : St) (u v : Nat) (hu : u < N) (hv : v < N)
      (htu : s.T u = true) (htv : s.T v = true) (hne : u ≠ v)
      (huv : s.A u v = false) (hvu : s.A v u = false) :
      SStep N s (identifyB s u v)

inductive IdStep (N : Nat) : St → St → Prop where
  | ofIdentify (s : St) (u v : Nat) (hu : u < N) (hv : v < N)
      (htu : s.T u = true) (htv : s.T v = true) (hne : u ≠ v)
      (huv : s.A u v = false) (hvu : s.A v u = false) :
      IdStep N s (identifyB s u v)

abbrev BReach (N : Nat) : St → St → Nat → Prop := Chain (BStep N)

abbrev SReach (N : Nat) : St → St → Nat → Prop := Chain (SStep N)

abbrev IdReach (N : Nat) : St → St → Nat → Prop := Chain (IdStep N)

def bGivenA : St := ⟨fun i => decide (i < 2), fun x y => decide (x = 0 ∧ y = 1), 0, 1⟩

def bGivenB : St :=
  ⟨fun i => decide (i < 2), fun x y => decide ((x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 0)), 0, 1⟩

def bOnlyBa : St := ⟨fun i => decide (i < 2), fun x y => decide (x = 1 ∧ y = 0), 0, 1⟩

def bCleared : St := ⟨fun i => decide (i < 2), fun _ _ => false, 0, 1⟩

def bOne : St := ⟨fun i => decide (i = 0), fun _ _ => false, 0, 0⟩

structure Carries (q : Nat → Nat) (s t : St) : Prop where
  terms : ∀ x, s.T x = true → t.T (q x) = true
  asserted : ∀ x y, s.A x y = true → t.A (q x) (q y) = true
  name_a : q s.a = t.a
  name_b : q s.b = t.b

def InjectiveOn (N : Nat) (q : Nat → Nat) (s : St) : Prop :=
  ∀ x y, x < N → y < N → s.T x = true → s.T y = true → q x = q y → x = y

def push (N : Nat) (q : Nat → Nat) (s : St) : St where
  T := fun j => anyLt (fun i => s.T i && decide (q i = j)) N
  A := fun j k =>
    anyLt (fun i => anyLt (fun r => s.A i r && decide (q i = j) && decide (q r = k)) N) N
  a := q s.a
  b := q s.b

def collides (N : Nat) (q : Nat → Nat) (s : St) : Bool :=
  anyLt (fun x => s.T x &&
    anyLt (fun y => s.T y && decide (x < y) && decide (q x = q y)) N) N

structure Pres (N : Nat) (π ρ : Nat → Nat) : Prop where
  fwd : ∀ i, i < N → π i < N
  inv : ∀ i, i < N → ρ i < N
  left : ∀ i, ρ (π i) = i
  right : ∀ i, π (ρ i) = i

def swap (p q x : Nat) : Nat := if x = p then q else if x = q then p else x

def place (a b x : Nat) : Nat := swap 0 a (swap 1 (swap 0 a b) x)

def unplace (a b x : Nat) : Nat := swap 1 (swap 0 a b) (swap 0 a x)

def renameN (N : Nat) (π : Nat → Nat) (s : St) : St where
  T := fun j => anyLt (fun i => s.T i && decide (π i = j)) N
  A := fun j k =>
    anyLt (fun i => anyLt (fun r => s.A i r && decide (π i = j) && decide (π r = k)) N) N
  a := π s.a
  b := π s.b

private theorem cnt_zero {n : Nat} : cnt (fun _ => 0) n = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    show cnt (fun _ => 0) n + 0 = 0
    rw [ih]

private theorem cnt_add (f g : Nat → Nat) (n : Nat) :
    cnt (fun i => f i + g i) n = cnt f n + cnt g n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    show cnt (fun i => f i + g i) n + (f n + g n) = cnt f n + f n + (cnt g n + g n)
    rw [ih]
    omega

private theorem cnt2_add (f g : Nat → Nat → Nat) (n m : Nat) :
    cnt2 (fun i j => f i j + g i j) n m = cnt2 f n m + cnt2 g n m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    show cnt2 (fun i j => f i j + g i j) n m + cnt (fun j => f m j + g m j) n =
      (cnt2 f n m + cnt (f m) n) + (cnt2 g n m + cnt (g m) n)
    rw [ih, cnt_add]
    omega

private theorem cnt2_add3 (f1 f2 f3 : Nat → Nat → Nat) (n m : Nat) :
    cnt2 (fun i j => f1 i j + f2 i j + f3 i j) n m =
      cnt2 f1 n m + cnt2 f2 n m + cnt2 f3 n m := by
  have hsum := cnt2_add f1 (fun i j => f2 i j + f3 i j) n m
  have htail := cnt2_add f2 f3 n m
  have ha : ∀ i j, f1 i j + f2 i j + f3 i j = f1 i j + (f2 i j + f3 i j) := by
    intro i j
    omega
  rw [cnt2_congr (fun i j _ _ => ha i j), hsum, htail]
  omega

private theorem cnt2_add4 (f1 f2 f3 f4 : Nat → Nat → Nat) (n m : Nat) :
    cnt2 (fun i j => f1 i j + f2 i j + f3 i j + f4 i j) n m =
      cnt2 f1 n m + cnt2 f2 n m + cnt2 f3 n m + cnt2 f4 n m := by
  have hsum := cnt2_add f1 (fun i j => f2 i j + f3 i j + f4 i j) n m
  have htail := cnt2_add3 f2 f3 f4 n m
  have ha : ∀ i j, f1 i j + f2 i j + f3 i j + f4 i j =
      f1 i j + (f2 i j + f3 i j + f4 i j) := by
    intro i j
    omega
  rw [cnt2_congr (fun i j _ _ => ha i j), hsum, htail]
  omega

private theorem cnt2_as_cnt (g : Nat → Nat → Nat) (n m : Nat) :
    cnt2 g n m = cnt (fun i => cnt (g i) n) m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    show cnt2 g n m + cnt (g m) n = cnt (fun i => cnt (g i) n) m + cnt (g m) n
    rw [ih]

private theorem cnt2_zero (n m : Nat) : cnt2 (fun _ _ => 0) n m = 0 := by
  induction m with
  | zero => rfl
  | succ m ih =>
    show cnt2 (fun _ _ => 0) n m + cnt (fun _ => 0) n = 0
    rw [ih, cnt_zero]

private theorem cnt_pick {u n : Nat} {g : Nat} (hu : u < n) :
    cnt (fun x => if x = u then g else 0) n = g := by
  induction n with
  | zero => omega
  | succ n ih =>
    rcases Nat.lt_or_ge u n with h | h
    · have ih' := ih h
      show cnt (fun x => if x = u then g else 0) n + (if n = u then g else 0) = g
      rw [ih', if_neg (by omega : n ≠ u)]
      omega
    · have e : u = n := by omega
      subst e
      show cnt (fun x => if x = u then g else 0) u + (if u = u then g else 0) = g
      have z : cnt (fun x => if x = u then g else 0) u = 0 := by
        rw [cnt_congr (fun i hi => if_neg (by omega : i ≠ u)), cnt_zero]
      rw [z, if_pos rfl]
      omega

private theorem cnt2_row {f : Nat → Nat} {u N : Nat} (hu : u < N) :
    cnt2 (fun x y => if x = u then f y else 0) N N = cnt f N := by
  rw [cnt2_as_cnt]
  have hinner : ∀ x, x < N →
      cnt (fun y => if x = u then f y else 0) N = if x = u then cnt f N else 0 := by
    intro x _hx
    by_cases e : x = u
    · subst e
      rw [if_pos rfl]
      exact cnt_congr (fun y _ => if_pos rfl)
    · rw [if_neg e, cnt_congr (fun y _ => if_neg e), cnt_zero]
  rw [cnt_congr hinner, cnt_pick hu]

private theorem ind_guard (x u : Nat) (b : Bool) :
    ind (decide (x = u) && b) = if x = u then ind b else 0 := by
  by_cases h : x = u
  · rw [if_pos h, decide_eq_true h]
    cases b <;> rfl
  · rw [if_neg h, decide_eq_false h]
    cases b <;> rfl

private theorem ind_split (A : Nat → Nat → Bool) (v x y : Nat) :
    ind (A x y) = ind (offB A v x y) + ind (decide (x = v) && A x y) +
      ind ((decide (y = v) && !(decide (x = v))) && A x y) := by
  unfold offB
  cases A x y <;> cases decide (x = v) <;> cases decide (y = v) <;> rfl

private theorem ind_or_le (a b : Bool) : ind (a || b) ≤ ind a + ind b := by
  cases a <;> cases b <;> decide

private theorem ind_img_le (A : Nat → Nat → Bool) (u v x y : Nat) :
    ind (imgB A u v x y) ≤ ind (offB A v x y) + ind (c1B A u v x y) +
      ind (c2B A u v x y) + ind (c3B A u v x y) := by
  have h1 := ind_or_le (offB A v x y) (c1B A u v x y)
  have h2 := ind_or_le (offB A v x y || c1B A u v x y) (c2B A u v x y)
  have h3 := ind_or_le ((offB A v x y || c1B A u v x y) || c2B A u v x y) (c3B A u v x y)
  unfold imgB
  omega

private theorem cnt2_img_le {A : Nat → Nat → Bool} {u v N : Nat}
    (hu : u < N) (hv : v < N) :
    cnt2 (fun x y => ind (imgB A u v x y)) N N ≤
      cnt2 (fun x y => ind (A x y)) N N := by
  have hpt : ∀ x y, x < N → y < N → ind (imgB A u v x y) ≤
      ind (offB A v x y) + ind (c1B A u v x y) + ind (c2B A u v x y) + ind (c3B A u v x y) :=
    fun x y _ _ => ind_img_le A u v x y
  have hmono := cnt2_mono (g := fun x y => ind (imgB A u v x y))
    (g' := fun x y => ind (offB A v x y) + ind (c1B A u v x y) + ind (c2B A u v x y) +
      ind (c3B A u v x y)) hpt
  have hsplit : ∀ x y, ind (A x y) =
      ind (offB A v x y) + ind (decide (x = v) && A x y) +
        ind ((decide (y = v) && !(decide (x = v))) && A x y) :=
    fun x y => ind_split A v x y
  have hA : cnt2 (fun x y => ind (A x y)) N N =
      cnt2 (fun x y => ind (offB A v x y) + ind (decide (x = v) && A x y) +
        ind ((decide (y = v) && !(decide (x = v))) && A x y)) N N :=
    cnt2_congr (fun x y _ _ => hsplit x y)
  have hsum :
      cnt2 (fun x y => ind (offB A v x y) + ind (c1B A u v x y) + ind (c2B A u v x y) +
        ind (c3B A u v x y)) N N =
      cnt2 (fun x y => ind (offB A v x y)) N N +
        cnt2 (fun x y => ind (c1B A u v x y)) N N +
        cnt2 (fun x y => ind (c2B A u v x y)) N N +
        cnt2 (fun x y => ind (c3B A u v x y)) N N :=
    cnt2_add4 (fun x y => ind (offB A v x y)) (fun x y => ind (c1B A u v x y))
      (fun x y => ind (c2B A u v x y)) (fun x y => ind (c3B A u v x y)) N N
  have hc1 : cnt2 (fun x y => ind (c1B A u v x y)) N N =
      cnt (fun y => ind (!(decide (y = v)) && A v y)) N := by
    have hpt1 : ∀ x y, ind (c1B A u v x y) =
        if x = u then ind (!(decide (y = v)) && A v y) else 0 := by
      intro x y
      unfold c1B
      rw [ind_guard]
    rw [cnt2_congr (fun x y _ _ => hpt1 x y), cnt2_row hu]
  have hc3 : cnt2 (fun x y => ind (c3B A u v x y)) N N = ind (A v v) := by
    have hpt3 : ∀ x y, ind (c3B A u v x y) =
        if x = u then (if y = u then ind (A v v) else 0) else 0 := by
      intro x y
      unfold c3B
      by_cases hx : x = u
      · by_cases hy : y = u
        · rw [if_pos hx, if_pos hy, decide_eq_true hx, decide_eq_true hy]
          cases A v v <;> rfl
        · rw [if_pos hx, if_neg hy, decide_eq_true hx, decide_eq_false hy]
          cases A v v <;> rfl
      · rw [if_neg hx, decide_eq_false hx]
        cases decide (y = u) <;> cases A v v <;> rfl
    rw [cnt2_congr (fun x y _ _ => hpt3 x y), cnt2_row (f := fun y => if y = u then ind (A v v) else 0) hu,
      cnt_pick hu]
  have hrow : cnt2 (fun x y => ind (decide (x = v) && A x y)) N N =
      cnt (fun y => ind (A v y)) N := by
    have hptR : ∀ x y, ind (decide (x = v) && A x y) =
        if x = v then ind (A v y) else 0 := by
      intro x y
      by_cases hx : x = v
      · subst hx
        rw [ind_guard, if_pos rfl]
      · rw [ind_guard, if_neg hx, if_neg hx]
    rw [cnt2_congr (fun x y _ _ => hptR x y), cnt2_row hv]
  have hrow_split : cnt (fun y => ind (A v y)) N =
      cnt (fun y => ind (!(decide (y = v)) && A v y)) N + ind (A v v) := by
    have hptS : ∀ y, ind (A v y) =
        ind (!(decide (y = v)) && A v y) + if y = v then ind (A v v) else 0 := by
      intro y
      by_cases hy : y = v
      · rw [hy, if_pos rfl, decide_eq_true rfl]
        cases A v v <;> rfl
      · rw [if_neg hy, decide_eq_false hy, Nat.add_zero]
        cases A v y <;> rfl
    rw [cnt_congr (fun y _ => hptS y), cnt_add, cnt_pick hv]
  have hg (x : Nat) : ind (!(decide (x = v)) && A x v) =
      ind (!(decide (x = v)) && A x v) := rfl
  have hc2 : cnt2 (fun x y => ind (c2B A u v x y)) N N =
      cnt (fun x => ind (!(decide (x = v)) && A x v)) N := by
    have hpt2 : ∀ x y, ind (c2B A u v x y) =
        if y = u then ind (!(decide (x = v)) && A x v) else 0 := by
      intro x y
      unfold c2B
      rw [ind_guard]
    rw [cnt2_congr (fun x y _ _ => hpt2 x y), cnt2_as_cnt]
    have hinner : ∀ x, x < N → cnt (fun y => if y = u then ind (!(decide (x = v)) && A x v) else 0) N =
        ind (!(decide (x = v)) && A x v) :=
      fun x _ => cnt_pick hu
    rw [cnt_congr hinner]
  have hcol : cnt2 (fun x y => ind ((decide (y = v) && !(decide (x = v))) && A x y)) N N =
      cnt (fun x => ind (!(decide (x = v)) && A x v)) N := by
    have hptC : ∀ x y, ind ((decide (y = v) && !(decide (x = v))) && A x y) =
        if y = v then ind (!(decide (x = v)) && A x v) else 0 := by
      intro x y
      by_cases hy : y = v
      · rw [hy, if_pos rfl, decide_eq_true rfl]
        cases decide (x = v) <;> cases A x v <;> rfl
      · rw [if_neg hy, decide_eq_false hy]
        cases decide (x = v) <;> cases A x v <;> rfl
    rw [cnt2_congr (fun x y _ _ => hptC x y), cnt2_as_cnt]
    have hinner : ∀ x, x < N →
        cnt (fun y => if y = v then ind (!(decide (x = v)) && A x v) else 0) N =
          ind (!(decide (x = v)) && A x v) :=
      fun _ _ => cnt_pick hv
    rw [cnt_congr hinner]
  have hparts : cnt2 (fun x y => ind (offB A v x y)) N N +
      cnt2 (fun x y => ind (decide (x = v) && A x y)) N N +
      cnt2 (fun x y => ind ((decide (y = v) && !(decide (x = v))) && A x y)) N N =
      cnt2 (fun x y => ind (offB A v x y) + ind (decide (x = v) && A x y) +
        ind ((decide (y = v) && !(decide (x = v))) && A x y)) N N :=
    (cnt2_add3 (fun x y => ind (offB A v x y)) (fun x y => ind (decide (x = v) && A x y))
      (fun x y => ind ((decide (y = v) && !(decide (x = v))) && A x y)) N N).symm
  have hcross : cnt2 (fun x y => ind (c1B A u v x y)) N N +
      cnt2 (fun x y => ind (c3B A u v x y)) N N =
      cnt2 (fun x y => ind (decide (x = v) && A x y)) N N := by
    rw [hc1, hc3, hrow, hrow_split]
  have hc2col : cnt2 (fun x y => ind (c2B A u v x y)) N N =
      cnt2 (fun x y => ind ((decide (y = v) && !(decide (x = v))) && A x y)) N N := by
    rw [hc2, hcol]
  have : cnt2 (fun x y => ind (offB A v x y)) N N +
      cnt2 (fun x y => ind (c1B A u v x y)) N N +
      cnt2 (fun x y => ind (c2B A u v x y)) N N +
      cnt2 (fun x y => ind (c3B A u v x y)) N N =
      cnt2 (fun x y => ind (A x y)) N N := by
    rw [hA, ← hparts, hc2col]
    omega
  rw [hsum, this] at hmono
  exact hmono

private theorem term_drop {T : Nat → Bool} {v N : Nat} (hv : v < N) (hT : T v = true) :
    cnt (fun i => ind (if i = v then false else T i)) N + 1 =
      cnt (fun i => ind (T i)) N := by
  have hpt : ∀ i, ind (T i) =
      ind (if i = v then false else T i) + if i = v then 1 else 0 := by
    intro i
    by_cases hi : i = v
    · subst hi
      rw [if_pos rfl, if_pos rfl, hT]
      rfl
    · rw [if_neg hi, if_neg hi, Nat.add_zero]
  rw [cnt_congr (fun i _ => hpt i), cnt_add, cnt_pick (g := 1) hv]

private theorem identify_size_le {s : St} {u v N : Nat} (hu : u < N) (hv : v < N)
    (htv : s.T v = true) :
    size N (identifyB s u v) + 1 ≤ size N s := by
  have hT := term_drop (T := s.T) hv htv
  have hA := cnt2_img_le (A := s.A) hu hv
  dsimp only [size, identifyB]
  omega

private theorem or_id_true (a b c d : Bool) (h : b = true) :
    (((a || b) || c) || d) = true := by
  rw [h]
  cases a <;> cases c <;> cases d <;> rfl

private theorem img_from_off {A : Nat → Nat → Bool} {u v x y : Nat}
    (hA : A x y = true) (hx : x ≠ v) (hy : y ≠ v) : imgB A u v x y = true := by
  have hoff : offB A v x y = true := by
    unfold offB
    rw [hA, decide_eq_false hx, decide_eq_false hy]
    rfl
  unfold imgB
  rw [hoff]
  cases c1B A u v x y <;> cases c2B A u v x y <;> cases c3B A u v x y <;> rfl

private theorem img_from_row {A : Nat → Nat → Bool} {u v y : Nat}
    (hA : A v y = true) (hy : y ≠ v) : imgB A u v u y = true := by
  have hc : c1B A u v u y = true := by
    unfold c1B
    rw [decide_eq_true rfl, decide_eq_false hy, hA]
    rfl
  exact or_id_true (offB A v u y) (c1B A u v u y) (c2B A u v u y) (c3B A u v u y) hc

private theorem img_from_col {A : Nat → Nat → Bool} {u v x : Nat}
    (hA : A x v = true) (hx : x ≠ v) : imgB A u v x u = true := by
  have hc : c2B A u v x u = true := by
    unfold c2B
    rw [decide_eq_true rfl, decide_eq_false hx, hA]
    rfl
  unfold imgB
  rw [hc]
  cases offB A v x u <;> cases c1B A u v x u <;> cases c3B A u v x u <;> rfl

private theorem img_from_loop {A : Nat → Nat → Bool} {u v : Nat} (hA : A v v = true) :
    imgB A u v u u = true := by
  have hc : c3B A u v u u = true := by
    unfold c3B
    rw [decide_eq_true rfl, hA]
    rfl
  unfold imgB
  rw [hc]
  cases offB A v u u <;> cases c1B A u v u u <;> cases c2B A u v u u <;> rfl

private theorem img_of_asserted {A : Nat → Nat → Bool} {u v x y : Nat}
    (hA : A x y = true) : imgB A u v (merge u v x) (merge u v y) = true := by
  by_cases hx : x = v
  · by_cases hy : y = v
    · subst hx
      subst hy
      rw [merge_self_right]
      exact img_from_loop hA
    · subst hx
      rw [merge_self_right, merge_of_ne hy]
      exact img_from_row hA hy
  · by_cases hy : y = v
    · subst hy
      rw [merge_of_ne hx, merge_self_right]
      exact img_from_col hA hx
    · rw [merge_of_ne hx, merge_of_ne hy]
      exact img_from_off hA hx hy

private theorem lostA_form (s : St) :
    lostA s = if s.a = s.b then 2 else if s.A s.a s.b = true then 0 else 1 := rfl

private theorem lostB_form (s : St) :
    lostB s = if s.a = s.b then 3 else
      (if s.A s.a s.b = true then 0 else 1) + (if s.A s.b s.a = true then 0 else 1) := rfl

private theorem lostA_id_form (s : St) (u v : Nat) :
    lostA (identifyB s u v) =
      if merge u v s.a = merge u v s.b then 2
      else if imgB s.A u v (merge u v s.a) (merge u v s.b) = true then 0 else 1 := by
  unfold lostA identifyB
  rfl

private theorem lostB_id_form (s : St) (u v : Nat) :
    lostB (identifyB s u v) =
      if merge u v s.a = merge u v s.b then 3 else
        (if imgB s.A u v (merge u v s.a) (merge u v s.b) = true then 0 else 1) +
          (if imgB s.A u v (merge u v s.b) (merge u v s.a) = true then 0 else 1) := by
  unfold lostB identifyB
  rfl

private theorem remove_cell (s : St) (x y i j : Nat) :
    (removeA s x y).A i j = if i = x ∧ j = y then false else s.A i j := by
  unfold removeA
  rfl

private theorem add_cell (s : St) (x y i j : Nat) :
    (s.addAssertion x y).A i j = if i = x ∧ j = y then true else s.A i j := by
  unfold St.addAssertion
  rfl

private theorem lostA_identify {s : St} {u v : Nat} (_hne : u ≠ v)
    (huv : s.A u v = false) (hvu : s.A v u = false) :
    lostA (identifyB s u v) ≤ lostA s + 1 := by
  rw [lostA_id_form]
  by_cases hab : s.a = s.b
  · have h' : merge u v s.a = merge u v s.b := congrArg (merge u v) hab
    unfold lostA
    rw [if_pos hab, if_pos h']
    omega
  · by_cases hmerge : merge u v s.a = merge u v s.b
    · have hpair := merge_eq_merge (u := u) (v := v) hab hmerge
      have hmiss : s.A s.a s.b = false := by
        rcases hpair with h | h
        · rw [h.1, h.2]; exact huv
        · rw [h.1, h.2]; exact hvu
      unfold lostA
      rw [if_neg hab, if_pos hmerge, if_neg (by rw [hmiss]; exact Bool.false_ne_true)]
      omega
    · unfold lostA
      rw [if_neg hab, if_neg hmerge]
      by_cases hA : s.A s.a s.b = true
      · rw [if_pos hA, if_pos (img_of_asserted (A := s.A) (u := u) (v := v) hA)]
        omega
      · rw [if_neg hA]
        by_cases hA' : imgB s.A u v (merge u v s.a) (merge u v s.b) = true
        · rw [if_pos hA']; omega
        · rw [if_neg hA']; omega

private theorem lostB_identify {s : St} {u v : Nat} (_hne : u ≠ v)
    (huv : s.A u v = false) (hvu : s.A v u = false) :
    lostB (identifyB s u v) ≤ lostB s + 1 := by
  rw [lostB_id_form]
  by_cases hab : s.a = s.b
  · have h' : merge u v s.a = merge u v s.b := congrArg (merge u v) hab
    unfold lostB
    rw [if_pos hab, if_pos h']
    omega
  · by_cases hmerge : merge u v s.a = merge u v s.b
    · have hpair := merge_eq_merge (u := u) (v := v) hab hmerge
      have h1 : s.A s.a s.b = false := by
        rcases hpair with h | h
        · rw [h.1, h.2]; exact huv
        · rw [h.1, h.2]; exact hvu
      have h2 : s.A s.b s.a = false := by
        rcases hpair with h | h
        · rw [h.2, h.1]; exact hvu
        · rw [h.2, h.1]; exact huv
      unfold lostB
      rw [if_neg hab, if_pos hmerge, if_neg (by rw [h1]; exact Bool.false_ne_true),
        if_neg (by rw [h2]; exact Bool.false_ne_true)]
      omega
    · unfold lostB
      rw [if_neg hab, if_neg hmerge]
      by_cases hAB : s.A s.a s.b = true
      · have himg := img_of_asserted (A := s.A) (u := u) (v := v) hAB
        rw [if_pos hAB, if_pos himg]
        by_cases hBA : s.A s.b s.a = true
        · have himg2 := img_of_asserted (A := s.A) (u := u) (v := v) hBA
          rw [if_pos hBA, if_pos himg2]
          omega
        · rw [if_neg hBA]
          by_cases hBA' : imgB s.A u v (merge u v s.b) (merge u v s.a) = true
          · rw [if_pos hBA']; omega
          · rw [if_neg hBA']; omega
      · rw [if_neg hAB]
        by_cases hAB' : imgB s.A u v (merge u v s.a) (merge u v s.b) = true
        · rw [if_pos hAB']
          by_cases hBA : s.A s.b s.a = true
          · have himg2 := img_of_asserted (A := s.A) (u := u) (v := v) hBA
            rw [if_pos hBA, if_pos himg2]
            omega
          · rw [if_neg hBA]
            by_cases hBA' : imgB s.A u v (merge u v s.b) (merge u v s.a) = true
            · rw [if_pos hBA']; omega
            · rw [if_neg hBA']; omega
        · rw [if_neg hAB']
          by_cases hBA : s.A s.b s.a = true
          · have himg2 := img_of_asserted (A := s.A) (u := u) (v := v) hBA
            rw [if_pos hBA, if_pos himg2]
            omega
          · rw [if_neg hBA]
            by_cases hBA' : imgB s.A u v (merge u v s.b) (merge u v s.a) = true
            · rw [if_pos hBA']; omega
            · rw [if_neg hBA']; omega

private theorem remove_size {s : St} {x y N : Nat} (hx : x < N) (hy : y < N)
    (hA : s.A x y = true) : size N (removeA s x y) + 1 = size N s := by
  have hpt : ∀ i j, ind (s.A i j) =
      ind ((removeA s x y).A i j) + if i = x ∧ j = y then 1 else 0 := by
    intro i j
    show ind (s.A i j) =
      ind (if i = x ∧ j = y then false else s.A i j) + if i = x ∧ j = y then 1 else 0
    by_cases h : i = x ∧ j = y
    · obtain ⟨rfl, rfl⟩ := h
      rw [if_pos ⟨rfl, rfl⟩, if_pos ⟨rfl, rfl⟩, hA]
      rfl
    · rw [if_neg h, if_neg h, Nat.add_zero]
  have hcnt := cnt2_bump (g := fun i j => ind ((removeA s x y).A i j))
    (g' := fun i j => ind (s.A i j)) (x := x) (y := y) (n := N) (m := N)
    (fun i j => hpt i j) hx hy
  unfold size
  have hT : (removeA s x y).T = s.T := rfl
  rw [hT, hcnt]
  omega

private theorem lostA_remove {s : St} {x y : Nat} : lostA (removeA s x y) ≤ lostA s + 1 := by
  have ha : (removeA s x y).a = s.a := rfl
  have hb : (removeA s x y).b = s.b := rfl
  rw [lostA_form (removeA s x y), lostA_form s, ha, hb, remove_cell]
  by_cases heq : s.a = s.b
  · conv => lhs; rw [if_pos heq]
    conv => rhs; rw [if_pos heq]
    omega
  · conv => lhs; rw [if_neg heq]
    conv => rhs; rw [if_neg heq]
    by_cases hcell : s.a = x ∧ s.b = y
    · conv => lhs; rw [if_pos hcell, if_neg Bool.false_ne_true]
      by_cases hA : s.A s.a s.b = true
      · conv => rhs; rw [if_pos hA]
        omega
      · conv => rhs; rw [if_neg hA]
        omega
    · conv => lhs; rw [if_neg hcell]
      by_cases hA : s.A s.a s.b = true
      · conv => lhs; rw [if_pos hA]
        conv => rhs; rw [if_pos hA]
        omega
      · conv => lhs; rw [if_neg hA]
        conv => rhs; rw [if_neg hA]
        omega

private theorem lostB_remove {s : St} {x y : Nat} : lostB (removeA s x y) ≤ lostB s + 1 := by
  have ha : (removeA s x y).a = s.a := rfl
  have hb : (removeA s x y).b = s.b := rfl
  rw [lostB_form (removeA s x y), lostB_form s, ha, hb, remove_cell, remove_cell]
  by_cases heq : s.a = s.b
  · conv => lhs; rw [if_pos heq]
    conv => rhs; rw [if_pos heq]
    omega
  · conv => lhs; rw [if_neg heq]
    conv => rhs; rw [if_neg heq]
    by_cases hxy : s.a = x ∧ s.b = y <;> by_cases hyx : s.b = x ∧ s.a = y
    · exact absurd (hxy.1.trans hyx.1.symm) heq
    · conv => lhs; rw [if_pos hxy, if_neg Bool.false_ne_true, if_neg hyx]
      by_cases h1 : s.A s.a s.b = true <;> by_cases h2 : s.A s.b s.a = true
      · conv => lhs; rw [if_pos h2]
        conv => rhs; rw [if_pos h1, if_pos h2]
        omega
      · conv => lhs; rw [if_neg h2]
        conv => rhs; rw [if_pos h1, if_neg h2]
        omega
      · conv => lhs; rw [if_pos h2]
        conv => rhs; rw [if_neg h1, if_pos h2]
        omega
      · conv => lhs; rw [if_neg h2]
        conv => rhs; rw [if_neg h1, if_neg h2]
        omega
    · conv => lhs; rw [if_neg hxy, if_pos hyx, if_neg Bool.false_ne_true]
      by_cases h1 : s.A s.a s.b = true <;> by_cases h2 : s.A s.b s.a = true
      · conv => lhs; rw [if_pos h1]
        conv => rhs; rw [if_pos h1, if_pos h2]
        omega
      · conv => lhs; rw [if_pos h1]
        conv => rhs; rw [if_pos h1, if_neg h2]
        omega
      · conv => lhs; rw [if_neg h1]
        conv => rhs; rw [if_neg h1, if_pos h2]
        omega
      · conv => lhs; rw [if_neg h1]
        conv => rhs; rw [if_neg h1, if_neg h2]
        omega
    · conv => lhs; rw [if_neg hxy, if_neg hyx]
      by_cases h1 : s.A s.a s.b = true <;> by_cases h2 : s.A s.b s.a = true
      · conv => lhs; rw [if_pos h1, if_pos h2]
        conv => rhs; rw [if_pos h1, if_pos h2]
        omega
      · conv => lhs; rw [if_pos h1, if_neg h2]
        conv => rhs; rw [if_pos h1, if_neg h2]
        omega
      · conv => lhs; rw [if_neg h1, if_pos h2]
        conv => rhs; rw [if_neg h1, if_pos h2]
        omega
      · conv => lhs; rw [if_neg h1, if_neg h2]
        conv => rhs; rw [if_neg h1, if_neg h2]
        omega

private theorem lostA_addTerm {s : St} {t : Nat} : lostA (s.addTerm t) = lostA s := by
  unfold lostA St.addTerm
  rfl

private theorem lostB_addTerm {s : St} {t : Nat} : lostB (s.addTerm t) = lostB s := by
  unfold lostB St.addTerm
  rfl

private theorem lostA_addAssertion {s : St} {x y : Nat} :
    lostA (s.addAssertion x y) ≤ lostA s := by
  have ha : (s.addAssertion x y).a = s.a := rfl
  have hb : (s.addAssertion x y).b = s.b := rfl
  rw [lostA_form (s.addAssertion x y), lostA_form s, ha, hb, add_cell]
  by_cases heq : s.a = s.b
  · conv => lhs; rw [if_pos heq]
    conv => rhs; rw [if_pos heq]
    omega
  · conv => lhs; rw [if_neg heq]
    conv => rhs; rw [if_neg heq]
    by_cases hcell : s.a = x ∧ s.b = y
    · conv => lhs; rw [if_pos hcell, if_pos rfl]
      by_cases hA : s.A s.a s.b = true
      · conv => rhs; rw [if_pos hA]
        omega
      · conv => rhs; rw [if_neg hA]
        omega
    · conv => lhs; rw [if_neg hcell]
      by_cases hA : s.A s.a s.b = true
      · conv => lhs; rw [if_pos hA]
        conv => rhs; rw [if_pos hA]
        omega
      · conv => lhs; rw [if_neg hA]
        conv => rhs; rw [if_neg hA]
        omega

private theorem lostB_addAssertion {s : St} {x y : Nat} :
    lostB (s.addAssertion x y) ≤ lostB s := by
  have ha : (s.addAssertion x y).a = s.a := rfl
  have hb : (s.addAssertion x y).b = s.b := rfl
  rw [lostB_form (s.addAssertion x y), lostB_form s, ha, hb, add_cell, add_cell]
  by_cases heq : s.a = s.b
  · conv => lhs; rw [if_pos heq]
    conv => rhs; rw [if_pos heq]
    omega
  · conv => lhs; rw [if_neg heq]
    conv => rhs; rw [if_neg heq]
    by_cases hxy : s.a = x ∧ s.b = y <;> by_cases hyx : s.b = x ∧ s.a = y
    · exact absurd (hxy.1.trans hyx.1.symm) heq
    · conv => lhs; rw [if_pos hxy, if_pos rfl, if_neg hyx]
      by_cases h1 : s.A s.a s.b = true <;> by_cases h2 : s.A s.b s.a = true
      · conv => lhs; rw [if_pos h2]
        conv => rhs; rw [if_pos h1, if_pos h2]
        omega
      · conv => lhs; rw [if_neg h2]
        conv => rhs; rw [if_pos h1, if_neg h2]
        omega
      · conv => lhs; rw [if_pos h2]
        conv => rhs; rw [if_neg h1, if_pos h2]
        omega
      · conv => lhs; rw [if_neg h2]
        conv => rhs; rw [if_neg h1, if_neg h2]
        omega
    · conv => lhs; rw [if_neg hxy, if_pos hyx, if_pos rfl]
      by_cases h1 : s.A s.a s.b = true <;> by_cases h2 : s.A s.b s.a = true
      · conv => lhs; rw [if_pos h1]
        conv => rhs; rw [if_pos h1, if_pos h2]
        omega
      · conv => lhs; rw [if_pos h1]
        conv => rhs; rw [if_pos h1, if_neg h2]
        omega
      · conv => lhs; rw [if_neg h1]
        conv => rhs; rw [if_neg h1, if_pos h2]
        omega
      · conv => lhs; rw [if_neg h1]
        conv => rhs; rw [if_neg h1, if_neg h2]
        omega
    · conv => lhs; rw [if_neg hxy, if_neg hyx]
      by_cases h1 : s.A s.a s.b = true <;> by_cases h2 : s.A s.b s.a = true
      · conv => lhs; rw [if_pos h1, if_pos h2]
        conv => rhs; rw [if_pos h1, if_pos h2]
        omega
      · conv => lhs; rw [if_pos h1, if_neg h2]
        conv => rhs; rw [if_pos h1, if_neg h2]
        omega
      · conv => lhs; rw [if_neg h1, if_pos h2]
        conv => rhs; rw [if_neg h1, if_pos h2]
        omega
      · conv => lhs; rw [if_neg h1, if_neg h2]
        conv => rhs; rw [if_neg h1, if_neg h2]
        omega

private theorem bstep_costA {N : Nat} {s t : St} (h : BStep N s t) :
    costA N t ≤ costA N s + 1 := by
  cases h with
  | ofAdd _ st =>
    cases st with
    | addTerm t0 ht hn =>
      have hs := step_size (Step.addTerm s t0 ht hn)
      unfold costA
      rw [lostA_addTerm, hs]
      omega
    | addAssertion x y hx hy hxt hyt hxy hn =>
      have hs := step_size (Step.addAssertion s x y hx hy hxt hyt hxy hn)
      have hl := lostA_addAssertion (s := s) (x := x) (y := y)
      unfold costA
      omega
  | ofRemove x y hx hy hA =>
    have hs := remove_size hx hy hA
    have hl := lostA_remove (s := s) (x := x) (y := y)
    unfold costA
    omega
  | ofIdentify u v hu hv htu htv hne huv hvu =>
    have hs := identify_size_le (s := s) hu hv htv
    have hl := lostA_identify (s := s) hne huv hvu
    unfold costA
    omega

private theorem bstep_costB {N : Nat} {s t : St} (h : BStep N s t) :
    costB N t ≤ costB N s + 1 := by
  cases h with
  | ofAdd _ st =>
    cases st with
    | addTerm t0 ht hn =>
      have hs := step_size (Step.addTerm s t0 ht hn)
      unfold costB
      rw [lostB_addTerm, hs]
      omega
    | addAssertion x y hx hy hxt hyt hxy hn =>
      have hs := step_size (Step.addAssertion s x y hx hy hxt hyt hxy hn)
      have hl := lostB_addAssertion (s := s) (x := x) (y := y)
      unfold costB
      omega
  | ofRemove x y hx hy hA =>
    have hs := remove_size hx hy hA
    have hl := lostB_remove (s := s) (x := x) (y := y)
    unfold costB
    omega
  | ofIdentify u v hu hv htu htv hne huv hvu =>
    have hs := identify_size_le (s := s) hu hv htv
    have hl := lostB_identify (s := s) hne huv hvu
    unfold costB
    omega

private theorem breach_costA {N : Nat} {s t : St} {n : Nat} (h : BReach N s t n) :
    costA N t ≤ costA N s + n := by
  induction h with
  | refl =>
    unfold costA
    omega
  | step _ st ih =>
    have := bstep_costA st
    omega

private theorem breach_costB {N : Nat} {s t : St} {n : Nat} (h : BReach N s t n) :
    costB N t ≤ costB N s + n := by
  induction h with
  | refl =>
    unfold costB
    omega
  | step _ st ih =>
    have := bstep_costB st
    omega

private theorem sstep_size {N : Nat} {s t : St} (h : SStep N s t) :
    size N t ≤ size N s + 1 := by
  cases h with
  | ofAdd _ st =>
    have := step_size st
    omega
  | ofIdentify u v hu hv htu htv hne huv hvu =>
    have := identify_size_le (s := s) hu hv htv
    omega

private theorem sreach_size {N : Nat} {s t : St} {n : Nat} (h : SReach N s t n) :
    size N t ≤ size N s + n := by
  induction h with
  | refl => omega
  | step _ st ih =>
    have := sstep_size st
    omega

private theorem additions_b {N : Nat} {s t : St} {n : Nat} (h : Reach N s t n) :
    BReach N s t n := by
  induction h with
  | refl => exact Chain.refl s
  | step _ st ih => exact Chain.step ih (BStep.ofAdd _ _ st)

private theorem additions_s {N : Nat} {s t : St} {n : Nat} (h : Reach N s t n) :
    SReach N s t n := by
  induction h with
  | refl => exact Chain.refl s
  | step _ st ih => exact Chain.step ih (SStep.ofAdd _ _ st)

private theorem cnt_lt_self (k : Nat) :
    cnt (fun i => ind (decide (i < k))) k = k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    show cnt (fun i => ind (decide (i < k + 1))) k + ind (decide (k < k + 1)) = k + 1
    have hstep : ∀ i, i < k → ind (decide (i < k + 1)) = ind (decide (i < k)) := by
      intro i hi
      rw [decide_eq_true (by omega : i < k + 1), decide_eq_true hi]
    rw [cnt_congr hstep, ih, decide_eq_true (Nat.lt_succ_self k)]
    rfl

private theorem cnt_pad {f : Nat → Nat} {n m : Nat} (h : n ≤ m)
    (hz : ∀ i, n ≤ i → i < m → f i = 0) : cnt f m = cnt f n := by
  induction m with
  | zero =>
    have : n = 0 := by omega
    subst this
    rfl
  | succ m ih =>
    by_cases hn : n ≤ m
    · have e : f m = 0 := hz m hn (by omega)
      show cnt f m + f m = cnt f n
      rw [ih hn (fun i hi him => hz i hi (by omega)), e, Nat.add_zero]
    · have : n = m + 1 := by omega
      subst this
      rfl

private theorem cnt_below {k N : Nat} (h : k ≤ N) :
    cnt (fun i => ind (decide (i < k))) N = k := by
  rw [cnt_pad h (fun i hi _ => by
    rw [decide_eq_false (by omega : ¬ i < k)]
    rfl), cnt_lt_self]

private theorem cnt2_cell {x y N : Nat} (hx : x < N) (hy : y < N) :
    cnt2 (fun i j => ind (decide (i = x ∧ j = y))) N N = 1 := by
  have hfun : ∀ i j, ind (decide (i = x ∧ j = y)) =
      (fun _ _ => (0 : Nat)) i j + if i = x ∧ j = y then 1 else 0 := by
    intro i j
    by_cases h : i = x ∧ j = y
    · rw [if_pos h, decide_eq_true h]
      rfl
    · rw [if_neg h, decide_eq_false h, Nat.add_zero]
      rfl
  have h := cnt2_bump hfun hx hy
  rw [cnt2_zero] at h
  exact h

private theorem ind_add_excl {p q : Prop} [Decidable p] [Decidable q] (h : ¬ (p ∧ q)) :
    ind (decide (p ∨ q)) = ind (decide p) + ind (decide q) := by
  by_cases hp : p <;> by_cases hq : q
  · exact absurd ⟨hp, hq⟩ h
  · rw [decide_eq_true (Or.inl hp), decide_eq_true hp, decide_eq_false hq]
    rfl
  · rw [decide_eq_true (Or.inr hq), decide_eq_false hp, decide_eq_true hq]
    rfl
  · rw [decide_eq_false (fun ho => ho.elim (fun a => hp a) (fun b => hq b)),
      decide_eq_false hp, decide_eq_false hq]
    rfl

private theorem cnt_one {a N : Nat} (ha : a < N) :
    cnt (fun i => ind (decide (i = a))) N = 1 := by
  have hpt : ∀ i, i < N → ind (decide (i = a)) = if i = a then 1 else 0 := by
    intro i _
    by_cases h : i = a
    · rw [if_pos h, decide_eq_true h]
      rfl
    · rw [if_neg h, decide_eq_false h]
      rfl
  rw [cnt_congr hpt, cnt_pick (g := 1) ha]

private theorem cnt_two {a b N : Nat} (ha : a < N) (hb : b < N) (hne : a ≠ b) :
    cnt (fun i => ind (decide (i = a ∨ i = b))) N = 2 := by
  have hpt : ∀ i, ind (decide (i = a ∨ i = b)) =
      ind (decide (i = a)) + ind (decide (i = b)) :=
    fun i => ind_add_excl (fun h => hne (h.1.symm.trans h.2))
  rw [cnt_congr (fun i _ => hpt i), cnt_add, cnt_one ha, cnt_one hb]

private theorem size_givenA {N : Nat} (hN : 1 < N) : size N bGivenA = 3 := by
  have ht : cnt (fun i => ind (bGivenA.T i)) N = 2 := by
    have : ∀ i, bGivenA.T i = decide (i < 2) := fun _ => rfl
    rw [cnt_congr (fun i _ => by rw [this])]
    exact cnt_below (by omega)
  have ha : cnt2 (fun i j => ind (bGivenA.A i j)) N N = 1 := by
    have : ∀ i j, bGivenA.A i j = decide (i = 0 ∧ j = 1) := fun _ _ => rfl
    rw [cnt2_congr (fun i j _ _ => by rw [this])]
    exact cnt2_cell (by omega) (by omega)
  unfold size
  rw [ht, ha]

private theorem size_givenB {N : Nat} (hN : 1 < N) : size N bGivenB = 4 := by
  have ht : cnt (fun i => ind (bGivenB.T i)) N = 2 := by
    rw [cnt_congr (fun i _ => rfl)]
    exact cnt_below (by omega)
  have ha : cnt2 (fun i j => ind (bGivenB.A i j)) N N = 2 := by
    have hpt : ∀ i j, ind (bGivenB.A i j) =
        ind (decide (i = 0 ∧ j = 1)) + ind (decide (i = 1 ∧ j = 0)) := by
      intro i j
      show ind (decide ((i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0))) = _
      exact ind_add_excl (fun h => by omega)
    rw [cnt2_congr (fun i j _ _ => hpt i j), cnt2_add,
      cnt2_cell (by omega) (by omega), cnt2_cell (by omega) (by omega)]
  unfold size
  rw [ht, ha]

private theorem size_onlyBa {N : Nat} (hN : 1 < N) : size N bOnlyBa = 3 := by
  have ht : cnt (fun i => ind (bOnlyBa.T i)) N = 2 := cnt_below (by omega)
  have ha : cnt2 (fun i j => ind (bOnlyBa.A i j)) N N = 1 :=
    cnt2_cell (by omega) (by omega)
  unfold size
  rw [ht, ha]

private theorem size_cleared {N : Nat} (hN : 1 < N) : size N bCleared = 2 := by
  have ht : cnt (fun i => ind (bCleared.T i)) N = 2 := cnt_below (by omega)
  have ha : cnt2 (fun i j => ind (bCleared.A i j)) N N = 0 := by
    rw [cnt2_congr (fun i j _ _ => by unfold bCleared; rfl)]
    exact cnt2_zero N N
  unfold size
  rw [ht, ha]

private theorem size_one {N : Nat} (hN : 0 < N) : size N bOne = 1 := by
  have ht : cnt (fun i => ind (bOne.T i)) N = 1 := cnt_one (by omega)
  have ha : cnt2 (fun i j => ind (bOne.A i j)) N N = 0 := by
    rw [cnt2_congr (fun i j _ _ => by unfold bOne; rfl)]
    exact cnt2_zero N N
  unfold size
  rw [ht, ha]

private theorem givenA_arb {N : Nat} (_hN : 1 < N) : bGivenA.A 0 1 = true := by
  show decide (0 = 0 ∧ 1 = 1) = true
  exact decide_eq_true ⟨rfl, rfl⟩

private theorem givenB_both {N : Nat} (_hN : 1 < N) :
    bGivenB.A 0 1 = true ∧ bGivenB.A 1 0 = true := by
  constructor
  · show decide ((0 = 0 ∧ 1 = 1) ∨ (0 = 1 ∧ 1 = 0)) = true
    exact decide_eq_true (Or.inl ⟨rfl, rfl⟩)
  · show decide ((1 = 0 ∧ 0 = 1) ∨ (1 = 1 ∧ 0 = 0)) = true
    exact decide_eq_true (Or.inr ⟨rfl, rfl⟩)

private theorem remove_givenA_cleared {N : Nat} (_hN : 1 < N) :
    removeA bGivenA 0 1 = bCleared := by
  apply St.ext
  · rfl
  · funext i j
    show (if i = 0 ∧ j = 1 then false else decide (i = 0 ∧ j = 1)) = false
    by_cases h : i = 0 ∧ j = 1
    · rw [if_pos h]
    · rw [if_neg h, decide_eq_false h]
  · rfl
  · rfl

private theorem remove_givenB_only {N : Nat} (_hN : 1 < N) :
    removeA bGivenB 0 1 = bOnlyBa := by
  apply St.ext
  · rfl
  · funext i j
    show (if i = 0 ∧ j = 1 then false else decide ((i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0))) =
      decide (i = 1 ∧ j = 0)
    by_cases h : i = 0 ∧ j = 1
    · rw [if_pos h, decide_eq_false (by
        intro hb
        obtain ⟨hi, _⟩ := h
        obtain ⟨hi', _⟩ := hb
        omega)]
    · rw [if_neg h]
      by_cases hba : i = 1 ∧ j = 0
      · rw [decide_eq_true (Or.inr hba), decide_eq_true hba]
      · rw [decide_eq_false (fun ho => ho.elim (fun a => h a) (fun b => hba b)),
          decide_eq_false hba]
  · rfl
  · rfl

private theorem remove_only_cleared {N : Nat} (_hN : 1 < N) :
    removeA bOnlyBa 1 0 = bCleared := by
  apply St.ext
  · rfl
  · funext i j
    show (if i = 1 ∧ j = 0 then false else decide (i = 1 ∧ j = 0)) = false
    by_cases h : i = 1 ∧ j = 0
    · rw [if_pos h]
    · rw [if_neg h, decide_eq_false h]
  · rfl
  · rfl

private theorem remove_givenB_givenA {N : Nat} (_hN : 1 < N) :
    removeA bGivenB 1 0 = bGivenA := by
  apply St.ext
  · rfl
  · funext i j
    show (if i = 1 ∧ j = 0 then false else decide ((i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0))) =
      decide (i = 0 ∧ j = 1)
    by_cases h : i = 1 ∧ j = 0
    · rw [if_pos h, decide_eq_false (by
        intro hab
        obtain ⟨hi, _⟩ := h
        obtain ⟨hi', _⟩ := hab
        omega)]
    · rw [if_neg h]
      by_cases hab : i = 0 ∧ j = 1
      · rw [decide_eq_true (Or.inl hab), decide_eq_true hab]
      · rw [decide_eq_false (fun ho => ho.elim (fun a => hab a) (fun b => h b)),
          decide_eq_false hab]
  · rfl
  · rfl

private theorem identify_cleared_one {N : Nat} (_hN : 1 < N) :
    identifyB bCleared 0 1 = bOne := by
  apply St.ext
  · funext i
    show (if i = 1 then false else decide (i < 2)) = decide (i = 0)
    by_cases h : i = 1
    · rw [if_pos h, decide_eq_false (by omega : ¬ i = 0)]
    · rw [if_neg h]
      by_cases h0 : i = 0
      · rw [h0, decide_eq_true (by omega : (0 : Nat) < 2), decide_eq_true rfl]
      · rw [decide_eq_false (by omega : ¬ i < 2), decide_eq_false h0]
  · funext x y
    show imgB (fun _ _ => false) 0 1 x y = false
    exact img_of_false x y
  · show merge 0 1 0 = 0
    rw [merge_of_ne (by omega : (0 : Nat) ≠ 1)]
  · show merge 0 1 1 = 0
    rw [merge_self_right]
where
  img_of_false (x y : Nat) : imgB (fun _ _ => false) 0 1 x y = false := by
    unfold imgB offB c1B c2B c3B
    cases decide (x = 1) <;> cases decide (y = 1) <;>
      cases decide (x = 0) <;> cases decide (y = 0) <;> rfl

private theorem contains_givenA {N : Nat} {g : St} (_hN : 1 < N) (hn : Named g)
    (ha : g.a = 0) (hb : g.b = 1) (hab : g.A 0 1 = true) : Contains bGivenA g := by
  refine ⟨?_, ?_, ha.symm, hb.symm⟩
  · intro i hi
    have hi' : i < 2 := of_decide_eq_true hi
    rcases Nat.lt_or_ge i 1 with h | h
    · have : i = 0 := by omega
      subst this
      rw [← ha]
      exact hn.1
    · have : i = 1 := by omega
      subst this
      rw [← hb]
      exact hn.2
  · intro x y hxy
    obtain ⟨rfl, rfl⟩ := of_decide_eq_true hxy
    exact hab

private theorem contains_givenB {N : Nat} {g : St} (_hN : 1 < N) (hn : Named g)
    (ha : g.a = 0) (hb : g.b = 1) (hab : g.A 0 1 = true) (hba : g.A 1 0 = true) :
    Contains bGivenB g := by
  refine ⟨?_, ?_, ha.symm, hb.symm⟩
  · intro i hi
    have hi' : i < 2 := of_decide_eq_true hi
    rcases Nat.lt_or_ge i 1 with h | h
    · have : i = 0 := by omega
      subst this
      rw [← ha]
      exact hn.1
    · have : i = 1 := by omega
      subst this
      rw [← hb]
      exact hn.2
  · intro x y hxy
    have h := of_decide_eq_true hxy
    rcases h with h | h
    · obtain ⟨rfl, rfl⟩ := h
      exact hab
    · obtain ⟨rfl, rfl⟩ := h
      exact hba

private theorem contains_only {N : Nat} {g : St} (_hN : 1 < N) (hn : Named g)
    (ha : g.a = 0) (hb : g.b = 1) (hba : g.A 1 0 = true) : Contains bOnlyBa g := by
  refine ⟨?_, ?_, ha.symm, hb.symm⟩
  · intro i hi
    have hi' : i < 2 := of_decide_eq_true hi
    rcases Nat.lt_or_ge i 1 with h | h
    · have : i = 0 := by omega
      subst this
      rw [← ha]
      exact hn.1
    · have : i = 1 := by omega
      subst this
      rw [← hb]
      exact hn.2
  · intro x y hxy
    obtain ⟨rfl, rfl⟩ := of_decide_eq_true hxy
    exact hba

private theorem bool_eq_false_of_ne_true {b : Bool} (h : ¬ b = true) : b = false := by
  cases b
  · rfl
  · exact absurd rfl h

private theorem contains_cleared {g : St} (hn : Named g) (ha : g.a = 0) (hb : g.b = 1) :
    Contains bCleared g := by
  refine ⟨?_, ?_, ha.symm, hb.symm⟩
  · intro i hi
    have hi' : i < 2 := of_decide_eq_true hi
    rcases Nat.lt_or_ge i 1 with h | h
    · have : i = 0 := by omega
      subst this
      rw [← ha]
      exact hn.1
    · have : i = 1 := by omega
      subst this
      rw [← hb]
      exact hn.2
  · intro x y h
    have hf : bCleared.A x y = false := rfl
    rw [hf] at h
    cases h

private theorem contains_one {g : St} (hn : Named g) (ha : g.a = 0) (hb : g.b = 0) :
    Contains bOne g := by
  refine ⟨?_, ?_, ha.symm, hb.symm⟩
  · intro i hi
    have : i = 0 := of_decide_eq_true hi
    subst this
    rw [← ha]
    exact hn.1
  · intro x y h
    have hf : bOne.A x y = false := rfl
    rw [hf] at h
    cases h

private theorem lostA_values {g : St} (ha : g.a = 0) :
    (g.b = 1 ∧ g.A 0 1 = true → lostA g = 0) ∧
    (g.b = 1 ∧ g.A 0 1 = false → lostA g = 1) ∧
    (g.b = 0 → lostA g = 2) := by
  refine ⟨?_, ?_, ?_⟩
  · intro ⟨hb, hA⟩
    unfold lostA
    rw [ha, hb, if_neg (by omega : (0 : Nat) ≠ 1), if_pos hA]
  · intro ⟨hb, hA⟩
    unfold lostA
    rw [ha, hb, if_neg (by omega : (0 : Nat) ≠ 1),
      if_neg (fun ht => Bool.false_ne_true (hA.symm.trans ht))]
  · intro hb
    unfold lostA
    rw [ha, hb, if_pos rfl]

private theorem lostB_values {g : St} (ha : g.a = 0) :
    (g.b = 0 → lostB g = 3) ∧
    (g.b = 1 → lostB g =
      (if g.A 0 1 = true then 0 else 1) + (if g.A 1 0 = true then 0 else 1)) := by
  refine ⟨?_, ?_⟩
  · intro hb
    unfold lostB
    rw [ha, hb, if_pos rfl]
  · intro hb
    unfold lostB
    rw [ha, hb, if_neg (by omega : (0 : Nat) ≠ 1)]

private theorem given_costA {N : Nat} (hN : 1 < N) : costA N bGivenA = 3 := by
  have h := (lostA_values (g := bGivenA) rfl).1 ⟨rfl, givenA_arb hN⟩
  unfold costA
  rw [h, size_givenA hN]

private theorem given_costB {N : Nat} (hN : 1 < N) : costB N bGivenB = 4 := by
  have hboth := givenB_both hN
  have h := (lostB_values (g := bGivenB) rfl).2 rfl
  unfold costB
  rw [h, if_pos hboth.1, if_pos hboth.2, size_givenB hN]

private theorem reach_of_contains_b {N : Nat} {s g : St} (hc : Contains s g)
    (hl : Legal g) (hw : Wf N g) : ∃ n, BReach N s g n ∧ n + size N s = size N g := by
  obtain ⟨n, hn, he, _⟩ := exact_length hc hl hw
  exact ⟨n, additions_b hn, he⟩

private theorem reach_of_contains_s {N : Nat} {s g : St} (hc : Contains s g)
    (hl : Legal g) (hw : Wf N g) : ∃ n, SReach N s g n ∧ n + size N s = size N g := by
  obtain ⟨n, hn, he, _⟩ := exact_length hc hl hw
  exact ⟨n, additions_s hn, he⟩

/-
Task: reach a legal bounded state `g`, with both names on terms, written `g.a = 0` and
`g.b = 1` or `g.b = 0`, from `bGivenA` (terms 0 and 1, assertion `0 r 1`, names 0 and 1).
Comparison class: finite sequences of the four base changes that are not obstructed
(add a term, add an assertion between two present terms, remove an asserted pair, identify
two present terms with nothing asserted either way).
Cost measure: the number of changes.
The equality is `n + 3 = costA N g`, and `3 = costA N bGivenA`.
-/
/-- Layer: operational specification. For this fixed writing, the fewest unobstructed
changes from `bGivenA` equal `costA`. -/
theorem fewest_changes_A {N : Nat} {g : St} (hN : 1 < N) (hl : Legal g) (hw : Wf N g)
    (hn : Named g) (ha : g.a = 0) (hb : g.b = 1 ∨ g.b = 0) :
    (∃ n, BReach N bGivenA g n ∧ n + 3 = costA N g) ∧
      ∀ n, BReach N bGivenA g n → costA N g ≤ n + 3 := by
  refine ⟨?_, ?_⟩
  · rcases hb with hb | hb
    · by_cases hab : g.A 0 1 = true
      · obtain ⟨n, hnreach, he⟩ := reach_of_contains_b (contains_givenA hN hn ha hb hab) hl hw
        have hcost := (lostA_values ha).1 ⟨hb, hab⟩
        refine ⟨n, hnreach, ?_⟩
        unfold costA
        rw [hcost, size_givenA hN] at *
        omega
      · have hrem : BReach N bGivenA bCleared 1 := by
          rw [← remove_givenA_cleared hN]
          exact Chain.step (Chain.refl bGivenA)
            (BStep.ofRemove bGivenA 0 1 (by omega) (by omega) (givenA_arb hN))
        obtain ⟨n, hnreach, he⟩ := reach_of_contains_b (contains_cleared hn ha hb) hl hw
        have hcost := (lostA_values ha).2.1 ⟨hb, bool_eq_false_of_ne_true hab⟩
        refine ⟨1 + n, Chain.trans hrem hnreach, ?_⟩
        unfold costA
        rw [hcost, size_cleared hN] at *
        omega
    · have hrem : BStep N bGivenA bCleared := by
        rw [← remove_givenA_cleared hN]
        exact BStep.ofRemove bGivenA 0 1 (by omega) (by omega) (givenA_arb hN)
      have hid : BStep N bCleared bOne := by
        rw [← identify_cleared_one hN]
        refine BStep.ofIdentify bCleared 0 1 ?_ ?_ ?_ ?_ ?_ ?_ ?_
        · omega
        · omega
        · show decide (0 < 2) = true
          exact decide_eq_true (by omega)
        · show decide (1 < 2) = true
          exact decide_eq_true (by omega)
        · omega
        · rfl
        · rfl
      have hpre : BReach N bGivenA bOne 2 :=
        Chain.step (Chain.step (Chain.refl bGivenA) hrem) hid
      obtain ⟨n, hnreach, he⟩ := reach_of_contains_b (contains_one hn ha hb) hl hw
      have hcost := (lostA_values ha).2.2 hb
      refine ⟨2 + n, Chain.trans hpre hnreach, ?_⟩
      unfold costA
      rw [hcost, size_one (by omega)] at *
      omega
  · intro n h
    have hc := breach_costA h
    rw [given_costA hN] at hc
    omega

/-
Task: reach a legal bounded state `g`, with both names on terms, written `g.a = 0` and
`g.b = 1` or `g.b = 0`, from `bGivenB` (terms 0 and 1, both directions, names 0 and 1).
Comparison class: the same four unobstructed base changes as `fewest_changes_A`.
Cost measure: the number of changes.
The equality is `n + 4 = costB N g`, and `4 = costB N bGivenB`.
-/
/-- Layer: operational specification. For this fixed writing, the fewest unobstructed
changes from `bGivenB` equal `costB`. -/
theorem fewest_changes_B {N : Nat} {g : St} (hN : 1 < N) (hl : Legal g) (hw : Wf N g)
    (hn : Named g) (ha : g.a = 0) (hb : g.b = 1 ∨ g.b = 0) :
    (∃ n, BReach N bGivenB g n ∧ n + 4 = costB N g) ∧
      ∀ n, BReach N bGivenB g n → costB N g ≤ n + 4 := by
  refine ⟨?_, ?_⟩
  · rcases hb with hb | hb
    · by_cases hab : g.A 0 1 = true
      · by_cases hba : g.A 1 0 = true
        · obtain ⟨n, hnreach, he⟩ :=
            reach_of_contains_b (contains_givenB hN hn ha hb hab hba) hl hw
          have hlost := (lostB_values ha).2 hb
          refine ⟨n, hnreach, ?_⟩
          unfold costB
          rw [hlost, if_pos hab, if_pos hba, size_givenB hN] at *
          omega
        · have hrem : BReach N bGivenB bGivenA 1 := by
            rw [← remove_givenB_givenA hN]
            exact Chain.step (Chain.refl bGivenB)
              (BStep.ofRemove bGivenB 1 0 (by omega) (by omega) (givenB_both hN).2)
          obtain ⟨n, hnreach, he⟩ :=
            reach_of_contains_b (contains_givenA hN hn ha hb hab) hl hw
          have hlost := (lostB_values ha).2 hb
          refine ⟨1 + n, Chain.trans hrem hnreach, ?_⟩
          unfold costB
          rw [hlost, if_pos hab, if_neg hba, size_givenA hN] at *
          omega
      · by_cases hba : g.A 1 0 = true
        · have hrem : BReach N bGivenB bOnlyBa 1 := by
            rw [← remove_givenB_only hN]
            exact Chain.step (Chain.refl bGivenB)
              (BStep.ofRemove bGivenB 0 1 (by omega) (by omega) (givenB_both hN).1)
          obtain ⟨n, hnreach, he⟩ :=
            reach_of_contains_b (contains_only hN hn ha hb hba) hl hw
          have hlost := (lostB_values ha).2 hb
          refine ⟨1 + n, Chain.trans hrem hnreach, ?_⟩
          unfold costB
          rw [hlost, if_neg hab, if_pos hba, size_onlyBa hN] at *
          omega
        · have h1 : BStep N bGivenB bOnlyBa := by
            rw [← remove_givenB_only hN]
            exact BStep.ofRemove bGivenB 0 1 (by omega) (by omega) (givenB_both hN).1
          have h2 : BStep N bOnlyBa bCleared := by
            rw [← remove_only_cleared hN]
            exact BStep.ofRemove bOnlyBa 1 0 (by omega) (by omega) (by
              show decide (1 = 1 ∧ 0 = 0) = true
              exact decide_eq_true ⟨rfl, rfl⟩)
          have hpre : BReach N bGivenB bCleared 2 :=
            Chain.step (Chain.step (Chain.refl bGivenB) h1) h2
          obtain ⟨n, hnreach, he⟩ := reach_of_contains_b (contains_cleared hn ha hb) hl hw
          have hlost := (lostB_values ha).2 hb
          refine ⟨2 + n, Chain.trans hpre hnreach, ?_⟩
          unfold costB
          rw [hlost, if_neg hab, if_neg hba, size_cleared hN] at *
          omega
    · have h1 : BStep N bGivenB bOnlyBa := by
        rw [← remove_givenB_only hN]
        exact BStep.ofRemove bGivenB 0 1 (by omega) (by omega) (givenB_both hN).1
      have h2 : BStep N bOnlyBa bCleared := by
        rw [← remove_only_cleared hN]
        exact BStep.ofRemove bOnlyBa 1 0 (by omega) (by omega) (by
          show decide (1 = 1 ∧ 0 = 0) = true
          exact decide_eq_true ⟨rfl, rfl⟩)
      have h3 : BStep N bCleared bOne := by
        rw [← identify_cleared_one hN]
        refine BStep.ofIdentify bCleared 0 1 ?_ ?_ ?_ ?_ ?_ ?_ ?_
        · omega
        · omega
        · show decide (0 < 2) = true
          exact decide_eq_true (by omega)
        · show decide (1 < 2) = true
          exact decide_eq_true (by omega)
        · omega
        · rfl
        · rfl
      have hpre : BReach N bGivenB bOne 3 :=
        Chain.step (Chain.step (Chain.step (Chain.refl bGivenB) h1) h2) h3
      obtain ⟨n, hnreach, he⟩ := reach_of_contains_b (contains_one hn ha hb) hl hw
      have hlost := (lostB_values ha).1 hb
      refine ⟨3 + n, Chain.trans hpre hnreach, ?_⟩
      unfold costB
      rw [hlost, size_one (by omega)] at *
      omega
  · intro n h
    have hc := breach_costB h
    rw [given_costB hN] at hc
    omega

private theorem band_left {a b : Bool} (h : (a && b) = true) : a = true ∧ b = true := by
  cases a <;> cases b
  · cases h
  · cases h
  · cases h
  · cases h
    exact ⟨rfl, rfl⟩

private theorem sstep_keeps {N : Nat} {s t : St} (h : SStep N s t) (hl : Legal s)
    (hw : Wf N s) (hni : NamesIn N s) (hnm : Named s) (hne : s.a ≠ s.b)
    (hab : s.A s.a s.b = true) (hba : s.A s.b s.a = true → True) :
    Legal t ∧ Wf N t ∧ NamesIn N t ∧ Named t ∧ t.a ≠ t.b ∧ t.A t.a t.b = true ∧
      (s.A s.b s.a = true → t.A t.b t.a = true) := by
  cases h with
  | ofAdd _ st =>
    cases st with
    | addTerm t0 ht _hnew =>
      refine ⟨hl, ?_, hni, ?_, hne, hab, fun h => h⟩
      · refine ⟨?_, ?_⟩
        · intro i hi
          have hi' : (if i = t0 then true else s.T i) = true := hi
          by_cases e : i = t0
          · subst e
            exact ht
          · rw [if_neg e] at hi'
            exact hw.1 i hi'
        · intro x y hxy
          have h := hw.2 x y hxy
          refine ⟨?_, ?_⟩
          · show (if x = t0 then true else s.T x) = true
            by_cases e : x = t0
            · rw [if_pos e]
            · rw [if_neg e]
              exact h.1
          · show (if y = t0 then true else s.T y) = true
            by_cases e : y = t0
            · rw [if_pos e]
            · rw [if_neg e]
              exact h.2
      · show (if s.a = t0 then true else s.T s.a) = true ∧
            (if s.b = t0 then true else s.T s.b) = true
        refine ⟨?_, ?_⟩
        · by_cases e : s.a = t0
          · rw [if_pos e]
          · rw [if_neg e]
            exact hnm.1
        · by_cases e : s.b = t0
          · rw [if_pos e]
          · rw [if_neg e]
            exact hnm.2
    | addAssertion x y _hx _hy hxt hyt hxy _hnew =>
      refine ⟨?_, ?_, hni, hnm, hne, ?_, ?_⟩
      · intro z
        show (if z = x ∧ z = y then true else s.A z z) = false
        by_cases e : z = x ∧ z = y
        · obtain ⟨e1, e2⟩ := e
          exact absurd (e1.symm.trans e2) hxy
        · rw [if_neg e]
          exact hl z
      · refine ⟨hw.1, ?_⟩
        intro i j hij
        have hij' : (if i = x ∧ j = y then true else s.A i j) = true := hij
        by_cases e : i = x ∧ j = y
        · obtain ⟨rfl, rfl⟩ := e
          exact ⟨hxt, hyt⟩
        · rw [if_neg e] at hij'
          exact hw.2 i j hij'
      · show (if s.a = x ∧ s.b = y then true else s.A s.a s.b) = true
        by_cases e : s.a = x ∧ s.b = y
        · rw [if_pos e]
        · rw [if_neg e]
          exact hab
      · intro hprev
        show (if s.b = x ∧ s.a = y then true else s.A s.b s.a) = true
        by_cases e : s.b = x ∧ s.a = y
        · rw [if_pos e]
        · rw [if_neg e]
          exact hprev
  | ofIdentify u v hu hv htu _htv hne_uv huv hvu =>
    have hne' : merge u v s.a ≠ merge u v s.b := by
      intro e
      rcases merge_eq_merge hne e with h | h
      · rw [h.1, h.2] at hab
        rw [hab] at huv
        cases huv
      · rw [h.1, h.2] at hab
        rw [hab] at hvu
        cases hvu
    have hab' : imgB s.A u v (merge u v s.a) (merge u v s.b) = true :=
      img_of_asserted hab
    refine ⟨?_, ?_, ?_, ?_, hne', hab', ?_⟩
    · intro z
      show imgB s.A u v z z = false
      cases hz : imgB s.A u v z z with
      | false => rfl
      | true =>
        unfold imgB offB c1B c2B c3B at hz
        rw [Bool.or_eq_true] at hz
        rcases hz with hz | hc3
        · rw [Bool.or_eq_true] at hz
          rcases hz with hz | hc2
          · rw [Bool.or_eq_true] at hz
            rcases hz with hoff | hc1
            · obtain ⟨hA, _⟩ := band_left hoff
              obtain ⟨hA, hx⟩ := band_left hA
              have _hx' : z ≠ v := by
                intro e
                rw [decide_eq_true e] at hx
                cases hx
              rw [hl z] at hA
              cases hA
            · obtain ⟨hx, hrest⟩ := band_left hc1
              have hzu : z = u := of_decide_eq_true hx
              obtain ⟨_, hA⟩ := band_left hrest
              rw [hzu] at hA
              rw [hA] at hvu
              cases hvu
          · obtain ⟨hy, hrest⟩ := band_left hc2
            have hzu : z = u := of_decide_eq_true hy
            obtain ⟨hx, hA⟩ := band_left hrest
            have _hzv : z ≠ v := by
              intro e
              rw [decide_eq_true e] at hx
              cases hx
            rw [hzu] at hA
            rw [hA] at huv
            cases huv
        · obtain ⟨_, hA⟩ := band_left hc3
          rw [hl v] at hA
          cases hA
    · refine ⟨?_, ?_⟩
      · intro i hi
        have hi' : (if i = v then false else s.T i) = true := hi
        by_cases e : i = v
        · rw [if_pos e] at hi'
          cases hi'
        · rw [if_neg e] at hi'
          exact hw.1 i hi'
      · intro x y hxy
        have himg : imgB s.A u v x y = true := hxy
        unfold imgB offB c1B c2B c3B at himg
        rw [Bool.or_eq_true] at himg
        rcases himg with himg | hc3
        · rw [Bool.or_eq_true] at himg
          rcases himg with himg | hc2
          · rw [Bool.or_eq_true] at himg
            rcases himg with hoff | hc1
            · obtain ⟨hA, hy⟩ := band_left hoff
              obtain ⟨hA, hx⟩ := band_left hA
              have hx' : x ≠ v := by intro e; rw [decide_eq_true e] at hx; cases hx
              have hy' : y ≠ v := by intro e; rw [decide_eq_true e] at hy; cases hy
              have hxyT := hw.2 x y hA
              refine ⟨?_, ?_⟩
              · show (if x = v then false else s.T x) = true
                rw [if_neg hx']
                exact hxyT.1
              · show (if y = v then false else s.T y) = true
                rw [if_neg hy']
                exact hxyT.2
            · obtain ⟨hx, hrest⟩ := band_left hc1
              obtain ⟨hy, hA⟩ := band_left hrest
              have hxu : x = u := of_decide_eq_true hx
              have hy' : y ≠ v := by intro e; rw [decide_eq_true e] at hy; cases hy
              have hT := hw.2 v y hA
              refine ⟨?_, ?_⟩
              · show (if x = v then false else s.T x) = true
                rw [hxu, if_neg hne_uv]
                exact htu
              · show (if y = v then false else s.T y) = true
                rw [if_neg hy']
                exact hT.2
          · obtain ⟨hy, hrest⟩ := band_left hc2
            obtain ⟨hx, hA⟩ := band_left hrest
            have hyu : y = u := of_decide_eq_true hy
            have hx' : x ≠ v := by intro e; rw [decide_eq_true e] at hx; cases hx
            have hT := hw.2 x v hA
            refine ⟨?_, ?_⟩
            · show (if x = v then false else s.T x) = true
              rw [if_neg hx']
              exact hT.1
            · show (if y = v then false else s.T y) = true
              rw [hyu, if_neg hne_uv]
              exact htu
        · obtain ⟨hxyU, hA⟩ := band_left hc3
          obtain ⟨hx, hy⟩ := band_left hxyU
          have hxu : x = u := of_decide_eq_true hx
          have hyu : y = u := of_decide_eq_true hy
          refine ⟨?_, ?_⟩
          · show (if x = v then false else s.T x) = true
            rw [hxu, if_neg hne_uv]
            exact htu
          · show (if y = v then false else s.T y) = true
            rw [hyu, if_neg hne_uv]
            exact htu
    · refine ⟨?_, ?_⟩
      · show merge u v s.a < N
        by_cases ha : s.a = v
        · rw [ha, merge_self_right]
          exact hu
        · rw [merge_of_ne ha]
          exact hni.1
      · show merge u v s.b < N
        by_cases hb : s.b = v
        · rw [hb, merge_self_right]
          exact hu
        · rw [merge_of_ne hb]
          exact hni.2
    · show (if merge u v s.a = v then false else s.T (merge u v s.a)) = true ∧
          (if merge u v s.b = v then false else s.T (merge u v s.b)) = true
      refine ⟨?_, ?_⟩
      · by_cases ha : s.a = v
        · rw [ha, merge_self_right, if_neg hne_uv]
          exact htu
        · rw [merge_of_ne ha, if_neg ha]
          exact hnm.1
      · by_cases hb : s.b = v
        · rw [hb, merge_self_right, if_neg hne_uv]
          exact htu
        · rw [merge_of_ne hb, if_neg hb]
          exact hnm.2
    · intro hprev
      exact img_of_asserted hprev

private theorem sreach_keeps {N : Nat} {s t : St} {n : Nat} (h : SReach N s t n)
    (hl : Legal s) (hw : Wf N s) (hni : NamesIn N s) (hnm : Named s)
    (hne : s.a ≠ s.b) (hab : s.A s.a s.b = true) (hba : s.A s.b s.a = true) :
    Legal t ∧ Wf N t ∧ NamesIn N t ∧ Named t ∧ t.a ≠ t.b ∧ t.A t.a t.b = true ∧
      t.A t.b t.a = true := by
  induction h with
  | refl => exact ⟨hl, hw, hni, hnm, hne, hab, hba⟩
  | step _ st ih =>
    have hstep := sstep_keeps st ih.1 ih.2.1 ih.2.2.1 ih.2.2.2.1 ih.2.2.2.2.1
      ih.2.2.2.2.2.1 (fun _ => True.intro)
    exact ⟨hstep.1, hstep.2.1, hstep.2.2.1, hstep.2.2.2.1, hstep.2.2.2.2.1,
      hstep.2.2.2.2.2.1, hstep.2.2.2.2.2.2 ih.2.2.2.2.2.2⟩

private theorem sreach_keeps_A {N : Nat} {s t : St} {n : Nat} (h : SReach N s t n)
    (hl : Legal s) (hw : Wf N s) (hni : NamesIn N s) (hnm : Named s)
    (hne : s.a ≠ s.b) (hab : s.A s.a s.b = true) :
    Legal t ∧ Wf N t ∧ NamesIn N t ∧ Named t ∧ t.a ≠ t.b ∧ t.A t.a t.b = true := by
  induction h with
  | refl => exact ⟨hl, hw, hni, hnm, hne, hab⟩
  | step _ st ih =>
    have hstep := sstep_keeps st ih.1 ih.2.1 ih.2.2.1 ih.2.2.2.1 ih.2.2.2.2.1
      ih.2.2.2.2.2 (fun _ => True.intro)
    exact ⟨hstep.1, hstep.2.1, hstep.2.2.1, hstep.2.2.2.1, hstep.2.2.2.2.1,
      hstep.2.2.2.2.2.1⟩

private theorem givenA_start {N : Nat} (hN : 1 < N) :
    Legal bGivenA ∧ Wf N bGivenA ∧ NamesIn N bGivenA ∧ Named bGivenA ∧
      bGivenA.a ≠ bGivenA.b ∧ bGivenA.A bGivenA.a bGivenA.b = true := by
  refine ⟨?_, ?_, ?_, ?_, ?_, givenA_arb hN⟩
  · intro x
    show decide (x = 0 ∧ x = 1) = false
    exact decide_eq_false (by
      intro h
      obtain ⟨hx, hy⟩ := h
      omega)
  · refine ⟨?_, ?_⟩
    · intro i hi
      have hi' : decide (i < 2) = true := hi
      exact Nat.lt_of_lt_of_le (of_decide_eq_true hi') (Nat.succ_le_of_lt hN)
    · intro x y hxy
      have hxy' : decide (x = 0 ∧ y = 1) = true := hxy
      obtain ⟨rfl, rfl⟩ := of_decide_eq_true hxy'
      exact ⟨by
        show decide ((0 : Nat) < 2) = true
        exact decide_eq_true (by omega), by
        show decide ((1 : Nat) < 2) = true
        exact decide_eq_true (by omega)⟩
  · refine ⟨?_, ?_⟩
    · show (0 : Nat) < N
      omega
    · show (1 : Nat) < N
      exact hN
  · exact ⟨by
      show decide ((0 : Nat) < 2) = true
      exact decide_eq_true (by omega), by
      show decide ((1 : Nat) < 2) = true
      exact decide_eq_true (by omega)⟩
  · show (0 : Nat) ≠ 1
    omega

private theorem givenB_start {N : Nat} (hN : 1 < N) :
    Legal bGivenB ∧ Wf N bGivenB ∧ NamesIn N bGivenB ∧ Named bGivenB ∧
      bGivenB.a ≠ bGivenB.b ∧ bGivenB.A bGivenB.a bGivenB.b = true ∧
      bGivenB.A bGivenB.b bGivenB.a = true := by
  have hboth := givenB_both hN
  refine ⟨?_, ?_, ?_, ?_, ?_, hboth.1, hboth.2⟩
  · intro x
    show decide ((x = 0 ∧ x = 1) ∨ (x = 1 ∧ x = 0)) = false
    exact decide_eq_false (by
      intro h
      rcases h with h | h
      · omega
      · omega)
  · refine ⟨?_, ?_⟩
    · intro i hi
      have hi' : decide (i < 2) = true := hi
      exact Nat.lt_of_lt_of_le (of_decide_eq_true hi') (Nat.succ_le_of_lt hN)
    · intro x y hxy
      have hxy' : decide ((x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 0)) = true := hxy
      rcases of_decide_eq_true hxy' with h | h
      · obtain ⟨rfl, rfl⟩ := h
        exact ⟨by
          show decide ((0 : Nat) < 2) = true
          exact decide_eq_true (by omega), by
          show decide ((1 : Nat) < 2) = true
          exact decide_eq_true (by omega)⟩
      · obtain ⟨rfl, rfl⟩ := h
        exact ⟨by
          show decide ((1 : Nat) < 2) = true
          exact decide_eq_true (by omega), by
          show decide ((0 : Nat) < 2) = true
          exact decide_eq_true (by omega)⟩
  · refine ⟨?_, ?_⟩
    · show (0 : Nat) < N
      omega
    · show (1 : Nat) < N
      exact hN
  · exact ⟨by
      show decide ((0 : Nat) < 2) = true
      exact decide_eq_true (by omega), by
      show decide ((1 : Nat) < 2) = true
      exact decide_eq_true (by omega)⟩
  · show (0 : Nat) ≠ 1
    omega

/-
Task: reach a legal bounded state `g` that keeps both given directions' content — names on
two terms and `g.A g.a g.b` — from `bGivenA`, with the writing `g.a = 0`, `g.b = 1`.
Comparison class: finite sequences of the three second-seed changes (add a term, add an
assertion, identify two present terms with nothing asserted either way). Removals are
outside this class.
Cost measure: the number of changes. On a result it equals the size difference, since no
given is destroyed.
-/
/-- Layer: operational specification. From the fixed writing of `bGivenA`, a state that still
asserts `arb` between names `0` and `1` is reached in exactly `size − 3` second-seed changes. -/
theorem fewest_changes3_A {N : Nat} {g : St} (hN : 1 < N) (hl : Legal g) (hw : Wf N g)
    (hn : Named g) (ha : g.a = 0) (hb : g.b = 1) (hab : g.A 0 1 = true) :
    (∃ n, SReach N bGivenA g n ∧ n + 3 = size N g ∧ lostA g = 0) ∧
      ∀ n, SReach N bGivenA g n → size N g ≤ n + 3 := by
  refine ⟨?_, ?_⟩
  · obtain ⟨n, hnreach, he⟩ := reach_of_contains_s (contains_givenA hN hn ha hb hab) hl hw
    refine ⟨n, hnreach, ?_, (lostA_values ha).1 ⟨hb, hab⟩⟩
    rw [size_givenA hN] at he
    omega
  · intro n h
    have hs := sreach_size h
    rw [size_givenA hN] at hs
    omega

/-
Task: the same as `fewest_changes3_A`, from `bGivenB`, for a state that asserts both
directions between names `0` and `1`.
Comparison class: the three second-seed changes.
Cost measure: the number of changes, equal on a result to the size difference from 4.
-/
/-- Layer: operational specification. From the fixed writing of `bGivenB`, a state that still
asserts both directions between names `0` and `1` is reached in exactly `size − 4` changes. -/
theorem fewest_changes3_B {N : Nat} {g : St} (hN : 1 < N) (hl : Legal g) (hw : Wf N g)
    (hn : Named g) (ha : g.a = 0) (hb : g.b = 1) (hab : g.A 0 1 = true)
    (hba : g.A 1 0 = true) :
    (∃ n, SReach N bGivenB g n ∧ n + 4 = size N g ∧ lostB g = 0) ∧
      ∀ n, SReach N bGivenB g n → size N g ≤ n + 4 := by
  refine ⟨?_, ?_⟩
  · obtain ⟨n, hnreach, he⟩ :=
      reach_of_contains_s (contains_givenB hN hn ha hb hab hba) hl hw
    have hlost := (lostB_values ha).2 hb
    refine ⟨n, hnreach, ?_, by rw [hlost, if_pos hab, if_pos hba]⟩
    rw [size_givenB hN] at he
    omega
  · intro n h
    have hs := sreach_size h
    rw [size_givenB hN] at hs
    omega

/-- Layer: structural obstruction. No second-seed sequence from `bGivenA` reaches the
one-term state. -/
theorem one_term_unreachable_A {N : Nat} (hN : 1 < N) (n : Nat) :
    ¬ SReach N bGivenA bOne n := by
  intro h
  have hs := givenA_start hN
  have hk := sreach_keeps_A h hs.1 hs.2.1 hs.2.2.1 hs.2.2.2.1 hs.2.2.2.2.1 hs.2.2.2.2.2
  exact hk.2.2.2.2.1 rfl

/-- Layer: structural obstruction. No second-seed sequence from `bGivenB` reaches the
one-term state. -/
theorem one_term_unreachable_B {N : Nat} (hN : 1 < N) (n : Nat) :
    ¬ SReach N bGivenB bOne n := by
  intro h
  have hs := givenB_start hN
  have hk := sreach_keeps h hs.1 hs.2.1 hs.2.2.1 hs.2.2.2.1 hs.2.2.2.2.1 hs.2.2.2.2.2.1
    hs.2.2.2.2.2.2
  exact hk.2.2.2.2.1 rfl

/-- Layer: structural obstruction. No second-seed sequence from `bGivenB` reaches `bGivenA`. -/
theorem givenB_never_givenA {N : Nat} (hN : 1 < N) (n : Nat) :
    ¬ SReach N bGivenB bGivenA n := by
  intro h
  have hs := givenB_start hN
  have hk := sreach_keeps h hs.1 hs.2.1 hs.2.2.1 hs.2.2.2.1 hs.2.2.2.2.1 hs.2.2.2.2.2.1
    hs.2.2.2.2.2.2
  have hbra : false = true := hk.2.2.2.2.2.2
  cases hbra

private theorem swap_left (p q : Nat) : swap p q p = q := by
  unfold swap
  rw [if_pos rfl]

private theorem swap_right (p q : Nat) : swap p q q = p := by
  unfold swap
  by_cases h : q = p
  · rw [if_pos h, h]
  · rw [if_neg h, if_pos rfl]

private theorem swap_of_ne {p q x : Nat} (hp : x ≠ p) (hq : x ≠ q) : swap p q x = x := by
  unfold swap
  rw [if_neg hp, if_neg hq]

private theorem swap_invol (p q x : Nat) : swap p q (swap p q x) = x := by
  by_cases hpq : p = q
  · subst hpq
    have hid : ∀ y, swap p p y = y := by
      intro y
      unfold swap
      by_cases h : y = p
      · rw [if_pos h, h]
      · rw [if_neg h, if_neg h]
    rw [hid, hid]
  · by_cases hx : x = p
    · subst hx
      rw [swap_left, swap_right]
    · by_cases hq : x = q
      · subst hq
        rw [swap_right, swap_left]
      · rw [swap_of_ne hx hq, swap_of_ne hx hq]

private theorem swap_lt {p q x N : Nat} (hp : p < N) (hq : q < N) (hx : x < N) :
    swap p q x < N := by
  unfold swap
  by_cases h1 : x = p
  · rw [if_pos h1]; exact hq
  · rw [if_neg h1]
    by_cases h2 : x = q
    · rw [if_pos h2]; exact hp
    · rw [if_neg h2]; exact hx

private theorem c_ne_zero {a b : Nat} (hne : a ≠ b) : swap 0 a b ≠ 0 := by
  intro h
  by_cases hb0 : b = 0
  · rw [hb0, swap_left] at h
    exact hne (h.trans hb0.symm)
  · by_cases hba : b = a
    · exact hne hba.symm
    · rw [swap_of_ne hb0 hba] at h
      exact hb0 h

private theorem place_zero {a b : Nat} (hne : a ≠ b) : place a b 0 = a := by
  have hc : swap 0 a b ≠ 0 := c_ne_zero hne
  unfold place
  rw [swap_of_ne (Nat.succ_ne_zero 0).symm hc.symm, swap_left]

private theorem place_one (a b : Nat) : place a b 1 = b := by
  unfold place
  rw [swap_left, swap_invol]

private theorem unplace_place (a b x : Nat) : unplace a b (place a b x) = x := by
  unfold unplace place
  rw [swap_invol, swap_invol]

private theorem place_unplace (a b x : Nat) : place a b (unplace a b x) = x := by
  unfold place unplace
  rw [swap_invol, swap_invol]

private theorem place_pres {N a b : Nat} (hN : 1 < N) (ha : a < N) (hb : b < N) (hne : a ≠ b) :
    Pres N (place a b) (unplace a b) := by
  have hc : swap 0 a b < N := swap_lt (by omega) ha hb
  refine ⟨?_, ?_, fun i => unplace_place a b i, fun i => place_unplace a b i⟩
  · intro i hi
    exact swap_lt (by omega) ha (swap_lt (by omega) hc hi)
  · intro i hi
    exact swap_lt (by omega) hc (swap_lt (by omega) ha hi)

private theorem any_two {f : Nat → Bool} {N : Nat} (h0 : 0 < N) (h1 : 1 < N)
    (hf : ∀ i, i < N → (f i = true ↔ i = 0 ∨ i = 1)) :
    anyLt f N = anyLt f N := rfl

private theorem rename_given_term {N : Nat} {π ρ : Nat → Nat} (_hp : Pres N π ρ)
    (hN : 1 < N) (j : Nat) :
    (renameN N π bGivenA).T j = decide (j = π 0 ∨ j = π 1) := by
  show anyLt (fun i => bGivenA.T i && decide (π i = j)) N = decide (j = π 0 ∨ j = π 1)
  cases hj : anyLt (fun i => bGivenA.T i && decide (π i = j)) N with
  | true =>
    obtain ⟨i, hi, hf⟩ := anyLt_eq_true.1 hj
    obtain ⟨hT, hq⟩ := band_left hf
    have hi2 : i < 2 := of_decide_eq_true hT
    have hij : j = π i := (of_decide_eq_true hq).symm
    have : j = π 0 ∨ j = π 1 := by
      rcases Nat.lt_or_ge i 1 with h | h
      · have : i = 0 := by omega
        exact Or.inl (this ▸ hij)
      · have : i = 1 := by omega
        exact Or.inr (this ▸ hij)
    exact (decide_eq_true this).symm
  | false =>
    have hT0 : bGivenA.T 0 = true := by
      show decide ((0 : Nat) < 2) = true
      exact decide_eq_true (by omega)
    have hT1 : bGivenA.T 1 = true := by
      show decide ((1 : Nat) < 2) = true
      exact decide_eq_true (by omega)
    have hne0 : π 0 ≠ j := by
      intro e
      have hmem : (bGivenA.T 0 && decide (π 0 = j)) = true := by
        rw [hT0, decide_eq_true e]
        rfl
      have : anyLt (fun i => bGivenA.T i && decide (π i = j)) N = true :=
        anyLt_eq_true.2 ⟨0, ⟨by omega, hmem⟩⟩
      rw [hj] at this
      cases this
    have hne1 : π 1 ≠ j := by
      intro e
      have hmem : (bGivenA.T 1 && decide (π 1 = j)) = true := by
        rw [hT1, decide_eq_true e]
        rfl
      have : anyLt (fun i => bGivenA.T i && decide (π i = j)) N = true :=
        anyLt_eq_true.2 ⟨1, ⟨by omega, hmem⟩⟩
      rw [hj] at this
      cases this
    exact (decide_eq_false (fun h => h.elim hne0.symm hne1.symm)).symm

private theorem rename_given_assert {N : Nat} {π ρ : Nat → Nat} (_hp : Pres N π ρ)
    (hN : 1 < N) (j k : Nat) :
    (renameN N π bGivenA).A j k = decide (j = π 0 ∧ k = π 1) := by
  show anyLt (fun i => anyLt (fun r => bGivenA.A i r && decide (π i = j) &&
      decide (π r = k)) N) N = decide (j = π 0 ∧ k = π 1)
  cases hj : anyLt (fun i => anyLt (fun r => bGivenA.A i r && decide (π i = j) &&
      decide (π r = k)) N) N with
  | true =>
    obtain ⟨i, hi, hf⟩ := anyLt_eq_true.1 hj
    obtain ⟨r, hr, hfr⟩ := anyLt_eq_true.1 hf
    obtain ⟨h1, hk⟩ := band_left hfr
    obtain ⟨hA, hj'⟩ := band_left h1
    obtain ⟨rfl, rfl⟩ := of_decide_eq_true hA
    have hdec : decide (j = π 0 ∧ k = π 1) = true :=
      decide_eq_true ⟨(of_decide_eq_true hj').symm, (of_decide_eq_true hk).symm⟩
    exact hdec.symm
  | false =>
    have hnot : ¬ (j = π 0 ∧ k = π 1) := by
      intro ⟨e0, e1⟩
      have hcell : (bGivenA.A 0 1 && decide (π 0 = j) && decide (π 1 = k)) = true := by
        rw [givenA_arb hN, decide_eq_true e0.symm, decide_eq_true e1.symm]
        rfl
      have inner : anyLt (fun r => bGivenA.A 0 r && decide (π 0 = j) &&
          decide (π r = k)) N = true :=
        anyLt_eq_true.2 ⟨1, ⟨by omega, hcell⟩⟩
      have : anyLt (fun i => anyLt (fun r => bGivenA.A i r && decide (π i = j) &&
          decide (π r = k)) N) N = true :=
        anyLt_eq_true.2 ⟨0, ⟨by omega, inner⟩⟩
      rw [hj] at this
      cases this
    exact (decide_eq_false hnot).symm

private theorem rename_given_size {N : Nat} {π ρ : Nat → Nat} (hp : Pres N π ρ)
    (hN : 1 < N) : size N (renameN N π bGivenA) = 3 := by
  have h01 : π 0 ≠ π 1 := by
    intro e
    have := congrArg ρ e
    rw [hp.left 0, hp.left 1] at this
    cases this
  have ht : cnt (fun j => ind ((renameN N π bGivenA).T j)) N = 2 := by
    rw [cnt_congr (fun j hj => by rw [rename_given_term hp hN j])]
    exact cnt_two (hp.fwd 0 (by omega)) (hp.fwd 1 (by omega)) h01
  have ha : cnt2 (fun j k => ind ((renameN N π bGivenA).A j k)) N N = 1 := by
    rw [cnt2_congr (fun j k _ _ => by rw [rename_given_assert hp hN j k])]
    exact cnt2_cell (hp.fwd 0 (by omega)) (hp.fwd 1 (by omega))
  unfold size
  rw [ht, ha]

private theorem rename_givenB_size {N : Nat} {π ρ : Nat → Nat} (hp : Pres N π ρ)
    (hN : 1 < N) : size N (renameN N π bGivenB) = 4 := by
  have h01 : π 0 ≠ π 1 := by
    intro e
    have := congrArg ρ e
    rw [hp.left 0, hp.left 1] at this
    cases this
  have ht : cnt (fun j => ind ((renameN N π bGivenB).T j)) N = 2 := by
    have hterm : ∀ j, (renameN N π bGivenB).T j = decide (j = π 0 ∨ j = π 1) := by
      intro j
      show anyLt (fun i => bGivenB.T i && decide (π i = j)) N =
        decide (j = π 0 ∨ j = π 1)
      rw [show bGivenB.T = bGivenA.T from rfl]
      exact rename_given_term hp hN j
    rw [cnt_congr (fun j _ => by rw [hterm j])]
    exact cnt_two (hp.fwd 0 (by omega)) (hp.fwd 1 (by omega)) h01
  have ha : cnt2 (fun j k => ind ((renameN N π bGivenB).A j k)) N N = 2 := by
    have hboth := givenB_both hN
    have hpt : ∀ j k, ind ((renameN N π bGivenB).A j k) =
        ind (decide (j = π 0 ∧ k = π 1)) + ind (decide (j = π 1 ∧ k = π 0)) := by
      intro j k
      have hiff : (renameN N π bGivenB).A j k = true ↔
          (j = π 0 ∧ k = π 1) ∨ (j = π 1 ∧ k = π 0) := by
        constructor
        · intro h
          unfold renameN at h
          obtain ⟨i, hi, hf⟩ := anyLt_eq_true.1 h
          obtain ⟨r, hr, hfr⟩ := anyLt_eq_true.1 hf
          obtain ⟨h1, hk⟩ := band_left hfr
          obtain ⟨hA, hj⟩ := band_left h1
          rcases of_decide_eq_true hA with hab | hba
          · obtain ⟨rfl, rfl⟩ := hab
            exact Or.inl ⟨(of_decide_eq_true hj).symm, (of_decide_eq_true hk).symm⟩
          · obtain ⟨rfl, rfl⟩ := hba
            exact Or.inr ⟨(of_decide_eq_true hj).symm, (of_decide_eq_true hk).symm⟩
        · intro h
          rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact anyLt_eq_true.2 ⟨0, ⟨by omega, anyLt_eq_true.2 ⟨1, ⟨by omega, by
              rw [hboth.1, decide_eq_true rfl, decide_eq_true rfl]
              rfl⟩⟩⟩⟩
          · exact anyLt_eq_true.2 ⟨1, ⟨by omega, anyLt_eq_true.2 ⟨0, ⟨by omega, by
              rw [hboth.2, decide_eq_true rfl, decide_eq_true rfl]
              rfl⟩⟩⟩⟩
      have hdec : (renameN N π bGivenB).A j k =
          decide ((j = π 0 ∧ k = π 1) ∨ (j = π 1 ∧ k = π 0)) := by
        cases hA : (renameN N π bGivenB).A j k with
        | true =>
          rw [decide_eq_true ((hiff).1 hA)]
        | false =>
          rw [decide_eq_false (fun h => by
            have := hiff.2 h
            rw [hA] at this
            cases this)]
      rw [hdec]
      exact ind_add_excl (fun h => h01 (h.1.1.symm.trans h.2.1))
    rw [cnt2_congr (fun j k _ _ => hpt j k), cnt2_add,
      cnt2_cell (hp.fwd 0 (by omega)) (hp.fwd 1 (by omega)),
      cnt2_cell (hp.fwd 1 (by omega)) (hp.fwd 0 (by omega))]
  unfold size
  rw [ht, ha]

private theorem contains_renamed_A {N : Nat} {g : St} {π ρ : Nat → Nat}
    (hp : Pres N π ρ) (hN : 1 < N) (hn : Named g) (hab : g.A g.a g.b = true)
    (ha : g.a = π 0) (hb : g.b = π 1) : Contains (renameN N π bGivenA) g := by
  refine ⟨?_, ?_, ha.symm, hb.symm⟩
  · intro j hj
    rw [rename_given_term hp hN j] at hj
    rcases of_decide_eq_true hj with h | h
    · rw [h, ← ha]; exact hn.1
    · rw [h, ← hb]; exact hn.2
  · intro j k hjk
    rw [rename_given_assert hp hN j k] at hjk
    obtain ⟨rfl, rfl⟩ := of_decide_eq_true hjk
    rw [← ha, ← hb]
    exact hab

private theorem contains_renamed_B {N : Nat} {g : St} {π ρ : Nat → Nat}
    (hp : Pres N π ρ) (hN : 1 < N) (hn : Named g)
    (hab : g.A g.a g.b = true) (hba : g.A g.b g.a = true)
    (ha : g.a = π 0) (hb : g.b = π 1) : Contains (renameN N π bGivenB) g := by
  refine ⟨?_, ?_, ha.symm, hb.symm⟩
  · intro j hj
    have hT : (renameN N π bGivenB).T j = (renameN N π bGivenA).T j := by
      unfold renameN
      rfl
    rw [hT, rename_given_term hp hN j] at hj
    rcases of_decide_eq_true hj with h | h
    · rw [h, ← ha]; exact hn.1
    · rw [h, ← hb]; exact hn.2
  · intro j k hjk
    unfold renameN at hjk
    obtain ⟨i, hi, hf⟩ := anyLt_eq_true.1 hjk
    obtain ⟨r, hr, hfr⟩ := anyLt_eq_true.1 hf
    obtain ⟨h1, hk⟩ := band_left hfr
    obtain ⟨hA, hj⟩ := band_left h1
    have hij : j = π i := (of_decide_eq_true hj).symm
    have hrk : k = π r := (of_decide_eq_true hk).symm
    rcases of_decide_eq_true hA with hab0 | hba0
    · obtain ⟨rfl, rfl⟩ := hab0
      rw [hij, hrk, ← ha, ← hb]
      exact hab
    · obtain ⟨rfl, rfl⟩ := hba0
      rw [hij, hrk, ← hb, ← ha]
      exact hba

private theorem renamed_givenA_ok {N : Nat} {π ρ : Nat → Nat} (hp : Pres N π ρ)
    (hN : 1 < N) :
    Legal (renameN N π bGivenA) ∧ Wf N (renameN N π bGivenA) ∧
      NamesIn N (renameN N π bGivenA) ∧ Named (renameN N π bGivenA) ∧
      (renameN N π bGivenA).a ≠ (renameN N π bGivenA).b ∧
      (renameN N π bGivenA).A (renameN N π bGivenA).a (renameN N π bGivenA).b = true := by
  have h01 : π 0 ≠ π 1 := by
    intro e
    exact absurd (congrArg ρ e) (by rw [hp.left 0, hp.left 1]; omega)
  refine ⟨?_, ?_, ⟨hp.fwd 0 (by omega), hp.fwd 1 (by omega)⟩, ?_, h01, ?_⟩
  · intro x
    rw [rename_given_assert hp hN x x]
    exact decide_eq_false (fun h => h01 (h.1.symm.trans h.2))
  · refine ⟨?_, ?_⟩
    · intro i hi
      rw [rename_given_term hp hN i] at hi
      rcases of_decide_eq_true hi with h | h
      · rw [h]; exact hp.fwd 0 (by omega)
      · rw [h]; exact hp.fwd 1 (by omega)
    · intro x y hxy
      rw [rename_given_assert hp hN x y] at hxy
      obtain ⟨rfl, rfl⟩ := of_decide_eq_true hxy
      refine ⟨?_, ?_⟩
      · rw [rename_given_term hp hN (π 0), decide_eq_true (Or.inl rfl)]
      · rw [rename_given_term hp hN (π 1), decide_eq_true (Or.inr rfl)]
  · refine ⟨?_, ?_⟩
    · show (renameN N π bGivenA).T (π 0) = true
      rw [rename_given_term hp hN (π 0)]
      exact decide_eq_true (Or.inl rfl)
    · show (renameN N π bGivenA).T (π 1) = true
      rw [rename_given_term hp hN (π 1)]
      exact decide_eq_true (Or.inr rfl)
  · show (renameN N π bGivenA).A (π 0) (π 1) = true
    rw [rename_given_assert hp hN (π 0) (π 1)]
    exact decide_eq_true ⟨rfl, rfl⟩

private theorem renamed_givenB_ok {N : Nat} {π ρ : Nat → Nat} (hp : Pres N π ρ)
    (hN : 1 < N) :
    Legal (renameN N π bGivenB) ∧ Wf N (renameN N π bGivenB) ∧
      NamesIn N (renameN N π bGivenB) ∧ Named (renameN N π bGivenB) ∧
      (renameN N π bGivenB).a ≠ (renameN N π bGivenB).b ∧
      (renameN N π bGivenB).A (renameN N π bGivenB).a (renameN N π bGivenB).b = true ∧
      (renameN N π bGivenB).A (renameN N π bGivenB).b (renameN N π bGivenB).a = true := by
  have h01 : π 0 ≠ π 1 := by
    intro e
    exact absurd (congrArg ρ e) (by rw [hp.left 0, hp.left 1]; omega)
  have hboth := givenB_both hN
  refine ⟨?_, ?_, ⟨hp.fwd 0 (by omega), hp.fwd 1 (by omega)⟩, ?_, h01, ?_, ?_⟩
  · intro x
    show anyLt (fun i => anyLt (fun r => bGivenB.A i r && decide (π i = x) &&
        decide (π r = x)) N) N = false
    cases h : anyLt (fun i => anyLt (fun r => bGivenB.A i r && decide (π i = x) &&
        decide (π r = x)) N) N with
    | false => rfl
    | true =>
      obtain ⟨i, hi, hf⟩ := anyLt_eq_true.1 h
      obtain ⟨r, hr, hfr⟩ := anyLt_eq_true.1 hf
      obtain ⟨h1, hk⟩ := band_left hfr
      obtain ⟨hA, hj⟩ := band_left h1
      have hpi : π i = π r := (of_decide_eq_true hj).trans (of_decide_eq_true hk).symm
      have hir : i = r := by
        have heq := congrArg ρ hpi
        rw [hp.left i, hp.left r] at heq
        exact heq
      rw [hir] at hA
      rw [(givenB_start hN).1 r] at hA
      cases hA
  · refine ⟨?_, ?_⟩
    · intro j hj
      unfold renameN at hj
      obtain ⟨i, hi, hf⟩ := anyLt_eq_true.1 hj
      obtain ⟨hT, _⟩ := band_left hf
      have hi2 : i < 2 := of_decide_eq_true hT
      have : j = π i := (of_decide_eq_true (band_left hf).2).symm
      rw [this]
      exact hp.fwd i (Nat.lt_of_lt_of_le hi2 (Nat.succ_le_of_lt hN))
    · intro x y hxy
      unfold renameN at hxy
      obtain ⟨i, _hi, hf⟩ := anyLt_eq_true.1 hxy
      obtain ⟨r, _hr, hfr⟩ := anyLt_eq_true.1 hf
      obtain ⟨h1, hk⟩ := band_left hfr
      obtain ⟨hA, hj⟩ := band_left h1
      have hx : x = π i := (of_decide_eq_true hj).symm
      have hy : y = π r := (of_decide_eq_true hk).symm
      have hi2 : i < 2 := by
        rcases of_decide_eq_true hA with h | h
        · obtain ⟨rfl, rfl⟩ := h
          omega
        · obtain ⟨rfl, rfl⟩ := h
          omega
      have hr2 : r < 2 := by
        rcases of_decide_eq_true hA with h | h
        · obtain ⟨rfl, rfl⟩ := h
          omega
        · obtain ⟨rfl, rfl⟩ := h
          omega
      refine ⟨?_, ?_⟩
      · rw [hx]
        unfold renameN
        exact anyLt_eq_true.2 ⟨i, Nat.lt_of_lt_of_le hi2 (Nat.succ_le_of_lt hN), by
          rw [show bGivenB.T i = decide (i < 2) from rfl, decide_eq_true hi2,
            decide_eq_true rfl]
          rfl⟩
      · rw [hy]
        unfold renameN
        exact anyLt_eq_true.2 ⟨r, Nat.lt_of_lt_of_le hr2 (Nat.succ_le_of_lt hN), by
          rw [show bGivenB.T r = decide (r < 2) from rfl, decide_eq_true hr2,
            decide_eq_true rfl]
          rfl⟩
  · refine ⟨?_, ?_⟩
    · show anyLt (fun i => bGivenB.T i && decide (π i = π 0)) N = true
      exact anyLt_eq_true.2 ⟨0, ⟨by omega, by
        have hT0 : bGivenB.T 0 = true := by
          show decide ((0 : Nat) < 2) = true
          exact decide_eq_true (by omega)
        rw [hT0, decide_eq_true rfl]
        rfl⟩⟩
    · show anyLt (fun i => bGivenB.T i && decide (π i = π 1)) N = true
      exact anyLt_eq_true.2 ⟨1, ⟨by omega, by
        have hT1 : bGivenB.T 1 = true := by
          show decide ((1 : Nat) < 2) = true
          exact decide_eq_true (by omega)
        rw [hT1, decide_eq_true rfl]
        rfl⟩⟩
  · show anyLt (fun i => anyLt (fun r => bGivenB.A i r && decide (π i = π 0) &&
        decide (π r = π 1)) N) N = true
    exact anyLt_eq_true.2 ⟨0, ⟨by omega, anyLt_eq_true.2 ⟨1, ⟨by omega, by
      rw [hboth.1, decide_eq_true rfl, decide_eq_true rfl]
      rfl⟩⟩⟩⟩
  · show anyLt (fun i => anyLt (fun r => bGivenB.A i r && decide (π i = π 1) &&
        decide (π r = π 0)) N) N = true
    exact anyLt_eq_true.2 ⟨1, ⟨by omega, anyLt_eq_true.2 ⟨0, ⟨by omega, by
      rw [hboth.2, decide_eq_true rfl, decide_eq_true rfl]
      rfl⟩⟩⟩⟩

/-- Layer: operational specification. A bounded state is reached from some bound-preserving
writing of `bGivenA` exactly when it is legal, supported in the bound, named on two terms,
and asserts `arb`. -/
theorem result_iff_A {N : Nat} {g : St} (hN : 1 < N) :
    (∃ π ρ n, Pres N π ρ ∧ SReach N (renameN N π bGivenA) g n) ↔
      Legal g ∧ Wf N g ∧ NamesIn N g ∧ Named g ∧ g.a ≠ g.b ∧ g.A g.a g.b = true := by
  constructor
  · rintro ⟨π, ρ, n, hp, h⟩
    have hs := renamed_givenA_ok hp hN
    have hk := sreach_keeps_A h hs.1 hs.2.1 hs.2.2.1 hs.2.2.2.1 hs.2.2.2.2.1 hs.2.2.2.2.2
    exact ⟨hk.1, hk.2.1, hk.2.2.1, hk.2.2.2.1, hk.2.2.2.2.1, hk.2.2.2.2.2⟩
  · rintro ⟨hl, hw, hni, hn, hne, hab⟩
    have hp := place_pres hN hni.1 hni.2 hne
    have ha : g.a = place g.a g.b 0 := (place_zero hne).symm
    have hb : g.b = place g.a g.b 1 := (place_one g.a g.b).symm
    obtain ⟨n, hnreach, _⟩ := reach_of_contains_s
      (contains_renamed_A hp hN hn hab ha hb) hl hw
    exact ⟨place g.a g.b, unplace g.a g.b, n, hp, hnreach⟩

/-- Layer: operational specification. A bounded state is reached from some bound-preserving
writing of `bGivenB` exactly when it is legal, supported in the bound, named on two terms,
and asserts both directions. -/
theorem result_iff_B {N : Nat} {g : St} (hN : 1 < N) :
    (∃ π ρ n, Pres N π ρ ∧ SReach N (renameN N π bGivenB) g n) ↔
      Legal g ∧ Wf N g ∧ NamesIn N g ∧ Named g ∧ g.a ≠ g.b ∧ g.A g.a g.b = true ∧
        g.A g.b g.a = true := by
  constructor
  · rintro ⟨π, ρ, n, hp, h⟩
    have hs := renamed_givenB_ok hp hN
    have hk := sreach_keeps h hs.1 hs.2.1 hs.2.2.1 hs.2.2.2.1 hs.2.2.2.2.1 hs.2.2.2.2.2.1
      hs.2.2.2.2.2.2
    exact ⟨hk.1, hk.2.1, hk.2.2.1, hk.2.2.2.1, hk.2.2.2.2.1, hk.2.2.2.2.2.1, hk.2.2.2.2.2.2⟩
  · rintro ⟨hl, hw, hni, hn, hne, hab, hba⟩
    have hp := place_pres hN hni.1 hni.2 hne
    have ha : g.a = place g.a g.b 0 := (place_zero hne).symm
    have hb : g.b = place g.a g.b 1 := (place_one g.a g.b).symm
    obtain ⟨n, hnreach, _⟩ := reach_of_contains_s
      (contains_renamed_B hp hN hn hab hba ha hb) hl hw
    exact ⟨place g.a g.b, unplace g.a g.b, n, hp, hnreach⟩

/-
Task: reach `g` from a bound-preserving rewriting of `bGivenA`. The rewriting is a
bijection of `0 … N − 1` extended by the identity outside the bound (`Pres`).
Comparison class: finite sequences of the three second-seed changes, from every such writing.
Cost measure: the number of changes. The minimum equals `size N g − 3`.
-/
/-- Layer: operational specification. Every bound-preserving writing of `bGivenA` takes at
least `size − 3` second-seed changes to reach `g`, and one writing attains that number. -/
theorem fewest_changes3_every_writing_A {N : Nat} {g : St} (hN : 1 < N) (hl : Legal g)
    (hw : Wf N g) (hni : NamesIn N g) (hn : Named g) (hne : g.a ≠ g.b)
    (hab : g.A g.a g.b = true) :
    (∃ π ρ n, Pres N π ρ ∧ SReach N (renameN N π bGivenA) g n ∧ n + 3 = size N g) ∧
      ∀ π ρ n, Pres N π ρ → SReach N (renameN N π bGivenA) g n → size N g ≤ n + 3 := by
  refine ⟨?_, ?_⟩
  · have hp := place_pres hN hni.1 hni.2 hne
    have ha : g.a = place g.a g.b 0 := (place_zero hne).symm
    have hb : g.b = place g.a g.b 1 := (place_one g.a g.b).symm
    obtain ⟨n, hnreach, he⟩ := reach_of_contains_s
      (contains_renamed_A hp hN hn hab ha hb) hl hw
    refine ⟨place g.a g.b, unplace g.a g.b, n, hp, hnreach, ?_⟩
    rw [rename_given_size hp hN] at he
    omega
  · intro π ρ n hp h
    have hs := sreach_size h
    rw [rename_given_size hp hN] at hs
    omega

/-
Task: reach `g` from a bound-preserving rewriting of `bGivenB`.
Comparison class: finite sequences of the three second-seed changes, from every such writing.
Cost measure: the number of changes. The minimum equals `size N g − 4`.
-/
/-- Layer: operational specification. Every bound-preserving writing of `bGivenB` takes at
least `size − 4` second-seed changes to reach `g`, and one writing attains that number. -/
theorem fewest_changes3_every_writing_B {N : Nat} {g : St} (hN : 1 < N) (hl : Legal g)
    (hw : Wf N g) (hni : NamesIn N g) (hn : Named g) (hne : g.a ≠ g.b)
    (hab : g.A g.a g.b = true) (hba : g.A g.b g.a = true) :
    (∃ π ρ n, Pres N π ρ ∧ SReach N (renameN N π bGivenB) g n ∧ n + 4 = size N g) ∧
      ∀ π ρ n, Pres N π ρ → SReach N (renameN N π bGivenB) g n → size N g ≤ n + 4 := by
  refine ⟨?_, ?_⟩
  · have hp := place_pres hN hni.1 hni.2 hne
    have ha : g.a = place g.a g.b 0 := (place_zero hne).symm
    have hb : g.b = place g.a g.b 1 := (place_one g.a g.b).symm
    obtain ⟨n, hnreach, he⟩ := reach_of_contains_s
      (contains_renamed_B hp hN hn hab hba ha hb) hl hw
    refine ⟨place g.a g.b, unplace g.a g.b, n, hp, hnreach, ?_⟩
    rw [rename_givenB_size hp hN] at he
    omega
  · intro π ρ n hp h
    have hs := sreach_size h
    rw [rename_givenB_size hp hN] at hs
    omega

private theorem carries_id (s : St) : Carries (fun x => x) s s :=
  ⟨fun _ h => h, fun _ _ h => h, rfl, rfl⟩

private theorem carries_comp {q q' : Nat → Nat} {s t u : St} (h : Carries q s t)
    (h' : Carries q' t u) : Carries (fun x => q' (q x)) s u :=
  ⟨fun x hx => h'.terms _ (h.terms x hx),
   fun x y hxy => h'.asserted _ _ (h.asserted x y hxy),
   by rw [h.name_a, h'.name_a], by rw [h.name_b, h'.name_b]⟩

private theorem idstep_carries {N : Nat} {s t : St} (h : IdStep N s t) : ∃ q, Carries q s t := by
  cases h with
  | ofIdentify u v hu hv htu htv hne huv hvu =>
    refine ⟨merge u v, ?_, ?_, rfl, rfl⟩
    · intro x hx
      by_cases hvx : x = v
      · rw [hvx, merge_self_right]
        show (if u = v then false else s.T u) = true
        rw [if_neg hne]
        exact htu
      · rw [merge_of_ne hvx]
        show (if x = v then false else s.T x) = true
        rw [if_neg hvx]
        exact hx
    · intro x y hxy
      exact img_of_asserted hxy

private theorem idreach_carries {N : Nat} {s t : St} {n : Nat} (h : IdReach N s t n) :
    ∃ q, Carries q s t := by
  induction h with
  | refl => exact ⟨fun x => x, carries_id _⟩
  | step _ st ih =>
    obtain ⟨q, hq⟩ := ih
    obtain ⟨q', hq'⟩ := idstep_carries st
    exact ⟨fun x => q' (q x), carries_comp hq hq'⟩

private theorem sstep_carries {N : Nat} {s t : St} (h : SStep N s t) : ∃ q, Carries q s t := by
  cases h with
  | ofAdd _ st =>
    cases st with
    | addTerm t0 _ht _hn =>
      refine ⟨fun x => x, ?_, ?_, rfl, rfl⟩
      · intro x hx
        show (if x = t0 then true else s.T x) = true
        by_cases e : x = t0
        · rw [if_pos e]
        · rw [if_neg e]
          exact hx
      · intro x y hxy
        exact hxy
    | addAssertion x y _hx _hy _hxt _hyt _hxy _hn =>
      refine ⟨fun z => z, ?_, ?_, rfl, rfl⟩
      · intro z hz
        exact hz
      · intro i j hij
        show (if i = x ∧ j = y then true else s.A i j) = true
        by_cases h : i = x ∧ j = y
        · rw [if_pos h]
        · rw [if_neg h]
          exact hij
  | ofIdentify u v hu hv htu htv hne huv hvu =>
    exact idstep_carries (IdStep.ofIdentify s u v hu hv htu htv hne huv hvu)

/-- Layer: structural obstruction. Every second-seed sequence carries terms, assertions,
and names. -/
theorem carrying_only_if {N : Nat} {s t : St} {n : Nat} (h : SReach N s t n) :
    ∃ q, Carries q s t := by
  induction h with
  | refl => exact ⟨fun x => x, carries_id _⟩
  | step _ st ih =>
    obtain ⟨q, hq⟩ := ih
    obtain ⟨q', hq'⟩ := sstep_carries st
    exact ⟨fun x => q' (q x), carries_comp hq hq'⟩

private theorem carries_legal {q : Nat → Nat} {s t : St} (hc : Carries q s t) (hl : Legal t) :
    Legal s := by
  intro x
  cases h : s.A x x with
  | false => rfl
  | true =>
    have := hc.asserted x x h
    rw [hl (q x)] at this
    cases this

private theorem merge_agrees {q : Nat → Nat} {u v x : Nat} (hq : q u = q v) :
    q (merge u v x) = q x := by
  by_cases hx : x = v
  · rw [hx, merge_self_right, hq]
  · rw [merge_of_ne hx]

private theorem carries_after_identify {q : Nat → Nat} {s t : St} {u v : Nat}
    (hc : Carries q s t) (hl : Legal s) (hq : q u = q v) (hne : u ≠ v)
    (htu : s.T u = true) (huv : s.A u v = false) (hvu : s.A v u = false) :
    Carries q (identifyB s u v) t := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x hx
    have hx' : (if x = v then false else s.T x) = true := hx
    by_cases hvx : x = v
    · rw [if_pos hvx] at hx'
      cases hx'
    · rw [if_neg hvx] at hx'
      exact hc.terms x hx'
  · intro x y hxy
    have himg : imgB s.A u v x y = true := hxy
    unfold imgB at himg
    rw [Bool.or_eq_true] at himg
    rcases himg with himg | hc3
    · rw [Bool.or_eq_true] at himg
      rcases himg with himg | hc2
      · rw [Bool.or_eq_true] at himg
        rcases himg with hoff | hc1
        · obtain ⟨hA, _⟩ := band_left hoff
          obtain ⟨hA, _⟩ := band_left hA
          exact hc.asserted x y hA
        · obtain ⟨hx, hrest⟩ := band_left hc1
          obtain ⟨_, hA⟩ := band_left hrest
          have hxu : x = u := of_decide_eq_true hx
          have := hc.asserted v _ hA
          rw [← hq, ← hxu] at this
          exact this
      · obtain ⟨hy, hrest⟩ := band_left hc2
        obtain ⟨_, hA⟩ := band_left hrest
        have hyu : y = u := of_decide_eq_true hy
        have := hc.asserted _ v hA
        rw [← hq, ← hyu] at this
        exact this
    · obtain ⟨_, hA⟩ := band_left hc3
      rw [hl v] at hA
      cases hA
  · show q (merge u v s.a) = t.a
    rw [merge_agrees hq, hc.name_a]
  · show q (merge u v s.b) = t.b
    rw [merge_agrees hq, hc.name_b]

private theorem identify_legal {N : Nat} {s : St} {u v : Nat} (hl : Legal s)
    (_hu : u < N) (_hv : v < N) (_htu : s.T u = true) (_htv : s.T v = true) (_hne : u ≠ v)
    (huv : s.A u v = false) (hvu : s.A v u = false) (_hw : Wf N s) :
    Legal (identifyB s u v) := by
  intro z
  show imgB s.A u v z z = false
  cases hz : imgB s.A u v z z with
  | false => rfl
  | true =>
    unfold imgB at hz
    rw [Bool.or_eq_true] at hz
    rcases hz with hz | hc3
    · rw [Bool.or_eq_true] at hz
      rcases hz with hz | hc2
      · rw [Bool.or_eq_true] at hz
        rcases hz with hoff | hc1
        · obtain ⟨hAnd, _⟩ := band_left hoff
          obtain ⟨hA, _⟩ := band_left hAnd
          rw [hl z] at hA
          cases hA
        · obtain ⟨hx, hrest⟩ := band_left hc1
          obtain ⟨_, hA⟩ := band_left hrest
          rw [of_decide_eq_true hx, hvu] at hA
          cases hA
      · obtain ⟨hy, hrest⟩ := band_left hc2
        obtain ⟨_, hA⟩ := band_left hrest
        rw [of_decide_eq_true hy, huv] at hA
        cases hA
    · obtain ⟨_, hA⟩ := band_left hc3
      rw [hl v] at hA
      cases hA

private theorem identify_wf {N : Nat} {s : St} {u v : Nat} (hw : Wf N s) (_hl : Legal s)
    (_hu : u < N) (_hv : v < N) (htu : s.T u = true) (_htv : s.T v = true) (hne : u ≠ v)
    (_huv : s.A u v = false) (_hvu : s.A v u = false) : Wf N (identifyB s u v) := by
  refine ⟨?_, ?_⟩
  · intro i hi
    have hi' : (if i = v then false else s.T i) = true := hi
    by_cases e : i = v
    · rw [if_pos e] at hi'
      cases hi'
    · rw [if_neg e] at hi'
      exact hw.1 i hi'
  · intro x y hxy
    have himg : imgB s.A u v x y = true := hxy
    unfold imgB at himg
    rw [Bool.or_eq_true] at himg
    rcases himg with himg | hc3
    · rw [Bool.or_eq_true] at himg
      rcases himg with himg | hc2
      · rw [Bool.or_eq_true] at himg
        rcases himg with hoff | hc1
        · obtain ⟨hAnd, hyn⟩ := band_left hoff
          obtain ⟨hA, hxn⟩ := band_left hAnd
          have hx' : x ≠ v := by intro e; rw [decide_eq_true e] at hxn; cases hxn
          have hy' : y ≠ v := by intro e; rw [decide_eq_true e] at hyn; cases hyn
          have hxyT := hw.2 x y hA
          refine ⟨?_, ?_⟩
          · show (if x = v then false else s.T x) = true
            rw [if_neg hx']
            exact hxyT.1
          · show (if y = v then false else s.T y) = true
            rw [if_neg hy']
            exact hxyT.2
        · obtain ⟨hx, hrest⟩ := band_left hc1
          obtain ⟨hyn, hA⟩ := band_left hrest
          have hxu : x = u := of_decide_eq_true hx
          have hy' : y ≠ v := by intro e; rw [decide_eq_true e] at hyn; cases hyn
          have hT := hw.2 v y hA
          refine ⟨?_, ?_⟩
          · show (if x = v then false else s.T x) = true
            rw [hxu, if_neg hne]
            exact htu
          · show (if y = v then false else s.T y) = true
            rw [if_neg hy']
            exact hT.2
      · obtain ⟨hy, hrest⟩ := band_left hc2
        obtain ⟨hxn, hA⟩ := band_left hrest
        have hyu : y = u := of_decide_eq_true hy
        have hx' : x ≠ v := by intro e; rw [decide_eq_true e] at hxn; cases hxn
        have hT := hw.2 x v hA
        refine ⟨?_, ?_⟩
        · show (if x = v then false else s.T x) = true
          rw [if_neg hx']
          exact hT.1
        · show (if y = v then false else s.T y) = true
          rw [hyu, if_neg hne]
          exact htu
    · obtain ⟨hxyU, _⟩ := band_left hc3
      obtain ⟨hx, hy⟩ := band_left hxyU
      have hxu : x = u := of_decide_eq_true hx
      have hyu : y = u := of_decide_eq_true hy
      refine ⟨?_, ?_⟩
      · show (if x = v then false else s.T x) = true
        rw [hxu, if_neg hne]
        exact htu
      · show (if y = v then false else s.T y) = true
        rw [hyu, if_neg hne]
        exact htu

private theorem collide_pair {N : Nat} {q : Nat → Nat} {s : St}
    (h : collides N q s = true) :
    ∃ u v, u < v ∧ v < N ∧ s.T u = true ∧ s.T v = true ∧ q u = q v := by
  obtain ⟨u, hu, hf⟩ := anyLt_eq_true.1 h
  obtain ⟨hTu, hinner⟩ := band_left hf
  obtain ⟨v, hv, hvf⟩ := anyLt_eq_true.1 hinner
  obtain ⟨h1, hq⟩ := band_left hvf
  obtain ⟨hTv, hlt⟩ := band_left h1
  exact ⟨u, v, of_decide_eq_true hlt, hv, hTu, hTv, of_decide_eq_true hq⟩

private theorem not_collide_injective {N : Nat} {q : Nat → Nat} {s : St}
    (h : collides N q s = false) : InjectiveOn N q s := by
  intro x y hx hy htx hty hq
  rcases Nat.lt_trichotomy x y with hlt | heq | hgt
  · have hc : collides N q s = true := anyLt_eq_true.2 ⟨x, hx, by
      rw [htx]
      exact anyLt_eq_true.2 ⟨y, hy, by
        rw [hty, decide_eq_true hlt, decide_eq_true hq]
        rfl⟩⟩
    rw [h] at hc
    cases hc
  · exact heq
  · have hc : collides N q s = true := anyLt_eq_true.2 ⟨y, hy, by
      rw [hty]
      exact anyLt_eq_true.2 ⟨x, hx, by
        rw [htx, decide_eq_true hgt, decide_eq_true hq.symm]
        rfl⟩⟩
    rw [h] at hc
    cases hc

private theorem term_count_pos {N : Nat} {s : St} {u : Nat} (hu : u < N) (ht : s.T u = true) :
    0 < cnt (fun i => ind (s.T i)) N := by
  have : cnt (fun i => ind (s.T i)) N ≥ 1 := by
    have hpt : ∀ i, i < N → (if i = u then 1 else 0) ≤ ind (s.T i) := by
      intro i _
      by_cases h : i = u
      · rw [if_pos h, h, ht]
        unfold ind
        exact Nat.le_refl _
      · rw [if_neg h]
        omega
    have := cnt_mono hpt
    rw [cnt_pick (g := 1) hu] at this
    exact this
  omega

private theorem collapse_exists (N : Nat) (q : Nat → Nat) (t : St) (ht : Wf N t)
    (hlt : Legal t) :
    ∀ n s, cnt (fun i => ind (s.T i)) N = n → Wf N s → Legal s → Carries q s t →
      ∃ s1 k, IdReach N s s1 k ∧ Carries q s1 t ∧ InjectiveOn N q s1 ∧ Wf N s1 ∧
        Legal s1 := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
    intro s hn hs hls hc
    cases hcol : collides N q s with
    | false =>
      exact ⟨s, 0, Chain.refl s, hc, not_collide_injective hcol, hs, hls⟩
    | true =>
      obtain ⟨u, v, hlt_uv, hv, htu, htv, hq⟩ := collide_pair hcol
      have hu : u < N := Nat.lt_trans hlt_uv hv
      have hne : u ≠ v := by omega
      have huv : s.A u v = false := by
        cases h : s.A u v with
        | false => rfl
        | true =>
          have := hc.asserted u v h
          rw [hq] at this
          rw [hlt (q v)] at this
          cases this
      have hvu : s.A v u = false := by
        cases h : s.A v u with
        | false => rfl
        | true =>
          have := hc.asserted v u h
          rw [← hq] at this
          rw [hlt (q u)] at this
          cases this
      let s' := identifyB s u v
      have hdrop := term_drop (T := s.T) hv htv
      have hn' : cnt (fun i => ind (s'.T i)) N = n - 1 := by
        have : cnt (fun i => ind (s'.T i)) N + 1 = n := by
          rw [← hn]
          exact hdrop
        omega
      have hpos : n - 1 < n := by
        have : 0 < n := by
          rw [← hn]
          exact term_count_pos hu htu
        omega
      have hc' : Carries q s' t := carries_after_identify hc hls hq hne htu huv hvu
      have hs' : Wf N s' := identify_wf hs hls hu hv htu htv hne huv hvu
      have hl' : Legal s' := identify_legal hls hu hv htu htv hne huv hvu hs
      obtain ⟨s1, k, hid, hc1, hinj, hs1, hl1⟩ := ih (n - 1) hpos s' hn' hs' hl' hc'
      refine ⟨s1, 1 + k, ?_, hc1, hinj, hs1, hl1⟩
      exact Chain.trans
        (Chain.step (Chain.refl s) (IdStep.ofIdentify s u v hu hv htu htv hne huv hvu)) hid

private theorem push_contains {N : Nat} {q : Nat → Nat} {s t : St}
    (hc : Carries q s t) : Contains (push N q s) t := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro j hj
    obtain ⟨i, _, hf⟩ := anyLt_eq_true.1 hj
    obtain ⟨hT, hq⟩ := band_left hf
    rw [← of_decide_eq_true hq]
    exact hc.terms i hT
  · intro j k hjk
    obtain ⟨i, _, hf⟩ := anyLt_eq_true.1 hjk
    obtain ⟨r, _, hfr⟩ := anyLt_eq_true.1 hf
    obtain ⟨h1, hk⟩ := band_left hfr
    obtain ⟨hA, hj⟩ := band_left h1
    rw [← of_decide_eq_true hj, ← of_decide_eq_true hk]
    exact hc.asserted i r hA
  · show q s.a = t.a
    exact hc.name_a
  · show q s.b = t.b
    exact hc.name_b

/-- Layer: structural obstruction. On this carrier a carrying map is a normal form: merge
along its fibres by unobstructed identifications, rewrite labels by `push` (not a change),
then add. The list-literal converse is not stated. -/
theorem carrying_map_converse {N : Nat} {s t : St} (hs : Wf N s) (ht : Wf N t)
    (hl : Legal t) :
    (∃ q, Carries q s t) ↔
      ∃ q s1 k n, IdReach N s s1 k ∧ Carries q s1 t ∧ InjectiveOn N q s1 ∧
        Wf N s1 ∧ Legal s1 ∧ Reach N (push N q s1) t n ∧
        n + size N (push N q s1) = size N t := by
  constructor
  · rintro ⟨q, hc⟩
    have hls := carries_legal hc hl
    obtain ⟨s1, k, hid, hc1, hinj, hs1, hl1⟩ :=
      collapse_exists N q t ht hl (cnt (fun i => ind (s.T i)) N) s rfl hs hls hc
    obtain ⟨n, hn, he, _⟩ := exact_length (push_contains hc1) hl ht
    exact ⟨q, s1, k, n, hid, hc1, hinj, hs1, hl1, hn, he⟩
  · rintro ⟨q, s1, k, n, hid, hc, _, _, _, _, _⟩
    obtain ⟨q0, hq0⟩ := idreach_carries hid
    exact ⟨fun x => q (q0 x), carries_comp hq0 hc⟩

/-- Layer: operational specification. Asserting `bra` on `bGivenA` is one unobstructed
addition. -/
theorem givenA_to_givenB {N : Nat} (hN : 1 < N) : SReach N bGivenA bGivenB 1 := by
  have st : Step N bGivenA (bGivenA.addAssertion 1 0) :=
    Step.addAssertion bGivenA 1 0 (by omega) (by omega)
      (by
        show decide ((1 : Nat) < 2) = true
        exact decide_eq_true (by omega))
      (by
        show decide ((0 : Nat) < 2) = true
        exact decide_eq_true (by omega)) (by omega)
      (by
        show decide (1 = 0 ∧ 0 = 1) = false
        exact decide_eq_false (by intro h; omega))
  have e : bGivenA.addAssertion 1 0 = bGivenB := by
    apply St.ext
    · rfl
    · funext x y
      show (if x = 1 ∧ y = 0 then true else decide (x = 0 ∧ y = 1)) =
        decide ((x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 0))
      by_cases h : x = 1 ∧ y = 0
      · rw [if_pos h, decide_eq_true (Or.inr h)]
      · rw [if_neg h]
        by_cases hab : x = 0 ∧ y = 1
        · rw [decide_eq_true hab, decide_eq_true (Or.inl hab)]
        · rw [decide_eq_false hab,
            decide_eq_false (fun ho => ho.elim (fun a => hab a) (fun b => h b))]
    · rfl
    · rfl
  rw [e] at st
  exact Chain.step (Chain.refl bGivenA) (SStep.ofAdd _ _ st)

/-- Layer: operational specification. Removing `bra` from `bGivenB` is one unobstructed
change back to `bGivenA`. -/
theorem givenB_to_givenA {N : Nat} (hN : 1 < N) : BReach N bGivenB bGivenA 1 := by
  rw [← remove_givenB_givenA hN]
  exact Chain.step (Chain.refl bGivenB)
    (BStep.ofRemove bGivenB 1 0 (by omega) (by omega) (givenB_both hN).2)

end Cost

end WitnessedDifference.H3SeedBaseSecond
