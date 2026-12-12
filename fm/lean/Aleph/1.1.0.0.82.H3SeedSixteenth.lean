import Aleph.«1.1.0.0.23.FeedbackRecordCost»
import Aleph.«1.1.0.0.24.FeedbackRecordReach»
import Aleph.«1.1.0.0.2.AdmissionCount»

/-!
Absorbed from `fm/lean/AnomalonCosmos/WitnessedDifference/H3SeedSixteenth.lean` at `4d1e6e58264779eabeadda9fa27fa1a9e8c8d2f4`.
Declarations keep their statements. Imports of retired modules name the current owner.
-/


/-!
# Sixteenth seed: aggregate totals of a feedback record, and a one-term carrying fragment

Source: H3V7N5QF at revision `e38945d146faaa2c60dcae96cb6b6c6c5123bf38`,
`paper/sixteenth/paper.md` §6 and §13 (O3), `paper/sixteenth/claim_ledger.md` rows D6 and O3,
`code/sixteenth/reach.py` (`carries`, `carrying_maps`), `code/sixteenth/evidence.py`
(`write_reach`: results within 3 terms and 5 rounds, search on 2 further rounds),
`lean4/Sixteenth/Step.lean` and `Cost.lean` (the source projects a sixteenth step to the ninth
step, not to an aggregate step). The legacy files are not imported.

Layer of every theorem in this file: operational specification. None is a formal distinction,
a structural obstruction, or a performed witnessing. The performed check of the full
carrying-criterion search is the Rust census `carrying_census`, not a theorem here.
Each proof is closed.

OWE-26, as worded, is sufficiency of the carrying criterion for every well-formed
`FeedbackRecordCost.RSt` pair. The agreement on the one-term fragment is not that
statement. The finite check `carrying_census(3, 5, 2)`, with results 167 and ordered
pairs 27889, is that bound's computed check, not the general statement. No theorem
here says the general sufficiency holds.

OWE-35, as worded, is a map from every leftover-record state to aggregate totals,
compatible with every change step and with the potential. That wording is broader
than a 4-state map. The four one-term states are only the carrying fragment.

`totals` sends a record state to `AdmissionCount.Totals` by counting `r` atoms, `s` atoms,
and recorded pairs. Identification is one aggregate step: the sum reading keeps every atom
and every recorded pair, and one term is lost. The one-term fragment is every well-formed
state with at most one term and potential at most 2 (the result set of the paper's exploration
at bound 1 and 2 rounds). On that fragment the paper's carrying criterion and `Reach16` agree.
Sufficiency for an arbitrary carrying map is not stated.
-/

namespace WitnessedDifference.H3SeedSixteenth

open WitnessedDifference.PairExcessCost
open WitnessedDifference.FeedbackRecordCost
open WitnessedDifference.FeedbackRecordReach

/-- Atoms of one relation, counted by occurrence. -/
def countRel (q : Rel) : List Atom → Nat
  | [] => 0
  | a :: A => countRel q A + if a.q == q then 1 else 0

theorem countRel_cons (q : Rel) (a : Atom) (A : List Atom) :
    countRel q (a :: A) = countRel q A + if a.q == q then 1 else 0 := rfl

theorem countRel_cons_r (x y : Nat) (A : List Atom) :
    countRel Rel.r (⟨Rel.r, x, y⟩ :: A) = countRel Rel.r A + 1 := by
  rw [countRel_cons]
  rfl

theorem countRel_cons_r_on_s (x y : Nat) (A : List Atom) :
    countRel Rel.s (⟨Rel.r, x, y⟩ :: A) = countRel Rel.s A := by
  rw [countRel_cons]
  rfl

theorem countRel_cons_s (x y : Nat) (A : List Atom) :
    countRel Rel.s (⟨Rel.s, x, y⟩ :: A) = countRel Rel.s A + 1 := by
  rw [countRel_cons]
  rfl

theorem countRel_cons_s_on_r (x y : Nat) (A : List Atom) :
    countRel Rel.r (⟨Rel.s, x, y⟩ :: A) = countRel Rel.r A := by
  rw [countRel_cons]
  rfl

theorem countRel_length (A : List Atom) :
    countRel Rel.r A + countRel Rel.s A = A.length := by
  induction A with
  | nil => rfl
  | cons a A ih =>
    cases a with
    | mk q x y =>
      cases q with
      | r =>
        rw [countRel_cons_r, countRel_cons_r_on_s, List.length_cons]
        omega
      | s =>
        rw [countRel_cons_s, countRel_cons_s_on_r, List.length_cons]
        omega

theorem countRel_del_add (q : Rel) (a : Atom) {A : List Atom} (h : a ∈ A) :
    countRel q (del a A) + (if a.q == q then 1 else 0) = countRel q A := by
  induction A with
  | nil => exact absurd h List.not_mem_nil
  | cons c t ih =>
    by_cases hc : c = a
    · rw [hc, del_cons_self]
      exact (countRel_cons q a t).symm
    · rw [del_cons_ne _ hc]
      rcases List.mem_cons.1 h with e | h'
      · exact absurd e.symm hc
      · rw [countRel_cons q c (del a t), countRel_cons q c t]
        have ih' := ih h'
        omega

theorem beq_false_of_ne {q q' : Rel} (h : q ≠ q') : (q == q') = false := by
  cases q <;> cases q'
  · exact absurd rfl h
  · rfl
  · rfl
  · exact absurd rfl h

theorem countRel_del_same (a : Atom) {A : List Atom} (h : a ∈ A) :
    countRel a.q (del a A) + 1 = countRel a.q A := by
  have h' := countRel_del_add a.q a h
  have hb : (a.q == a.q) = true := by cases a.q <;> rfl
  rw [hb] at h'
  exact h'

theorem countRel_del_other {q : Rel} (a : Atom) {A : List Atom} (h : a ∈ A) (hne : a.q ≠ q) :
    countRel q (del a A) = countRel q A := by
  have h' := countRel_del_add q a h
  rw [beq_false_of_ne hne] at h'
  exact h'

theorem countRel_mapT (q : Rel) (f : Nat → Nat) (A : List Atom) :
    countRel q (A.map (Atom.mapT f)) = countRel q A := by
  induction A with
  | nil => rfl
  | cons a A ih =>
    rw [List.map_cons, countRel_cons, countRel_cons, ih]
    rfl

/-- Term count, `r` atoms, `s` atoms, and the number of recorded leftovers. -/
def totals (s : RSt) : AdmissionCount.Totals :=
  ⟨s.st.n, countRel Rel.r s.st.A, countRel Rel.s s.st.A, s.L.length⟩

theorem totals_empty : totals empty16 = AdmissionCount.empty := rfl

theorem totals_potential (s : RSt) :
    AdmissionCount.potential (totals s) = s.potential := by
  rcases s with ⟨⟨n, A⟩, L⟩
  simp only [totals, AdmissionCount.potential, RSt.potential, St.size]
  have h := countRel_length A
  omega

theorem totals_mass (s : RSt) :
    AdmissionCount.mass (totals s) = s.mass := by
  rcases s with ⟨⟨_n, A⟩, L⟩
  simp only [totals, AdmissionCount.mass, RSt.mass]
  have h := countRel_length A
  omega

theorem castStep {a b a' b' : AdmissionCount.Totals}
    (ha : a = a') (hb : b = b') (h : AdmissionCount.Step a b) :
    AdmissionCount.Step a' b' :=
  hb ▸ ha ▸ h

/-- Every sixteenth change is one aggregate change, and the potentials agree (`totals_potential`). -/
theorem step16_totals_step {s t : RSt} (h : Step16 s t) :
    AdmissionCount.Step (totals s) (totals t) := by
  cases h with
  | addTerm =>
    have step := AdmissionCount.Step.term s.st.n (countRel Rel.r s.st.A) (countRel Rel.s s.st.A) s.L.length
    have hs : (⟨s.st.n, countRel Rel.r s.st.A, countRel Rel.s s.st.A, s.L.length⟩ : AdmissionCount.Totals) =
        totals s := by simp [totals]
    have ht : (⟨s.st.n + 1, countRel Rel.r s.st.A, countRel Rel.s s.st.A, s.L.length⟩ : AdmissionCount.Totals) =
        totals s.addTerm := by simp [totals, RSt.addTerm, St.addTerm]
    exact castStep hs ht step
  | addAssertion a _ _ =>
    rcases a with ⟨q, x, y⟩
    cases q with
    | r =>
      have step := AdmissionCount.Step.addR s.st.n (countRel Rel.r s.st.A) (countRel Rel.s s.st.A) s.L.length
      have hs : (⟨s.st.n, countRel Rel.r s.st.A, countRel Rel.s s.st.A, s.L.length⟩ : AdmissionCount.Totals) =
          totals s := by simp [totals]
      have ht : (⟨s.st.n, countRel Rel.r s.st.A + 1, countRel Rel.s s.st.A, s.L.length⟩ : AdmissionCount.Totals) =
          totals (s.addAssertion ⟨Rel.r, x, y⟩) := by
        simp [totals, RSt.addAssertion, St.add, countRel_cons_r, countRel_cons_r_on_s]
      exact castStep hs ht step
    | s =>
      have step := AdmissionCount.Step.addS s.st.n (countRel Rel.r s.st.A) (countRel Rel.s s.st.A) s.L.length
      have hs : (⟨s.st.n, countRel Rel.r s.st.A, countRel Rel.s s.st.A, s.L.length⟩ : AdmissionCount.Totals) =
          totals s := by simp [totals]
      have ht : (⟨s.st.n, countRel Rel.r s.st.A, countRel Rel.s s.st.A + 1, s.L.length⟩ : AdmissionCount.Totals) =
          totals (s.addAssertion ⟨Rel.s, x, y⟩) := by
        simp [totals, RSt.addAssertion, St.add, countRel_cons_s, countRel_cons_s_on_r]
      exact castStep hs ht step
  | remove a hmem =>
    rcases a with ⟨q, x, y⟩
    cases q with
    | r =>
      have hr := countRel_del_same ⟨Rel.r, x, y⟩ hmem
      have hsC := countRel_del_other (q := Rel.s) ⟨Rel.r, x, y⟩ hmem (by
        intro hne
        cases hne)
      have step := AdmissionCount.Step.removeR s.st.n
        (countRel Rel.r (del ⟨Rel.r, x, y⟩ s.st.A))
        (countRel Rel.s (del ⟨Rel.r, x, y⟩ s.st.A)) s.L.length
      have hsrc : (⟨s.st.n, countRel Rel.r (del ⟨Rel.r, x, y⟩ s.st.A) + 1,
          countRel Rel.s (del ⟨Rel.r, x, y⟩ s.st.A), s.L.length⟩ : AdmissionCount.Totals) = totals s := by
        simp only [totals, ← hr, ← hsC]
      have htgt : (⟨s.st.n, countRel Rel.r (del ⟨Rel.r, x, y⟩ s.st.A),
          countRel Rel.s (del ⟨Rel.r, x, y⟩ s.st.A), s.L.length + 1⟩ : AdmissionCount.Totals) =
          totals (s.remove ⟨Rel.r, x, y⟩) := by
        simp [totals, RSt.remove, St.remove, List.length_cons]
      exact castStep hsrc htgt step
    | s =>
      have hsC := countRel_del_same ⟨Rel.s, x, y⟩ hmem
      have hr := countRel_del_other (q := Rel.r) ⟨Rel.s, x, y⟩ hmem (by
        intro hne
        cases hne)
      have step := AdmissionCount.Step.removeS s.st.n
        (countRel Rel.r (del ⟨Rel.s, x, y⟩ s.st.A))
        (countRel Rel.s (del ⟨Rel.s, x, y⟩ s.st.A)) s.L.length
      have hsrc : (⟨s.st.n, countRel Rel.r (del ⟨Rel.s, x, y⟩ s.st.A),
          countRel Rel.s (del ⟨Rel.s, x, y⟩ s.st.A) + 1, s.L.length⟩ : AdmissionCount.Totals) = totals s := by
        simp only [totals, ← hr, ← hsC]
      have htgt : (⟨s.st.n, countRel Rel.r (del ⟨Rel.s, x, y⟩ s.st.A),
          countRel Rel.s (del ⟨Rel.s, x, y⟩ s.st.A), s.L.length + 1⟩ : AdmissionCount.Totals) =
          totals (s.remove ⟨Rel.s, x, y⟩) := by
        simp [totals, RSt.remove, St.remove, List.length_cons]
      exact castStep hsrc htgt step
  | admitLeftover q x y hmem =>
    have hl := length_del hmem
    cases q with
    | r =>
      have step := AdmissionCount.Step.admitR s.st.n (countRel Rel.r s.st.A) (countRel Rel.s s.st.A)
        ((del (x, y) s.L).length)
      have hsrc : (⟨s.st.n, countRel Rel.r s.st.A, countRel Rel.s s.st.A,
          (del (x, y) s.L).length + 1⟩ : AdmissionCount.Totals) = totals s := by
        simp only [totals, ← hl]
      have htgt : (⟨s.st.n, countRel Rel.r s.st.A + 1, countRel Rel.s s.st.A,
          (del (x, y) s.L).length⟩ : AdmissionCount.Totals) =
          totals (s.admitLeftover Rel.r x y) := by
        simp [totals, RSt.admitLeftover, St.add, countRel_cons_r, countRel_cons_r_on_s]
      exact castStep hsrc htgt step
    | s =>
      have step := AdmissionCount.Step.admitS s.st.n (countRel Rel.r s.st.A) (countRel Rel.s s.st.A)
        ((del (x, y) s.L).length)
      have hsrc : (⟨s.st.n, countRel Rel.r s.st.A, countRel Rel.s s.st.A,
          (del (x, y) s.L).length + 1⟩ : AdmissionCount.Totals) = totals s := by
        simp only [totals, ← hl]
      have htgt : (⟨s.st.n, countRel Rel.r s.st.A, countRel Rel.s s.st.A + 1,
          (del (x, y) s.L).length⟩ : AdmissionCount.Totals) =
          totals (s.admitLeftover Rel.s x y) := by
        simp [totals, RSt.admitLeftover, St.add, countRel_cons_s, countRel_cons_s_on_r]
      exact castStep hsrc htgt step
  | identify u v hu hv huv =>
    have hr := countRel_mapT Rel.r (glue s.st.n u v) s.st.A
    have hsC := countRel_mapT Rel.s (glue s.st.n u v) s.st.A
    have hlen : (s.L.map (pairGlue s.st.n u v)).length = s.L.length := by
      simp [List.length_map]
    have hpos : 0 < s.st.n := Nat.lt_of_le_of_lt (Nat.zero_le u) hu
    have hn : s.st.n - 1 + 1 = s.st.n := by omega
    have step := AdmissionCount.Step.identify (s.st.n - 1) (countRel Rel.r s.st.A)
      (countRel Rel.s s.st.A) s.L.length
    have hsrc : (⟨s.st.n - 1 + 1, countRel Rel.r s.st.A, countRel Rel.s s.st.A, s.L.length⟩ :
        AdmissionCount.Totals) = totals s := by simp only [totals, hn]
    have htgt : (⟨s.st.n - 1, countRel Rel.r s.st.A, countRel Rel.s s.st.A, s.L.length⟩ :
        AdmissionCount.Totals) = totals (s.identify u v) := by
      simp [totals, RSt.identify, St.identify, hr, hsC, hlen]
    exact castStep hsrc htgt step

theorem reach16_totals_run {s t : RSt} {k : Nat} (h : Reach16 s t k) :
    AdmissionCount.Run (totals s) (totals t) k := by
  induction h with
  | refl => exact AdmissionCount.Run.nil (totals s)
  | step _ st ih => exact AdmissionCount.Run.snoc ih (step16_totals_step st)

/-!
Lower bound. Task: reach `totals g` from `AdmissionCount.empty`.
Comparison class: aggregate runs `AdmissionCount.Run`.
Cost measure: the number of aggregate steps.
-/
theorem totals_run_lower {g : RSt} {k : Nat}
    (run : AdmissionCount.Run AdmissionCount.empty (totals g) k) :
    g.potential ≤ k := by
  have bound := AdmissionCount.from_empty_lower_bound run
  rw [totals_potential] at bound
  exact bound

/-! ## Carrying criterion, one-term fragment -/

def countEnds : List Atom → Nat → Nat → Nat
  | [], _, _ => 0
  | a :: A, x, y => countEnds A x y + if a.x == x && a.y == y then 1 else 0

def countPair : List (Nat × Nat) → Nat → Nat → Nat
  | [], _, _ => 0
  | p :: L, x, y => countPair L x y + if p.1 == x && p.2 == y then 1 else 0

/-- Mass of one ordered pair: both relations plus the record, by occurrence. -/
def pairMass (s : RSt) (x y : Nat) : Nat :=
  countEnds s.st.A x y + countPair s.L x y

def sumIdx : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | n + 1, g => sumIdx n g + g n

theorem sumIdx_zero (g : Nat → Nat) : sumIdx 0 g = 0 := by
  unfold sumIdx
  rfl

theorem sumIdx_one (g : Nat → Nat) : sumIdx 1 g = g 0 := by
  unfold sumIdx
  rw [sumIdx_zero, Nat.zero_add]

/-- Source pair-mass sent onto the target pair `(u, v)` by `f`. -/
def pushed (s : RSt) (f : Nat → Nat) (u v : Nat) : Nat :=
  sumIdx s.st.n fun x =>
    sumIdx s.st.n fun y =>
      if f x == u && f y == v then pairMass s x y else 0

theorem pushed_diag (s : RSt) (hs : s.st.n = 1) (f : Nat → Nat) (hf : f 0 = 0) :
    pushed s f 0 0 = pairMass s 0 0 := by
  unfold pushed
  rw [hs, sumIdx_one, sumIdx_one, hf]
  rfl

/-- `f` sends every term of `s` into a term of `t`, and no target pair is overfilled. -/
def mapOk (s t : RSt) (f : Nat → Nat) : Prop :=
  (∀ x, x < s.st.n → f x < t.st.n) ∧
    ∀ u, u < t.st.n → ∀ v, v < t.st.n → pushed s f u v ≤ pairMass t u v

/-- The paper's criterion: `s` has no terms, or some map of its terms carries the pair masses. -/
def carries (s t : RSt) : Prop :=
  s.st.n = 0 ∨ ∃ f, mapOk s t f

theorem carries_source_empty (t : RSt) : carries empty16 t := Or.inl rfl

theorem carries_of_unit {s t : RSt} (hs : s.st.n = 1) (ht : t.st.n = 1)
    (hm : pairMass s 0 0 ≤ pairMass t 0 0) : carries s t := by
  refine Or.inr ⟨fun _ => 0, ?_, ?_⟩
  · intro x hx
    rw [hs] at hx
    rw [ht]
    show 0 < 1
    decide
  · intro u hu v hv
    have hu0 : u = 0 := by rw [ht] at hu; omega
    have hv0 : v = 0 := by rw [ht] at hv; omega
    subst hu0
    subst hv0
    rw [pushed_diag s hs (fun _ => 0) rfl]
    exact hm

theorem not_carries_to_empty {s : RSt} (hs : 0 < s.st.n) : ¬ carries s empty16 := by
  intro h
  rcases h with h0 | ⟨f, hdom, _⟩
  · omega
  · have := hdom 0 hs
    simp [empty16, ofSt, empty] at this

theorem not_carries_heavier {s t : RSt} (hs : s.st.n = 1) (ht : t.st.n = 1)
    (hm : pairMass t 0 0 < pairMass s 0 0) : ¬ carries s t := by
  intro h
  rcases h with h0 | ⟨f, hdom, hineq⟩
  · omega
  · have hx : 0 < s.st.n := by omega
    have hu : 0 < t.st.n := by omega
    have hf0 : f 0 = 0 := by have := hdom 0 hx; omega
    have hineq00 := hineq 0 hu 0 hu
    rw [pushed_diag s hs f hf0] at hineq00
    omega

def asa16 : RSt := ofSt (oneTerm.add ⟨.s, 0, 0⟩)

theorem empty16_wf : empty16.WF :=
  ⟨empty_wf, fun _ h => absurd h List.not_mem_nil⟩

theorem oneTerm16_wf : oneTerm16.WF :=
  ⟨fun _ h => absurd h List.not_mem_nil, fun _ h => absurd h List.not_mem_nil⟩

theorem asa16_wf : asa16.WF := by
  refine ⟨?_, fun _ hp => absurd hp List.not_mem_nil⟩
  intro a ha
  simp only [asa16, ofSt, oneTerm, St.add, List.mem_singleton] at ha
  subst ha
  decide

theorem one_term_states_cover (s : RSt) (hw : s.WF) (hn : s.st.n ≤ 1) (hp : s.potential ≤ 2) :
    s = empty16 ∨ s = oneTerm16 ∨ s = ara16 ∨ s = asa16 := by
  rcases s with ⟨⟨n, A⟩, L⟩
  rcases hw with ⟨hwSt, hwL⟩
  dsimp [RSt.potential, St.size] at hn hp
  cases n with
  | zero =>
    cases A with
    | nil =>
      cases L with
      | nil => exact Or.inl rfl
      | cons p _ => exact absurd (hwL p List.mem_cons_self).1 (Nat.not_lt_zero _)
    | cons a _ => exact absurd (hwSt a List.mem_cons_self).1 (Nat.not_lt_zero _)
  | succ m =>
    have hm : m = 0 := by omega
    subst hm
    have hp' : A.length + 2 * L.length ≤ 1 := by
      omega
    cases L with
    | cons _ _ =>
      rw [List.length_cons] at hp'
      omega
    | nil =>
      cases A with
      | nil => exact Or.inr (Or.inl rfl)
      | cons a Ap =>
        cases Ap with
        | cons _ _ =>
          rw [List.length_cons, List.length_cons] at hp'
          omega
        | nil =>
          rcases a with ⟨q, x, y⟩
          have hxlt : x < 1 := (hwSt ⟨q, x, y⟩ List.mem_cons_self).1
          have hylt : y < 1 := (hwSt ⟨q, x, y⟩ List.mem_cons_self).2
          have hx : x = 0 := by omega
          have hy : y = 0 := by omega
          subst hx
          subst hy
          cases q with
          | r => exact Or.inr (Or.inr (Or.inl rfl))
          | s => exact Or.inr (Or.inr (Or.inr rfl))

theorem reach_of_wf_from_empty (t : RSt) (hw : t.WF) : ∃ k, Reach16 empty16 t k :=
  ⟨t.potential, reach16_by_additions hw⟩

theorem reach_self (s : RSt) : ∃ k, Reach16 s s k :=
  ⟨0, Reach16.refl s⟩

theorem not_reach_to_empty (s : RSt) (hn : 0 < s.st.n) : ¬ ∃ k, Reach16 s empty16 k := by
  intro ⟨k, hk⟩
  exact no_return_to_empty16 hn k hk

theorem reach_one_asa : ∃ k, Reach16 oneTerm16 asa16 k := by
  refine ⟨1, ?_⟩
  have st := Step16.addAssertion oneTerm16 ⟨.s, 0, 0⟩ (by decide) (by decide)
  have e : oneTerm16.addAssertion ⟨.s, 0, 0⟩ = asa16 := by decide
  rw [e] at st
  exact reach16_single st

theorem reach_ara_asa : ∃ k, Reach16 ara16 asa16 k := by
  refine ⟨2, ?_⟩
  have hmem : (⟨Rel.r, 0, 0⟩ : Atom) ∈ ara16.st.A := by decide
  have st1 := Step16.remove ara16 ⟨Rel.r, 0, 0⟩ hmem
  have e1 : ara16.remove ⟨Rel.r, 0, 0⟩ = leftOne := by decide
  rw [e1] at st1
  have hrec : ((0, 0) : Nat × Nat) ∈ leftOne.L := by decide
  have st2 := Step16.admitLeftover leftOne Rel.s 0 0 hrec
  have e2 : leftOne.admitLeftover Rel.s 0 0 = asa16 := by decide
  rw [e2] at st2
  exact Reach16.step (reach16_single st1) st2

theorem reach_asa_ara : ∃ k, Reach16 asa16 ara16 k := by
  refine ⟨2, ?_⟩
  have hmem : (⟨Rel.s, 0, 0⟩ : Atom) ∈ asa16.st.A := by decide
  have st1 := Step16.remove asa16 ⟨Rel.s, 0, 0⟩ hmem
  have e1 : asa16.remove ⟨Rel.s, 0, 0⟩ = leftOne := by decide
  rw [e1] at st1
  have hrec : ((0, 0) : Nat × Nat) ∈ leftOne.L := by decide
  have st2 := Step16.admitLeftover leftOne Rel.r 0 0 hrec
  have e2 : leftOne.admitLeftover Rel.r 0 0 = ara16 := by decide
  rw [e2] at st2
  exact Reach16.step (reach16_single st1) st2

theorem not_reach_ara_one : ¬ ∃ k, Reach16 ara16 oneTerm16 k := by
  intro ⟨k, hk⟩
  exact no_run_ara16_to_oneTerm16 k hk

theorem not_reach_asa_one : ¬ ∃ k, Reach16 asa16 oneTerm16 k := by
  intro ⟨_, hk⟩
  have hm := reach16_mass_le hk
  have ha : asa16.mass = 1 := by decide
  rw [ha, oneTerm16_mass] at hm
  omega

theorem iff_both {p q : Prop} (hp : p) (hq : q) : p ↔ q :=
  ⟨fun _ => hq, fun _ => hp⟩

theorem iff_neither {p q : Prop} (hp : ¬ p) (hq : ¬ q) : p ↔ q :=
  ⟨fun h => absurd h hp, fun h => absurd h hq⟩

theorem n_one_oneTerm : oneTerm16.st.n = 1 := rfl
theorem n_one_ara : ara16.st.n = 1 := rfl
theorem n_one_asa : asa16.st.n = 1 := rfl
theorem n_pos_oneTerm : 0 < oneTerm16.st.n := by decide
theorem n_pos_ara : 0 < ara16.st.n := by decide
theorem n_pos_asa : 0 < asa16.st.n := by decide

theorem pair_ee : carries empty16 empty16 ↔ ∃ k, Reach16 empty16 empty16 k :=
  iff_both (carries_source_empty empty16) (reach_of_wf_from_empty empty16 empty16_wf)

theorem pair_eo : carries empty16 oneTerm16 ↔ ∃ k, Reach16 empty16 oneTerm16 k :=
  iff_both (carries_source_empty oneTerm16) (reach_of_wf_from_empty oneTerm16 oneTerm16_wf)

theorem pair_er : carries empty16 ara16 ↔ ∃ k, Reach16 empty16 ara16 k :=
  iff_both (carries_source_empty ara16) (reach_of_wf_from_empty ara16 ara16_wf)

theorem pair_ea : carries empty16 asa16 ↔ ∃ k, Reach16 empty16 asa16 k :=
  iff_both (carries_source_empty asa16) (reach_of_wf_from_empty asa16 asa16_wf)

theorem pair_oe : carries oneTerm16 empty16 ↔ ∃ k, Reach16 oneTerm16 empty16 k :=
  iff_neither (not_carries_to_empty n_pos_oneTerm) (not_reach_to_empty oneTerm16 n_pos_oneTerm)

theorem pair_oo : carries oneTerm16 oneTerm16 ↔ ∃ k, Reach16 oneTerm16 oneTerm16 k :=
  iff_both (carries_of_unit n_one_oneTerm n_one_oneTerm (by decide)) (reach_self oneTerm16)

theorem pair_or : carries oneTerm16 ara16 ↔ ∃ k, Reach16 oneTerm16 ara16 k :=
  iff_both (carries_of_unit n_one_oneTerm n_one_ara (by decide)) ⟨1, one_way16.1⟩

theorem pair_oa : carries oneTerm16 asa16 ↔ ∃ k, Reach16 oneTerm16 asa16 k :=
  iff_both (carries_of_unit n_one_oneTerm n_one_asa (by decide)) reach_one_asa

theorem pair_re : carries ara16 empty16 ↔ ∃ k, Reach16 ara16 empty16 k :=
  iff_neither (not_carries_to_empty n_pos_ara) (not_reach_to_empty ara16 n_pos_ara)

theorem pair_ro : carries ara16 oneTerm16 ↔ ∃ k, Reach16 ara16 oneTerm16 k :=
  iff_neither (not_carries_heavier n_one_ara n_one_oneTerm (by decide)) not_reach_ara_one

theorem pair_rr : carries ara16 ara16 ↔ ∃ k, Reach16 ara16 ara16 k :=
  iff_both (carries_of_unit n_one_ara n_one_ara (by decide)) (reach_self ara16)

theorem pair_ra : carries ara16 asa16 ↔ ∃ k, Reach16 ara16 asa16 k :=
  iff_both (carries_of_unit n_one_ara n_one_asa (by decide)) reach_ara_asa

theorem pair_ae : carries asa16 empty16 ↔ ∃ k, Reach16 asa16 empty16 k :=
  iff_neither (not_carries_to_empty n_pos_asa) (not_reach_to_empty asa16 n_pos_asa)

theorem pair_ao : carries asa16 oneTerm16 ↔ ∃ k, Reach16 asa16 oneTerm16 k :=
  iff_neither (not_carries_heavier n_one_asa n_one_oneTerm (by decide)) not_reach_asa_one

theorem pair_ar : carries asa16 ara16 ↔ ∃ k, Reach16 asa16 ara16 k :=
  iff_both (carries_of_unit n_one_asa n_one_ara (by decide)) reach_asa_ara

theorem pair_aa : carries asa16 asa16 ↔ ∃ k, Reach16 asa16 asa16 k :=
  iff_both (carries_of_unit n_one_asa n_one_asa (by decide)) (reach_self asa16)

/-- On every well-formed state with at most one term and potential at most 2, the carrying
criterion holds exactly when a `Reach16` run exists. -/
theorem one_term_round_two_agrees (s t : RSt) (hwS : s.WF) (hwT : t.WF)
    (hnS : s.st.n ≤ 1) (hnT : t.st.n ≤ 1) (hpS : s.potential ≤ 2) (hpT : t.potential ≤ 2) :
    carries s t ↔ ∃ k, Reach16 s t k := by
  have cs := one_term_states_cover s hwS hnS hpS
  have ct := one_term_states_cover t hwT hnT hpT
  rcases cs with hs | hs | hs | hs <;> rcases ct with ht | ht | ht | ht <;> subst hs <;> subst ht
  · exact pair_ee
  · exact pair_eo
  · exact pair_er
  · exact pair_ea
  · exact pair_oe
  · exact pair_oo
  · exact pair_or
  · exact pair_oa
  · exact pair_re
  · exact pair_ro
  · exact pair_rr
  · exact pair_ra
  · exact pair_ae
  · exact pair_ao
  · exact pair_ar
  · exact pair_aa

end WitnessedDifference.H3SeedSixteenth
