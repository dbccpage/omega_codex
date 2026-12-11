import WitnessedDifference.SimulationCycleCollapse
import Aleph.«1.1.0.0.23.FeedbackRecordCost»
import Aleph.«1.1.0.0.2.AdmissionCount»

/-!
Absorbed from `fm/lean/AnomalonCosmos/WitnessedDifference/SuccessionTranslationTotals.lean` at `4d1e6e58264779eabeadda9fa27fa1a9e8c8d2f4`.
Declarations keep their statements. Imports of retired modules name the current owner.
-/


/-!
# SuccessionTranslationTotals: commuting-translation event-list selection and leftover-record to aggregate-totals homomorphism (DER-14202, OWE-34, OWE-35)

Layer: structural obstruction (Part A, `OWE-34`) and operational specification homomorphism
(Part B, `OWE-35`). Nothing here is a performed witnessing or a physical claim.

Context (incorporating Stage 2 Sol 6.2 and Astra 6.2 `swarm3` classification findings):
1. **`OWE-34` (`translation_event_list_selection_terms` on `DER-127` `SimulationCycleCollapse`):**
   Asks whether target event lists `tr : S → E → List ε` in a commuting step translation `Sim g f`
   are uniquely determined or canonical, or whether distinct translations sharing an encoding `enc`
   diverge on target traces and core-factoring observations.
   - *Level 1 (Endpoint agreement):* When `m1.enc = m2.enc`, every endpoint readout
     `obs (run f (m.trHist s l) (m.enc s))` agrees (`sim_endpoints_agree`).
   - *Level 2 (Finite `MonotoneHost` non-uniqueness):* On the 5-state monotone host `branchHost`
     (`BranchState = {o, i, j, fin, x}`), `branchSimShort` (`tr = [false, true]`, length 2) and
     `branchSimLong` (`tr = [true, false, true]`, length 3) have identical `enc` yet diverge in
     `tr`, in step count, in 1-step intermediate `branchHost.core` values (`1 ≠ 2`), and in
     `branchHost.core` when replayed from off-image `.x` sharing `branchHost.core .x = 0` (`2 ≠ 3`)
     (`owe34_fixed_enc_branchHost_nonunique`). With unfixed `enc`, `counterSim` and
     `doubleCounterSim` into `occHost` diverge in `occHost.core` (`owe34_unfixed_enc_occHost_diverges`).
     Hence `translation_event_list_selection_terms` is retired as `NEEDED DER-14202`.
   - *Level 3 (Run-injective unique selection subclass):* Whenever `f` is run-injective from the
     encoded image (`RunInjectiveOnImage f m1.enc`), `m1.enc = m2.enc → m1.tr = m2.tr`
     (`sim_tr_unique_of_runInjective`), which holds unconditionally on `occStep`
     (`occStep_sim_tr_unique`).

2. **`OWE-35` (`record_totals_map_terms` on `DER-144` `FeedbackRecordCost` and `DER-70`):**
   Asks whether `totals : RSt → Totals` counting terms, `Rel.r` atoms, `Rel.s` atoms, and recorded
   leftover pairs sends every `Step16 x y` to an aggregate `Step (totals x) (totals y)` with
   matching `potential`.
   - *All-states forward homomorphism (discharging `OWE-35`):* With zero `RSt.WF` precondition,
     `totals empty16 = empty`, `potential (totals x) = x.potential`, `mass (totals x) = x.mass`,
     every `Step16 x y` (all five constructors including `identify`) maps to
     `Step (totals x) (totals y)` (`step16_to_totals_step`), and every `Reach16 x y k` maps to
     `Run (totals x) (totals y) k` (`reach16_to_totals_run`), allowing `DER-70`'s aggregate lower
     bound and mass monotonicity to be pulled back directly onto `RSt`
     (`rst_lower_and_mass_via_totals`). Hence `record_totals_map_terms` is retired as
     `DISCHARGED_BY DER-14202`.
   - *Strict coarseness (non-reflection):* Aggregate `Step` does not lift back to `Step16` even on
     reachable well-formed states, witnessed both at `oneTerm16` (`Step.identify 0 0 0 0` has zero
     `Step16` lifts since `identify` needs two distinct terms, `totals_step_oneTerm_identify_gap`)
     and across distinct leftover-pair fibres (`pairX` vs `pairY`, `totals_step_pair_fibre_gap`).

Terms used: `S0_lean_core_host`, `S5_additive_cost_target`, `M3_step_history_dynamics`.
-/

set_option autoImplicit false

namespace WitnessedDifference.SuccessionTranslationTotals

open WitnessedDifference.SimulationCycleCollapse
  (run MonotoneHost Sim occStep occHost succStep counterSim regStep regHost regSim)
open WitnessedDifference.PairExcessCost
  (Rel Atom del mem_of_mem_del length_del glue empty_wf)
open WitnessedDifference.FeedbackRecordCost
  (RSt ofSt empty16 oneTerm16 Step16 Reach16 reach16_by_additions)
open WitnessedDifference.AdmissionCount
  (Totals Step Run potential mass empty from_empty_lower_bound every_run_mass_monotone)

/-! ## Part A: `OWE-34` — Commuting-translation event-list non-uniqueness vs run-injective uniqueness -/

/-- Level 1: Any two commuting translations `m1, m2 : Sim g f` with identical state encoding `enc`
agree on every target state readout `obs : σ → P` at all source history endpoints. -/
theorem sim_endpoints_agree {S E σ ε P : Type} {g : S → E → S} {f : σ → ε → σ}
    (m1 m2 : Sim g f) (henc : m1.enc = m2.enc) (obs : σ → P) (s : S) (l : List E) :
    obs (run f (m1.trHist s l) (m1.enc s)) = obs (run f (m2.trHist s l) (m2.enc s)) := by
  rw [m1.run_trHist, m2.run_trHist, henc]

/-- Five-state target carrier for the finite `MonotoneHost` branching countermodel (`OWE-34`). -/
inductive BranchState where
  | o
  | i
  | j
  | fin
  | x
  deriving DecidableEq, Repr

/-- Deterministic target step over `Bool` events on `BranchState`. -/
def branchStep : BranchState → Bool → BranchState
  | .o, false => .i
  | .o, true => .j
  | .i, _ => .fin
  | .j, false => .j
  | .j, true => .fin
  | .fin, _ => .fin
  | .x, false => .x
  | .x, true => .j

def branchMu : BranchState → Nat
  | .o => 0
  | .i => 1
  | .j => 1
  | .fin => 2
  | .x => 0

def branchCore : BranchState → Nat
  | .o => 0
  | .i => 1
  | .j => 2
  | .fin => 3
  | .x => 0

/-- `branchStep` equipped with `branchMu` and `branchCore` is a `MonotoneHost`: every step either
keeps `(mu, core)` or strictly increases `mu`. -/
def branchHost : MonotoneHost branchStep Nat where
  mu := branchMu
  core := branchCore
  mono := fun s e => by
    cases s <;> cases e <;> decide
  keep := fun s e h => by
    cases s <;> cases e <;> first | rfl | exact absurd h (by decide)

/-- Absorbing 2-state source step `Bool → Unit → Bool`. -/
def absorbStep : Bool → Unit → Bool :=
  fun _ _ => true

def branchEnc (b : Bool) : BranchState :=
  if b then .fin else .o

/-- Short commuting translation (`tr _ _ = [false, true]`, length 2). -/
def branchSimShort : Sim absorbStep branchStep where
  enc := branchEnc
  tr := fun _ _ => [false, true]
  comm := fun b () => by
    cases b <;> rfl

/-- Long commuting translation (`tr _ _ = [true, false, true]`, length 3) with identical `enc`. -/
def branchSimLong : Sim absorbStep branchStep where
  enc := branchEnc
  tr := fun _ _ => [true, false, true]
  comm := fun b () => by
    cases b <;> rfl

/-- Level 2 (`OWE-34` countermodel in `MonotoneHost`): `branchSimShort` and `branchSimLong` share
the exact same state encoding `enc`, yet at `(false, ())`:
1. their target event lists and step counts differ (`2 ≠ 3`);
2. their 1-step intermediate prefix states have distinct `branchHost.core` values (`1 ≠ 2`);
3. from `.x` (which shares `branchHost.core .x = branchHost.core (enc false)`), replaying their
   target event lists yields distinct `branchHost.core` values (`2 ≠ 3`). -/
theorem owe34_fixed_enc_branchHost_nonunique :
    branchSimShort.enc = branchSimLong.enc ∧
    branchSimShort.tr false () ≠ branchSimLong.tr false () ∧
    (branchSimShort.tr false ()).length ≠ (branchSimLong.tr false ()).length ∧
    branchHost.core (run branchStep [false] (branchSimShort.enc false)) ≠
      branchHost.core (run branchStep [true] (branchSimLong.enc false)) ∧
    branchHost.core .x = branchHost.core (branchSimShort.enc false) ∧
    branchHost.core (run branchStep (branchSimShort.tr false ()) .x) ≠
      branchHost.core (run branchStep (branchSimLong.tr false ()) .x) :=
  ⟨rfl, by decide, by decide, by decide, rfl, by decide⟩

/-- On `DER-127`'s `regHost`, prepending a dummy register write keeps `enc` and the commuting
square unchanged while altering `tr` and its length. -/
def regSimStutter {S E : Type} (g : S → E → S) (code : S → Nat) : Sim g regStep where
  enc := fun s => (0, code s)
  tr := fun s e => [0, code (g s e)]
  comm := fun _ _ => rfl

theorem owe34_regHost_fixed_enc_stutter :
    (regSim absorbStep (fun b => if b then 1 else 0)).enc =
      (regSimStutter absorbStep (fun b => if b then 1 else 0)).enc ∧
    (regSim absorbStep (fun b => if b then 1 else 0)).tr false () ≠
      (regSimStutter absorbStep (fun b => if b then 1 else 0)).tr false () :=
  ⟨rfl, by decide⟩

/-- Second commuting translation of `succStep` into `occStep` advancing by two events per step. -/
def doubleCounterSim : Sim succStep occStep where
  enc := fun n => List.replicate (2 * n) 0
  tr := fun _ _ => [0, 0]
  comm := fun n () => by
    have h2 : 2 * (n + 1) = 2 * n + 1 + 1 := by omega
    change (List.replicate (2 * n) 0 ++ [0]) ++ [0] = List.replicate (2 * (n + 1)) 0
    rw [h2, List.replicate_succ', List.replicate_succ']

/-- Without fixing `enc` in advance, two commuting translations of `succStep` into the faithful
monotone host `occHost` disagree on `occHost.core` at state `1`. -/
theorem owe34_unfixed_enc_occHost_diverges :
    occHost.core (counterSim.enc 1) ≠ occHost.core (doubleCounterSim.enc 1) := by
  decide

/-- Level 3 (Unique selection subclass): target step `f` is run-injective from the encoded image
if distinct target event lists never reach the same state from `enc s`. -/
def RunInjectiveOnImage {S σ ε : Type} (f : σ → ε → σ) (enc : S → σ) : Prop :=
  ∀ (s : S) (l1 l2 : List ε), run f l1 (enc s) = run f l2 (enc s) → l1 = l2

/-- Under `RunInjectiveOnImage f m1.enc`, fixing `enc` uniquely forces `tr`. -/
theorem sim_tr_unique_of_runInjective {S E σ ε : Type} {g : S → E → S} {f : σ → ε → σ}
    (m1 m2 : Sim g f) (hinj : RunInjectiveOnImage f m1.enc) (henc : m1.enc = m2.enc) :
    m1.tr = m2.tr := by
  funext s e
  apply hinj s
  have h1 := m1.comm s e
  have h2 := m2.comm s e
  rw [← henc] at h2
  exact h1.trans h2.symm

theorem run_occStep_eq_append (l x : List Nat) :
    run occStep l x = x ++ l := by
  induction l generalizing x with
  | nil => exact (List.append_nil x).symm
  | cons e rest ih =>
    change run occStep rest (x ++ [e]) = x ++ (e :: rest)
    rw [ih (x ++ [e]), List.append_assoc]
    rfl

theorem list_append_left_cancel {α : Type} :
    ∀ (x l1 l2 : List α), x ++ l1 = x ++ l2 → l1 = l2
  | [], _, _, h => h
  | _ :: rest, l1, l2, h => list_append_left_cancel rest l1 l2 (List.cons.inj h).2

theorem occStep_runInjective {S : Type} (enc : S → List Nat) :
    RunInjectiveOnImage occStep enc := by
  intro s l1 l2 h
  rw [run_occStep_eq_append, run_occStep_eq_append] at h
  exact list_append_left_cancel (enc s) l1 l2 h

/-- On `occStep`, fixing `enc` uniquely determines `tr` across all commuting translations. -/
theorem occStep_sim_tr_unique {S E : Type} {g : S → E → S}
    (m1 m2 : Sim g occStep) (henc : m1.enc = m2.enc) :
    m1.tr = m2.tr :=
  sim_tr_unique_of_runInjective m1 m2 (occStep_runInjective m1.enc) henc

/-! ## Part B: `OWE-35` — All-states `RSt → Totals` step/run/potential homomorphism and coarseness -/

/-- Count of atoms with relation tag `q` in an assertion list `A` (with multiplicity). -/
def relCount (q : Rel) : List Atom → Nat
  | [] => 0
  | a :: t => (if a.q = q then 1 else 0) + relCount q t

theorem relCount_cons_same (a : Atom) (A : List Atom) :
    relCount a.q (a :: A) = relCount a.q A + 1 := by
  simp only [relCount, if_true]
  omega

theorem relCount_cons_other (a : Atom) (A : List Atom) :
    relCount a.q.other (a :: A) = relCount a.q.other A := by
  have hne : a.q ≠ a.q.other := fun h => Rel.other_ne a.q h.symm
  simp only [relCount, if_neg hne, Nat.zero_add]

/-- Every atom in `A` has tag `.r` or `.s`, partitioning `A.length`. -/
theorem relCount_partition : ∀ A : List Atom, relCount .r A + relCount .s A = A.length
  | [] => rfl
  | a :: t => by
    have ih := relCount_partition t
    cases hq : a.q <;> simp [relCount, hq, List.length_cons] <;> omega

/-- Deleting one present atom `a ∈ A` lowers `relCount a.q` by 1. -/
theorem relCount_del_same {a : Atom} :
    ∀ {A : List Atom}, a ∈ A → relCount a.q (del a A) + 1 = relCount a.q A
  | [], h => absurd h List.not_mem_nil
  | b :: t, h => by
    by_cases hba : b = a
    · subst hba
      simp only [del, if_true, relCount_cons_same]
    · simp only [del, if_neg hba]
      rcases List.mem_cons.1 h with heq | ht
      · exact absurd heq.symm hba
      · have ih := relCount_del_same ht
        simp only [relCount]
        omega

/-- Deleting `a` leaves `relCount a.q.other` unchanged. -/
theorem relCount_del_other (a : Atom) :
    ∀ A : List Atom, relCount a.q.other (del a A) = relCount a.q.other A
  | [] => rfl
  | b :: t => by
    by_cases hba : b = a
    · subst hba
      simp only [del, if_true, relCount_cons_other]
    · simp only [del, if_neg hba, relCount, relCount_del_other a t]

/-- Term-gluing `Atom.mapT f` preserves relation tags, keeping `relCount q` invariant. -/
theorem relCount_mapT (f : Nat → Nat) (q : Rel) :
    ∀ A : List Atom, relCount q (A.map (Atom.mapT f)) = relCount q A
  | [] => rfl
  | a :: t => by
    simp only [List.map_cons, relCount, Atom.mapT, relCount_mapT f q t]

/-- Aggregate totals projection from pair-level leftover-record states `RSt` to `DER-70` `Totals`. -/
def totals (x : RSt) : Totals where
  n := x.st.n
  r := relCount .r x.st.A
  s := relCount .s x.st.A
  l := x.L.length

theorem totals_empty16 : totals empty16 = empty :=
  rfl

/-- Aggregate `potential (totals x)` equals record-state `x.potential` on every `x : RSt`. -/
theorem totals_potential (x : RSt) :
    potential (totals x) = x.potential := by
  have hp := relCount_partition x.st.A
  simp only [totals, potential, RSt.potential, PairExcessCost.St.size]
  omega

/-- Aggregate `mass (totals x)` equals record-state `x.mass` on every `x : RSt`. -/
theorem totals_mass (x : RSt) :
    mass (totals x) = x.mass := by
  have hp := relCount_partition x.st.A
  simp only [totals, mass, RSt.mass]
  omega

/-- Relation exchange `RSt.swap` exchanges the `r` and `s` coordinates of `totals`. -/
theorem relCount_partner (q : Rel) :
    ∀ A : List Atom, relCount q (A.map Atom.partner) = relCount q.other A
  | [] => rfl
  | a :: t => by
    cases hq : a.q <;> cases q <;>
      simp [List.map_cons, relCount, Atom.partner, Rel.other, hq, relCount_partner _ t]

theorem totals_swap (x : RSt) :
    totals x.swap = ⟨x.st.n, (totals x).s, (totals x).r, (totals x).l⟩ := by
  simp only [totals, RSt.swap, relCount_partner]
  rfl

/-- All-states step homomorphism (`OWE-35` discharged): every `Step16 x y` (across all five
constructors including `identify`, with zero `RSt.WF` precondition) maps to an aggregate
`Step (totals x) (totals y)`. -/
theorem step16_to_totals_step {x y : RSt} (h : Step16 x y) :
    Step (totals x) (totals y) := by
  cases h with
  | addTerm =>
    exact Step.term x.st.n (relCount .r x.st.A) (relCount .s x.st.A) x.L.length
  | addAssertion a _ _ =>
    cases hq : a.q
    · have hr : relCount .r (a :: x.st.A) = relCount .r x.st.A + 1 := by
        simpa [hq] using relCount_cons_same a x.st.A
      have hs : relCount .s (a :: x.st.A) = relCount .s x.st.A := by
        simpa [hq, Rel.other] using relCount_cons_other a x.st.A
      change Step ⟨x.st.n, relCount .r x.st.A, relCount .s x.st.A, x.L.length⟩
        ⟨x.st.n, relCount .r (a :: x.st.A), relCount .s (a :: x.st.A), x.L.length⟩
      rw [hr, hs]
      exact Step.addR x.st.n (relCount .r x.st.A) (relCount .s x.st.A) x.L.length
    · have hs : relCount .s (a :: x.st.A) = relCount .s x.st.A + 1 := by
        simpa [hq] using relCount_cons_same a x.st.A
      have hr : relCount .r (a :: x.st.A) = relCount .r x.st.A := by
        simpa [hq, Rel.other] using relCount_cons_other a x.st.A
      change Step ⟨x.st.n, relCount .r x.st.A, relCount .s x.st.A, x.L.length⟩
        ⟨x.st.n, relCount .r (a :: x.st.A), relCount .s (a :: x.st.A), x.L.length⟩
      rw [hr, hs]
      exact Step.addS x.st.n (relCount .r x.st.A) (relCount .s x.st.A) x.L.length
  | remove a ha =>
    cases hq : a.q
    · have hr : relCount .r x.st.A = relCount .r (del a x.st.A) + 1 := by
        simpa [hq] using (relCount_del_same ha).symm
      have hs : relCount .s (del a x.st.A) = relCount .s x.st.A := by
        simpa [hq, Rel.other] using relCount_del_other a x.st.A
      change Step ⟨x.st.n, relCount .r x.st.A, relCount .s x.st.A, x.L.length⟩
        ⟨x.st.n, relCount .r (del a x.st.A), relCount .s (del a x.st.A), x.L.length + 1⟩
      rw [hr, hs]
      exact Step.removeR x.st.n (relCount .r (del a x.st.A)) (relCount .s x.st.A) x.L.length
    · have hs : relCount .s x.st.A = relCount .s (del a x.st.A) + 1 := by
        simpa [hq] using (relCount_del_same ha).symm
      have hr : relCount .r (del a x.st.A) = relCount .r x.st.A := by
        simpa [hq, Rel.other] using relCount_del_other a x.st.A
      change Step ⟨x.st.n, relCount .r x.st.A, relCount .s x.st.A, x.L.length⟩
        ⟨x.st.n, relCount .r (del a x.st.A), relCount .s (del a x.st.A), x.L.length + 1⟩
      rw [hr, hs]
      exact Step.removeS x.st.n (relCount .r x.st.A) (relCount .s (del a x.st.A)) x.L.length
  | admitLeftover q px py hp =>
    have hl : x.L.length = (del (px, py) x.L).length + 1 := (length_del hp).symm
    cases q
    · change Step ⟨x.st.n, relCount .r x.st.A, relCount .s x.st.A, x.L.length⟩
        ⟨x.st.n, relCount .r (⟨.r, px, py⟩ :: x.st.A), relCount .s (⟨.r, px, py⟩ :: x.st.A),
          (del (px, py) x.L).length⟩
      rw [hl]
      have hr : relCount .r (⟨.r, px, py⟩ :: x.st.A) = relCount .r x.st.A + 1 :=
        relCount_cons_same ⟨.r, px, py⟩ x.st.A
      have hs : relCount .s (⟨.r, px, py⟩ :: x.st.A) = relCount .s x.st.A :=
        relCount_cons_other ⟨.r, px, py⟩ x.st.A
      rw [hr, hs]
      exact Step.admitR x.st.n (relCount .r x.st.A) (relCount .s x.st.A) (del (px, py) x.L).length
    · change Step ⟨x.st.n, relCount .r x.st.A, relCount .s x.st.A, x.L.length⟩
        ⟨x.st.n, relCount .r (⟨.s, px, py⟩ :: x.st.A), relCount .s (⟨.s, px, py⟩ :: x.st.A),
          (del (px, py) x.L).length⟩
      rw [hl]
      have hs : relCount .s (⟨.s, px, py⟩ :: x.st.A) = relCount .s x.st.A + 1 :=
        relCount_cons_same ⟨.s, px, py⟩ x.st.A
      have hr : relCount .r (⟨.s, px, py⟩ :: x.st.A) = relCount .r x.st.A :=
        relCount_cons_other ⟨.s, px, py⟩ x.st.A
      rw [hr, hs]
      exact Step.admitS x.st.n (relCount .r x.st.A) (relCount .s x.st.A) (del (px, py) x.L).length
  | identify u v hu _ _ =>
    have hn : x.st.n = (x.st.n - 1) + 1 := by omega
    change Step ⟨x.st.n, relCount .r x.st.A, relCount .s x.st.A, x.L.length⟩
      ⟨x.st.n - 1, relCount .r (x.st.A.map (Atom.mapT (glue x.st.n u v))),
        relCount .s (x.st.A.map (Atom.mapT (glue x.st.n u v))),
        (x.L.map (FeedbackRecordCost.pairGlue x.st.n u v)).length⟩
    rw [relCount_mapT, relCount_mapT, List.length_map]
    conv => lhs; rw [hn]
    exact Step.identify (x.st.n - 1) (relCount .r x.st.A) (relCount .s x.st.A) x.L.length

/-- Every `k`-step `Reach16` run lifts to an aggregate `k`-step `Run` along `totals`. -/
theorem reach16_to_totals_run {x y : RSt} {k : Nat} (h : Reach16 x y k) :
    Run (totals x) (totals y) k := by
  induction h with
  | refl => exact Run.nil _
  | step _ st ih => exact Run.snoc ih (step16_to_totals_step st)

/-- Complete `OWE-35` discharge statement: `totals` preserves `empty`, `potential`, `mass`,
single steps `Step16 → Step`, and multi-step runs `Reach16 → Run`. -/
theorem owe35_totals_homomorphism :
    totals empty16 = empty ∧
    (∀ x : RSt, potential (totals x) = x.potential) ∧
    (∀ x : RSt, mass (totals x) = x.mass) ∧
    (∀ x y : RSt, Step16 x y → Step (totals x) (totals y)) ∧
    (∀ (x y : RSt) (k : Nat), Reach16 x y k → Run (totals x) (totals y) k) :=
  ⟨totals_empty16, totals_potential, totals_mass,
   fun _ _ h => step16_to_totals_step h,
   fun _ _ _ h => reach16_to_totals_run h⟩

/-- Pulling back `DER-70`'s aggregate lower bound and mass monotonicity directly onto `RSt` via
`totals` (making explicit the link noted as missing in `DER-144` and `DER-145`). -/
theorem rst_lower_and_mass_via_totals :
    (∀ (g : RSt) (k : Nat), Reach16 empty16 g k → g.potential ≤ k) ∧
    (∀ (x y : RSt) (k : Nat), Reach16 x y k → x.mass ≤ y.mass) := by
  refine ⟨?_, ?_⟩
  · intro g k hr
    have hrun : Run empty (totals g) k := by
      rw [← totals_empty16]
      exact reach16_to_totals_run hr
    rw [← totals_potential g]
    exact from_empty_lower_bound hrun
  · intro x y k hr
    rw [← totals_mass x, ← totals_mass y]
    exact every_run_mass_monotone (reach16_to_totals_run hr)

/-! ## Strict coarseness (non-reflection) of aggregate `Step` on reachable states -/

/-- Reachable 1-term `identify` non-lifting witness: `oneTerm16` (`n = 1`) is reached in 1 step
from `empty16` and `Step (totals oneTerm16) (totals empty16)` holds via `Step.identify 0 0 0 0`,
yet no `y : RSt` satisfies `Step16 oneTerm16 y ∧ totals y = totals empty16` because
`Step16.identify` requires two distinct present terms (`u < 1`, `v < 1`, `u ≠ v`). -/
theorem totals_step_oneTerm_identify_gap :
    Reach16 empty16 oneTerm16 1 ∧
    Step (totals oneTerm16) (totals empty16) ∧
    ¬ ∃ y : RSt, Step16 oneTerm16 y ∧ totals y = totals empty16 := by
  refine ⟨Reach16.step (Reach16.refl empty16) (Step16.addTerm empty16),
    Step.identify 0 0 0 0, ?_⟩
  rintro ⟨y, hstep, htot⟩
  cases hstep with
  | addTerm =>
    have hn : (2 : Nat) = 0 := congrArg Totals.n htot
    exact absurd hn (by decide)
  | addAssertion a _ _ =>
    have hn : (1 : Nat) = 0 := congrArg Totals.n htot
    exact absurd hn (by decide)
  | remove a ha =>
    exact List.not_mem_nil ha
  | admitLeftover _ _ _ hp =>
    exact List.not_mem_nil hp
  | identify u v hu hv huv =>
    change u < 1 at hu
    change v < 1 at hv
    omega

/-- Reachable pair-fibre non-reflection witness: `pairX` and `pairY` are both well formed and
reachable from `empty16`, and `Step (totals pairX) (totals pairY)` holds (`Step.admitR 2 0 0 1`),
yet `¬ Step16 pairX pairY` because `(1, 1) ∉ [(0, 0), (0, 0)]`. -/
def pairX : RSt := ⟨⟨2, []⟩, [(0, 0), (0, 0)]⟩

def pairY : RSt := ⟨⟨2, [⟨.r, 0, 0⟩]⟩, [(1, 1)]⟩

theorem pairX_wf : pairX.WF := by
  refine ⟨fun _ h => absurd h List.not_mem_nil, ?_⟩
  intro p hp
  simp only [pairX, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl <;> decide

theorem pairY_wf : pairY.WF := by
  refine ⟨?_, ?_⟩
  · intro a ha
    simp only [pairY, List.mem_singleton] at ha
    subst ha
    decide
  · intro p hp
    simp only [pairY, List.mem_singleton] at hp
    subst hp
    decide

theorem totals_step_pair_fibre_gap :
    Reach16 empty16 pairX 6 ∧
    Reach16 empty16 pairY 5 ∧
    Step (totals pairX) (totals pairY) ∧
    ¬ Step16 pairX pairY := by
  refine ⟨reach16_by_additions pairX_wf, reach16_by_additions pairY_wf,
    Step.admitR 2 0 0 1, ?_⟩
  intro hstep
  generalize hy : pairY = y at hstep
  cases hstep with
  | addTerm =>
    have hn : (2 : Nat) = 3 := congrArg (fun z => z.st.n) hy
    exact absurd hn (by decide)
  | addAssertion a _ _ =>
    have hl : (1 : Nat) = 2 := congrArg (fun z => z.L.length) hy
    exact absurd hl (by decide)
  | remove a ha =>
    exact List.not_mem_nil ha
  | admitLeftover q x y _ =>
    have hL : [(1, 1)] = del (x, y) [(0, 0), (0, 0)] := congrArg RSt.L hy
    have hm : (1, 1) ∈ [(0, 0), (0, 0)] :=
      mem_of_mem_del (by rw [← hL]; exact List.mem_cons_self)
    exact absurd hm (by decide)
  | identify u v _ _ _ =>
    have hn : (2 : Nat) = 1 := congrArg (fun z => z.st.n) hy
    exact absurd hn (by decide)

end WitnessedDifference.SuccessionTranslationTotals
