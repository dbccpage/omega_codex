import Aleph.«0.2.1.1.0.FiniteDecoder»
import Aleph.«0.2.1.2.0.FeatureReports»
import Aleph.«0.3.0.0.0.SeparatingLessons»
import Aleph.«0.3.0.1.0.ActivePairLedger»
import Aleph.«0.3.0.3.0.FinitePractice»
import Aleph.«0.3.0.4.0.PoolRefusal»
import Aleph.«0.3.1.1.0.NeedLabelLedger»

/-!
# Runs of the feature-and-ledger learner

A stream supplies encounters and a demand supplies answers. A retained mistake adds a
separating feature. A cover-free pool records a residual when no feature separates the
pair. The index invariant bounds the ledger by the supplied pool, including runs that
refuse a pair. The memory and listing receipts execute the two different observation modes.

These are the learner dependencies of the Babel witness transports and construction
receipts. They use Aleph's list report, separating terms and pool transition directly.
The original run statements and finite evaluations are in TheAleph/aleph.lean at d0b8cc85ef95.
-/

namespace Aleph.LearnerRun

open Aleph.SeparatingLessons (Terms firstSeparator_exists poolLesson)
open Aleph.PoolRefusal (PoolAleph PoolVerdict firstSeparator firstSeparator_ne poolVerdict addResidual poolLearn addResidual_self poolLearn_cases poolVerdict_refused_iff)
open Aleph.PoolRefusal.Aleph (retain addStructure)
open Aleph.ActivePairLedger (pairsWith pairsWith_cons mem_pairsWith filter_length_le)
open Aleph.NeedLabelLedger (nodup_length_le_of_subset)
open Aleph.FinitePractice (world4 parity)

/-- Initial state with no learned feature and no retained encounter. -/
def initialState {H : Type} : PoolRefusal.Aleph H := ⟨[], []⟩

/-- Initial pool state with an empty residual list. -/
def initialPool {H : Type} : PoolAleph H := ⟨initialState, []⟩

/-- The pool state evaluates exactly the listed features of its underlying learner. -/
theorem report_as_readout {H : Type} (s : PoolRefusal.Aleph H) (h : H) :
    s.report h = readout s.features h := by
  change s.features.map (fun f => f h) = readout s.features h
  induction s.features with
  | nil => rfl
  | cons f fs ih => exact congrArg (List.cons (f h)) ih

/-- General stream-invariant transport over `List.foldl` (shared by `live`,
`drill`, and `poolLive`). -/
theorem foldl_preserves {S E : Type} (step : S → E → S) (Allowed : E → Prop)
    (Inv : S → Prop) (hstep : ∀ s e, Allowed e → Inv s → Inv (step s e)) :
    ∀ (es : List E), (∀ e ∈ es, Allowed e) → ∀ s, Inv s → Inv (es.foldl step s)
  | [], _, _, hs => hs
  | e :: es, hall, s, hs =>
    foldl_preserves step Allowed Inv hstep es
      (fun d hd => hall d (List.mem_cons_of_mem e hd))
      (step s e) (hstep s e (hall e (List.Mem.head es)) hs)

/-- General transitive-relation transport along `List.foldl` (shared across
potentials, non-creation of collisions, and residual monotonicity). -/
theorem foldl_rel {S E : Type} (step : S → E → S) (Allowed : E → Prop)
    (Rel : S → S → Prop) (hrefl : ∀ s, Rel s s)
    (htrans : ∀ a b c, Rel a b → Rel b c → Rel a c)
    (hstep : ∀ s e, Allowed e → Rel s (step s e)) :
    ∀ (es : List E), (∀ e ∈ es, Allowed e) → ∀ s, Rel s (es.foldl step s)
  | [], _, s => hrefl s
  | e :: es, hall, s =>
    htrans s (step s e) _
      (hstep s e (hall e (List.Mem.head es)))
      (foldl_rel step Allowed Rel hrefl htrans hstep es
        (fun d hd => hall d (List.mem_cons_of_mem e hd)) (step s e))

section

variable {H A : Type} [DecidableEq A]

/-- A mistake of the learner: a witnessed collision of its report with the need. -/
def Mistake (T : Terms H A) (σ : PoolRefusal.Aleph H) (a b : H) : Prop :=
  Collision σ.report T.need a b

instance instDecidableMistake (T : Terms H A) (σ : PoolRefusal.Aleph H) (a b : H) :
    Decidable (Mistake T σ a b) :=
  instDecidableCollision σ.report T.need a b

omit [DecidableEq A] in
theorem addStructure_no_new_collision (T : Terms H A) (f : H → Bool) (σ : PoolRefusal.Aleph H)
    {x y : H} (h : Mistake T (addStructure f σ) x y) : Mistake T σ x y :=
  ⟨(List.cons.inj h.1).2, h.2⟩

omit [DecidableEq A] in
/-- Rule 1 enacted by rule 2: a separating added feature removes the collision. -/
theorem addStructure_separating_removes (T : Terms H A) (f : H → Bool) (σ : PoolRefusal.Aleph H)
    {a b : H} (hf : f a ≠ f b) : ¬ Mistake T (addStructure f σ) a b :=
  fun h => hf (List.cons.inj h.1).1

/-- The learning step. A confirmation leaves the learner unchanged; a mistake
adds the separating lesson and retains the witness. -/
def learn (T : Terms H A) (σ : PoolRefusal.Aleph H) (e : H × H) : PoolRefusal.Aleph H :=
  if Mistake T σ e.1 e.2 then retain e (addStructure (T.lesson e.1 e.2) σ) else σ

/-- Run the learner over a supplied encounter stream. -/
def live (T : Terms H A) (σ : PoolRefusal.Aleph H) (es : List (H × H)) : PoolRefusal.Aleph H :=
  es.foldl (learn T) σ

theorem learn_confirmation (T : Terms H A) (σ : PoolRefusal.Aleph H) (e : H × H)
    (h : ¬ Mistake T σ e.1 e.2) : learn T σ e = σ := by
  unfold learn
  rw [if_neg h]

theorem learn_mistake (T : Terms H A) (σ : PoolRefusal.Aleph H) (e : H × H)
    (h : Mistake T σ e.1 e.2) :
    learn T σ e = retain e (addStructure (T.lesson e.1 e.2) σ) := by
  unfold learn
  rw [if_pos h]

/-- Canonical two-way splitter for `learn`: either confirmation (`¬ Mistake`
and no change) or mistake (`Mistake`, lesson + witness added, collision removed). -/
theorem learn_cases (T : Terms H A) (σ : PoolRefusal.Aleph H) (e : H × H) :
    (¬ Mistake T σ e.1 e.2 ∧ learn T σ e = σ) ∨
      (Mistake T σ e.1 e.2 ∧
        learn T σ e = retain e (addStructure (T.lesson e.1 e.2) σ) ∧
        ¬ Mistake T (learn T σ e) e.1 e.2) := by
  by_cases hm : Mistake T σ e.1 e.2
  · refine Or.inr ⟨hm, learn_mistake T σ e hm, ?_⟩
    rw [learn_mistake T σ e hm]
    exact addStructure_separating_removes T _ σ (T.separates e.1 e.2 hm.2)
  · exact Or.inl ⟨hm, learn_confirmation T σ e hm⟩

/-- Every step is either nothing, or rule 2 (add the lesson, retain the
witness) followed by rule 1 (the witnessed collision is gone). -/
theorem learn_two_rules (T : Terms H A) (σ : PoolRefusal.Aleph H) (e : H × H) :
    learn T σ e = σ ∨
      (Mistake T σ e.1 e.2 ∧
        learn T σ e = retain e (addStructure (T.lesson e.1 e.2) σ) ∧
        ¬ Mistake T (learn T σ e) e.1 e.2) :=
  (learn_cases T σ e).elim (fun h => Or.inl h.2) Or.inr

/-- After a step, the encountered pair is not a mistake. -/
theorem learn_resolves (T : Terms H A) (σ : PoolRefusal.Aleph H) (e : H × H) :
    ¬ Mistake T (learn T σ e) e.1 e.2 := by
  rcases learn_cases T σ e with ⟨hm, he⟩ | ⟨_, _, hr⟩
  · rw [he]; exact hm
  · exact hr

/-- A step never creates a mistake. -/
theorem learn_no_new_mistake (T : Terms H A) (σ : PoolRefusal.Aleph H) (e : H × H) {x y : H}
    (h : Mistake T (learn T σ e) x y) : Mistake T σ x y := by
  rcases learn_cases T σ e with ⟨_, he⟩ | ⟨_, he, _⟩
  · rw [he] at h; exact h
  · rw [he] at h; exact addStructure_no_new_collision T _ σ h

/-- Retraction one stage down: drop the latest lesson and its witness. At `<>`
it is refused (compare `SnCarrier.retractionDownMap` and its typed
`nonDescent` in `ANA-001-SN/lean4/SnCarrier.lean`). -/
def retract (σ : PoolRefusal.Aleph H) : Option (PoolRefusal.Aleph H) :=
  match σ.features, σ.ledger with
  | _ :: fs, _ :: led => some ⟨fs, led⟩
  | _, _ => none

end

section

variable {H A : Type}

theorem filter_length_lt {α : Type} (p q : α → Bool) :
    ∀ l : List α, (∀ x ∈ l, q x = true → p x = true) →
      (∃ x ∈ l, p x = true ∧ q x = false) →
      (l.filter q).length < (l.filter p).length
  | [], _, ⟨_, hx, _⟩ => nomatch hx
  | x :: xs, h, ⟨y, hy, hpy, hqy⟩ => by
    have hle := filter_length_le p q xs (fun z hz => h z (List.mem_cons_of_mem x hz))
    have hx : q x = true → p x = true := h x (List.Mem.head xs)
    cases hy with
    | head =>
      simp only [List.filter_cons, hpy, hqy]; simp; omega
    | tail _ hy' =>
      have hlt := filter_length_lt p q xs (fun z hz => h z (List.mem_cons_of_mem x hz))
        ⟨y, hy', hpy, hqy⟩
      cases hq : q x with
      | false =>
        cases hp : p x with
        | false => simp only [List.filter_cons, hq, hp]; exact hlt
        | true => simp only [List.filter_cons, hq, hp]; simp; omega
      | true =>
        have hpx : p x = true := hx hq
        simp only [List.filter_cons, hq, hpx]; simp; omega

/-- Predicate-parameterized pair census over `W × W` (shared by `obstructions`
in §6 and `gaps` in §11). -/
def pairCensus (rel : H → H → Prop) [∀ a b, Decidable (rel a b)] (W : List H) : Nat :=
  ((pairsWith W W).filter (fun e => decide (rel e.1 e.2))).length

theorem pairCensus_lt (rel₁ rel₂ : H → H → Prop)
    [∀ a b, Decidable (rel₁ a b)] [∀ a b, Decidable (rel₂ a b)] (W : List H)
    (himp : ∀ a b, rel₂ a b → rel₁ a b)
    {e : H × H} (hW : e.1 ∈ W ∧ e.2 ∈ W) (h1 : rel₁ e.1 e.2) (h2 : ¬ rel₂ e.1 e.2) :
    pairCensus rel₂ W < pairCensus rel₁ W :=
  filter_length_lt _ _ _
    (fun _ _ hq => decide_eq_true (himp _ _ (of_decide_eq_true hq)))
    ⟨e, mem_pairsWith hW.1 hW.2, decide_eq_true h1, decide_eq_false h2⟩

end

section

variable {H A : Type} [DecidableEq A]

/-- Active obstruction count relative to supplied `T.need` on finite listing `W`
(compare `activeObstructions` versus `cumulativeHistory` in
`ANA-001-SN/lean4/SnCarrier.lean`). -/
def obstructions (T : Terms H A) (W : List H) (σ : PoolRefusal.Aleph H) : Nat :=
  pairCensus (Mistake T σ) W

theorem obstructions_learn_lt (T : Terms H A) (W : List H) (σ : PoolRefusal.Aleph H) (e : H × H)
    (hW : e.1 ∈ W ∧ e.2 ∈ W) (hm : Mistake T σ e.1 e.2) :
    obstructions T W (learn T σ e) < obstructions T W σ :=
  pairCensus_lt (Mistake T σ) (Mistake T (learn T σ e)) W
    (fun _ _ => learn_no_new_mistake T σ e) hW hm (learn_resolves T σ e)

/-- Ledger length plus active obstructions does not increase in one step. -/
theorem learn_potential (T : Terms H A) (W : List H) (σ : PoolRefusal.Aleph H) (e : H × H)
    (hW : e.1 ∈ W ∧ e.2 ∈ W) :
    (learn T σ e).ledger.length + obstructions T W (learn T σ e) ≤
      σ.ledger.length + obstructions T W σ := by
  rcases learn_cases T σ e with ⟨_, he⟩ | ⟨hm, he, _⟩
  · rw [he]; exact Nat.le_refl _
  · have hlt := obstructions_learn_lt T W σ e hW hm
    have hl : (learn T σ e).ledger.length = σ.ledger.length + 1 := by rw [he]; rfl
    omega

theorem live_potential (T : Terms H A) (W : List H) (es : List (H × H))
    (hes : ∀ e ∈ es, e.1 ∈ W ∧ e.2 ∈ W) :
    ∀ σ : PoolRefusal.Aleph H, (live T σ es).ledger.length + obstructions T W (live T σ es) ≤
      σ.ledger.length + obstructions T W σ :=
  foldl_rel (learn T) (fun e => e.1 ∈ W ∧ e.2 ∈ W)
    (fun a b => b.ledger.length + obstructions T W b ≤ a.ledger.length + obstructions T W a)
    (fun _ => Nat.le_refl _) (fun _ _ _ hab hbc => Nat.le_trans hbc hab)
    (fun s e he => learn_potential T W s e he) es hes

/-- The learner consults its listing: the first listed occasion with the same report. -/
def consult (W : List H) (σ : PoolRefusal.Aleph H) (x : H) : Option H :=
  lookupByReport id σ.report W (σ.report x)

/-- Its answer, read off the consulted occasion. `none` is a typed refusal. -/
def answer (T : Terms H A) (W : List H) (σ : PoolRefusal.Aleph H) (x : H) : Option A :=
  (consult W σ x).map T.need

/-- Act on an occasion: when corrected, learn from the pair (consulted, actual). -/
def act (T : Terms H A) (W : List H) (σ : PoolRefusal.Aleph H) (x : H) : PoolRefusal.Aleph H :=
  match consult W σ x with
  | some h => learn T σ (h, x)
  | none => σ

/-- Practice over a supplied stream of occasions. -/
def practice (T : Terms H A) (W : List H) : PoolRefusal.Aleph H → List H → PoolRefusal.Aleph H
  | σ, [] => σ
  | σ, x :: xs => practice T W (act T W σ x) xs

/-- Count the wrong answers given during practice. -/
def practiceWrongs (T : Terms H A) (W : List H) : PoolRefusal.Aleph H → List H → Nat
  | _, [] => 0
  | σ, x :: xs =>
    (if answer T W σ x = some (T.need x) then 0 else 1) +
      practiceWrongs T W (act T W σ x) xs

end

/-- Agent execution mode recorded in the unified `RunReceipt` schema. -/
inductive AgentMode where
  | listingConsult
  | memoryOnly
  deriving DecidableEq, Repr

/-- Unified receipt schema across §8 (`listingConsult`) and §12 (`memoryOnly`). -/
structure RunReceipt where
  mode : AgentMode
  occasions : Nat
  wrongs : Nat
  refusals : Nat
  mistakesRetained : Nat
  obstructionsBefore : Nat
  obstructionsAfter : Nat
  deriving DecidableEq, Repr

/-- The record of what was checked against the terms (§7 listing-consult mode). -/
structure Receipt where
  occasions : Nat
  wrongAnswers : Nat
  mistakesRetained : Nat
  obstructionsBefore : Nat
  obstructionsAfter : Nat
  deriving DecidableEq, Repr

def Receipt.toRunReceipt (r : Receipt) : RunReceipt :=
  ⟨.listingConsult, r.occasions, r.wrongAnswers, 0,
    r.mistakesRetained, r.obstructionsBefore, r.obstructionsAfter⟩

def practiceReceipt (T : Terms (Fin 4) Nat) (xs : List (Fin 4)) : Receipt :=
  ⟨xs.length, practiceWrongs T world4 initialState xs,
    (practice T world4 initialState xs).ledger.length,
    obstructions T world4 initialState, obstructions T world4 (practice T world4 initialState xs)⟩

def twoPasses : List (Fin 4) := world4 ++ world4

section

variable {H A : Type}

/-- The acting learner with its own memory of met and corrected occasions. -/
structure Agent (H A : Type) where
  self : PoolRefusal.Aleph H
  memory : List (H × A)

/-- The agent at `<>`: no feature, no retained mistake, no memory. -/
def Agent.start : Agent H A := ⟨initialState, []⟩

/-- Recall the most recently remembered occasion whose current report matches. -/
def «recall» (σ : PoolRefusal.Aleph H) (mem : List (H × A)) (x : H) : Option (H × A) :=
  lookupByReport Prod.fst σ.report mem (σ.report x)

/-- The reply is a remembered correction; `none` is a typed refusal. Its inputs
are the agent and the occasion only. -/
def reply (s : Agent H A) (x : H) : Option A :=
  («recall» s.self s.memory x).map Prod.snd

/-- One refusal is counted when the recall is empty. -/
def refusedAt (s : Agent H A) (x : H) : Nat :=
  match reply s x with
  | some _ => 0
  | none => 1

theorem recall_spec {σ : PoolRefusal.Aleph H} {mem : List (H × A)} {x : H} {m : H × A}
    (h : «recall» σ mem x = some m) : m ∈ mem ∧ σ.report m.1 = σ.report x :=
  lookupByReport_spec h

/-- Every memory item lies on the listing and carries the correction it received. -/
def MemSound (T : Terms H A) (W : List H) (mem : List (H × A)) : Prop :=
  ∀ m ∈ mem, m.1 ∈ W ∧ m.2 = T.need m.1

theorem memSound_start (T : Terms H A) (W : List H) :
    MemSound T W (Agent.start : Agent H A).memory :=
  fun _ h => nomatch h

end

section

variable {H A : Type} [DecidableEq A]

/-- Meet an occasion, reply, then receive its correction `T.need x`.
* refusal: remember the occasion (rule 2 on memory);
* right reply: nothing changes;
* wrong reply from memory item `m`: add the lesson for `(m.1, x)`, retain that
  witness, and remember the occasion (rule 2); the witnessed collision is then
  gone (rule 1). -/
def meet (T : Terms H A) (s : Agent H A) (x : H) : Agent H A :=
  match «recall» s.self s.memory x with
  | none => ⟨s.self, (x, T.need x) :: s.memory⟩
  | some m =>
    if m.2 = T.need x then s
    else ⟨retain (m.1, x) (addStructure (T.lesson m.1 x) s.self), (x, T.need x) :: s.memory⟩

/-- One wrong reply is counted when the remembered correction differs from
the correction received. -/
def wrongAt (T : Terms H A) (s : Agent H A) (x : H) : Nat :=
  match reply s x with
  | some a => if a = T.need x then 0 else 1
  | none => 0

/-- The three cases of a step on a sound memory. A wrong reply is a witnessed
collision between a remembered occasion and the present one, and the step is
then exactly one learning step on that pair. -/
theorem meet_cases (T : Terms H A) (W : List H) (s : Agent H A) (x : H)
    (hs : MemSound T W s.memory) :
    (reply s x = none ∧ meet T s x = ⟨s.self, (x, T.need x) :: s.memory⟩) ∨
    (reply s x = some (T.need x) ∧ meet T s x = s) ∨
    (∃ m : H × A, reply s x = some m.2 ∧ m.2 ≠ T.need x ∧ m.1 ∈ W ∧
      Mistake T s.self m.1 x ∧
      meet T s x = ⟨learn T s.self (m.1, x), (x, T.need x) :: s.memory⟩) := by
  unfold reply meet
  cases hr : «recall» s.self s.memory x with
  | none => exact Or.inl ⟨rfl, rfl⟩
  | some m =>
    obtain ⟨hm, hrep⟩ := recall_spec hr
    by_cases he : m.2 = T.need x
    · refine Or.inr (Or.inl ⟨congrArg some he, ?_⟩)
      show (if m.2 = T.need x then s else _) = s
      rw [if_pos he]
    · have hmis : Mistake T s.self m.1 x := ⟨hrep, fun hn => he ((hs m hm).2.trans hn)⟩
      refine Or.inr (Or.inr ⟨m, rfl, he, (hs m hm).1, hmis, ?_⟩)
      show (if m.2 = T.need x then s else _) = _
      rw [if_neg he, learn_mistake T s.self (m.1, x) hmis]

/-- One step: memory stays sound, the ledger grows by exactly the wrong-reply
count, and each wrong reply costs at least one active obstruction. -/
theorem meet_step (T : Terms H A) (W : List H) (s : Agent H A) {x : H}
    (hs : MemSound T W s.memory) (hx : x ∈ W) :
    MemSound T W (meet T s x).memory ∧
    (meet T s x).self.ledger.length = s.self.ledger.length + wrongAt T s x ∧
    wrongAt T s x + obstructions T W (meet T s x).self ≤ obstructions T W s.self := by
  have hcons : MemSound T W ((x, T.need x) :: s.memory) := by
    intro m hm
    cases hm with
    | head => exact ⟨hx, rfl⟩
    | tail _ h => exact hs m h
  rcases meet_cases T W s x hs with ⟨hr, he⟩ | ⟨hr, he⟩ | ⟨m, hr, hne, hmW, hmis, he⟩
  · have hw : wrongAt T s x = 0 := by simp [wrongAt, hr]
    rw [he, hw]
    exact ⟨hcons, rfl, (Nat.le_of_eq (Nat.zero_add _))⟩
  · have hw : wrongAt T s x = 0 := by simp [wrongAt, hr]
    rw [he, hw]
    exact ⟨hs, rfl, (Nat.le_of_eq (Nat.zero_add _))⟩
  · have hw : wrongAt T s x = 1 := by simp [wrongAt, hr, hne]
    rw [he, hw]
    refine ⟨hcons, ?_, ?_⟩
    · show (learn T s.self (m.1, x)).ledger.length = _
      rw [learn_mistake T s.self (m.1, x) hmis]
      rfl
    · have hlt := obstructions_learn_lt T W s.self (m.1, x) ⟨hmW, hx⟩ hmis
      show 1 + obstructions T W (learn T s.self (m.1, x)) ≤ _
      omega

/-- Practice from the agent's own memory over a supplied stream of occasions. -/
def drill (T : Terms H A) (s : Agent H A) (xs : List H) : Agent H A :=
  xs.foldl (meet T) s

def drillWrongs (T : Terms H A) : Agent H A → List H → Nat
  | _, [] => 0
  | s, x :: xs => wrongAt T s x + drillWrongs T (meet T s x) xs

def drillRefusals (T : Terms H A) : Agent H A → List H → Nat
  | _, [] => 0
  | s, x :: xs => refusedAt s x + drillRefusals T (meet T s x) xs

/-- Any property of the features and ledger kept by every learning step on
listed pairs is kept along practice from memory (via `foldl_preserves`). -/
theorem drill_preserves (T : Terms H A) (W : List H) (P : PoolRefusal.Aleph H → Prop)
    (hP : ∀ σ e, e.1 ∈ W → e.2 ∈ W → P σ → P (learn T σ e))
    (xs : List H) (hxs : ∀ x ∈ xs, x ∈ W) :
    ∀ s : Agent H A, MemSound T W s.memory → P s.self → P (drill T s xs).self := by
  intro s hs h0
  exact (foldl_preserves (meet T) (· ∈ W)
    (fun st => MemSound T W st.memory ∧ P st.self)
    (fun st x hx ⟨hm, hp⟩ => by
      refine ⟨(meet_step T W st hm hx).1, ?_⟩
      rcases meet_cases T W st x hm with ⟨_, he⟩ | ⟨_, he⟩ | ⟨m, _, _, hmW, _, he⟩
      · rw [he]; exact hp
      · rw [he]; exact hp
      · rw [he]; exact hP st.self (m.1, x) hmW hx hp)
    xs hxs s ⟨hs, h0⟩).2

end

section

variable {H A : Type} [DecidableEq A]

/-- Active collisions of the pool learner on a finite listing (via shared `pairCensus`). -/
def gaps (need : H → A) (W : List H) (σ : PoolAleph H) : Nat :=
  pairCensus (Collision σ.self.report need) W

end

section

variable {H A : Type} [DecidableEq A] [DecidableEq H]

def poolLive (need : H → A) (pool : List (H → Bool)) (σ : PoolAleph H)
    (es : List (H × H)) : PoolAleph H :=
  es.foldl (poolLearn need pool) σ

theorem poolLive_preserves (need : H → A) (pool : List (H → Bool))
    (Allowed : H × H → Prop) (P : PoolAleph H → Prop)
    (hP : ∀ σ e, Allowed e → P σ → P (poolLearn need pool σ e))
    (es : List (H × H)) (hes : ∀ e ∈ es, Allowed e) {σ : PoolAleph H} (h0 : P σ) :
    P (poolLive need pool σ es) :=
  foldl_preserves (poolLearn need pool) Allowed P hP es hes σ h0

/-- With the `cover` row, no encounter is ever refused (`PoolVerdict.refused`
is unreachable). -/
theorem ofPool_never_refuses (need : H → A) (pool : List (H → Bool))
    (cover : ∀ a b, need a ≠ need b → ∃ f ∈ pool, f a ≠ f b)
    (σ : PoolAleph H) (e : H × H) :
    poolVerdict need pool σ e ≠ .refused := by
  intro href
  obtain ⟨hc, gap⟩ := (poolVerdict_refused_iff need pool σ e).mp href
  obtain ⟨f, hf, hne⟩ := cover e.1 e.2 hc.2
  exact hne (gap f hf)

/-- With the `cover` row, the pool learner is the learner of `Terms.ofPool`
and its residual never changes. -/
theorem poolLive_eq_live_ofPool (need : H → A) (pool : List (H → Bool))
    (cover : ∀ a b, need a ≠ need b → ∃ f ∈ pool, f a ≠ f b) (es : List (H × H)) :
    ∀ (σ : PoolRefusal.Aleph H) (r : List (H × H)),
      poolLive need pool ⟨σ, r⟩ es = ⟨live (Terms.ofPool need pool cover) σ es, r⟩ := by
  induction es with
  | nil => intro _ _; rfl
  | cons e es ih =>
    intro σ r
    have step : poolLearn need pool ⟨σ, r⟩ e = ⟨learn (Terms.ofPool need pool cover) σ e, r⟩ := by
      rcases learn_cases (Terms.ofPool need pool cover) σ e with ⟨hm, he⟩ | ⟨hm, he, _⟩
      · have hnc : ¬ Collision σ.report need e.1 e.2 := hm
        unfold poolLearn
        rw [if_neg hnc, he]
      · have hc : Collision σ.report need e.1 e.2 := hm
        obtain ⟨f, hf⟩ := firstSeparator_exists (cover e.1 e.2 hc.2)
        rw [he]
        unfold poolLearn
        rw [if_pos hc]
        show _ = (⟨retain e (addStructure (poolLesson pool e.1 e.2) σ), r⟩ : PoolAleph H)
        unfold poolLesson
        have hp : PoolRefusal.firstSeparator pool e.1 e.2 = some f := hf
        simp only [hf, hp]
    unfold poolLive live at ih ⊢
    simp only [List.foldl_cons]
    rw [step]
    exact ih _ r

def featureAt : List (H → Bool) → Nat → Option (H → Bool)
  | [], _ => none
  | f :: _, 0 => some f
  | _ :: fs, i + 1 => featureAt fs i

def firstSepIdx : List (H → Bool) → H → H → Option Nat
  | [], _, _ => none
  | f :: fs, a, b =>
    if f a != f b then some 0
    else (firstSepIdx fs a b).map (· + 1)

omit [DecidableEq A] [DecidableEq H] in
theorem firstSepIdx_of_firstSeparator (pool : List (H → Bool)) {a b : H} {f : H → Bool}
    (h : firstSeparator pool a b = some f) :
    ∃ i, firstSepIdx pool a b = some i ∧ i < pool.length ∧ featureAt pool i = some f := by
  induction pool with
  | nil => unfold firstSeparator at h; cases h
  | cons g gs ih =>
    unfold firstSeparator List.find? at h
    cases hne : (g a != g b) with
    | true =>
      rw [hne] at h
      injection h with hgf
      subst hgf
      refine ⟨0, ?_, Nat.zero_lt_succ _, rfl⟩
      unfold firstSepIdx
      rw [if_pos hne]
    | false =>
      rw [hne] at h
      obtain ⟨j, hj, hjlt, hjf⟩ := ih h
      refine ⟨j + 1, ?_, Nat.succ_lt_succ hjlt, hjf⟩
      unfold firstSepIdx
      rw [if_neg (by rw [hne]; decide), hj]
      rfl

/-- Index invariant for `poolLearn`: every retained mistake corresponds to a
distinct pool index whose feature is currently held in `σ.self.features`. -/
def PoolIdxInv (pool : List (H → Bool)) (σ : PoolAleph H) : Prop :=
  ∃ idxs : List Nat,
    idxs.length = σ.self.ledger.length ∧
    idxs.Nodup ∧
    (∀ i ∈ idxs, i < pool.length) ∧
    (∀ i ∈ idxs, ∃ f ∈ σ.self.features, featureAt pool i = some f)

omit [DecidableEq A] [DecidableEq H] in
theorem poolIdxInv_start (pool : List (H → Bool)) :
    PoolIdxInv pool (initialPool : PoolAleph H) :=
  ⟨[], rfl, List.nodup_nil, (fun _ h => nomatch h), (fun _ h => nomatch h)⟩

theorem poolLearn_idxInv (need : H → A) (pool : List (H → Bool)) {σ : PoolAleph H}
    (h : PoolIdxInv pool σ) (e : H × H) :
    PoolIdxInv pool (poolLearn need pool σ e) := by
  obtain ⟨idxs, hlen, hnd, hlt, hfeat⟩ := h
  unfold poolLearn
  by_cases hc : Collision σ.self.report need e.1 e.2
  · rw [if_pos hc]
    cases hfs : firstSeparator pool e.1 e.2 with
    | none =>
      refine ⟨idxs, ?_, hnd, hlt, ?_⟩
      · rw [addResidual_self]; exact hlen
      · rw [addResidual_self]; exact hfeat
    | some f =>
      obtain ⟨i, _, hi_lt, hi_feat⟩ := firstSepIdx_of_firstSeparator pool hfs
      have hf_sep : f e.1 ≠ f e.2 := firstSeparator_ne hfs
      have hi_not_mem : i ∉ idxs := by
        intro him
        obtain ⟨g, hg_mem, hg_at⟩ := hfeat i him
        have hgf : g = f := Option.some.inj (hg_at.symm.trans hi_feat)
        subst hgf
        exact hf_sep (readout_mem_eq hg_mem ((report_as_readout _ _).symm.trans (hc.1.trans (report_as_readout _ _))))
      refine ⟨i :: idxs, ?_, List.nodup_cons.mpr ⟨hi_not_mem, hnd⟩, ?_, ?_⟩
      · show idxs.length + 1 = σ.self.ledger.length + 1
        rw [hlen]
      · intro j hj
        cases hj with
        | head => exact hi_lt
        | tail _ h' => exact hlt j h'
      · intro j hj
        cases hj with
        | head => exact ⟨f, List.Mem.head _, hi_feat⟩
        | tail _ h' =>
          obtain ⟨g, hg, hgat⟩ := hfeat j h'
          exact ⟨g, List.mem_cons_of_mem f hg, hgat⟩
  · rw [if_neg hc]
    exact ⟨idxs, hlen, hnd, hlt, hfeat⟩

/-- The cover-free pool learner retains at most `pool.length` resolved mistakes
along any encounter stream, with no finite-listing requirement and no
`DecidableEq` on functions. -/
theorem poolLive_ledger_le_pool (need : H → A) (pool : List (H → Bool))
    (es : List (H × H)) :
    (poolLive need pool initialPool es).self.ledger.length ≤ pool.length := by
  obtain ⟨idxs, hlen, hnd, hlt, _⟩ :=
    poolLive_preserves need pool (fun _ => True) (PoolIdxInv pool)
      (fun _ e _ hi => poolLearn_idxInv need pool hi e) es (fun _ _ => trivial)
      (poolIdxInv_start pool)
  have hsub : idxs ⊆ List.range pool.length := fun i hi => List.mem_range.mpr (hlt i hi)
  have hbound := nodup_length_le_of_subset hnd hsub
  rw [List.length_range, hlen] at hbound
  exact hbound

/-- Corollary for `Terms.ofPool`: its ledger length is also bounded by `pool.length`. -/
theorem ofPool_ledger_le_pool (need : H → A) (pool : List (H → Bool))
    (cover : ∀ a b, need a ≠ need b → ∃ f ∈ pool, f a ≠ f b) (es : List (H × H)) :
    (live (Terms.ofPool need pool cover) initialState es).ledger.length ≤ pool.length := by
  have heq := congrArg (fun p => p.self.ledger.length)
    (poolLive_eq_live_ofPool need pool cover es initialState [])
  dsimp only at heq
  rw [← heq]
  exact poolLive_ledger_le_pool need pool es

end

structure MemoryReceipt where
  occasions : Nat
  wrongReplies : Nat
  refusals : Nat
  mistakesRetained : Nat
  obstructionsBefore : Nat
  obstructionsAfter : Nat
  deriving DecidableEq, Repr

def MemoryReceipt.toRunReceipt (r : MemoryReceipt) : RunReceipt :=
  ⟨.memoryOnly, r.occasions, r.wrongReplies, r.refusals,
    r.mistakesRetained, r.obstructionsBefore, r.obstructionsAfter⟩

def memoryReceipt (T : Terms (Fin 4) Nat) (xs : List (Fin 4)) : MemoryReceipt :=
  ⟨xs.length, drillWrongs T Agent.start xs, drillRefusals T Agent.start xs,
    (drill T Agent.start xs).self.ledger.length,
    obstructions T world4 initialState, obstructions T world4 (drill T Agent.start xs).self⟩

/-- Unified `RunReceipt` comparison across §8 (`listingConsult`) and §12
(`memoryOnly`) on `twoPasses`. -/
theorem receipt_unified_modes :
    (practiceReceipt (Terms.byNeed parity) twoPasses).toRunReceipt =
      ⟨.listingConsult, 8, 1, 0, 1, 8, 0⟩ ∧
    (memoryReceipt (Terms.byNeed parity) twoPasses).toRunReceipt =
      ⟨.memoryOnly, 8, 1, 1, 1, 8, 0⟩ := by
  decide

section

variable {H A : Type} [DecidableEq H] [DecidableEq A]

/-- State of a second-order learner carrying both its grown feature `pool` and
its `PoolAleph` state. -/
structure GrowingPoolAleph (H : Type) where
  pool : List (H → Bool)
  learner : PoolAleph H

/-- Start at `<>` with an empty feature pool `[]`, empty features, empty ledger,
and empty residuals. -/
def GrowingPoolAleph.bareStart : GrowingPoolAleph H :=
  ⟨[], initialPool⟩

/-- Mint a point-identity separator from a retained residual witness `r` (uses
host `DecidableEq H` only; takes no `need` input). -/
def mintResidualFeature (r : H × H) : H → Bool :=
  fun h => decide (h = r.1)

/-- Promote one retained residual `r`: add `mintResidualFeature r` to `pool`
and run one `poolLearn` step on `r` with a fresh residual queue. -/
def promoteResidual (need : H → A) (pool : List (H → Bool))
    (σ : PoolAleph H) (r : H × H) : GrowingPoolAleph H :=
  let pool' := mintResidualFeature r :: pool
  ⟨pool', poolLearn need pool' ⟨σ.self, []⟩ r⟩

/-- One second-order epoch: run `poolLive` over `es`; if any residual was
refused, promote the head residual into a new pool feature and resolve it. -/
def secondOrderEpoch (need : H → A) (es : List (H × H))
    (g : GrowingPoolAleph H) : GrowingPoolAleph H :=
  let ran := poolLive need g.pool ⟨g.learner.self, []⟩ es
  match ran.residual with
  | [] => ⟨g.pool, ran⟩
  | r :: _ => promoteResidual need g.pool ran r

/-- Iterate `secondOrderEpoch` starting from `<>` and an empty feature pool `[]`. -/
def climbFromEmptyPool (need : H → A) (es : List (H × H)) :
    Nat → GrowingPoolAleph H
  | 0 => GrowingPoolAleph.bareStart
  | k + 1 => secondOrderEpoch need es (climbFromEmptyPool need es k)

/-- Kernel receipt on `world4`: starting from `<>` and `pool = []` (`8` active
gaps), second-order residual promotion mints `3` point-identity features across
epochs `1..3`, drops active gaps `8 → 4 → 2 → 0`, and reaches a zero-residual
fixed point at epoch `4`. -/
theorem receipt_climb_from_empty_pool :
    let step := fun k =>
      let g := climbFromEmptyPool parity (pairsWith world4 world4) k
      (g.pool.length, g.learner.self.features.length,
        g.learner.residual.length, gaps parity world4 g.learner)
    [step 0, step 1, step 2, step 3, step 4] =
      [(0, 0, 0, 8), (1, 1, 0, 4), (2, 2, 0, 2), (3, 3, 0, 0), (3, 3, 0, 0)] := by
  decide

end

#print axioms learn_two_rules
#print axioms poolLive_ledger_le_pool
#print axioms receipt_unified_modes
#print axioms receipt_climb_from_empty_pool

end Aleph.LearnerRun
