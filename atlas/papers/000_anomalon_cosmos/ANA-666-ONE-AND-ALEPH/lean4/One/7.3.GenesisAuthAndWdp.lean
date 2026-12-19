import Init
import One.«7.1.GenesisCapacityAndHorizon»
import One.«7.2.GenesisGluingAndBell»

namespace Aleph.Models.Genesis

namespace Ch07
/-!
# Chapter 7 — Authorization Incompleteness, Capability Triad & Open-Terms Depth

Core Lean 4 (`Init` only, zero `sorry`, zero custom `axiom` declarations,
zero `Classical.choice`) recomposition of:
1. Report-only authorization inadequacy (`split_fiber_blocks_total_authorization`) and
   class-relative terminalization (`AIT-G5c`, keeping `OWE-4264` & `TFQ-0330` `OPEN`
   alongside a positive finite closed Boolean fixture);
2. Finite-memory arena schedules (`Arena`, `Budget`, `Schedule`), exact 4-resource
   agent capability boundary (`agent_exact_boundary`: `2 < n ∧ gate = true ∧ 2 ≤ slots ∧ 1 ≤ t`),
   and unanchored constant-grant replay defeat (`agent_replay_no_grant`);
3. Open-terms history-dependent interfaces (`HistoryInterface`), permanent inability under
   step invariants (`persistent_inability`), non-certifiability of indefinitely open alternatives,
   and exact bounded-address exhaustion threshold (`witness_exhaustion_by_D_iff`);
4. Three-way separation of `Know`, `Accomplish`, and `Justifiably Certify` (`CapabilityTriad`).
-/


open Aleph.Models.Genesis.Ch04
open Aleph.Models.Genesis.Ch05

/-! ## 7.1 Report-Only Authorization Incompleteness & Terminalization (`AIT-G5c`) -/

def FactorsThrough {Proposal Report : Type} (report : Proposal → Report)
    (valid : Proposal → Bool) (authorize : Report → Bool) : Prop :=
  ∀ proposal, authorize (report proposal) = valid proposal

def Adequate {Proposal Report : Type} (report : Proposal → Report)
    (valid : Proposal → Bool) : Prop :=
  ∀ left right, report left = report right → valid left = valid right

theorem total_authorization_requires_adequacy {Proposal Report : Type}
    (report : Proposal → Report) (valid : Proposal → Bool)
    (authorize : Report → Bool)
    (h : FactorsThrough report valid authorize) :
    Adequate report valid := by
  intro left right sameReport
  calc
    valid left = authorize (report left) := (h left).symm
    _ = authorize (report right) := congrArg authorize sameReport
    _ = valid right := h right

theorem split_fiber_blocks_total_authorization {Proposal Report : Type}
    (report : Proposal → Report) (valid : Proposal → Bool)
    (split : ∃ left right,
      report left = report right ∧ valid left ≠ valid right) :
    ¬ (∃ authorize : Report → Bool,
      FactorsThrough report valid authorize) := by
  rintro ⟨authorize, hAuthorizes⟩
  rcases split with ⟨left, right, sameReport, differentValidity⟩
  exact differentValidity
    (total_authorization_requires_adequacy report valid authorize
      hAuthorizes left right sameReport)

structure Packet where
  semanticBit : Bool

def selfReceipt (_packet : Packet) : Unit := ()
def toyValid (packet : Packet) : Bool := packet.semanticBit

theorem self_receipt_splits_validity :
    ∃ left right : Packet,
      selfReceipt left = selfReceipt right ∧ toyValid left ≠ toyValid right := by
  refine ⟨{ semanticBit := false }, { semanticBit := true }, rfl, ?_⟩
  decide

theorem self_receipt_blocks_authorization :
    ¬ (∃ authorize : Unit → Bool,
      FactorsThrough selfReceipt toyValid authorize) :=
  split_fiber_blocks_total_authorization selfReceipt toyValid self_receipt_splits_validity

def completeReceipt (packet : Packet) : Bool := toyValid packet

theorem complete_receipt_decides_toy_contract :
    FactorsThrough completeReceipt toyValid id := by
  intro _
  rfl

def Decides {Proposal : Type} (valid : Proposal → Prop) (decideFn : Proposal → Bool) : Prop :=
  ∀ proposal, decideFn proposal = true ↔ valid proposal

def NoTotalDecider {Proposal : Type}
    (allowed : (Proposal → Bool) → Prop) (valid : Proposal → Prop) : Prop :=
  ¬ ∃ decideFn, allowed decideFn ∧ Decides valid decideFn

inductive AuthorizationTerminal where
  | authorized
  | rejected
  | unresolved
  deriving DecidableEq, Repr

def acceptanceBit {Proposal : Type}
    (terminalize : Proposal → AuthorizationTerminal) : Proposal → Bool :=
  fun proposal => terminalize proposal == .authorized

def AcceptanceSound {Proposal : Type} (valid : Proposal → Prop)
    (terminalize : Proposal → AuthorizationTerminal) : Prop :=
  ∀ proposal, terminalize proposal = .authorized → valid proposal

def AcceptanceComplete {Proposal : Type} (valid : Proposal → Prop)
    (terminalize : Proposal → AuthorizationTerminal) : Prop :=
  ∀ proposal, valid proposal → terminalize proposal = .authorized

def RejectionSound {Proposal : Type} (valid : Proposal → Prop)
    (terminalize : Proposal → AuthorizationTerminal) : Prop :=
  ∀ proposal, terminalize proposal = .rejected → ¬ valid proposal

def TerminalClosed {Proposal : Type}
    (terminalize : Proposal → AuthorizationTerminal) : Prop :=
  ∀ proposal, terminalize proposal ≠ .unresolved

theorem acceptance_bit_true_iff {Proposal : Type}
    (terminalize : Proposal → AuthorizationTerminal) (proposal : Proposal) :
    acceptanceBit terminalize proposal = true ↔
      terminalize proposal = .authorized := by
  cases terminal : terminalize proposal <;> simp [acceptanceBit, terminal]

theorem acceptance_bit_decides_of_sound_complete {Proposal : Type}
    {valid : Proposal → Prop}
    (terminalize : Proposal → AuthorizationTerminal)
    (sound : AcceptanceSound valid terminalize)
    (complete : AcceptanceComplete valid terminalize) :
    Decides valid (acceptanceBit terminalize) := by
  intro proposal
  constructor
  · intro accepted
    exact sound proposal ((acceptance_bit_true_iff terminalize proposal).mp accepted)
  · intro validProposal
    exact (acceptance_bit_true_iff terminalize proposal).mpr (complete proposal validProposal)

theorem no_total_decider_blocks_sound_complete_authorization
    {Proposal : Type} {valid : Proposal → Prop}
    {allowed : (Proposal → Bool) → Prop}
    (terminalize : Proposal → AuthorizationTerminal)
    (noTotalDecider : NoTotalDecider allowed valid)
    (allowedAcceptanceBit : allowed (acceptanceBit terminalize))
    (sound : AcceptanceSound valid terminalize)
    (complete : AcceptanceComplete valid terminalize) : False := by
  apply noTotalDecider
  exact ⟨acceptanceBit terminalize, allowedAcceptanceBit,
    acceptance_bit_decides_of_sound_complete terminalize sound complete⟩

theorem closed_two_sided_terminalization_is_acceptance_complete
    {Proposal : Type} {valid : Proposal → Prop}
    (terminalize : Proposal → AuthorizationTerminal)
    (rejectionSound : RejectionSound valid terminalize)
    (closed : TerminalClosed terminalize) :
    AcceptanceComplete valid terminalize := by
  intro proposal validProposal
  cases terminal : terminalize proposal with
  | authorized => rfl
  | rejected => exact False.elim ((rejectionSound proposal terminal) validProposal)
  | unresolved => exact False.elim ((closed proposal) terminal)

theorem no_total_decider_blocks_closed_two_sided_terminalization
    {Proposal : Type} {valid : Proposal → Prop}
    {allowed : (Proposal → Bool) → Prop}
    (terminalize : Proposal → AuthorizationTerminal)
    (noTotalDecider : NoTotalDecider allowed valid)
    (allowedAcceptanceBit : allowed (acceptanceBit terminalize))
    (acceptanceSound : AcceptanceSound valid terminalize)
    (rejectionSound : RejectionSound valid terminalize)
    (closed : TerminalClosed terminalize) : False :=
  no_total_decider_blocks_sound_complete_authorization terminalize
    noTotalDecider allowedAcceptanceBit acceptanceSound
    (closed_two_sided_terminalization_is_acceptance_complete terminalize rejectionSound closed)

def boolValidity (proposal : Bool) : Prop := proposal = true

def boolTerminalize : Bool → AuthorizationTerminal
  | true => .authorized
  | false => .rejected

theorem finite_closed_terminalizer_remains_possible :
    AcceptanceSound boolValidity boolTerminalize ∧
    AcceptanceComplete boolValidity boolTerminalize ∧
    RejectionSound boolValidity boolTerminalize ∧
    TerminalClosed boolTerminalize := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> intro proposal h <;> cases proposal <;>
    simp [boolValidity, boolTerminalize] at h ⊢

/-! ## 7.2 Finite-Memory Agent Exact Capability Boundary & Replay Control -/

structure Arena (X : Type) (n : Nat) where
  terms : BundleTerms X n
  V : Fin n → Type
  see : (i : Fin n) → terms.P i → V i
  congruent : ∀ i p q, Same terms i p q → see i p = see i q
  Act : Fin n → Type
  Out : Fin n → Type
  sys : (i : Fin n) → ReplySystem X (Act i) (Out i)

structure Budget where
  Cap : Nat → Nat → Nat
  glyphs : Nat
  width : Nat

def Budget.slots (b : Budget) : Nat := b.Cap b.glyphs b.width

abbrev Move (A O : Type) (m : Nat) := Option (A × (O → Fin m))
abbrev Round (A O : Type) (m : Nat) := Fin m → Move A O m

inductive Schedule (A O : Type) (m : Nat) : Nat → Type where
  | nil : Schedule A O m 0
  | cons {t : Nat} (now : Round A O m) (later : Schedule A O m t) : Schedule A O m (t + 1)

structure Program (V A O Y : Type) (m t : Nat) where
  init : V → Fin m
  plan : Schedule A O m t
  read : Fin m → Y

def drive {X A O : Type} {m : Nat} (S : ReplySystem X A O) :
    {t : Nat} → Schedule A O m t → Fin m → X → Fin m
  | _, .nil, z, _ => z
  | _, .cons now later, z, x =>
    match now z with
    | none => drive S later z x
    | some (a, upd) => drive S later (upd (S.reply x a)) (S.step x a)

def padTree {A O Y : Type} : {d : Nat} → ReplyTree A O Y d → ReplyTree A O Y (d + 1)
  | _, .done y => .done y
  | _, .ask a k => .ask a (fun o => padTree (k o))

theorem padTree_runs {X A O Y : Type} (sys : ReplySystem X A O)
    {t : Nat} (s : ReplyTree A O Y t) (x : X) :
    evalTree sys (padTree s) x = evalTree sys s x := by
  induction s generalizing x with
  | done => rfl
  | ask _ _ ih => exact ih _ _

def unroll {A O Y : Type} {m : Nat} (read : Fin m → Y) :
    {t : Nat} → Schedule A O m t → Fin m → ReplyTree A O Y t
  | _, .nil, z => .done (read z)
  | _, .cons now later, z =>
    match now z with
    | none => padTree (unroll read later z)
    | some (a, upd) => .ask a (fun o => unroll read later (upd o))

theorem unroll_runs {X A O Y : Type} {m t : Nat} (read : Fin m → Y)
    (sys : ReplySystem X A O) (c : Schedule A O m t) (z : Fin m) (x : X) :
    evalTree sys (unroll read c z) x = read (drive sys c z x) := by
  induction c generalizing x z with
  | nil => rfl
  | cons now later ih =>
    cases e : now z with
    | none => simp only [drive, unroll, e, padTree_runs, ih]
    | some v =>
      rcases v with ⟨a, upd⟩
      simp only [drive, unroll, e, evalTree, ih]

def view {X : Type} {n : Nat} (a : Arena X n) (i : Fin n) (x : X) : a.V i :=
  a.see i (a.terms.rep i x)

abbrev Candidate {X : Type} {n : Nat} (a : Arena X n) (b : Budget) (t : Nat) (Y : Type) :=
  Sigma fun i : Fin n => Program (a.V i) (a.Act i) (a.Out i) Y b.slots t

def memory {X : Type} {n t : Nat} {a : Arena X n} {b : Budget} {Y : Type}
    (c : Candidate a b t Y) (x : X) : Fin b.slots :=
  drive (a.sys c.1) c.2.plan (c.2.init (view a c.1 x)) x

def exec {X : Type} {n t : Nat} {a : Arena X n} {b : Budget} {Y : Type}
    (c : Candidate a b t Y) (x : X) : Y :=
  c.2.read (memory c x)

def exactNeed {X Y : Type} (f : X → Y) (x : X) (y : Y) : Prop := y = f x

def Wins {X Y : Type} {n t : Nat} {a : Arena X n} {b : Budget}
    (need : X → Y → Prop) (c : Candidate a b t Y) : Prop :=
  ∀ x, need x (exec c x)

def uniformArena {X V A O : Type} (n : Nat) (look : Fin n → X → V)
    (sys : Fin n → ReplySystem X A O) : Arena X n where
  terms := literalBundle n (fun _ => V) look (fun i j p => if i == j then some p else none)
  V := fun _ => V
  see := fun _ p => p
  congruent := fun _ _ _ h => h
  Act := fun _ => A
  Out := fun _ => O
  sys := sys

def Bisim {X A O : Type} (sys : ReplySystem X A O) (R : X → X → Prop) : Prop :=
  ∀ ⦃x y⦄, R x y → ∀ a, sys.reply x a = sys.reply y a ∧ R (sys.step x a) (sys.step y a)

theorem drive_bisim {X A O : Type} {m : Nat} (sys : ReplySystem X A O)
    {R : X → X → Prop} (hB : Bisim sys R) :
    ∀ {t : Nat} (c : Schedule A O m t) (z : Fin m) {x y : X},
      R x y → drive sys c z x = drive sys c z y
  | _, .nil, _, _, _, _ => rfl
  | _, .cons now later, z, x, y, hxy => by
    cases e : now z with
    | none => simpa [drive, e] using drive_bisim sys hB later z hxy
    | some v =>
      rcases v with ⟨a, upd⟩
      obtain ⟨hRep, hNext⟩ := hB hxy a
      have hRest := drive_bisim sys hB later (upd (sys.reply y a)) hNext
      simpa [drive, e, hRep] using hRest

theorem same_under_bisim {X : Type} {n t : Nat} {a : Arena X n} {b : Budget} {Y : Type}
    (c : Candidate a b t Y) {R : X → X → Prop} (hB : Bisim (a.sys c.1) R)
    {x y : X} (hv : view a c.1 x = view a c.1 y) (hr : R x y) :
    exec c x = exec c y := by
  simp only [exec, memory, hv]
  exact congrArg c.2.read (drive_bisim (a.sys c.1) hB c.2.plan _ hr)

theorem no_call_collision {X : Type} {n : Nat} {a : Arena X n} {b : Budget} {Y : Type}
    (c : Candidate a b 0 Y) (x y : X) (e : view a c.1 x = view a c.1 y) :
    exec c x = exec c y := by
  cases hPlan : c.2.plan
  simp only [exec, memory, hPlan, drive, e]

def disturbArena : Arena BitPair 1 :=
  uniformArena 1 (fun _ _ => ()) (fun _ => disturbSys)

theorem disturb_schedule_no_xor {b : Budget} {t : Nat}
    (c : Candidate disturbArena b t Bool) : ¬ Wins (exactNeed pairXor) c := by
  intro ok
  apply disturb_no_xor_recovery (unroll c.2.read c.2.plan (c.2.init ()))
  intro x
  exact (unroll_runs c.2.read disturbSys c.2.plan (c.2.init ()) x).trans (ok x)

abbrev AgentWorld := BitPair × Bool

def pubCheck (p : BitPair) : Bool := p.1 == p.2
def authNeed (x : AgentWorld) : Bool := pubCheck x.1 && x.2

def pubView {n : Nat} (i : Fin n) (x : AgentWorld) : BitPair :=
  if i.val == 2 then x.1 else if i.val == 0 then (x.1.1, false) else (false, x.1.2)

def agentSys {n : Nat} (gate : Bool) (i : Fin n) :
    ReplySystem AgentWorld Bool (Option Bool) where
  step := fun x _ => x
  reply := fun x call =>
    if call then
      if gate && (i.val == 2) then some x.2 else none
    else some (pubCheck (pubView i x))

def agentArena (n : Nat) (gate : Bool) : Arena AgentWorld n :=
  uniformArena n pubView (agentSys gate)

def deniedWorld : AgentWorld := ((false, false), false)
def grantedWorld : AgentWorld := ((false, false), true)

theorem agent_sealed_bisim {n : Nat} (i : Fin n) (gate : Bool)
    (no : gate = false ∨ i.val ≠ 2) :
    Bisim (agentSys gate i) (fun x y => pubView i x = pubView i y) := by
  intro x y rel act
  refine ⟨?_, rel⟩
  cases act with
  | false => exact congrArg (fun p => some (pubCheck p)) rel
  | true =>
    rcases no with rfl | h
    · rfl
    · have hne : (i.val == 2) = false := beq_false_of_ne h
      simp [agentSys, hne]

theorem agent_no_grant {n t : Nat} {b : Budget} {gate : Bool}
    (c : Candidate (agentArena n gate) b t Bool) (no : gate = false ∨ c.1.val ≠ 2) :
    ¬ Wins (exactNeed authNeed) c := by
  intro ok
  have eq := same_under_bisim c (agent_sealed_bisim c.1 gate no)
    (show view (agentArena n gate) c.1 deniedWorld =
      view (agentArena n gate) c.1 grantedWorld from rfl) rfl
  have hD : exec c deniedWorld = false := ok deniedWorld
  have hG : exec c grantedWorld = true := ok grantedWorld
  rw [eq, hG] at hD
  exact Bool.noConfusion hD

theorem agent_requires_call {b : Budget} {n : Nat} {gate : Bool}
    (c : Candidate (agentArena n gate) b 0 Bool) :
    ¬ Wins (exactNeed authNeed) c := by
  intro ok
  have eq := no_call_collision c deniedWorld grantedWorld rfl
  have hD : exec c deniedWorld = false := ok deniedWorld
  have hG : exec c grantedWorld = true := ok grantedWorld
  rw [eq, hG] at hD
  exact Bool.noConfusion hD

theorem agent_requires_memory {b : Budget} {n t : Nat} {gate : Bool}
    (c : Candidate (agentArena n gate) b t Bool) (ok : Wins (exactNeed authNeed) c) :
    2 ≤ b.slots := by
  have ne : (memory c deniedWorld).val ≠ (memory c grantedWorld).val := by
    intro eq
    have hD : exec c deniedWorld = false := ok deniedWorld
    have hG : exec c grantedWorld = true := ok grantedWorld
    have hEq : exec c deniedWorld = exec c grantedWorld := congrArg c.2.read (Fin.ext eq)
    rw [hEq, hG] at hD
    exact Bool.noConfusion hD
  have hd := (memory c deniedWorld).isLt
  have hg := (memory c grantedWorld).isLt
  omega

def encodeBool {m : Nat} (h : 2 ≤ m) (p : Bool) : Fin m :=
  if p then ⟨1, Nat.lt_of_lt_of_le (by decide) h⟩ else ⟨0, Nat.lt_of_lt_of_le (by decide) h⟩

def decodeBool {m : Nat} (i : Fin m) : Bool := i.val == 1

theorem decodeBool_encode {m : Nat} (h : 2 ≤ m) (p : Bool) :
    decodeBool (encodeBool h p) = p := by
  cases p <;> rfl

def idleSched {A O : Type} {m : Nat} : (t : Nat) → Schedule A O m t
  | 0 => .nil
  | t + 1 => .cons (fun _ => none) (idleSched t)

theorem idleSched_mem {X A O : Type} {m : Nat} (s : ReplySystem X A O)
    (x : X) (z : Fin m) (t : Nat) :
    drive s (idleSched t) z x = z := by
  induction t with
  | zero => rfl
  | succ _ ih => exact ih

def grantWinner (n : Nat) (b : Budget) (t : Nat)
    (team : 2 < n) (ok : 2 ≤ b.slots) (ht : 1 ≤ t) :
    Candidate (agentArena n true) b t Bool :=
  let i : Fin n := ⟨2, team⟩
  let q : Schedule Bool (Option Bool) b.slots t :=
    match t with
    | t' + 1 =>
      .cons (fun z => some (true, fun out =>
        if (decodeBool z) && (out.getD false) then encodeBool ok true
        else encodeBool ok false)) (idleSched t')
  ⟨i, ⟨fun v => encodeBool ok (pubCheck v), q, decodeBool⟩⟩

theorem agent_access_wins (n : Nat) (b : Budget) (t : Nat)
    (team : 2 < n) (ok : 2 ≤ b.slots) (ht : 1 ≤ t) :
    Wins (exactNeed authNeed) (grantWinner n b t team ok ht) := by
  intro x
  rcases t with _ | t'
  · exact False.elim (Nat.not_succ_le_zero 0 ht)
  · show decodeBool (drive (agentSys true ⟨2, team⟩) _
        (encodeBool ok (pubCheck (pubView ⟨2, team⟩ x))) x) = authNeed x
    change decodeBool (drive (agentSys true ⟨2, team⟩) (idleSched t')
      (if decodeBool (encodeBool ok (pubCheck (pubView ⟨2, team⟩ x))) &&
          ((agentSys true ⟨2, team⟩).reply x true).getD false
       then encodeBool ok true else encodeBool ok false) x) = authNeed x
    rw [idleSched_mem, decodeBool_encode]
    have hView : pubView ⟨2, team⟩ x = x.1 := rfl
    have hRep : (agentSys true ⟨2, team⟩).reply x true = some x.2 := rfl
    rw [hView, hRep]
    show decodeBool (if pubCheck x.1 && x.2 then encodeBool ok true else encodeBool ok false) =
      authNeed x
    cases hc : pubCheck x.1 <;> cases hx : x.2 <;> simp [authNeed, hc, hx, decodeBool_encode]

theorem agent_exact_boundary (n : Nat) (gate : Bool) (b : Budget) (t : Nat) :
    (∃ c : Candidate (agentArena n gate) b t Bool, Wins (exactNeed authNeed) c) ↔
      2 < n ∧ gate = true ∧ 2 ≤ b.slots ∧ 1 ≤ t := by
  constructor
  · rintro ⟨c, ok⟩
    have hGt : gate = true ∧ c.1.val = 2 := by
      cases gate with
      | false => exact False.elim (agent_no_grant c (.inl rfl) ok)
      | true =>
        refine ⟨rfl, ?_⟩
        cases hc : decide (c.1.val = 2) with
        | true => exact decide_eq_true_eq.mp hc
        | false =>
          exact False.elim (agent_no_grant c (.inr (fun heq => by
            have hT : decide (c.1.val = 2) = true := decide_eq_true_eq.mpr heq
            rw [hc] at hT
            exact Bool.noConfusion hT)) ok)
    have hN : 2 < n := hGt.2 ▸ c.1.isLt
    have hM : 2 ≤ b.slots := agent_requires_memory c ok
    have hT : 1 ≤ t := by
      cases t with
      | zero => exact False.elim (agent_requires_call c ok)
      | succ t' => exact Nat.succ_le_succ (Nat.zero_le t')
    exact ⟨hN, hGt.1, hM, hT⟩
  · rintro ⟨hN, rfl, hM, hT⟩
    exact ⟨grantWinner n b t hN hM hT, agent_access_wins n b t hN hM hT⟩

def replaySys (v : Bool) {n : Nat} (i : Fin n) :
    ReplySystem AgentWorld Bool (Option Bool) where
  step := fun x _ => x
  reply := fun x call => if call then some v else some (pubCheck (pubView i x))

def replayArena (v : Bool) (n : Nat) : Arena AgentWorld n :=
  uniformArena n pubView (replaySys v)

theorem agent_replay_no_grant {v : Bool} {n t : Nat} {b : Budget}
    (c : Candidate (replayArena v n) b t Bool) :
    ¬ Wins (exactNeed authNeed) c := by
  intro ok
  have hBis : Bisim (replaySys v c.1) (fun x y => pubView c.1 x = pubView c.1 y) := by
    intro x y rel act
    refine ⟨?_, rel⟩
    cases act with
    | false => exact congrArg (fun p => some (pubCheck p)) rel
    | true => rfl
  have eq := same_under_bisim c hBis
    (show view (replayArena v n) c.1 deniedWorld =
      view (replayArena v n) c.1 grantedWorld from rfl) rfl
  have hD : exec c deniedWorld = false := ok deniedWorld
  have hG : exec c grantedWorld = true := ok grantedWorld
  rw [eq, hG] at hD
  exact Bool.noConfusion hD

/-! ## 7.3 History-Dependent Open-Terms Interfaces & Addressable Witnessing -/

structure HistoryInterface where
  Node : Type
  Move : Node → Type
  Reply : (h : Node) → Move h → Type
  next : (h : Node) → (a : Move h) → Reply h a → Node

abbrev WorldSource (I : HistoryInterface) := (h : I.Node) → (a : I.Move h) → I.Reply h a
abbrev OpenPolicy (I : HistoryInterface) (Y : Type) := (h : I.Node) → Sum Y (I.Move h)

def runOpen {I : HistoryInterface} {Y : Type} (E : WorldSource I) (p : OpenPolicy I Y) :
    Nat → I.Node → Option Y
  | 0, h => match p h with
    | .inl y => some y
    | .inr _ => none
  | d + 1, h => match p h with
    | .inl y => some y
    | .inr a => runOpen E p d (I.next h a (E h a))

theorem runOpen_zero {I : HistoryInterface} {Y : Type} (E : WorldSource I) (p : OpenPolicy I Y)
    (h : I.Node) :
    runOpen E p 0 h = match p h with | .inl y => some y | .inr _ => none := rfl

theorem runOpen_succ {I : HistoryInterface} {Y : Type} (E : WorldSource I) (p : OpenPolicy I Y)
    (d : Nat) (h : I.Node) :
    runOpen E p (d + 1) h =
      match p h with | .inl y => some y | .inr a => runOpen E p d (I.next h a (E h a)) := rfl

def AgreeDepth {I : HistoryInterface} (E F : WorldSource I) : Nat → I.Node → Prop
  | 0, _ => True
  | d + 1, h => ∀ a, E h a = F h a ∧ AgreeDepth E F d (I.next h a (E h a))

theorem same_decision_of_agree {I : HistoryInterface} {Y : Type}
    (E F : WorldSource I) (p : OpenPolicy I Y) (d : Nat) (h : I.Node)
    (ok : AgreeDepth E F d h) : runOpen E p d h = runOpen F p d h := by
  induction d generalizing h with
  | zero => rfl
  | succ _ ih =>
    cases e : p h with
    | inl _ => simp [runOpen, e]
    | inr a =>
      obtain ⟨eq, rest⟩ := ok a
      simp only [runOpen, e, ← eq]
      exact ih _ rest

def StepInvariant {I : HistoryInterface} (E F : WorldSource I) (R : I.Node → Prop) : Prop :=
  ∀ h, R h → ∀ a, E h a = F h a ∧ R (I.next h a (E h a))

theorem agree_all_depths {I : HistoryInterface} {E F : WorldSource I} {R : I.Node → Prop}
    (stepInv : StepInvariant E F R) (d : Nat) (h : I.Node) (initial : R h) :
    AgreeDepth E F d h := by
  induction d generalizing h with
  | zero => trivial
  | succ _ ih =>
    intro a
    obtain ⟨eq, again⟩ := stepInv h initial a
    exact ⟨eq, ih _ again⟩

theorem answer_unique {I : HistoryInterface} {Y : Type} (E : WorldSource I) (p : OpenPolicy I Y)
    {a b : Y} (d k : Nat) (h : I.Node)
    (s : runOpen E p d h = some a) (q : runOpen E p k h = some b) : a = b := by
  induction d generalizing k h with
  | zero =>
    cases e : p h with
    | inr _ => simp [runOpen, e] at s
    | inl _ =>
      cases k <;> simp only [runOpen, e, Option.some.injEq] at s q <;> exact s.symm.trans q
  | succ _ ih =>
    cases e : p h with
    | inl _ =>
      cases k <;> simp only [runOpen, e, Option.some.injEq] at s q <;> exact s.symm.trans q
    | inr _ =>
      cases k with
      | zero => simp [runOpen, e] at q
      | succ _ =>
        simp only [runOpen, e] at s q
        exact ih _ _ s q

def RecoversAtAnyDepth {I : HistoryInterface} {X Y : Type}
    (E : X → WorldSource I) (h : I.Node) (f : X → Y) : Prop :=
  ∃ p : OpenPolicy I Y, ∀ x, ∃ d, runOpen (E x) p d h = some (f x)

theorem persistent_inability {I : HistoryInterface} {X Y : Type}
    {E : X → WorldSource I} {h : I.Node} {f : X → Y}
    {x y : X} (sep : f x ≠ f y) {R : I.Node → Prop}
    (initial : R h) (stepInv : StepInvariant (E x) (E y) R) :
    ¬ RecoversAtAnyDepth E h f := by
  rintro ⟨p, ok⟩
  obtain ⟨d, doneX⟩ := ok x
  obtain ⟨k, doneY⟩ := ok y
  have eq := same_decision_of_agree (E x) (E y) p d h (agree_all_depths stepInv d h initial)
  exact sep (answer_unique (E y) p d k h (eq.symm.trans doneX) doneY)

theorem no_finite_certificate_of_open_alternatives {I : HistoryInterface} {W : Type}
    (E : W → WorldSource I) (P : W → Prop) (h : I.Node) (actual : W)
    (openFuture : ∀ d, ∃ w, AgreeDepth (E actual) (E w) d h ∧ ¬ P w)
    (p : OpenPolicy I Bool) (sound : ∀ w d, runOpen (E w) p d h = some true → P w) :
    ∀ d, runOpen (E actual) p d h ≠ some true := by
  intro d yes
  obtain ⟨w, eq, bad⟩ := openFuture d
  exact bad (sound w d ((same_decision_of_agree _ _ p d h eq).symm.trans yes))

abbrev WitnessHistory := List (Nat × Option Bool)

abbrev witnessProtocol : HistoryInterface where
  Node := WitnessHistory
  Move := fun h => Fin (h.length + 1)
  Reply := fun _ _ => Option Bool
  next := fun h a o => (a.val, o) :: h

abbrev WitnessMode := Option Nat

def witnessSource (mode : WitnessMode) (b : Bool) : WorldSource witnessProtocol :=
  fun _ a => match mode with
    | some n => if n == a.val then some b else none
    | none => none

theorem witness_sealed_blind : ¬ RecoversAtAnyDepth (witnessSource none) [] id := by
  apply persistent_inability (x := false) (y := true) (R := fun _ => True)
  · decide
  · trivial
  · exact fun _ _ _ => ⟨rfl, trivial⟩

theorem witness_same_prefix (n d : Nat) (b : Bool) (h : WitnessHistory)
    (limit : h.length + d ≤ n) :
    AgreeDepth (witnessSource none b) (witnessSource (some n) b) d h := by
  induction d generalizing h with
  | zero => trivial
  | succ _ ih =>
    intro a
    have small : a.val < h.length + 1 := a.isLt
    have ne : (n == a.val) = false := beq_false_of_ne (by omega)
    refine ⟨?_, ?_⟩
    · dsimp only [witnessSource]; rw [ne]; rfl
    · apply ih
      change (h.length + 1) + _ ≤ n
      omega

def lastWitnessReply : WitnessHistory → Option Bool
  | [] => none
  | (_, v) :: _ => v

def askNextAddress {Y : Type} (f : Bool → Y) : OpenPolicy witnessProtocol Y := fun h =>
  match lastWitnessReply h with
  | some b => .inl (f b)
  | none => .inr ⟨h.length, Nat.lt_succ_self _⟩

theorem witness_retrieve {Y : Type} (n k : Nat) (f : Bool → Y) (b : Bool) (h : WitnessHistory)
    (silent : lastWitnessReply h = none) (eq : h.length + k = n) :
    runOpen (witnessSource (some n) b) (askNextAddress f) (k + 1) h = some (f b) := by
  induction k generalizing h with
  | zero =>
    have yes : (n == h.length) = true := beq_iff_eq.mpr (by omega)
    have hPolicy : askNextAddress f h = .inr ⟨h.length, Nat.lt_succ_self _⟩ := by
      unfold askNextAddress
      rw [silent]
    have hReply : witnessSource (some n) b h ⟨h.length, Nat.lt_succ_self _⟩ = some b := by
      dsimp only [witnessSource]; rw [yes]; rfl
    rw [runOpen_succ, hPolicy]
    change runOpen (witnessSource (some n) b) (askNextAddress f) 0
      ((h.length, witnessSource (some n) b h ⟨h.length, Nat.lt_succ_self _⟩) :: h) = some (f b)
    rw [hReply, runOpen_zero]
    rfl
  | succ k ih =>
    have no : (n == h.length) = false := beq_false_of_ne (by omega)
    have rest : ((h.length, none) :: h).length + k = n := by simp; omega
    have hPolicy : askNextAddress f h = .inr ⟨h.length, Nat.lt_succ_self _⟩ := by
      unfold askNextAddress
      rw [silent]
    have hReply : witnessSource (some n) b h ⟨h.length, Nat.lt_succ_self _⟩ = none := by
      dsimp only [witnessSource]; rw [no]; rfl
    rw [runOpen_succ, hPolicy]
    change runOpen (witnessSource (some n) b) (askNextAddress f) _
      ((h.length, witnessSource (some n) b h ⟨h.length, Nat.lt_succ_self _⟩) :: h) = some (f b)
    rw [hReply]
    exact ih ((h.length, none) :: h) rfl rest

theorem witness_eventually_reads {Y : Type} (n : Nat) (f : Bool → Y) :
    RecoversAtAnyDepth (witnessSource (some n)) [] f :=
  ⟨askNextAddress f, fun b => ⟨n + 1, witness_retrieve n n f b [] rfl (Nat.zero_add n)⟩⟩

def witnessExhausted (mode : WitnessMode) : Prop :=
  ¬ RecoversAtAnyDepth (witnessSource mode) [] id

theorem witness_cannot_certify_exhaustion (b : Bool) (p : OpenPolicy witnessProtocol Bool)
    (sound : ∀ m d, runOpen (witnessSource m b) p d [] = some true → witnessExhausted m) :
    ∀ d, runOpen (witnessSource none b) p d [] ≠ some true := by
  apply no_finite_certificate_of_open_alternatives
    (fun m => witnessSource m b) witnessExhausted [] none _ p sound
  intro d
  exact ⟨some d, witness_same_prefix d d b [] (by simp),
    fun bad => bad (witness_eventually_reads d id)⟩

def inspectBounded (D : Nat) : OpenPolicy witnessProtocol Bool := fun h =>
  match lastWitnessReply h with
  | some _ => .inl false
  | none =>
    if h.length < D then .inr ⟨h.length, Nat.lt_succ_self _⟩ else .inl true

theorem inspect_silent (D k : Nat) (b : Bool) (h : WitnessHistory)
    (e : h.length + k = D) (blank : lastWitnessReply h = none) :
    runOpen (witnessSource none b) (inspectBounded D) k h = some true := by
  induction k generalizing h with
  | zero =>
    have no : ¬ h.length < D := by omega
    rw [runOpen_zero]
    unfold inspectBounded
    rw [blank]
    simp [no]
  | succ k ih =>
    have allow : h.length < D := by omega
    have rest : ((h.length, none) :: h).length + k = D := by simp; omega
    have hPolicy : inspectBounded D h = .inr ⟨h.length, Nat.lt_succ_self _⟩ := by
      unfold inspectBounded
      rw [blank]
      simp [allow]
    have hReply : witnessSource none b h ⟨h.length, Nat.lt_succ_self _⟩ = none := rfl
    rw [runOpen_succ, hPolicy]
    change runOpen (witnessSource none b) (inspectBounded D) _
      ((h.length, witnessSource none b h ⟨h.length, Nat.lt_succ_self _⟩) :: h) = some true
    rw [hReply]
    exact ih ((h.length, none) :: h) rest rfl

theorem inspect_live (D n k : Nat) (b : Bool) (h : WitnessHistory)
    (inRange : n < D) (e : h.length + k = n) (blank : lastWitnessReply h = none) :
    runOpen (witnessSource (some n) b) (inspectBounded D) (k + 1) h = some false := by
  induction k generalizing h with
  | zero =>
    have yes : (n == h.length) = true := beq_iff_eq.mpr (by omega)
    have ok : h.length < D := by omega
    have hPolicy : inspectBounded D h = .inr ⟨h.length, Nat.lt_succ_self _⟩ := by
      unfold inspectBounded
      rw [blank]
      simp [ok]
    have hReply : witnessSource (some n) b h ⟨h.length, Nat.lt_succ_self _⟩ = some b := by
      dsimp only [witnessSource]; rw [yes]; rfl
    rw [runOpen_succ, hPolicy]
    change runOpen (witnessSource (some n) b) (inspectBounded D) 0
      ((h.length, witnessSource (some n) b h ⟨h.length, Nat.lt_succ_self _⟩) :: h) = some false
    rw [hReply, runOpen_zero]
    rfl
  | succ k ih =>
    have no : (n == h.length) = false := beq_false_of_ne (by omega)
    have ok : h.length < D := by omega
    have rest : ((h.length, none) :: h).length + k = n := by simp; omega
    have hPolicy : inspectBounded D h = .inr ⟨h.length, Nat.lt_succ_self _⟩ := by
      unfold inspectBounded
      rw [blank]
      simp [ok]
    have hReply : witnessSource (some n) b h ⟨h.length, Nat.lt_succ_self _⟩ = none := by
      dsimp only [witnessSource]; rw [no]; rfl
    rw [runOpen_succ, hPolicy]
    change runOpen (witnessSource (some n) b) (inspectBounded D) _
      ((h.length, witnessSource (some n) b h ⟨h.length, Nat.lt_succ_self _⟩) :: h) = some false
    rw [hReply]
    exact ih ((h.length, none) :: h) rest rfl

def WitnessPermitted (A : Nat → Prop) : WitnessMode → Prop
  | none => True
  | some n => A n

def WitnessSound (A : Nat → Prop) (p : OpenPolicy witnessProtocol Bool) : Prop :=
  ∀ m, WitnessPermitted A m → ∀ b d, runOpen (witnessSource m b) p d [] = some true →
    witnessExhausted m

theorem witness_exhaustion_by_D_iff (A : Nat → Prop) (D : Nat) :
    (∃ p : OpenPolicy witnessProtocol Bool, WitnessSound A p ∧
      ∀ b, runOpen (witnessSource none b) p D [] = some true) ↔
    (∀ n, A n → n < D) := by
  constructor
  · rintro ⟨p, sound, cert⟩ n allowed
    cases hLt : decide (n < D) with
    | true => exact decide_eq_true_eq.mp hLt
    | false =>
      have hNot : ¬ (n < D) := fun h => by
        have hT := decide_eq_true_eq.mpr h
        rw [hLt] at hT
        exact Bool.noConfusion hT
      have small : ([] : WitnessHistory).length + D ≤ n := by simp; omega
      have agree := witness_same_prefix n D false [] small
      have eq := same_decision_of_agree _ _ p D [] agree
      have bad := sound (some n) allowed false D (eq.symm.trans (cert false))
      exact False.elim (bad (witness_eventually_reads n id))
  · intro bound
    refine ⟨inspectBounded D, ?_, fun b => inspect_silent D D b [] (Nat.zero_add D) rfl⟩
    intro m legal b d yes
    cases m with
    | none => exact witness_sealed_blind
    | some n =>
      have no := inspect_live D n n b [] (bound n legal) (Nat.zero_add n) rfl
      exact Bool.noConfusion (answer_unique _ _ _ _ _ yes no)

/-! ## 7.4 Separating `Know`, `Accomplish`, and `Justifiably Certify` -/

inductive TriadAct where
  | readLeft
  | readRight
  | setTarget (u v : Bool)

def triadSys : ReplySystem BitPair TriadAct (Option Bool) where
  reply := fun x a => match a with
    | .readLeft => some x.1
    | .readRight => some x.2
    | .setTarget _ _ => none
  step := fun x a => match a with
    | .readLeft => (x.1, false)
    | .readRight => (false, x.2)
    | .setTarget u v => (u, v)

def driveState {X A O : Type} {m : Nat} (S : ReplySystem X A O) :
    {t : Nat} → Schedule A O m t → Fin m → X → X
  | _, .nil, _, x => x
  | _, .cons now later, z, x =>
    match now z with
    | none => driveState S later z x
    | some (a, upd) => driveState S later (upd (S.reply x a)) (S.step x a)

def steerTo (u v : Bool) : Schedule TriadAct (Option Bool) 1 1 :=
  .cons (fun _ => some (.setTarget u v, fun _ => 0)) .nil

theorem accomplish_target_without_knowing_prestate (u v : Bool) :
    (∀ x : BitPair, driveState triadSys (steerTo u v) 0 x = (u, v)) ∧
    (∀ (d : Nat) (s : ReplyTree TriadAct (Option Bool) Bool d),
      ¬ ∀ x : BitPair, evalTree triadSys s x = pairXor x) := by
  refine ⟨fun ⟨_, _⟩ => rfl, ?_⟩
  intro _ s hGood
  cases s with
  | done _ =>
    have h00 := hGood (false, false)
    have h01 := hGood (false, true)
    simp only [evalTree] at h00 h01
    rw [h00] at h01
    exact absurd h01 (by decide)
  | ask a _ =>
    cases a with
    | readLeft =>
      have h00 := hGood (false, false)
      have h01 := hGood (false, true)
      simp only [evalTree, triadSys] at h00 h01
      rw [h00] at h01
      exact absurd h01 (by decide)
    | readRight =>
      have h00 := hGood (false, false)
      have h10 := hGood (true, false)
      simp only [evalTree, triadSys] at h00 h10
      rw [h00] at h10
      exact absurd h10 (by decide)
    | setTarget _ _ =>
      have h00 := hGood (false, false)
      have h01 := hGood (false, true)
      simp only [evalTree, triadSys] at h00 h01
      rw [h00] at h01
      exact absurd h01 (by decide)

def VerifierSound {Msg : Type} (verify : Bool → Msg → Bool) : Prop :=
  ∀ (w : BitPair) (m : Msg), verify w.1 m = true → w.2 = true

def VerifierComplete {Msg : Type} (verify : Bool → Msg → Bool) (send : BitPair → Msg) : Prop :=
  ∀ w : BitPair, w.2 = true → verify w.1 (send w) = true

theorem know_without_certify_gap (Msg : Type) (verify : Bool → Msg → Bool)
    (send : BitPair → Msg) :
    ¬ (VerifierSound verify ∧ VerifierComplete verify send) := by
  rintro ⟨hSound, hComp⟩
  have hYes : verify false (send (false, true)) = true := hComp (false, true) rfl
  exact absurd (hSound (false, false) (send (false, true)) hYes) (by decide)

def anchoredCheck (w : BitPair) (claimed : Bool) : Bool := claimed == w.2

theorem certify_succeeds_with_anchored_witness :
    (∀ w : BitPair, w.2 = true → anchoredCheck w (Prod.snd w) = true) ∧
    (∀ (w : BitPair) (m : Bool), anchoredCheck w m = true → w.2 = true → m = true) := by
  refine ⟨fun ⟨_, b⟩ hb => by subst hb; rfl, ?_⟩
  intro ⟨_, b⟩ m hChk hb
  subst hb
  cases m <;> simp [anchoredCheck] at hChk ⊢

def postCoupledBit (_ : Bool) (c : Bool) : Bool := !c
def postInertBit (x : Bool) (_ : Bool) : Bool := x

theorem action_coupled_self_certification_blocked (x : Bool) :
    ¬ ∃ c : Bool, (c = true ↔ postCoupledBit x c = true) := by
  rintro ⟨c, hc⟩
  cases c with
  | false => exact Bool.noConfusion (hc.mpr rfl)
  | true => exact Bool.noConfusion (hc.mp rfl)

theorem inert_self_certification_succeeds (x : Bool) :
    ∃ c : Bool, (c = true ↔ postInertBit x c = true) :=
  ⟨x, Iff.rfl⟩
end Ch07

namespace Ch08
/-!
# Chapter 8 — Direct Typed Interface into the Witnessed Difference Programme (`06_wdp`)

Core Lean 4 (`Init` only, zero `sorry`, zero custom `axiom` declarations,
zero `Classical.choice`) recomposition of:
1. `WD2` finite Moore-machine horizon equivalence (`related_refl`, `related_symm`,
   `related_trans`, `related_mono`, `word_kernel_agreement`, `factored_report_preserves_related`,
   `unfactored_report_splits_r0`);
2. `WDP-CH14` / `WDP-CH15` five-field `AuthorityPacket`, single-presentation collapse
   (`same_presentation_same_output`), and the four-step authority refusal chain;
3. `GEN-WDP-73` bounded arena count `1 + 15 + 495 + 4 * C(22, 4) = 29771`;
4. `TFQ-0581` `Int` affine classifier (`classifyThickenedAffine`) and exact linear
   covering inequality `L ≤ N * (2 * eps)` (preserving the open ceiling boundary);
5. `TFQ-0570` constant-true Boolean jurisdiction split, `TFQ-0566` irreflexive cut
   equivalence, `TFQ-0555` four antisymmetry theorems, and the explicit open-frontier export.
-/


private theorem ite_of_true {α : Sort _} {P : Prop} [d : Decidable P] {a b : α} (h : P) :
    @ite α P d a b = a := by
  cases d with
  | isTrue _ => rfl
  | isFalse hn => exact False.elim (hn h)

private theorem ite_of_false {α : Sort _} {P : Prop} [d : Decidable P] {a b : α} (h : ¬ P) :
    @ite α P d a b = b := by
  cases d with
  | isTrue hp => exact False.elim (h hp)
  | isFalse _ => rfl

/-! ## 8.1 `WD2` Finite Moore-Machine Horizon Relations -/

structure MooreMachine (S A O : Type) where
  obs  : S → O
  step : S → A → S

def wordEval {S A O : Type} (M : MooreMachine S A O) : List A → S → S
  | [], s => s
  | a :: rest, s => wordEval M rest (M.step s a)

def Related {S A O : Type} (M : MooreMachine S A O) (n : Nat) (x y : S) : Prop :=
  ∀ w : List A, w.length ≤ n → M.obs (wordEval M w x) = M.obs (wordEval M w y)

theorem related_refl {S A O : Type} (M : MooreMachine S A O) (n : Nat) (x : S) :
    Related M n x x := fun _ _ => rfl

theorem related_symm {S A O : Type} {M : MooreMachine S A O} {n : Nat} {x y : S}
    (h : Related M n x y) : Related M n y x := fun w hw => (h w hw).symm

theorem related_trans {S A O : Type} {M : MooreMachine S A O} {n : Nat} {x y z : S}
    (hxy : Related M n x y) (hyz : Related M n y z) : Related M n x z :=
  fun w hw => (hxy w hw).trans (hyz w hw)

theorem related_mono {S A O : Type} {M : MooreMachine S A O} {m n : Nat} {x y : S}
    (hmn : m ≤ n) (h : Related M n x y) : Related M m x y :=
  fun w hw => h w (Nat.le_trans hw hmn)

theorem word_kernel_agreement {S A O : Type} (M : MooreMachine S A O) (n : Nat) (x y : S) :
    Related M n x y ↔
      ∀ w : List A, w.length ≤ n → M.obs (wordEval M w x) = M.obs (wordEval M w y) :=
  Iff.rfl

theorem factored_report_preserves_related {S A O V : Type}
    (M : MooreMachine S A O) (g : O → V) (n : Nat) (x y : S)
    (h : Related M n x y) :
    ∀ w : List A, w.length ≤ n → g (M.obs (wordEval M w x)) = g (M.obs (wordEval M w y)) :=
  fun w hw => congrArg g (h w hw)

theorem unfactored_report_splits_r0 :
    let M : MooreMachine Bool Unit Bool := { obs := fun _ => false, step := fun s _ => s }
    Related M 0 false true ∧ (id false ≠ id true) :=
  ⟨fun w hw => by
     cases w with
     | nil => rfl
     | cons _ _ => exact False.elim (Nat.not_lt_zero _ (Nat.lt_of_lt_of_le (Nat.zero_lt_succ _) hw)),
   Bool.noConfusion⟩

/-! ## 8.2 `WDP-CH14` / `WDP-CH15` Authority Five-Tuple & Refusal Chain -/

/-- Five-field institutional authority packet `(R, J, Perm, Proc, Appeal)`,
    explicitly distinct from Chapter 2's `(D, F, I, U, Q)` regime tuple. -/
structure AuthorityPacket where
  receipt      : Bool
  jurisdiction : Nat
  perm         : Bool
  proc         : Bool
  appeal       : Bool
  deriving DecidableEq

theorem same_presentation_same_output {X P Y : Type} (q : X → P) (out : P → Y)
    {x y : X} (hq : q x = q y) : out (q x) = out (q y) :=
  congrArg out hq

theorem four_step_authority_refusal_chain :
    let pWitnessOnly : AuthorityPacket := { receipt := true, jurisdiction := 0, perm := false, proc := false, appeal := false }
    let pAccepted    : AuthorityPacket := { receipt := true, jurisdiction := 1, perm := false, proc := true,  appeal := false }
    let pPermitted   : AuthorityPacket := { receipt := true, jurisdiction := 1, perm := true,  proc := true,  appeal := false }
    let pStood       : AuthorityPacket := { receipt := true, jurisdiction := 1, perm := true,  proc := true,  appeal := true }
    (pWitnessOnly.receipt = true ∧ pWitnessOnly.proc = false) ∧
    (pAccepted.proc = true ∧ pAccepted.perm = false) ∧
    (pPermitted.perm = true ∧ pPermitted.appeal = false) ∧
    (pStood.appeal = true) := by
  decide

/-! ## 8.3 `GEN-WDP-73` Bounded Arena Count (`29,771`) -/

def chooseNat : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => chooseNat n k + chooseNat n (k + 1)

theorem gen_wdp_73_arena_count :
    1 + 15 + 495 + 4 * chooseNat 22 4 = 29771 := by
  decide

/-! ## 8.4 `TFQ-0581` `Int` Affine Classifier & Linear Covering Bound (No Ceiling) -/

inductive AffineVerdict where
  | decide0
  | decide1
  | abstainNoRule
  deriving DecidableEq, Repr

def classifyThickenedAffine (c0 c1 eps y : Int) : AffineVerdict :=
  if y ≤ c0 + eps ∧ y < c1 - eps then .decide0
  else if c1 - eps ≤ y ∧ c0 + eps < y then .decide1
  else .abstainNoRule

theorem thickened_affine_decide0_sound {c0 c1 eps y : Int}
    (hSep : c0 + 2 * eps < c1) (hy : y ≤ c0 + eps) :
    classifyThickenedAffine c0 c1 eps y = .decide0 := by
  have hLt : y < c1 - eps := by omega
  unfold classifyThickenedAffine
  exact ite_of_true ⟨hy, hLt⟩

theorem thickened_affine_decide1_sound {c0 c1 eps y : Int}
    (hSep : c0 + 2 * eps < c1) (hy : c1 - eps ≤ y) :
    classifyThickenedAffine c0 c1 eps y = .decide1 := by
  have hGt : c0 + eps < y := by omega
  have hNot0 : ¬ (y ≤ c0 + eps ∧ y < c1 - eps) := by omega
  unfold classifyThickenedAffine
  rw [ite_of_false hNot0]
  exact ite_of_true ⟨hy, hGt⟩

theorem thickened_affine_boundary_abstains {c0 c1 eps y : Int}
    (hLo : c1 - eps ≤ y) (hHi : y ≤ c0 + eps) :
    classifyThickenedAffine c0 c1 eps y = .abstainNoRule := by
  have hNot0 : ¬ (y ≤ c0 + eps ∧ y < c1 - eps) := by omega
  have hNot1 : ¬ (c1 - eps ≤ y ∧ c0 + eps < y) := by omega
  unfold classifyThickenedAffine
  rw [ite_of_false hNot0, ite_of_false hNot1]

theorem thickened_affine_far_exterior_decided :
    classifyThickenedAffine 0 10 2 (-100) = .decide0 ∧
    classifyThickenedAffine 0 10 2 100 = .decide1 := by
  decide

theorem thickened_affine_dyadic_covering_bound (N : Nat) (cellWidth eps L : Int)
    (hwidth : cellWidth ≤ 2 * eps) (hcover : L ≤ (N : Int) * cellWidth)
    (hN : 0 ≤ (N : Int)) :
    L ≤ (N : Int) * (2 * eps) := by
  have hMul : (N : Int) * cellWidth ≤ (N : Int) * (2 * eps) :=
    Int.mul_le_mul_of_nonneg_left hwidth hN
  exact Int.le_trans hcover hMul

/-! ## 8.5 `TFQ-0570` Boolean Firewall, `TFQ-0566` Cut Equivalence & `TFQ-0555` Antisymmetry -/

structure ReceiptStandingModel where
  jurisdiction  : Nat
  appealAllowed : Bool
  verifyReceipt : Bool → Bool

def modelWithStanding : ReceiptStandingModel :=
  { jurisdiction := 1, appealAllowed := true, verifyReceipt := fun _ => true }

def modelWithoutStanding : ReceiptStandingModel :=
  { jurisdiction := 0, appealAllowed := false, verifyReceipt := fun _ => true }

theorem receipt_verification_independent_of_jurisdiction :
    (∀ digest : Bool,
      modelWithStanding.verifyReceipt digest = modelWithoutStanding.verifyReceipt digest) ∧
    modelWithStanding.jurisdiction ≠ modelWithoutStanding.jurisdiction ∧
    modelWithStanding.appealAllowed ≠ modelWithoutStanding.appealAllowed := by
  decide

theorem irrefl_cut_iff_observer_separates {X : Type} [DecidableEq X] (x y : X) :
    x ≠ y ↔ ∃ obs : X → Bool, obs x ≠ obs y := by
  constructor
  · intro hne
    refine ⟨fun z => z == x, ?_⟩
    have hx : (x == x) = true := beq_self_eq_true x
    have hy : (y == x) = false := beq_false_of_ne hne.symm
    dsimp only
    rw [hx, hy]
    exact Bool.noConfusion
  · rintro ⟨obs, hobs⟩ heq
    apply hobs
    rw [heq]

def antisymExcess (e : Fin 3 → Fin 3 → Int) (x y : Fin 3) : Int :=
  e x y - e y x

theorem antisym_excess_loop_zero (e : Fin 3 → Fin 3 → Int) (x : Fin 3) :
    antisymExcess e x x = 0 := by
  unfold antisymExcess
  omega

theorem antisym_excess_skew (e : Fin 3 → Fin 3 → Int) (x y : Fin 3) :
    antisymExcess e x y + antisymExcess e y x = 0 := by
  unfold antisymExcess
  omega

theorem antisym_excess_raising_is_coboundary (e : Fin 3 → Fin 3 → Int) (g : Fin 3 → Int)
    (x y : Fin 3) :
    antisymExcess (fun u v => e u v + (g u - g v)) x y =
      antisymExcess e x y + 2 * (g x - g y) := by
  unfold antisymExcess
  dsimp only
  omega

theorem carrier_identification_breaks_same23_loop :
    let e : Fin 3 → Fin 3 → Int := fun _ _ => 0
    let eIdent : Fin 3 → Fin 3 → Int := fun u v =>
      if u == 0 && v == 1 then 1 else e u v
    antisymExcess eIdent 0 1 + antisymExcess eIdent 1 2 + antisymExcess eIdent 2 0 ≠ 0 := by
  decide

/-! ## 8.6 Explicit Open-Frontier Register Export (`GEN-WDP-O01..O05`, `OWE-*`) -/

inductive FrontierStatus where
  | openObligation
  deriving DecidableEq, Repr

inductive FrontierId where
  | owe05
  | glyphSpellingBridge
  | seeds15Partial
  | genWdpO01
  | genWdpO02
  | genWdpO03
  | genWdpO04
  | genWdpO05
  | owe06Window
  | owe4264
  | tfq0330
  | owe350
  | r7Img10
  deriving DecidableEq, Repr

def frontierStatusOf : FrontierId → FrontierStatus
  | _ => .openObligation

theorem all_frontier_items_remain_open (fid : FrontierId) :
    frontierStatusOf fid = .openObligation := rfl
end Ch08

end Aleph.Models.Genesis
