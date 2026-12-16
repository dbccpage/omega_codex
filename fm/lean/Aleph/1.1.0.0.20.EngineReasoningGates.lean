import Reasoning.ClaimTerms
import Aleph.«1.2.0.0.13.ObservationIdentity»
import Aleph.«1.2.0.0.41.ReportDescent»
import Probability.WalkHolonomy
import Reasoning.ReportClosure
import WitnessedDifference.RecordDetermination

/-!
Absorbed from `fm/lean/AnomalonCosmos/WitnessedDifference/EngineReasoningGates.lean` at `4d1e6e58264779eabeadda9fa27fa1a9e8c8d2f4`.
Declarations keep their statements. Imports of retired modules name the current owner.
-/


/-!
# EngineReasoningGates: Executable Finite Reasoning Gates and Adversarial Refusal Soundness (DER-14800)

Layer: operational specification of finite checks with bidirectional soundness and completeness
bridges to the proposition-level specifications of `DER-13000..13004` and `DER-160`. No agent
mental state, physical clock reading, or statistical independence claim is made.

Content (`R4`, Stage 8 Problem 1):
1. **Typed Verdict and Refusal Receipt Algebra (`GateVerdict`, `GateRefusalReceipt`):**
   Every gate returns either a structured witness certificate (`GateVerdict.accepted`) or a
   deterministic refusal receipt (`GateVerdict.refused`) naming the gate kind, refusal code,
   claim identifier, declared `holdsOn` terms, checker identifier, deterministic receipt tag,
   and explicit finite counter-witness.
2. **Gate 1 — Report Descent (`evalDescentGate`, bridging `DER-13002` `ReportDescent.Descends`):**
   Decides `ReportDescent.Descends q a` over `Fin n` and `Fin m`, returning either an explicit
   factor table `Fin m → Int` or an explicit fibre-collision pair `(x, y)` with
   `q x = q y ∧ a x ≠ a y` (`evalDescentGate_sound`, `evalDescentGate_complete`,
   `evalDescentGate_iff_descends`), plus finite censuses over `Fin 3 → Fin 2` (`28 / 64`) and
   `Fin 4 → Fin 2` (`60 / 256`).
3. **Gate 2 — Report Closure (`evalClosureGate`, bridging `DER-13004` `ReportClosure.Recoverable`):**
   Decides `Closes F a` (`ReportClosure.Recoverable F a`) for a finite report family
   `F : Fin k → Fin n → Fin r`, returning either the joint factor table `(Fin k → Fin r) → Int`
   or an explicit `ResiduePair F a` (`evalClosureGate_sound`, `evalClosureGate_complete`,
   `evalClosureGate_iff_closes`), checked on the `copy_protocol` three-state reunion fixture
   (each individual slot report refused with explicit residue; joint two-slot family accepted)
   and the `512`-system two-report census on `Fin 3 → Fin 2` (`344` accepted, `168` refused).
4. **Gate 3 — Walk Holonomy (`evalHolonomyGate`, bridging `DER-13003` `WalkHolonomy.Exact` / `ClosedZero`):**
   Decides zero closed-walk holonomy and potential existence on rooted finite comparison graphs
   `WalkHolonomy.Graph n m`, returning either an explicit place potential `φ : Fin n → Int` or
   a refusal receipt carrying a chord link and nonzero rooted loop tally (`evalHolonomyGate_sound`,
   `evalHolonomyGate_complete`, `evalHolonomyGate_iff_exact`, `evalHolonomyGate_iff_closedZero`),
   checked on the `DER-13003` reunion scream witness (`38 ≠ 0` refused; balanced `+40 / -40`
   accepted) and the `19 / 125` triangle and `5 / 25` parallel-link censuses.
5. **Gate 4 — Record-Relative Determination, Claim-Receipt Binding, and Custody (`evalDeterminationCustodyGate`):**
   Combines `DER-160` pointwise record-fiber determination (`RecordDetermination.Determined`,
   with factivity and positive introspection on acceptance, and explicit fiber counter-witness
   on refusal), `DER-13000` `ClaimTerms.nodeOk` + digest/context binding, `DER-13001`
   `ObservationIdentity` unbroken relay custody and distinct-origin `witnessCount`, and
   cross-checker separation (`evalWolandCrossGate`).
6. **Five Adversarial Attack Classes (`SameObservationCountedTwice`, `ChangedClaimAfterReceipt`,
   `MissingCheckerReceipt`, `TransplantedCheckerEvidence`, `InterruptedRelayCustody`):**
   Establishes across every member of all five parameterized attack classes that the gate
   emits `GateVerdict.refused` with a typed receipt (`adversarial_same_obs_refused`,
   `adversarial_changed_claim_refused`, `adversarial_missing_receipt_refused`,
   `adversarial_transplanted_evidence_refused`, `adversarial_interrupted_custody_refused`,
   `adversarial_all_classes_refused`, `adversarial_suite_zero_false_passes`).

Terms used: `S0_lean_core_host`.
-/

set_option autoImplicit false

namespace WitnessedDifference.EngineReasoningGates

open OmegaCodex.Reasoning
open OmegaCodex.Reasoning.WalkHolonomy
open OmegaCodex.Reasoning.WalkHolonomy.Walk
open WitnessedDifference.RecordDetermination

/-! ## 1. Finite Search Combinators and Gate Verdict Algebra -/

/-- Canonical enumeration `0, 1, ..., n - 1` of `Fin n`. -/
def finList : (n : Nat) → List (Fin n)
  | 0 => []
  | n + 1 => ⟨0, Nat.zero_lt_succ n⟩ :: (finList n).map Fin.succ

theorem mem_finList : ∀ {n : Nat} (x : Fin n), x ∈ finList n
  | 0, x => absurd x.isLt (Nat.not_lt_zero _)
  | _ + 1, ⟨0, _⟩ => List.Mem.head _
  | _ + 1, ⟨k + 1, hk⟩ =>
      List.Mem.tail _ (List.mem_map.mpr ⟨⟨k, Nat.lt_of_succ_lt_succ hk⟩, mem_finList _, rfl⟩)

/-- Cartesian product of two lists. -/
def listPairs {α β : Type} (xs : List α) (ys : List β) : List (α × β) :=
  xs.foldr (fun x acc => ys.map (fun y => (x, y)) ++ acc) []

theorem mem_listPairs {α β : Type} : ∀ (xs : List α) (ys : List β) {x : α} {y : β},
    x ∈ xs → y ∈ ys → (x, y) ∈ listPairs xs ys
  | [], _, _, _, hx, _ => by cases hx
  | z :: zs, ys, _, y, hx, hy => by
      simp only [listPairs, List.foldr_cons, List.mem_append]
      cases hx with
      | head => exact Or.inl (List.mem_map.mpr ⟨y, hy, rfl⟩)
      | tail _ hzs => exact Or.inr (mem_listPairs zs ys hzs hy)

/-- Cartesian square of `Fin n`. -/
def finPairs (n : Nat) : List (Fin n × Fin n) :=
  listPairs (finList n) (finList n)

theorem mem_finPairs {n : Nat} (x y : Fin n) : (x, y) ∈ finPairs n :=
  mem_listPairs (finList n) (finList n) (mem_finList x) (mem_finList y)

/-- First element of a list satisfying a Boolean test. -/
def firstWhere {α : Type} (p : α → Bool) : List α → Option α
  | [] => none
  | x :: xs => if p x then some x else firstWhere p xs

theorem firstWhere_some {α : Type} {p : α → Bool} {xs : List α} {x : α}
    (h : firstWhere p xs = some x) : x ∈ xs ∧ p x = true := by
  induction xs with
  | nil => cases h
  | cons y ys ih =>
      unfold firstWhere at h
      by_cases hp : p y = true
      · rw [if_pos hp] at h
        cases h
        exact ⟨List.Mem.head _, hp⟩
      · rw [if_neg hp] at h
        obtain ⟨hm, hpx⟩ := ih h
        exact ⟨List.Mem.tail _ hm, hpx⟩

theorem firstWhere_none {α : Type} {p : α → Bool} {xs : List α}
    (h : firstWhere p xs = none) : ∀ x ∈ xs, p x = false := by
  induction xs with
  | nil => intro x hx; cases hx
  | cons y ys ih =>
      unfold firstWhere at h
      by_cases hp : p y = true
      · rw [if_pos hp] at h; cases h
      · rw [if_neg hp] at h
        intro x hx
        cases hx with
        | head => exact Bool.eq_false_iff.mpr hp
        | tail _ hxs => exact ih h x hxs

/-- Identifier of the four Stage 8 engine gates. -/
inductive GateKind where
  | descent
  | closure
  | holonomy
  | determinationCustody
  deriving DecidableEq, Repr

/-- Structured refusal reason emitted by the four gates and cross-checker check. -/
inductive RefusalCode where
  | fibreCollision
  | closureResidue
  | nonzeroWalkTally
  | fiberCounterexample
  | emptyTerms
  | missingReceipt
  | bookTermsInvalid
  | transplantedContext
  | claimDigestMismatch
  | unboundObservation
  | emptyLineageRelay
  | brokenCustodyLink
  | insufficientWitnesses
  | sharedCheckerId
  deriving DecidableEq, Repr

/-- Deterministic integer tag mixing claim, checker, gate code, and terms list. -/
def computeRefusalTag (gateIdx codeIdx claimId checkerId : Nat) (holdsOn : List Nat) : Nat :=
  let base := (((gateIdx + 1) * 131 + (codeIdx + 1)) * 131 + claimId) * 131 + checkerId
  holdsOn.foldl (fun acc t => acc * 131 + t + 1) base

def GateKind.codeNat : GateKind → Nat
  | .descent => 1
  | .closure => 2
  | .holonomy => 3
  | .determinationCustody => 4

def RefusalCode.codeNat : RefusalCode → Nat
  | .fibreCollision => 1
  | .closureResidue => 2
  | .nonzeroWalkTally => 3
  | .fiberCounterexample => 4
  | .emptyTerms => 5
  | .missingReceipt => 6
  | .bookTermsInvalid => 7
  | .transplantedContext => 8
  | .claimDigestMismatch => 9
  | .unboundObservation => 10
  | .emptyLineageRelay => 11
  | .brokenCustodyLink => 12
  | .insufficientWitnesses => 13
  | .sharedCheckerId => 14

/-- Typed refusal receipt carrying claim metadata, deterministic receipt tag, and counter-witness. -/
structure GateRefusalReceipt (W : Type) where
  gate : GateKind
  code : RefusalCode
  claimId : Nat
  holdsOn : List Nat
  checkerId : Nat
  receiptTag : Nat
  witness : W
  deriving DecidableEq, Repr

/-- Build a canonical `GateRefusalReceipt` with deterministic `receiptTag`. -/
def mkRefusalReceipt {W : Type} (gate : GateKind) (code : RefusalCode)
    (claimId checkerId : Nat) (holdsOn : List Nat) (witness : W) : GateRefusalReceipt W :=
  { gate := gate
    code := code
    claimId := claimId
    holdsOn := holdsOn
    checkerId := checkerId
    receiptTag := computeRefusalTag gate.codeNat code.codeNat claimId checkerId holdsOn
    witness := witness }

/-- Whether a `GateRefusalReceipt` carries its canonical deterministic `receiptTag`. -/
def refusalReceiptTagValid {W : Type} (r : GateRefusalReceipt W) : Bool :=
  r.receiptTag == computeRefusalTag r.gate.codeNat r.code.codeNat r.claimId r.checkerId r.holdsOn

theorem mkRefusalReceipt_tagValid {W : Type} (gate : GateKind) (code : RefusalCode)
    (claimId checkerId : Nat) (holdsOn : List Nat) (witness : W) :
    refusalReceiptTagValid (mkRefusalReceipt gate code claimId checkerId holdsOn witness) = true := by
  unfold refusalReceiptTagValid mkRefusalReceipt
  exact beq_iff_eq.mpr rfl

/-- Typed gate outcome: either a verified certificate or a structured refusal receipt. -/
inductive GateVerdict (Cert : Type) (Refusal : Type) where
  | accepted (cert : Cert)
  | refused (refusal : Refusal)
  deriving DecidableEq, Repr

def GateVerdict.isAccepted {Cert Refusal : Type} : GateVerdict Cert Refusal → Bool
  | .accepted _ => true
  | .refused _ => false

def GateVerdict.isRefused {Cert Refusal : Type} : GateVerdict Cert Refusal → Bool
  | .accepted _ => false
  | .refused _ => true

def GateVerdict.refusal? {Cert Refusal : Type} : GateVerdict Cert Refusal → Option Refusal
  | .accepted _ => none
  | .refused r => some r

theorem verdict_refusalOpt_eq_some_iff {Cert Refusal : Type}
    (v : GateVerdict Cert Refusal) (r : Refusal) :
    v.refusal? = some r ↔ v = .refused r := by
  cases v <;> simp [GateVerdict.refusal?]

theorem verdict_isRefused_eq_not_isAccepted {Cert Refusal : Type}
    (v : GateVerdict Cert Refusal) : v.isRefused = !v.isAccepted := by
  cases v <;> rfl

/-! ## 2. Gate 1: Report Descent (`DER-13002`) -/

/-- Explicit factor certificate on finite report alphabet `Fin m`. -/
structure DescentCert (m : Nat) where
  factor : Fin m → Int

/-- Explicit fibre-collision witness when a readout varies within one report fibre. -/
structure DescentCollision (n m : Nat) where
  left : Fin n
  right : Fin n
  sharedReport : Fin m
  leftReadout : Int
  rightReadout : Int
  deriving DecidableEq, Repr

/-- Deterministic search for the first fibre collision `(x, y)` with `q x = q y ∧ a x ≠ a y`. -/
def findFibreCollision {n m : Nat} (q : Fin n → Fin m) (a : Fin n → Int) :
    Option (Fin n × Fin n) :=
  firstWhere (fun xy => decide (q xy.1 = q xy.2) && decide (a xy.1 ≠ a xy.2)) (finPairs n)

theorem findFibreCollision_some {n m : Nat} {q : Fin n → Fin m} {a : Fin n → Int}
    {x y : Fin n} (h : findFibreCollision q a = some (x, y)) :
    q x = q y ∧ a x ≠ a y := by
  obtain ⟨_, hp⟩ := firstWhere_some h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hp
  exact hp

theorem findFibreCollision_none {n m : Nat} {q : Fin n → Fin m} {a : Fin n → Int}
    (h : findFibreCollision q a = none) : ReportDescent.FibreConstant q a := by
  intro x y hq
  have hfalse := firstWhere_none h (x, y) (mem_finPairs x y)
  by_cases ha : a x = a y
  · exact ha
  · have htrue : (decide (q x = q y) && decide (a x ≠ a y)) = true := by
      simp [hq, ha]
    rw [htrue] at hfalse
    cases hfalse

/-- Gate 1: executable report-descent check returning either a factor map or a collision receipt. -/
def evalDescentGate {n m : Nat} (claimId checkerId : Nat) (holdsOn : List Nat)
    (q : Fin n → Fin m) (a : Fin n → Int) :
    GateVerdict (DescentCert m) (GateRefusalReceipt (DescentCollision n m)) :=
  match findFibreCollision q a with
  | none => .accepted ⟨fun ρ => ReportDescent.findVal q a ρ n⟩
  | some (x, y) =>
      .refused (mkRefusalReceipt .descent .fibreCollision claimId checkerId holdsOn
        ⟨x, y, q x, a x, a y⟩)

theorem evalDescentGate_sound {n m : Nat} {claimId checkerId : Nat} {holdsOn : List Nat}
    {q : Fin n → Fin m} {a : Fin n → Int} {cert : DescentCert m}
    (h : evalDescentGate claimId checkerId holdsOn q a = .accepted cert) :
    (∀ x : Fin n, a x = cert.factor (q x)) ∧ ReportDescent.Descends q a := by
  unfold evalDescentGate at h
  cases hfc : findFibreCollision q a with
  | some xy => rw [hfc] at h; cases h
  | none =>
      rw [hfc] at h
      cases h
      have hc : ReportDescent.FibreConstant q a := findFibreCollision_none hfc
      have hfac : ∀ x : Fin n, a x = ReportDescent.findVal q a (q x) n :=
        fun x => (ReportDescent.findVal_spec q a hc x n x.isLt).symm
      exact ⟨hfac, ⟨fun ρ => ReportDescent.findVal q a ρ n, hfac⟩⟩

theorem evalDescentGate_complete {n m : Nat} {claimId checkerId : Nat} {holdsOn : List Nat}
    {q : Fin n → Fin m} {a : Fin n → Int}
    {ref : GateRefusalReceipt (DescentCollision n m)}
    (h : evalDescentGate claimId checkerId holdsOn q a = .refused ref) :
    ref.code = .fibreCollision ∧
    refusalReceiptTagValid ref = true ∧
    q ref.witness.left = q ref.witness.right ∧
    a ref.witness.left ≠ a ref.witness.right ∧
    ¬ ReportDescent.Descends q a := by
  unfold evalDescentGate at h
  cases hfc : findFibreCollision q a with
  | none => rw [hfc] at h; cases h
  | some xy =>
      rcases xy with ⟨x, y⟩
      rw [hfc] at h
      cases h
      obtain ⟨hq, ha⟩ := findFibreCollision_some hfc
      refine ⟨rfl, mkRefusalReceipt_tagValid _ _ _ _ _ _, hq, ha, ?_⟩
      intro hd
      exact ha (ReportDescent.fibre_constant_of_descends q a hd x y hq)

theorem evalDescentGate_iff_descends {n m : Nat} (claimId checkerId : Nat) (holdsOn : List Nat)
    (q : Fin n → Fin m) (a : Fin n → Int) :
    (evalDescentGate claimId checkerId holdsOn q a).isAccepted = true ↔
      ReportDescent.Descends q a := by
  cases hv : evalDescentGate claimId checkerId holdsOn q a with
  | accepted cert =>
      simp only [GateVerdict.isAccepted, true_iff]
      exact (evalDescentGate_sound hv).2
  | refused ref =>
      simp only [GateVerdict.isAccepted, Bool.false_eq_true, false_iff]
      exact (evalDescentGate_complete hv).2.2.2.2

/-- Reunion descent fixtures: separation readout accepted; people comparison refused at `(0, 2)`. -/
theorem descentGate_reunion_fixtures :
    (evalDescentGate 1 10 [100] ReportDescent.reunionReport ReportDescent.separationReadout).isAccepted = true ∧
    (evalDescentGate 2 10 [100] ReportDescent.reunionReport ReportDescent.peopleReadout).refusal? =
      some (mkRefusalReceipt .descent .fibreCollision 2 10 [100]
        ⟨⟨0, by decide⟩, ⟨2, by decide⟩, ⟨0, by decide⟩, 0, 1⟩) := by
  decide

/-- Decode a bitmask `mask < 2^n` as a binary map `Fin n → Fin 2`. -/
def bitMapFin2 (n mask : Nat) (x : Fin n) : Fin 2 :=
  if (mask / (2 ^ x.val)) % 2 == 1 then ⟨1, by decide⟩ else ⟨0, by decide⟩

/-- Decode a bitmask `mask < 2^n` as a binary readout `Fin n → Int` in `{0, 1}`. -/
def bitReadoutInt (n mask : Nat) (x : Fin n) : Int :=
  if (mask / (2 ^ x.val)) % 2 == 1 then 1 else 0

/-- Count of accepted `(report, readout)` pairs among all `2^n × 2^n` binary tables on `Fin n`. -/
def countAcceptedDescentBinary (n : Nat) : Nat :=
  let masks := List.range (2 ^ n)
  masks.foldl (fun acc qm =>
    acc + (masks.filter (fun am =>
      (evalDescentGate 1 1 [100] (bitMapFin2 n qm) (bitReadoutInt n am)).isAccepted)).length) 0

/-- Exhaustive binary descent censuses: `28 / 64` on `Fin 3` and `60 / 256` on `Fin 4`. -/
theorem descentGate_binary_censuses :
    countAcceptedDescentBinary 3 = 28 ∧
    countAcceptedDescentBinary 4 = 60 := by
  decide

/-! ## 3. Gate 2: Report Closure (`DER-13004`) -/

/-- Alias matching the Stage 8 closure predicate (`ReportClosure.Recoverable`). -/
abbrev Closes {n k r : Nat} (F : Fin k → Fin n → Fin r) (a : Fin n → Int) : Prop :=
  ReportClosure.Recoverable F a

/-- Proposition-level residue pair witnessing failure of closure for family `F` and readout `a`. -/
structure ResiduePair {n k r : Nat} (F : Fin k → Fin n → Fin r) (a : Fin n → Int) where
  left : Fin n
  right : Fin n
  same : ReportClosure.Same F left right
  diff : a left ≠ a right

/-- Explicit joint-factor certificate on `Fin k → Fin r`. -/
structure ClosureCert (k r : Nat) where
  jointFactor : (Fin k → Fin r) → Int

/-- Decidable residue witness stored inside a `GateRefusalReceipt` when closure fails. -/
structure ClosureResidue (n r : Nat) where
  left : Fin n
  right : Fin n
  jointProfile : List (Fin r)
  leftReadout : Int
  rightReadout : Int
  deriving DecidableEq, Repr

/-- Boolean test whether every report in `F` identifies `x` and `y`. -/
def sameAllReportsBool {n k r : Nat} (F : Fin k → Fin n → Fin r) (x y : Fin n) : Bool :=
  (finList k).all (fun j => decide (F j x = F j y))

theorem sameAllReportsBool_iff {n k r : Nat} (F : Fin k → Fin n → Fin r) (x y : Fin n) :
    sameAllReportsBool F x y = true ↔ ReportClosure.Same F x y := by
  unfold sameAllReportsBool ReportClosure.Same
  rw [List.all_eq_true]
  constructor
  · intro h j
    exact of_decide_eq_true (h j (mem_finList j))
  · intro h j _
    exact decide_eq_true (h j)

/-- Deterministic search for the first closure residue pair `(x, y)` on `Fin n`. -/
def findClosureResidue {n k r : Nat} (F : Fin k → Fin n → Fin r) (a : Fin n → Int) :
    Option (Fin n × Fin n) :=
  firstWhere (fun xy => sameAllReportsBool F xy.1 xy.2 && decide (a xy.1 ≠ a xy.2)) (finPairs n)

theorem findClosureResidue_some {n k r : Nat} {F : Fin k → Fin n → Fin r} {a : Fin n → Int}
    {x y : Fin n} (h : findClosureResidue F a = some (x, y)) :
    ReportClosure.Same F x y ∧ a x ≠ a y := by
  obtain ⟨_, hp⟩ := firstWhere_some h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hp
  exact ⟨(sameAllReportsBool_iff F x y).mp hp.1, hp.2⟩

theorem findClosureResidue_none {n k r : Nat} {F : Fin k → Fin n → Fin r} {a : Fin n → Int}
    (h : findClosureResidue F a = none) :
    ∀ x y : Fin n, ReportClosure.Same F x y → a x = a y := by
  intro x y hs
  have hfalse := firstWhere_none h (x, y) (mem_finPairs x y)
  by_cases ha : a x = a y
  · exact ha
  · have hsBool : sameAllReportsBool F x y = true := (sameAllReportsBool_iff F x y).mpr hs
    have htrue : (sameAllReportsBool F x y && decide (a x ≠ a y)) = true := by
      simp [hsBool, ha]
    rw [htrue] at hfalse
    cases hfalse

/-- Gate 2: executable report-closure check over finite report family `F : Fin k → Fin n → Fin r`. -/
def evalClosureGate {n k r : Nat} (claimId checkerId : Nat) (holdsOn : List Nat)
    (F : Fin k → Fin n → Fin r) (a : Fin n → Int) :
    GateVerdict (ClosureCert k r) (GateRefusalReceipt (ClosureResidue n r)) :=
  match findClosureResidue F a with
  | none => .accepted ⟨fun v => ReportClosure.findJoint F a v n⟩
  | some (x, y) =>
      .refused (mkRefusalReceipt .closure .closureResidue claimId checkerId holdsOn
        ⟨x, y, (finList k).map (fun j => F j x), a x, a y⟩)

theorem evalClosureGate_sound {n k r : Nat} {claimId checkerId : Nat} {holdsOn : List Nat}
    {F : Fin k → Fin n → Fin r} {a : Fin n → Int} {cert : ClosureCert k r}
    (h : evalClosureGate claimId checkerId holdsOn F a = .accepted cert) :
    (∀ x : Fin n, a x = cert.jointFactor (fun j => F j x)) ∧ Closes F a := by
  unfold evalClosureGate at h
  cases hfr : findClosureResidue F a with
  | some xy => rw [hfr] at h; cases h
  | none =>
      rw [hfr] at h
      cases h
      have hc := findClosureResidue_none hfr
      have hfac : ∀ x : Fin n, a x = ReportClosure.findJoint F a (fun j => F j x) n :=
        fun x => (ReportClosure.findJoint_spec F a hc x n x.isLt).symm
      exact ⟨hfac, ⟨fun v => ReportClosure.findJoint F a v n, hfac⟩⟩

theorem evalClosureGate_complete {n k r : Nat} {claimId checkerId : Nat} {holdsOn : List Nat}
    {F : Fin k → Fin n → Fin r} {a : Fin n → Int}
    {ref : GateRefusalReceipt (ClosureResidue n r)}
    (h : evalClosureGate claimId checkerId holdsOn F a = .refused ref) :
    ref.code = .closureResidue ∧
    refusalReceiptTagValid ref = true ∧
    Nonempty (ResiduePair F a) ∧
    ReportClosure.Same F ref.witness.left ref.witness.right ∧
    a ref.witness.left ≠ a ref.witness.right ∧
    ¬ Closes F a := by
  unfold evalClosureGate at h
  cases hfr : findClosureResidue F a with
  | none => rw [hfr] at h; cases h
  | some xy =>
      rcases xy with ⟨x, y⟩
      rw [hfr] at h
      cases h
      obtain ⟨hs, hd⟩ := findClosureResidue_some hfr
      refine ⟨rfl, mkRefusalReceipt_tagValid _ _ _ _ _ _, ⟨⟨x, y, hs, hd⟩⟩, hs, hd, ?_⟩
      exact (ReportClosure.residue_iff F a).mpr ⟨x, y, hs, hd⟩

theorem evalClosureGate_iff_closes {n k r : Nat} (claimId checkerId : Nat) (holdsOn : List Nat)
    (F : Fin k → Fin n → Fin r) (a : Fin n → Int) :
    (evalClosureGate claimId checkerId holdsOn F a).isAccepted = true ↔ Closes F a := by
  cases hv : evalClosureGate claimId checkerId holdsOn F a with
  | accepted cert =>
      simp only [GateVerdict.isAccepted, true_iff]
      exact (evalClosureGate_sound hv).2
  | refused ref =>
      simp only [GateVerdict.isAccepted, Bool.false_eq_true, false_iff]
      exact (evalClosureGate_complete hv).2.2.2.2.2

/-- Three-state copy-protocol carrier `{(0,1), (0,2), (1,2)}` indexed by `Fin 3`:
    `r1` reads first tally slot `(0, 0, 1)`, `r2` reads second tally slot `(1, 2, 2)`,
    and `copyRelReadout` reads the relative difference `(1, 2, 1)`. -/
def copySlot1 : Fin 3 → Fin 3
  | ⟨0, _⟩ => ⟨0, by decide⟩
  | ⟨1, _⟩ => ⟨0, by decide⟩
  | ⟨2, _⟩ => ⟨1, by decide⟩

def copySlot2 : Fin 3 → Fin 3
  | ⟨0, _⟩ => ⟨1, by decide⟩
  | ⟨1, _⟩ => ⟨2, by decide⟩
  | ⟨2, _⟩ => ⟨2, by decide⟩

def copyJointFamily : Fin 2 → Fin 3 → Fin 3
  | ⟨0, _⟩ => copySlot1
  | ⟨1, _⟩ => copySlot2

def copyRelReadout : Fin 3 → Int
  | ⟨0, _⟩ => 1
  | ⟨1, _⟩ => 2
  | ⟨2, _⟩ => 1

/-- `copy_protocol` gate verification: `copySlot1` alone refuses with residue `(0, 1)` (`(0,1)` vs
    `(0,2)`, readouts `1 ≠ 2`), `copySlot2` alone refuses with residue `(1, 2)` (`(0,2)` vs `(1,2)`,
    readouts `2 ≠ 1`), and the combined family `[copySlot1, copySlot2]` is accepted; likewise on
    `DER-13004` `arrangement` vs `tallyA` and `ReportClosure.r12`. -/
theorem closureGate_copy_protocol_and_r12_fixtures :
    (evalClosureGate 10 20 [100] (fun _ : Fin 1 => copySlot1) copyRelReadout).refusal? =
      some (mkRefusalReceipt .closure .closureResidue 10 20 [100]
        ⟨⟨0, by decide⟩, ⟨1, by decide⟩, [⟨0, by decide⟩], 1, 2⟩) ∧
    (evalClosureGate 11 20 [100] (fun _ : Fin 1 => copySlot2) copyRelReadout).refusal? =
      some (mkRefusalReceipt .closure .closureResidue 11 20 [100]
        ⟨⟨1, by decide⟩, ⟨2, by decide⟩, [⟨2, by decide⟩], 2, 1⟩) ∧
    (evalClosureGate 12 20 [100] copyJointFamily copyRelReadout).isAccepted = true ∧
    (evalClosureGate 13 20 [100] (fun _ : Fin 1 => ReportClosure.arrangement) ReportClosure.tallyA).isRefused = true ∧
    (evalClosureGate 14 20 [100] ReportClosure.r12 ReportClosure.a3).isAccepted = true := by
  decide

/-- Exhaustive `512`-system two-report binary closure census on `Fin 3 → Fin 2` (`8 × 8 × 8`):
    `344` accepted and `168` refused. -/
def countAcceptedClosureBinary3 : Nat :=
  let masks := List.range 8
  masks.foldl (fun acc m0 =>
    masks.foldl (fun acc2 m1 =>
      acc2 + (masks.filter (fun ma =>
        let F : Fin 2 → Fin 3 → Fin 2 := fun j =>
          if j.val == 0 then bitMapFin2 3 m0 else bitMapFin2 3 m1
        (evalClosureGate 1 1 [100] F (bitReadoutInt 3 ma)).isAccepted)).length) acc) 0

theorem closureGate_binary3_census : countAcceptedClosureBinary3 = 344 := by
  decide

/-! ## 4. Gate 3: Walk Holonomy (`DER-13003`) -/

/-- Potential certificate on a `WalkHolonomy.Graph n m`. -/
structure HolonomyCert (n : Nat) where
  potential : Fin n → Int

/-- Nonzero chord-cycle refusal witness on a rooted `WalkHolonomy.Graph n m`. -/
structure HolonomyWitness (n m : Nat) where
  root : Fin n
  chordLink : Fin m
  srcPlace : Fin n
  tgtPlace : Fin n
  linkTally : Int
  closedWalkTally : Int
  deriving DecidableEq, Repr

/-- Rooted chord loop at `r` traversing `ρ (G.src e)`, forward along `e`, and reverse of `ρ (G.tgt e)`. -/
def chordLoop {n m : Nat} (G : Graph n m) (r : Fin n) (ρ : ∀ v : Fin n, Walk G r v) (e : Fin m) :
    Walk G r r :=
  append (ρ (G.src e)) (fwd e (reverse (ρ (G.tgt e))))

theorem chordLoop_tally {n m : Nat} (G : Graph n m) (r : Fin n) (ρ : ∀ v : Fin n, Walk G r v)
    (e : Fin m) :
    tally (chordLoop G r ρ e) = tally (ρ (G.src e)) + G.w e - tally (ρ (G.tgt e)) := by
  unfold chordLoop
  rw [tally_append]
  simp only [tally, tally_reverse]
  omega

/-- Deterministic search for the first link whose rooted chord loop has nonzero tally. -/
def findNonzeroChord {n m : Nat} (G : Graph n m) (r : Fin n) (ρ : ∀ v : Fin n, Walk G r v) :
    Option (Fin m) :=
  firstWhere
    (fun e => decide (tally (ρ (G.src e)) + G.w e - tally (ρ (G.tgt e)) ≠ 0))
    (finList m)

theorem findNonzeroChord_some {n m : Nat} {G : Graph n m} {r : Fin n}
    {ρ : ∀ v : Fin n, Walk G r v} {e : Fin m}
    (h : findNonzeroChord G r ρ = some e) :
    tally (ρ (G.src e)) + G.w e - tally (ρ (G.tgt e)) ≠ 0 := by
  obtain ⟨_, hp⟩ := firstWhere_some h
  exact of_decide_eq_true hp

theorem findNonzeroChord_none {n m : Nat} {G : Graph n m} {r : Fin n}
    {ρ : ∀ v : Fin n, Walk G r v}
    (h : findNonzeroChord G r ρ = none) :
    ∀ e : Fin m, G.w e = tally (ρ (G.tgt e)) - tally (ρ (G.src e)) := by
  intro e
  have hfalse := firstWhere_none h e (mem_finList e)
  by_cases hne : tally (ρ (G.src e)) + G.w e - tally (ρ (G.tgt e)) = 0
  · omega
  · have htrue : decide (tally (ρ (G.src e)) + G.w e - tally (ρ (G.tgt e)) ≠ 0) = true :=
      decide_eq_true hne
    rw [htrue] at hfalse
    cases hfalse

/-- Gate 3: executable zero-holonomy and potential gate on a rooted `WalkHolonomy.Graph n m`. -/
def evalHolonomyGate {n m : Nat} (claimId checkerId : Nat) (holdsOn : List Nat)
    (G : Graph n m) (r : Fin n) (ρ : ∀ v : Fin n, Walk G r v) :
    GateVerdict (HolonomyCert n) (GateRefusalReceipt (HolonomyWitness n m)) :=
  match findNonzeroChord G r ρ with
  | none => .accepted ⟨fun v => tally (ρ v)⟩
  | some e =>
      let wLoop := tally (ρ (G.src e)) + G.w e - tally (ρ (G.tgt e))
      .refused (mkRefusalReceipt .holonomy .nonzeroWalkTally claimId checkerId holdsOn
        ⟨r, e, G.src e, G.tgt e, G.w e, wLoop⟩)

theorem evalHolonomyGate_sound {n m : Nat} {claimId checkerId : Nat} {holdsOn : List Nat}
    {G : Graph n m} {r : Fin n} {ρ : ∀ v : Fin n, Walk G r v} {cert : HolonomyCert n}
    (h : evalHolonomyGate claimId checkerId holdsOn G r ρ = .accepted cert) :
    (∀ e : Fin m, G.w e = cert.potential (G.tgt e) - cert.potential (G.src e)) ∧
    Exact G ∧ ClosedZero G := by
  unfold evalHolonomyGate at h
  cases hfc : findNonzeroChord G r ρ with
  | some e => rw [hfc] at h; cases h
  | none =>
      rw [hfc] at h
      cases h
      have hpot := findNonzeroChord_none hfc
      have hex : Exact G := ⟨fun v => tally (ρ v), hpot⟩
      exact ⟨hpot, hex, exact_closed_zero G hex⟩

theorem evalHolonomyGate_complete {n m : Nat} {claimId checkerId : Nat} {holdsOn : List Nat}
    {G : Graph n m} {r : Fin n} {ρ : ∀ v : Fin n, Walk G r v}
    {ref : GateRefusalReceipt (HolonomyWitness n m)}
    (h : evalHolonomyGate claimId checkerId holdsOn G r ρ = .refused ref) :
    ref.code = .nonzeroWalkTally ∧
    refusalReceiptTagValid ref = true ∧
    ref.witness.closedWalkTally ≠ 0 ∧
    (∃ p : Walk G r r, tally p = ref.witness.closedWalkTally) ∧
    ¬ ClosedZero G ∧ ¬ Exact G := by
  unfold evalHolonomyGate at h
  cases hfc : findNonzeroChord G r ρ with
  | none => rw [hfc] at h; cases h
  | some e =>
      rw [hfc] at h
      cases h
      have hne := findNonzeroChord_some hfc
      have hloop : tally (chordLoop G r ρ e) =
          tally (ρ (G.src e)) + G.w e - tally (ρ (G.tgt e)) := chordLoop_tally G r ρ e
      have hnotcz : ¬ ClosedZero G := by
        intro hcz
        have hz := hcz r (chordLoop G r ρ e)
        rw [hloop] at hz
        exact hne hz
      exact ⟨rfl, mkRefusalReceipt_tagValid _ _ _ _ _ _, hne, ⟨chordLoop G r ρ e, hloop⟩,
        hnotcz, fun hex => hnotcz (exact_closed_zero G hex)⟩

theorem evalHolonomyGate_iff_exact {n m : Nat} (claimId checkerId : Nat) (holdsOn : List Nat)
    (G : Graph n m) (r : Fin n) (ρ : ∀ v : Fin n, Walk G r v) :
    (evalHolonomyGate claimId checkerId holdsOn G r ρ).isAccepted = true ↔ Exact G := by
  cases hv : evalHolonomyGate claimId checkerId holdsOn G r ρ with
  | accepted cert =>
      simp only [GateVerdict.isAccepted, true_iff]
      exact (evalHolonomyGate_sound hv).2.1
  | refused ref =>
      simp only [GateVerdict.isAccepted, Bool.false_eq_true, false_iff]
      exact (evalHolonomyGate_complete hv).2.2.2.2.2

theorem evalHolonomyGate_iff_closedZero {n m : Nat} (claimId checkerId : Nat) (holdsOn : List Nat)
    (G : Graph n m) (r : Fin n) (ρ : ∀ v : Fin n, Walk G r v) :
    (evalHolonomyGate claimId checkerId holdsOn G r ρ).isAccepted = true ↔ ClosedZero G :=
  (evalHolonomyGate_iff_exact claimId checkerId holdsOn G r ρ).trans (exact_iff_closed_zero G r ρ)

/-- Triangle topology on `Fin 3` (`0 → 1`, `1 → 2`, `0 → 2`) with arbitrary link weights. -/
def triangleGraph (w0 w1 w2 : Int) : Graph 3 3 where
  src := fun e => if e.val = 1 then ⟨1, by decide⟩ else ⟨0, by decide⟩
  tgt := fun e => if e.val = 0 then ⟨1, by decide⟩ else ⟨2, by decide⟩
  w := fun e => if e.val = 0 then w0 else if e.val = 1 then w1 else w2

def triangleRootWalks (w0 w1 w2 : Int) : ∀ v : Fin 3, Walk (triangleGraph w0 w1 w2) ⟨0, by decide⟩ v
  | ⟨0, _⟩ => nil ⟨0, by decide⟩
  | ⟨1, _⟩ => fwd (G := triangleGraph w0 w1 w2) ⟨0, by decide⟩ (nil ⟨1, by decide⟩)
  | ⟨2, _⟩ =>
      fwd (G := triangleGraph w0 w1 w2) ⟨0, by decide⟩
        (fwd (G := triangleGraph w0 w1 w2) ⟨1, by decide⟩ (nil ⟨2, by decide⟩))

/-- Two-place return graph (`0 → 1` tally `wOut`, `1 → 0` tally `wBack`) for closed-loop check. -/
def twoPlaceLoopGraph (wOut wBack : Int) : Graph 2 2 where
  src := fun e => if e.val = 0 then ⟨0, by decide⟩ else ⟨1, by decide⟩
  tgt := fun e => if e.val = 0 then ⟨1, by decide⟩ else ⟨0, by decide⟩
  w := fun e => if e.val = 0 then wOut else wBack

def twoPlaceRootWalks (wOut wBack : Int) :
    ∀ v : Fin 2, Walk (twoPlaceLoopGraph wOut wBack) ⟨0, by decide⟩ v
  | ⟨0, _⟩ => nil ⟨0, by decide⟩
  | ⟨1, _⟩ => fwd (G := twoPlaceLoopGraph wOut wBack) ⟨0, by decide⟩ (nil ⟨1, by decide⟩)

/-- Reunion scream fixtures (`DER-13003`):
    - Three-place reunion (`1, 1, 40`) refused with nonzero closed-walk tally `38`.
    - Two-place directed loop (`+40` out, `-2` back) refused with nonzero closed-walk tally `38`.
    - Balanced two-place loop (`+40` out, `-40` back) accepted with zero holonomy. -/
theorem holonomyGate_reunion_scream_fixtures :
    (evalHolonomyGate 20 30 [100] (triangleGraph 1 1 40) ⟨0, by decide⟩
      (triangleRootWalks 1 1 40)).refusal? =
      some (mkRefusalReceipt .holonomy .nonzeroWalkTally 20 30 [100]
        ⟨⟨0, by decide⟩, ⟨2, by decide⟩, ⟨0, by decide⟩, ⟨2, by decide⟩, 40, 38⟩) ∧
    (evalHolonomyGate 21 30 [100] (twoPlaceLoopGraph 40 (-2)) ⟨0, by decide⟩
      (twoPlaceRootWalks 40 (-2))).refusal? =
      some (mkRefusalReceipt .holonomy .nonzeroWalkTally 21 30 [100]
        ⟨⟨0, by decide⟩, ⟨1, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩, -2, 38⟩) ∧
    (evalHolonomyGate 22 30 [100] (twoPlaceLoopGraph 40 (-40)) ⟨0, by decide⟩
      (twoPlaceRootWalks 40 (-40))).isAccepted = true := by
  decide

/-- Count of exact triangle graphs for weights in `{-2, -1, 0, 1, 2}^3` (`19 / 125`) and
    exact two-place return loops in `{-2, -1, 0, 1, 2}^2` (`5 / 25`). -/
def smallWeights : List Int := [-2, -1, 0, 1, 2]

def countExactTriangles : Nat :=
  smallWeights.foldl (fun acc w0 =>
    smallWeights.foldl (fun acc2 w1 =>
      acc2 + (smallWeights.filter (fun w2 =>
        (evalHolonomyGate 1 1 [100] (triangleGraph w0 w1 w2) ⟨0, by decide⟩
          (triangleRootWalks w0 w1 w2)).isAccepted)).length) acc) 0

def countExactTwoPlaceLoops : Nat :=
  smallWeights.foldl (fun acc w0 =>
    acc + (smallWeights.filter (fun w1 =>
      (evalHolonomyGate 1 1 [100] (twoPlaceLoopGraph w0 w1) ⟨0, by decide⟩
        (twoPlaceRootWalks w0 w1)).isAccepted)).length) 0

theorem holonomyGate_weight_censuses :
    countExactTriangles = 19 ∧ countExactTwoPlaceLoops = 5 := by
  decide

/-! ## 5. Gate 4: Record-Relative Determination, Claim-Receipt Binding, and Custody (`DER-160`, `DER-13000`, `DER-13001`) -/

/-- Deterministic search in the record fiber `{y : Fin n | r y = r x}` for a state falsifying `P`. -/
def findUndeterminedInFiber {n : Nat} {R : Type} [DecidableEq R]
    (r : Fin n → R) (P : Fin n → Bool) (x : Fin n) : Option (Fin n) :=
  firstWhere (fun y => decide (r y = r x) && !P y) (finList n)

theorem findUndeterminedInFiber_some {n : Nat} {R : Type} [DecidableEq R]
    {r : Fin n → R} {P : Fin n → Bool} {x y : Fin n}
    (h : findUndeterminedInFiber r P x = some y) :
    r y = r x ∧ P y = false ∧ ¬ Determined r (fun z => P z = true) x := by
  obtain ⟨_, hp⟩ := firstWhere_some h
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hp
  refine ⟨hp.1, hp.2, ?_⟩
  intro hdet
  have hpy : P y = true := hdet y hp.1
  rw [hp.2] at hpy
  cases hpy

theorem findUndeterminedInFiber_none {n : Nat} {R : Type} [DecidableEq R]
    {r : Fin n → R} {P : Fin n → Bool} {x : Fin n}
    (h : findUndeterminedInFiber r P x = none) :
    Determined r (fun z => P z = true) x ∧
    P x = true ∧
    Determined r (Determined r (fun z => P z = true)) x := by
  have hdet : Determined r (fun z => P z = true) x := by
    intro y hy
    have hfalse := firstWhere_none h y (mem_finList y)
    cases hpy : P y with
    | true => rfl
    | false =>
        have htrue : (decide (r y = r x) && !P y) = true := by simp [hy, hpy]
        rw [htrue] at hfalse
        cases hfalse
  exact ⟨hdet, determined_factive (p := fun z => P z = true) hdet,
    determined_positive_introspection (p := fun z => P z = true) hdet⟩

/-- Record-relative determination gate. Acceptance is exactly `Determined` on the
    Boolean reading of `P`, before claim-receipt and custody checks. -/
def evalDeterminationGate {n : Nat} {R : Type} [DecidableEq R]
    (r : Fin n → R) (P : Fin n → Bool) (x : Fin n) : GateVerdict Unit (Fin n) :=
  match findUndeterminedInFiber r P x with
  | none => .accepted ()
  | some y => .refused y

theorem evalDeterminationGate_iff_determined {n : Nat} {R : Type} [DecidableEq R]
    (r : Fin n → R) (P : Fin n → Bool) (x : Fin n) :
    (evalDeterminationGate r P x).isAccepted = true ↔
      Determined r (fun y => P y = true) x := by
  unfold evalDeterminationGate
  cases h : findUndeterminedInFiber r P x with
  | none =>
      obtain ⟨hdet, _, _⟩ := findUndeterminedInFiber_none h
      refine ⟨fun _ => hdet, fun _ => ?_⟩
      rfl
  | some y =>
      have hnot : ¬ Determined r (fun z => P z = true) x :=
        (findUndeterminedInFiber_some h).2.2
      refine ⟨fun hacc => ?_, fun hdet => absurd hdet hnot⟩
      simp [GateVerdict.isAccepted] at hacc

/-- Deterministic integer claim digest binding `(claimId, statementTag, holdsOn, recordTag, scopeTag)`. -/
def computeClaimDigest (claimId statementTag : Nat) (holdsOn : List Nat)
    (recordTag scopeTag : Nat) : Nat :=
  let h0 := (((claimId + 17) * 257 + (statementTag + 31)) * 257 + (recordTag + 43)) * 257 +
    (scopeTag + 59)
  holdsOn.foldl (fun acc t => acc * 257 + (t + 7)) h0

theorem foldl_257_inj : ∀ (ts : List Nat) {a1 a2 : Nat}, a1 ≠ a2 →
    ts.foldl (fun acc t => acc * 257 + (t + 7)) a1 ≠
      ts.foldl (fun acc t => acc * 257 + (t + 7)) a2
  | [], _, _, hne => hne
  | t :: ts, a1, a2, hne => by
      dsimp only [List.foldl]
      exact foldl_257_inj ts (by omega)

theorem computeClaimDigest_ne_of_statement_ne {claimId s1 s2 : Nat} (hs : s1 ≠ s2)
    (holdsOn : List Nat) (recordTag scopeTag : Nat) :
    computeClaimDigest claimId s1 holdsOn recordTag scopeTag ≠
      computeClaimDigest claimId s2 holdsOn recordTag scopeTag := by
  unfold computeClaimDigest
  exact foldl_257_inj holdsOn (by omega)

/-- Local checker receipt bound to a claim digest and target evaluation context. -/
structure CheckerReceipt where
  receiptDigest : Nat
  checkerId : Nat
  boundClaimId : Nat
  boundStatementTag : Nat
  boundHoldsOn : List Nat
  boundRecordTag : Nat
  boundScopeTag : Nat
  deriving DecidableEq, Repr

/-- Mint a valid `CheckerReceipt` for a given claim and evaluation context. -/
def mintCheckerReceipt (checkerId claimId statementTag : Nat) (holdsOn : List Nat)
    (recordTag scopeTag : Nat) : CheckerReceipt :=
  { receiptDigest := computeClaimDigest claimId statementTag holdsOn recordTag scopeTag
    checkerId := checkerId
    boundClaimId := claimId
    boundStatementTag := statementTag
    boundHoldsOn := holdsOn
    boundRecordTag := recordTag
    boundScopeTag := scopeTag }

/-- One relay hop in an observation custody chain. -/
structure CustodyHop where
  parentActor : Nat
  childActor : Nat
  recordedParentDigest : Nat
  expectedParentDigest : Nat
  deriving DecidableEq, Repr

/-- Observation report paired with its custody chain metadata. -/
structure CustodyTrace where
  report : ObservationIdentity.Report
  seedLineageNonEmpty : Bool
  hops : List CustodyHop
  deriving DecidableEq, Repr

def hopsDigestConsistent (hops : List CustodyHop) : Bool :=
  hops.all (fun h => h.recordedParentDigest == h.expectedParentDigest)

/-- Full finite submission checked by Gate 4 (`evalDeterminationCustodyGate`). -/
structure EngineClaimSubmission (n : Nat) (R : Type) where
  baseBook : ClaimTerms.Book
  claimNode : ClaimTerms.Node
  newLinks : List ClaimTerms.Link
  statementTag : Nat
  recordTag : Nat
  scopeTag : Nat
  localReceipt : Option CheckerReceipt
  subject : Nat
  predicate : Nat
  minIndependentWitnesses : Nat
  traces : List CustodyTrace
  recordMap : Fin n → R
  targetProp : Fin n → Bool
  evalState : Fin n

/-- Certificate emitted when Gate 4 accepts a submission. -/
structure DeterminationCustodyCert where
  claimId : Nat
  checkerId : Nat
  verifiedDigest : Nat
  independentWitnesses : Nat
  deriving DecidableEq, Repr

/-- Counter-witness payload emitted when Gate 4 refuses a submission. -/
inductive DeterminationCustodyWitness (n : Nat) where
  | structural (detailCode : Nat)
  | custodyFailure (traceTag : Nat)
  | witnessShortfall (counted : Nat) (required : Nat)
  | fiberCounterwitness (counterState : Fin n)
  deriving DecidableEq, Repr

/-- Gate 4: combined claim-terms-receipt binding, custody continuity, origin-deduplicated
    witness count, and pointwise record-fiber determination. -/
def evalDeterminationCustodyGate {n : Nat} {R : Type} [DecidableEq R]
    (sub : EngineClaimSubmission n R) :
    GateVerdict DeterminationCustodyCert (GateRefusalReceipt (DeterminationCustodyWitness n)) :=
  let cid := sub.claimNode.id
  let terms := sub.claimNode.holdsOn
  let fallbackChecker := match sub.localReceipt with | some rc => rc.checkerId | none => 0
  if terms.isEmpty then
    .refused (mkRefusalReceipt .determinationCustody .emptyTerms cid fallbackChecker terms
      (.structural 0))
  else
    match sub.localReceipt with
    | some rcpt =>
        if rcpt.boundClaimId != cid || rcpt.boundRecordTag != sub.recordTag ||
            rcpt.boundScopeTag != sub.scopeTag then
          .refused (mkRefusalReceipt .determinationCustody .transplantedContext cid rcpt.checkerId
            terms (.structural rcpt.boundClaimId))
        else
          let expectedDigest :=
            computeClaimDigest cid sub.statementTag terms sub.recordTag sub.scopeTag
          if rcpt.boundStatementTag != sub.statementTag || rcpt.boundHoldsOn != terms ||
              rcpt.receiptDigest != expectedDigest ||
              sub.claimNode.receipt != some expectedDigest then
            .refused (mkRefusalReceipt .determinationCustody .claimDigestMismatch cid
              rcpt.checkerId terms (.structural rcpt.receiptDigest))
          else if !ClaimTerms.nodeOk (ClaimTerms.splice sub.baseBook [sub.claimNode] sub.newLinks)
              sub.claimNode then
            .refused (mkRefusalReceipt .determinationCustody .bookTermsInvalid cid rcpt.checkerId
              terms (.structural 2))
          else
            match firstWhere (fun tr => !tr.seedLineageNonEmpty) sub.traces with
            | some tr =>
                .refused (mkRefusalReceipt .determinationCustody .emptyLineageRelay cid
                  rcpt.checkerId terms (.custodyFailure tr.report.tag))
            | none =>
              match firstWhere (fun tr => !ObservationIdentity.bound tr.report) sub.traces with
              | some tr =>
                  .refused (mkRefusalReceipt .determinationCustody .unboundObservation cid
                    rcpt.checkerId terms (.custodyFailure tr.report.tag))
              | none =>
                match firstWhere (fun tr => !hopsDigestConsistent tr.hops) sub.traces with
                | some tr =>
                    .refused (mkRefusalReceipt .determinationCustody .brokenCustodyLink cid
                      rcpt.checkerId terms (.custodyFailure tr.report.tag))
                | none =>
                  let wCount := ObservationIdentity.witnessCount sub.subject sub.predicate
                    (sub.traces.map (·.report))
                  if wCount < sub.minIndependentWitnesses then
                    .refused (mkRefusalReceipt .determinationCustody .insufficientWitnesses cid
                      rcpt.checkerId terms
                      (.witnessShortfall wCount sub.minIndependentWitnesses))
                  else
                    match findUndeterminedInFiber sub.recordMap sub.targetProp sub.evalState with
                    | some badY =>
                        .refused (mkRefusalReceipt .determinationCustody .fiberCounterexample cid
                          rcpt.checkerId terms (.fiberCounterwitness badY))
                    | none =>
                        .accepted
                          { claimId := cid
                            checkerId := rcpt.checkerId
                            verifiedDigest := expectedDigest
                            independentWitnesses := wCount }
    | none =>
        if sub.claimNode.bucket == .derived then
          .refused (mkRefusalReceipt .determinationCustody .missingReceipt cid 0 terms
            (.structural 1))
        else if !ClaimTerms.nodeOk (ClaimTerms.splice sub.baseBook [sub.claimNode] sub.newLinks)
            sub.claimNode then
          .refused (mkRefusalReceipt .determinationCustody .bookTermsInvalid cid 0 terms
            (.structural 2))
        else
          match findUndeterminedInFiber sub.recordMap sub.targetProp sub.evalState with
          | some badY =>
              .refused (mkRefusalReceipt .determinationCustody .fiberCounterexample cid 0 terms
                (.fiberCounterwitness badY))
          | none =>
              .accepted
                { claimId := cid
                  checkerId := 0
                  verifiedDigest := 0
                  independentWitnesses := ObservationIdentity.witnessCount sub.subject
                    sub.predicate (sub.traces.map (·.report)) }

/-- Soundness of Gate 4: every accepted submission satisfies pointwise record-fiber determination
    (`DER-160`), factivity at `evalState`, positive introspection, and spliced `ClaimTerms.nodeOk`. -/
theorem evalDeterminationCustodyGate_sound {n : Nat} {R : Type} [DecidableEq R]
    {sub : EngineClaimSubmission n R} {cert : DeterminationCustodyCert}
    (h : evalDeterminationCustodyGate sub = .accepted cert) :
    Determined sub.recordMap (fun z => sub.targetProp z = true) sub.evalState ∧
    sub.targetProp sub.evalState = true ∧
    Determined sub.recordMap
      (Determined sub.recordMap (fun z => sub.targetProp z = true)) sub.evalState ∧
    ClaimTerms.nodeOk (ClaimTerms.splice sub.baseBook [sub.claimNode] sub.newLinks)
      sub.claimNode = true := by
  unfold evalDeterminationCustodyGate at h
  by_cases h1 : sub.claimNode.holdsOn.isEmpty = true
  · simp [h1] at h
  · simp only [h1, Bool.false_eq_true, ↓reduceIte] at h
    rcases hr : sub.localReceipt with _ | rcpt <;> simp only [hr] at h
    · split at h
      · cases h
      · cases hnok : ClaimTerms.nodeOk
            (ClaimTerms.splice sub.baseBook [sub.claimNode] sub.newLinks) sub.claimNode with
        | false =>
            have hnot : (!ClaimTerms.nodeOk
                (ClaimTerms.splice sub.baseBook [sub.claimNode] sub.newLinks) sub.claimNode) = true := by
              rw [hnok]; rfl
            rw [if_pos hnot] at h
            cases h
        | true =>
            have hnot : ¬ ((!ClaimTerms.nodeOk
                (ClaimTerms.splice sub.baseBook [sub.claimNode] sub.newLinks) sub.claimNode) = true) := by
              rw [hnok]; decide
            rw [if_neg hnot] at h
            cases hfib : findUndeterminedInFiber sub.recordMap sub.targetProp sub.evalState with
            | some _ => rw [hfib] at h; cases h
            | none =>
                obtain ⟨hd, hf, hi⟩ := findUndeterminedInFiber_none hfib
                exact ⟨hd, hf, hi, rfl⟩
    · split at h
      · cases h
      · split at h
        · cases h
        · cases hnok : ClaimTerms.nodeOk
              (ClaimTerms.splice sub.baseBook [sub.claimNode] sub.newLinks) sub.claimNode with
          | false =>
              have hnot : (!ClaimTerms.nodeOk
                  (ClaimTerms.splice sub.baseBook [sub.claimNode] sub.newLinks) sub.claimNode) = true := by
                rw [hnok]; rfl
              rw [if_pos hnot] at h
              cases h
          | true =>
              have hnot : ¬ ((!ClaimTerms.nodeOk
                  (ClaimTerms.splice sub.baseBook [sub.claimNode] sub.newLinks) sub.claimNode) = true) := by
                rw [hnok]; decide
              rw [if_neg hnot] at h
              cases hs1 : firstWhere (fun tr => !tr.seedLineageNonEmpty) sub.traces with
              | some _ => rw [hs1] at h; cases h
              | none =>
                  rw [hs1] at h
                  cases hs2 : firstWhere (fun tr => !ObservationIdentity.bound tr.report) sub.traces with
                  | some _ => rw [hs2] at h; cases h
                  | none =>
                      rw [hs2] at h
                      cases hs3 : firstWhere (fun tr => !hopsDigestConsistent tr.hops) sub.traces with
                      | some _ => rw [hs3] at h; cases h
                      | none =>
                          rw [hs3] at h
                          by_cases hwc :
                              ObservationIdentity.witnessCount sub.subject sub.predicate
                                (sub.traces.map (·.report)) < sub.minIndependentWitnesses
                          · rw [if_pos hwc] at h; cases h
                          · rw [if_neg hwc] at h
                            cases hfib : findUndeterminedInFiber sub.recordMap sub.targetProp sub.evalState with
                            | some _ => rw [hfib] at h; cases h
                            | none =>
                                obtain ⟨hd, hf, hi⟩ := findUndeterminedInFiber_none hfib
                                exact ⟨hd, hf, hi, rfl⟩

/-- Cross-checker check (`Woland` separation): refuses shared checker IDs and re-runs Gate 4. -/
def evalWolandCrossGate {n : Nat} {R : Type} [DecidableEq R]
    (wolandCheckerId : Nat) (sub : EngineClaimSubmission n R) :
    GateVerdict DeterminationCustodyCert (GateRefusalReceipt (DeterminationCustodyWitness n)) :=
  match evalDeterminationCustodyGate sub with
  | .refused ref => .refused ref
  | .accepted cert =>
      if wolandCheckerId == cert.checkerId then
        .refused (mkRefusalReceipt .determinationCustody .sharedCheckerId cert.claimId
          wolandCheckerId sub.claimNode.holdsOn (.structural cert.checkerId))
      else
        .accepted cert

theorem evalWolandCrossGate_refuses_shared_id {n : Nat} {R : Type} [DecidableEq R]
    (sub : EngineClaimSubmission n R) (cert : DeterminationCustodyCert)
    (hok : evalDeterminationCustodyGate sub = .accepted cert) :
    (evalWolandCrossGate cert.checkerId sub).isRefused = true := by
  unfold evalWolandCrossGate
  rw [hok]
  dsimp only
  have hself : (cert.checkerId == cert.checkerId) = true := beq_iff_eq.mpr rfl
  rw [if_pos hself]
  rfl

/-! ## 6. Five Adversarial Attack Classes and Refusal Soundness Theorems -/

/-- Helper lemma: deduplicating a list whose entries all equal `o` has length at most `1`. -/
theorem dd_all_eq_length_le_one (o : Nat) : ∀ (os : List Nat),
    (∀ z ∈ os, z = o) → (ObservationIdentity.dd os).length ≤ 1
  | [], _ => by simp [ObservationIdentity.dd]
  | x :: xs, hall => by
      unfold ObservationIdentity.dd
      by_cases hc : xs.contains x = true
      · rw [if_pos hc]
        exact dd_all_eq_length_le_one o xs (fun z hz => hall z (List.Mem.tail _ hz))
      · rw [if_neg hc]
        have hx : x = o := hall x (List.Mem.head _)
        have hxs : xs = [] := by
          cases xs with
          | nil => rfl
          | cons y ys =>
              exfalso
              have hy : y = o := hall y (List.Mem.tail _ (List.Mem.head _))
              have hmem : x ∈ y :: ys := by rw [hx, hy]; exact List.Mem.head _
              exact hc (List.contains_iff_mem.mpr hmem)
        rw [hxs]
        simp [ObservationIdentity.dd]

/-- Any list of reports whose bound entries on `(s, p)` all originate at `o` has `witnessCount ≤ 1`. -/
theorem witnessCount_single_origin_le_one (s p o : Nat) (rs : List ObservationIdentity.Report)
    (horig : ∀ r ∈ rs, ObservationIdentity.about s p r = true →
      ObservationIdentity.bound r = true → ObservationIdentity.origin r = some o) :
    ObservationIdentity.witnessCount s p rs ≤ 1 := by
  unfold ObservationIdentity.witnessCount ObservationIdentity.origins
  apply dd_all_eq_length_le_one o
  intro z hz
  obtain ⟨r, hr, hc⟩ := List.mem_filterMap.mp hz
  unfold ObservationIdentity.contributes at hc
  by_cases hab : (ObservationIdentity.about s p r && ObservationIdentity.bound r) = true
  · rw [if_pos hab] at hc
    simp only [Bool.and_eq_true] at hab
    have ho := horig r hr hab.1 hab.2
    rw [ho] at hc
    exact (Option.some.inj hc).symm
  · rw [if_neg hab] at hc
    cases hc

/-- Attack Class 1: Same observation counted twice (arbitrary retagging/relaying of one origin `o`
    attempting to pass `minIndependentWitnesses ≥ 2`). -/
structure SameObservationCountedTwice (n : Nat) (R : Type) where
  sub : EngineClaimSubmission n R
  sharedOrigin : Nat
  needsTwo : 2 ≤ sub.minIndependentWitnesses
  allSameOrigin : ∀ tr ∈ sub.traces,
    ObservationIdentity.about sub.subject sub.predicate tr.report = true →
    ObservationIdentity.bound tr.report = true →
    ObservationIdentity.origin tr.report = some sharedOrigin

/-- Attack Class 2: Claim statement or `holdsOn` terms altered after receipt digest creation. -/
structure ChangedClaimAfterReceipt (n : Nat) (R : Type) where
  baseBook : ClaimTerms.Book
  claimId : Nat
  checkerId : Nat
  oldStatementTag : Nat
  newStatementTag : Nat
  oldHoldsOn : List Nat
  newHoldsOn : List Nat
  recordTag : Nat
  scopeTag : Nat
  newLinks : List ClaimTerms.Link
  subject : Nat
  predicate : Nat
  minIndependentWitnesses : Nat
  traces : List CustodyTrace
  recordMap : Fin n → R
  targetProp : Fin n → Bool
  evalState : Fin n
  changed : newStatementTag ≠ oldStatementTag ∨ newHoldsOn ≠ oldHoldsOn

def ChangedClaimAfterReceipt.toSubmission {n : Nat} {R : Type}
    (atk : ChangedClaimAfterReceipt n R) : EngineClaimSubmission n R :=
  let staleRcpt := mintCheckerReceipt atk.checkerId atk.claimId atk.oldStatementTag
    atk.oldHoldsOn atk.recordTag atk.scopeTag
  { baseBook := atk.baseBook
    claimNode := ⟨atk.claimId, .derived, atk.newHoldsOn, some staleRcpt.receiptDigest⟩
    newLinks := atk.newLinks
    statementTag := atk.newStatementTag
    recordTag := atk.recordTag
    scopeTag := atk.scopeTag
    localReceipt := some staleRcpt
    subject := atk.subject
    predicate := atk.predicate
    minIndependentWitnesses := atk.minIndependentWitnesses
    traces := atk.traces
    recordMap := atk.recordMap
    targetProp := atk.targetProp
    evalState := atk.evalState }

/-- Attack Class 3: Derived claim submitted without a local checker receipt. -/
structure MissingCheckerReceipt (n : Nat) (R : Type) where
  sub : EngineClaimSubmission n R
  isDerived : sub.claimNode.bucket = .derived
  noReceipt : sub.localReceipt = none

/-- Attack Class 4: Valid checker receipt transplanted across claim ID, record tag, or scope tag. -/
structure TransplantedCheckerEvidence (n : Nat) (R : Type) where
  baseBook : ClaimTerms.Book
  srcClaimId : Nat
  dstClaimId : Nat
  checkerId : Nat
  statementTag : Nat
  holdsOn : List Nat
  srcRecordTag : Nat
  dstRecordTag : Nat
  srcScopeTag : Nat
  dstScopeTag : Nat
  newLinks : List ClaimTerms.Link
  subject : Nat
  predicate : Nat
  minIndependentWitnesses : Nat
  traces : List CustodyTrace
  recordMap : Fin n → R
  targetProp : Fin n → Bool
  evalState : Fin n
  transplanted :
    srcClaimId ≠ dstClaimId ∨ srcRecordTag ≠ dstRecordTag ∨ srcScopeTag ≠ dstScopeTag

def TransplantedCheckerEvidence.toSubmission {n : Nat} {R : Type}
    (atk : TransplantedCheckerEvidence n R) : EngineClaimSubmission n R :=
  let foreignRcpt := mintCheckerReceipt atk.checkerId atk.srcClaimId atk.statementTag
    atk.holdsOn atk.srcRecordTag atk.srcScopeTag
  { baseBook := atk.baseBook
    claimNode := ⟨atk.dstClaimId, .derived, atk.holdsOn, some foreignRcpt.receiptDigest⟩
    newLinks := atk.newLinks
    statementTag := atk.statementTag
    recordTag := atk.dstRecordTag
    scopeTag := atk.dstScopeTag
    localReceipt := some foreignRcpt
    subject := atk.subject
    predicate := atk.predicate
    minIndependentWitnesses := atk.minIndependentWitnesses
    traces := atk.traces
    recordMap := atk.recordMap
    targetProp := atk.targetProp
    evalState := atk.evalState }

/-- Attack Class 5: Interrupted relay custody (either an unbound empty-lineage report relayed to
    fabricate an origin, an unbound report, or a broken parent-digest hop). -/
structure InterruptedRelayCustody (n : Nat) (R : Type) where
  sub : EngineClaimSubmission n R
  isDerived : sub.claimNode.bucket = .derived
  brokenTrace : CustodyTrace
  memTraces : brokenTrace ∈ sub.traces
  custodyBroken :
    brokenTrace.seedLineageNonEmpty = false ∨
    ObservationIdentity.bound brokenTrace.report = false ∨
    hopsDigestConsistent brokenTrace.hops = false

/-- Every `GateRefusalReceipt` emitted by `evalDeterminationCustodyGate` has valid deterministic tag. -/
theorem evalDeterminationCustodyGate_refusal_tagValid {n : Nat} {R : Type} [DecidableEq R]
    {sub : EngineClaimSubmission n R}
    {ref : GateRefusalReceipt (DeterminationCustodyWitness n)}
    (h : evalDeterminationCustodyGate sub = .refused ref) :
    refusalReceiptTagValid ref = true := by
  unfold evalDeterminationCustodyGate at h
  by_cases h1 : sub.claimNode.holdsOn.isEmpty = true
  · simp only [h1, ↓reduceIte, GateVerdict.refused.injEq] at h
    rw [← h]; exact mkRefusalReceipt_tagValid _ _ _ _ _ _
  · simp only [h1, Bool.false_eq_true, ↓reduceIte] at h
    rcases hr : sub.localReceipt with _ | rcpt <;> simp only [hr] at h
    · split at h
      · cases h; exact mkRefusalReceipt_tagValid _ _ _ _ _ _
      · split at h
        · cases h; exact mkRefusalReceipt_tagValid _ _ _ _ _ _
        · split at h
          · cases h; exact mkRefusalReceipt_tagValid _ _ _ _ _ _
          · cases h
    · split at h
      · cases h; exact mkRefusalReceipt_tagValid _ _ _ _ _ _
      · split at h
        · cases h; exact mkRefusalReceipt_tagValid _ _ _ _ _ _
        · split at h
          · cases h; exact mkRefusalReceipt_tagValid _ _ _ _ _ _
          · split at h
            · cases h; exact mkRefusalReceipt_tagValid _ _ _ _ _ _
            · split at h
              · cases h; exact mkRefusalReceipt_tagValid _ _ _ _ _ _
              · split at h
                · cases h; exact mkRefusalReceipt_tagValid _ _ _ _ _ _
                · split at h
                  · cases h; exact mkRefusalReceipt_tagValid _ _ _ _ _ _
                  · split at h
                    · cases h; exact mkRefusalReceipt_tagValid _ _ _ _ _ _
                    · cases h

/-- Adversarial Soundness 1: Every `SameObservationCountedTwice` attack on a `.derived` claim
    (or any receipt-bearing claim) is refused with a valid `GateRefusalReceipt`. -/
theorem adversarial_same_obs_refused {n : Nat} {R : Type} [DecidableEq R]
    (atk : SameObservationCountedTwice n R)
    (hrec : atk.sub.claimNode.bucket = .derived ∨ atk.sub.localReceipt.isSome = true) :
    ∃ ref, evalDeterminationCustodyGate atk.sub = .refused ref ∧
      refusalReceiptTagValid ref = true := by
  have hle1 : ObservationIdentity.witnessCount atk.sub.subject atk.sub.predicate
      (atk.sub.traces.map (·.report)) ≤ 1 := by
    apply witnessCount_single_origin_le_one atk.sub.subject atk.sub.predicate atk.sharedOrigin
    intro r hr hab hbd
    obtain ⟨tr, htr, rfl⟩ := List.mem_map.mp hr
    exact atk.allSameOrigin tr htr hab hbd
  have hlt : ObservationIdentity.witnessCount atk.sub.subject atk.sub.predicate
      (atk.sub.traces.map (·.report)) < atk.sub.minIndependentWitnesses := by
    have h2 := atk.needsTwo
    omega
  cases hv : evalDeterminationCustodyGate atk.sub with
  | refused ref => exact ⟨ref, rfl, evalDeterminationCustodyGate_refusal_tagValid hv⟩
  | accepted cert =>
      exfalso
      unfold evalDeterminationCustodyGate at hv
      by_cases h1 : atk.sub.claimNode.holdsOn.isEmpty = true
      · simp [h1] at hv
      · simp only [h1, Bool.false_eq_true, ↓reduceIte] at hv
        rcases hr : atk.sub.localReceipt with _ | rcpt <;> simp only [hr] at hv hrec
        · rcases hrec with hder | hsome
          · have hb : (atk.sub.claimNode.bucket == .derived) = true := beq_iff_eq.mpr hder
            rw [if_pos hb] at hv
            cases hv
          · cases hsome
        · split at hv
          · cases hv
          · split at hv
            · cases hv
            · split at hv
              · cases hv
              · split at hv
                · cases hv
                · split at hv
                  · cases hv
                  · split at hv
                    · cases hv
                    · cases hv

/-- Adversarial Soundness 2: Every `ChangedClaimAfterReceipt` attack is refused with a valid
    `GateRefusalReceipt` (specifically `.emptyTerms` if emptied, else `.claimDigestMismatch`). -/
theorem adversarial_changed_claim_refused {n : Nat} {R : Type} [DecidableEq R]
    (atk : ChangedClaimAfterReceipt n R) :
    ∃ ref, evalDeterminationCustodyGate atk.toSubmission = .refused ref ∧
      refusalReceiptTagValid ref = true ∧
      (ref.code = .claimDigestMismatch ∨ ref.code = .emptyTerms) := by
  unfold evalDeterminationCustodyGate ChangedClaimAfterReceipt.toSubmission mintCheckerReceipt
  dsimp only
  by_cases hemp : atk.newHoldsOn.isEmpty = true
  · simp only [hemp, ↓reduceIte]
    exact ⟨_, rfl, mkRefusalReceipt_tagValid _ _ _ _ _ _, Or.inr rfl⟩
  · simp only [hemp, Bool.false_eq_true, ↓reduceIte, bne_self_eq_false, Bool.false_or]
    have hmis :
        ((atk.oldStatementTag != atk.newStatementTag) ||
          (atk.oldHoldsOn != atk.newHoldsOn) ||
          (computeClaimDigest atk.claimId atk.oldStatementTag atk.oldHoldsOn
            atk.recordTag atk.scopeTag !=
            computeClaimDigest atk.claimId atk.newStatementTag atk.newHoldsOn
              atk.recordTag atk.scopeTag) ||
          (some (computeClaimDigest atk.claimId atk.oldStatementTag atk.oldHoldsOn
            atk.recordTag atk.scopeTag) !=
            some (computeClaimDigest atk.claimId atk.newStatementTag atk.newHoldsOn
              atk.recordTag atk.scopeTag))) = true := by
      rcases atk.changed with hs | hh
      · have hb : (atk.oldStatementTag != atk.newStatementTag) = true :=
          bne_iff_ne.mpr hs.symm
        simp [hb]
      · have hb : (atk.oldHoldsOn != atk.newHoldsOn) = true :=
          bne_iff_ne.mpr hh.symm
        simp [hb]
    simp only [hmis, ↓reduceIte]
    exact ⟨_, rfl, mkRefusalReceipt_tagValid _ _ _ _ _ _, Or.inl rfl⟩

/-- Adversarial Soundness 3: Every `MissingCheckerReceipt` attack is refused with a valid
    `GateRefusalReceipt` (`.missingReceipt` or `.emptyTerms`). -/
theorem adversarial_missing_receipt_refused {n : Nat} {R : Type} [DecidableEq R]
    (atk : MissingCheckerReceipt n R) :
    ∃ ref, evalDeterminationCustodyGate atk.sub = .refused ref ∧
      refusalReceiptTagValid ref = true ∧
      (ref.code = .missingReceipt ∨ ref.code = .emptyTerms) := by
  unfold evalDeterminationCustodyGate
  by_cases hemp : atk.sub.claimNode.holdsOn.isEmpty = true
  · simp only [hemp, ↓reduceIte]
    exact ⟨_, rfl, mkRefusalReceipt_tagValid _ _ _ _ _ _, Or.inr rfl⟩
  · have hb : (atk.sub.claimNode.bucket == .derived) = true := beq_iff_eq.mpr atk.isDerived
    simp only [hemp, Bool.false_eq_true, ↓reduceIte, atk.noReceipt, hb]
    exact ⟨_, rfl, mkRefusalReceipt_tagValid _ _ _ _ _ _, Or.inl rfl⟩

/-- Adversarial Soundness 4: Every `TransplantedCheckerEvidence` attack is refused with a valid
    `GateRefusalReceipt` (`.transplantedContext` or `.emptyTerms`). -/
theorem adversarial_transplanted_evidence_refused {n : Nat} {R : Type} [DecidableEq R]
    (atk : TransplantedCheckerEvidence n R) :
    ∃ ref, evalDeterminationCustodyGate atk.toSubmission = .refused ref ∧
      refusalReceiptTagValid ref = true ∧
      (ref.code = .transplantedContext ∨ ref.code = .emptyTerms) := by
  unfold evalDeterminationCustodyGate TransplantedCheckerEvidence.toSubmission mintCheckerReceipt
  dsimp only
  by_cases hemp : atk.holdsOn.isEmpty = true
  · simp only [hemp, ↓reduceIte]
    exact ⟨_, rfl, mkRefusalReceipt_tagValid _ _ _ _ _ _, Or.inr rfl⟩
  · simp only [hemp, Bool.false_eq_true, ↓reduceIte]
    have htr :
        ((atk.srcClaimId != atk.dstClaimId) ||
          (atk.srcRecordTag != atk.dstRecordTag) ||
          (atk.srcScopeTag != atk.dstScopeTag)) = true := by
      rcases atk.transplanted with hc | hr | hs
      · have hb : (atk.srcClaimId != atk.dstClaimId) = true := bne_iff_ne.mpr hc
        simp [hb]
      · have hb : (atk.srcRecordTag != atk.dstRecordTag) = true := bne_iff_ne.mpr hr
        simp [hb]
      · have hb : (atk.srcScopeTag != atk.dstScopeTag) = true := bne_iff_ne.mpr hs
        simp [hb]
    simp only [htr, ↓reduceIte]
    exact ⟨_, rfl, mkRefusalReceipt_tagValid _ _ _ _ _ _, Or.inl rfl⟩

/-- Adversarial Soundness 5: Every `InterruptedRelayCustody` attack is refused with a valid
    `GateRefusalReceipt`. -/
theorem adversarial_interrupted_custody_refused {n : Nat} {R : Type} [DecidableEq R]
    (atk : InterruptedRelayCustody n R) :
    ∃ ref, evalDeterminationCustodyGate atk.sub = .refused ref ∧
      refusalReceiptTagValid ref = true := by
  cases hv : evalDeterminationCustodyGate atk.sub with
  | refused ref => exact ⟨ref, rfl, evalDeterminationCustodyGate_refusal_tagValid hv⟩
  | accepted cert =>
      exfalso
      unfold evalDeterminationCustodyGate at hv
      by_cases h1 : atk.sub.claimNode.holdsOn.isEmpty = true
      · simp [h1] at hv
      · simp only [h1, Bool.false_eq_true, ↓reduceIte] at hv
        rcases hr : atk.sub.localReceipt with _ | rcpt <;> simp only [hr] at hv
        · have hb : (atk.sub.claimNode.bucket == .derived) = true := beq_iff_eq.mpr atk.isDerived
          rw [if_pos hb] at hv
          cases hv
        · split at hv
          · cases hv
          · split at hv
            · cases hv
            · split at hv
              · cases hv
              · cases hs1 : firstWhere (fun tr => !tr.seedLineageNonEmpty) atk.sub.traces with
                | some _ => rw [hs1] at hv; cases hv
                | none =>
                    rw [hs1] at hv
                    cases hs2 : firstWhere (fun tr => !ObservationIdentity.bound tr.report)
                        atk.sub.traces with
                    | some _ => rw [hs2] at hv; cases hv
                    | none =>
                        rw [hs2] at hv
                        cases hs3 : firstWhere (fun tr => !hopsDigestConsistent tr.hops)
                            atk.sub.traces with
                        | some _ => rw [hs3] at hv; cases hv
                        | none =>
                            rcases atk.custodyBroken with hb1 | hb2 | hb3
                            · have hf := firstWhere_none hs1 atk.brokenTrace atk.memTraces
                              simp [hb1] at hf
                            · have hf := firstWhere_none hs2 atk.brokenTrace atk.memTraces
                              simp [hb2] at hf
                            · have hf := firstWhere_none hs3 atk.brokenTrace atk.memTraces
                              simp [hb3] at hf

/-- Unified sum of all five Stage 8 adversarial attack classes on `.derived` claims. -/
inductive AdversarialAttack (n : Nat) (R : Type) where
  | sameObs (atk : SameObservationCountedTwice n R) (hder : atk.sub.claimNode.bucket = .derived)
  | changedClaim (atk : ChangedClaimAfterReceipt n R)
  | missingReceipt (atk : MissingCheckerReceipt n R)
  | transplantedEvidence (atk : TransplantedCheckerEvidence n R)
  | interruptedCustody (atk : InterruptedRelayCustody n R)

def AdversarialAttack.toSubmission {n : Nat} {R : Type} :
    AdversarialAttack n R → EngineClaimSubmission n R
  | .sameObs atk _ => atk.sub
  | .changedClaim atk => atk.toSubmission
  | .missingReceipt atk => atk.sub
  | .transplantedEvidence atk => atk.toSubmission
  | .interruptedCustody atk => atk.sub

/-- Zero false passes across the entire five-class `AdversarialAttack` union. -/
theorem adversarial_all_classes_refused {n : Nat} {R : Type} [DecidableEq R]
    (atk : AdversarialAttack n R) :
    ∃ ref, evalDeterminationCustodyGate atk.toSubmission = .refused ref ∧
      refusalReceiptTagValid ref = true := by
  cases atk with
  | sameObs a hder => exact adversarial_same_obs_refused a (Or.inl hder)
  | changedClaim a =>
      obtain ⟨ref, hr, hv, _⟩ := adversarial_changed_claim_refused a
      exact ⟨ref, hr, hv⟩
  | missingReceipt a =>
      obtain ⟨ref, hr, hv, _⟩ := adversarial_missing_receipt_refused a
      exact ⟨ref, hr, hv⟩
  | transplantedEvidence a =>
      obtain ⟨ref, hr, hv, _⟩ := adversarial_transplanted_evidence_refused a
      exact ⟨ref, hr, hv⟩
  | interruptedCustody a => exact adversarial_interrupted_custody_refused a

/-! ## 7. Concrete Gate 4 Positive, `truth_without_determination`, and 5-Vector Suite Censuses -/

/-- Baseline valid two-witness submission on `Fin 2` with injective record map `id`. -/
def validBaselineSubmission : EngineClaimSubmission 2 (Fin 2) :=
  let rcpt := mintCheckerReceipt 77 3 500 [100] 900 1000
  let tr1 : CustodyTrace :=
    { report := ObservationIdentity.fromOrigin 0 7
      seedLineageNonEmpty := true
      hops := [⟨7, 11, 101, 101⟩] }
  let tr2 : CustodyTrace :=
    { report := ObservationIdentity.fromOrigin 1 8
      seedLineageNonEmpty := true
      hops := [⟨8, 12, 202, 202⟩] }
  { baseBook := ClaimTerms.base
    claimNode := ⟨3, .derived, [100], some rcpt.receiptDigest⟩
    newLinks := [⟨1, 3⟩]
    statementTag := 500
    recordTag := 900
    scopeTag := 1000
    localReceipt := some rcpt
    subject := 1
    predicate := 2
    minIndependentWitnesses := 2
    traces := [tr1, tr2]
    recordMap := fun x => x
    targetProp := fun x => x.val == 1
    evalState := ⟨1, by decide⟩ }

/-- `DER-160` `truth_without_determination` submission: `targetProp` holds at `evalState = 1`,
    yet constant record `fun _ => 0` merges `1` with `0` where `targetProp 0 = false`. -/
def truthWithoutDeterminationSubmission : EngineClaimSubmission 2 (Fin 2) :=
  { validBaselineSubmission with
    recordMap := fun _ => ⟨0, by decide⟩ }

/-- Concrete Vector 1: Same observation counted twice (relayed & retagged copies of origin `7`). -/
def attackVec1SameObs : EngineClaimSubmission 2 (Fin 2) :=
  { validBaselineSubmission with
    traces :=
      [ { report := ObservationIdentity.fromOrigin 0 7
          seedLineageNonEmpty := true
          hops := [⟨7, 11, 101, 101⟩] }
      , { report := ObservationIdentity.relay 3 (ObservationIdentity.fromOrigin 9 7)
          seedLineageNonEmpty := true
          hops := [⟨7, 3, 101, 101⟩] } ] }

/-- Concrete Vector 2: Claim statement mutated from `500` to `501` after receipt creation. -/
def attackVec2ChangedClaim : EngineClaimSubmission 2 (Fin 2) :=
  { validBaselineSubmission with
    statementTag := 501 }

/-- Concrete Vector 3: Derived claim submitted with `localReceipt = none`. -/
def attackVec3MissingReceipt : EngineClaimSubmission 2 (Fin 2) :=
  { validBaselineSubmission with
    claimNode := ⟨3, .derived, [100], none⟩
    localReceipt := none }

/-- Concrete Vector 4: Valid receipt from `(claimId=99, recordTag=901)` transplanted onto claim `3`. -/
def attackVec4Transplanted : EngineClaimSubmission 2 (Fin 2) :=
  let foreign := mintCheckerReceipt 77 99 500 [100] 901 1000
  { validBaselineSubmission with
    claimNode := ⟨3, .derived, [100], some foreign.receiptDigest⟩
    localReceipt := some foreign }

/-- Concrete Vector 5A: Empty-lineage unbound report relayed (`relay 3 ⟨..., []⟩`) to spoof origin. -/
def attackVec5aEmptyLineageRelay : EngineClaimSubmission 2 (Fin 2) :=
  { validBaselineSubmission with
    traces :=
      [ { report := ObservationIdentity.relay 3 ⟨0, 1, 2, some (0, 10), []⟩
          seedLineageNonEmpty := false
          hops := [] }
      , { report := ObservationIdentity.fromOrigin 1 8
          seedLineageNonEmpty := true
          hops := [⟨8, 12, 202, 202⟩] } ] }

/-- Concrete Vector 5B: Broken parent-digest hop (`101 ≠ 999`) in relay custody chain. -/
def attackVec5bBrokenHop : EngineClaimSubmission 2 (Fin 2) :=
  { validBaselineSubmission with
    traces :=
      [ { report := ObservationIdentity.fromOrigin 0 7
          seedLineageNonEmpty := true
          hops := [⟨7, 11, 101, 999⟩] }
      , { report := ObservationIdentity.fromOrigin 1 8
          seedLineageNonEmpty := true
          hops := [⟨8, 12, 202, 202⟩] } ] }

def canonicalAdversarialSuite : List (EngineClaimSubmission 2 (Fin 2)) :=
  [ attackVec1SameObs
  , attackVec2ChangedClaim
  , attackVec3MissingReceipt
  , attackVec4Transplanted
  , attackVec5aEmptyLineageRelay
  , attackVec5bBrokenHop ]

def falsePassCount (suite : List (EngineClaimSubmission 2 (Fin 2))) : Nat :=
  (suite.filter (fun s => (evalDeterminationCustodyGate s).isAccepted)).length

def validRefusalCount (suite : List (EngineClaimSubmission 2 (Fin 2))) : Nat :=
  (suite.filter (fun s =>
    match evalDeterminationCustodyGate s with
    | .accepted _ => false
    | .refused ref => refusalReceiptTagValid ref)).length

/-- Positive baseline acceptance, `truth_without_determination` refusal at fiber witness `0`,
    Woland cross-checker separation (`77` vs `88`), and `0` false passes / `6` valid refusal
    receipts across the concrete adversarial suite. -/
theorem adversarial_suite_zero_false_passes :
    (evalDeterminationCustodyGate validBaselineSubmission).isAccepted = true ∧
    (evalWolandCrossGate 88 validBaselineSubmission).isAccepted = true ∧
    (evalWolandCrossGate 77 validBaselineSubmission).isRefused = true ∧
    evalDeterminationCustodyGate truthWithoutDeterminationSubmission =
      .refused (mkRefusalReceipt .determinationCustody .fiberCounterexample 3 77 [100]
        (.fiberCounterwitness ⟨0, by decide⟩)) ∧
    falsePassCount canonicalAdversarialSuite = 0 ∧
    validRefusalCount canonicalAdversarialSuite = 6 := by
  decide

end WitnessedDifference.EngineReasoningGates
