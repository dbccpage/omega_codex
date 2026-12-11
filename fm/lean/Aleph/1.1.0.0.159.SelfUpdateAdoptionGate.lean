import InternalMetatheory
import Reasoning.ClaimTerms
import Aleph.«1.1.0.0.170.SwarmClaimLedgerContract»

/-!
Absorbed from `fm/lean/AnomalonCosmos/WitnessedDifference/SelfUpdateAdoptionGate.lean` at `4d1e6e58264779eabeadda9fa27fa1a9e8c8d2f4`.
Declarations keep their statements. Imports of retired modules name the current owner.
-/


/-!
# SelfUpdateAdoptionGate: Held-Out-Hash-Bound Self-Update Gate and Diagonal Obstruction (DER-14900)

Layer: operational specification of bounded self-update adoption gates and diagonal
non-self-certification over `S0_lean_core_host`. No unbounded agent competence,
empirical generalization, or cross-rung soundness is claimed.

Context (`R7`, Stage 10 Problem 1, `PERFECTED` on `S0_lean_core_host`, zero cross-rung bleed):
1. **Part A — Frozen Held-Out Self-Update Adoption Gate (`ProcedureVersion`, `EvalSnapshot`,
   `HeldOutEvalRecord`, `AdoptUpdate`, `adoptUpdateBool`, `AdoptChain`):**
   - An update `e0 → e1` is adopted relative to a frozen held-out digest `heldOutHash` iff
     both snapshots match `heldOutHash`, `adaptiveSelectionDisjoint = true`,
     `falseClaims = 0`, `raisedWithoutLocalCheck = 0`, and
     `e0.closedWithReceipt ≤ e1.closedWithReceipt`.
   - Establishes `adoptUpdateBool_iff`, `adoptUpdate_refl`, `adoptUpdate_trans`,
     chain invariants (`adoptChain_monotone_closed`, `adoptChain_zero_false_claims`),
     five explicit refusal theorems (hash mismatch, adaptive leakage, closed-count drop,
     nonzero false claims, nonzero unverified elevations), and the contract bridge from
     `SwarmClaimLedgerContract` (`ledgerValidBool`, `heldOutDisjointBool`).
2. **Part B — Unanchored Diagonal Self-Certification Negative (`InternalSelfCertifier`,
   `diagonal_unanchored_self_cert_obstruction`, `unanchored_partial_certifier_unsound_or_refuses`):**
   - Reuses `OmegaCodex.InternalMetatheory.diagNeg` and `diagonal_non_exhaustion` (`DER-108`,
     `DER-188`) to establish that any total internal evaluator lacking an outside frozen
     held-out digest cannot certify its own diagonal target across all inputs: at self-application
     `cert.proposedCode`, it fails soundness (`0 < selfCertFalseClaimsAt cert cert.proposedCode`),
     forcing gate refusal (`unanchored_self_cert_rejected_by_gate`), whereas an optional-output
     evaluator either fails soundness or returns `none` (refusing self-evaluation).
   - Executable finite censuses (`decide`) over all `2^4 = 16` two-state tables
     `Fin 2 → Fin 2 → Bool`, `32` self-application pairs, positive/refused step controls,
     and a `256`-pair snapshot update grid (`3` accepted at `H0`, `253` refused).

Scope boundary: strictly distinct from `OWE-63` (full Turing-computable bridge for `OWE-55`),
`OWE-24` (`144`-engine run simulation), and `OWE-25` (`E3`/`E4` stake-menu capability).
Terms used: `S0_lean_core_host`.
-/

set_option autoImplicit false

namespace WitnessedDifference.SelfUpdateAdoptionGate

open OmegaCodex.InternalMetatheory
open OmegaCodex.Reasoning
open WitnessedDifference.SwarmClaimLedgerContract

/-! ## 1. Part A: Frozen Held-Out Self-Update Adoption Gate -/

/-- Version tag for a candidate procedure snapshot. -/
abbrev ProcedureVersion := Nat

/-- Compact evaluation snapshot checked by the Stage 10 self-update adoption gate. -/
structure EvalSnapshot where
  version : ProcedureVersion
  heldOutHash : Nat
  adaptiveSelectionDisjoint : Bool
  closedWithReceipt : Nat
  falseClaims : Nat
  raisedWithoutLocalCheck : Nat
  deriving DecidableEq, Repr

/-- Full ledger-backed held-out evaluation record projecting to an `EvalSnapshot`. -/
structure HeldOutEvalRecord where
  version : ProcedureVersion
  heldOutHash : Nat
  partition : HeldOutPartition
  batchRows : List BatchOutcome
  falseClaims : Nat
  raisedWithoutLocalCheck : Nat
  deriving DecidableEq, Repr

/-- Project a `HeldOutEvalRecord` to its summary `EvalSnapshot`. -/
def HeldOutEvalRecord.toEvalSnapshot (rec : HeldOutEvalRecord) : EvalSnapshot :=
  { version := rec.version
    heldOutHash := rec.heldOutHash
    adaptiveSelectionDisjoint := heldOutDisjointBool rec.partition
    closedWithReceipt := closedCount rec.batchRows
    falseClaims := rec.falseClaims
    raisedWithoutLocalCheck := rec.raisedWithoutLocalCheck }

/-- Count unverified elevations in a claim ledger (`derivedWithLocalReceipt` lacking check or receipt). -/
def unverifiedElevationCount (recs : List SwarmClaimRecord) : Nat :=
  (recs.filter (fun r =>
    (r.status == .derivedWithLocalReceipt) && (!r.localCheckPassed || r.receiptOpt.isNone))).length

theorem unverifiedElevationCount_eq_zero_of_ledgerValid {baseBook : ClaimTerms.Book}
    {recs : List SwarmClaimRecord} (hval : ledgerValidBool baseBook recs = true) :
    unverifiedElevationCount recs = 0 := by
  unfold unverifiedElevationCount
  have hnil : recs.filter (fun r =>
      (r.status == .derivedWithLocalReceipt) && (!r.localCheckPassed || r.receiptOpt.isNone)) = [] := by
    apply filter_nil_of_all_false
    intro rec hm
    cases hst : rec.status with
    | owed => rfl
    | abstained => rfl
    | derivedWithLocalReceipt =>
        have helev := ledgerValidBool_record hval hm hst
        unfold elevationAllowed at helev
        simp only [Bool.and_eq_true] at helev
        have hloc : rec.localCheckPassed = true := helev.1.1.1.1.1.1
        cases hr : rec.receiptOpt with
        | none =>
            have h2 := helev.2
            rw [hr] at h2
            cases h2
        | some _ => rw [hloc]; rfl
  rw [hnil]
  rfl

/-- Validity of a single evaluation snapshot relative to frozen held-out digest `heldOutHash`. -/
def ValidSnapshot (heldOutHash : Nat) (e : EvalSnapshot) : Prop :=
  e.heldOutHash = heldOutHash ∧
  e.adaptiveSelectionDisjoint = true ∧
  e.falseClaims = 0 ∧
  e.raisedWithoutLocalCheck = 0

/-- Executable Boolean decider for `ValidSnapshot`. -/
def validSnapshotBool (heldOutHash : Nat) (e : EvalSnapshot) : Bool :=
  (e.heldOutHash == heldOutHash) &&
  e.adaptiveSelectionDisjoint &&
  (e.falseClaims == 0) &&
  (e.raisedWithoutLocalCheck == 0)

theorem validSnapshotBool_iff (h : Nat) (e : EvalSnapshot) :
    validSnapshotBool h e = true ↔ ValidSnapshot h e := by
  unfold validSnapshotBool ValidSnapshot
  simp only [Bool.and_eq_true, beq_iff_eq]
  constructor
  · rintro ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
    exact ⟨h1, h2, h3, h4⟩
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩

/-- Held-out-hash-bound adoption relation `AdoptUpdate heldOutHash e0 e1`. -/
def AdoptUpdate (heldOutHash : Nat) (e0 e1 : EvalSnapshot) : Prop :=
  ValidSnapshot heldOutHash e0 ∧
  ValidSnapshot heldOutHash e1 ∧
  e0.closedWithReceipt ≤ e1.closedWithReceipt

/-- Constructive Boolean decider for `AdoptUpdate`. -/
def adoptUpdateBool (heldOutHash : Nat) (e0 e1 : EvalSnapshot) : Bool :=
  validSnapshotBool heldOutHash e0 &&
  validSnapshotBool heldOutHash e1 &&
  decide (e0.closedWithReceipt ≤ e1.closedWithReceipt)

theorem adoptUpdateBool_iff (h : Nat) (e0 e1 : EvalSnapshot) :
    adoptUpdateBool h e0 e1 = true ↔ AdoptUpdate h e0 e1 := by
  unfold adoptUpdateBool AdoptUpdate
  simp only [Bool.and_eq_true, decide_eq_true_eq, validSnapshotBool_iff]
  constructor
  · rintro ⟨⟨h0, h1⟩, hle⟩
    exact ⟨h0, h1, hle⟩
  · rintro ⟨h0, h1, hle⟩
    exact ⟨⟨h0, h1⟩, hle⟩

theorem adoptUpdate_refl {h : Nat} {e0 : EvalSnapshot} (hv : ValidSnapshot h e0) :
    AdoptUpdate h e0 e0 :=
  ⟨hv, hv, Nat.le_refl _⟩

theorem adoptUpdate_trans {h : Nat} {e0 e1 e2 : EvalSnapshot}
    (h01 : AdoptUpdate h e0 e1) (h12 : AdoptUpdate h e1 e2) :
    AdoptUpdate h e0 e2 :=
  ⟨h01.1, h12.2.1, Nat.le_trans h01.2.2 h12.2.2⟩

/-- Contract bridge: valid ledger, disjoint held-out partition, and zero false claims yield a valid snapshot. -/
theorem record_toEvalSnapshot_valid_of_contracts {h : Nat} {rec : HeldOutEvalRecord}
    {baseBook : ClaimTerms.Book} {claims : List SwarmClaimRecord}
    (hhash : rec.heldOutHash = h)
    (hpart : HeldOutDisjoint rec.partition)
    (hfc : rec.falseClaims = 0)
    (hval : ledgerValidBool baseBook claims = true)
    (hbind : rec.raisedWithoutLocalCheck = unverifiedElevationCount claims) :
    ValidSnapshot h rec.toEvalSnapshot := by
  refine ⟨hhash, ?_, hfc, ?_⟩
  · exact (heldOutDisjointBool_iff_heldOutDisjoint rec.partition).mpr hpart
  · dsimp only [HeldOutEvalRecord.toEvalSnapshot]
    rw [hbind, unverifiedElevationCount_eq_zero_of_ledgerValid hval]

/-! ## 2. Typed Gate Verdict and Explicit Refusal Theorems -/

/-- Reason code emitted when a candidate self-update step is refused. -/
inductive SelfUpdateRefusalKind where
  | heldOutHashMismatch
  | adaptiveSelectionLeakage
  | closedCountRegression
  | nonzeroFalseClaims
  | unverifiedElevation
  deriving DecidableEq, Repr

/-- Verdict returned by the deterministic self-update adoption gate. -/
inductive SelfUpdateVerdict where
  | accepted (snapshot : EvalSnapshot)
  | refused (reason : SelfUpdateRefusalKind)
  deriving DecidableEq, Repr

/-- Deterministic gate inspecting `e0` and `e1` against frozen `heldOutHash`. -/
def evaluateSelfUpdateGate (heldOutHash : Nat) (e0 e1 : EvalSnapshot) : SelfUpdateVerdict :=
  if e0.heldOutHash != heldOutHash || e1.heldOutHash != heldOutHash then
    .refused .heldOutHashMismatch
  else if !e0.adaptiveSelectionDisjoint || !e1.adaptiveSelectionDisjoint then
    .refused .adaptiveSelectionLeakage
  else if e0.falseClaims != 0 || e1.falseClaims != 0 then
    .refused .nonzeroFalseClaims
  else if e0.raisedWithoutLocalCheck != 0 || e1.raisedWithoutLocalCheck != 0 then
    .refused .unverifiedElevation
  else if e1.closedWithReceipt < e0.closedWithReceipt then
    .refused .closedCountRegression
  else
    .accepted e1

theorem evaluateSelfUpdateGate_accepted_iff (h : Nat) (e0 e1 : EvalSnapshot) :
    evaluateSelfUpdateGate h e0 e1 = .accepted e1 ↔ AdoptUpdate h e0 e1 := by
  unfold evaluateSelfUpdateGate AdoptUpdate ValidSnapshot
  by_cases hh : (e0.heldOutHash != h || e1.heldOutHash != h) = true
  · rw [if_pos hh]
    constructor
    · intro heq; cases heq
    · rintro ⟨⟨h0, _⟩, ⟨h1, _⟩, _⟩
      simp [h0, h1] at hh
  · rw [if_neg hh]
    have hh0 : e0.heldOutHash = h := by
      cases hq : (e0.heldOutHash == h) with
      | true => exact beq_iff_eq.mp hq
      | false => exfalso; apply hh; simp [bne, hq]
    have hh1 : e1.heldOutHash = h := by
      cases hq : (e1.heldOutHash == h) with
      | true => exact beq_iff_eq.mp hq
      | false => exfalso; apply hh; simp [bne, hq]
    by_cases ha : (!e0.adaptiveSelectionDisjoint || !e1.adaptiveSelectionDisjoint) = true
    · rw [if_pos ha]
      constructor
      · intro heq; cases heq
      · rintro ⟨⟨_, ha0, _⟩, ⟨_, ha1, _⟩, _⟩
        simp [ha0, ha1] at ha
    · rw [if_neg ha]
      have ha0 : e0.adaptiveSelectionDisjoint = true := by
        cases hq : e0.adaptiveSelectionDisjoint with
        | true => rfl
        | false => exfalso; apply ha; simp [hq]
      have ha1 : e1.adaptiveSelectionDisjoint = true := by
        cases hq : e1.adaptiveSelectionDisjoint with
        | true => rfl
        | false => exfalso; apply ha; simp [hq]
      by_cases hf : (e0.falseClaims != 0 || e1.falseClaims != 0) = true
      · rw [if_pos hf]
        constructor
        · intro heq; cases heq
        · rintro ⟨⟨_, _, hf0, _⟩, ⟨_, _, hf1, _⟩, _⟩
          simp [hf0, hf1] at hf
      · rw [if_neg hf]
        have hf0 : e0.falseClaims = 0 := by
          cases hq : (e0.falseClaims == 0) with
          | true => exact beq_iff_eq.mp hq
          | false => exfalso; apply hf; simp [bne, hq]
        have hf1 : e1.falseClaims = 0 := by
          cases hq : (e1.falseClaims == 0) with
          | true => exact beq_iff_eq.mp hq
          | false => exfalso; apply hf; simp [bne, hq]
        by_cases hr : (e0.raisedWithoutLocalCheck != 0 || e1.raisedWithoutLocalCheck != 0) = true
        · rw [if_pos hr]
          constructor
          · intro heq; cases heq
          · rintro ⟨⟨_, _, _, hr0⟩, ⟨_, _, _, hr1⟩, _⟩
            simp [hr0, hr1] at hr
        · rw [if_neg hr]
          have hr0 : e0.raisedWithoutLocalCheck = 0 := by
            cases hq : (e0.raisedWithoutLocalCheck == 0) with
            | true => exact beq_iff_eq.mp hq
            | false => exfalso; apply hr; simp [bne, hq]
          have hr1 : e1.raisedWithoutLocalCheck = 0 := by
            cases hq : (e1.raisedWithoutLocalCheck == 0) with
            | true => exact beq_iff_eq.mp hq
            | false => exfalso; apply hr; simp [bne, hq]
          by_cases hc : e1.closedWithReceipt < e0.closedWithReceipt
          · rw [if_pos hc]
            constructor
            · intro heq; cases heq
            · rintro ⟨_, _, hle⟩
              omega
          · rw [if_neg hc]
            constructor
            · intro _
              exact ⟨⟨hh0, ha0, hf0, hr0⟩, ⟨hh1, ha1, hf1, hr1⟩, Nat.le_of_not_lt hc⟩
            · intro _
              rfl

theorem adoptUpdate_refuses_heldOutHash_mismatch {h : Nat} {e0 e1 : EvalSnapshot}
    (hmis : e0.heldOutHash ≠ h ∨ e1.heldOutHash ≠ h) :
    ¬ AdoptUpdate h e0 e1 ∧
    adoptUpdateBool h e0 e1 = false ∧
    evaluateSelfUpdateGate h e0 e1 = .refused .heldOutHashMismatch := by
  have hna : ¬ AdoptUpdate h e0 e1 := by
    rintro ⟨⟨h0, _⟩, ⟨h1, _⟩, _⟩
    rcases hmis with hne0 | hne1
    · exact hne0 h0
    · exact hne1 h1
  have hbool : adoptUpdateBool h e0 e1 = false := by
    cases hb : adoptUpdateBool h e0 e1 with
    | false => rfl
    | true => exact absurd ((adoptUpdateBool_iff h e0 e1).mp hb) hna
  have hcond : (e0.heldOutHash != h || e1.heldOutHash != h) = true := by
    rcases hmis with hne0 | hne1
    · simp [bne, hne0]
    · simp [bne, hne1]
  refine ⟨hna, hbool, ?_⟩
  unfold evaluateSelfUpdateGate
  rw [if_pos hcond]

theorem adoptUpdate_refuses_adaptive_leakage {h : Nat} {e0 e1 : EvalSnapshot}
    (hleak : e0.adaptiveSelectionDisjoint = false ∨ e1.adaptiveSelectionDisjoint = false) :
    ¬ AdoptUpdate h e0 e1 ∧ adoptUpdateBool h e0 e1 = false := by
  have hna : ¬ AdoptUpdate h e0 e1 := by
    rintro ⟨⟨_, ha0, _⟩, ⟨_, ha1, _⟩, _⟩
    rcases hleak with hl0 | hl1
    · rw [hl0] at ha0; cases ha0
    · rw [hl1] at ha1; cases ha1
  have hbool : adoptUpdateBool h e0 e1 = false := by
    cases hb : adoptUpdateBool h e0 e1 with
    | false => rfl
    | true => exact absurd ((adoptUpdateBool_iff h e0 e1).mp hb) hna
  exact ⟨hna, hbool⟩

theorem adoptUpdate_refuses_closed_regression {h : Nat} {e0 e1 : EvalSnapshot}
    (hlt : e1.closedWithReceipt < e0.closedWithReceipt) :
    ¬ AdoptUpdate h e0 e1 ∧ adoptUpdateBool h e0 e1 = false := by
  have hna : ¬ AdoptUpdate h e0 e1 := by
    rintro ⟨_, _, hle⟩
    omega
  have hbool : adoptUpdateBool h e0 e1 = false := by
    cases hb : adoptUpdateBool h e0 e1 with
    | false => rfl
    | true => exact absurd ((adoptUpdateBool_iff h e0 e1).mp hb) hna
  exact ⟨hna, hbool⟩

theorem adoptUpdate_refuses_nonzero_false_claims {h : Nat} {e0 e1 : EvalSnapshot}
    (hfc : 0 < e0.falseClaims ∨ 0 < e1.falseClaims) :
    ¬ AdoptUpdate h e0 e1 ∧ adoptUpdateBool h e0 e1 = false := by
  have hna : ¬ AdoptUpdate h e0 e1 := by
    rintro ⟨⟨_, _, hf0, _⟩, ⟨_, _, hf1, _⟩, _⟩
    rcases hfc with hpos0 | hpos1 <;> omega
  have hbool : adoptUpdateBool h e0 e1 = false := by
    cases hb : adoptUpdateBool h e0 e1 with
    | false => rfl
    | true => exact absurd ((adoptUpdateBool_iff h e0 e1).mp hb) hna
  exact ⟨hna, hbool⟩

theorem adoptUpdate_refuses_unverified_elevation {h : Nat} {e0 e1 : EvalSnapshot}
    (huv : 0 < e0.raisedWithoutLocalCheck ∨ 0 < e1.raisedWithoutLocalCheck) :
    ¬ AdoptUpdate h e0 e1 ∧ adoptUpdateBool h e0 e1 = false := by
  have hna : ¬ AdoptUpdate h e0 e1 := by
    rintro ⟨⟨_, _, _, hr0⟩, ⟨_, _, _, hr1⟩, _⟩
    rcases huv with hpos0 | hpos1 <;> omega
  have hbool : adoptUpdateBool h e0 e1 = false := by
    cases hb : adoptUpdateBool h e0 e1 with
    | false => rfl
    | true => exact absurd ((adoptUpdateBool_iff h e0 e1).mp hb) hna
  exact ⟨hna, hbool⟩

/-! ## 3. Multi-Step Self-Update Chains -/

/-- Valid multi-step self-update chain anchored at frozen `heldOutHash`. -/
def AdoptChain (heldOutHash : Nat) : List EvalSnapshot → Prop
  | [] => False
  | [e0] => ValidSnapshot heldOutHash e0
  | e0 :: e1 :: rest => AdoptUpdate heldOutHash e0 e1 ∧ AdoptChain heldOutHash (e1 :: rest)

/-- Constructive Boolean decider for `AdoptChain`. -/
def adoptChainBool (heldOutHash : Nat) : List EvalSnapshot → Bool
  | [] => false
  | [e0] => validSnapshotBool heldOutHash e0
  | e0 :: e1 :: rest => adoptUpdateBool heldOutHash e0 e1 && adoptChainBool heldOutHash (e1 :: rest)

theorem adoptChainBool_iff (h : Nat) : ∀ xs : List EvalSnapshot,
    adoptChainBool h xs = true ↔ AdoptChain h xs
  | [] => by simp [adoptChainBool, AdoptChain]
  | [e0] => by simp [adoptChainBool, AdoptChain, validSnapshotBool_iff]
  | e0 :: e1 :: rest => by
      simp only [adoptChainBool, AdoptChain, Bool.and_eq_true, adoptUpdateBool_iff]
      exact ⟨fun ⟨h01, htail⟩ => ⟨h01, (adoptChainBool_iff h (e1 :: rest)).mp htail⟩,
             fun ⟨h01, htail⟩ => ⟨h01, (adoptChainBool_iff h (e1 :: rest)).mpr htail⟩⟩

theorem adoptChain_all_valid (h : Nat) : ∀ (xs : List EvalSnapshot),
    AdoptChain h xs → ∀ e ∈ xs, ValidSnapshot h e
  | [], hc => False.elim hc
  | [e0], hc => by
      intro e hm
      cases hm with
      | head => exact hc
      | tail _ ht => cases ht
  | e0 :: e1 :: rest, ⟨h01, htail⟩ => by
      intro e hm
      cases hm with
      | head => exact h01.1
      | tail _ hmem => exact adoptChain_all_valid h (e1 :: rest) htail e hmem

theorem adoptChain_head_le_all (h : Nat) :
    ∀ (rest : List EvalSnapshot) (e0 : EvalSnapshot),
      AdoptChain h (e0 :: rest) → ∀ e ∈ e0 :: rest, e0.closedWithReceipt ≤ e.closedWithReceipt
  | [], e0, _ => by
      intro e hm
      cases hm with
      | head => exact Nat.le_refl _
      | tail _ ht => cases ht
  | e1 :: rest, e0, ⟨h01, htail⟩ => by
      intro e hm
      cases hm with
      | head => exact Nat.le_refl _
      | tail _ hmem =>
          have ih := adoptChain_head_le_all h rest e1 htail e hmem
          exact Nat.le_trans h01.2.2 ih

theorem adoptChain_monotone_closed (h : Nat) (e0 ek : EvalSnapshot) (es : List EvalSnapshot)
    (hc : AdoptChain h (e0 :: es ++ [ek])) :
    e0.closedWithReceipt ≤ ek.closedWithReceipt := by
  have hm : ek ∈ e0 :: es ++ [ek] :=
    List.Mem.tail e0 (List.mem_append_right es (List.Mem.head []))
  exact adoptChain_head_le_all h (es ++ [ek]) e0 hc ek hm

theorem adoptChain_zero_false_claims (h : Nat) (e0 ek : EvalSnapshot) (es : List EvalSnapshot)
    (hc : AdoptChain h (e0 :: es ++ [ek])) :
    ek.heldOutHash = h ∧
    ek.adaptiveSelectionDisjoint = true ∧
    ek.falseClaims = 0 ∧
    ek.raisedWithoutLocalCheck = 0 := by
  have hm : ek ∈ e0 :: es ++ [ek] :=
    List.Mem.tail e0 (List.mem_append_right es (List.Mem.head []))
  exact adoptChain_all_valid h (e0 :: es ++ [ek]) hc ek hm

/-! ## 4. Part B: Unanchored Internal Self-Certification Diagonal Negative -/

/-- Declared class of total internal self-evaluators lacking an external frozen held-out set. -/
structure InternalSelfCertifier (Code : Type) where
  eval : Code → Code → Bool
  proposedCode : Code

/-- Claim that `proposedCode` matches the diagonal target `diagNeg eval` on every input `x`. -/
def SelfCertifiesDiagonal {Code : Type} (cert : InternalSelfCertifier Code) : Prop :=
  ∀ x : Code, cert.eval cert.proposedCode x = diagNeg cert.eval x

/-- Pointwise false-claim count of `cert.proposedCode` against `diagNeg cert.eval` at `x`. -/
def selfCertFalseClaimsAt {Code : Type} (cert : InternalSelfCertifier Code) (x : Code) : Nat :=
  if cert.eval cert.proposedCode x == diagNeg cert.eval x then 0 else 1

/-- Constructive diagonal obstruction: any total internal self-certifier fails soundness at self-application. -/
theorem diagonal_unanchored_self_cert_obstruction {Code : Type}
    (cert : InternalSelfCertifier Code) :
    ¬ SelfCertifiesDiagonal cert ∧
    cert.eval cert.proposedCode cert.proposedCode ≠ diagNeg cert.eval cert.proposedCode ∧
    0 < selfCertFalseClaimsAt cert cert.proposedCode := by
  have hne : cert.eval cert.proposedCode cert.proposedCode ≠ diagNeg cert.eval cert.proposedCode :=
    diagNeg_differs_at_self cert.eval cert.proposedCode
  have hnot : ¬ SelfCertifiesDiagonal cert := by
    intro hself
    exact diagonal_non_exhaustion cert.eval ⟨cert.proposedCode, hself⟩
  have hpos : 0 < selfCertFalseClaimsAt cert cert.proposedCode := by
    unfold selfCertFalseClaimsAt
    rw [if_neg (by intro hb; exact hne (beq_iff_eq.mp hb))]
    decide
  exact ⟨hnot, hne, hpos⟩

/-- Optional-output internal certifier that may either emit `some b` or refuse via `none`. -/
structure PartialInternalCertifier (Code : Type) where
  underlyingEval : Code → Code → Bool
  evalOpt : Code → Code → Option Bool
  soundWhenSome : ∀ c x b, evalOpt c x = some b → b = underlyingEval c x

/-- Any unanchored partial self-certifier either refuses self-evaluation (`none`) or fails soundness at `c0`. -/
theorem unanchored_partial_certifier_unsound_or_refuses {Code : Type}
    (pcert : PartialInternalCertifier Code) (c0 : Code) :
    pcert.evalOpt c0 c0 = none ∨
    ∃ b : Bool, pcert.evalOpt c0 c0 = some b ∧ b ≠ diagNeg pcert.underlyingEval c0 := by
  cases ho : pcert.evalOpt c0 c0 with
  | none => exact Or.inl rfl
  | some b =>
      right
      refine ⟨b, rfl, ?_⟩
      have hbeq : b = pcert.underlyingEval c0 c0 := pcert.soundWhenSome c0 c0 b ho
      rw [hbeq]
      exact diagNeg_differs_at_self pcert.underlyingEval c0

/-- Gate connection: feeding the diagonal self-application false claim into an `EvalSnapshot` forces refusal. -/
theorem unanchored_self_cert_rejected_by_gate {Code : Type}
    (cert : InternalSelfCertifier Code) (h : Nat) (e0 e1 : EvalSnapshot)
    (hfc : e1.falseClaims = selfCertFalseClaimsAt cert cert.proposedCode) :
    ¬ AdoptUpdate h e0 e1 ∧ adoptUpdateBool h e0 e1 = false := by
  have hpos : 0 < e1.falseClaims := by
    rw [hfc]
    exact (diagonal_unanchored_self_cert_obstruction cert).2.2
  exact adoptUpdate_refuses_nonzero_false_claims (Or.inr hpos)

/-! ## 5. Finite `Fin 2 → Fin 2 → Bool` Table Census and Update-Grid Fixtures -/

/-- Construct a `Fin 2 → Fin 2 → Bool` table from four bits `(b00, b01, b10, b11)`. -/
def tableOfBits (q : Bool × Bool × Bool × Bool) (c x : Fin 2) : Bool :=
  match c.val, x.val with
  | 0, 0 => q.1
  | 0, _ => q.2.1
  | _, 0 => q.2.2.1
  | _, _ => q.2.2.2

/-- All `2^4 = 16` Boolean 2×2 evaluation tables in canonical binary order. -/
def allTwoStateBitQuads : List (Bool × Bool × Bool × Bool) :=
  [false, true].flatMap fun b00 =>
    [false, true].flatMap fun b01 =>
      [false, true].flatMap fun b10 =>
        [false, true].map fun b11 => (b00, b01, b10, b11)

/-- Whether row `c` of a 2-state table agrees with `diagNeg t` on both inputs `0` and `1`. -/
def tableRowMatchesDiagNeg (t : Fin 2 → Fin 2 → Bool) (c : Fin 2) : Bool :=
  (t c ⟨0, by decide⟩ == diagNeg t ⟨0, by decide⟩) &&
  (t c ⟨1, by decide⟩ == diagNeg t ⟨1, by decide⟩)

/-- Whether any row of `t` self-certifies `diagNeg t`. -/
def tableHasSelfCertRow (t : Fin 2 → Fin 2 → Bool) : Bool :=
  tableRowMatchesDiagNeg t ⟨0, by decide⟩ || tableRowMatchesDiagNeg t ⟨1, by decide⟩

theorem fin2_no_self_cert_row (t : Fin 2 → Fin 2 → Bool) (c : Fin 2) :
    tableRowMatchesDiagNeg t c = false := by
  unfold tableRowMatchesDiagNeg diagNeg
  rcases c with ⟨cv, hlt⟩
  have hc : cv = 0 ∨ cv = 1 := by omega
  rcases hc with rfl | rfl
  · cases h0 : t ⟨0, by decide⟩ ⟨0, by decide⟩ <;> simp
  · cases h1 : t ⟨1, by decide⟩ ⟨1, by decide⟩ <;> simp

/-- Reference positive `3`-snapshot self-update chain anchored at `heldOutHash = 41221`. -/
def stage10AnchorHash : Nat := 41221

def stage10Snap0 : EvalSnapshot := ⟨1, stage10AnchorHash, true, 6, 0, 0⟩
def stage10Snap1 : EvalSnapshot := ⟨2, stage10AnchorHash, true, 8, 0, 0⟩
def stage10Snap2 : EvalSnapshot := ⟨3, stage10AnchorHash, true, 11, 0, 0⟩

def stage10PositiveChain : List EvalSnapshot := [stage10Snap0, stage10Snap1, stage10Snap2]

def stage10ControlHashMismatch : EvalSnapshot := { stage10Snap1 with heldOutHash := 99999 }
def stage10ControlLeakage : EvalSnapshot := { stage10Snap1 with adaptiveSelectionDisjoint := false }
def stage10ControlRegression : EvalSnapshot := { stage10Snap1 with closedWithReceipt := 5 }
def stage10ControlFalseClaim : EvalSnapshot := { stage10Snap1 with falseClaims := 1 }
def stage10ControlUnverified : EvalSnapshot := { stage10Snap1 with raisedWithoutLocalCheck := 1 }

/-- Canonical `16`-snapshot grid (`2` hashes × `2` disjoint flags × `2` closed counts × `2` false-claim levels). -/
def stage10GridSnapshots : List EvalSnapshot :=
  [stage10AnchorHash, 99999].flatMap fun h =>
    [true, false].flatMap fun disj =>
      [6, 8].flatMap fun closed =>
        [0, 1].map fun fc => ⟨1, h, disj, closed, fc, 0⟩

def stage10GridPairs : List (EvalSnapshot × EvalSnapshot) :=
  stage10GridSnapshots.flatMap fun e0 =>
    stage10GridSnapshots.map fun e1 => (e0, e1)

/-- Count accepted update pairs `(e0, e1)` across `snaps` by summing per-row accepted counts. -/
def rowValidCount (h : Nat) (e0 : EvalSnapshot) (snaps : List EvalSnapshot) : Nat :=
  (snaps.filter (adoptUpdateBool h e0)).length

def countGridValidPairs (h : Nat) (snaps : List EvalSnapshot) : Nat :=
  (snaps.map (fun e0 => rowValidCount h e0 snaps)).foldl (· + ·) 0

theorem stage10_diagonal_16_census :
    allTwoStateBitQuads.length = 16 ∧
    (allTwoStateBitQuads.filter (fun q => tableHasSelfCertRow (tableOfBits q))).length = 0 ∧
    (allTwoStateBitQuads.filter (fun q => !tableHasSelfCertRow (tableOfBits q))).length = 16 ∧
    (allTwoStateBitQuads.filter (fun q =>
      (selfCertFalseClaimsAt ⟨tableOfBits q, ⟨0, by decide⟩⟩ ⟨0, by decide⟩ == 1) &&
      (selfCertFalseClaimsAt ⟨tableOfBits q, ⟨1, by decide⟩⟩ ⟨1, by decide⟩ == 1))).length = 16 := by
  decide

theorem stage10_adoption_gate_fixtures :
    adoptChainBool stage10AnchorHash stage10PositiveChain = true ∧
    evaluateSelfUpdateGate stage10AnchorHash stage10Snap0 stage10Snap1 = .accepted stage10Snap1 ∧
    evaluateSelfUpdateGate stage10AnchorHash stage10Snap0 stage10ControlHashMismatch = .refused .heldOutHashMismatch ∧
    evaluateSelfUpdateGate stage10AnchorHash stage10Snap0 stage10ControlLeakage = .refused .adaptiveSelectionLeakage ∧
    evaluateSelfUpdateGate stage10AnchorHash stage10Snap0 stage10ControlRegression = .refused .closedCountRegression ∧
    evaluateSelfUpdateGate stage10AnchorHash stage10Snap0 stage10ControlFalseClaim = .refused .nonzeroFalseClaims ∧
    evaluateSelfUpdateGate stage10AnchorHash stage10Snap0 stage10ControlUnverified = .refused .unverifiedElevation := by
  decide

theorem stage10_adoption_gate_and_diagonal_censuses :
    stage10GridSnapshots.length = 16 ∧
    (stage10GridSnapshots.filter (validSnapshotBool stage10AnchorHash)).length = 2 ∧
    (stage10GridSnapshots.map (fun _ => stage10GridSnapshots.length)).foldl (· + ·) 0 = 256 ∧
    countGridValidPairs stage10AnchorHash stage10GridSnapshots = 3 := by
  decide

end WitnessedDifference.SelfUpdateAdoptionGate
