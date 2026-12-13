import Reasoning.ClaimTerms
import Aleph.«1.1.0.0.20.EngineReasoningGates»

/-!
Absorbed from `fm/lean/AnomalonCosmos/WitnessedDifference/SwarmClaimLedgerContract.lean` at `4d1e6e58264779eabeadda9fa27fa1a9e8c8d2f4`.
Declarations keep their statements. Imports of retired modules name the current owner.
-/


/-!
# SwarmClaimLedgerContract: Client-Contract Invariants over Finite Runs (DER-14852)

Layer: operational specification of finite client-contract checks connecting `Reasoning.ClaimTerms`
(`DER-13000`) and `WitnessedDifference.EngineReasoningGates` (`DER-14800`). No physical agent
execution, empirical generalization, or cross-rung soundness is claimed outside `S0_lean_core_host`.

Context (`R4`, Stage 9 Problem 3, `PERFECTED` on `S0_lean_core_host`, zero cross-rung bleed):
1. **Verified Local Elevation (`elevateClaim`, `elevationAllowed`, `claims_raised_without_local_check_zero`):**
   Elevating a claim status to `derivedWithLocalReceipt` requires `localCheckPassed = true`,
   non-empty `holdsOn`, valid `ClaimTerms.nodeOk` on the spliced book, and a digest-matching
   `CheckerReceipt` bound to `(claimId, statementTag, holdsOn, recordTag, scopeTag, checkerId)`.
2. **Total Outcome & Exhaustion Accounting (`batchAccountedBool`, `total_accounting_closed_plus_abstained_eq_total`,
   `zero_silent_runs_of_batchAccounted`, `exhaustion_never_verifiedRefutation`):**
   Every run terminates as `closedWithReceipt` or `abstained (.verifiedRefutation | .exhaustion)`;
   `silent` runs fail validation, `exhaustion` is strictly distinct from `verifiedRefutation`, and
   cost per closed problem is non-negative (`Nat`) with exact zero-safe `Option Nat` division.
3. **Frozen Held-Out Non-Leakage (`HeldOutDisjoint`, `heldOutDisjointBool_iff_heldOutDisjoint`):**
   Held-out obligation identifiers must be disjoint from both the adaptive pool and all
   adaptive/selection-touched identifiers (`0` leaked identifiers).
4. **Explicit Woland Checker Separation (`evalWolandAudit`, `woland_separation_of_accepted`):**
   Auditing proposals requires `omegaCheckerId ≠ wolandCheckerId` (refusing `.sharedCheckerId`)
   and exact proposal count accounting `proposalsFaithful + proposalsRefuted = proposalsChecked`,
   aligning directly with `EngineReasoningGates.evalWolandCrossGate`.
5. **Bounded Controls & Stage 9 `32`-Obligation Reference Fixtures:**
   Kernel-decided checks matching the `32 = 16 + 16` obligation partition (`6` closed, `26`
   abstained with `4` verified refutations and `22` exhaustions, `0` silent, `0` unverified
   elevations, `3_300_000` total microdollars / `550_000` per closed, `4 = 2 + 2` PFP tally)
   paired with refusal controls for each contract violation class.

Terms used: `S0_lean_core_host`.
-/

set_option autoImplicit false

namespace WitnessedDifference.SwarmClaimLedgerContract

open OmegaCodex.Reasoning
open WitnessedDifference.EngineReasoningGates

/-! ## 1. Claim Status Elevation and Local Receipt Binding -/

/-- Lifecycle bucket of a candidate claim in a swarm client ledger run. -/
inductive SwarmClaimStatus where
  | owed
  | abstained
  | derivedWithLocalReceipt
  deriving DecidableEq, Repr

/-- Ledger entry for a single swarm claim paired with local receipt and `ClaimTerms` node. -/
structure SwarmClaimRecord where
  claimId : Nat
  statementTag : Nat
  status : SwarmClaimStatus
  holdsOn : List Nat
  recordTag : Nat
  scopeTag : Nat
  checkerId : Nat
  receiptOpt : Option CheckerReceipt
  claimNode : ClaimTerms.Node
  newLinks : List ClaimTerms.Link
  localCheckPassed : Bool
  deriving Repr

/-- Boolean guard required before any `SwarmClaimRecord` may hold `derivedWithLocalReceipt`. -/
def elevationAllowed (baseBook : ClaimTerms.Book) (rec : SwarmClaimRecord) : Bool :=
  rec.localCheckPassed &&
  !rec.holdsOn.isEmpty &&
  (rec.holdsOn == rec.claimNode.holdsOn) &&
  (rec.claimNode.id == rec.claimId) &&
  (rec.claimNode.bucket == .derived) &&
  ClaimTerms.nodeOk (ClaimTerms.splice baseBook [rec.claimNode] rec.newLinks) rec.claimNode &&
  match rec.receiptOpt with
  | none => false
  | some r =>
      (r.boundClaimId == rec.claimId) &&
      (r.boundStatementTag == rec.statementTag) &&
      (r.boundHoldsOn == rec.holdsOn) &&
      (r.boundRecordTag == rec.recordTag) &&
      (r.boundScopeTag == rec.scopeTag) &&
      (r.checkerId == rec.checkerId) &&
      (r.receiptDigest ==
        computeClaimDigest rec.claimId rec.statementTag rec.holdsOn rec.recordTag rec.scopeTag) &&
      (rec.claimNode.receipt == some r.receiptDigest)

/-- Deterministic gate attempting to elevate a claim to `derivedWithLocalReceipt`. -/
def elevateClaim (baseBook : ClaimTerms.Book) (claimId statementTag : Nat)
    (holdsOn : List Nat) (recordTag scopeTag checkerId : Nat)
    (receiptOpt : Option CheckerReceipt) (newLinks : List ClaimTerms.Link)
    (localCheckPassed : Bool) : GateVerdict SwarmClaimRecord (GateRefusalReceipt Nat) :=
  let receiptDigestOpt := receiptOpt.map (·.receiptDigest)
  let node : ClaimTerms.Node :=
    { id := claimId, bucket := .derived, holdsOn := holdsOn, receipt := receiptDigestOpt }
  if !localCheckPassed then
    .refused (mkRefusalReceipt .determinationCustody .missingReceipt claimId checkerId holdsOn claimId)
  else if holdsOn.isEmpty then
    .refused (mkRefusalReceipt .determinationCustody .emptyTerms claimId checkerId holdsOn claimId)
  else
    match receiptOpt with
    | none =>
        .refused (mkRefusalReceipt .determinationCustody .missingReceipt claimId checkerId holdsOn claimId)
    | some r =>
        let digest := computeClaimDigest claimId statementTag holdsOn recordTag scopeTag
        if !(r.boundClaimId == claimId &&
             r.boundStatementTag == statementTag &&
             r.boundHoldsOn == holdsOn &&
             r.boundRecordTag == recordTag &&
             r.boundScopeTag == scopeTag &&
             r.checkerId == checkerId &&
             r.receiptDigest == digest) then
          .refused (mkRefusalReceipt .determinationCustody .claimDigestMismatch claimId checkerId holdsOn claimId)
        else if !ClaimTerms.nodeOk (ClaimTerms.splice baseBook [node] newLinks) node then
          .refused (mkRefusalReceipt .determinationCustody .bookTermsInvalid claimId checkerId holdsOn claimId)
        else
          .accepted
            { claimId := claimId
              statementTag := statementTag
              status := .derivedWithLocalReceipt
              holdsOn := holdsOn
              recordTag := recordTag
              scopeTag := scopeTag
              checkerId := checkerId
              receiptOpt := some r
              claimNode := node
              newLinks := newLinks
              localCheckPassed := true }

theorem elevateClaim_accepted_spec {baseBook : ClaimTerms.Book} {claimId statementTag : Nat}
    {holdsOn : List Nat} {recordTag scopeTag checkerId : Nat}
    {receiptOpt : Option CheckerReceipt} {newLinks : List ClaimTerms.Link}
    {localCheckPassed : Bool} {out : SwarmClaimRecord}
    (hacc : elevateClaim baseBook claimId statementTag holdsOn recordTag scopeTag checkerId
      receiptOpt newLinks localCheckPassed = .accepted out) :
    localCheckPassed = true ∧
    out.status = .derivedWithLocalReceipt ∧
    out.localCheckPassed = true ∧
    (!holdsOn.isEmpty) = true ∧
    elevationAllowed baseBook out = true ∧
    ∃ r : CheckerReceipt,
      receiptOpt = some r ∧
      out.receiptOpt = some r ∧
      r.boundClaimId = claimId ∧
      r.boundStatementTag = statementTag ∧
      r.boundHoldsOn = holdsOn ∧
      r.boundRecordTag = recordTag ∧
      r.boundScopeTag = scopeTag ∧
      r.checkerId = checkerId ∧
      r.receiptDigest = computeClaimDigest claimId statementTag holdsOn recordTag scopeTag ∧
      ClaimTerms.nodeOk (ClaimTerms.splice baseBook [out.claimNode] out.newLinks) out.claimNode = true := by
  cases hl : localCheckPassed with
  | false =>
      have href : elevateClaim baseBook claimId statementTag holdsOn recordTag scopeTag checkerId
          receiptOpt newLinks false =
          .refused (mkRefusalReceipt .determinationCustody .missingReceipt claimId checkerId holdsOn claimId) := rfl
      rw [hl, href] at hacc
      cases hacc
  | true =>
      subst hl
      cases he : holdsOn.isEmpty with
      | true =>
          have href : elevateClaim baseBook claimId statementTag holdsOn recordTag scopeTag checkerId
              receiptOpt newLinks true =
              .refused (mkRefusalReceipt .determinationCustody .emptyTerms claimId checkerId holdsOn claimId) := by
            unfold elevateClaim
            rw [if_neg (by decide), if_pos he]
          rw [href] at hacc
          cases hacc
      | false =>
          cases hr : receiptOpt with
          | none =>
              have href : elevateClaim baseBook claimId statementTag holdsOn recordTag scopeTag checkerId
                  none newLinks true =
                  .refused (mkRefusalReceipt .determinationCustody .missingReceipt claimId checkerId holdsOn claimId) := by
                unfold elevateClaim
                rw [if_neg (by decide), if_neg (by rw [he]; decide)]
              rw [hr, href] at hacc
              cases hacc
          | some r =>
              subst hr
              cases hbind :
                  (r.boundClaimId == claimId &&
                   r.boundStatementTag == statementTag &&
                   r.boundHoldsOn == holdsOn &&
                   r.boundRecordTag == recordTag &&
                   r.boundScopeTag == scopeTag &&
                   r.checkerId == checkerId &&
                   r.receiptDigest == computeClaimDigest claimId statementTag holdsOn recordTag scopeTag) with
              | false =>
                  have href : elevateClaim baseBook claimId statementTag holdsOn recordTag scopeTag checkerId
                      (some r) newLinks true =
                      .refused (mkRefusalReceipt .determinationCustody .claimDigestMismatch claimId checkerId holdsOn claimId) := by
                    unfold elevateClaim
                    rw [if_neg (by decide), if_neg (by rw [he]; decide)]
                    change (if !(r.boundClaimId == claimId &&
                          r.boundStatementTag == statementTag &&
                          r.boundHoldsOn == holdsOn &&
                          r.boundRecordTag == recordTag &&
                          r.boundScopeTag == scopeTag &&
                          r.checkerId == checkerId &&
                          r.receiptDigest == computeClaimDigest claimId statementTag holdsOn recordTag scopeTag) then _ else _) = _
                    rw [if_pos (by rw [hbind]; decide)]
                  rw [href] at hacc
                  cases hacc
              | true =>
                  cases hnok : ClaimTerms.nodeOk
                      (ClaimTerms.splice baseBook
                        [{ id := claimId, bucket := .derived, holdsOn := holdsOn, receipt := some r.receiptDigest }]
                        newLinks)
                      { id := claimId, bucket := .derived, holdsOn := holdsOn, receipt := some r.receiptDigest } with
                  | false =>
                      have href : elevateClaim baseBook claimId statementTag holdsOn recordTag scopeTag checkerId
                          (some r) newLinks true =
                          .refused (mkRefusalReceipt .determinationCustody .bookTermsInvalid claimId checkerId holdsOn claimId) := by
                        unfold elevateClaim
                        rw [if_neg (by decide), if_neg (by rw [he]; decide)]
                        rw [Option.map_some]
                        change (if !(r.boundClaimId == claimId &&
                              r.boundStatementTag == statementTag &&
                              r.boundHoldsOn == holdsOn &&
                              r.boundRecordTag == recordTag &&
                              r.boundScopeTag == scopeTag &&
                              r.checkerId == checkerId &&
                              r.receiptDigest == computeClaimDigest claimId statementTag holdsOn recordTag scopeTag) then _
                            else if !ClaimTerms.nodeOk (ClaimTerms.splice baseBook _ newLinks) _ then _ else _) = _
                        rw [if_neg (by rw [hbind]; decide), if_pos (by rw [hnok]; decide)]
                      rw [href] at hacc
                      cases hacc
                  | true =>
                      let node : ClaimTerms.Node :=
                        { id := claimId, bucket := .derived, holdsOn := holdsOn, receipt := some r.receiptDigest }
                      have hok : elevateClaim baseBook claimId statementTag holdsOn recordTag scopeTag checkerId
                          (some r) newLinks true =
                          .accepted
                            { claimId := claimId
                              statementTag := statementTag
                              status := .derivedWithLocalReceipt
                              holdsOn := holdsOn
                              recordTag := recordTag
                              scopeTag := scopeTag
                              checkerId := checkerId
                              receiptOpt := some r
                              claimNode := node
                              newLinks := newLinks
                              localCheckPassed := true } := by
                        unfold elevateClaim
                        rw [if_neg (by decide), if_neg (by rw [he]; decide)]
                        rw [Option.map_some]
                        change (if !(r.boundClaimId == claimId &&
                              r.boundStatementTag == statementTag &&
                              r.boundHoldsOn == holdsOn &&
                              r.boundRecordTag == recordTag &&
                              r.boundScopeTag == scopeTag &&
                              r.checkerId == checkerId &&
                              r.receiptDigest == computeClaimDigest claimId statementTag holdsOn recordTag scopeTag) then _
                            else if !ClaimTerms.nodeOk (ClaimTerms.splice baseBook [node] newLinks) node then _ else _) = _
                        rw [if_neg (by rw [hbind]; decide), if_neg (by rw [hnok]; decide)]
                      rw [hok] at hacc
                      cases hacc
                      simp only [Bool.and_eq_true, beq_iff_eq] at hbind
                      obtain ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩ := hbind
                      have helev : elevationAllowed baseBook
                          { claimId := claimId
                            statementTag := statementTag
                            status := .derivedWithLocalReceipt
                            holdsOn := holdsOn
                            recordTag := recordTag
                            scopeTag := scopeTag
                            checkerId := checkerId
                            receiptOpt := some r
                            claimNode := node
                            newLinks := newLinks
                            localCheckPassed := true } = true := by
                        unfold elevationAllowed
                        dsimp only [node]
                        have ha : (r.boundClaimId == claimId) = true := beq_iff_eq.mpr h1
                        have hb : (r.boundStatementTag == statementTag) = true := beq_iff_eq.mpr h2
                        have hc : (r.boundHoldsOn == holdsOn) = true := beq_iff_eq.mpr h3
                        have hd : (r.boundRecordTag == recordTag) = true := beq_iff_eq.mpr h4
                        have he' : (r.boundScopeTag == scopeTag) = true := beq_iff_eq.mpr h5
                        have hf : (r.checkerId == checkerId) = true := beq_iff_eq.mpr h6
                        have hg : (r.receiptDigest == computeClaimDigest claimId statementTag holdsOn recordTag scopeTag) = true :=
                          beq_iff_eq.mpr h7
                        have hhs : (holdsOn == holdsOn) = true := beq_iff_eq.mpr rfl
                        have hid : (claimId == claimId) = true := beq_iff_eq.mpr rfl
                        have hrc : (some r.receiptDigest == some r.receiptDigest) = true := beq_iff_eq.mpr rfl
                        rw [he, hnok, ha, hb, hc, hd, he', hf, hg, hhs, hid, hrc]
                        rfl
                      exact ⟨rfl, rfl, rfl, rfl, helev,
                        ⟨r, rfl, rfl, h1, h2, h3, h4, h5, h6, h7, hnok⟩⟩

theorem elevateClaim_without_localCheck_refused (baseBook : ClaimTerms.Book)
    (claimId statementTag : Nat) (holdsOn : List Nat) (recordTag scopeTag checkerId : Nat)
    (receiptOpt : Option CheckerReceipt) (newLinks : List ClaimTerms.Link) :
    (elevateClaim baseBook claimId statementTag holdsOn recordTag scopeTag checkerId
      receiptOpt newLinks false).isRefused = true := by
  unfold elevateClaim
  rfl

theorem elevateClaim_missing_receipt_refused (baseBook : ClaimTerms.Book)
    (claimId statementTag : Nat) (holdsOn : List Nat) (recordTag scopeTag checkerId : Nat)
    (newLinks : List ClaimTerms.Link) (localCheckPassed : Bool) :
    (elevateClaim baseBook claimId statementTag holdsOn recordTag scopeTag checkerId
      none newLinks localCheckPassed).isRefused = true := by
  unfold elevateClaim
  cases localCheckPassed <;> cases holdsOn.isEmpty <;> rfl

theorem elevateClaim_changed_statement_refused (baseBook : ClaimTerms.Book)
    (claimId s1 s2 : Nat) (hs : s1 ≠ s2) (holdsOn : List Nat)
    (recordTag scopeTag checkerId : Nat) (newLinks : List ClaimTerms.Link)
    (localCheckPassed : Bool) :
    let r := mintCheckerReceipt checkerId claimId s1 holdsOn recordTag scopeTag
    (elevateClaim baseBook claimId s2 holdsOn recordTag scopeTag checkerId
      (some r) newLinks localCheckPassed).isRefused = true := by
  intro r
  cases h : elevateClaim baseBook claimId s2 holdsOn recordTag scopeTag checkerId
      (some r) newLinks localCheckPassed with
  | refused _ => rfl
  | accepted out =>
      exfalso
      obtain ⟨_, _, _, _, _, r', hr', _, _, hst, _, _, _, _, _⟩ := elevateClaim_accepted_spec h
      injection hr' with hr_eq
      rw [← hr_eq] at hst
      exact hs hst

/-- Ledger validity predicate: every entry claiming `derivedWithLocalReceipt` passes `elevationAllowed`. -/
def ledgerValidBool (baseBook : ClaimTerms.Book) (recs : List SwarmClaimRecord) : Bool :=
  recs.all (fun rec => (rec.status != .derivedWithLocalReceipt) || elevationAllowed baseBook rec)

theorem ledgerValidBool_record {baseBook : ClaimTerms.Book} {recs : List SwarmClaimRecord}
    (hval : ledgerValidBool baseBook recs = true) {rec : SwarmClaimRecord} (hm : rec ∈ recs)
    (hst : rec.status = .derivedWithLocalReceipt) :
    elevationAllowed baseBook rec = true := by
  have hall := List.all_eq_true.mp hval rec hm
  rw [hst] at hall
  simp at hall
  exact hall

theorem filter_nil_of_all_false {α : Type} (p : α → Bool) :
    ∀ (xs : List α), (∀ x ∈ xs, p x = false) → xs.filter p = []
  | [], _ => rfl
  | x :: xs, hall => by
      have hx := hall x (List.Mem.head _)
      rw [List.filter_cons, if_neg (by rw [hx]; decide)]
      exact filter_nil_of_all_false p xs (fun y hy => hall y (List.Mem.tail _ hy))

/-- **Zero Unverified Status Elevations:** In any ledger passing `ledgerValidBool`, zero claims
    carry `derivedWithLocalReceipt` without `localCheckPassed = true` or without a `CheckerReceipt`. -/
theorem claims_raised_without_local_check_zero {baseBook : ClaimTerms.Book}
    {recs : List SwarmClaimRecord} (hval : ledgerValidBool baseBook recs = true) :
    (recs.filter (fun rec => (rec.status == .derivedWithLocalReceipt) && !rec.localCheckPassed)).length = 0 ∧
    (recs.filter (fun rec => (rec.status == .derivedWithLocalReceipt) && rec.receiptOpt.isNone)).length = 0 := by
  constructor
  · have hnil : recs.filter (fun rec => (rec.status == .derivedWithLocalReceipt) && !rec.localCheckPassed) = [] := by
      apply filter_nil_of_all_false
      intro rec hm
      cases hst : rec.status with
      | owed => rfl
      | abstained => rfl
      | derivedWithLocalReceipt =>
          have helev := ledgerValidBool_record hval hm hst
          unfold elevationAllowed at helev
          simp only [Bool.and_eq_true] at helev
          rw [helev.1.1.1.1.1.1]
          rfl
    rw [hnil]
    rfl
  · have hnil : recs.filter (fun rec => (rec.status == .derivedWithLocalReceipt) && rec.receiptOpt.isNone) = [] := by
      apply filter_nil_of_all_false
      intro rec hm
      cases hst : rec.status with
      | owed => rfl
      | abstained => rfl
      | derivedWithLocalReceipt =>
          have helev := ledgerValidBool_record hval hm hst
          unfold elevationAllowed at helev
          simp only [Bool.and_eq_true] at helev
          cases hr : rec.receiptOpt with
          | none =>
              have h2 := helev.2
              rw [hr] at h2
              cases h2
          | some _ =>
              rfl
    rw [hnil]
    rfl

/-! ## 2. Total Accounting, Exhaustion Non-Inflation, and Cost Accounting -/

/-- Exact partition of abstention reasons: `exhaustion` is structurally disjoint from `verifiedRefutation`. -/
inductive AbstentionKind where
  | verifiedRefutation
  | exhaustion
  deriving DecidableEq, Repr

/-- Outcome of a single swarm execution on an obligation. -/
inductive RawRunOutcome where
  | closedWithReceipt
  | abstained (kind : AbstentionKind)
  | silent
  deriving DecidableEq, Repr

/-- Per-obligation accounting row in a finite swarm batch. -/
structure BatchOutcome where
  obligationId : Nat
  outcome : RawRunOutcome
  costMicrodollars : Nat
  hasLocalReceipt : Bool
  claimsLaterRefuted : Nat
  deriving DecidableEq, Repr

def isClosedOutcome : RawRunOutcome → Bool
  | .closedWithReceipt => true
  | _ => false

def isAbstainedOutcome : RawRunOutcome → Bool
  | .abstained _ => true
  | _ => false

def isVerifiedRefutationOutcome : RawRunOutcome → Bool
  | .abstained .verifiedRefutation => true
  | _ => false

def isExhaustionOutcome : RawRunOutcome → Bool
  | .abstained .exhaustion => true
  | _ => false

def isSilentOutcome : RawRunOutcome → Bool
  | .silent => true
  | _ => false

theorem exhaustion_never_verifiedRefutation (o : RawRunOutcome)
    (hexh : isExhaustionOutcome o = true) :
    isVerifiedRefutationOutcome o = false ∧ o ≠ .abstained .verifiedRefutation := by
  cases o with
  | closedWithReceipt => cases hexh
  | silent => cases hexh
  | abstained k =>
      cases k with
      | verifiedRefutation => cases hexh
      | exhaustion => exact ⟨rfl, fun h => by cases h⟩

def closedCount (rows : List BatchOutcome) : Nat :=
  (rows.filter (fun r => isClosedOutcome r.outcome)).length

def abstainedCount (rows : List BatchOutcome) : Nat :=
  (rows.filter (fun r => isAbstainedOutcome r.outcome)).length

def verifiedRefutationCount (rows : List BatchOutcome) : Nat :=
  (rows.filter (fun r => isVerifiedRefutationOutcome r.outcome)).length

def exhaustionCount (rows : List BatchOutcome) : Nat :=
  (rows.filter (fun r => isExhaustionOutcome r.outcome)).length

def silentCount (rows : List BatchOutcome) : Nat :=
  (rows.filter (fun r => isSilentOutcome r.outcome)).length

def totalCostMicrodollars (rows : List BatchOutcome) : Nat :=
  rows.foldl (fun acc r => acc + r.costMicrodollars) 0

def microdollarsPerClosedOpt (rows : List BatchOutcome) : Option Nat :=
  let c := closedCount rows
  if c == 0 then none else some (totalCostMicrodollars rows / c)

/-- Batch accounting validation: zero silent runs and every run carries a receipt. -/
def batchAccountedBool (rows : List BatchOutcome) : Bool :=
  rows.all (fun r => !isSilentOutcome r.outcome && r.hasLocalReceipt)

/-- Distinct-obligation condition, not implied by `batchAccountedBool`:
counts above count rows. A caller needing distinct obligations must
supply this separately. -/
def distinctObligationIds (rows : List BatchOutcome) : Prop :=
  (rows.map BatchOutcome.obligationId).Nodup

theorem batchAccounted_does_not_imply_distinct_obligations :
    ∃ rows : List BatchOutcome,
      batchAccountedBool rows = true ∧ ¬ distinctObligationIds rows := by
  refine ⟨[⟨7, .closedWithReceipt, 0, true, 0⟩,
    ⟨7, .closedWithReceipt, 0, true, 0⟩], rfl, ?_⟩
  simp [distinctObligationIds]

theorem zero_silent_runs_of_batchAccounted {rows : List BatchOutcome}
    (hacc : batchAccountedBool rows = true) :
    silentCount rows = 0 := by
  unfold silentCount
  have hnil : rows.filter (fun r => isSilentOutcome r.outcome) = [] := by
    apply filter_nil_of_all_false
    intro r hm
    have hr := List.all_eq_true.mp hacc r hm
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hr
    exact hr.1
  rw [hnil]
  rfl

theorem silent_run_breaks_batchAccounted {rows : List BatchOutcome} {r : BatchOutcome}
    (hm : r ∈ rows) (hsil : r.outcome = .silent) :
    batchAccountedBool rows = false := by
  cases hb : batchAccountedBool rows with
  | false => rfl
  | true =>
      exfalso
      have hr := List.all_eq_true.mp hb r hm
      rw [hsil] at hr
      cases hr

theorem filter_partition_sum {α : Type} (p q : α → Bool) :
    ∀ (xs : List α), (∀ x ∈ xs, (p x = true ∧ q x = false) ∨ (p x = false ∧ q x = true)) →
      (xs.filter p).length + (xs.filter q).length = xs.length
  | [], _ => rfl
  | x :: xs, hpart => by
      have ih := filter_partition_sum p q xs (fun y hy => hpart y (List.Mem.tail _ hy))
      rw [List.filter_cons, List.filter_cons, List.length_cons]
      rcases hpart x (List.Mem.head _) with ⟨hp, hq⟩ | ⟨hp, hq⟩
      · rw [if_pos (by rw [hp]), if_neg (by rw [hq]; decide), List.length_cons]
        omega
      · rw [if_neg (by rw [hp]; decide), if_pos (by rw [hq]), List.length_cons]
        omega

/-- **Total Outcome Accounting:** Under `batchAccountedBool`, `closed + abstained = total`
    and `verified_refutations + exhaustion = abstained`. -/
theorem total_accounting_closed_plus_abstained_eq_total {rows : List BatchOutcome}
    (hacc : batchAccountedBool rows = true) :
    closedCount rows + abstainedCount rows = rows.length := by
  unfold closedCount abstainedCount
  apply filter_partition_sum
  intro r hm
  have hr := List.all_eq_true.mp hacc r hm
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hr
  cases ho : r.outcome with
  | closedWithReceipt => exact Or.inl ⟨rfl, rfl⟩
  | abstained k => exact Or.inr ⟨rfl, rfl⟩
  | silent =>
      have h1 := hr.1
      rw [ho] at h1
      cases h1

private theorem filter_cons_true {α : Type} (p : α → Bool) (x : α) (xs : List α)
    (hx : p x = true) : (x :: xs).filter p = x :: xs.filter p := by
  rw [List.filter_cons, if_pos hx]

private theorem filter_cons_false {α : Type} (p : α → Bool) (x : α) (xs : List α)
    (hx : p x = false) : (x :: xs).filter p = xs.filter p := by
  rw [List.filter_cons, if_neg (by rw [hx]; decide)]

theorem total_accounting_abstention_split {rows : List BatchOutcome}
    (hacc : batchAccountedBool rows = true) :
    verifiedRefutationCount rows + exhaustionCount rows = abstainedCount rows := by
  have hrec : ∀ xs : List BatchOutcome, batchAccountedBool xs = true →
      verifiedRefutationCount xs + exhaustionCount xs = abstainedCount xs := by
    intro xs hxs
    induction xs with
    | nil => rfl
    | cons r rs ih =>
        have hrs : batchAccountedBool rs = true := by
          apply List.all_eq_true.mpr
          intro x hx
          exact List.all_eq_true.mp hxs x (List.Mem.tail _ hx)
        have ih' := ih hrs
        have hr := List.all_eq_true.mp hxs r (List.Mem.head _)
        simp only [Bool.and_eq_true, Bool.not_eq_true'] at hr
        unfold verifiedRefutationCount exhaustionCount abstainedCount at ih' ⊢
        cases ho : r.outcome with
        | closedWithReceipt =>
            rw [filter_cons_false _ _ _ (by rw [ho]; rfl),
                filter_cons_false _ _ _ (by rw [ho]; rfl),
                filter_cons_false _ _ _ (by rw [ho]; rfl)]
            exact ih'
        | silent =>
            have h1 := hr.1; rw [ho] at h1; cases h1
        | abstained k =>
            cases k with
            | verifiedRefutation =>
                rw [filter_cons_true _ _ _ (by rw [ho]; rfl),
                    filter_cons_false _ _ _ (by rw [ho]; rfl),
                    filter_cons_true _ _ _ (by rw [ho]; rfl),
                    List.length_cons, List.length_cons]
                omega
            | exhaustion =>
                rw [filter_cons_false _ _ _ (by rw [ho]; rfl),
                    filter_cons_true _ _ _ (by rw [ho]; rfl),
                    filter_cons_true _ _ _ (by rw [ho]; rfl),
                    List.length_cons, List.length_cons]
                omega
  exact hrec rows hacc

theorem microdollarsPerClosedOpt_zero (rows : List BatchOutcome) (hz : closedCount rows = 0) :
    microdollarsPerClosedOpt rows = none := by
  unfold microdollarsPerClosedOpt
  rw [hz]
  rfl

theorem microdollarsPerClosedOpt_pos {rows : List BatchOutcome} (hpos : 0 < closedCount rows) :
    microdollarsPerClosedOpt rows = some (totalCostMicrodollars rows / closedCount rows) := by
  unfold microdollarsPerClosedOpt
  rw [if_neg (by intro h; have h0 := beq_iff_eq.mp h; omega)]

/-! ## 3. Frozen Held-Out Non-Leakage -/

/-- Partition of obligation identifiers into adaptive training pool, held-out evaluation pool,
    and adaptive/selection touched identifiers. -/
structure HeldOutPartition where
  adaptivePoolIds : List Nat
  heldOutIds : List Nat
  adaptiveTouchedIds : List Nat
  deriving DecidableEq, Repr

/-- Proposition asserting zero overlap between `heldOutIds` and both adaptive/touched IDs. -/
def HeldOutDisjoint (p : HeldOutPartition) : Prop :=
  (∀ x ∈ p.heldOutIds, x ∉ p.adaptivePoolIds) ∧
  (∀ x ∈ p.heldOutIds, x ∉ p.adaptiveTouchedIds)

/-- Executable Boolean decider for `HeldOutDisjoint`. -/
def heldOutDisjointBool (p : HeldOutPartition) : Bool :=
  p.heldOutIds.all (fun x => !p.adaptivePoolIds.contains x && !p.adaptiveTouchedIds.contains x)

theorem heldOutDisjointBool_iff_heldOutDisjoint (p : HeldOutPartition) :
    heldOutDisjointBool p = true ↔ HeldOutDisjoint p := by
  unfold heldOutDisjointBool HeldOutDisjoint
  rw [List.all_eq_true]
  constructor
  · intro hall
    refine ⟨fun x hx hm => ?_, fun x hx hm => ?_⟩
    · have hc := hall x hx
      simp only [Bool.and_eq_true, Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not] at hc
      exact hc.1 hm
    · have hc := hall x hx
      simp only [Bool.and_eq_true, Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not] at hc
      exact hc.2 hm
  · rintro ⟨h1, h2⟩ x hx
    simp only [Bool.and_eq_true, Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not]
    exact ⟨h1 x hx, h2 x hx⟩

theorem heldOut_non_leakage_of_disjoint {p : HeldOutPartition}
    (hdisj : heldOutDisjointBool p = true) :
    (p.heldOutIds.filter (fun x => p.adaptivePoolIds.contains x || p.adaptiveTouchedIds.contains x)).length = 0 := by
  have hnil : p.heldOutIds.filter
      (fun x => p.adaptivePoolIds.contains x || p.adaptiveTouchedIds.contains x) = [] := by
    apply filter_nil_of_all_false
    intro x hx
    have hspec := (heldOutDisjointBool_iff_heldOutDisjoint p).mp hdisj
    cases h1 : p.adaptivePoolIds.contains x with
    | true => exact absurd (List.contains_iff_mem.mp h1) (hspec.1 x hx)
    | false =>
        cases h2 : p.adaptiveTouchedIds.contains x with
        | true => exact absurd (List.contains_iff_mem.mp h2) (hspec.2 x hx)
        | false => rfl
  rw [hnil]
  rfl

theorem heldOut_leakage_refused {p : HeldOutPartition} {x : Nat} (hx : x ∈ p.heldOutIds)
    (hleaked : x ∈ p.adaptivePoolIds ∨ x ∈ p.adaptiveTouchedIds) :
    heldOutDisjointBool p = false := by
  cases hb : heldOutDisjointBool p with
  | false => rfl
  | true =>
      exfalso
      have hspec := (heldOutDisjointBool_iff_heldOutDisjoint p).mp hb
      rcases hleaked with h1 | h2
      · exact hspec.1 x hx h1
      · exact hspec.2 x hx h2

/-! ## 4. Explicit Woland Checker Separation -/

/-- PFP / Woland cross-audit tally paired with explicit checker identities. -/
structure WolandAuditReport where
  omegaCheckerId : Nat
  wolandCheckerId : Nat
  proposalsChecked : Nat
  proposalsFaithful : Nat
  proposalsRefuted : Nat
  deriving DecidableEq, Repr

/-- Executable gate enforcing `omegaCheckerId ≠ wolandCheckerId` and exact proposal tally. -/
def evalWolandAudit (rep : WolandAuditReport) :
    GateVerdict WolandAuditReport (GateRefusalReceipt Nat) :=
  if rep.omegaCheckerId == rep.wolandCheckerId then
    .refused (mkRefusalReceipt .determinationCustody .sharedCheckerId
      0 rep.wolandCheckerId [0] rep.omegaCheckerId)
  else if rep.proposalsFaithful + rep.proposalsRefuted != rep.proposalsChecked then
    .refused (mkRefusalReceipt .determinationCustody .bookTermsInvalid
      0 rep.wolandCheckerId [0] (rep.proposalsFaithful + rep.proposalsRefuted))
  else
    .accepted rep

theorem woland_separation_of_accepted {rep : WolandAuditReport}
    (hacc : (evalWolandAudit rep).isAccepted = true) :
    rep.omegaCheckerId ≠ rep.wolandCheckerId ∧
    rep.proposalsFaithful + rep.proposalsRefuted = rep.proposalsChecked := by
  unfold evalWolandAudit at hacc
  by_cases hsame : (rep.omegaCheckerId == rep.wolandCheckerId) = true
  · rw [if_pos hsame] at hacc
    cases hacc
  · rw [if_neg hsame] at hacc
    by_cases hsum : (rep.proposalsFaithful + rep.proposalsRefuted != rep.proposalsChecked) = true
    · rw [if_pos hsum] at hacc
      cases hacc
    · rw [if_neg hsum] at hacc
      have hne : rep.omegaCheckerId ≠ rep.wolandCheckerId := fun h => hsame (beq_iff_eq.mpr h)
      have heq : rep.proposalsFaithful + rep.proposalsRefuted = rep.proposalsChecked := by
        cases hb : (rep.proposalsFaithful + rep.proposalsRefuted == rep.proposalsChecked) with
        | true => exact beq_iff_eq.mp hb
        | false =>
            exfalso
            apply hsum
            simp [bne, hb]
      exact ⟨hne, heq⟩

theorem woland_shared_checker_refused {rep : WolandAuditReport}
    (hsame : rep.omegaCheckerId = rep.wolandCheckerId) :
    (evalWolandAudit rep).isRefused = true := by
  unfold evalWolandAudit
  rw [if_pos (beq_iff_eq.mpr hsame)]
  rfl

theorem woland_cross_gate_shared_id_refused {n : Nat} {R : Type} [DecidableEq R]
    (sub : EngineClaimSubmission n R) (cert : DeterminationCustodyCert)
    (hok : evalDeterminationCustodyGate sub = .accepted cert) :
    (evalWolandCrossGate cert.checkerId sub).isRefused = true :=
  evalWolandCrossGate_refuses_shared_id sub cert hok

/-! ## 5. Stage 9 Reference Contract Fixtures and Negative Controls -/

/-- Canonical `32 = 16 + 16` obligation ID partition from the frozen Stage 9 manifest. -/
def stage9Partition32 : HeldOutPartition :=
  { adaptivePoolIds := [20, 44, 38, 19, 59, 47, 23, 21, 27, 52, 58, 10301, 11000, 11002, 50, 4378]
    heldOutIds := [201, 200, 36, 43, 49, 28, 350, 51, 53, 119, 9, 61, 10309, 121, 204, 3009]
    adaptiveTouchedIds := [20, 44, 38, 19, 47, 23, 21, 27, 10301, 11000, 11002, 4378] }

/-- Leaky partition control where held-out ID `119` enters `adaptiveTouchedIds`. -/
def leakyPartitionControl : HeldOutPartition :=
  { stage9Partition32 with adaptiveTouchedIds := 119 :: stage9Partition32.adaptiveTouchedIds }

def mkBatchRows (startId count : Nat) (out : RawRunOutcome) (costEach : Nat) : List BatchOutcome :=
  (List.range count).map (fun i =>
    { obligationId := startId + i
      outcome := out
      costMicrodollars := costEach
      hasLocalReceipt := out != .silent
      claimsLaterRefuted := 0 })

/-- Stage 9 bounded `32`-obligation run metrics fixture:
    `6` closed (`550_000` microdollars per closed = `3_300_000` total), `4` verified refutations,
    `22` exhaustion abstentions (`26` total abstained), `0` silent runs. -/
def stage9Batch32Fixture : List BatchOutcome :=
  mkBatchRows 100 6 .closedWithReceipt 550000 ++
  mkBatchRows 200 4 (.abstained .verifiedRefutation) 0 ++
  mkBatchRows 300 22 (.abstained .exhaustion) 0

def silentBatchControl : List BatchOutcome :=
  { obligationId := 999, outcome := .silent, costMicrodollars := 0, hasLocalReceipt := false, claimsLaterRefuted := 0 } ::
    stage9Batch32Fixture

def stage9WolandAuditFixture : WolandAuditReport :=
  { omegaCheckerId := 101
    wolandCheckerId := 202
    proposalsChecked := 4
    proposalsFaithful := 2
    proposalsRefuted := 2 }

def sharedCheckerAuditControl : WolandAuditReport :=
  { stage9WolandAuditFixture with wolandCheckerId := 101 }

theorem stage9_partition32_valid :
    stage9Partition32.adaptivePoolIds.length = 16 ∧
    stage9Partition32.heldOutIds.length = 16 ∧
    stage9Partition32.adaptivePoolIds.length + stage9Partition32.heldOutIds.length = 32 ∧
    heldOutDisjointBool stage9Partition32 = true ∧
    heldOutDisjointBool leakyPartitionControl = false := by
  decide

theorem stage9_batch32_contract_exact :
    stage9Batch32Fixture.length = 32 ∧
    batchAccountedBool stage9Batch32Fixture = true ∧
    closedCount stage9Batch32Fixture = 6 ∧
    abstainedCount stage9Batch32Fixture = 26 ∧
    verifiedRefutationCount stage9Batch32Fixture = 4 ∧
    exhaustionCount stage9Batch32Fixture = 22 ∧
    silentCount stage9Batch32Fixture = 0 ∧
    totalCostMicrodollars stage9Batch32Fixture = 3300000 ∧
    microdollarsPerClosedOpt stage9Batch32Fixture = some 550000 ∧
    batchAccountedBool silentBatchControl = false := by
  decide

theorem stage9_woland_and_elevation_controls :
    (evalWolandAudit stage9WolandAuditFixture).isAccepted = true ∧
    (evalWolandAudit sharedCheckerAuditControl).isRefused = true ∧
    (elevateClaim ClaimTerms.base 9001 1 [100] 10 20 101 none [⟨1, 9001⟩] false).isRefused = true ∧
    (elevateClaim ClaimTerms.base 9001 1 [100] 10 20 101
      (some (mintCheckerReceipt 101 9001 1 [100] 10 20)) [⟨1, 9001⟩] false).isRefused = true ∧
    (elevateClaim ClaimTerms.base 9001 1 [100] 10 20 101
      (some (mintCheckerReceipt 101 9001 1 [100] 10 20)) [⟨1, 9001⟩] true).isAccepted = true ∧
    (elevateClaim ClaimTerms.base 9001 2 [100] 10 20 101
      (some (mintCheckerReceipt 101 9001 1 [100] 10 20)) [⟨1, 9001⟩] true).isRefused = true := by
  decide

end WitnessedDifference.SwarmClaimLedgerContract
