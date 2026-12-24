import Init

/-!
Preregistered Tabletop Commitment-Seal, `IssuedSchedule` Row-Digest Custody & Gate Calculus (`M5-Harness`).

Consolidated from verified off-context swarm certificates (`evidence/m5_tabletop_seal_harness_swarm_receipt.json`)
and hardened for Wave-1 review (`#521` & `#524` `P1`, regressions `R1`–`R7`):
- Proposer (`01_proposer_fugu_ultra`, `fugu:fugu-ultra`, `resp-b6462ec82ffc`,
  `sha256:f48c888dbc3d5ec83fd5029156bac84aabbfee1127ee23ebe53134a5947323d6`)
- Opponent (`02_opponent_openai_frontier`, `openai:gpt-6.2-sol`, `resp_0b47cc5a10e546aa016b0380b7653c87d2a75421752842336f`,
  `sha256:ab2f96d8fad9b2198a039342def05d4df9bd9b689f4104d3873ecd71a4d99366`)

Scope on declared terms (`Terms`, `supplies_terms`, `holds_on`):
- Certifies synthetic custody and hostile-regression checks against a supplied `IssuedSchedule`
  with deterministic row-level `scheduleDigest` recomputation and row-derived arm case sequences.
- Independently hardware/clock-anchored live schedule issuance prior to review remains open.
- Exactly `0` live human trials and `0` live hardware trials are claimed.
-/

namespace Chalmers.PreregisteredTabletopSeal

private theorem band_left {x y : Bool} (h : (x && y) = true) : x = true := by
  cases x <;> cases y <;> first | rfl | exact absurd h (by decide)

private theorem band_right {x y : Bool} (h : (x && y) = true) : y = true := by
  cases x <;> cases y <;> first | rfl | exact absurd h (by decide)

private theorem band_intro {x y : Bool} (hx : x = true) (hy : y = true) :
    (x && y) = true := by
  subst hx
  subst hy
  rfl

private theorem band_false_left {x y : Bool} (h : x = false) : (x && y) = false := by
  subst h
  rfl

private theorem band_false_right {x y : Bool} (h : y = false) : (x && y) = false := by
  subst h
  cases x <;> rfl

private theorem nat_beq_refl : (n : Nat) → Nat.beq n n = true
  | 0 => rfl
  | n + 1 => nat_beq_refl n

/-! ## 1. Protocol Arms, `IssuedSchedule` Row Payloads & Digest Recomputation -/

inductive Answer where
  | yes
  | no
  | cannotTell
  | noticedLater
  deriving DecidableEq

/-- Scheduled response outcome admitted into the trial denominator (`DER-16571` + `AB-PHYS-09`).
Validly pre-review committed `cannotTell` responses are admitted as `.undecidedCannotTell`
(contributing `0` binary hits while remaining in the scheduled denominator `N`). -/
inductive AdmissibleResponse where
  | binary (val : Bool)
  | undecidedCannotTell
  deriving DecidableEq

inductive TrialArm where
  | mOrbPad
  | cRimFresh
  | sd04bShift
  deriving DecidableEq

inductive ProtocolId where
  | qp03
  | ch01
  | sd04b
  deriving DecidableEq

/-- Scheduled rim/access condition for `C-RIM-FRESH` (`CH-01`) rows. -/
inductive RimCondition where
  | liveBright
  | occludedBright
  | occludedDim
  deriving DecidableEq

/-- Typed per-slot issued schedule row carrying exact slot index and arm condition payload. -/
inductive IssuedScheduleRow where
  | orbPadRow (slot : Nat) (h b d : Int)
  | rimFreshRow (slot : Nat) (cond : RimCondition) (wordCode : Nat)
  | sd04bShiftRow (slot : Nat) (forecastTick shiftTick : Nat) (postShiftSign : Int)
  deriving DecidableEq

def rowSlot : IssuedScheduleRow → Nat
  | .orbPadRow sl _ _ _ => sl
  | .rimFreshRow sl _ _ => sl
  | .sd04bShiftRow sl _ _ _ => sl

def armProtocol : TrialArm → ProtocolId
  | .mOrbPad => .qp03
  | .cRimFresh => .ch01
  | .sd04bShift => .sd04b

def answerCode : Answer → Nat
  | .yes => 1
  | .no => 2
  | .cannotTell => 3
  | .noticedLater => 4

def armCode : TrialArm → Nat
  | .mOrbPad => 1
  | .cRimFresh => 2
  | .sd04bShift => 3

def protocolCode : ProtocolId → Nat
  | .qp03 => 1
  | .ch01 => 2
  | .sd04b => 3

def signCode (x : Int) : Nat :=
  if x == -1 then 1 else if x == 1 then 2 else 0

def rimCondCode : RimCondition → Nat
  | .liveBright => 1
  | .occludedBright => 2
  | .occludedDim => 3

def encodeScheduleRow : IssuedScheduleRow → List Nat
  | .orbPadRow sl h b d =>
      [11, sl, signCode h, signCode b, signCode d]
  | .rimFreshRow sl cond wc =>
      [22, sl, rimCondCode cond, wc]
  | .sd04bShiftRow sl ft st ps =>
      [33, sl, ft, st, signCode ps]

def encodeScheduleRows : List IssuedScheduleRow → List Nat
  | [] => []
  | r :: rs => encodeScheduleRow r ++ encodeScheduleRows rs

def encodeNatList (xs : List Nat) : List Nat :=
  xs.length :: xs

/-- Canonical framed word sequence modeling collision-free SHA-256 / HMAC byte digests in `Init`. -/
abbrev DigestWords := List Nat

/-- Canonical framed pre-image tuple for per-slot commitment digest recomputation. -/
def frameCommitmentTuple (scheduleId : Nat) (scheduleDigest : DigestWords) (arm : TrialArm)
    (speaker event blockId slotId commitTick : Nat) (salt : DigestWords) (ans : Answer) :
    List Nat :=
  scheduleId :: armCode arm :: speaker :: event :: blockId :: slotId :: commitTick ::
    answerCode ans :: (encodeNatList scheduleDigest ++ encodeNatList salt)

theorem frameCommitmentTuple_injective_metadata
    {sid : Nat} {sdig : DigestWords} {arm : TrialArm}
    {sp1 ev1 blk1 sl1 tk1 sp2 ev2 blk2 sl2 tk2 : Nat}
    {sa1 sa2 : DigestWords}
    {ans1 ans2 : Answer}
    (h :
      frameCommitmentTuple sid sdig arm sp1 ev1 blk1 sl1 tk1 sa1 ans1 =
      frameCommitmentTuple sid sdig arm sp2 ev2 blk2 sl2 tk2 sa2 ans2) :
    sp1 = sp2 ∧ ev1 = ev2 ∧ blk1 = blk2 ∧ sl1 = sl2 ∧
      tk1 = tk2 ∧ ans1 = ans2 := by
  unfold frameCommitmentTuple at h
  injection h with _ h1
  injection h1 with _ h2
  injection h2 with hsp h3
  injection h3 with hev h4
  injection h4 with hblk h5
  injection h5 with hsl h6
  injection h6 with htk h7
  injection h7 with hans _
  have hans' : ans1 = ans2 := by
    cases ans1 <;> cases ans2 <;> first | rfl | cases hans
  exact ⟨hsp, hev, hblk, hsl, htk, hans'⟩

/-- Deterministic per-slot salt derived from `(scheduleId, scheduleDigest, arm, blockId, speaker, event, slotId)`. -/
def deriveSlotSalt (scheduleId : Nat) (scheduleDigest : DigestWords) (arm : TrialArm)
    (blockId speaker event slotId : Nat) : DigestWords :=
  [10, scheduleId, armCode arm, blockId, speaker, event, slotId] ++ encodeNatList scheduleDigest

/-- Recomputes the commitment digest over the full tuple
`(scheduleId, scheduleDigest, arm, speaker, event, blockId, slotId, commitTick, salt, answer)`. -/
def recomputeCommitmentDigest (scheduleId : Nat) (scheduleDigest : DigestWords) (arm : TrialArm)
    (speaker event blockId slotId commitTick : Nat) (salt : DigestWords) (ans : Answer) : DigestWords :=
  20 :: frameCommitmentTuple scheduleId scheduleDigest arm
    speaker event blockId slotId commitTick salt ans

structure SealAnchorRecord where
  speaker : Nat
  event : Nat
  blockId : Nat
  slotId : Nat
  commitTick : Nat
  salt : DigestWords
  commitmentDigest : DigestWords
  deriving DecidableEq

structure SealedAccount where
  speaker : Nat
  event : Nat
  blockId : Nat
  slotId : Nat
  commitTick : Nat
  reviewTick : Nat
  sealedBeforeReview : Bool
  confirmedAtReadback : Bool
  salt : DigestWords
  commitmentDigest : DigestWords
  answer : Answer
  deriving DecidableEq

/-- Supplied preregistered schedule (`IssuedSchedule`) whose `scheduleDigest` and arm-specific
case sequences are bound directly to `issuedRows`. -/
structure IssuedSchedule where
  scheduleId : Nat
  scheduleDigest : DigestWords
  arm : TrialArm
  protocol : ProtocolId
  expectedSpeaker : Nat
  expectedEvent : Nat
  blockId : Nat
  plannedSlots : Nat
  declaredFallbacks : List Nat
  plannedHeldOutCells : List Nat
  minPairsPerCell : Nat
  plannedReportCells : List Nat
  issuedRows : List IssuedScheduleRow
  deriving DecidableEq

/-- Canonical row-level schedule pre-image covering `(scheduleId, arm, protocol, speaker, event,
blockId, plannedSlots, fallbacks, heldOutCells, minPairsPerCell, reportCells, issuedRows)`. -/
def frameIssuedSchedulePreimage (sched : IssuedSchedule) : DigestWords :=
  [30, sched.scheduleId, armCode sched.arm, protocolCode sched.protocol,
    sched.expectedSpeaker, sched.expectedEvent, sched.blockId, sched.plannedSlots,
    sched.minPairsPerCell, sched.issuedRows.length] ++
    encodeNatList sched.declaredFallbacks ++
    encodeNatList sched.plannedHeldOutCells ++
    encodeNatList sched.plannedReportCells ++
    encodeScheduleRows sched.issuedRows

/-- Deterministic row-bound schedule digest recomputed over `IssuedSchedule` and its `issuedRows`. -/
def computeIssuedScheduleDigest (sched : IssuedSchedule) : DigestWords :=
  frameIssuedSchedulePreimage sched

/-- Helper to stamp a canonical `scheduleDigest` onto an `IssuedSchedule` from its `issuedRows`. -/
def sealIssuedSchedule (sched : IssuedSchedule) : IssuedSchedule :=
  { sched with scheduleDigest := computeIssuedScheduleDigest sched }

def answerBool : Answer → Option Bool
  | .yes => some true
  | .no => some false
  | .cannotTell => none
  | .noticedLater => none

def answerAdmissible : Answer → Option AdmissibleResponse
  | .yes => some (.binary true)
  | .no => some (.binary false)
  | .cannotTell => some .undecidedCannotTell
  | .noticedLater => none

def responseBinaryHit (resp : AdmissibleResponse) (target : Bool) : Nat :=
  match resp with
  | .binary b => if b == target then 1 else 0
  | .undecidedCannotTell => 0

/-- Full schedule-bound and digest-recomputed pre-review seal gate for scheduled slot `expectedSlot`. -/
def sealGateScheduled (sched : IssuedSchedule) (expectedSlot : Nat)
    (anchor : SealAnchorRecord) (acct : SealedAccount) : Bool :=
  let expectedSalt :=
    deriveSlotSalt sched.scheduleId sched.scheduleDigest sched.arm
      sched.blockId sched.expectedSpeaker sched.expectedEvent expectedSlot
  let recomputedDigest :=
    recomputeCommitmentDigest sched.scheduleId sched.scheduleDigest sched.arm
      acct.speaker acct.event acct.blockId acct.slotId acct.commitTick acct.salt acct.answer
  decide (sched.scheduleDigest = computeIssuedScheduleDigest sched) &&
    decide (anchor.speaker = sched.expectedSpeaker) &&
    decide (anchor.event = sched.expectedEvent) &&
    decide (anchor.blockId = sched.blockId) &&
    decide (anchor.slotId = expectedSlot) &&
    decide (anchor.salt = expectedSalt) &&
    decide (acct.speaker = anchor.speaker) &&
    decide (acct.event = anchor.event) &&
    decide (acct.blockId = anchor.blockId) &&
    decide (acct.slotId = anchor.slotId) &&
    decide (acct.commitTick = anchor.commitTick) &&
    decide (acct.salt = anchor.salt) &&
    decide (acct.commitmentDigest = anchor.commitmentDigest) &&
    decide (recomputedDigest = anchor.commitmentDigest) &&
    decide (acct.commitTick < acct.reviewTick) &&
    acct.sealedBeforeReview &&
    acct.confirmedAtReadback

def unsealAttribution (sched : IssuedSchedule) (expectedSlot : Nat)
    (anchor : SealAnchorRecord) (acct : SealedAccount) : Option Bool :=
  if sealGateScheduled sched expectedSlot anchor acct then
    answerBool acct.answer
  else
    none

def unsealScheduledResponse (sched : IssuedSchedule) (expectedSlot : Nat)
    (anchor : SealAnchorRecord) (acct : SealedAccount) : Option AdmissibleResponse :=
  if sealGateScheduled sched expectedSlot anchor acct then
    answerAdmissible acct.answer
  else
    none

def mintValidSlotPair (sched : IssuedSchedule) (slotId commitTick reviewTick : Nat)
    (sb cr : Bool) (ans : Answer) : SealAnchorRecord × SealedAccount :=
  let salt :=
    deriveSlotSalt sched.scheduleId sched.scheduleDigest sched.arm
      sched.blockId sched.expectedSpeaker sched.expectedEvent slotId
  let dig :=
    recomputeCommitmentDigest sched.scheduleId sched.scheduleDigest sched.arm
      sched.expectedSpeaker sched.expectedEvent sched.blockId slotId commitTick salt ans
  ( ⟨sched.expectedSpeaker, sched.expectedEvent, sched.blockId, slotId, commitTick, salt, dig⟩,
    ⟨sched.expectedSpeaker, sched.expectedEvent, sched.blockId, slotId, commitTick, reviewTick,
      sb, cr, salt, dig, ans⟩ )

theorem unsealScheduledResponse_admits_cannotTell_and_rejects_noticedLater
    (sched : IssuedSchedule) (slot : Nat) (anchor : SealAnchorRecord) (acct : SealedAccount) :
    (sealGateScheduled sched slot anchor acct = true →
      acct.answer = .cannotTell →
      unsealScheduledResponse sched slot anchor acct = some .undecidedCannotTell ∧
      unsealAttribution sched slot anchor acct = none) ∧
    (acct.answer = .noticedLater →
      unsealScheduledResponse sched slot anchor acct = none ∧
      unsealAttribution sched slot anchor acct = none) := by
  refine ⟨?_, ?_⟩
  · intro hg hc
    unfold unsealScheduledResponse unsealAttribution
    rw [hg, hc]
    exact ⟨rfl, rfl⟩
  · intro hn
    unfold unsealScheduledResponse unsealAttribution
    cases hg : sealGateScheduled sched slot anchor acct <;> rw [hn] <;> exact ⟨rfl, rfl⟩

theorem sealGateScheduled_rejects_anchor_metadata_or_late_commit
    (sched : IssuedSchedule) (slot : Nat) (anchor : SealAnchorRecord) (acct : SealedAccount)
    (hbad :
      sched.scheduleDigest ≠ computeIssuedScheduleDigest sched ∨
      anchor.speaker ≠ sched.expectedSpeaker ∨
      anchor.event ≠ sched.expectedEvent ∨
      anchor.blockId ≠ sched.blockId ∨
      anchor.slotId ≠ slot ∨
      recomputeCommitmentDigest sched.scheduleId sched.scheduleDigest sched.arm
        acct.speaker acct.event acct.blockId acct.slotId acct.commitTick acct.salt acct.answer ≠
        anchor.commitmentDigest ∨
      acct.reviewTick ≤ acct.commitTick ∨
      acct.sealedBeforeReview = false ∨
      acct.confirmedAtReadback = false) :
    sealGateScheduled sched slot anchor acct = false := by
  cases hg : sealGateScheduled sched slot anchor acct with
  | false => rfl
  | true =>
    unfold sealGateScheduled at hg
    have c16 := band_left hg
    have hcr := band_right hg
    have c15 := band_left c16
    have hsb := band_right c16
    have c14 := band_left c15
    have hlt := of_decide_eq_true (band_right c15)
    have c13 := band_left c14
    have hdig := of_decide_eq_true (band_right c14)
    have c12 := band_left c13
    have c11 := band_left c12
    have c10 := band_left c11
    have c9 := band_left c10
    have c8 := band_left c9
    have c7 := band_left c8
    have c6 := band_left c7
    have c5 := band_left c6
    have hsl := of_decide_eq_true (band_right c5)
    have c4 := band_left c5
    have hblk := of_decide_eq_true (band_right c4)
    have c3 := band_left c4
    have hev := of_decide_eq_true (band_right c3)
    have c2 := band_left c3
    have hsp := of_decide_eq_true (band_right c2)
    have hsdig := of_decide_eq_true (band_left c2)
    apply False.elim
    cases hbad with
    | inl d => exact d hsdig
    | inr r0 =>
      cases r0 with
      | inl d => exact d hsp
      | inr r1 =>
        cases r1 with
        | inl d => exact d hev
        | inr r2 =>
          cases r2 with
          | inl d => exact d hblk
          | inr r3 =>
            cases r3 with
            | inl d => exact d hsl
            | inr r4 =>
              cases r4 with
              | inl d => exact d hdig
              | inr r5 =>
                cases r5 with
                | inl d => exact Nat.lt_irrefl _ (Nat.lt_of_lt_of_le hlt d)
                | inr r6 =>
                  cases r6 with
                  | inl d => rw [hsb] at d; cases d
                  | inr d => rw [hcr] at d; cases d

def pulse4 (i : Fin 4) : Fin 2 := if i.val < 2 then 0 else 1
def sealedAnswer4 (i : Fin 4) : Bool := i.val % 2 == 0
def withSealedAnswer4 (i : Fin 4) : Fin 2 × Bool := (pulse4 i, sealedAnswer4 i)

def proxyHits4 (pred : Fin 2 → Bool) : Nat :=
  (if pred (pulse4 0) == sealedAnswer4 0 then 1 else 0) +
  (if pred (pulse4 1) == sealedAnswer4 1 then 1 else 0) +
  (if pred (pulse4 2) == sealedAnswer4 2 then 1 else 0) +
  (if pred (pulse4 3) == sealedAnswer4 3 then 1 else 0)

/-- `DER-16571` refined-packet proxy ceiling and sealed-answer recovery.
Task: match `sealedAnswer4 i` across all `4` trials `i : Fin 4`.
Comparison class: predetermined proxy predictors `pred : Fin 2 → Bool` factoring solely through
`pulse4` vs joint records `withSealedAnswer4` appending the confirmed pre-review sealed answer.
Score measure: exact trial matches `proxyHits4 pred` out of `4` (`2/4` for every `pulse4`-only
predictor vs `4/4` trial-injective recovery under `withSealedAnswer4`). -/
theorem der16571_proxy_disagrees_and_answer_recovery :
    (∀ pred : Fin 2 → Bool,
      (∃ i : Fin 4, pred (pulse4 i) ≠ sealedAnswer4 i) ∧ proxyHits4 pred = 2) ∧
    (∀ i j : Fin 4, withSealedAnswer4 i = withSealedAnswer4 j ↔ i = j) ∧
    (∀ i : Fin 4, (withSealedAnswer4 i).2 = sealedAnswer4 i) := by
  refine ⟨?_, by decide, by decide⟩
  intro pred
  cases h0 : pred 0 <;> cases h1 : pred 1
  · refine ⟨⟨0, by change pred 0 ≠ true; rw [h0]; decide⟩, ?_⟩
    unfold proxyHits4 pulse4 sealedAnswer4
    change (if pred 0 == true then 1 else 0) + (if pred 0 == false then 1 else 0) +
      (if pred 1 == true then 1 else 0) + (if pred 1 == false then 1 else 0) = 2
    rw [h0, h1]; decide
  · refine ⟨⟨0, by change pred 0 ≠ true; rw [h0]; decide⟩, ?_⟩
    unfold proxyHits4 pulse4 sealedAnswer4
    change (if pred 0 == true then 1 else 0) + (if pred 0 == false then 1 else 0) +
      (if pred 1 == true then 1 else 0) + (if pred 1 == false then 1 else 0) = 2
    rw [h0, h1]; decide
  · refine ⟨⟨1, by change pred 0 ≠ false; rw [h0]; decide⟩, ?_⟩
    unfold proxyHits4 pulse4 sealedAnswer4
    change (if pred 0 == true then 1 else 0) + (if pred 0 == false then 1 else 0) +
      (if pred 1 == true then 1 else 0) + (if pred 1 == false then 1 else 0) = 2
    rw [h0, h1]; decide
  · refine ⟨⟨1, by change pred 0 ≠ false; rw [h0]; decide⟩, ?_⟩
    unfold proxyHits4 pulse4 sealedAnswer4
    change (if pred 0 == true then 1 else 0) + (if pred 0 == false then 1 else 0) +
      (if pred 1 == true then 1 else 0) + (if pred 1 == false then 1 else 0) = 2
    rw [h0, h1]; decide

/-! ## 2. `AB-PHYS-09` Scheduled-Slot Completeness & Missed-Click Postselection Gate -/

structure SlotRecord where
  slot : Nat
  clicked : Bool
  fallback : Option Nat
  deriving DecidableEq

structure ScheduledBlock where
  issuedSlots : Nat
  recordedSlots : Nat
  declaredFallbacks : List Nat
  outcomes : List SlotRecord
  deriving DecidableEq

def memNat (x : Nat) : List Nat → Bool
  | [] => false
  | y :: ys => Nat.beq x y || memNat x ys

def rangeFrom (start : Nat) : Nat → List Nat
  | 0 => []
  | k + 1 => start :: rangeFrom (start + 1) k

def slotOk (fs : List Nat) (r : SlotRecord) : Bool :=
  match r.clicked, r.fallback with
  | true, _ => true
  | false, some f => memNat f fs
  | false, none => false

def allSlotsOk (fs : List Nat) : List SlotRecord → Bool
  | [] => true
  | r :: rs => slotOk fs r && allSlotsOk fs rs

/-- Scheduled-slot completeness gate (`AB-PHYS-09`): requires `issuedSlots > 0`,
`recordedSlots = issuedSlots`, contiguous slot IDs `0 .. issuedSlots - 1`, and every
missed click mapped to a declared fallback. -/
def postselectionFree (b : ScheduledBlock) : Bool :=
  decide (0 < b.issuedSlots) &&
    decide (b.recordedSlots = b.issuedSlots) &&
    decide (b.outcomes.length = b.issuedSlots) &&
    decide (b.outcomes.map (·.slot) = rangeFrom 0 b.issuedSlots) &&
    allSlotsOk b.declaredFallbacks b.outcomes

theorem postselectionFree_rejects_dropped_or_gap (b : ScheduledBlock)
    (hbad :
      b.issuedSlots = 0 ∨
      b.recordedSlots ≠ b.issuedSlots ∨
      b.outcomes.length ≠ b.issuedSlots ∨
      b.outcomes.map (·.slot) ≠ rangeFrom 0 b.issuedSlots) :
    postselectionFree b = false := by
  cases hp : postselectionFree b with
  | false => rfl
  | true =>
    unfold postselectionFree at hp
    have c4 := band_left hp
    have hids := of_decide_eq_true (band_right c4)
    have c3 := band_left c4
    have hlen := of_decide_eq_true (band_right c3)
    have c2 := band_left c3
    have hrec := of_decide_eq_true (band_right c2)
    have hpos := of_decide_eq_true (band_left c2)
    apply False.elim
    cases hbad with
    | inl d => rw [d] at hpos; exact Nat.lt_irrefl 0 hpos
    | inr r1 =>
      cases r1 with
      | inl d => exact d hrec
      | inr r2 =>
        cases r2 with
        | inl d => exact d hlen
        | inr d => exact d hids

/-! ## 3. `AB-PHYS-13` Cleared-Denominator Covariance (`n ≥ 2`) & Planned Cell Occupancy -/

def exactZeroCov (N : Nat) (sumA sumB sumAB : Int) : Bool :=
  decide ((N : Int) * sumAB = sumA * sumB)

/-- Covariance gate (`AB-PHYS-13`): requires `2 ≤ N` (rejecting both empty `N = 0` vacuity and
singleton `N = 1` identity `1 * (a * b) = a * b`) plus cleared-denominator `N * sumAB = sumA * sumB`. -/
def zeroCovGate (N : Nat) (sumA sumB sumAB : Int) : Bool :=
  decide (2 ≤ N) && exactZeroCov N sumA sumB sumAB

def pairSumA : List (Int × Int) → Int
  | [] => 0
  | p :: ps => p.1 + pairSumA ps

def pairSumB : List (Int × Int) → Int
  | [] => 0
  | p :: ps => p.2 + pairSumB ps

def pairSumAB : List (Int × Int) → Int
  | [] => 0
  | p :: ps => p.1 * p.2 + pairSumAB ps

def pairedZeroCov (ps : List (Int × Int)) : Bool :=
  zeroCovGate ps.length (pairSumA ps) (pairSumB ps) (pairSumAB ps)

theorem zeroCovGate_iff_ge_two (N : Nat) (sumA sumB sumAB : Int) :
    zeroCovGate N sumA sumB sumAB = true ↔
      (2 ≤ N ∧ (N : Int) * sumAB = sumA * sumB) := by
  constructor
  · intro h
    unfold zeroCovGate exactZeroCov at h
    exact ⟨of_decide_eq_true (band_left h), of_decide_eq_true (band_right h)⟩
  · intro ⟨hN, hcov⟩
    unfold zeroCovGate exactZeroCov
    exact band_intro (decide_eq_true hN) (decide_eq_true hcov)

theorem pairedZeroCov_iff (ps : List (Int × Int)) :
    pairedZeroCov ps = true ↔
      (2 ≤ ps.length ∧
        (ps.length : Int) * pairSumAB ps = pairSumA ps * pairSumB ps) :=
  zeroCovGate_iff_ge_two ps.length (pairSumA ps) (pairSumB ps) (pairSumAB ps)

/-- Regression R4 (singleton rejection): every empty cell and every singleton residual pair `(a, b)` (`n = 1`)
is rejected by `pairedZeroCov`, even though `1 * (a * b) = a * b` holds algebraically. -/
theorem regression_r4_singleton_residual_pair_rejected :
    pairedZeroCov [] = false ∧
    (∀ a b : Int, pairedZeroCov [(a, b)] = false) ∧
    (∀ ps : List (Int × Int),
      (ps.length : Int) * pairSumAB ps ≠ pairSumA ps * pairSumB ps →
      pairedZeroCov ps = false) := by
  refine ⟨by decide, ?_, ?_⟩
  · intro a b
    unfold pairedZeroCov zeroCovGate
    have hlen : [(a, b)].length = 1 := rfl
    rw [hlen]
    exact band_false_left (by decide)
  · intro ps hne
    cases hp : pairedZeroCov ps with
    | false => rfl
    | true =>
      have ⟨_, heq⟩ := (pairedZeroCov_iff ps).mp hp
      exact False.elim (hne heq)

structure HeldOutCellResiduals where
  cellId : Nat
  pairs : List (Int × Int)
  deriving DecidableEq

def allHeldOutCellsValid (minPairs : Nat) : List HeldOutCellResiduals → Bool
  | [] => true
  | c :: cs =>
      decide (minPairs ≤ c.pairs.length) &&
      pairedZeroCov c.pairs &&
      allHeldOutCellsValid minPairs cs

def nonEmptyNatList : List Nat → Bool
  | [] => false
  | _ :: _ => true

/-- Per-cell conditional covariance gate (`AB-PHYS-13`): checks `Cov(r_A, r_B | cell) = 0`
inside every planned held-out stimulus cell with at least `minPairs ≥ 2` paired observations. -/
def scheduledHeldOutCovGate (plannedCells : List Nat) (minPairs : Nat)
    (cells : List HeldOutCellResiduals) : Bool :=
  nonEmptyNatList plannedCells &&
    decide (2 ≤ minPairs) &&
    decide (cells.map (·.cellId) = plannedCells) &&
    allHeldOutCellsValid minPairs cells

/-! ## 4. Conditioned Report-Cell Occupancy (`≥ 2` Distinct Conditions) & Constant-Rate Gate -/

structure ConditionedCellObs where
  reportCell : Nat
  conditionId : Nat
  rateNumerator : Int
  deriving DecidableEq

def distinctNats : List Nat → List Nat
  | [] => []
  | x :: xs =>
      let rest := distinctNats xs
      if memNat x rest then rest else x :: rest

def allRatesEqual : List Int → Bool
  | [] => false
  | r :: rs => rs.all (fun x => decide (x = r))

def cellObsValid (obs : List ConditionedCellObs) (cellId : Nat) : Bool :=
  let cellRows := obs.filter (fun o => Nat.beq o.reportCell cellId)
  let conds := distinctNats (cellRows.map (·.conditionId))
  let rates := cellRows.map (·.rateNumerator)
  decide (2 ≤ conds.length) && allRatesEqual rates

/-- Requires every planned report cell to be inhabited by at least `2` distinct upstream conditions
with identical outcome rate across those conditions (blocking 1-condition-per-cell degeneracies). -/
def conditionedCellNoLeakageGate (plannedReportCells : List Nat)
    (obs : List ConditionedCellObs) : Bool :=
  nonEmptyNatList plannedReportCells &&
    plannedReportCells.all (cellObsValid obs)

/-- Regression R5 (single-condition cell rejection): if a planned report cell has only a single observation
(hence only `1` observed condition), `conditionedCellNoLeakageGate` rejects it (`false`). -/
theorem regression_r5_single_condition_cell_universal_rejection
    (c cond : Nat) (rate : Int) :
    conditionedCellNoLeakageGate [c] [⟨c, cond, rate⟩] = false := by
  unfold conditionedCellNoLeakageGate List.all cellObsValid List.filter
  rw [nat_beq_refl c]
  rfl

/-! ## 5. Adversarial Counterexample Submodule (`02_opponent_openai_frontier`) -/

namespace Opponent

inductive Answer where
  | atReadback
  | noticedLater
  deriving DecidableEq

inductive Payload where
  | original
  | altered
  deriving DecidableEq

def payloadDigest : Payload → Nat
  | .original => 17
  | .altered => 29

structure SealAnchor where
  digest : Nat
  commitTick : Nat

structure Testimony where
  sealedBeforeReview : Bool
  confirmedAtReadback : Bool
  commitTick : Nat
  reviewTick : Nat
  payload : Payload
  committedDigest : Nat
  answer : Answer

abbrev SealOK (a : SealAnchor) (t : Testimony) : Prop :=
  t.sealedBeforeReview = true ∧
  t.confirmedAtReadback = true ∧
  t.commitTick < t.reviewTick ∧
  payloadDigest t.payload = t.committedDigest ∧
  t.committedDigest = a.digest ∧
  t.commitTick = a.commitTick ∧
  t.answer = Answer.atReadback

def sealGate (a : SealAnchor) (t : Testimony) : Bool := decide (SealOK a t)

def anchor : SealAnchor := ⟨17, 10⟩
def cleanTestimony : Testimony := ⟨true, true, 10, 20, .original, 17, .atReadback⟩

def forgeries : List Testimony :=
  [ { cleanTestimony with sealedBeforeReview := false },
    { cleanTestimony with confirmedAtReadback := false },
    { cleanTestimony with commitTick := 20 },
    { cleanTestimony with commitTick := 21 },
    { cleanTestimony with payload := .altered },
    { cleanTestimony with committedDigest := 29 },
    { cleanTestimony with payload := .altered, committedDigest := 29 },
    { cleanTestimony with commitTick := 9 },
    { cleanTestimony with answer := .noticedLater } ]

theorem seal_violation_rejected (a : SealAnchor) (t : Testimony)
    (bad : t.sealedBeforeReview = false ∨
      t.confirmedAtReadback = false ∨
      t.reviewTick ≤ t.commitTick ∨
      payloadDigest t.payload ≠ t.committedDigest ∨
      t.committedDigest ≠ a.digest ∨
      t.commitTick ≠ a.commitTick ∨
      t.answer = Answer.noticedLater) : sealGate a t = false := by
  cases hg : sealGate a t with
  | false => rfl
  | true =>
    have ok : SealOK a t := of_decide_eq_true (show decide (SealOK a t) = true from hg)
    have boolClash : (false : Bool) ≠ true := by decide
    have answerClash : Answer.noticedLater ≠ Answer.atReadback := by decide
    apply False.elim
    cases bad with
    | inl h => exact boolClash (h.symm.trans ok.1)
    | inr b1 =>
      cases b1 with
      | inl h => exact boolClash (h.symm.trans ok.2.1)
      | inr b2 =>
        cases b2 with
        | inl h => exact Nat.lt_irrefl _ (Nat.lt_of_lt_of_le ok.2.2.1 h)
        | inr b3 =>
          cases b3 with
          | inl h => exact h ok.2.2.2.1
          | inr b4 =>
            cases b4 with
            | inl h => exact h ok.2.2.2.2.1
            | inr b5 =>
              cases b5 with
              | inl h => exact h ok.2.2.2.2.2.1
              | inr h => exact answerClash (h.symm.trans ok.2.2.2.2.2.2)

theorem retrospective_forgery_rejected :
    forgeries.map (sealGate anchor) =
      [false, false, false, false, false, false, false, false, false] := by decide

theorem preregistered_dry_run_accepted : sealGate anchor cleanTestimony = true := by decide

structure Slot where
  id : Nat
  x : Bool
  y : Bool
  rawA : Option Bool
  rawB : Option Bool

structure Scored where
  id : Nat
  x : Bool
  y : Bool
  outA : Bool
  outB : Bool
  deriving DecidableEq

inductive Fallback where
  | zero
  | fairTape

def schedule : List Slot :=
  [ ⟨0, false, false, some false, some false⟩,
    ⟨1, false, false, none, some false⟩,
    ⟨2, false, true, some false, some false⟩,
    ⟨3, false, true, some false, none⟩,
    ⟨4, true, false, some false, some false⟩,
    ⟨5, true, false, none, some true⟩,
    ⟨6, true, true, some false, some true⟩,
    ⟨7, true, true, some false, none⟩ ]

def fallbackA : Fallback → Nat → Bool
  | .zero, _ => false
  | .fairTape, i => ([2, 4, 5, 7] : List Nat).contains i

def fallbackB : Fallback → Nat → Bool
  | .zero, _ => false
  | .fairTape, i => ([0, 2, 3, 6] : List Nat).contains i

def scoreSlot (p : Fallback) (s : Slot) : Scored :=
  ⟨s.id, s.x, s.y, s.rawA.getD (fallbackA p s.id), s.rawB.getD (fallbackB p s.id)⟩

def fullLog (p : Fallback) : List Scored := schedule.map (scoreSlot p)

def retainedLog : List Scored :=
  (schedule.filter (fun s => s.rawA.isSome && s.rawB.isSome)).map (scoreSlot .zero)

def duplicateLog : List Scored :=
  (⟨0, false, false, false, false⟩ :: (fullLog .zero).drop 1).take 7 ++
    [⟨0, false, false, false, false⟩]

def slotGate (p : Fallback) (den : Nat) (rows : List Scored) : Bool :=
  if den = schedule.length then decide (rows = fullLog p) else false

def wins (rows : List Scored) : Nat :=
  (rows.filter (fun r => (r.outA != r.outB) == (r.x && r.y))).length

theorem wrong_denominator_rejected (p : Fallback) (den : Nat) (rows : List Scored)
    (h : den ≠ schedule.length) : slotGate p den rows = false := by
  have step (d : Decidable (den = schedule.length)) :
      @ite Bool (den = schedule.length) d (decide (rows = fullLog p)) false = false := by
    cases d with
    | isFalse _ => rfl
    | isTrue he => exact False.elim (h he)
  exact step inferInstance

theorem incomplete_rows_rejected (p : Fallback) (den : Nat) (rows : List Scored)
    (h : rows.length ≠ schedule.length) : slotGate p den rows = false := by
  have loggedLength : (fullLog p).length = schedule.length := by
    cases p <;> rfl
  have hrows : rows ≠ fullLog p := fun he =>
    h ((congrArg (fun xs : List Scored => xs.length) he).trans loggedLength)
  have step (d : Decidable (den = schedule.length)) (e : Decidable (rows = fullLog p)) :
      @ite Bool (den = schedule.length) d (@decide (rows = fullLog p) e) false = false := by
    cases d with
    | isFalse _ => rfl
    | isTrue _ =>
      cases e with
      | isFalse _ => rfl
      | isTrue he => exact False.elim (hrows he)
  exact step inferInstance inferInstance

theorem missed_click_postselection_rejected :
    slotGate .zero retainedLog.length retainedLog = false ∧
    slotGate .zero schedule.length retainedLog = false ∧
    slotGate .fairTape retainedLog.length retainedLog = false ∧
    slotGate .fairTape schedule.length retainedLog = false ∧
    slotGate .zero schedule.length duplicateLog = false := by decide

theorem full_denominator_controls_accepted :
    slotGate .zero schedule.length (fullLog .zero) = true ∧
    slotGate .fairTape schedule.length (fullLog .fairTape) = true := by decide

/-- `AB-PHYS-09` scheduled-slot vs double-click postselected CHSH score gap.
Task: satisfy `(outA != outB) == (x && y)` on the `8`-slot lossy local schedule `schedule`.
Comparison class: all-issued fallback logs (`fullLog .zero`, `fullLog .fairTape`, `8` slots)
vs coincidence-filtered subset (`retainedLog`, `4` double-click slots).
Score measure: winning-slot fraction `wins rows / rows.length` (`6/8 = 3/4` on both full-denominator
controls vs inflated `4/4 = 1` under missed-click postselection). -/
theorem missed_click_exact_counts :
    retainedLog.length = 4 ∧
    wins retainedLog = 4 ∧
    (fullLog Fallback.zero).length = 8 ∧
    wins (fullLog Fallback.zero) = 6 ∧
    (fullLog Fallback.fairTape).length = 8 ∧
    wins (fullLog Fallback.fairTape) = 6 ∧
    wins (fullLog Fallback.zero) * retainedLog.length < wins retainedLog * (fullLog Fallback.zero).length := by decide

structure ErrorPair where
  rA : Int
  rB : Int

def scalePair (zA zB : Int) : ErrorPair := ⟨zA * 2 * 3, zB * 1 * 2⟩

def pairedAttack : List ErrorPair :=
  ([-1, 1, -1, 1] : List Int).map (fun z => scalePair z z)

def pairedControl : List ErrorPair :=
  [scalePair (-1) (-1), scalePair (-1) 1, scalePair 1 (-1), scalePair 1 1]

def sumA (rows : List ErrorPair) : Int := rows.foldl (fun s r => s + r.rA) 0
def sumB (rows : List ErrorPair) : Int := rows.foldl (fun s r => s + r.rB) 0
def sumAB (rows : List ErrorPair) : Int := rows.foldl (fun s r => s + r.rA * r.rB) 0

def clearedCov (rows : List ErrorPair) : Int :=
  Int.ofNat rows.length * sumAB rows - sumA rows * sumB rows

def covarianceGate (rows : List ErrorPair) : Bool :=
  decide (2 ≤ rows.length) && decide (clearedCov rows = 0)

theorem nonzero_covariance_rejected (rows : List ErrorPair) (h : clearedCov rows ≠ 0) :
    covarianceGate rows = false := by
  unfold covarianceGate
  exact band_false_right (decide_eq_false h)

theorem paired_error_attack_rejected :
    pairedAttack.length = 4 ∧ sumA pairedAttack = 0 ∧ sumB pairedAttack = 0 ∧
    sumAB pairedAttack = 48 ∧ clearedCov pairedAttack = 192 ∧
    covarianceGate pairedAttack = false := by decide

theorem paired_error_control_accepted :
    pairedControl.length = 4 ∧ sumA pairedControl = 0 ∧ sumB pairedControl = 0 ∧
    sumAB pairedControl = 0 ∧ covarianceGate pairedControl = true := by decide

structure WordRow where
  id : Nat
  firstWord : Nat
  deriving DecidableEq

def firstTrace : List WordRow := [⟨0, 2⟩, ⟨1, 9⟩, ⟨2, 2⟩, ⟨3, 7⟩]

def wordHits (rows : List WordRow) : Nat :=
  (rows.filter (fun r => r.firstWord == 2)).length

def selectedWords : List WordRow := firstTrace.filter (fun r => r.firstWord == 2)
def substitutedWords : List WordRow := firstTrace.map (fun r => { r with firstWord := 2 })

def wordGate (den : Nat) (rows : List WordRow) : Bool :=
  decide (den = firstTrace.length) && decide (rows = firstTrace)

theorem initial_word_postselection_rejected :
    wordGate selectedWords.length selectedWords = false ∧
    wordGate firstTrace.length selectedWords = false ∧
    wordGate firstTrace.length substitutedWords = false := by decide

theorem initial_word_control_accepted : wordGate firstTrace.length firstTrace = true := by decide

/-- `C-RIM-FRESH` (`CH-01`) initial-word postselection vs full-trace accounting.
Task: score initial-word code `2` incidence on the `4`-trial trace `firstTrace`.
Comparison class: unaltered full trace (`4` rows) vs initial-word postselection (`selectedWords`,
`2` rows) and retrospective word substitution (`substitutedWords`, `4` rows).
Score measure: hit fraction `wordHits rows / rows.length` (`2/4 = 1/2` on `firstTrace` vs inflated
`2/2 = 1` under filtering and `4/4 = 1` under substitution). -/
theorem initial_word_exact_counts :
    selectedWords.length = 2 ∧ wordHits selectedWords = 2 ∧
    firstTrace.length = 4 ∧ wordHits firstTrace = 2 ∧
    substitutedWords.length = 4 ∧ wordHits substitutedWords = 4 ∧
    wordHits firstTrace * selectedWords.length < wordHits selectedWords * firstTrace.length := by decide

structure ReplayRow where
  id : Nat
  shiftTick : Nat
  forecastTick : Nat
  forecast : Nat
  firstCueTick : Option Nat
  deriving DecidableEq

def shiftPlan : List (Nat × Nat) := [(0, 10), (1, 20), (2, 20), (3, 10)]

def blindRows : List ReplayRow :=
  shiftPlan.map (fun p => ⟨p.1, p.2, 5, 10, none⟩)

def yokedRows : List ReplayRow :=
  shiftPlan.map (fun p => ⟨p.1, p.2, 5, p.2, some 4⟩)

def earlyCue (r : ReplayRow) : Bool :=
  match r.firstCueTick with
  | none => false
  | some tick => decide (tick < r.shiftTick)

def earlyCueCount (rows : List ReplayRow) : Nat := (rows.filter earlyCue).length

def forecastHits (rows : List ReplayRow) : Nat :=
  (rows.filter (fun r => r.forecast == r.shiftTick)).length

def replayGateForPlan (plan : List (Nat × Nat)) (rows : List ReplayRow) : Bool :=
  decide (2 ≤ plan.length) &&
    decide (rows.map (fun r => (r.id, r.shiftTick)) = plan) &&
    decide (earlyCueCount rows = 0) &&
    rows.all (fun r => decide (r.forecastTick < r.shiftTick))

def replayGate (rows : List ReplayRow) : Bool :=
  replayGateForPlan shiftPlan rows

theorem yoked_replay_leakage_rejected :
    yokedRows.map (fun r => (r.id, r.shiftTick)) = shiftPlan ∧
    yokedRows.all (fun r => decide (r.forecastTick < r.shiftTick)) = true ∧
    replayGate yokedRows = false := by decide

theorem blinded_replay_control_accepted : replayGate blindRows = true := by decide

/-- `SD-04B` unannounced coupling-shift blinded replay vs pre-forecast cue leakage.
Task: forecast the unannounced shift tick across the `4`-trial balanced plan `shiftPlan` at `forecastTick = 5`.
Comparison class: blinded replay (`blindRows`, `earlyCueCount = 0`) vs cue-leaking yoked lane
(`yokedRows`, exposing `shiftTick` at `firstCueTick = some 4`).
Score measure: exact shift-tick hits `forecastHits rows` out of `4` (`2/4` on `blindRows` vs `4/4`
under leaked early cue, rejected by `replayGate`). -/
theorem yoked_replay_exact_counts :
    yokedRows.length = 4 ∧ forecastHits yokedRows = 4 ∧ earlyCueCount yokedRows = 4 ∧
    blindRows.length = 4 ∧ forecastHits blindRows = 2 ∧ earlyCueCount blindRows = 0 := by decide

end Opponent

/-! ## 6. Row-Derived Schedule Verification, Combined Gate & Regressions `R1`–`R7` -/

structure ArmSpecificPayload where
  orbPadTrials : List (Int × Int × Int)
  rimSubmittedDen : Nat
  rimWordRows : List (Nat × Nat)
  sd04bReplayRows : Option (List Opponent.ReplayRow)
  deriving DecidableEq

structure TrialArmRecord where
  arm : TrialArm
  declaredProtocol : ProtocolId
  blockId : Nat
  sealedSlots : List (SealAnchorRecord × SealedAccount)
  block : ScheduledBlock
  heldOutCells : List HeldOutCellResiduals
  conditionedObs : List ConditionedCellObs
  armPayload : ArmSpecificPayload
  liveTrialsClaimed : Nat
  deriving DecidableEq

def nonEmptyRows : List IssuedScheduleRow → Bool
  | [] => false
  | _ :: _ => true

def isValidSign (x : Int) : Bool :=
  decide (x = -1) || decide (x = 1)

/-- Full `8`-element `(h, b, d) ∈ {-1, +1}^3` counterphase design required on `M-ORB-PAD`. -/
def allEightHbdCases : List (Int × Int × Int) :=
  [ (-1, -1, -1), (-1, -1, 1), (-1, 1, -1), (-1, 1, 1),
    (1, -1, -1),  (1, -1, 1),  (1, 1, -1),  (1, 1, 1) ]

def memHbd (target : Int × Int × Int) : List (Int × Int × Int) → Bool
  | [] => false
  | c :: cs => decide (c = target) || memHbd target cs

def coversAllEightHbd (cases : List (Int × Int × Int)) : Bool :=
  allEightHbdCases.all (fun target => memHbd target cases)

/-- Derive the expected `M-ORB-PAD` `(h, b, d)` sequence strictly from `IssuedSchedule.issuedRows`. -/
def deriveOrbPadCases : List IssuedScheduleRow → Option (List (Int × Int × Int))
  | [] => some []
  | .orbPadRow _ h b d :: rest =>
      if isValidSign h && isValidSign b && isValidSign d then
        match deriveOrbPadCases rest with
        | some tail => some ((h, b, d) :: tail)
        | none => none
      else
        none
  | _ :: _ => none

/-- Derive `C-RIM-FRESH` `(slot, rimCondition, wordCode)` rows strictly from `IssuedSchedule.issuedRows`. -/
def extractRimScheduleRows : List IssuedScheduleRow → Option (List (Nat × RimCondition × Nat))
  | [] => some []
  | .rimFreshRow sl cond wc :: rest =>
      match extractRimScheduleRows rest with
      | some tail => some ((sl, cond, wc) :: tail)
      | none => none
  | _ :: _ => none

def deriveRimReferenceTrace (rows : List IssuedScheduleRow) : Option (List (Nat × Nat)) :=
  match extractRimScheduleRows rows with
  | some rrows => some (rrows.map (fun r => (r.1, r.2.2)))
  | none => none

def rimConditionsComplete (rrows : List (Nat × RimCondition × Nat)) : Bool :=
  decide (2 ≤ rrows.length) &&
    rrows.any (fun r => decide (r.2.1 = .liveBright)) &&
    rrows.any (fun r => decide (r.2.1 = .occludedBright || r.2.1 = .occludedDim)) &&
    rrows.any (fun r => decide (r.2.1 = .occludedDim)) &&
    decide (2 ≤ (distinctNats (rrows.map (fun r => r.2.2))).length)

/-- Derive `SD-04B` `(slot, forecastTick, shiftTick, postShiftSign)` rows strictly from `IssuedSchedule.issuedRows`. -/
def extractSd04bScheduleRows : List IssuedScheduleRow → Option (List (Nat × Nat × Nat × Int))
  | [] => some []
  | .sd04bShiftRow sl ft st ps :: rest =>
      if decide (ft < st) && isValidSign ps then
        match extractSd04bScheduleRows rest with
        | some tail => some ((sl, ft, st, ps) :: tail)
        | none => none
      else
        none
  | _ :: _ => none

def sd04bScheduleRowsComplete (srows : List (Nat × Nat × Nat × Int)) : Bool :=
  decide (2 ≤ srows.length) &&
    decide (2 ≤ (distinctNats (srows.map (fun r => r.2.2.1))).length)

def deriveSd04bShiftPlan (rows : List IssuedScheduleRow) :
    Option (List (Nat × Nat × Nat × Int)) :=
  match extractSd04bScheduleRows rows with
  | some srows =>
      if sd04bScheduleRowsComplete srows then some srows else none
  | none => none

def armScheduleRowsComplete (sched : IssuedSchedule) : Bool :=
  match sched.arm with
  | .mOrbPad =>
      match deriveOrbPadCases sched.issuedRows with
      | some cases => decide (8 ≤ cases.length) && coversAllEightHbd cases
      | none => false
  | .cRimFresh =>
      match extractRimScheduleRows sched.issuedRows with
      | some rrows => rimConditionsComplete rrows
      | none => false
  | .sd04bShift =>
      match extractSd04bScheduleRows sched.issuedRows with
      | some srows => sd04bScheduleRowsComplete srows
      | none => false

/-- Full `IssuedSchedule` custody verifier: recomputes `scheduleDigest` over `issuedRows`, forbids
empty or non-contiguous schedule rows across all three arms, and enforces arm-design completeness. -/
def verifyIssuedSchedule (sched : IssuedSchedule) : Bool :=
  nonEmptyRows sched.issuedRows &&
    decide (sched.scheduleDigest = computeIssuedScheduleDigest sched) &&
    decide (armProtocol sched.arm = sched.protocol) &&
    decide (2 ≤ sched.issuedRows.length) &&
    decide (sched.plannedSlots = sched.issuedRows.length) &&
    decide (sched.issuedRows.map rowSlot = rangeFrom 0 sched.issuedRows.length) &&
    nonEmptyNatList sched.plannedHeldOutCells &&
    decide (2 ≤ sched.minPairsPerCell) &&
    nonEmptyNatList sched.plannedReportCells &&
    armScheduleRowsComplete sched

abbrev scheduleWellFormed (sched : IssuedSchedule) : Bool :=
  verifyIssuedSchedule sched

def allSlotsUnsealAdmissible (sched : IssuedSchedule) :
    Nat → List (SealAnchorRecord × SealedAccount) → Bool
  | _, [] => true
  | idx, (anchor, acct) :: rest =>
      (unsealScheduledResponse sched idx anchor acct).isSome &&
      allSlotsUnsealAdmissible sched (idx + 1) rest

def unsealedSlotResponses (sched : IssuedSchedule) :
    Nat → List (SealAnchorRecord × SealedAccount) → List AdmissibleResponse
  | _, [] => []
  | idx, (anchor, acct) :: rest =>
      match unsealScheduledResponse sched idx anchor acct with
      | some r => r :: unsealedSlotResponses sched (idx + 1) rest
      | none => unsealedSlotResponses sched (idx + 1) rest

def countBinaryHits : List AdmissibleResponse → List Bool → Nat
  | r :: rs, t :: ts => responseBinaryHit r t + countBinaryHits rs ts
  | _, _ => 0

/-- Arm-specific gate deriving expected trial conditions strictly from `sched.issuedRows`. -/
def armSpecificGate (sched : IssuedSchedule) (payload : ArmSpecificPayload) : Bool :=
  match sched.arm with
  | .mOrbPad =>
      match deriveOrbPadCases sched.issuedRows with
      | none => false
      | some cases =>
          decide (8 ≤ cases.length) &&
          coversAllEightHbd cases &&
          decide (payload.orbPadTrials = cases)
  | .cRimFresh =>
      match deriveRimReferenceTrace sched.issuedRows with
      | none => false
      | some trace =>
          decide (2 ≤ trace.length) &&
          decide (payload.rimSubmittedDen = trace.length) &&
          decide (payload.rimWordRows = trace)
  | .sd04bShift =>
      match deriveSd04bShiftPlan sched.issuedRows, payload.sd04bReplayRows with
      | some srows, some rows =>
          Opponent.replayGateForPlan (srows.map (fun r => (r.1, r.2.2.1))) rows &&
          decide (rows.map (fun r => (r.id, r.forecastTick, r.shiftTick)) =
            srows.map (fun r => (r.1, r.2.1, r.2.2.1))) &&
          srows.all (fun r => isValidSign r.2.2.2)
      | _, _ => false

/-- Common combined structural gate bound to `IssuedSchedule` across all three prospective arms. -/
def TrialArmGate (sched : IssuedSchedule) (t : TrialArmRecord) : Bool :=
  verifyIssuedSchedule sched &&
    decide (t.arm = sched.arm) &&
    decide (t.declaredProtocol = sched.protocol) &&
    decide (t.blockId = sched.blockId) &&
    decide (t.block.issuedSlots = sched.plannedSlots) &&
    decide (t.block.declaredFallbacks = sched.declaredFallbacks) &&
    postselectionFree t.block &&
    decide (t.sealedSlots.length = sched.plannedSlots) &&
    allSlotsUnsealAdmissible sched 0 t.sealedSlots &&
    scheduledHeldOutCovGate sched.plannedHeldOutCells sched.minPairsPerCell t.heldOutCells &&
    conditionedCellNoLeakageGate sched.plannedReportCells t.conditionedObs &&
    armSpecificGate sched t.armPayload

def dryRunTrialArmGate (sched : IssuedSchedule) (t : TrialArmRecord) : Bool :=
  TrialArmGate sched t && decide (t.liveTrialsClaimed = 0)

theorem TrialArm_protocol_bindings :
    armProtocol .mOrbPad = .qp03 ∧
    armProtocol .cRimFresh = .ch01 ∧
    armProtocol .sd04bShift = .sd04b :=
  ⟨rfl, rfl, rfl⟩

theorem verifyIssuedSchedule_rejects_digest_mismatch
    (sched : IssuedSchedule) (t : TrialArmRecord)
    (hne : sched.scheduleDigest ≠ computeIssuedScheduleDigest sched) :
    verifyIssuedSchedule sched = false ∧
    TrialArmGate sched t = false ∧
    dryRunTrialArmGate sched t = false := by
  have hv : verifyIssuedSchedule sched = false := by
    unfold verifyIssuedSchedule
    have hd : decide (sched.scheduleDigest = computeIssuedScheduleDigest sched) = false :=
      decide_eq_false hne
    rw [hd]
    cases nonEmptyRows sched.issuedRows <;> rfl
  have ht : TrialArmGate sched t = false := by
    unfold TrialArmGate
    rw [hv]
    rfl
  have hdr : dryRunTrialArmGate sched t = false := by
    unfold dryRunTrialArmGate
    rw [ht]
    rfl
  exact ⟨hv, ht, hdr⟩

theorem dryRunTrialArmGate_iff_and_live_block (sched : IssuedSchedule) (t : TrialArmRecord) :
    (dryRunTrialArmGate sched t = true ↔
      (TrialArmGate sched t = true ∧ t.liveTrialsClaimed = 0)) ∧
    (t.liveTrialsClaimed ≠ 0 → dryRunTrialArmGate sched t = false) := by
  refine ⟨?_, ?_⟩
  · constructor
    · intro h
      unfold dryRunTrialArmGate at h
      exact ⟨band_left h, of_decide_eq_true (band_right h)⟩
    · intro ⟨hg, hz⟩
      unfold dryRunTrialArmGate
      exact band_intro hg (decide_eq_true hz)
  · intro hnz
    unfold dryRunTrialArmGate
    exact band_false_right (decide_eq_false hnz)

/-! ### Canonical Row-Bound `IssuedSchedule`s & Concrete Regressions `R1`–`R7` -/

def balancedCell : List (Int × Int) := [(1, 1), (1, -1), (-1, 1), (-1, -1)]
def offsetFactorialCell : List (Int × Int) := [(1, 2), (1, 5), (3, 2), (3, 5)]

def twoCondReportObs : List ConditionedCellObs :=
  [ ⟨0, 10, 98⟩, ⟨0, 11, 98⟩,
    ⟨1, 10, 4⟩,  ⟨1, 11, 4⟩ ]

def singleCondReportObs : List ConditionedCellObs :=
  [ ⟨0, 10, 98⟩,
    ⟨1, 10, 4⟩ ]

def goodBlock4 : ScheduledBlock :=
  ScheduledBlock.mk 4 4 [10, 11]
    [ ⟨0, true, none⟩, ⟨1, false, some 10⟩, ⟨2, true, none⟩, ⟨3, false, some 11⟩ ]

def goodBlock8 : ScheduledBlock :=
  ScheduledBlock.mk 8 8 [10, 11]
    [ ⟨0, true, none⟩, ⟨1, false, some 10⟩, ⟨2, true, none⟩, ⟨3, false, some 11⟩,
      ⟨4, true, none⟩, ⟨5, false, some 10⟩, ⟨6, true, none⟩, ⟨7, false, some 11⟩ ]

def canonicalOrbRows8 : List IssuedScheduleRow :=
  [ .orbPadRow 0 (-1) (-1) (-1),
    .orbPadRow 1 (-1) (-1) 1,
    .orbPadRow 2 (-1) 1 (-1),
    .orbPadRow 3 (-1) 1 1,
    .orbPadRow 4 1 (-1) (-1),
    .orbPadRow 5 1 (-1) 1,
    .orbPadRow 6 1 1 (-1),
    .orbPadRow 7 1 1 1 ]

def canonicalRimRows4 : List IssuedScheduleRow :=
  [ .rimFreshRow 0 .liveBright 2,
    .rimFreshRow 1 .liveBright 9,
    .rimFreshRow 2 .occludedBright 2,
    .rimFreshRow 3 .occludedDim 7 ]

def canonicalSd04bRows4 : List IssuedScheduleRow :=
  [ .sd04bShiftRow 0 5 10 (-1),
    .sd04bShiftRow 1 5 20 (-1),
    .sd04bShiftRow 2 5 20 (-1),
    .sd04bShiftRow 3 5 10 (-1) ]

def issuedOrbSchedule : IssuedSchedule :=
  sealIssuedSchedule
    ⟨1, [], .mOrbPad, .qp03, 7, 42, 11, 8, [10, 11], [0, 1], 4, [0, 1], canonicalOrbRows8⟩

def issuedRimSchedule : IssuedSchedule :=
  sealIssuedSchedule
    ⟨2, [], .cRimFresh, .ch01, 7, 42, 22, 4, [10, 11], [0, 1], 4, [0, 1], canonicalRimRows4⟩

def issuedSd04bSchedule : IssuedSchedule :=
  sealIssuedSchedule
    ⟨3, [], .sd04bShift, .sd04b, 7, 42, 33, 4, [10, 11], [0, 1], 4, [0, 1], canonicalSd04bRows4⟩

def mkFourSealedSlots (sched : IssuedSchedule) (a0 a1 a2 a3 : Answer) :
    List (SealAnchorRecord × SealedAccount) :=
  [ mintValidSlotPair sched 0 3 9 true true a0,
    mintValidSlotPair sched 1 3 9 true true a1,
    mintValidSlotPair sched 2 3 9 true true a2,
    mintValidSlotPair sched 3 3 9 true true a3 ]

def mkEightSealedSlots (sched : IssuedSchedule) :
    List (SealAnchorRecord × SealedAccount) :=
  [ mintValidSlotPair sched 0 3 9 true true .yes,
    mintValidSlotPair sched 1 3 9 true true .no,
    mintValidSlotPair sched 2 3 9 true true .yes,
    mintValidSlotPair sched 3 3 9 true true .no,
    mintValidSlotPair sched 4 3 9 true true .yes,
    mintValidSlotPair sched 5 3 9 true true .no,
    mintValidSlotPair sched 6 3 9 true true .yes,
    mintValidSlotPair sched 7 3 9 true true .no ]

def validHeldOutTwoCells : List HeldOutCellResiduals :=
  [ ⟨0, balancedCell⟩, ⟨1, offsetFactorialCell⟩ ]

def cleanOrbSubmission : TrialArmRecord :=
  ⟨.mOrbPad, .qp03, 11,
    mkEightSealedSlots issuedOrbSchedule,
    goodBlock8, validHeldOutTwoCells, twoCondReportObs,
    ⟨allEightHbdCases, 0, [], none⟩, 0⟩

def cleanRimSubmission : TrialArmRecord :=
  ⟨.cRimFresh, .ch01, 22,
    mkFourSealedSlots issuedRimSchedule .no .yes .no .yes,
    goodBlock4, validHeldOutTwoCells, twoCondReportObs,
    ⟨[], 4, [(0, 2), (1, 9), (2, 2), (3, 7)], none⟩, 0⟩

def cleanSd04bSubmission : TrialArmRecord :=
  ⟨.sd04bShift, .sd04b, 33,
    mkFourSealedSlots issuedSd04bSchedule .yes .yes .no .yes,
    goodBlock4, validHeldOutTwoCells, twoCondReportObs,
    ⟨[], 0, [], some Opponent.blindRows⟩, 0⟩

theorem clean_scheduled_arms_accepted_and_live_blocked :
    dryRunTrialArmGate issuedOrbSchedule cleanOrbSubmission = true ∧
    dryRunTrialArmGate issuedRimSchedule cleanRimSubmission = true ∧
    dryRunTrialArmGate issuedSd04bSchedule cleanSd04bSubmission = true ∧
    TrialArmGate issuedOrbSchedule { cleanOrbSubmission with liveTrialsClaimed := 1 } = true ∧
    dryRunTrialArmGate issuedOrbSchedule { cleanOrbSubmission with liveTrialsClaimed := 1 } = false := by
  decide

/-- Regression R1: `SD-04B` submission with `1` self-declared slot, `1` residual pair, and no replay
trace (`sd04bReplayRows = none`) is rejected by `TrialArmGate` and `dryRunTrialArmGate`
(both jointly and when any single one of the three `R1` defects is injected). -/
def r1SelfDeclaredSd04bAttack : TrialArmRecord :=
  ⟨.sd04bShift, .sd04b, 33,
    [mintValidSlotPair issuedSd04bSchedule 0 3 9 true true .yes],
    ScheduledBlock.mk 1 1 [10, 11] [⟨0, true, none⟩],
    [⟨0, [(1, 1)]⟩],
    twoCondReportObs,
    ⟨[], 0, [], none⟩, 0⟩

theorem regression_r1_sd04b_singleton_self_declared_no_replay_rejected :
    TrialArmGate issuedSd04bSchedule r1SelfDeclaredSd04bAttack = false ∧
    dryRunTrialArmGate issuedSd04bSchedule r1SelfDeclaredSd04bAttack = false ∧
    TrialArmGate issuedSd04bSchedule
      { cleanSd04bSubmission with armPayload := ⟨[], 0, [], none⟩ } = false ∧
    TrialArmGate issuedSd04bSchedule
      { cleanSd04bSubmission with
          block := ScheduledBlock.mk 1 1 [10, 11] [⟨0, true, none⟩] } = false ∧
    (∀ sched : IssuedSchedule, ∀ t : TrialArmRecord,
      sched.arm = .sd04bShift →
      t.armPayload.sd04bReplayRows = none →
      TrialArmGate sched t = false) := by
  refine ⟨by decide, by decide, by decide, by decide, ?_⟩
  intro sched t harm hnone
  unfold TrialArmGate armSpecificGate
  rw [harm, hnone]
  cases deriveSd04bShiftPlan sched.issuedRows <;> exact band_false_right rfl

/-- Regression R2: Mutating anchor `speaker`, `event`, `blockId`, and `salt` metadata while leaving
`commitmentDigest` unchanged is rejected both when the account stays unmutated and when the account
is co-mutated to the forged metadata. -/
def r2BasePair : SealAnchorRecord × SealedAccount :=
  mintValidSlotPair issuedOrbSchedule 0 3 9 true true .yes

def r2MutatedAnchorOnly : SealAnchorRecord :=
  { r2BasePair.1 with speaker := 8, event := 19, blockId := 25, salt := [77] }

def r2CoMutatedAccountSameDigest : SealedAccount :=
  { r2BasePair.2 with speaker := 8, event := 19, blockId := 25, salt := [77] }

def r2SubmissionMutatedAnchor : TrialArmRecord :=
  { cleanOrbSubmission with
      sealedSlots := (r2MutatedAnchorOnly, r2BasePair.2) :: cleanOrbSubmission.sealedSlots.drop 1 }

def r2SubmissionCoMutatedSameDigest : TrialArmRecord :=
  { cleanOrbSubmission with
      sealedSlots :=
        (r2MutatedAnchorOnly, r2CoMutatedAccountSameDigest) ::
          cleanOrbSubmission.sealedSlots.drop 1 }

theorem regression_r2_anchor_metadata_mutation_same_digest_rejected :
    r2MutatedAnchorOnly.commitmentDigest = r2BasePair.1.commitmentDigest ∧
    r2CoMutatedAccountSameDigest.commitmentDigest = r2BasePair.1.commitmentDigest ∧
    sealGateScheduled issuedOrbSchedule 0 r2MutatedAnchorOnly r2BasePair.2 = false ∧
    sealGateScheduled issuedOrbSchedule 0 r2MutatedAnchorOnly r2CoMutatedAccountSameDigest = false ∧
    TrialArmGate issuedOrbSchedule r2SubmissionMutatedAnchor = false ∧
    TrialArmGate issuedOrbSchedule r2SubmissionCoMutatedSameDigest = false := by
  decide

/-- Regression R3: A validly committed pre-review `cannotTell` response is accepted by
`TrialArmGate` / `dryRunTrialArmGate`, retained in the full scheduled denominator `N = 4`, and
contributes `0` binary hits, whereas dropping that `cannotTell` row (`3` slots) is rejected. -/
def r3CannotTellSubmission : TrialArmRecord :=
  { cleanRimSubmission with
      sealedSlots := mkFourSealedSlots issuedRimSchedule .yes .cannotTell .no .yes }

def r3DroppedCannotTellSubmission : TrialArmRecord :=
  { r3CannotTellSubmission with
      sealedSlots := r3CannotTellSubmission.sealedSlots.take 3,
      block := ScheduledBlock.mk 4 3 [10, 11] (goodBlock4.outcomes.take 3) }

theorem regression_r3_valid_cannotTell_accepted_and_retained_in_denominator :
    dryRunTrialArmGate issuedRimSchedule r3CannotTellSubmission = true ∧
    (unsealedSlotResponses issuedRimSchedule 0 r3CannotTellSubmission.sealedSlots).length =
      issuedRimSchedule.plannedSlots ∧
    unsealedSlotResponses issuedRimSchedule 0 r3CannotTellSubmission.sealedSlots =
      [.binary true, .undecidedCannotTell, .binary false, .binary true] ∧
    countBinaryHits
      (unsealedSlotResponses issuedRimSchedule 0 r3CannotTellSubmission.sealedSlots)
      [true, true, false, true] = 3 ∧
    TrialArmGate issuedRimSchedule r3DroppedCannotTellSubmission = false := by
  decide

/-- Regression R4 (combined gate witness): a submission with singleton residual cell (`n = 1`)
is rejected by `scheduledHeldOutCovGate` and `TrialArmGate`. -/
def r4SingletonCellSubmission : TrialArmRecord :=
  { cleanOrbSubmission with
      heldOutCells := [⟨0, [(1, 1)]⟩, ⟨1, offsetFactorialCell⟩] }

theorem regression_r4_singleton_cell_submission_rejected :
    scheduledHeldOutCovGate [0, 1] 2 r4SingletonCellSubmission.heldOutCells = false ∧
    TrialArmGate issuedOrbSchedule r4SingletonCellSubmission = false := by
  decide

/-- Regression R5 (combined gate witness): observing only `1` condition per report cell (`singleCondReportObs`)
is rejected by `conditionedCellNoLeakageGate` and `TrialArmGate`, whereas `2` distinct conditions per
report cell with constant rate (`twoCondReportObs`) is accepted. -/
def r5SingleConditionSubmission : TrialArmRecord :=
  { cleanOrbSubmission with conditionedObs := singleCondReportObs }

theorem regression_r5_single_condition_per_cell_submission_rejected :
    conditionedCellNoLeakageGate [0, 1] singleCondReportObs = false ∧
    conditionedCellNoLeakageGate [0, 1] twoCondReportObs = true ∧
    TrialArmGate issuedOrbSchedule r5SingleConditionSubmission = false := by
  decide

/-- Regression R6 (`#524` `P1` condition-cloning exploit): replacing the `8` distinct `M-ORB-PAD`
conditions with `8` copies of the first condition `(-1, -1, -1)` in both schedule and submission
is rejected under the original `scheduleDigest` & seals, AND remains rejected even when
`scheduleDigest` and all `8` slot seals are freshly recomputed over the cloned schedule rows. -/
def r6ClonedOrbRows8 : List IssuedScheduleRow :=
  (rangeFrom 0 8).map (fun sl => .orbPadRow sl (-1) (-1) (-1))

def r6ClonedCases8 : List (Int × Int × Int) :=
  (rangeFrom 0 8).map (fun _ => (-1, -1, -1))

def r6ClonedScheduleOriginalDigest : IssuedSchedule :=
  { issuedOrbSchedule with issuedRows := r6ClonedOrbRows8 }

def r6ClonedSubmissionOriginalSeals : TrialArmRecord :=
  { cleanOrbSubmission with
      armPayload := ⟨r6ClonedCases8, 0, [], none⟩ }

def r6ClonedScheduleRehashed : IssuedSchedule :=
  sealIssuedSchedule r6ClonedScheduleOriginalDigest

def r6ClonedSubmissionRehashedSeals : TrialArmRecord :=
  { cleanOrbSubmission with
      sealedSlots := mkEightSealedSlots r6ClonedScheduleRehashed,
      armPayload := ⟨r6ClonedCases8, 0, [], none⟩ }

theorem regression_r6_m_orb_pad_schedule_condition_cloning_rejected :
    r6ClonedScheduleOriginalDigest.scheduleDigest = issuedOrbSchedule.scheduleDigest ∧
    computeIssuedScheduleDigest r6ClonedScheduleOriginalDigest ≠
      r6ClonedScheduleOriginalDigest.scheduleDigest ∧
    TrialArmGate issuedOrbSchedule r6ClonedSubmissionOriginalSeals = false ∧
    verifyIssuedSchedule r6ClonedScheduleOriginalDigest = false ∧
    TrialArmGate r6ClonedScheduleOriginalDigest r6ClonedSubmissionOriginalSeals = false ∧
    dryRunTrialArmGate r6ClonedScheduleOriginalDigest r6ClonedSubmissionOriginalSeals = false ∧
    r6ClonedScheduleRehashed.scheduleDigest =
      computeIssuedScheduleDigest r6ClonedScheduleRehashed ∧
    coversAllEightHbd r6ClonedCases8 = false ∧
    verifyIssuedSchedule r6ClonedScheduleRehashed = false ∧
    TrialArmGate r6ClonedScheduleRehashed r6ClonedSubmissionRehashedSeals = false ∧
    dryRunTrialArmGate r6ClonedScheduleRehashed r6ClonedSubmissionRehashedSeals = false := by
  decide

/-- Regression R7 (`#524` `P1` empty-schedule-rows exploit): removing every schedule row
(`issuedRows = []`) is rejected across all three arms (`M-ORB-PAD`, `C-RIM-FRESH`, `SD-04B`),
both for every arbitrary `(sched, t)` pair and concretely under original and recomputed digests. -/
def r7EmptyOrbOrig : IssuedSchedule :=
  { issuedOrbSchedule with issuedRows := [] }

def r7EmptyOrbRehashed : IssuedSchedule :=
  sealIssuedSchedule { issuedOrbSchedule with plannedSlots := 0, issuedRows := [] }

def r7EmptyRimOrig : IssuedSchedule :=
  { issuedRimSchedule with issuedRows := [] }

def r7EmptyRimRehashed : IssuedSchedule :=
  sealIssuedSchedule { issuedRimSchedule with plannedSlots := 0, issuedRows := [] }

def r7EmptySd04bOrig : IssuedSchedule :=
  { issuedSd04bSchedule with issuedRows := [] }

def r7EmptySd04bRehashed : IssuedSchedule :=
  sealIssuedSchedule { issuedSd04bSchedule with plannedSlots := 0, issuedRows := [] }

theorem regression_r7_empty_schedule_rows_rejected_all_three_arms :
    (∀ sched : IssuedSchedule, ∀ t : TrialArmRecord,
      sched.issuedRows = [] →
      verifyIssuedSchedule sched = false ∧
      TrialArmGate sched t = false ∧
      dryRunTrialArmGate sched t = false) ∧
    TrialArmGate r7EmptyOrbOrig cleanOrbSubmission = false ∧
    dryRunTrialArmGate r7EmptyOrbRehashed
      { cleanOrbSubmission with
          sealedSlots := [],
          block := ScheduledBlock.mk 0 0 [10, 11] [],
          armPayload := ⟨[], 0, [], none⟩ } = false ∧
    TrialArmGate r7EmptyRimOrig cleanRimSubmission = false ∧
    dryRunTrialArmGate r7EmptyRimRehashed
      { cleanRimSubmission with
          sealedSlots := [],
          block := ScheduledBlock.mk 0 0 [10, 11] [],
          armPayload := ⟨[], 0, [], none⟩ } = false ∧
    TrialArmGate r7EmptySd04bOrig cleanSd04bSubmission = false ∧
    dryRunTrialArmGate r7EmptySd04bRehashed
      { cleanSd04bSubmission with
          sealedSlots := [],
          block := ScheduledBlock.mk 0 0 [10, 11] [],
          armPayload := ⟨[], 0, [], some []⟩ } = false := by
  refine ⟨?_, by decide, by decide, by decide, by decide, by decide, by decide⟩
  intro sched t hempty
  have hv : verifyIssuedSchedule sched = false := by
    unfold verifyIssuedSchedule
    rw [hempty]
    rfl
  have ht : TrialArmGate sched t = false := by
    unfold TrialArmGate
    rw [hv]
    rfl
  have hdr : dryRunTrialArmGate sched t = false := by
    unfold dryRunTrialArmGate
    rw [ht]
    rfl
  exact ⟨hv, ht, hdr⟩

/-- Regression LA-03: mutating `forecastTick` in replay rows (`9 ≠ 5`, even while `9 < 10`)
or injecting an invalid `postShiftSign` (`0`) into schedule rows is rejected across
`deriveSd04bShiftPlan`, `verifyIssuedSchedule`, `TrialArmGate`, and `dryRunTrialArmGate`. -/
def la03MutatedForecastTickRows : List Opponent.ReplayRow :=
  Opponent.blindRows.map (fun r => { r with forecastTick := 9 })

def la03MutatedForecastSubmission : TrialArmRecord :=
  { cleanSd04bSubmission with armPayload := ⟨[], 0, [], some la03MutatedForecastTickRows⟩ }

def la03InvalidSignSchedule : IssuedSchedule :=
  sealIssuedSchedule
    { issuedSd04bSchedule with
        issuedRows :=
          [ .sd04bShiftRow 0 5 10 0,
            .sd04bShiftRow 1 5 20 (-1),
            .sd04bShiftRow 2 5 20 (-1),
            .sd04bShiftRow 3 5 10 (-1) ] }

theorem regression_la03_sd04b_forecast_tick_and_post_shift_sign_rejected :
    Opponent.replayGate la03MutatedForecastTickRows = true ∧
    TrialArmGate issuedSd04bSchedule la03MutatedForecastSubmission = false ∧
    dryRunTrialArmGate issuedSd04bSchedule la03MutatedForecastSubmission = false ∧
    deriveSd04bShiftPlan la03InvalidSignSchedule.issuedRows = none ∧
    verifyIssuedSchedule la03InvalidSignSchedule = false ∧
    armSpecificGate la03InvalidSignSchedule cleanSd04bSubmission.armPayload = false := by
  decide

end Chalmers.PreregisteredTabletopSeal

#print axioms Chalmers.PreregisteredTabletopSeal.frameCommitmentTuple_injective_metadata
#print axioms Chalmers.PreregisteredTabletopSeal.unsealScheduledResponse_admits_cannotTell_and_rejects_noticedLater
#print axioms Chalmers.PreregisteredTabletopSeal.sealGateScheduled_rejects_anchor_metadata_or_late_commit
#print axioms Chalmers.PreregisteredTabletopSeal.der16571_proxy_disagrees_and_answer_recovery
#print axioms Chalmers.PreregisteredTabletopSeal.postselectionFree_rejects_dropped_or_gap
#print axioms Chalmers.PreregisteredTabletopSeal.zeroCovGate_iff_ge_two
#print axioms Chalmers.PreregisteredTabletopSeal.pairedZeroCov_iff
#print axioms Chalmers.PreregisteredTabletopSeal.regression_r4_singleton_residual_pair_rejected
#print axioms Chalmers.PreregisteredTabletopSeal.regression_r5_single_condition_cell_universal_rejection
#print axioms Chalmers.PreregisteredTabletopSeal.Opponent.seal_violation_rejected
#print axioms Chalmers.PreregisteredTabletopSeal.Opponent.retrospective_forgery_rejected
#print axioms Chalmers.PreregisteredTabletopSeal.Opponent.preregistered_dry_run_accepted
#print axioms Chalmers.PreregisteredTabletopSeal.Opponent.wrong_denominator_rejected
#print axioms Chalmers.PreregisteredTabletopSeal.Opponent.incomplete_rows_rejected
#print axioms Chalmers.PreregisteredTabletopSeal.Opponent.missed_click_postselection_rejected
#print axioms Chalmers.PreregisteredTabletopSeal.Opponent.full_denominator_controls_accepted
#print axioms Chalmers.PreregisteredTabletopSeal.Opponent.missed_click_exact_counts
#print axioms Chalmers.PreregisteredTabletopSeal.Opponent.nonzero_covariance_rejected
#print axioms Chalmers.PreregisteredTabletopSeal.Opponent.paired_error_attack_rejected
#print axioms Chalmers.PreregisteredTabletopSeal.Opponent.paired_error_control_accepted
#print axioms Chalmers.PreregisteredTabletopSeal.Opponent.initial_word_postselection_rejected
#print axioms Chalmers.PreregisteredTabletopSeal.Opponent.initial_word_control_accepted
#print axioms Chalmers.PreregisteredTabletopSeal.Opponent.initial_word_exact_counts
#print axioms Chalmers.PreregisteredTabletopSeal.Opponent.yoked_replay_leakage_rejected
#print axioms Chalmers.PreregisteredTabletopSeal.Opponent.blinded_replay_control_accepted
#print axioms Chalmers.PreregisteredTabletopSeal.Opponent.yoked_replay_exact_counts
#print axioms Chalmers.PreregisteredTabletopSeal.TrialArm_protocol_bindings
#print axioms Chalmers.PreregisteredTabletopSeal.verifyIssuedSchedule_rejects_digest_mismatch
#print axioms Chalmers.PreregisteredTabletopSeal.dryRunTrialArmGate_iff_and_live_block
#print axioms Chalmers.PreregisteredTabletopSeal.clean_scheduled_arms_accepted_and_live_blocked
#print axioms Chalmers.PreregisteredTabletopSeal.regression_r1_sd04b_singleton_self_declared_no_replay_rejected
#print axioms Chalmers.PreregisteredTabletopSeal.regression_r2_anchor_metadata_mutation_same_digest_rejected
#print axioms Chalmers.PreregisteredTabletopSeal.regression_r3_valid_cannotTell_accepted_and_retained_in_denominator
#print axioms Chalmers.PreregisteredTabletopSeal.regression_r4_singleton_cell_submission_rejected
#print axioms Chalmers.PreregisteredTabletopSeal.regression_r5_single_condition_per_cell_submission_rejected
#print axioms Chalmers.PreregisteredTabletopSeal.regression_r6_m_orb_pad_schedule_condition_cloning_rejected
#print axioms Chalmers.PreregisteredTabletopSeal.regression_r7_empty_schedule_rows_rejected_all_three_arms
#print axioms Chalmers.PreregisteredTabletopSeal.regression_la03_sd04b_forecast_tick_and_post_shift_sign_rejected
