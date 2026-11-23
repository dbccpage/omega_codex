import Init

/-!
Preregistered Tabletop Commitment-Seal & Statistical Gate Calculus (`M5-Harness`).

Consolidated from verified off-context swarm certificates (`evidence/m5_tabletop_seal_harness_swarm_receipt.json`):
- Proposer (`01_proposer_fugu_ultra`, `fugu:fugu-ultra`, `resp-b6462ec82ffc`,
  `sha256:f48c888dbc3d5ec83fd5029156bac84aabbfee1127ee23ebe53134a5947323d6`)
- Opponent (`02_opponent_openai_frontier`, `openai:gpt-6.2-sol`, `resp_0b47cc5a10e546aa016b0380b7653c87d2a75421752842336f`,
  `sha256:ab2f96d8fad9b2198a039342def05d4df9bd9b689f4104d3873ecd71a4d99366`)

All results hold conditionally on their declared terms (`Terms`, `supplies_terms`, `holds_on`).
All concrete witnesses are synthetic dry-run fixtures (`0` live human trials and `0` live hardware trials claimed).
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

/-! ## 1. `DER-16571` Pre-Review Commitment Seal Ordering, Readback & Unsealing -/

inductive Answer where
  | yes
  | no
  | cannotTell
  | noticedLater
  deriving DecidableEq

structure SealedAccount where
  speaker : Nat
  event : Nat
  commitTick : Nat
  reviewTick : Nat
  sealedBeforeReview : Bool
  confirmedAtReadback : Bool
  commitMatchesReveal : Bool
  answer : Answer
  deriving DecidableEq

def answerBool : Answer → Option Bool
  | .yes => some true
  | .no => some false
  | .cannotTell => none
  | .noticedLater => none

/-- Pre-review seal gate on declared terms: speaker/event match, strict `commitTick < reviewTick`,
`sealedBeforeReview`, `confirmedAtReadback`, and cryptographic reveal parity `commitMatchesReveal`. -/
def sealGate (s e : Nat) (a : SealedAccount) : Bool :=
  decide (a.speaker = s) && decide (a.event = e) &&
    decide (a.commitTick < a.reviewTick) && a.sealedBeforeReview &&
    a.confirmedAtReadback && a.commitMatchesReveal

def gateOpt (g : Bool) (o : Option Bool) : Option Bool :=
  match g with
  | true => o
  | false => none

def unsealAttribution (s e : Nat) (a : SealedAccount) : Option Bool :=
  gateOpt (sealGate s e a) (answerBool a.answer)

private theorem gateOpt_of_false {g : Bool} (o : Option Bool) (h : g = false) :
    gateOpt g o = none := by
  subst h
  rfl

private theorem gateOpt_of_true {g : Bool} (o : Option Bool) (h : g = true) :
    gateOpt g o = o := by
  subst h
  rfl

private theorem gateOpt_of_none (g : Bool) {o : Option Bool} (h : o = none) :
    gateOpt g o = none := by
  subst h
  cases g <;> rfl

private theorem gate_of_gateOpt_some {g : Bool} {o : Option Bool} {b : Bool}
    (h : gateOpt g o = some b) : g = true := by
  cases g with
  | true => rfl
  | false =>
    have h1 : (none : Option Bool) = some b := h
    cases h1

private theorem value_of_gateOpt_some {g : Bool} {o : Option Bool} {b : Bool}
    (h : gateOpt g o = some b) : o = some b := by
  cases g with
  | true => exact h
  | false =>
    have h1 : (none : Option Bool) = some b := h
    cases h1

private theorem exists_of_isSome {o : Option Bool} (h : o.isSome = true) :
    ∃ b, o = some b := by
  cases o with
  | none =>
    have h1 : false = true := h
    cases h1
  | some b => exact ⟨b, rfl⟩

private theorem isSome_of_eq_none {o : Option Bool} (h : o = none) : o.isSome = false := by
  subst h
  rfl

theorem sealGate_iff (s e : Nat) (a : SealedAccount) :
    sealGate s e a = true ↔
      (a.speaker = s ∧ a.event = e ∧ a.commitTick < a.reviewTick ∧
        a.sealedBeforeReview = true ∧ a.confirmedAtReadback = true ∧
        a.commitMatchesReveal = true) := by
  constructor
  · intro h
    unfold sealGate at h
    have h5 := band_left h
    have hm := band_right h
    have h4 := band_left h5
    have hc := band_right h5
    have h3 := band_left h4
    have hs := band_right h4
    have h2 := band_left h3
    have ht := band_right h3
    have h1 := band_left h2
    have he := band_right h2
    exact ⟨of_decide_eq_true h1, of_decide_eq_true he, of_decide_eq_true ht, hs, hc, hm⟩
  · intro ⟨h1, h2, h3, h4, h5, h6⟩
    unfold sealGate
    exact band_intro (band_intro (band_intro (band_intro (band_intro
      (decide_eq_true h1) (decide_eq_true h2)) (decide_eq_true h3)) h4) h5) h6

theorem unsealAttribution_some_iff (s e : Nat) (a : SealedAccount) (b : Bool) :
    unsealAttribution s e a = some b ↔
      (sealGate s e a = true ∧
        ((b = true ∧ a.answer = .yes) ∨ (b = false ∧ a.answer = .no))) := by
  constructor
  · intro h
    unfold unsealAttribution at h
    have hg : sealGate s e a = true := gate_of_gateOpt_some h
    have hv : answerBool a.answer = some b := value_of_gateOpt_some h
    refine ⟨hg, ?_⟩
    cases ha : a.answer with
    | yes =>
      rw [ha] at hv
      injection hv with hb
      exact Or.inl ⟨hb.symm, rfl⟩
    | no =>
      rw [ha] at hv
      injection hv with hb
      exact Or.inr ⟨hb.symm, rfl⟩
    | cannotTell =>
      rw [ha] at hv
      cases hv
    | noticedLater =>
      rw [ha] at hv
      cases hv
  · intro ⟨hg, hbranch⟩
    unfold unsealAttribution
    rw [gateOpt_of_true _ hg]
    cases hbranch with
    | inl hy =>
      rw [hy.1, hy.2]
      rfl
    | inr hn =>
      rw [hn.1, hn.2]
      rfl

theorem unsealAttribution_rejects_defects (s e : Nat) (a : SealedAccount)
    (hbad :
      a.speaker ≠ s ∨ a.event ≠ e ∨ a.reviewTick ≤ a.commitTick ∨
        a.sealedBeforeReview = false ∨ a.confirmedAtReadback = false ∨
        a.commitMatchesReveal = false ∨ a.answer = .cannotTell ∨
        a.answer = .noticedLater) :
    unsealAttribution s e a = none := by
  cases h : unsealAttribution s e a with
  | none => rfl
  | some b =>
    have ⟨hg, hbranch⟩ := (unsealAttribution_some_iff s e a b).mp h
    have ⟨hs, he, hlt, hsb, hcr, hcm⟩ := (sealGate_iff s e a).mp hg
    apply False.elim
    cases hbad with
    | inl d => exact d hs
    | inr r1 =>
      cases r1 with
      | inl d => exact d he
      | inr r2 =>
        cases r2 with
        | inl d => exact Nat.lt_irrefl a.commitTick (Nat.lt_of_lt_of_le hlt d)
        | inr r3 =>
          cases r3 with
          | inl d =>
            rw [hsb] at d
            cases d
          | inr r4 =>
            cases r4 with
            | inl d =>
              rw [hcr] at d
              cases d
            | inr r5 =>
              cases r5 with
              | inl d =>
                rw [hcm] at d
                cases d
              | inr r6 =>
                cases r6 with
                | inl d =>
                  cases hbranch with
                  | inl hy => rw [hy.2] at d; cases d
                  | inr hn => rw [hn.2] at d; cases d
                | inr d =>
                  cases hbranch with
                  | inl hy => rw [hy.2] at d; cases d
                  | inr hn => rw [hn.2] at d; cases d

def mkAccount (commitTick reviewTick : Nat) (sb cr cm : Bool) (ans : Answer) :
    SealedAccount :=
  SealedAccount.mk 7 42 commitTick reviewTick sb cr cm ans

theorem der16571_account_controls :
    unsealAttribution 7 42 (mkAccount 3 9 true true true .yes) = some true ∧
    unsealAttribution 7 42 (mkAccount 3 9 true true true .no) = some false ∧
    unsealAttribution 8 42 (mkAccount 3 9 true true true .yes) = none ∧
    unsealAttribution 7 43 (mkAccount 3 9 true true true .yes) = none ∧
    unsealAttribution 7 42 (mkAccount 9 9 true true true .yes) = none ∧
    unsealAttribution 7 42 (mkAccount 10 9 true true true .yes) = none ∧
    unsealAttribution 7 42 (mkAccount 3 9 false true true .yes) = none ∧
    unsealAttribution 7 42 (mkAccount 3 9 true false true .yes) = none ∧
    unsealAttribution 7 42 (mkAccount 3 9 true true false .yes) = none ∧
    unsealAttribution 7 42 (mkAccount 3 9 true true true .cannotTell) = none ∧
    unsealAttribution 7 42 (mkAccount 3 9 true true true .noticedLater) = none := by
  decide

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
    rw [h0, h1]
    decide
  · refine ⟨⟨0, by change pred 0 ≠ true; rw [h0]; decide⟩, ?_⟩
    unfold proxyHits4 pulse4 sealedAnswer4
    change (if pred 0 == true then 1 else 0) + (if pred 0 == false then 1 else 0) +
      (if pred 1 == true then 1 else 0) + (if pred 1 == false then 1 else 0) = 2
    rw [h0, h1]
    decide
  · refine ⟨⟨1, by change pred 0 ≠ false; rw [h0]; decide⟩, ?_⟩
    unfold proxyHits4 pulse4 sealedAnswer4
    change (if pred 0 == true then 1 else 0) + (if pred 0 == false then 1 else 0) +
      (if pred 1 == true then 1 else 0) + (if pred 1 == false then 1 else 0) = 2
    rw [h0, h1]
    decide
  · refine ⟨⟨1, by change pred 0 ≠ false; rw [h0]; decide⟩, ?_⟩
    unfold proxyHits4 pulse4 sealedAnswer4
    change (if pred 0 == true then 1 else 0) + (if pred 0 == false then 1 else 0) +
      (if pred 1 == true then 1 else 0) + (if pred 1 == false then 1 else 0) = 2
    rw [h0, h1]
    decide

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

def slotOk (fs : List Nat) (r : SlotRecord) : Bool :=
  match r.clicked, r.fallback with
  | true, _ => true
  | false, some f => memNat f fs
  | false, none => false

def allSlotsOk (fs : List Nat) : List SlotRecord → Bool
  | [] => true
  | r :: rs => slotOk fs r && allSlotsOk fs rs

def postselectionFree (b : ScheduledBlock) : Bool :=
  decide (0 < b.issuedSlots) && decide (b.recordedSlots = b.issuedSlots) &&
    decide (b.outcomes.length = b.issuedSlots) &&
    allSlotsOk b.declaredFallbacks b.outcomes

private theorem slotOk_iff_missed (fs : List Nat) (r : SlotRecord) :
    slotOk fs r = true ↔
      (r.clicked = false → ∃ f, r.fallback = some f ∧ memNat f fs = true) := by
  cases r with
  | mk slot clicked fallback =>
    cases clicked with
    | true =>
      constructor
      · intro _ hc; cases hc
      · intro _; rfl
    | false =>
      cases fallback with
      | none =>
        constructor
        · intro h; cases h
        · intro h
          have ⟨f, hf, _⟩ := h rfl
          cases hf
      | some f =>
        constructor
        · intro h _; exact ⟨f, rfl, h⟩
        · intro h
          have ⟨g, hg, hm⟩ := h rfl
          injection hg with hfg
          subst hfg
          exact hm

private theorem allSlotsOk_iff (fs : List Nat) :
    (rs : List SlotRecord) →
      (allSlotsOk fs rs = true ↔
        ∀ r : SlotRecord, List.Mem r rs → r.clicked = false →
          ∃ f, r.fallback = some f ∧ memNat f fs = true)
  | [] => by
      constructor
      · intro _ r hm; nomatch hm
      · intro _; rfl
  | r :: xs => by
      constructor
      · intro h q hmem hc
        cases hmem with
        | head _ => exact (slotOk_iff_missed fs r).mp (band_left h) hc
        | tail _ hm => exact (allSlotsOk_iff fs xs).mp (band_right h) q hm hc
      · intro hall
        have hr : slotOk fs r = true :=
          (slotOk_iff_missed fs r).mpr (fun hc => hall r (List.Mem.head xs) hc)
        have hxs : allSlotsOk fs xs = true :=
          (allSlotsOk_iff fs xs).mpr (fun q hm hc => hall q (List.Mem.tail r hm) hc)
        exact band_intro hr hxs

theorem postselectionFree_iff (b : ScheduledBlock) :
    postselectionFree b = true ↔
      (0 < b.issuedSlots ∧ b.recordedSlots = b.issuedSlots ∧
        b.outcomes.length = b.issuedSlots ∧
        (∀ r : SlotRecord, List.Mem r b.outcomes → r.clicked = false →
          ∃ f, r.fallback = some f ∧ memNat f b.declaredFallbacks = true)) := by
  constructor
  · intro h
    unfold postselectionFree at h
    have h3 := band_left h
    have hA := band_right h
    have h2 := band_left h3
    have hL := band_right h3
    have h0 := band_left h2
    have hR := band_right h2
    exact ⟨of_decide_eq_true h0, of_decide_eq_true hR, of_decide_eq_true hL,
      (allSlotsOk_iff b.declaredFallbacks b.outcomes).mp hA⟩
  · intro ⟨h0, hR, hL, hall⟩
    unfold postselectionFree
    exact band_intro (band_intro (band_intro
      (decide_eq_true h0) (decide_eq_true hR)) (decide_eq_true hL))
      ((allSlotsOk_iff b.declaredFallbacks b.outcomes).mpr hall)

theorem postselectionFree_rejects_defects (b : ScheduledBlock)
    (hbad :
      b.issuedSlots = 0 ∨ b.recordedSlots ≠ b.issuedSlots ∨
        b.outcomes.length ≠ b.issuedSlots ∨
        (∃ r : SlotRecord, List.Mem r b.outcomes ∧ r.clicked = false ∧
          (r.fallback = none ∨
            ∃ f, r.fallback = some f ∧ memNat f b.declaredFallbacks = false))) :
    postselectionFree b = false := by
  cases hp : postselectionFree b with
  | false => rfl
  | true =>
    have ⟨h0, hR, hL, hall⟩ := (postselectionFree_iff b).mp hp
    apply False.elim
    cases hbad with
    | inl d =>
      rw [d] at h0
      exact Nat.lt_irrefl 0 h0
    | inr r1 =>
      cases r1 with
      | inl d => exact d hR
      | inr r2 =>
        cases r2 with
        | inl d => exact d hL
        | inr r3 =>
          have ⟨r, hmem, hc, hfb⟩ := r3
          have ⟨g, hg, hmg⟩ := hall r hmem hc
          cases hfb with
          | inl hnone =>
            rw [hnone] at hg
            cases hg
          | inr hbadf =>
            have ⟨f, hf, hmf⟩ := hbadf
            rw [hf] at hg
            injection hg with hfg
            subst hfg
            rw [hmg] at hmf
            cases hmf

def mkSlot (i : Nat) (c : Bool) (f : Option Nat) : SlotRecord :=
  SlotRecord.mk i c f

def goodBlock : ScheduledBlock :=
  ScheduledBlock.mk 4 4 [900, 901]
    [mkSlot 0 true none, mkSlot 1 false (some 900), mkSlot 2 true none,
      mkSlot 3 false (some 901)]

def emptyBlock : ScheduledBlock :=
  ScheduledBlock.mk 0 0 [900] []

def droppedBlock : ScheduledBlock :=
  ScheduledBlock.mk 4 3 [900, 901]
    [mkSlot 0 true none, mkSlot 2 true none, mkSlot 3 false (some 901)]

def gapBlock : ScheduledBlock :=
  ScheduledBlock.mk 4 4 [900, 901]
    [mkSlot 0 true none, mkSlot 2 true none, mkSlot 3 false (some 901)]

def unmappedBlock : ScheduledBlock :=
  ScheduledBlock.mk 4 4 [900, 901]
    [mkSlot 0 true none, mkSlot 1 false none, mkSlot 2 true none,
      mkSlot 3 false (some 901)]

def undeclaredBlock : ScheduledBlock :=
  ScheduledBlock.mk 4 4 [900, 901]
    [mkSlot 0 true none, mkSlot 1 false (some 777), mkSlot 2 true none,
      mkSlot 3 false (some 901)]

theorem postselectionFree_fixture_controls :
    postselectionFree goodBlock = true ∧
    postselectionFree emptyBlock = false ∧
    postselectionFree droppedBlock = false ∧
    postselectionFree gapBlock = false ∧
    postselectionFree unmappedBlock = false ∧
    postselectionFree undeclaredBlock = false := by
  decide

/-! ## 3. `AB-PHYS-13` Cleared-Denominator Exact Integer Paired-Error Covariance Gate -/

def exactZeroCov (N : Nat) (sumA sumB sumAB : Int) : Bool :=
  decide ((N : Int) * sumAB = sumA * sumB)

def zeroCovGate (N : Nat) (sumA sumB sumAB : Int) : Bool :=
  decide (0 < N) && exactZeroCov N sumA sumB sumAB

def pairSumA : List (Int × Int) → Int
  | [] => 0
  | p :: ps => p.1 + pairSumA ps

def pairSumB : List (Int × Int) → Int
  | [] => 0
  | p :: ps => p.2 + pairSumB ps

def pairSumAB : List (Int × Int) → Int
  | [] => 0
  | p :: ps => p.1 * p.2 + pairSumAB ps

/-- Exact paired-error zero-covariance check (`AB-PHYS-13`) taking `N` and all three sums from
the same unfiltered list of paired residuals. -/
def pairedZeroCov (ps : List (Int × Int)) : Bool :=
  zeroCovGate ps.length (pairSumA ps) (pairSumB ps) (pairSumAB ps)

theorem zeroCovGate_iff_and_empty_guard (N : Nat) (sumA sumB sumAB : Int) :
    (zeroCovGate N sumA sumB sumAB = true ↔
      (0 < N ∧ (N : Int) * sumAB = sumA * sumB)) ∧
    zeroCovGate 0 sumA sumB sumAB = false ∧
    exactZeroCov 0 0 3 5 = true := by
  refine ⟨?_, ?_, by decide⟩
  · constructor
    · intro h
      unfold zeroCovGate exactZeroCov at h
      exact ⟨of_decide_eq_true (band_left h), of_decide_eq_true (band_right h)⟩
    · intro ⟨hN, hcov⟩
      unfold zeroCovGate exactZeroCov
      exact band_intro (decide_eq_true hN) (decide_eq_true hcov)
  · unfold zeroCovGate
    exact band_false_left (decide_eq_false (Nat.lt_irrefl 0))

theorem pairedZeroCov_iff (ps : List (Int × Int)) :
    pairedZeroCov ps = true ↔
      (0 < ps.length ∧
        (ps.length : Int) * pairSumAB ps = pairSumA ps * pairSumB ps) :=
  (zeroCovGate_iff_and_empty_guard ps.length (pairSumA ps) (pairSumB ps) (pairSumAB ps)).1

theorem pairedZeroCov_rejects_empty_and_correlated (ps : List (Int × Int)) :
    pairedZeroCov [] = false ∧
    ((ps.length : Int) * pairSumAB ps ≠ pairSumA ps * pairSumB ps →
      pairedZeroCov ps = false) := by
  refine ⟨by decide, ?_⟩
  intro hne
  cases hp : pairedZeroCov ps with
  | false => rfl
  | true =>
    have ⟨_, heq⟩ := (pairedZeroCov_iff ps).mp hp
    exact False.elim (hne heq)

def balancedCell : List (Int × Int) := [(1, 1), (1, -1), (-1, 1), (-1, -1)]
def offsetFactorialCell : List (Int × Int) := [(1, 2), (1, 5), (3, 2), (3, 5)]
def correlatedCell : List (Int × Int) := [(1, 1), (-1, -1), (2, 2), (-2, -2)]
def anticorrelatedCell : List (Int × Int) := [(1, -1), (-1, 1)]

theorem pairedZeroCov_fixture_controls :
    pairedZeroCov balancedCell = true ∧
    pairedZeroCov offsetFactorialCell = true ∧
    pairedZeroCov correlatedCell = false ∧
    pairedZeroCov anticorrelatedCell = false := by
  decide

/-! ## 4. Combined Trial-Arm Gate & Zero-Live-Trials Firewall (`QP-03`, `CH-01`, `SD-04B`) -/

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

def armProtocol : TrialArm → ProtocolId
  | .mOrbPad => .qp03
  | .cRimFresh => .ch01
  | .sd04bShift => .sd04b

def protocolBeq : ProtocolId → ProtocolId → Bool
  | .qp03, .qp03 => true
  | .ch01, .ch01 => true
  | .sd04b, .sd04b => true
  | _, _ => false

private theorem protocolBeq_iff (p q : ProtocolId) :
    protocolBeq p q = true ↔ p = q := by
  cases p <;> cases q <;> decide

structure TrialArmRecord where
  arm : TrialArm
  declaredProtocol : ProtocolId
  speaker : Nat
  event : Nat
  account : SealedAccount
  block : ScheduledBlock
  residuals : List (Int × Int)
  liveTrialsClaimed : Nat

def TrialArmGate (t : TrialArmRecord) : Bool :=
  protocolBeq (armProtocol t.arm) t.declaredProtocol &&
    (unsealAttribution t.speaker t.event t.account).isSome &&
    postselectionFree t.block && pairedZeroCov t.residuals

def dryRunTrialArmGate (t : TrialArmRecord) : Bool :=
  TrialArmGate t && decide (t.liveTrialsClaimed = 0)

theorem TrialArm_protocol_bindings :
    armProtocol .mOrbPad = .qp03 ∧
    armProtocol .cRimFresh = .ch01 ∧
    armProtocol .sd04bShift = .sd04b :=
  ⟨rfl, rfl, rfl⟩

theorem TrialArmGate_iff (t : TrialArmRecord) :
    TrialArmGate t = true ↔
      (armProtocol t.arm = t.declaredProtocol ∧
        (unsealAttribution t.speaker t.event t.account).isSome = true ∧
        postselectionFree t.block = true ∧
        pairedZeroCov t.residuals = true) := by
  constructor
  · intro h
    unfold TrialArmGate at h
    have h3 := band_left h
    have hZ := band_right h
    have h2 := band_left h3
    have hS := band_right h3
    have hP := band_left h2
    have hU := band_right h2
    exact ⟨(protocolBeq_iff _ _).mp hP, hU, hS, hZ⟩
  · intro ⟨hP, hU, hS, hZ⟩
    unfold TrialArmGate
    exact band_intro (band_intro (band_intro ((protocolBeq_iff _ _).mpr hP) hU) hS) hZ

theorem TrialArmGate_seal_conditions (t : TrialArmRecord)
    (h : TrialArmGate t = true) :
    sealGate t.speaker t.event t.account = true ∧
      (t.account.answer = .yes ∨ t.account.answer = .no) := by
  have hU := ((TrialArmGate_iff t).mp h).2.1
  cases exists_of_isSome hU with
  | intro b hb =>
    have ⟨hg, hbr⟩ := (unsealAttribution_some_iff t.speaker t.event t.account b).mp hb
    refine ⟨hg, ?_⟩
    cases hbr with
    | inl hy => exact Or.inl hy.2
    | inr hn => exact Or.inr hn.2

theorem TrialArmGate_rejects_defects (t : TrialArmRecord)
    (hbad :
      armProtocol t.arm ≠ t.declaredProtocol ∨
        unsealAttribution t.speaker t.event t.account = none ∨
        postselectionFree t.block = false ∨
        pairedZeroCov t.residuals = false) :
    TrialArmGate t = false := by
  cases hg : TrialArmGate t with
  | false => rfl
  | true =>
    have ⟨hP, hU, hS, hZ⟩ := (TrialArmGate_iff t).mp hg
    apply False.elim
    cases hbad with
    | inl d => exact d hP
    | inr r1 =>
      cases r1 with
      | inl d =>
        have hf := isSome_of_eq_none d
        rw [hU] at hf
        cases hf
      | inr r2 =>
        cases r2 with
        | inl d => rw [hS] at d; cases d
        | inr d => rw [hZ] at d; cases d

theorem dryRunTrialArmGate_iff_and_live_block (t : TrialArmRecord) :
    (dryRunTrialArmGate t = true ↔
      (TrialArmGate t = true ∧ t.liveTrialsClaimed = 0)) ∧
    (t.liveTrialsClaimed ≠ 0 → dryRunTrialArmGate t = false) := by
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

def mkArm (arm : TrialArm) (p : ProtocolId) (acct : SealedAccount)
    (blk : ScheduledBlock) (res : List (Int × Int)) (live : Nat) : TrialArmRecord :=
  TrialArmRecord.mk arm p 7 42 acct blk res live

def orbArm : TrialArmRecord :=
  mkArm .mOrbPad .qp03 (mkAccount 3 9 true true true .yes) goodBlock balancedCell 0

def rimArm : TrialArmRecord :=
  mkArm .cRimFresh .ch01 (mkAccount 2 5 true true true .no) goodBlock offsetFactorialCell 0

def shiftArm : TrialArmRecord :=
  mkArm .sd04bShift .sd04b (mkAccount 1 4 true true true .yes) goodBlock balancedCell 0

def mismatchArm : TrialArmRecord :=
  mkArm .mOrbPad .ch01 (mkAccount 3 9 true true true .yes) goodBlock balancedCell 0

def retroArm : TrialArmRecord :=
  mkArm .cRimFresh .ch01 (mkAccount 2 5 true true true .noticedLater) goodBlock balancedCell 0

def postselectedArm : TrialArmRecord :=
  mkArm .sd04bShift .sd04b (mkAccount 1 4 true true true .yes) droppedBlock balancedCell 0

def correlatedArm : TrialArmRecord :=
  mkArm .mOrbPad .qp03 (mkAccount 3 9 true true true .yes) goodBlock correlatedCell 0

def liveArm : TrialArmRecord :=
  mkArm .mOrbPad .qp03 (mkAccount 3 9 true true true .yes) goodBlock balancedCell 1

theorem dryRunTrialArmGate_fixture_controls :
    dryRunTrialArmGate orbArm = true ∧
    dryRunTrialArmGate rimArm = true ∧
    dryRunTrialArmGate shiftArm = true ∧
    TrialArmGate mismatchArm = false ∧
    TrialArmGate retroArm = false ∧
    TrialArmGate postselectedArm = false ∧
    TrialArmGate correlatedArm = false ∧
    TrialArmGate liveArm = true ∧
    dryRunTrialArmGate liveArm = false := by
  decide

/-! ## 5. Adversarial Counterexample Suite (`02_opponent_openai_frontier`) -/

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

def covarianceGate (rows : List ErrorPair) : Bool := decide (clearedCov rows = 0)

theorem nonzero_covariance_rejected (rows : List ErrorPair) (h : clearedCov rows ≠ 0) :
    covarianceGate rows = false := by
  cases hg : covarianceGate rows with
  | false => rfl
  | true =>
    have hz : clearedCov rows = 0 :=
      of_decide_eq_true (show decide (clearedCov rows = 0) = true from hg)
    exact False.elim (h hz)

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

def replayGate (rows : List ReplayRow) : Bool :=
  decide (rows.map (fun r => (r.id, r.shiftTick)) = shiftPlan) &&
    decide (earlyCueCount rows = 0) &&
    rows.all (fun r => decide (r.forecastTick < r.shiftTick))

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

end Chalmers.PreregisteredTabletopSeal

#print axioms Chalmers.PreregisteredTabletopSeal.sealGate_iff
#print axioms Chalmers.PreregisteredTabletopSeal.unsealAttribution_some_iff
#print axioms Chalmers.PreregisteredTabletopSeal.unsealAttribution_rejects_defects
#print axioms Chalmers.PreregisteredTabletopSeal.der16571_account_controls
#print axioms Chalmers.PreregisteredTabletopSeal.der16571_proxy_disagrees_and_answer_recovery
#print axioms Chalmers.PreregisteredTabletopSeal.postselectionFree_iff
#print axioms Chalmers.PreregisteredTabletopSeal.postselectionFree_rejects_defects
#print axioms Chalmers.PreregisteredTabletopSeal.postselectionFree_fixture_controls
#print axioms Chalmers.PreregisteredTabletopSeal.zeroCovGate_iff_and_empty_guard
#print axioms Chalmers.PreregisteredTabletopSeal.pairedZeroCov_iff
#print axioms Chalmers.PreregisteredTabletopSeal.pairedZeroCov_rejects_empty_and_correlated
#print axioms Chalmers.PreregisteredTabletopSeal.pairedZeroCov_fixture_controls
#print axioms Chalmers.PreregisteredTabletopSeal.TrialArm_protocol_bindings
#print axioms Chalmers.PreregisteredTabletopSeal.TrialArmGate_iff
#print axioms Chalmers.PreregisteredTabletopSeal.TrialArmGate_seal_conditions
#print axioms Chalmers.PreregisteredTabletopSeal.TrialArmGate_rejects_defects
#print axioms Chalmers.PreregisteredTabletopSeal.dryRunTrialArmGate_iff_and_live_block
#print axioms Chalmers.PreregisteredTabletopSeal.dryRunTrialArmGate_fixture_controls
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
