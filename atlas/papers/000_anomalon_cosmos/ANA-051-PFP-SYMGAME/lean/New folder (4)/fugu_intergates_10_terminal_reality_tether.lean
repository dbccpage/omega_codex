/-
  Intergate 10: Terminal Reality Tether
  PFP-IG-10-TERMINAL-REALITY-TETHER
  Empirical Grounding & Claim Hygiene Tether
  AuthorityEffect: None
-/

/-- Authority effects an intergate may carry. -/
inductive AuthorityEffect where
  | noAuthority
  | advisory
  | binding
  deriving Repr, BEq, DecidableEq

/-- Refusal codes emitted by the terminal reality tether. -/
inductive RefusalCode where
  | HYPE_WORD_DETECTED
  | SUMMARY_PARTS_MISSING
  | RECEIPT_MISSING
  | RECEIPT_NOT_ACCEPTED
  deriving Repr, BEq, DecidableEq

/-- Result of running the intergate checker. -/
inductive TransitionResult where
  | admitted
  | refused (code : RefusalCode)
  deriving Repr, BEq, DecidableEq

/-- Metadata for an intergate. -/
structure Intergate where
  intergateId : String
  name : String
  transitionFrom : String
  transitionTo : String
  cognitiveVector : String
  authorityEffect : AuthorityEffect
  version : String
  deriving Repr

/-- The four mandatory claim-hygiene summary sections. -/
structure ClaimHygieneSummary where
  whatItSupports : String
  whatItDoesNotSupport : String
  narrowestDefensibleClaim : String
  nextTestNeeded : String
  deriving Repr, BEq

/-- Boolean presence flags for the four mandatory summary sections. -/
structure FourPartPresence where
  whatItSupports : Bool
  whatItDoesNotSupport : Bool
  narrowestDefensibleClaim : Bool
  nextTestNeeded : Bool
  deriving Repr, BEq

/-- All four mandatory summary sections are present. -/
def FourPartPresence.allPresent (p : FourPartPresence) : Bool :=
  p.whatItSupports && p.whatItDoesNotSupport &&
    p.narrowestDefensibleClaim && p.nextTestNeeded

/-- Input schema of the terminal reality tether. -/
structure IntergateInput where
  candidateSummaryText : String
  hasBannedHypeWords : Bool
  checkerReceiptPresent : Bool
  checkerReceiptVerdict : String
  deriving Repr, BEq

/-- Fences enforced by the tether. -/
inductive Fence where
  | claimDiscipline
  | fourPartSummary
  | receiptSignatureBinding
  deriving Repr, BEq, DecidableEq

/-- OEcogops basis references for the tether. -/
def oecogopsBasisRefs : List String :=
  ["user_global:claim_hygiene_rule", "ADR-OE-DIALOGUE-PLAY-001:Section_1"]

/-- Banned hype words under the claim discipline fence. -/
def bannedHypeWords : List String :=
  ["proves", "guarantees", "flawless", "universal"]

/-- The fences enforced by the tether. -/
def fences : List Fence :=
  [Fence.claimDiscipline, Fence.fourPartSummary, Fence.receiptSignatureBinding]

/-- The terminal reality tether intergate instance. -/
def terminalRealityTether : Intergate :=
  { intergateId := "PFP-IG-10-TERMINAL-REALITY-TETHER",
    name := "Terminal Reality Tether Intergate",
    transitionFrom := "PFP-08-BEZDOMNY",
    transitionTo := "PFP-13-WOLAND",
    cognitiveVector := "Empirical Grounding & Claim Hygiene Tether",
    authorityEffect := AuthorityEffect.noAuthority,
    version := "0.1.0" }

/-- The tether carries no authority effect. -/
theorem terminal_authority_effect_none :
    terminalRealityTether.authorityEffect = AuthorityEffect.noAuthority := rfl

/-- Doctrine associated with the tether. -/
def doctrine : String :=
  "Manuscripts don't burn, but claims without receipts don't pass! Terminal sign-off requires non-speculative claim discipline and four-part summary tie-out."

/-- Objective of the tether. -/
def objective : String :=
  "Enforce strict Claim Hygiene Discipline on final prompt rewriting artifacts before Woland terminal sign-off. Verify that the candidate summary contains the mandatory four parts: 1) What it supports, 2) What it does not support, 3) The narrowest defensible claim, and 4) The next test needed."

/-- The narrowest defensible claim recorded by the tether. -/
def narrowestDefensibleClaim : String :=
  "Enforcing four-part claim hygiene summaries and receipt binding prevents speculative hype from entering canonical terminal releases."

/-- The next test recorded by the tether. -/
def nextTestNeeded : String :=
  "Submit a terminal summary containing the word 'proves' and verify Intergate 10 triggers RefusalCode.HYPE_WORD_DETECTED."

/-- The tether checker: admits the transition or returns a refusal code. -/
def terminalRealityTetherCheck
    (input : IntergateInput) (presence : FourPartPresence) : TransitionResult :=
  if input.hasBannedHypeWords then
    TransitionResult.refused RefusalCode.HYPE_WORD_DETECTED
  else if presence.allPresent then
    if input.checkerReceiptPresent then
      if input.checkerReceiptVerdict = "ACCEPTED" then
        TransitionResult.admitted
      else
        TransitionResult.refused RefusalCode.RECEIPT_NOT_ACCEPTED
    else
      TransitionResult.refused RefusalCode.RECEIPT_MISSING
  else
    TransitionResult.refused RefusalCode.SUMMARY_PARTS_MISSING

/-- The four-part presence predicate is true exactly when all four flags are true. -/
theorem allPresent_iff (p : FourPartPresence) :
    p.allPresent = true ↔
      (p.whatItSupports = true ∧ p.whatItDoesNotSupport = true ∧
       p.narrowestDefensibleClaim = true ∧ p.nextTestNeeded = true) := by
  cases h1 : p.whatItSupports <;> cases h2 : p.whatItDoesNotSupport <;>
    cases h3 : p.narrowestDefensibleClaim <;> cases h4 : p.nextTestNeeded <;>
    simp [FourPartPresence.allPresent, h1, h2, h3, h4]

/-- Claim Discipline Fence: any banned hype word forces a hype refusal. -/
theorem claim_discipline_fence
    (input : IntergateInput) (presence : FourPartPresence)
    (h : input.hasBannedHypeWords = true) :
    terminalRealityTetherCheck input presence =
      TransitionResult.refused RefusalCode.HYPE_WORD_DETECTED := by
  simp [terminalRealityTetherCheck, h]

/-- Four-Part Summary Fence: absent summary parts force a summary refusal. -/
theorem four_part_summary_fence
    (input : IntergateInput) (presence : FourPartPresence)
    (hh : input.hasBannedHypeWords = false)
    (hp : presence.allPresent = false) :
    terminalRealityTetherCheck input presence =
      TransitionResult.refused RefusalCode.SUMMARY_PARTS_MISSING := by
  simp [terminalRealityTetherCheck, hh, hp]

/-- Receipt Signature Binding: a missing checker receipt forces a refusal. -/
theorem receipt_missing_fence
    (input : IntergateInput) (presence : FourPartPresence)
    (hh : input.hasBannedHypeWords = false)
    (hp : presence.allPresent = true)
    (hr : input.checkerReceiptPresent = false) :
    terminalRealityTetherCheck input presence =
      TransitionResult.refused RefusalCode.RECEIPT_MISSING := by
  simp [terminalRealityTetherCheck, hh, hp, hr]

/-- Receipt Signature Binding: a non-ACCEPTED receipt forces a refusal. -/
theorem receipt_not_accepted_fence
    (input : IntergateInput) (presence : FourPartPresence)
    (hh : input.hasBannedHypeWords = false)
    (hp : presence.allPresent = true)
    (hr : input.checkerReceiptPresent = true)
    (hv : input.checkerReceiptVerdict ≠ "ACCEPTED") :
    terminalRealityTetherCheck input presence =
      TransitionResult.refused RefusalCode.RECEIPT_NOT_ACCEPTED := by
  simp [terminalRealityTetherCheck, hh, hp, hr, hv]

/-- A hype-flagged input is never admitted. -/
theorem not_admitted_of_hype
    (input : IntergateInput) (presence : FourPartPresence)
    (h : input.hasBannedHypeWords = true) :
    terminalRealityTetherCheck input presence ≠ TransitionResult.admitted := by
  intro hadm
  have h' : terminalRealityTetherCheck input presence =
      TransitionResult.refused RefusalCode.HYPE_WORD_DETECTED :=
    claim_discipline_fence input presence h
  rw [h'] at hadm
  cases hadm

/-- Admission implies the hype flag is false. -/
theorem admitted_implies_no_hype
    (input : IntergateInput) (presence : FourPartPresence)
    (h : terminalRealityTetherCheck input presence = TransitionResult.admitted) :
    input.hasBannedHypeWords = false := by
  cases hh : input.hasBannedHypeWords with
  | false => exact hh
  | true => exact absurd h (not_admitted_of_hype input presence hh)

/-- Admission implies all four summary parts are present. -/
theorem admitted_implies_all_parts
    (input : IntergateInput) (presence : FourPartPresence)
    (h : terminalRealityTetherCheck input presence = TransitionResult.admitted) :
    presence.allPresent = true := by
  cases hh : input.hasBannedHypeWords with
  | true => exact absurd h (not_admitted_of_hype input presence hh)
  | false =>
    cases hp : presence.allPresent with
    | true => exact hp
    | false =>
      exfalso
      have h' := four_part_summary_fence input presence hh hp
      rw [h'] at h
      cases h

/-- Admission implies the checker receipt is present. -/
theorem admitted_implies_receipt_present
    (input : IntergateInput) (presence : FourPartPresence)
    (h : terminalRealityTetherCheck input presence = TransitionResult.admitted) :
    input.checkerReceiptPresent = true := by
  cases hh : input.hasBannedHypeWords with
  | true => exact absurd h (not_admitted_of_hype input presence hh)
  | false =>
    cases hp : presence.allPresent with
    | false =>
      exfalso
      have h' := four_part_summary_fence input presence hh hp
      rw [h'] at h
      cases h
    | true =>
      cases hr : input.checkerReceiptPresent with
      | true => exact hr
      | false =>
        exfalso
        have h' := receipt_missing_fence input presence hh hp hr
        rw [h'] at h
        cases h

/-- Admission implies the checker receipt verdict is ACCEPTED. -/
theorem admitted_implies_verdict_accepted
    (input : IntergateInput) (presence : FourPartPresence)
    (h : terminalRealityTetherCheck input presence = TransitionResult.admitted) :
    input.checkerReceiptVerdict = "ACCEPTED" := by
  cases hh : input.hasBannedHypeWords with
  | true => exact absurd h (not_admitted_of_hype input presence hh)
  | false =>
    cases hp : presence.allPresent with
    | false =>
      exfalso
      have h' := four_part_summary_fence input presence hh hp
      rw [h'] at h
      cases h
    | true =>
      cases hr : input.checkerReceiptPresent with
      | false =>
        exfalso
        have h' := receipt_missing_fence input presence hh hp hr
        rw [h'] at h
        cases h
      | true =>
        by_cases hv : input.checkerReceiptVerdict = "ACCEPTED"
        · exact hv
        · exfalso
          have h' := receipt_not_accepted_fence input presence hh hp hr hv
          rw [h'] at h
          cases h

/-- Sufficient condition for admitting the final transition to PFP-13-WOLAND. -/
theorem admitted_of_conditions
    (input : IntergateInput) (presence : FourPartPresence)
    (hh : input.hasBannedHypeWords = false)
    (hp : presence.allPresent = true)
    (hr : input.checkerReceiptPresent = true)
    (hv : input.checkerReceiptVerdict = "ACCEPTED") :
    terminalRealityTetherCheck input presence = TransitionResult.admitted := by
  simp [terminalRealityTetherCheck, hh, hp, hr, hv]

/-- The tether's transition rule, packaged as a biconditional. -/
theorem transition_rule
    (input : IntergateInput) (presence : FourPartPresence) :
    terminalRealityTetherCheck input presence = TransitionResult.admitted ↔
      (input.hasBannedHypeWords = false ∧ presence.allPresent = true ∧
       input.checkerReceiptPresent = true ∧
       input.checkerReceiptVerdict = "ACCEPTED") := by
  constructor
  · intro h
    exact ⟨admitted_implies_no_hype input presence h,
           admitted_implies_all_parts input presence h,
           admitted_implies_receipt_present input presence h,
           admitted_implies_verdict_accepted input presence h⟩
  · rintro ⟨hh, hp, hr, hv⟩
    exact admitted_of_conditions input presence hh hp hr hv

/-- 'proves' is among the banned hype words. -/
theorem proves_is_banned : "proves" ∈ bannedHypeWords := by
  simp [bannedHypeWords]

/-- The recorded next test: a summary flagged with hype words triggers the hype refusal. -/
theorem next_test_triggers_hype_refusal
    (input : IntergateInput) (presence : FourPartPresence)
    (h : input.hasBannedHypeWords = true) :
    terminalRealityTetherCheck input presence =
      TransitionResult.refused RefusalCode.HYPE_WORD_DETECTED :=
  claim_discipline_fence input presence h
