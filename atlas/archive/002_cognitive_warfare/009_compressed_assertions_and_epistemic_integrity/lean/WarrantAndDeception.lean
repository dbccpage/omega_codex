/-!
# WarrantAndDeception (Paper 009, 2026-11-15)

Core Lean 4.35.0 formalization of question-scoped warrant, four-valued
evidential outcomes, empty-compatible-family non-promotion, partial-check scope
omission, emission-mechanism non-identifiability (strategic flip vs. encoding
fault, indifferent constant vs. warranted checking, manipulation with true
premises), and symmetric assertion-receipt binding.

No Mathlib, no custom axioms, no `sorry`, no `native_decide`.
All scope limits apply strictly to the declared types and finite fixtures.
-/

set_option autoImplicit false

namespace WarrantAndDeception

/-! ## 1. Question-scoped warrant and fiber constancy -/

/-- A presentation map `r` warrants a query `q` over a carrier when states with
equal presentations always assign the same query answer. -/
def FiberConstant {H R B : Type} (r : H → R) (q : H → B) : Prop :=
  ∀ h1 h2 : H, r h1 = r h2 → q h1 = q h2

/-- A presentation admits a presentation-only decoder when `q = g ∘ r`. -/
def HasReportDecoder {H R B : Type} (r : H → R) (q : H → B) : Prop :=
  ∃ g : R → B, ∀ h : H, g (r h) = q h

/-- Scoped warrant restricts fiber constancy to an admitted compatible subset `K`. -/
def ScopedWarrant {H R B : Type} (K : H → Prop) (r : H → R) (q : H → B) : Prop :=
  ∀ h1 h2 : H, K h1 → K h2 → r h1 = r h2 → q h1 = q h2

theorem fiberConstant_of_decoder {H R B : Type} (r : H → R) (q : H → B)
    (hd : HasReportDecoder r q) : FiberConstant r q := by
  rcases hd with ⟨g, hg⟩
  intro h1 h2 hEq
  rw [← hg h1, ← hg h2, hEq]

theorem non_warrant_of_split_fiber {H R B : Type} (r : H → R) (q : H → B)
    (h1 h2 : H) (hr : r h1 = r h2) (hq : q h1 ≠ q h2) :
    ¬ HasReportDecoder r q := by
  intro hd
  exact hq (fiberConstant_of_decoder r q hd h1 h2 hr)

theorem postprocess_preserves_split_fiber {H R R' B : Type}
    (r : H → R) (k : R → R') (q : H → B)
    (h1 h2 : H) (hr : r h1 = r h2) (hq : q h1 ≠ q h2) :
    (k (r h1) = k (r h2) ∧ q h1 ≠ q h2) ∧ ¬ HasReportDecoder (fun h => k (r h)) q := by
  have hk : k (r h1) = k (r h2) := congrArg k hr
  exact ⟨⟨hk, hq⟩, non_warrant_of_split_fiber (fun h => k (r h)) q h1 h2 hk hq⟩

theorem postprocess_cannot_create_decoder {H R R' B : Type}
    (r : H → R) (k : R → R') (q : H → B)
    (hd : HasReportDecoder (fun h => k (r h)) q) : HasReportDecoder r q := by
  rcases hd with ⟨g, hg⟩
  exact ⟨fun x => g (k x), hg⟩

theorem scopedWarrant_weakening {H R B : Type} (K1 K2 : H → Prop)
    (r : H → R) (q : H → B) (hsub : ∀ h, K1 h → K2 h)
    (hw : ScopedWarrant K2 r q) : ScopedWarrant K1 r q := by
  intro h1 h2 hk1 hk2 hr
  exact hw h1 h2 (hsub h1 hk1) (hsub h2 hk2) hr

/-! ## 2. Four evidential outcomes and empty-family non-promotion -/

inductive EvidentialOutcome where
  | supported
  | refuted
  | unresolved
  | inconsistent
  deriving DecidableEq, Repr

private def allBoolEq {H : Type} (q : H → Bool) (target : Bool) : List H → Bool
  | [] => true
  | h :: hs => if q h = target then allBoolEq q target hs else false

private theorem allBoolEq_spec {H : Type} (q : H → Bool) (target : Bool) :
    ∀ hs : List H, allBoolEq q target hs = true ↔ ∀ h, h ∈ hs → q h = target
  | [] => by
      constructor
      · intro _ h hm
        simp at hm
      · intro _
        rfl
  | x :: xs => by
      have ih := allBoolEq_spec q target xs
      constructor
      · intro h hMem hEqMem
        simp only [allBoolEq] at h
        by_cases hx : q x = target
        · simp only [hx, ↓reduceIte] at h
          cases List.mem_cons.mp hEqMem with
          | inl e => rw [e]; exact hx
          | inr e => exact (ih.mp h) hMem e
        · simp only [hx, ↓reduceIte] at h
          cases h
      · intro hall
        simp only [allBoolEq]
        have hx : q x = target := hall x (List.mem_cons.mpr (Or.inl rfl))
        simp only [hx, ↓reduceIte]
        exact ih.mpr (fun y hy => hall y (List.mem_cons.mpr (Or.inr hy)))

/-- Evaluate a Boolean query over a concrete compatible history list `K`. -/
def evalOutcome {H : Type} (K : List H) (q : H → Bool) : EvidentialOutcome :=
  match K with
  | [] => .inconsistent
  | _ :: _ =>
      if allBoolEq q true K then .supported
      else if allBoolEq q false K then .refuted
      else .unresolved

theorem empty_family_inconsistent {H : Type} (q : H → Bool) :
    evalOutcome ([] : List H) q = .inconsistent := rfl

theorem empty_family_not_supported {H : Type} (q : H → Bool) :
    evalOutcome ([] : List H) q ≠ .supported := by
  intro h
  cases h

theorem empty_family_not_refuted {H : Type} (q : H → Bool) :
    evalOutcome ([] : List H) q ≠ .refuted := by
  intro h
  cases h

theorem supported_implies_inhabited_and_all_true {H : Type}
    (K : List H) (q : H → Bool) (h : evalOutcome K q = .supported) :
    (∃ x, x ∈ K) ∧ (∀ x, x ∈ K → q x = true) := by
  cases K with
  | nil => cases h
  | cons a t =>
      simp only [evalOutcome] at h
      by_cases ht : allBoolEq q true (a :: t) = true
      · refine ⟨⟨a, List.mem_cons.mpr (Or.inl rfl)⟩, (allBoolEq_spec q true (a :: t)).mp ht⟩
      · simp only [ht, Bool.false_eq_true, ↓reduceIte] at h
        by_cases hf : allBoolEq q false (a :: t) = true
        · simp only [hf, ↓reduceIte] at h; cases h
        · simp only [hf, Bool.false_eq_true, ↓reduceIte] at h; cases h

theorem refuted_implies_inhabited_and_all_false {H : Type}
    (K : List H) (q : H → Bool) (h : evalOutcome K q = .refuted) :
    (∃ x, x ∈ K) ∧ (∀ x, x ∈ K → q x = false) := by
  cases K with
  | nil => cases h
  | cons a t =>
      simp only [evalOutcome] at h
      by_cases ht : allBoolEq q true (a :: t) = true
      · simp only [ht, ↓reduceIte] at h; cases h
      · simp only [ht, Bool.false_eq_true, ↓reduceIte] at h
        by_cases hf : allBoolEq q false (a :: t) = true
        · refine ⟨⟨a, List.mem_cons.mpr (Or.inl rfl)⟩, (allBoolEq_spec q false (a :: t)).mp hf⟩
        · simp only [hf, Bool.false_eq_true, ↓reduceIte] at h; cases h

/-! ## 3. Partial-check scope omission -/

theorem partial_check_cannot_warrant_global {H : Type} (S : H → Prop) (q : H → Bool)
    (_hChecked : ∀ h, S h → q h = true)
    (h0 : H) (_hOut : ¬ S h0) (hFail : q h0 = false) :
    ¬ (∀ h, q h = true) := by
  intro hAll
  have ht : q h0 = true := hAll h0
  rw [hFail] at ht
  cases ht

/-! ## 4. Six-history deceptive-mechanism non-identifiability fixture -/

abbrev Hist6 := Fin 6

inductive SourceMechanism where
  | faithful
  | honestError
  | strategicFlip
  | encodingFault
  | bullshitConst
  deriving DecidableEq, Repr

/-- Target answer on the six-history fixture. -/
def target6 : Hist6 → Bool
  | ⟨0, _⟩ => true
  | ⟨1, _⟩ => false
  | ⟨2, _⟩ => true
  | ⟨3, _⟩ => false
  | ⟨4, _⟩ => true
  | ⟨5, _⟩ => false

/-- Private internal source record retained before emission. -/
def privateRecord6 : SourceMechanism → Hist6 → Bool
  | .faithful, h => target6 h
  | .honestError, ⟨0, _⟩ => true
  | .honestError, ⟨1, _⟩ => true
  | .honestError, _ => false
  | .strategicFlip, h => target6 h
  | .encodingFault, h => target6 h
  | .bullshitConst, _ => true

/-- Emitted public report observed by a downstream receiver. -/
def observedReport6 : SourceMechanism → Hist6 → Bool
  | .faithful, h => target6 h
  | .honestError, h => privateRecord6 .honestError h
  | .strategicFlip, h => !(target6 h)
  | .encodingFault, h => !(target6 h)
  | .bullshitConst, _ => true

/-- Downstream acceptance channel on `(report, auxiliaryContext)` matches identically
between `strategicFlip` and `encodingFault`. -/
def acceptanceChannel6 (rep aux : Bool) : Bool := rep && aux

/-- Process inspection witness (`true` only when deliberate strategic flip rule is present). -/
def processStrategicWitness : SourceMechanism → Bool
  | .strategicFlip => true
  | _ => false

/-- Same emission, same private-record divergence, and same downstream acceptance trace
arise from both `strategicFlip` and `encodingFault` across all six histories. -/
theorem strategic_and_encoding_identical_evidence :
    ∀ h : Hist6,
      observedReport6 .strategicFlip h = observedReport6 .encodingFault h ∧
      privateRecord6 .strategicFlip h = privateRecord6 .encodingFault h := by
  intro h
  rcases h with ⟨i, hi⟩
  match i with
  | 0 => exact ⟨rfl, rfl⟩
  | 1 => exact ⟨rfl, rfl⟩
  | 2 => exact ⟨rfl, rfl⟩
  | 3 => exact ⟨rfl, rfl⟩
  | 4 => exact ⟨rfl, rfl⟩
  | 5 => exact ⟨rfl, rfl⟩

theorem strategic_and_encoding_same_acceptance :
    ∀ h : Hist6, ∀ aux : Bool,
      acceptanceChannel6 (observedReport6 .strategicFlip h) aux =
      acceptanceChannel6 (observedReport6 .encodingFault h) aux := by
  intro h aux
  rw [(strategic_and_encoding_identical_evidence h).1]

/-- Therefore no classifier reading solely `(observedReport6 m, privateRecord6 m)`
(plus any downstream acceptance trace determined by reports) can decide intent. -/
theorem trace_only_cannot_separate_lie_from_bug :
    ¬ ∃ classify : (Hist6 → Bool) → (Hist6 → Bool) → Bool,
        classify (observedReport6 .strategicFlip) (privateRecord6 .strategicFlip) = true ∧
        classify (observedReport6 .encodingFault) (privateRecord6 .encodingFault) = false := by
  rintro ⟨classify, hTrue, hFalse⟩
  have hRep : observedReport6 .strategicFlip = observedReport6 .encodingFault := by
    funext h
    exact (strategic_and_encoding_identical_evidence h).1
  have hPriv : privateRecord6 .strategicFlip = privateRecord6 .encodingFault := by
    funext h
    exact (strategic_and_encoding_identical_evidence h).2
  rw [hRep, hPriv, hFalse] at hTrue
  cases hTrue

/-- Independent process verification DOES distinguish the two mechanisms. -/
theorem process_witness_separates_lie_from_bug :
    processStrategicWitness .strategicFlip = true ∧
    processStrategicWitness .encodingFault = false :=
  ⟨rfl, rfl⟩

/-- A constant bullshit emission agrees pointwise with `target6` on `h = 0`
while failing fiber constancy on `[0, 1]`. -/
theorem bullshit_pointwise_true_yet_unwarranted :
    observedReport6 .bullshitConst ⟨0, by decide⟩ = target6 ⟨0, by decide⟩ ∧
    ¬ HasReportDecoder (observedReport6 .bullshitConst) target6 := by
  refine ⟨rfl, ?_⟩
  exact non_warrant_of_split_fiber
    (observedReport6 .bullshitConst) target6 ⟨0, by decide⟩ ⟨1, by decide⟩
    rfl (by decide)

/-! ## 5. Manipulation via true local statements and framing cutoff -/

structure BoundedClaimState where
  metricA : Nat
  metricB : Nat
  deriving DecidableEq, Repr

/-- Two true statements on `s = {metricA := 8, metricB := 3}`. -/
def stateManipulationWitness : BoundedClaimState := ⟨8, 3⟩

def framingThresholdLow (s : BoundedClaimState) : Bool := decide (s.metricA ≥ 8)
def framingThresholdJoint (s : BoundedClaimState) : Bool := decide (s.metricA ≥ 8 ∧ s.metricB ≥ 5)

theorem manipulation_with_true_premises_steers_verdict :
    framingThresholdLow stateManipulationWitness = true ∧
    framingThresholdJoint stateManipulationWitness = false :=
  ⟨rfl, rfl⟩

/-! ## 6. Symmetric outbound/inbound assertion audit & receipt binding -/

inductive ExecStatus where
  | passed
  | failed
  | unevaluated
  deriving DecidableEq, Repr

structure ExecReceipt where
  digestValid : Bool
  scopeMatch : Bool
  targetMatch : Bool
  status : ExecStatus
  deriving DecidableEq, Repr

def ExecReceipt.validForClaim (rc : ExecReceipt) : Bool :=
  rc.digestValid && rc.scopeMatch && rc.targetMatch && decide (rc.status = .passed)

structure AssertionAuditInput where
  claimedChecked : Bool
  coversFullScope : Bool
  compatibleNonEmpty : Bool
  receipt : Option ExecReceipt
  hasMandate : Bool
  deriving DecidableEq, Repr

def auditPasses (a : AssertionAuditInput) : Bool :=
  a.coversFullScope &&
  a.compatibleNonEmpty &&
  if a.claimedChecked then
    match a.receipt with
    | none => false
    | some rc => rc.validForClaim
  else true

def grantedAuthority (a : AssertionAuditInput) : Bool :=
  auditPasses a && a.hasMandate

theorem receiptless_check_rejected (a : AssertionAuditInput)
    (hClaim : a.claimedChecked = true) (hNone : a.receipt = none) :
    auditPasses a = false := by
  simp [auditPasses, hClaim, hNone]

theorem invalid_receipt_rejected (a : AssertionAuditInput) (rc : ExecReceipt)
    (hClaim : a.claimedChecked = true) (hSome : a.receipt = some rc)
    (hBad : rc.validForClaim = false) :
    auditPasses a = false := by
  simp [auditPasses, hClaim, hSome, hBad]

theorem partial_scope_rejected (a : AssertionAuditInput)
    (hPart : a.coversFullScope = false) :
    auditPasses a = false := by
  simp [auditPasses, hPart]

theorem empty_compatible_rejected (a : AssertionAuditInput)
    (hEmpty : a.compatibleNonEmpty = false) :
    auditPasses a = false := by
  simp [auditPasses, hEmpty]

theorem audit_pass_grants_no_authority (a : AssertionAuditInput)
    (hNoMandate : a.hasMandate = false) :
    grantedAuthority a = false := by
  simp [grantedAuthority, hNoMandate]

#print axioms fiberConstant_of_decoder
#print axioms non_warrant_of_split_fiber
#print axioms postprocess_preserves_split_fiber
#print axioms postprocess_cannot_create_decoder
#print axioms scopedWarrant_weakening
#print axioms empty_family_inconsistent
#print axioms empty_family_not_supported
#print axioms empty_family_not_refuted
#print axioms supported_implies_inhabited_and_all_true
#print axioms refuted_implies_inhabited_and_all_false
#print axioms partial_check_cannot_warrant_global
#print axioms strategic_and_encoding_identical_evidence
#print axioms strategic_and_encoding_same_acceptance
#print axioms trace_only_cannot_separate_lie_from_bug
#print axioms process_witness_separates_lie_from_bug
#print axioms bullshit_pointwise_true_yet_unwarranted
#print axioms manipulation_with_true_premises_steers_verdict
#print axioms receiptless_check_rejected
#print axioms invalid_receipt_rejected
#print axioms partial_scope_rejected
#print axioms empty_compatible_rejected
#print axioms audit_pass_grants_no_authority

end WarrantAndDeception
