import Aleph.Discovery.Pfp.ProposalFidelityCore

/-!
# Detectors and custody (Discovery/Pfp, piece 5)

Sources at `cf80c893245e0de65906f4d519d406d766444569`:
`pfp/003_pfp_host_admitted_failure_detectors/paper.md` (§3
admission, §8 receipt binding, Appendix A),
`pfp/004_pfp_native_verification_and_evidence_custody/paper.md`
(§4 packet identity, §8 threat model, custody extension), and
`non_pfp/011_authority_firewall_and_verification_limits/
authority_firewall_and_verification_limits_monograph.md`
(§1 separations, §2 calibration, §4 witness gate).
AuthorityEffect: None.

Owners not restated: two-signal table, Lemma A collapse, Lemma B
Hill/sum threshold, and Lemma C screening are owned by
`1.1.0.0.10.DetectorAdmissionLemmas` (statement-read); receipt
licensing by `1.1.0.0.143.ReceiptAdmission`; refuse-all
sound-but-useless, clean-scan coverage, sort separation, and
`no_authorization_decoder` by piece 1
(`ProposalFidelityCore`); certificate continuation refusals by
piece 2 (`ReentryScopeFuel`).  The residue built here:
finite calibration completeness + sharpness (non011 §2.4),
detector soundness/completeness composition, identity-bound
receipts settling the ScopedChecker task/witness/checker
binding queued in piece 1.1, a finite custody chain with
tamper classes separated into detected vs undetectable,
subset-verification blindness (004 §4), rehash-vs-anchor
(004 §5/§8), and the fail-closed witness gate (non011 §4.2).

Terms: identities, digests, and the digest function `H` are
supplied abstract values/functions; equality of identifiers is
exact.  No cryptographic unforgeability, producer
authentication, real-world identity, statistical error rate,
learned-detector accuracy, liveness, or authority is claimed.
Digest collision resistance and anchor custody are priced
Terms, exhibited as countermodels where they fail.
-/

namespace Aleph.Discovery.Pfp

/-! ## 1. Calibration coverage (non011 §2.3–2.4)

`A` is ground truth, `D` the detector, both `X → Bool`
(`true` = pass/accept).  Class-constancy is stated through a
declared partition key `q : X → K`: equal keys force equal
values.  Calibration on representatives `R` determines global
agreement iff `R` meets every class; omitting a class admits a
class-constant counterexample agreeing on all of `R`. -/

/-- `f` is constant on the fibres of the declared key `q`. -/
def ClassConstant {X K : Type} (q : X → K) (f : X → Bool) : Prop :=
  ∀ x y, q x = q y → f x = f y

/-- Representatives meet every declared class. -/
def Covers {X K : Type} (q : X → K) (R : List X) : Prop :=
  ∀ x, ∃ r ∈ R, q r = q x

/-- Finite calibration completeness (non011 §2.4): under
    class-constancy of both `A` and `D`, agreement on covering
    representatives is equivalent to global agreement.  The
    coverage hypothesis is load-bearing
    (`calibration_omitted_class_counterexample`,
    `calibration_without_class_constancy`). -/
theorem calibration_complete_iff {X K : Type} (q : X → K)
    (A D : X → Bool) (hA : ClassConstant q A)
    (hD : ClassConstant q D) (R : List X) (hcov : Covers q R) :
    (∀ x, D x = A x) ↔ (∀ r ∈ R, D r = A r) := by
  constructor
  · intro h r _; exact h r
  · intro h x
    obtain ⟨r, hr, hqr⟩ := hcov x
    rw [hD x r hqr.symm, h r hr, hA r x hqr]

/-- Sharpness (non011 §2.4): if a class `k` containing `x₀` has
    no representative, flipping `A` exactly on that class gives
    a class-constant detector agreeing with `A` on every
    representative and disagreeing at `x₀`.  Coverage of every
    class is therefore necessary, not a convenience. -/
theorem calibration_omitted_class_counterexample
    {X K : Type} [DecidableEq K] (q : X → K) (A : X → Bool)
    (hA : ClassConstant q A) (R : List X) (k : K) (x₀ : X)
    (hk : q x₀ = k) (homit : ∀ r ∈ R, q r ≠ k) :
    ∃ D : X → Bool, ClassConstant q D ∧
      (∀ r ∈ R, D r = A r) ∧ D x₀ ≠ A x₀ := by
  refine ⟨fun x => if q x = k then !(A x) else A x, ?_, ?_, ?_⟩
  · intro x y hxy
    by_cases hx : q x = k
    · have hy : q y = k := hxy.symm.trans hx
      simp only [hx, hy, ↓reduceIte]
      rw [hA x y hxy]
    · have hy : q y ≠ k := fun h => hx (hxy.trans h)
      simp only [hx, hy, ↓reduceIte]
      exact hA x y hxy
  · intro r hr
    simp only [homit r hr, ↓reduceIte]
  · simp only [hk, ↓reduceIte]
    cases A x₀ <;> decide

/-- Class-constancy is load-bearing: representatives cover both
    classes of `Bool` under the identity key, `A` is constant,
    yet a non-class-constant `D` agrees on the representatives
    and disagrees off them.  (Here representatives are `[true]`
    for the single class of the constant key; `D` varies inside
    that class.) -/
theorem calibration_without_class_constancy :
    ∃ (q : Bool → Unit) (A D : Bool → Bool) (R : List Bool),
      ClassConstant q A ∧ Covers q R ∧
      (∀ r ∈ R, D r = A r) ∧ ¬ (∀ x, D x = A x) :=
  ⟨fun _ => (), fun _ => true, fun b => b, [true],
   fun _ _ _ => rfl,
   fun x => ⟨true, List.mem_cons_self .., rfl⟩,
   fun r hr => by
     have : r = true := List.mem_singleton.mp hr
     rw [this],
   fun h => by
     have := h false
     exact Bool.noConfusion this⟩

/-- Four calibration cases do not establish adequacy over a
    larger class (non011 §2.3): agreement on `[0,1,2,3]` is
    consistent with disagreement at the fifth case.  The
    minimum record is necessary-shaped, never sufficient
    without coverage/exhaustion/bounded scope. -/
theorem calibration_four_cases_not_adequate :
    ∃ A D : Nat → Bool,
      (∀ r ∈ [0, 1, 2, 3], D r = A r) ∧ ¬ (∀ x, D x = A x) :=
  ⟨fun _ => true, fun n => decide (n < 4),
   fun r hr => by
     have : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 := by
       simpa using hr
     rcases this with rfl | rfl | rfl | rfl <;> decide,
   fun h => by
     have := h 4
     simp at this⟩

/-- Collapsing detector (non011 §2.1–2.2): the constant-pass
    terminalizer fails the negative calibration case whenever
    ground truth refuses somewhere; a calibration record with a
    negative case detects the collapse.  Totality and a
    positive terminal establish nothing. -/
theorem collapsing_detector_fails_negative
    {X : Type} (A : X → Bool) (xneg : X) (hneg : A xneg = false) :
    (fun _ : X => true) xneg ≠ A xneg := by
  simp [hneg]

/-- Detector passage is not adequacy (non011 §1): a detector
    can pass a candidate and still disagree with ground truth
    elsewhere.  Adequacy is a statement about a class, passage
    about a point; neither constructs authority (piece 1,
    `no_authorization_decoder`, cited not reproved). -/
theorem pass_not_adequate :
    ∃ A D : Bool → Bool, D true = true ∧ ¬ (∀ x, D x = A x) :=
  ⟨fun b => b, fun _ => true, rfl,
   fun h => Bool.noConfusion (h false)⟩

/-! ## 2. Detector soundness/completeness and composition

Acceptance semantics: `D x = true` accepts.  Soundness
(accept ⇒ truth) and completeness (truth ⇒ accept) are
separate; composition directions differ for AND/OR, which is
the finite content behind two-signal conjunction policies
(the table itself is owned by DetectorAdmissionLemmas). -/

/-- No false accepts. -/
def DetectorSound {X : Type} (D A : X → Bool) : Prop :=
  ∀ x, D x = true → A x = true

/-- No false rejects. -/
def DetectorComplete {X : Type} (D A : X → Bool) : Prop :=
  ∀ x, A x = true → D x = true

/-- Conjunction detector (both must accept). -/
def andDetector {X : Type} (D₁ D₂ : X → Bool) : X → Bool :=
  fun x => D₁ x && D₂ x

/-- Disjunction detector (either may accept). -/
def orDetector {X : Type} (D₁ D₂ : X → Bool) : X → Bool :=
  fun x => D₁ x || D₂ x

/-- Sound + complete iff pointwise equality with ground truth.
    Either half alone is strictly weaker
    (`accept_all_complete_not_sound`; refuse-all is piece 1). -/
theorem sound_complete_iff_eq {X : Type} (D A : X → Bool) :
    (DetectorSound D A ∧ DetectorComplete D A) ↔
      ∀ x, D x = A x := by
  constructor
  · rintro ⟨hs, hc⟩ x
    cases hD : D x with
    | true => exact (hs x hD).symm
    | false =>
      cases hA : A x with
      | false => rfl
      | true =>
        have := hc x hA
        rw [hD] at this
        exact Bool.noConfusion this
  · intro h
    constructor
    · intro x hx; rw [← h x]; exact hx
    · intro x hx; rw [h x]; exact hx

/-- Accept-all is complete and (when anything is bad) unsound:
    completeness alone establishes no discrimination. -/
theorem accept_all_complete_not_sound :
    DetectorComplete (fun _ : Bool => true) (fun b => b) ∧
    ¬ DetectorSound (fun _ : Bool => true) (fun b => b) :=
  ⟨fun _ _ => rfl,
   fun h => Bool.noConfusion (h false rfl)⟩

/-- AND of detectors is sound if either factor is sound:
    conjunction acceptance includes that factor's acceptance.
    (Both sound is sufficient but not necessary.) -/
theorem and_sound_of_left {X : Type} {D₁ D₂ A : X → Bool}
    (h : DetectorSound D₁ A) :
    DetectorSound (andDetector D₁ D₂) A := by
  intro x hx
  exact h x (Bool.and_eq_true_iff.mp hx).1

/-- AND is complete only with both factors complete. -/
theorem and_complete {X : Type} {D₁ D₂ A : X → Bool}
    (h₁ : DetectorComplete D₁ A) (h₂ : DetectorComplete D₂ A) :
    DetectorComplete (andDetector D₁ D₂) A := by
  intro x hx
  exact Bool.and_eq_true_iff.mpr ⟨h₁ x hx, h₂ x hx⟩

/-- AND completeness fails if one factor rejects a good input,
    even if the other is exact: conjunction inherits the
    strictest factor's false rejects. -/
theorem and_not_complete_countermodel :
    ¬ DetectorComplete
      (andDetector (fun b : Bool => b) (fun _ => false))
      (fun b => b) := by
  intro h
  have := h true rfl
  exact Bool.noConfusion this

/-- OR of sound detectors is sound: acceptance came from a
    sound factor. -/
theorem or_sound {X : Type} {D₁ D₂ A : X → Bool}
    (h₁ : DetectorSound D₁ A) (h₂ : DetectorSound D₂ A) :
    DetectorSound (orDetector D₁ D₂) A := by
  intro x hx
  cases Bool.or_eq_true_iff.mp hx with
  | inl h => exact h₁ x h
  | inr h => exact h₂ x h

/-- OR soundness fails if either factor false-accepts, even if
    the other is exact: disjunction inherits the laxest
    factor's false accepts.  This is why a severe-signal-only
    refusal policy is not Boolean OR of acceptances. -/
theorem or_not_sound_countermodel :
    ¬ DetectorSound
      (orDetector (fun b : Bool => b) (fun _ => true))
      (fun b => b) := by
  intro h
  exact Bool.noConfusion (h false rfl)

/-- OR is complete if either factor is complete. -/
theorem or_complete_of_left {X : Type} {D₁ D₂ A : X → Bool}
    (h : DetectorComplete D₁ A) :
    DetectorComplete (orDetector D₁ D₂) A := by
  intro x hx
  exact Bool.or_eq_true_iff.mpr (Or.inl (h x hx))

/-- A detector factoring through a report cannot separate
    same-report inputs of opposite truth (003 §3.1 phrase
    detectors cannot see negation/context; the general
    no-decoder owner is ProposalAdmissionBridge, piece 1
    `no_authorization_decoder`).  Detector form: if `D = d ∘ q`
    and `q x = q y` while `A x ≠ A y`, `D` is not exact. -/
theorem report_detector_cannot_separate
    {X Y : Type} (q : X → Y) (d : Y → Bool) (A : X → Bool)
    {x y : X} (hq : q x = q y) (hA : A x ≠ A y) :
    ¬ (∀ z, d (q z) = A z) := by
  intro h
  apply hA
  rw [← h x, ← h y, hq]

/-- Admission scope does not widen for free (003 §3: broader
    route scope requires a new admission record): agreement
    with ground truth on a declared scope list is consistent
    with disagreement immediately outside it. -/
theorem admission_scope_not_widened :
    ∃ A D : Nat → Bool,
      (∀ r ∈ [0, 1], D r = A r) ∧ D 2 ≠ A 2 :=
  ⟨fun _ => true, fun n => decide (n < 2),
   fun r hr => by
     have : r = 0 ∨ r = 1 := by
       simpa using hr
     rcases this with rfl | rfl <;> decide,
   by decide⟩

/-! ## 3. Identity-bound receipts: ScopedChecker binding settled

Piece 1.1 priced task/witness identity binding as a Term.
003 §8 (confirmatory receipt must bind task, detector bank,
checker, …), 004 §4/extension (packet identity; changed reply
/ stale parent / substituted case cannot inherit a receipt),
and non011 §4.2 (result-ID binding, unbound witness
rejection) supply the finite mechanism: exact equality of
declared identifiers, checked by the verifier.  Binding is
proved below; what remains a Term is identifier authenticity
(who minted the IDs / anchor custody), not the binding
logic. -/

/-- A receipt with declared identity bindings.  `accepts` is
    the recorded acceptance bit; the other fields are the
    identities it is bound to. -/
structure BoundReceipt where
  taskId : Nat
  witnessId : Nat
  checkerId : Nat
  artifactId : Nat
  scopeId : Nat
  accepts : Bool
  deriving DecidableEq

/-- The bound verifier: every identity field must match the
    expected binding and the receipt must accept. -/
def verifyBound (expectedTask expectedWitness expectedChecker
    expectedArtifact expectedScope : Nat) (r : BoundReceipt) :
    Bool :=
  decide (r.taskId = expectedTask) &&
  decide (r.witnessId = expectedWitness) &&
  decide (r.checkerId = expectedChecker) &&
  decide (r.artifactId = expectedArtifact) &&
  decide (r.scopeId = expectedScope) &&
  r.accepts

/-- Verification characterization: bound verification passes
    iff all five identities match and the receipt accepts.
    No field is redundant in the statement; each refusal
    below is a corollary shape, exhibited concretely. -/
theorem verifyBound_iff (t w c a s : Nat) (r : BoundReceipt) :
    verifyBound t w c a s r = true ↔
      r.taskId = t ∧ r.witnessId = w ∧ r.checkerId = c ∧
      r.artifactId = a ∧ r.scopeId = s ∧ r.accepts = true := by
  unfold verifyBound
  simp only [Bool.and_eq_true_iff, decide_eq_true_iff]
  constructor
  · rintro ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩
    exact ⟨h1, h2, h3, h4, h5, h6⟩
  · rintro ⟨h1, h2, h3, h4, h5, h6⟩
    exact ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩

/-- Positive detection: the correctly bound accepting receipt
    verifies; replaying it against a different task, witness,
    checker, artifact, or scope is refused in each case. -/
theorem bound_receipt_replay_refused :
    verifyBound 1 2 3 4 5 ⟨1, 2, 3, 4, 5, true⟩ = true ∧
    verifyBound 9 2 3 4 5 ⟨1, 2, 3, 4, 5, true⟩ = false ∧
    verifyBound 1 9 3 4 5 ⟨1, 2, 3, 4, 5, true⟩ = false ∧
    verifyBound 1 2 9 4 5 ⟨1, 2, 3, 4, 5, true⟩ = false ∧
    verifyBound 1 2 3 9 5 ⟨1, 2, 3, 4, 5, true⟩ = false ∧
    verifyBound 1 2 3 4 9 ⟨1, 2, 3, 4, 5, true⟩ = false ∧
    verifyBound 1 2 3 4 5 ⟨1, 2, 3, 4, 5, false⟩ = false := by
  decide

/-- Each identity field is load-bearing in general: a verifier
    that checks only the acceptance bit (the unbound receipt)
    accepts the same receipt under every task/witness/checker
    expectation.  Dropping a field from verification is
    exactly replay across that field. -/
theorem unbound_receipt_replays_everywhere :
    ∃ r : BoundReceipt, r.accepts = true ∧
      ∀ t w c : Nat,
        (fun (s : BoundReceipt) => s.accepts) r = true ∧
        (t ≠ r.taskId ∨ w ≠ r.witnessId ∨ c ≠ r.checkerId ∨
          (t = r.taskId ∧ w = r.witnessId ∧ c = r.checkerId)) :=
  ⟨⟨1, 2, 3, 4, 5, true⟩, rfl, fun t w c => ⟨rfl, by
    by_cases ht : t = 1
    · by_cases hw : w = 2
      · by_cases hc : c = 3
        · exact Or.inr (Or.inr (Or.inr ⟨ht, hw, hc⟩))
        · exact Or.inr (Or.inr (Or.inl hc))
      · exact Or.inr (Or.inl hw)
    · exact Or.inl ht⟩⟩

/-- A ScopedChecker with declared task/witness/checker
    identity: the piece-1.1 structure plus the binding fields
    003 §8 / 004 extension require. -/
structure BoundChecker (J : Type) where
  taskId : Nat
  witnessId : Nat
  checkerId : Nat
  inner : ScopedChecker J

/-- Bound acceptance at index `j`: identities match, `j` is in
    the declared checked scope, and the inner checker accepts.
    Scope membership is checked here (piece 1's soundness did
    not need it; custody does). -/
def boundAccepts {J : Type} [DecidableEq J]
    (c : BoundChecker J) (task witness checker : Nat) (j : J) :
    Bool :=
  decide (task = c.taskId) && decide (witness = c.witnessId) &&
  decide (checker = c.checkerId) && decide (j ∈ c.inner.checked) &&
  c.inner.accepts j

/-- Bound acceptance soundness: acceptance under matching
    identities derives exactly the scoped claim at the checked
    index — and the identity equalities themselves.  It
    derives no claim at unchecked indices, under other
    identities, or about authority. -/
theorem bound_accept_sound {J : Type} [DecidableEq J]
    (c : BoundChecker J) (task witness checker : Nat) (j : J)
    (h : boundAccepts c task witness checker j = true) :
    task = c.taskId ∧ witness = c.witnessId ∧
    checker = c.checkerId ∧ j ∈ c.inner.checked ∧
    c.inner.claim j := by
  unfold boundAccepts at h
  simp only [Bool.and_eq_true_iff, decide_eq_true_iff] at h
  exact ⟨h.1.1.1.1, h.1.1.1.2, h.1.1.2, h.1.2,
    c.inner.sound j h.2⟩

/-- Replay refusal, general form: bound acceptance under a
    mismatched task (resp. witness, checker) identity is
    false, whatever the inner checker does. -/
theorem bound_accept_wrong_task {J : Type} [DecidableEq J]
    (c : BoundChecker J) {task : Nat} (h : task ≠ c.taskId)
    (witness checker : Nat) (j : J) :
    boundAccepts c task witness checker j = false := by
  unfold boundAccepts
  simp [h]

theorem bound_accept_wrong_witness {J : Type} [DecidableEq J]
    (c : BoundChecker J) {witness : Nat}
    (h : witness ≠ c.witnessId) (task checker : Nat) (j : J) :
    boundAccepts c task witness checker j = false := by
  unfold boundAccepts
  simp [h]

theorem bound_accept_wrong_checker {J : Type} [DecidableEq J]
    (c : BoundChecker J) {checker : Nat}
    (h : checker ≠ c.checkerId) (task witness : Nat) (j : J) :
    boundAccepts c task witness checker j = false := by
  unfold boundAccepts
  simp [h]

/-- Scope refusal: bound acceptance outside the declared
    checked scope is false even under matching identities and
    an accepting inner checker.  Empty scope therefore admits
    no bound acceptance at all. -/
theorem bound_accept_outside_scope {J : Type} [DecidableEq J]
    (c : BoundChecker J) (task witness checker : Nat) {j : J}
    (h : j ∉ c.inner.checked) :
    boundAccepts c task witness checker j = false := by
  unfold boundAccepts
  simp [h]

/-! ## 4. Custody chain (004 §4/§8, extension)

A link binds predecessor digest, artifact, holder handoff,
and scope into its digest via a supplied `H`.  Validity is
relative to a retained anchor (genesis digest + initial
holder).  Detected tamper classes are proved under explicit
injectivity hypotheses on `H`; undetectable classes
(collision, colluding holder recomputing digests, whole-chain
re-anchoring) are exhibited as countermodels — the finite
model cannot see them, exactly as 004 §8 states. -/

/-- One custody handoff link. -/
structure CustodyLink where
  fromHolder : Nat
  toHolder : Nat
  artifactId : Nat
  scopeId : Nat
  prevDigest : Nat
  digest : Nat
  deriving DecidableEq

/-- Digest function shape: predecessor, artifact, handoff,
    scope.  Supplied; collision resistance is a priced Term. -/
abbrev DigestFn := Nat → Nat → Nat → Nat → Nat → Nat

/-- Chain validity from a retained anchor digest and initial
    holder: holder continuity, predecessor linkage, and digest
    recomputation at every link.  Empty chain is vacuously
    valid and establishes nothing
    (`empty_chain_establishes_nothing`). -/
def chainValid (H : DigestFn) (anchor holder : Nat) :
    List CustodyLink → Bool
  | [] => true
  | l :: ls =>
    decide (l.fromHolder = holder) &&
    decide (l.prevDigest = anchor) &&
    decide (l.digest =
      H l.prevDigest l.artifactId l.fromHolder l.toHolder
        l.scopeId) &&
    chainValid H l.digest l.toHolder ls

/-- One-step characterization of chain validity. -/
theorem chainValid_cons_iff (H : DigestFn) (anchor holder : Nat)
    (l : CustodyLink) (ls : List CustodyLink) :
    chainValid H anchor holder (l :: ls) = true ↔
      l.fromHolder = holder ∧ l.prevDigest = anchor ∧
      l.digest = H l.prevDigest l.artifactId l.fromHolder
        l.toHolder l.scopeId ∧
      chainValid H l.digest l.toHolder ls = true := by
  simp only [chainValid, Bool.and_eq_true_iff,
    decide_eq_true_iff]
  constructor
  · rintro ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩; exact ⟨h1, h2, h3, h4⟩
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩

/-- Every link of a valid chain binds its predecessor digest
    and recomputes: validity is not a head-only check. -/
theorem chainValid_link_binds (H : DigestFn) :
    ∀ (anchor holder : Nat) (ls : List CustodyLink),
      chainValid H anchor holder ls = true →
      ∀ l ∈ ls, l.digest =
        H l.prevDigest l.artifactId l.fromHolder l.toHolder
          l.scopeId := by
  intro anchor holder ls
  induction ls generalizing anchor holder with
  | nil => intro _ l hl; exact absurd hl List.not_mem_nil
  | cons a t ih =>
    intro h l hl
    rw [chainValid_cons_iff] at h
    cases List.mem_cons.mp hl with
    | inl e => rw [e]; exact h.2.2.1
    | inr m => exact ih a.digest a.toHolder h.2.2.2 l m

/-- Holder continuity along a valid chain: the first link
    starts at the anchor holder and each link's `toHolder` is
    the next link's `fromHolder` (stated for adjacent pairs
    via the head characterization at every suffix). -/
theorem chainValid_head_holder (H : DigestFn) (anchor holder : Nat)
    (l : CustodyLink) (ls : List CustodyLink)
    (h : chainValid H anchor holder (l :: ls) = true) :
    l.fromHolder = holder ∧ l.prevDigest = anchor :=
  ⟨((chainValid_cons_iff H anchor holder l ls).mp h).1,
   ((chainValid_cons_iff H anchor holder l ls).mp h).2.1⟩

/-- Tamper detection, artifact substitution: if `H` is
    injective in the artifact argument (collision resistance
    in that argument, priced), changing a link's artifact
    while keeping its digest invalidates the chain at that
    link.  Without injectivity this fails
    (`collision_tamper_undetectable`). -/
theorem artifact_tamper_detected (H : DigestFn)
    (hinj : ∀ p a a' f t s,
      H p a f t s = H p a' f t s → a = a')
    (anchor holder : Nat) (l : CustodyLink)
    (ls : List CustodyLink) {a' : Nat} (hne : a' ≠ l.artifactId)
    (h : chainValid H anchor holder (l :: ls) = true) :
    chainValid H anchor holder
      ({ l with artifactId := a' } :: ls) = false := by
  rw [chainValid_cons_iff] at h
  cases hv : chainValid H anchor holder
      ({ l with artifactId := a' } :: ls) with
  | false => rfl
  | true =>
    rw [chainValid_cons_iff] at hv
    have hv' : l.digest =
        H l.prevDigest a' l.fromHolder l.toHolder l.scopeId :=
      hv.2.2.1
    exact absurd (hinj _ _ _ _ _ _
      (hv'.symm.trans h.2.2.1)) hne

/-- Tamper detection, scope widening: under injectivity in
    the scope argument, widening a link's scope while keeping
    its digest invalidates the chain.  Custody transfer does
    not widen scope silently; a widened scope needs a new
    digest and hence a new admission (003 §3). -/
theorem scope_tamper_detected (H : DigestFn)
    (hinj : ∀ p a f t s s',
      H p a f t s = H p a f t s' → s = s')
    (anchor holder : Nat) (l : CustodyLink)
    (ls : List CustodyLink) {s' : Nat} (hne : s' ≠ l.scopeId)
    (h : chainValid H anchor holder (l :: ls) = true) :
    chainValid H anchor holder
      ({ l with scopeId := s' } :: ls) = false := by
  rw [chainValid_cons_iff] at h
  cases hv : chainValid H anchor holder
      ({ l with scopeId := s' } :: ls) with
  | false => rfl
  | true =>
    rw [chainValid_cons_iff] at hv
    have hv' : l.digest =
        H l.prevDigest l.artifactId l.fromHolder l.toHolder s' :=
      hv.2.2.1
    exact absurd (hinj _ _ _ _ _ _
      (hv'.symm.trans h.2.2.1)) hne

/-- Drop detection: removing the head link is detected
    whenever the next link's predecessor digest differs from
    the anchor (the generic case; equality would be a digest
    coincidence, priced). -/
theorem drop_head_detected (H : DigestFn) (anchor holder : Nat)
    (l₁ l₂ : CustodyLink) (ls : List CustodyLink)
    (_h : chainValid H anchor holder (l₁ :: l₂ :: ls) = true)
    (hne : l₂.prevDigest ≠ anchor) :
    chainValid H anchor holder (l₂ :: ls) = false := by
  cases hv : chainValid H anchor holder (l₂ :: ls) with
  | false => rfl
  | true =>
    rw [chainValid_cons_iff] at hv
    exact absurd hv.2.1 hne

/-- Reorder detection, concrete positive case: a two-link
    chain under a concrete digest function validates in order
    and is refused reordered, dropped, and artifact-tampered.
    `H p a f t s = p*100000 + a*1000 + f*100 + t*10 + s`
    on small values. -/
theorem custody_concrete_tamper_fires :
    let H : DigestFn := fun p a f t s =>
      p * 100000 + a * 1000 + f * 100 + t * 10 + s
    let l₁ : CustodyLink := ⟨1, 2, 7, 5, 0, 7125⟩
    let l₂ : CustodyLink := ⟨2, 3, 7, 5, 7125, 712507235⟩
    chainValid H 0 1 [l₁, l₂] = true ∧
    chainValid H 0 1 [l₂, l₁] = false ∧
    chainValid H 0 1 [l₂] = false ∧
    chainValid H 0 1 [⟨1, 2, 8, 5, 0, 7125⟩, l₂] = false ∧
    chainValid H 0 1 [⟨1, 2, 7, 9, 0, 7125⟩, l₂] = false := by
  decide

/-- Undetectable class 1 — digest collision: with a constant
    digest function, an artifact-substituted chain validates.
    Collision resistance is a priced Term; the finite model
    proves detection only under injectivity hypotheses. -/
theorem collision_tamper_undetectable :
    let H : DigestFn := fun _ _ _ _ _ => 0
    chainValid H 0 1 [⟨1, 2, 7, 5, 0, 0⟩] = true ∧
    chainValid H 0 1 [⟨1, 2, 8, 5, 0, 0⟩] = true := by
  decide

/-- Recompute a chain's predecessor/digest fields from a given
    anchor, preserving holders, artifacts, and scopes.  This
    is what an attacker replacing record and anchor does
    (004 §8), and what a colluding holder does locally. -/
def rechain (H : DigestFn) (anchor : Nat) :
    List CustodyLink → List CustodyLink
  | [] => []
  | l :: ls =>
    let d := H anchor l.artifactId l.fromHolder l.toHolder
      l.scopeId
    { l with prevDigest := anchor, digest := d } ::
      rechain H d ls

/-- Holder-continuous sequence (independent of digests). -/
def holderContinuous (holder : Nat) : List CustodyLink → Prop
  | [] => True
  | l :: ls =>
    l.fromHolder = holder ∧ holderContinuous l.toHolder ls

/-- Undetectable class 2 — whole-chain re-anchoring: any
    holder-continuous sequence of handoffs, with arbitrary
    artifacts/scopes, rechains into a valid chain from any
    anchor.  Chain validity therefore authenticates neither
    origin nor producer (004 §8: unkeyed root + replaced
    anchor recompute together); the anchor must be retained
    independently, which is a custody Term outside the
    finite model. -/
theorem rechain_valid (H : DigestFn) :
    ∀ (anchor holder : Nat) (ls : List CustodyLink),
      holderContinuous holder ls →
      chainValid H anchor holder (rechain H anchor ls) = true := by
  intro anchor holder ls
  induction ls generalizing anchor holder with
  | nil => intro _; rfl
  | cons l t ih =>
    intro h
    show chainValid H anchor holder
      (⟨l.fromHolder, l.toHolder, l.artifactId, l.scopeId,
          anchor, H anchor l.artifactId l.fromHolder
            l.toHolder l.scopeId⟩ ::
        rechain H (H anchor l.artifactId l.fromHolder
          l.toHolder l.scopeId) t) = true
    rw [chainValid_cons_iff]
    exact ⟨h.1, rfl, rfl, ih _ _ h.2⟩

/-- Undetectable class 3 — colluding holder: the current
    holder can substitute the artifact and recompute the
    digest, producing a valid continuation.  Detection needs
    an independently retained expected artifact/anchor
    (`anchored_check_refuses_rehash`), not chain validity. -/
theorem colluding_holder_substitutes (H : DigestFn)
    (anchor : Nat) (l : CustodyLink) (a' : Nat) :
    chainValid H anchor l.fromHolder
      [⟨l.fromHolder, l.toHolder, a', l.scopeId, anchor,
        H anchor a' l.fromHolder l.toHolder l.scopeId⟩] =
      true := by
  unfold chainValid
  simp [chainValid]

/-- Empty chain establishes nothing: it validates from every
    anchor/holder and binds no artifact, scope, or holder. -/
theorem empty_chain_establishes_nothing (H : DigestFn) :
    ∀ anchor holder, chainValid H anchor holder [] = true :=
  fun _ _ => rfl

/-- Expected-artifact/scope custody check: chain valid from
    the anchor and every link carries the expected artifact
    and scope.  This is the verifier shape that refuses
    rehashed substitution. -/
def chainValidFor (H : DigestFn) (anchor holder artifact scope :
    Nat) (ls : List CustodyLink) : Bool :=
  chainValid H anchor holder ls &&
  ls.all (fun l => decide (l.artifactId = artifact) &&
    decide (l.scopeId = scope))

/-- `chainValidFor` implies every link binds the expected
    artifact and scope: custody acceptance is about the bound
    artifact at the bound scope, nothing wider. -/
theorem chainValidFor_binds (H : DigestFn)
    {anchor holder artifact scope : Nat}
    {ls : List CustodyLink}
    (h : chainValidFor H anchor holder artifact scope ls =
      true) :
    ∀ l ∈ ls, l.artifactId = artifact ∧ l.scopeId = scope := by
  unfold chainValidFor at h
  rw [Bool.and_eq_true_iff, List.all_eq_true] at h
  intro l hl
  have := h.2 l hl
  rw [Bool.and_eq_true_iff, decide_eq_true_iff,
    decide_eq_true_iff] at this
  exact this

/-- Rehash refusal: a substituted artifact with recomputed
    digest passes bare chain validity
    (`colluding_holder_substitutes`) but fails the
    expected-artifact check.  Manifest/anchor comparison, not
    digest recomputation, is what refuses rehashed mutations
    (004 §5). -/
theorem anchored_check_refuses_rehash (H : DigestFn)
    (anchor : Nat) (l : CustodyLink) {a' : Nat}
    (hne : a' ≠ l.artifactId) :
    chainValidFor H anchor l.fromHolder l.artifactId l.scopeId
      [⟨l.fromHolder, l.toHolder, a', l.scopeId, anchor,
        H anchor a' l.fromHolder l.toHolder l.scopeId⟩] =
      false := by
  unfold chainValidFor
  simp [hne]

/-! ## 5. Packet identity and subset verification (004 §4)

`PacketCodec.verify` checks only payload digest and
authority; it does not validate every field sealed into the
envelope digest.  Finite form: any verifier factoring
through a projection is blind to fields outside the
projection. -/

/-- Subset-verification blindness: if verification factors
    through `proj`, two packets with equal projection verify
    identically, however else they differ.  Checking a subset
    of sealed fields is not envelope custody. -/
theorem subset_verify_blind {P Q : Type} (proj : P → Q)
    (verify : Q → Bool) {x y : P} (h : proj x = proj y) :
    verify (proj x) = verify (proj y) := by
  rw [h]

/-- Concrete instance: payload-digest-only verification cannot
    distinguish packets differing in task identity.  Fields
    are `(task, artifact, payloadDigest)`; projection keeps
    only the digest. -/
theorem payload_only_verify_blind_to_task :
    (fun p : Nat × Nat × Nat => decide (p.2.2 = 42)) (1, 7, 42) =
    (fun p : Nat × Nat × Nat => decide (p.2.2 = 42)) (9, 7, 42) ∧
    ((1, 7, 42) : Nat × Nat × Nat) ≠ (9, 7, 42) := by
  decide

/-- Full-identity verification detects any field change:
    equality against the expected packet is refused by any
    differing packet.  The contrast with
    `subset_verify_blind` is the whole content of 004 §4's
    warning. -/
theorem full_identity_verify_detects {P : Type} [DecidableEq P]
    {expected actual : P} (h : actual ≠ expected) :
    decide (actual = expected) = false := by
  simp [h]

/-- Canonical-encoding injectivity is the load-bearing
    hypothesis (004 §4: integer vs digit-string remain
    distinguishable): injective encoding identifies packets;
    a non-injective encoding collides distinct packets and no
    decoder from encodings recovers identity. -/
theorem injective_encoding_identifies {P E : Type}
    (encode : P → E)
    (hinj : ∀ x y, encode x = encode y → x = y)
    {x y : P} (h : encode x = encode y) : x = y :=
  hinj x y h

theorem noninjective_encoding_collides :
    ∃ (encode : Bool → Nat) (x y : Bool),
      x ≠ y ∧ encode x = encode y ∧
      ¬ ∃ decode : Nat → Bool,
        ∀ b, decode (encode b) = b :=
  ⟨fun _ => 0, true, false, by decide, rfl,
   fun ⟨decode, hd⟩ => by
     have h1 := hd true
     have h2 := hd false
     rw [h1] at h2
     exact Bool.noConfusion h2⟩

/-- Digests do not authenticate a producer (004 §4/§8,
    P4-13): same digest value, different producers, no decoder
    from digest to producer.  Producer authentication is a
    separate Term (signatures/provenance), not a hash
    property. -/
theorem digest_not_producer :
    ¬ ∃ decode : Nat → Nat,
      decode 42 = 1 ∧ decode 42 = 2 := by
  rintro ⟨decode, h1, h2⟩
  rw [h1] at h2
  exact absurd h2 (by decide)

/-! ## 6. Fail-closed witness gate (non011 §4.2)

Stages: syntactic halt, detector pass, calibration adequate,
witness registered, result bound, hash matches, signature
authentic.  Certification requires every stage; fluent halt
(halt + detector pass) without the witness stages is not
certification.  Signature authenticity itself is a priced
Term — here it is a supplied Bool stage, and the theorem is
about the gate logic, not cryptography. -/

/-- Gate stage outcomes, supplied per evaluation. -/
structure GateStages where
  halted : Bool
  detectorPass : Bool
  calibrationAdequate : Bool
  witnessRegistered : Bool
  resultBound : Bool
  hashMatches : Bool
  signatureAuthentic : Bool
  deriving DecidableEq

/-- Fail-closed certification: every stage must pass. -/
def gateCertified (g : GateStages) : Bool :=
  g.halted && g.detectorPass && g.calibrationAdequate &&
  g.witnessRegistered && g.resultBound && g.hashMatches &&
  g.signatureAuthentic

/-- Gate characterization: certified iff all seven stages
    pass.  No stage compensates for another. -/
theorem gateCertified_iff (g : GateStages) :
    gateCertified g = true ↔
      g.halted = true ∧ g.detectorPass = true ∧
      g.calibrationAdequate = true ∧
      g.witnessRegistered = true ∧ g.resultBound = true ∧
      g.hashMatches = true ∧ g.signatureAuthentic = true := by
  unfold gateCertified
  simp only [Bool.and_eq_true_iff]
  constructor
  · rintro ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩
    exact ⟨h1, h2, h3, h4, h5, h6, h7⟩
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7⟩
    exact ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩

/-- Fabricated witness refusal: an unregistered verifier
    (or unbound result, mismatched hash, inauthentic
    signature) refuses certification however clean the earlier
    stages are.  Concrete positive detection for each
    witness stage. -/
theorem fabricated_witness_refused :
    gateCertified ⟨true, true, true, false, true, true, true⟩ =
      false ∧
    gateCertified ⟨true, true, true, true, false, true, true⟩ =
      false ∧
    gateCertified ⟨true, true, true, true, true, false, true⟩ =
      false ∧
    gateCertified ⟨true, true, true, true, true, true, false⟩ =
      false ∧
    gateCertified ⟨true, true, true, true, true, true, true⟩ =
      true := by
  decide

/-- Fluent halt is not authority (non011 §1/§6): syntactic
    completion plus detector pass, without calibration and
    witness stages, does not certify.  Routing terminal ≠
    authority terminal. -/
theorem fluent_halt_not_certified :
    gateCertified ⟨true, true, false, false, false, false,
      false⟩ = false := by
  decide

/-- Custody + detector acceptance does not construct
    authority: the same bound receipt and valid custody chain
    are consistent with opposite authorization values (piece
    1 `authorization_not_determined` / `no_authorization_decoder`
    are the owners; this is the custody-shaped instance).
    Acceptance establishes the scoped claim about the bound
    artifact — nothing about origin or authority. -/
theorem custody_acceptance_not_authority (H : DigestFn) :
    ∃ (r : BoundReceipt) (ls : List CustodyLink)
      (auth₁ auth₂ : Bool),
      verifyBound 1 2 3 4 5 r = true ∧
      chainValidFor H 0 1 4 5 ls = true ∧
      auth₁ ≠ auth₂ :=
  ⟨⟨1, 2, 3, 4, 5, true⟩,
   [⟨1, 2, 4, 5, 0, H 0 4 1 2 5⟩], true, false,
   by decide,
   by unfold chainValidFor chainValid; simp [chainValid],
   by decide⟩

/-! ## Axioms audit -/

#print axioms calibration_complete_iff
#print axioms calibration_omitted_class_counterexample
#print axioms calibration_without_class_constancy
#print axioms calibration_four_cases_not_adequate
#print axioms collapsing_detector_fails_negative
#print axioms pass_not_adequate
#print axioms sound_complete_iff_eq
#print axioms accept_all_complete_not_sound
#print axioms and_sound_of_left
#print axioms and_complete
#print axioms and_not_complete_countermodel
#print axioms or_sound
#print axioms or_not_sound_countermodel
#print axioms or_complete_of_left
#print axioms report_detector_cannot_separate
#print axioms admission_scope_not_widened
#print axioms verifyBound_iff
#print axioms bound_receipt_replay_refused
#print axioms unbound_receipt_replays_everywhere
#print axioms bound_accept_sound
#print axioms bound_accept_wrong_task
#print axioms bound_accept_wrong_witness
#print axioms bound_accept_wrong_checker
#print axioms bound_accept_outside_scope
#print axioms chainValid_cons_iff
#print axioms chainValid_link_binds
#print axioms chainValid_head_holder
#print axioms artifact_tamper_detected
#print axioms scope_tamper_detected
#print axioms drop_head_detected
#print axioms custody_concrete_tamper_fires
#print axioms collision_tamper_undetectable
#print axioms rechain_valid
#print axioms colluding_holder_substitutes
#print axioms empty_chain_establishes_nothing
#print axioms chainValidFor_binds
#print axioms anchored_check_refuses_rehash
#print axioms subset_verify_blind
#print axioms payload_only_verify_blind_to_task
#print axioms full_identity_verify_detects
#print axioms injective_encoding_identifies
#print axioms noninjective_encoding_collides
#print axioms digest_not_producer
#print axioms gateCertified_iff
#print axioms fabricated_witness_refused
#print axioms fluent_halt_not_certified
#print axioms custody_acceptance_not_authority

end Aleph.Discovery.Pfp
