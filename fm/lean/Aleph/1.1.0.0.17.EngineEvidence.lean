import Init.Omega

/-!
Absorbed from `fm/lean/AnomalonCosmos/WitnessedDifference/EngineEvidence.lean` at `4d1e6e58264779eabeadda9fa27fa1a9e8c8d2f4`.
Declarations keep their statements. Imports of retired modules name the current owner.
-/


namespace WitnessedDifference.EngineEvidence

structure Head where
  count : Nat
  digest : Nat
  deriving DecidableEq

/-- Digests are opaque equality tokens supplied by the host. -/
def matchesPin (pin current : Head) : Bool :=
  decide (current.count = pin.count ∧ current.digest = pin.digest)

theorem strict_prefix_refused (pin current : Head) (shorter : current.count < pin.count) :
    matchesPin pin current = false := by
  have different : current.count ≠ pin.count := by omega
  simp [matchesPin, different]

inductive Recovery where
  | complete | recoverable | unverifiable | refused
  deriving DecidableEq

/-- One segment, with the already validated predecessor digest of its observed head. -/
def recover (pin : Option Head) (current : Head) (previous : Option Nat) : Recovery :=
  match pin with
  | none => .unverifiable
  | some expected =>
    if matchesPin expected current then .complete
    else if current.count = expected.count + 1 ∧ 0 < expected.count ∧
        previous = some expected.digest then .recoverable
    else .refused

theorem recovery_partial_iff (pin current : Head) (previous : Option Nat) :
    recover (some pin) current previous = .recoverable ↔
      current.count = pin.count + 1 ∧ 0 < pin.count ∧ previous = some pin.digest := by
  simp only [recover]
  split
  · rename_i exactPin
    have counts : current.count = pin.count :=
      (of_decide_eq_true (p := current.count = pin.count ∧ current.digest = pin.digest) exactPin).1
    have notNext : current.count ≠ pin.count + 1 := by omega
    simp [notNext]
  · split <;> simp_all

theorem no_pin_unverifiable (current : Head) (previous : Option Nat) :
    recover none current previous = .unverifiable := rfl

structure Spend where
  calls : Nat
  tokens : Nat
  cost : Nat

def within (spend limit : Spend) : Prop :=
  spend.calls ≤ limit.calls ∧ spend.tokens ≤ limit.tokens ∧ spend.cost ≤ limit.cost

def reserving (spend : Spend) (tokens cost : Nat) : Spend :=
  ⟨spend.calls + 1, spend.tokens + tokens, spend.cost + cost⟩

def reserve (limit spend : Spend) (tokens cost : Nat) : Option Spend :=
  if spend.calls + 1 ≤ limit.calls ∧ spend.tokens + tokens ≤ limit.tokens ∧
      spend.cost + cost ≤ limit.cost then some (reserving spend tokens cost)
  else none

def reserveAll (limit : Spend) : Spend → List (Nat × Nat) → Option Spend
  | spend, [] => some spend
  | spend, request :: rest =>
    (reserve limit spend request.1 request.2).bind (fun next => reserveAll limit next rest)

theorem reservations_preserve_limits (limit spend result : Spend) (requests : List (Nat × Nat))
    (initial : within spend limit) (completed : reserveAll limit spend requests = some result) :
    within result limit := by
  induction requests generalizing spend with
  | nil =>
    have eq : spend = result := Option.some.inj completed
    simpa [← eq] using initial
  | cons request rest ih =>
    simp only [reserveAll, reserve] at completed
    split at completed
    · rename_i fits
      exact ih (reserving spend request.1 request.2) fits completed
    · simp at completed

inductive Accounting where
  | pending | released | settled (usage : Nat)

def charged (reservation : Nat) : Accounting → Nat
  | .pending => reservation
  | .released => 0
  | .settled usage => usage

theorem settlement_preserves_limit (other reservation actual limit : Nat)
    (pendingFits : other + charged reservation .pending ≤ limit)
    (noOverrun : actual ≤ reservation) :
    other + charged reservation (.settled actual) ≤ limit := by
  simp only [charged] at *
  omega

theorem pending_recovery_refuses_extra (other reservation next limit : Nat)
    (tooLarge : limit < other + reservation + next) :
    ¬ other + charged reservation .pending + next ≤ limit := by
  simp only [charged]
  omega

structure Activation where
  hitSubject : Nat
  dangerSubject : Nat
  admitted : Bool
  suspended : Bool
  healthy : Bool

def admitGuard (requested : Nat) (evidence : Activation) : Bool :=
  evidence.admitted && !evidence.suspended && evidence.healthy &&
    (evidence.hitSubject == requested) && (evidence.dangerSubject == requested)

theorem guard_admission_evidence (requested : Nat) (evidence : Activation) :
    admitGuard requested evidence = true ↔
      evidence.admitted = true ∧ evidence.suspended = false ∧ evidence.healthy = true ∧
      evidence.hitSubject = requested ∧ evidence.dangerSubject = requested := by
  simp [admitGuard, and_assoc]

inductive Serve where
  | stored (answer : Nat)
  | execute
  deriving DecidableEq

def serve (acknowledged : List (Nat × Nat)) (request : Nat) : Serve :=
  match acknowledged.lookup request with
  | some answer => .stored answer
  | none => .execute

theorem acknowledged_replay_stays_stored (earlier later : List (Nat × Nat))
    (request answer : Nat) (ack : earlier.lookup request = some answer) :
    serve (earlier ++ later) request = .stored answer := by
  simp [serve, List.lookup_append, ack]

def boundParents (current : List (Nat × Nat)) (parents : List (Nat × Nat)) : Bool :=
  parents.all (fun (key, digest) => current.lookup key == some digest)

theorem changed_parent_refuses (current parents : List (Nat × Nat)) (key digest : Nat)
    (required : (key, digest) ∈ parents) (changed : current.lookup key ≠ some digest) :
    boundParents current parents = false := by
  have missing : ¬ boundParents current parents = true := by
    intro accepted
    exact changed (by simpa using (List.all_eq_true.mp accepted) _ required)
  cases h : boundParents current parents <;> simp_all

/-- The time-only part of the signed attestation verifier's issue window. -/
def fresh (issued expires now : Nat) : Bool :=
  decide (issued ≤ now ∧ now < expires)

theorem expired_attestation_stays_expired (issued expires now later : Nat)
    (expired : expires ≤ now) (forward : now ≤ later) :
    fresh issued expires later = false := by
  have stale : ¬ later < expires := by omega
  simp [fresh, stale]

/-- Cross-multiplied comparison for a common positive false-positive count. -/
def samePositiveFpr (fp tn₁ tn₂ : Nat) : Prop :=
  fp * (fp + tn₂) = fp * (fp + tn₁)

theorem missing_negatives_change_fpr (fp tn₁ tn₂ : Nat)
    (signal : 0 < fp) (different : tn₁ ≠ tn₂) :
    ¬ samePositiveFpr fp tn₁ tn₂ := by
  intro equalRates
  apply different
  have counts := Nat.eq_of_mul_eq_mul_left signal equalRates
  omega

def discoveryWithin (tp fp numerator denominator : Nat) : Prop :=
  fp * denominator ≤ (tp + fp) * numerator

theorem pooling_preserves_discovery_bound (tp₁ fp₁ tp₂ fp₂ n d : Nat)
    (first : discoveryWithin tp₁ fp₁ n d) (second : discoveryWithin tp₂ fp₂ n d) :
    discoveryWithin (tp₁ + tp₂) (fp₁ + fp₂) n d := by
  unfold discoveryWithin at *
  simp only [Nat.add_mul] at *
  omega

end WitnessedDifference.EngineEvidence
