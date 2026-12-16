import Aleph.«1.1.0.0.28.FiniteHermitianization»
import Aleph.«1.2.0.0.13.ObservationIdentity»

/-!
# Exact-rational joint error independence, shared-upstream negative control, and custody lineage verification (`OWE-11001`)

Core-only Lean 4.33 module (imports `WitnessedDifference.FiniteHermitianization` and
`Reasoning.ObservationIdentity`; zero floats; axioms within `propext` and `Quot.sound`).

Discharges `OWE-11001` (Milestone 10):
1. **Declared exact-rational joint error model (`JointErrorTable`)**:
   * A `2 × 2` rational table `(p00, p01, p10, p11 : Q)` over `{ok, err} × {ok, err}` with
     nonnegative entries summing to `1` (`ValidDist`), marginal error rates `errA = p10 + p11` and
     `errB = p01 + p11`, and joint error rate `errAB = p11`.
   * Two distinct origins count as statistically independent in the model (`StatIndependent`) when
     `errAB = errA * errB`; on any `ValidDist`, this is equivalent to vanishing `2 × 2` determinant
     `p00 * p11 = p01 * p10` (`statIndependent_iff_det_zero`).
   * Independent failure rates `(qA, qB)` produce a `ValidDist` satisfying `StatIndependent`
     (`productDist_independent`).
2. **Negative control: shared upstream error source**:
   * `sharedUpstreamDist s a b`: an upstream source fails with rate `s` (`0 < s < 1`, causing both
     downstream origins to err together) and otherwise allows independent local error rates `a, b`
     (`0 ≤ a < 1`, `0 ≤ b < 1`).
   * The error covariance equals `errAB - errA * errB = s * (1 - s) * (1 - a) * (1 - b) > 0`
     (`sharedUpstream_covariance`, `sharedUpstream_not_independent`), so two distinct origins sharing
     an upstream failure mode fail `StatIndependent`.
   * `effectivePairWitnessCount` returns `2` only when `DER-13001` sees `2` distinct bound origins
     AND `checkStatIndependent` holds, collapsing the shared-upstream fixture `(s = 1/5, a = 1/10, b = 1/10)`
     from raw `witnessCount = 2` to `1` (`negative_control_shared_upstream_collapses`).
3. **Custody-log lineage verification (catching source-dropping relays)**:
   * An append-only `CustodyEvent` log reconstructs the actual lineage `actualLineage log tag` of
     every report tag.
   * Honest `relay` steps matched to `forward` custody events preserve `lineageMatchesLog` and the
     `DER-13001` origin (`honest_relay_matches_custody`).
   * A relay that drops its upstream lineage and claims itself as origin (`[relayActor]`) inflates
     `DER-13001`'s raw `witnessCount` from `1` to `2`, whereas `custodyVerifiedWitnessCount` checks
     each report's reported lineage against the custody log and refuses the spoofed origin, keeping
     the verified count at `1` (`source_dropping_relay_caught`).
-/

namespace OmegaCodex.Reasoning.JointErrorLineage

open WitnessedDifference.FiniteHermitianization
open OmegaCodex.Reasoning.ObservationIdentity

/-! ## 1. Exact-rational `2 × 2` joint error model -/

structure JointErrorTable where
  p00 : Q
  p01 : Q
  p10 : Q
  p11 : Q

def ValidDist (t : JointErrorTable) : Prop :=
  0 ≤ t.p00 ∧ 0 ≤ t.p01 ∧ 0 ≤ t.p10 ∧ 0 ≤ t.p11 ∧
  t.p00 + t.p01 + t.p10 + t.p11 = 1

def errA (t : JointErrorTable) : Q := t.p10 + t.p11
def errB (t : JointErrorTable) : Q := t.p01 + t.p11
def errAB (t : JointErrorTable) : Q := t.p11

def StatIndependent (t : JointErrorTable) : Prop :=
  errAB t = errA t * errB t

def checkStatIndependent (t : JointErrorTable) : Bool :=
  decide (errAB t = errA t * errB t)

theorem checkStatIndependent_iff (t : JointErrorTable) :
    checkStatIndependent t = true ↔ StatIndependent t :=
  decide_eq_true_iff

private theorem q_sub_pos_of_lt {x y : Q} (h : x < y) : 0 < y - x := by
  induction x using Quotient.ind with | _ rx =>
  induction y using Quotient.ind with | _ ry =>
  change 0 * (ry.den * rx.den) < (ry.num * rx.den - rx.num * ry.den) * 1
  change rx.num * ry.den < ry.num * rx.den at h
  omega

theorem statIndependent_iff_det_zero (t : JointErrorTable) (hv : ValidDist t) :
    StatIndependent t ↔ t.p00 * t.p11 = t.p01 * t.p10 := by
  have hsum := hv.2.2.2.2
  unfold StatIndependent errAB errA errB
  have hid : (t.p00 + t.p01 + t.p10 + t.p11) * t.p11 - (t.p10 + t.p11) * (t.p01 + t.p11) =
      t.p00 * t.p11 - t.p01 * t.p10 := by
    generalize t.p00 = a; generalize t.p01 = b; generalize t.p10 = c; generalize t.p11 = d
    rat_ring
  rw [hsum, Q.one_mul] at hid
  constructor
  · intro hind
    apply Q.eq_of_sub_eq_zero
    conv at hid => lhs; arg 1; rw [hind]
    rw [Q.sub_self] at hid
    exact hid.symm
  · intro hdet
    apply Q.eq_of_sub_eq_zero
    rw [hid, hdet, Q.sub_self]

def productDist (qA qB : Q) : JointErrorTable where
  p00 := (1 - qA) * (1 - qB)
  p01 := (1 - qA) * qB
  p10 := qA * (1 - qB)
  p11 := qA * qB

theorem productDist_independent {qA qB : Q}
    (hqA0 : 0 ≤ qA) (hqA1 : qA ≤ 1) (hqB0 : 0 ≤ qB) (hqB1 : qB ≤ 1) :
    ValidDist (productDist qA qB) ∧ StatIndependent (productDist qA qB) := by
  have h1A : 0 ≤ 1 - qA := (Q.le_iff_sub_nonneg _ _).mp hqA1
  have h1B : 0 ≤ 1 - qB := (Q.le_iff_sub_nonneg _ _).mp hqB1
  refine ⟨⟨Q.mul_nonneg h1A h1B, Q.mul_nonneg h1A hqB0,
           Q.mul_nonneg hqA0 h1B, Q.mul_nonneg hqA0 hqB0, ?_⟩, ?_⟩
  · dsimp [productDist]; rat_ring
  · unfold StatIndependent errAB errA errB productDist; rat_ring

/-! ## 2. Negative control: shared upstream failure source -/

/-- Shared upstream source fails with rate `s` (forcing both origins to err), and otherwise origins
err independently at local rates `a` and `b`. -/
def sharedUpstreamDist (s a b : Q) : JointErrorTable where
  p00 := (1 - s) * (1 - a) * (1 - b)
  p01 := (1 - s) * (1 - a) * b
  p10 := (1 - s) * a * (1 - b)
  p11 := s + (1 - s) * a * b

theorem sharedUpstream_valid {s a b : Q}
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb0 : 0 ≤ b) (hb1 : b ≤ 1) :
    ValidDist (sharedUpstreamDist s a b) := by
  have h1s : 0 ≤ 1 - s := (Q.le_iff_sub_nonneg _ _).mp hs1
  have h1a : 0 ≤ 1 - a := (Q.le_iff_sub_nonneg _ _).mp ha1
  have h1b : 0 ≤ 1 - b := (Q.le_iff_sub_nonneg _ _).mp hb1
  refine ⟨Q.mul_nonneg (Q.mul_nonneg h1s h1a) h1b,
          Q.mul_nonneg (Q.mul_nonneg h1s h1a) hb0,
          Q.mul_nonneg (Q.mul_nonneg h1s ha0) h1b,
          Q.add_nonneg hs0 (Q.mul_nonneg (Q.mul_nonneg h1s ha0) hb0), ?_⟩
  dsimp [sharedUpstreamDist]
  rat_ring

/-- Exact error covariance of two origins sharing an upstream failure rate `s`. -/
theorem sharedUpstream_covariance (s a b : Q) :
    errAB (sharedUpstreamDist s a b) -
      errA (sharedUpstreamDist s a b) * errB (sharedUpstreamDist s a b) =
    s * (1 - s) * (1 - a) * (1 - b) := by
  unfold errAB errA errB sharedUpstreamDist
  rat_ring

theorem sharedUpstream_not_independent {s a b : Q}
    (hs0 : 0 < s) (hs1 : s < 1) (ha1 : a < 1) (hb1 : b < 1) :
    ¬ StatIndependent (sharedUpstreamDist s a b) := by
  intro hind
  have hcov := sharedUpstream_covariance s a b
  unfold StatIndependent at hind
  rw [hind, Q.sub_self] at hcov
  have hpos : 0 < s * (1 - s) * (1 - a) * (1 - b) :=
    Q.mul_pos (Q.mul_pos (Q.mul_pos hs0 (q_sub_pos_of_lt hs1)) (q_sub_pos_of_lt ha1)) (q_sub_pos_of_lt hb1)
  exact Q.ne_of_gt hpos hcov.symm

/-- Pairwise witness count gated by statistical error independence (`OWE-11001`):
two distinct origins count as `2` only when `checkStatIndependent t = true`; a correlated pair
collapses to `1`. -/
def effectivePairWitnessCount (subj pred : Nat) (rs : List Report) (t : JointErrorTable) : Nat :=
  let raw := witnessCount subj pred rs
  if raw == 2 then
    if checkStatIndependent t then 2 else 1
  else raw

theorem negative_control_shared_upstream_collapses :
    let rs := [fromOrigin 0 7, fromOrigin 1 8]
    let tCorrelated := sharedUpstreamDist (1 / 5) (1 / 10) (1 / 10)
    let tIndep := productDist (1 / 10) (1 / 10)
    witnessCount 1 2 rs = 2 ∧
    effectivePairWitnessCount 1 2 rs tCorrelated = 1 ∧
    effectivePairWitnessCount 1 2 rs tIndep = 2 := by
  exact ⟨by decide, by decide +kernel, by decide +kernel⟩

/-! ## 3. Custody-log lineage verification (catching source-dropping relays) -/

inductive CustodyEvent where
  | emit (tag originActor : Nat)
  | forward (newTag parentTag relayActor : Nat)
  deriving Repr, DecidableEq

/-- Reconstructs the actual lineage of `tag` from an append-only custody log (newest event first). -/
def actualLineage : List CustodyEvent → Nat → Option (List Nat)
  | [], _ => none
  | .emit t o :: rest, q =>
    if t = q then some [o] else actualLineage rest q
  | .forward nt pt actor :: rest, q =>
    if nt = q then (actualLineage rest pt).map (fun lin => actor :: lin)
    else actualLineage rest q

def lineageMatchesLog (log : List CustodyEvent) (r : Report) : Bool :=
  decide (actualLineage log r.tag = some r.lineage)

def custodyVerifiedWitnessCount (log : List CustodyEvent) (subj pred : Nat) (rs : List Report) : Nat :=
  witnessCount subj pred (rs.filter (lineageMatchesLog log))

theorem honest_relay_matches_custody (log : List CustodyEvent) (r : Report)
    (newTag actor : Nat) (hmatch : lineageMatchesLog log r = true) :
    let r' : Report := { relay actor r with tag := newTag }
    lineageMatchesLog (.forward newTag r.tag actor :: log) r' = true := by
  dsimp only
  unfold lineageMatchesLog at hmatch ⊢
  have heq : actualLineage log r.tag = some r.lineage := of_decide_eq_true hmatch
  apply decide_eq_true
  unfold actualLineage relay
  dsimp only
  rw [if_pos rfl, heq]
  rfl

/-- Source-dropping relay negative control: origin `7` emits tag `0`; actor `9` forwards tag `0` as
tag `1` in the custody log, yet drops `7` and reports `[9]` as its lineage.
Raw `DER-13001` `witnessCount` sees `2` distinct origins (`7` and `9`), whereas
`custodyVerifiedWitnessCount` rejects the spoofed lineage and counts `1`. -/
def custodyLogDemo : List CustodyEvent :=
  [.forward 1 0 9, .emit 0 7]

def honestOriginReport : Report := ⟨0, 1, 2, some (0, 10), [7]⟩
def sourceDroppingRelay : Report := ⟨1, 1, 2, some (0, 10), [9]⟩
def honestRelayReport : Report := ⟨1, 1, 2, some (0, 10), [9, 7]⟩

theorem source_dropping_relay_caught :
    witnessCount 1 2 [honestOriginReport, sourceDroppingRelay] = 2 ∧
    lineageMatchesLog custodyLogDemo sourceDroppingRelay = false ∧
    custodyVerifiedWitnessCount custodyLogDemo 1 2 [honestOriginReport, sourceDroppingRelay] = 1 ∧
    lineageMatchesLog custodyLogDemo honestRelayReport = true ∧
    custodyVerifiedWitnessCount custodyLogDemo 1 2 [honestOriginReport, honestRelayReport] = 1 := by
  decide

end OmegaCodex.Reasoning.JointErrorLineage
