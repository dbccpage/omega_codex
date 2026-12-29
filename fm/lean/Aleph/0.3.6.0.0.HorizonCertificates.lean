import Aleph.«0.0.0.0.4.FiberObstruction»
import GenesisAtlas.Ch04_HorizonAndEndogenous

/-!
# Ch04 finite-horizon report certificate

The actual `horizonSys T` has equal trajectories through `d` actions for
`d ≤ T`, but the first Boolean components of its two initial states differ.
The report retains every unit-action trajectory of length at most `d`; this
is not a generic adaptive reply tree. The Ch04 theorem separately supplies a
strategy that separates the states at depth `T + 1`.

Terms: Ch04's deterministic system, unit action, and bounded trajectories.
The certificate blocks a decoder for this report and demand; it does not
license an ascent, an implementation, or an infinite-horizon claim.
AuthorityEffect: None.
-/

namespace Aleph.HorizonCertificates

open Aleph.Obstruction GenesisAtlas.Ch04

/-- All unit-action observation trajectories of length at most `d`. -/
def report (T d : Nat) (x : Bool × Nat) : Fin (d + 1) → List Bool :=
  fun k => obsTrajectory (horizonSys T) x (List.replicate k.val ())

/-- A supplied depth bound produces an explicit obstructing pair. -/
def horizonCert (T d : Nat) (hd : d ≤ T) :
    Cert (Bool × Nat) (Fin (d + 1) → List Bool) Bool where
  pi := report T d
  need := Prod.fst
  a := (false, 0)
  b := (true, 0)
  sameReport := by
    funext k
    have tree := (strict_horizon_separation T).1
    have same := (sameReportTree_iff_obsTrajectory (horizonSys T) T _ _).mp tree
    apply same
    simp only [List.length_replicate]
    have hk := k.isLt
    omega
  diffNeed := by decide

/-- A decoder of the bounded trajectory report cannot recover the initial bit. -/
theorem bounded_report_blocks_decoder (T d : Nat) (hd : d ≤ T) :
    ¬ Factors (report T d) Prod.fst :=
  cert_blocks (horizonCert T d hd)

/-- Ch04 supplies a separating strategy at the next depth. -/
theorem next_depth_separates (T : Nat) :
    ∃ s : AdaptiveStrategy Unit Bool Bool (T + 1),
      evalStrategy (horizonSys T) s (false, 0) = false ∧
      evalStrategy (horizonSys T) s (true, 0) = true :=
  (strict_horizon_separation T).2

#print axioms horizonCert
#print axioms bounded_report_blocks_decoder
#print axioms next_depth_separates

end Aleph.HorizonCertificates
