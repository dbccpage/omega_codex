import WitnessedDifference.NoisyTriangleMarginals
import WitnessedDifference.SignedBellReconstruction

/-!
DER-9161. The two Alice fragments of an isotropic binary Bell report are
completed over the supplied shared B0/B1 correlation t/d. The carrier,
uniform single marginals, rational scaling, and common reconstruction
interface are supplied. This proves positive-assignment feasibility.
-/

namespace WitnessedDifference.BellFragmentBoundary

open NoisyTriangleMarginals

/-- The order of the triple is (A0, B0, B1). Mismatch probabilities use
    denominator 2*d, so the integer joint has total 8*d. -/
def FirstFragment (d p t : Int) : Prop :=
  ∃ ws, Positive ws ∧ FullReports ws (2*d) (d-p) (d-t) (d-p)

/-- The order is (A1, B0, B1), with correlation -p/d on the last edge. -/
def SecondFragment (d p t : Int) : Prop :=
  ∃ ws, Positive ws ∧ FullReports ws (2*d) (d-p) (d-t) (d+p)

theorem first_fragment_interval (d p t : Int) (hp : 0 ≤ p) :
    FirstFragment d p t ↔ 2*p-d ≤ t ∧ t ≤ d := by
  unfold FirstFragment
  refine (positive_joint_iff (2*d) (d-p) (d-t) (d-p)).trans ?_
  constructor
  · rintro ⟨h0,h1,h2,h3⟩
    exact ⟨by omega, by omega⟩
  · rintro ⟨h0,h1⟩
    exact ⟨by omega, by omega, by omega, by omega⟩

theorem second_fragment_interval (d p t : Int) (hp : 0 ≤ p) :
    SecondFragment d p t ↔ -d ≤ t ∧ t ≤ d-2*p := by
  unfold SecondFragment
  refine (positive_joint_iff (2*d) (d-p) (d-t) (d+p)).trans ?_
  constructor
  · rintro ⟨h0,h1,h2,h3⟩
    exact ⟨by omega, by omega⟩
  · rintro ⟨h0,h1⟩
    exact ⟨by omega, by omega, by omega, by omega⟩

/-- The same interface value must complete both fragments. -/
theorem common_boundary_iff (d p : Int) (hp : 0 ≤ p) :
    (∃ t, FirstFragment d p t ∧ SecondFragment d p t) ↔ 2*p ≤ d := by
  constructor
  · rintro ⟨t, hf, hs⟩
    obtain ⟨hf, _⟩ := (first_fragment_interval d p t hp).mp hf
    obtain ⟨_, hs⟩ := (second_fragment_interval d p t hp).mp hs
    omega
  · intro h
    exact ⟨0, (first_fragment_interval d p 0 hp).mpr ⟨by omega, by omega⟩,
      (second_fragment_interval d p 0 hp).mpr ⟨by omega, by omega⟩⟩

/-- Relate the two triangle completion problems to the existing four-bit
    Bell report, whose integer weights have total 16*d. -/
theorem common_boundary_iff_positive_joint (d p : Int)
    (hd : 0 < d) (hp : 0 ≤ p) :
    (∃ t, FirstFragment d p t ∧ SecondFragment d p t) ↔
      (∃ ws, SignedBellReconstruction.report ws =
        SignedBellReconstruction.isotropicReport d p ∧
        SignedBellReconstruction.Nonnegative ws) := by
  rw [common_boundary_iff d p hp,
    SignedBellReconstruction.isotropic_positive_iff d p (by omega)]

/-- At visibility 3/5 both fragments have positive completions separately,
    but every choice of a shared boundary correlation fails. -/
theorem separate_feasibility_loses_compatibility :
    FirstFragment 5 3 5 ∧ SecondFragment 5 3 (-5) ∧
      ¬ ∃ t, FirstFragment 5 3 t ∧ SecondFragment 5 3 t := by
  rw [first_fragment_interval 5 3 5 (by decide),
    second_fragment_interval 5 3 (-5) (by decide),
    common_boundary_iff 5 3 (by decide)]
  decide

#print axioms first_fragment_interval
#print axioms second_fragment_interval
#print axioms common_boundary_iff
#print axioms common_boundary_iff_positive_joint
#print axioms separate_feasibility_loses_compatibility

end WitnessedDifference.BellFragmentBoundary
