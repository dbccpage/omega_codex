import ProjectionObstruction.DualWitness.ZeroGap
import Aleph.«0.4.1.0.0.IntegerCochains»
import Aleph.«0.0.0.0.4.FiberObstruction»

/-!
Scaling and ordered integer objective values. A finite dual certificate below supplies attainment and the comparison against every gauge in its domain.
-/

namespace MSSN.Level18

/-- Multiplying both integer objectives by a positive natural scale preserves their order. -/
theorem rat_scale_monotonic (v1 v2 : Int) (scale : Nat) (hScale : scale > 0) :
    v1 ≤ v2 → v1 * (scale : Int) ≤ v2 * (scale : Int) := by
  intro h
  exact Int.mul_le_mul_of_nonneg_right h (by omega)

theorem rat_unscale_monotonic (v1 v2 : Int) (scale : Nat) (hScale : scale > 0) :
    v1 * (scale : Int) ≤ v2 * (scale : Int) → v1 ≤ v2 := by
  intro h
  exact Int.le_of_mul_le_mul_right h (by omega)

/-- Multiplication by a common positive natural scale is injective on integers. -/
theorem exact_rat_div_sound (v1 v2 : Int) (scale : Nat) (hScale : scale > 0) :
    v1 * (scale : Int) = v2 * (scale : Int) ↔ v1 = v2 := by
  have hne : (scale : Int) ≠ 0 := by omega
  constructor
  · intro h
    exact (Int.mul_eq_mul_right_iff hne).mp h
  · intro h
    rw [h]

/-- Ordered integer objective numerators with a shared positive scale. -/
structure LPSolution where
  primalObj : Int
  dualObj : Int
  scale : Nat
  scale_pos : scale > 0
  feasibility_bound : primalObj ≤ dualObj
  deriving Repr

def lpDualityGap (sol : LPSolution) : Int :=
  sol.dualObj - sol.primalObj

/-- The supplied objective bound makes the integer gap nonnegative. -/
theorem lp_weak_duality_gap_nonnegative (sol : LPSolution) :
    lpDualityGap sol ≥ 0 := by
  unfold lpDualityGap
  have h := sol.feasibility_bound
  omega

/-- A zero gap implies that the two recorded objectives coincide. -/
theorem lp_zero_duality_gap_optimality (sol : LPSolution) (hGap : lpDualityGap sol = 0) :
    sol.primalObj = sol.dualObj := by
  unfold lpDualityGap at hGap
  omega

/-- A positive additive defect makes the recorded gap strictly positive. -/
theorem lp_defect_forces_positive_gap (sol : LPSolution) (defect : Nat) (hDefect : defect > 0)
    (hPerturb : sol.dualObj = sol.primalObj + defect) :
    lpDualityGap sol > 0 := by
  unfold lpDualityGap
  rw [hPerturb]
  omega

#print axioms rat_scale_monotonic
#print axioms rat_unscale_monotonic
#print axioms exact_rat_div_sound
#print axioms lp_weak_duality_gap_nonnegative
#print axioms lp_zero_duality_gap_optimality
#print axioms lp_defect_forces_positive_gap

end MSSN.Level18

namespace Aleph.CyclePeriod

open ProjectionObstruction.DualWitness

/-- Negating the minimization objectives gives the upper-bound convention of LPSolution. -/
def objectiveComparison {m k : Nat} {sys : DiscreteLinearSystem m k}
    (c : DualWitnessCertificateCore sys) (g : Fin k → Int) : MSSN.Level18.LPSolution where
  primalObj := -sys.primalObjective g
  dualObj := -sys.dualObjective c.witnessY
  scale := 1
  scale_pos := by decide
  feasibility_bound := Int.neg_le_neg (c.weak_duality g)

theorem gap_at_certified_gauge {m k : Nat} {sys : DiscreteLinearSystem m k}
    (c : DualWitnessCertificateCore sys) :
    MSSN.Level18.lpDualityGap (objectiveComparison c c.gammaStar) = 0 := by
  simp [MSSN.Level18.lpDualityGap, objectiveComparison, c.zero_gap]

theorem triangle_uses_cycle_d0 (g : C0) : triangleSystem.applyM g = d0 g := by
  funext i
  match i with
  | ⟨0, _⟩ => rfl
  | ⟨1, _⟩ => rfl
  | ⟨2, _⟩ => rfl

/-- Two gauges with the same fixed root attain the lower bound and leave different residuals. -/
theorem triangle_tied_minima :
    let p := triangleCertificate.gammaStar
    let q := threeValues 0 1 1
    p 0 = q 0 ∧ triangleSystem.primalObjective p = 1 ∧ triangleSystem.primalObjective q = 1 ∧
    (∀ g, 1 ≤ triangleSystem.primalObjective g) ∧
    Obstruction.O triangleSystem.primalObjective (fun g => triangleSystem.residual g 0) p q := by
  exact ⟨rfl, by decide, by decide, triangle_certificate_optimal, by decide⟩

#print axioms gap_at_certified_gauge
#print axioms triangle_tied_minima

end Aleph.CyclePeriod
