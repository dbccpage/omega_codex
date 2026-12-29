import Aleph.«0.4.0.0.0.CyclePeriod»
import Aleph.«0.4.1.3.0.CoordinateWiseGauge»
import Aleph.«0.4.1.6.0.SignedCoordinateGauge»
import Aleph.«0.4.1.8.0.AlternatingRing»
import Aleph.«0.4.1.9.0.QuotientDistance»
import Aleph.«0.4.1.11.0.MaximalGaugeEndpoint»
import Aleph.«0.4.1.11.1.GaugeIndependenceWitnesses»
import Aleph.«0.4.1.12.0.TriangleSeparation»
import Aleph.«0.4.1.12.2.CycleQuotient»
import Aleph.«0.4.1.12.5.AnchoredCycle»
import Aleph.«0.4.2.4.0.LipschitzDefect»
import Aleph.«0.4.2.7.0.SpectralSchatten»
import Aleph.«0.4.2.8.0.ShortTimeFactors»
import Aleph.«0.4.2.9.0.JordanQuaternion»
import ProjectionObstruction.Curvature.SU2Curvature
import ProjectionObstruction.Factorization.ShortTimeJets
import ProjectionObstruction.GaugeRigidity.DiscreteCoordinateL1
import ProjectionObstruction.OperatorNorm.SchattenOrthogonal

/-!
# Bridge from the Init Aleph cores to the Math projection library

Aleph stays Init-only. This module lives under `fm/lean/Math/` and imports both
sides. It checks that the shared integer witnesses agree.

The real-coordinate Theorem 1, with `Fin k → ℝ` and `Rat`-free absolute values,
is already `PaperGS003.coord_real_l1_weighted_sum` in
`Imported.CoordinateWiseAdditivity.Gs003CoordinateL1`. That file imports
Mathlib, so this Init bridge does not import it. The Aleph integer and `Rat`
gauges are the Init reading of the same decomposition.

`ProjectionObstruction.Factorization.ShortTimeJets` already has the integer
matrix jets, Kronecker (tensor) norm multiplicativity, the reverse triangle,
and the concrete commutator-degree bounds. `SU2Curvature` has the quaternion
plaquette defect. `SchattenOrthogonal` has the singular-value 1-norm.
`DiscreteCoordinateL1` has the natural-number counterexamples.

Papers 030 and 040 add the maximal-symmetry endpoint, the independence
witnesses, the squared triangle costs, and the anchored circulation.
`Reasoning.FiniteGaugeIdentities.gs001_maximal_symmetry_direction_independence_and_gauge_proportionality`
is the same direction comparison, recovered from `Aleph.MaximalGaugeEndpoint`.
The real Hahn–Banach step is `ProjectionObstruction.GaugeClassificationMathlib`.

AuthorityEffect: None.
-/

namespace ProjectionObstruction.AlephBridge

open Aleph.SignedCoordinateGauge
open Aleph.AlternatingRing
open Aleph.QuotientDistance
open Aleph.ShortTimeFactors
open Aleph.JordanQuaternion
open Aleph.SpectralSchatten

theorem l1_counterexamples_agree :
    And
      (¬ ∃ w : Nat, ∀ x y : Int, l2sq x y = w * (x.natAbs + y.natAbs))
      (¬ ∃ w : Nat, ∀ x y : Nat, x ^ 2 + y ^ 2 = w * (x + y)) :=
  And.intro l2sq_not_scalar_l1
    _root_.ProjectionObstruction.GaugeRigidity.ce1_quadratic_not_l1_scalar

theorem schatten_square_agrees :
    schatten2Sq (directSum { vals := [3] } { vals := [4] }) = 25 ∧
      ProjectionObstruction.OperatorNorm.SpectralProfile.schatten2Sq
        (ProjectionObstruction.OperatorNorm.SpectralProfile.directSum
          { vals := [3] } { vals := [4] }) = 25 := by
  decide

theorem quaternion_defect_agrees :
    (Aleph.JordanQuaternion.curvatureDefect Aleph.JordanQuaternion.commutatorLoop = 2) ∧
      (_root_.ProjectionObstruction.Curvature.Quat.curvatureDefect
        _root_.ProjectionObstruction.Curvature.Quat.commutatorLoop = 2) :=
  And.intro commutator_defect
    _root_.ProjectionObstruction.Curvature.Quat.non_abelian_curvature_defect

theorem short_time_constants_agree :
    And (24 + 8 + 2 * 4 + 8 = 48)
      (And (_root_.ProjectionObstruction.Factorization.remainderFactor 1 = 24) (48 / 2 = 24)) :=
  And.intro product_rule_sum_eq_48
    (And.intro _root_.ProjectionObstruction.Factorization.first_remainder half_curvature)

theorem quotient_distance_is_two : phi = 2 :=
  phi_eq_two

theorem ring_prefactors :
    prefactorNum 4 = 1 ∧ prefactorDen 4 = 8 ∧
      prefactorNum 6 = -1 ∧ prefactorDen 6 = 32 := by
  decide

/-- The product-retraction constant in the Init transfer: `1 + 2 = 3`. -/
theorem product_retraction_constant (ε : Nat) : (1 + 2) * ε = 3 * ε := by
  omega

theorem transfer_uses_constant_three {E : Type} (D : Aleph.LipschitzDefect.Dist E)
    (P : E → E) (ρ σ : E)
    (hLip : D.dist (P ρ) (P σ) ≤ 2 * D.dist ρ σ) :
    Aleph.LipschitzDefect.defect D P σ ≤
      Aleph.LipschitzDefect.defect D P ρ + 3 * D.dist ρ σ :=
  Aleph.LipschitzDefect.transfer_K_three D P ρ σ hLip

theorem two_edge_uniform_agrees (w x y : Nat) :
    w * x + w * y = w * (x + y) :=
  Aleph.CoordinateWiseGauge.uniform_two w x y

theorem weighted_witness_agrees :
    (¬ ∃ w : Nat, ∀ x y : Nat, x + 2 * y = w * (x + y)) :=
  Aleph.GaugeIndependenceWitnesses.weighted_not_one_scalar

theorem triangle_costs :
    Aleph.TriangleSeparation.coordinateSeparableTriangleCost = 2 ∧
      Aleph.TriangleSeparation.euclideanTriangleSquaredCost = 2 ∧
      Aleph.TriangleSeparation.coordinateSeparableTriangleCost ^ 2 ≠
        Aleph.TriangleSeparation.euclideanTriangleSquaredCost :=
  And.intro Aleph.TriangleSeparation.coordinate_separable_triangle_cost
    (And.intro Aleph.TriangleSeparation.euclidean_triangle_squared_cost
      Aleph.TriangleSeparation.normalized_triangle_observer_separation)

theorem period_eq_circulation (g : Fin 3 → Int) :
    Aleph.CyclePeriod.period g = Aleph.CycleQuotient.finSum g := by
  have h0 : (⟨0, by decide⟩ : Fin 3) = 0 := by
    apply Fin.ext
    rfl
  have h1 : (⟨1, by decide⟩ : Fin 3) = 1 := by
    apply Fin.ext
    rfl
  have h2 : (⟨2, by decide⟩ : Fin 3) = 2 := by
    apply Fin.ext
    rfl
  have h3 : Aleph.CycleQuotient.finSum g =
      g 0 + (g 1 + (g 2 + Aleph.CycleQuotient.finSum (fun _ : Fin 0 => (0 : Int)))) := by
    rfl
  rw [Aleph.CyclePeriod.period, h0, h1, h2, h3, Aleph.CycleQuotient.finSum]
  omega

theorem three_edge_exact_iff_anchored (g : Fin 3 → Int) :
    Aleph.CyclePeriod.IsExact g ↔
      ∃ tail : Fin 2 → Int, g = Aleph.AnchoredCycle.anchored tail := by
  rw [Aleph.CyclePeriod.exact_iff_period_zero, period_eq_circulation]
  exact Aleph.AnchoredCycle.zero_circulation_iff_anchored g

theorem gs001_direction_from_aleph
    {V Endo : Type}
    (norm j : V → Nat)
    (apply : Endo → V → V)
    (opNorm : Endo → Nat)
    (h_compat : ∀ (T : Endo) (x : V), j (apply T x) ≤ opNorm T * j x)
    (h_norming : ∀ u v : V, norm u = 1 → norm v = 1 →
      ∃ T : Endo, opNorm T ≤ 1 ∧ apply T u = v) :
    ∀ u v : V, norm u = 1 → norm v = 1 → j u = j v :=
  Aleph.MaximalGaugeEndpoint.direction_independence norm j apply opNorm h_compat h_norming

#print axioms l1_counterexamples_agree
#print axioms schatten_square_agrees
#print axioms quaternion_defect_agrees
#print axioms short_time_constants_agree
#print axioms transfer_uses_constant_three
#print axioms period_eq_circulation
#print axioms three_edge_exact_iff_anchored
#print axioms gs001_direction_from_aleph

end ProjectionObstruction.AlephBridge
