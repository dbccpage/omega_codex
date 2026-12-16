/-
Bridge-external relocation into AlephExternal (AuthorityEffect: None; not pushed).
Origin: fm/lean/Sciences/Physics/Relativity/GaugeCosmologyWorldlineObstructions.lean at dbccpage/omega_codex pin abc966fa44fc3cbb13e1eb610407f4512f3e7779.
Statements preserved verbatim; Mathlib imports kept (this module is
Mathlib-bound and must NOT enter the Aleph aggregate). No forwarding
shim at the Sciences original (no-shims rule): deletion ledgered in
MIGRATION_LEDGER.md. Build fence: fm/lean lakefile has no Mathlib
require and AlephExternal is unrooted there; rooting proposal in
MIGRATION_LEDGER.md (additive lean_lib in the AlephMathlibBridge package).
-/
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.LinearAlgebra.Projectivization.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic

/-!
Obstructions to the cosmology/worldline inferences on PDF pp. 166-175.
The Hopf example uses unit vectors in complex Euclidean dimension five and
Mathlib's projective quotient. Connection tests use the displayed local
coordinates, not a complete global differential-form construction. Metric
positivity is the actual inner-product pullback obstruction. The numerical
curvature check uses the stated H0=70 and the exact IAU parsec convention;
neither its cosmological interpretation nor its empirical input is derived.
-/
noncomputable section
open scoped Matrix LinearAlgebra.Projectivization
namespace GaugeCosmologyWorldlineObstructions

def scaleFactor (a₀ H t ω θ : ℝ) : ℝ := a₀ * Real.exp (H * t) * Real.cos (ω * θ)

theorem scaleFactor_has_zero (a₀ H t : ℝ) :
    scaleFactor a₀ H t 1 (Real.pi / 2) = 0 := by
  simp [scaleFactor]

theorem scaleFactor_changes_under_fiber_phase (a₀ H t : ℝ) (ha : a₀ ≠ 0) :
    scaleFactor a₀ H t 1 0 ≠ scaleFactor a₀ H t 1 (Real.pi / 2) := by
  simp [scaleFactor, ha, Real.exp_ne_zero]

theorem cosine_descent_requires_integer (ω : ℝ)
    (h : ∃ f : Circle → ℝ, ∀ θ, f (Circle.exp θ) = Real.cos (ω * θ)) :
    ∃ n : ℤ, ω = n := by
  obtain ⟨f, hf⟩ := h
  have h0 := hf 0
  have hp := hf (2 * Real.pi)
  have h0' : f 1 = 1 := by simpa using h0
  have hp' : f 1 = Real.cos (ω * (2 * Real.pi)) := by simpa using hp
  have hc : Real.cos (ω * (2 * Real.pi)) = 1 := hp'.symm.trans h0'
  obtain ⟨n, hn⟩ := (Real.cos_eq_one_iff _).mp hc
  exact ⟨n, mul_right_cancel₀ (by positivity : (2 : ℝ) * Real.pi ≠ 0) hn.symm⟩

def spatialMetric (a θ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.diagonal ![a ^ 2, a ^ 2 * Real.sin θ ^ 2, a ^ 2 * Real.cos θ ^ 2]

theorem spatialMetric_determinant (a θ : ℝ) :
    (spatialMetric a θ).det = a ^ 6 * Real.sin θ ^ 2 * Real.cos θ ^ 2 := by
  simp [spatialMetric, Matrix.det_diagonal, Fin.prod_univ_succ]
  ring

theorem scale_zero_degenerates_metric (a₀ H t θ : ℝ) :
    (spatialMetric (scaleFactor a₀ H t 1 (Real.pi / 2)) θ).det = 0 := by
  rw [scaleFactor_has_zero, spatialMetric_determinant]
  simp

def printedConnection (θ : ℝ) (v : Fin 3 → ℝ) : ℝ :=
  Real.cos θ ^ 2 * v 1

def hopfConnection (θ : ℝ) (v : Fin 3 → ℝ) : ℝ :=
  Real.sin θ ^ 2 * v 1 + Real.cos θ ^ 2 * v 2

def verticalGenerator : Fin 3 → ℝ := ![0, 1, 1]

theorem hopfConnection_reproduces_generator (θ : ℝ) :
    hopfConnection θ verticalGenerator = 1 := by
  simp [hopfConnection, verticalGenerator]

theorem printedConnection_fails_generator :
    printedConnection (Real.pi / 3) verticalGenerator = (1 : ℝ) / 4 := by
  norm_num [printedConnection, verticalGenerator, Real.cos_pi_div_three]

def printedCurvature (θ : ℝ) (v w : Fin 3 → ℝ) : ℝ :=
  -Real.sin (2 * θ) * (v 0 * w 1 - v 1 * w 0)

theorem printedCurvature_not_horizontal :
    printedCurvature (Real.pi / 4) verticalGenerator ![1, 0, 0] = 1 := by
  norm_num [printedCurvature, verticalGenerator,
    show 2 * (Real.pi / 4) = Real.pi / 2 by ring]

theorem euclidean_pullback_nonnegative
    (L : (Fin 4 → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin 10)) (v : Fin 4 → ℝ) :
    0 ≤ inner ℝ (L v) (L v) := by
  simpa only [real_inner_self_eq_norm_sq] using sq_nonneg ‖L v‖

theorem euclidean_pullback_cannot_be_lorentzian
    (L : (Fin 4 → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin 10)) :
    ¬ (∀ v : Fin 4 → ℝ,
      inner ℝ (L v) (L v) = -(v 0) ^ 2 + (v 1) ^ 2 + (v 2) ^ 2 + (v 3) ^ 2) := by
  intro h
  have hp := sq_nonneg ‖L ![1, 0, 0, 0]‖
  have he := h ![1, 0, 0, 0]
  norm_num at he
  linarith

theorem compact_real_map_not_surjective {X : Type*} [TopologicalSpace X] [CompactSpace X]
    (f : X → ℝ) (hf : Continuous f) : ¬ Function.Surjective f := by
  intro hs
  obtain ⟨x, _⟩ := hs 0
  obtain ⟨m, _, hm⟩ := isCompact_univ.exists_isMaxOn ⟨x, Set.mem_univ x⟩ hf.continuousOn
  obtain ⟨y, hy⟩ := hs (f m + 1)
  have hle := hm (Set.mem_univ y)
  change f y ≤ f m at hle
  rw [hy] at hle
  linarith

abbrev Ambient := EuclideanSpace ℂ (Fin 5)

def baseVector : Ambient := PiLp.single 2 0 1
def fiberOrbit (θ : ℝ) : Ambient := (Circle.exp θ : ℂ) • baseVector

theorem baseVector_norm : ‖baseVector‖ = 1 := by simp [baseVector]

theorem fiberOrbit_norm (θ : ℝ) : ‖fiberOrbit θ‖ = 1 := by
  simp [fiberOrbit, norm_smul, baseVector_norm]

theorem baseVector_ne_zero : baseVector ≠ 0 := by
  intro h
  have hn := baseVector_norm
  rw [h, norm_zero] at hn
  norm_num at hn

theorem fiberOrbit_ne_zero (θ : ℝ) : fiberOrbit θ ≠ 0 := by
  intro h
  have hn := fiberOrbit_norm θ
  rw [h, norm_zero] at hn
  norm_num at hn

def sphereOrbit (θ : ℝ) : Metric.sphere (0 : Ambient) 1 :=
  ⟨fiberOrbit θ, by simpa [Metric.mem_sphere, dist_zero_right] using fiberOrbit_norm θ⟩

theorem fiberOrbit_continuous : Continuous fiberOrbit := by
  unfold fiberOrbit
  fun_prop

theorem fiberOrbit_closes : fiberOrbit (2 * Real.pi) = fiberOrbit 0 := by
  simp [fiberOrbit]

theorem fiberOrbit_nonconstant : fiberOrbit Real.pi ≠ fiberOrbit 0 := by
  intro h
  have he : (Circle.exp Real.pi : ℂ) • baseVector = (1 : ℂ) • baseVector := by
    simpa [fiberOrbit] using h
  have hc : (Circle.exp Real.pi : ℂ) = 1 := (smul_left_injective ℂ baseVector_ne_zero) he
  exact Circle.exp_pi_ne_one (Subtype.ext hc)

theorem fiberOrbit_projective_constant (θ : ℝ) :
    Projectivization.mk ℂ (fiberOrbit θ) (fiberOrbit_ne_zero θ) =
      Projectivization.mk ℂ baseVector baseVector_ne_zero := by
  apply (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).mpr
  exact ⟨(Circle.exp θ : ℂ), rfl⟩

theorem no_strictly_increasing_clock_on_closed_orbit (clock : Ambient → ℝ) :
    ¬ StrictMono (fun θ => clock (fiberOrbit θ)) := by
  intro h
  have ht := h (show (0 : ℝ) < 2 * Real.pi by positivity)
  change clock (fiberOrbit 0) < clock (fiberOrbit (2 * Real.pi)) at ht
  rw [fiberOrbit_closes] at ht
  exact (lt_irrefl _ ht)

def parsecMetres : ℝ := 648000 / Real.pi * 149597870700
def hubble70 : ℝ := 70000 / (10 ^ 6 * parsecMetres)
def curvatureRatio (r : ℝ) : ℝ := (299792458 / (r * hubble70)) ^ 2
def radiusCoefficient : ℝ :=
  (299792458 * 648000 * 149597870700 : ℝ) / (10 ^ 20 * 70000)

theorem curvature_at_stated_radius :
    curvatureRatio (10 ^ 26) = (radiusCoefficient / Real.pi) ^ 2 := by
  unfold curvatureRatio hubble70 parsecMetres radiusCoefficient
  field_simp

theorem curvature_at_stated_radius_bounds :
    (174 : ℝ) / 100 < curvatureRatio (10 ^ 26) ∧
      curvatureRatio (10 ^ 26) < (175 : ℝ) / 100 := by
  rw [curvature_at_stated_radius, div_pow]
  have hp : 0 < Real.pi ^ 2 := sq_pos_of_pos Real.pi_pos
  constructor
  · apply (lt_div_iff₀ hp).mpr
    have hb := Real.pi_lt_d6
    have hb2 : Real.pi ^ 2 < (3.141593 : ℝ) ^ 2 :=
      pow_lt_pow_left₀ hb Real.pi_pos.le (by norm_num)
    norm_num [radiusCoefficient] at *
    nlinarith
  · apply (div_lt_iff₀ hp).mpr
    have hb := Real.pi_gt_d6
    have hb2 : (3.141592 : ℝ) ^ 2 < Real.pi ^ 2 :=
      pow_lt_pow_left₀ hb (by norm_num) (by norm_num)
    norm_num [radiusCoefficient] at *
    nlinarith

theorem radius_lower_bound_does_not_imply_flatness :
    ¬ (∀ r : ℝ, 10 ^ 26 ≤ r → curvatureRatio r < (5 : ℝ) / 1000) := by
  intro h
  have hf := h (10 ^ 26) le_rfl
  have hb := curvature_at_stated_radius_bounds.1
  linarith

def lorentzSign : Fin 4 → ℝ := ![-1, 1, 1, 1]
def electricField (E : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  ![![0, E, 0, 0], ![-E, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0]]
def maxwellStress (E : ℝ) (μ ν : Fin 4) : ℝ :=
  (∑ ρ, lorentzSign ρ * electricField E μ ρ * electricField E ν ρ) -
    (1 / 4) * (if μ = ν then lorentzSign μ else 0) *
      ∑ α, ∑ β, lorentzSign α * lorentzSign β * electricField E α β ^ 2

theorem electric_maxwell_stress (E : ℝ) :
    maxwellStress E = Matrix.diagonal ![E ^ 2 / 2, -E ^ 2 / 2, E ^ 2 / 2, E ^ 2 / 2] := by
  ext μ ν
  fin_cases μ <;> fin_cases ν <;>
    simp [maxwellStress, lorentzSign, electricField, Fin.sum_univ_succ, Matrix.diagonal] <;>
    ring

theorem electric_stress_not_isotropic :
    maxwellStress 1 1 1 ≠ maxwellStress 1 2 2 := by
  rw [electric_maxwell_stress]
  norm_num [Matrix.diagonal]

theorem maxwell_stress_trace_zero (E : ℝ) :
    ∑ μ, lorentzSign μ * maxwellStress E μ μ = 0 := by
  rw [electric_maxwell_stress]
  simp [lorentzSign, Matrix.diagonal, Fin.sum_univ_succ]
  ring

theorem radiation_acceleration_negative (κ ρ a : ℝ)
    (hκ : 0 < κ) (hρ : 0 < ρ) (ha : 0 < a) :
    -κ * (ρ + 3 * (ρ / 3)) * a < 0 := by
  have hr : 0 < ρ + 3 * (ρ / 3) := by positivity
  exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (neg_neg_of_pos hκ) hr) ha

end GaugeCosmologyWorldlineObstructions

#print axioms GaugeCosmologyWorldlineObstructions.scaleFactor_has_zero
#print axioms GaugeCosmologyWorldlineObstructions.scaleFactor_changes_under_fiber_phase
#print axioms GaugeCosmologyWorldlineObstructions.cosine_descent_requires_integer
#print axioms GaugeCosmologyWorldlineObstructions.spatialMetric_determinant
#print axioms GaugeCosmologyWorldlineObstructions.scale_zero_degenerates_metric
#print axioms GaugeCosmologyWorldlineObstructions.hopfConnection_reproduces_generator
#print axioms GaugeCosmologyWorldlineObstructions.printedConnection_fails_generator
#print axioms GaugeCosmologyWorldlineObstructions.printedCurvature_not_horizontal
#print axioms GaugeCosmologyWorldlineObstructions.euclidean_pullback_nonnegative
#print axioms GaugeCosmologyWorldlineObstructions.euclidean_pullback_cannot_be_lorentzian
#print axioms GaugeCosmologyWorldlineObstructions.compact_real_map_not_surjective
#print axioms GaugeCosmologyWorldlineObstructions.baseVector_norm
#print axioms GaugeCosmologyWorldlineObstructions.fiberOrbit_norm
#print axioms GaugeCosmologyWorldlineObstructions.baseVector_ne_zero
#print axioms GaugeCosmologyWorldlineObstructions.fiberOrbit_ne_zero
#print axioms GaugeCosmologyWorldlineObstructions.fiberOrbit_continuous
#print axioms GaugeCosmologyWorldlineObstructions.fiberOrbit_closes
#print axioms GaugeCosmologyWorldlineObstructions.fiberOrbit_nonconstant
#print axioms GaugeCosmologyWorldlineObstructions.fiberOrbit_projective_constant
#print axioms GaugeCosmologyWorldlineObstructions.no_strictly_increasing_clock_on_closed_orbit
#print axioms GaugeCosmologyWorldlineObstructions.curvature_at_stated_radius
#print axioms GaugeCosmologyWorldlineObstructions.curvature_at_stated_radius_bounds
#print axioms GaugeCosmologyWorldlineObstructions.radius_lower_bound_does_not_imply_flatness
#print axioms GaugeCosmologyWorldlineObstructions.electric_maxwell_stress
#print axioms GaugeCosmologyWorldlineObstructions.electric_stress_not_isotropic
#print axioms GaugeCosmologyWorldlineObstructions.maxwell_stress_trace_zero
#print axioms GaugeCosmologyWorldlineObstructions.radiation_acceleration_negative

