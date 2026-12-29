import Mathlib.Algebra.Lie.TraceForm
import Mathlib.Algebra.Lie.Matrix
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# AlephExternal.Sciences.Physics.Quantum.Gauge.GaugeActionFoundationChecks

Moved verbatim from `fm/lean/Sciences/Physics/Quantum/Gauge/GaugeActionFoundationChecks.lean` (pin `abc966fa`) when the
`fm/lean/Sciences` folder was eliminated (no shims). Route: aleph-external-substantive-mathlib.
AuthorityEffect: None. Original sha256: 609ef95bfc58bae2a1db402dc79e8767db45fbc52f1e51b9c53d7edd618f11e5
-/

/-!
Bounded algebraic checks for the action/connection review, PDF pp.56-65.
Uses Mathlib's Lie algebras, Killing form, invariant bilinear forms, linear
maps, matrices and derivatives. Smooth principal connections, form degree,
Hodge star, integration, quantum fields and the physical interpretation are
not constructed here. The neutral-current comparison fixes the manuscript's
lepton convention and compares vector/axial coefficients; it is not a
formalization of the full Standard Model.
-/

noncomputable section
namespace GaugeActionFoundationChecks

attribute [local instance] LieRing.ofAssociativeRing

theorem abelian_killing_zero {R L : Type*} [CommRing R] [LieRing L]
    [LieAlgebra R L] [IsLieAbelian L] : killingForm R L = 0 :=
  LieModule.traceForm_eq_zero_of_isTrivial R L L

local instance : IsLieAbelian ℝ where
  trivial x y := by simp [Ring.lie_def, mul_comm]

def centralPairing (a : ℝ) : LinearMap.BilinForm ℝ ℝ :=
  a • LinearMap.mul ℝ ℝ

theorem central_pairing_invariant (a : ℝ) :
    (centralPairing a).lieInvariant ℝ := by
  intro x y z
  simp [trivial_lie_zero]

theorem central_pairing_positive (a : ℝ) (ha : 0 < a) (x : ℝ) (hx : x ≠ 0) :
    0 < centralPairing a x x := by
  change 0 < a * (x * x)
  exact mul_pos ha (mul_self_pos.mpr hx)

theorem central_pairing_not_killing_multiple :
    ¬∃ c : ℝ, centralPairing 1 = c • killingForm ℝ ℝ := by
  rintro ⟨c, hc⟩
  have h := LinearMap.congr_fun (LinearMap.congr_fun hc 1) 1
  norm_num [centralPairing, abelian_killing_zero] at h

/-- The spanning hypothesis is explicit: applying this to a semisimple
sector still requires its bracket-spanning theorem. -/
theorem invariant_linear_form_zero_of_bracket_span
    {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
    (ell : L →ₗ[R] R) (hinv : ∀ x y : L, ell ⁅x, y⁆ = 0)
    (hspan : Submodule.span R {z : L | ∃ x y : L, ⁅x, y⁆ = z} = ⊤) :
    ell = 0 := by
  have hle : Submodule.span R {z : L | ∃ x y : L, ⁅x, y⁆ = z} ≤ ell.ker := by
    apply Submodule.span_le.mpr
    rintro z ⟨x, y, rfl⟩
    exact hinv x y
  rw [hspan] at hle
  ext z
  exact hle (Submodule.mem_top : z ∈ (⊤ : Submodule R L))

theorem matrix_commutator_trace_zero {n : Type*} [Fintype n]
    (A B : Matrix n n ℝ) : Matrix.trace ⁅A, B⁆ = 0 := by
  rw [Ring.lie_def, Matrix.trace_sub, Matrix.trace_mul_comm, sub_self]

/-- A symmetric derivative table has zero Abelian curvature, although the
displayed derivative-squared kinetic density need not vanish. A global
pure-gauge realization and its integral are stated in the written review. -/
theorem derivative_square_not_maxwell :
    let D : Matrix (Fin 2) (Fin 2) ℝ := 1
    D - D.transpose = 0 ∧ Matrix.trace (D.transpose * D) = 2 := by
  simp [Matrix.trace]

/-- Vector and axial coefficients relative to the identity and gamma_5. -/
def neutralCoefficients (t3 q s : ℝ) : ℝ × ℝ :=
  (2 * t3 - 4 * q * s, 2 * t3)

theorem neutral_lepton_convention (s : ℝ) :
    neutralCoefficients (1 / 2) 0 s = (1, 1) ∧
    neutralCoefficients (-1 / 2) (-1) s = (4 * s - 1, -1) := by
  constructor <;> apply Prod.ext <;> dsimp [neutralCoefficients] <;> ring

theorem neutral_quark_coefficients (s : ℝ) :
    neutralCoefficients (1 / 2) (2 / 3) s = (1 - 8 / 3 * s, 1) ∧
    neutralCoefficients (-1 / 2) (-1 / 3) s = (-1 + 4 / 3 * s, -1) := by
  constructor <;> apply Prod.ext <;> dsimp [neutralCoefficients] <;> ring

theorem printed_down_current_ne (s : ℝ) :
    ((-2 / 3 * s + 1, 1) : ℝ × ℝ) ≠
      neutralCoefficients (-1 / 2) (-1 / 3) s := by
  intro h
  have ha := congrArg Prod.snd h
  norm_num [neutralCoefficients] at ha

/-- A common nonzero axial sign/normalization cannot turn equal printed
axial coefficients into the opposite coefficients of a weak doublet. -/
theorem common_axial_convention_cannot_repair (a : ℝ) (ha : a ≠ 0) :
    (a * 1, a * 1) ≠ (a * 1, a * (-1)) := by
  intro h
  have h2 := congrArg Prod.snd h
  simp only [mul_one, mul_neg_one] at h2
  exact ha (by linarith)

/-- Coefficient in the explicitly written trivial-circle-bundle example
alpha = dtheta + sin(x) dy. The differential-form interpretation is a
written bridge, not a principal-bundle theorem here. -/
theorem trivial_bundle_curvature_coefficient :
    HasDerivAt Real.sin 1 0 := by simpa using Real.hasDerivAt_sin 0

end GaugeActionFoundationChecks

#print axioms GaugeActionFoundationChecks.abelian_killing_zero
#print axioms GaugeActionFoundationChecks.central_pairing_invariant
#print axioms GaugeActionFoundationChecks.central_pairing_positive
#print axioms GaugeActionFoundationChecks.central_pairing_not_killing_multiple
#print axioms GaugeActionFoundationChecks.invariant_linear_form_zero_of_bracket_span
#print axioms GaugeActionFoundationChecks.matrix_commutator_trace_zero
#print axioms GaugeActionFoundationChecks.derivative_square_not_maxwell
#print axioms GaugeActionFoundationChecks.neutral_lepton_convention
#print axioms GaugeActionFoundationChecks.neutral_quark_coefficients
#print axioms GaugeActionFoundationChecks.printed_down_current_ne
#print axioms GaugeActionFoundationChecks.common_axial_convention_cannot_repair
#print axioms GaugeActionFoundationChecks.trivial_bundle_curvature_coefficient

