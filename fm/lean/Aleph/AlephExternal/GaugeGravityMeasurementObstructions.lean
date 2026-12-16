/-
Bridge-external relocation into AlephExternal (AuthorityEffect: None; not pushed).
Origin: fm/lean/Sciences/Physics/Relativity/GaugeGravityMeasurementObstructions.lean at dbccpage/omega_codex pin abc966fa44fc3cbb13e1eb610407f4512f3e7779.
Statements preserved verbatim; Mathlib imports kept (this module is
Mathlib-bound and must NOT enter the Aleph aggregate). No forwarding
shim at the Sciences original (no-shims rule): deletion ledgered in
MIGRATION_LEDGER.md. Build fence: fm/lean lakefile has no Mathlib
require and AlephExternal is unrooted there; rooting proposal in
MIGRATION_LEDGER.md (additive lean_lib in the AlephMathlibBridge package).
-/
import Mathlib.LinearAlgebra.Projectivization.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.Circle
import Mathlib.Tactic

/-!
Exact obstructions to inferences on manuscript pp. 156-165.

The projective counterexample uses Mathlib's actual CP4 and RP4 quotients:
the same complex ray has representatives whose real parts give different
real rays. It refutes descent by taking real parts, not every possible map
between these quotients. The Planck identities are conditional algebra in
real constants, not a derivation of gravity or a system of physical units.
The 16-sector witness demonstrates that invariance under one involution
does not force all components equal; no unspecified geometric action is
identified with this example. The boost is the actual 1+1 linear formula,
with its normalization and causal hypotheses explicit.
-/
noncomputable section
open scoped Matrix LinearAlgebra.Projectivization
namespace GaugeGravityMeasurementObstructions

theorem planck_square_from_printed_G (C h c v : ℝ) (hc : c ≠ 0) (hv : v ≠ 0) :
    h * (C * h * c / v ^ 2) / c ^ 3 = C * h ^ 2 / (c ^ 2 * v ^ 2) := by
  field_simp

theorem printed_planck_square_has_extra_c (C h c v : ℝ) (hc : c ≠ 0)
    (hv : v ≠ 0) :
    C * h ^ 2 / (c * v ^ 2) = c * (C * h ^ 2 / (c ^ 2 * v ^ 2)) := by
  field_simp

theorem printed_planck_compatibility_forces_c_one (C h c v : ℝ)
    (hC : C ≠ 0) (hh : h ≠ 0) (hc : c ≠ 0) (hv : v ≠ 0)
    (heq : C * h ^ 2 / (c * v ^ 2) = h * (C * h * c / v ^ 2) / c ^ 3) :
    c = 1 := by
  rw [planck_square_from_printed_G C h c v hc hv,
    printed_planck_square_has_extra_c C h c v hc hv] at heq
  have hn : C * h ^ 2 / (c ^ 2 * v ^ 2) ≠ 0 := by positivity
  exact (mul_right_cancel₀ hn (heq.trans (one_mul _).symm))

theorem energy_to_mass_restores_c_five (C h c E : ℝ) (hc : c ≠ 0) (hE : E ≠ 0) :
    C * h * c / (E / c ^ 2) ^ 2 = C * h * c ^ 5 / E ^ 2 := by
  field_simp

theorem diagonal_sixteen_determinant (a : ℝ) :
    Matrix.det (Matrix.diagonal (fun _ : Fin 16 => a)) = a ^ 16 := by
  simp [Matrix.det_diagonal]

theorem diagonal_sixteen_trace (a : ℝ) :
    Matrix.trace (Matrix.diagonal (fun _ : Fin 16 => a)) = 16 * a := by
  simp [Matrix.trace]

theorem equal_couplings_do_not_identify_sum_and_product :
    (16 : ℝ) * (1 / 2) ≠ (1 / 2 : ℝ) ^ 16 := by norm_num

def pairSwap (p : Fin 8 × Fin 2) : Fin 8 × Fin 2 := (p.1, 1 - p.2)
def sectorWeight (p : Fin 8 × Fin 2) : ℝ := if p.1 = 0 then 1 else 0

theorem pairSwap_involution : Function.Involutive pairSwap := by
  intro p
  rcases p with ⟨i, j⟩
  fin_cases j <;> norm_num [pairSwap]

theorem invariant_sixteen_weights_not_constant :
    (∀ p, sectorWeight (pairSwap p) = sectorWeight p) ∧
      sectorWeight (0, 0) ≠ sectorWeight (1, 0) := by
  constructor
  · intro p; rfl
  · norm_num [sectorWeight]

theorem simultaneous_sign_change_preserves_bilinear
    {V W X : Type*} [AddCommGroup V] [AddCommGroup W] [AddCommGroup X]
    [Module ℝ V] [Module ℝ W] [Module ℝ X]
    (B : V →ₗ[ℝ] W →ₗ[ℝ] X) (v : V) (w : W) : B (-v) (-w) = B v w := by
  simp

def complexRepresentative : Fin 5 → ℂ := ![1, Complex.I, 0, 0, 0]
def rotatedRepresentative : Fin 5 → ℂ := Complex.I • complexRepresentative
def realPart (z : Fin 5 → ℂ) : Fin 5 → ℝ := fun j => (z j).re

theorem complexRepresentative_ne_zero : complexRepresentative ≠ 0 := by
  intro h
  have h0 := congrFun h 0
  norm_num [complexRepresentative] at h0

theorem rotatedRepresentative_ne_zero : rotatedRepresentative ≠ 0 := by
  intro h
  have h1 := congrFun h 1
  norm_num [rotatedRepresentative, complexRepresentative] at h1

theorem first_real_part_ne_zero : realPart complexRepresentative ≠ 0 := by
  intro h
  have h0 := congrFun h 0
  norm_num [realPart, complexRepresentative] at h0

theorem second_real_part_ne_zero : realPart rotatedRepresentative ≠ 0 := by
  intro h
  have h1 := congrFun h 1
  norm_num [realPart, rotatedRepresentative, complexRepresentative] at h1

theorem same_complex_ray :
    Projectivization.mk ℂ complexRepresentative complexRepresentative_ne_zero =
      Projectivization.mk ℂ rotatedRepresentative rotatedRepresentative_ne_zero := by
  apply (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).2
  refine ⟨-Complex.I, ?_⟩
  ext j
  change -Complex.I * (Complex.I * complexRepresentative j) = complexRepresentative j
  rw [← mul_assoc]
  simp

theorem different_real_rays :
    Projectivization.mk ℝ (realPart complexRepresentative) first_real_part_ne_zero ≠
      Projectivization.mk ℝ (realPart rotatedRepresentative) second_real_part_ne_zero := by
  intro h
  obtain ⟨a, ha⟩ := (Projectivization.mk_eq_mk_iff' ℝ _ _ _ _).1 h
  have h0 := congrFun ha 0
  norm_num [realPart, complexRepresentative, rotatedRepresentative] at h0

theorem real_part_does_not_descend :
    ¬ ∃ f : ℙ ℂ (Fin 5 → ℂ) → ℙ ℝ (Fin 5 → ℝ),
      ∀ (z : Fin 5 → ℂ) (hz : z ≠ 0) (hr : realPart z ≠ 0),
        f (Projectivization.mk ℂ z hz) = Projectivization.mk ℝ (realPart z) hr := by
  rintro ⟨f, hf⟩
  apply different_real_rays
  rw [← hf complexRepresentative complexRepresentative_ne_zero first_real_part_ne_zero,
    ← hf rotatedRepresentative rotatedRepresentative_ne_zero second_real_part_ne_zero,
    same_complex_ray]

def boostTime (g v t x : ℝ) : ℝ := g * (t - v * x)
def boostPosition (g v t x : ℝ) : ℝ := g * (x - v * t)

theorem boost_preserves_minkowski_form (g v t x : ℝ)
    (hg : g ^ 2 * (1 - v ^ 2) = 1) :
    boostTime g v t x ^ 2 - boostPosition g v t x ^ 2 = t ^ 2 - x ^ 2 := by
  dsimp [boostTime, boostPosition]
  calc
    _ = (g ^ 2 * (1 - v ^ 2)) * (t ^ 2 - x ^ 2) := by ring
    _ = _ := by rw [hg, one_mul]

theorem future_causal_order_preserved (g v t x : ℝ)
    (hg : 0 < g) (hv : |v| < 1) (ht : 0 < t) (hx : |x| ≤ t) :
    0 < boostTime g v t x := by
  apply mul_pos hg
  have hvt : |v| * t < t := by nlinarith
  have hvx : |v| * |x| ≤ |v| * t := mul_le_mul_of_nonneg_left hx (abs_nonneg _)
  have hbound : v * x ≤ |v| * |x| := by simpa [abs_mul] using le_abs_self (v * x)
  linarith

theorem imaginary_time_factor_not_unit_modulus :
    ‖Complex.exp (-1 : ℂ)‖ ≠ 1 := by
  rw [Complex.norm_exp]
  norm_num only [Complex.neg_re, Complex.one_re]
  exact ne_of_lt (Real.exp_lt_one_iff.mpr (by norm_num))

/- A real-time, equal mixture of two unitary evolutions. The two classical
environment alternatives have opposite constant phase generators. This
finite model uses ordinary complex matrices and a real time parameter.
Its channel interpretation imports the usual density-matrix postulates. -/
def relativePhase (t : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.diagonal ![1, (Circle.exp t : ℂ)]

def coherentState : Matrix (Fin 2) (Fin 2) ℂ := !![1/2, 1/2; 1/2, 1/2]

def phaseMixture (t : ℝ) (ρ : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  (1/2 : ℂ) • (relativePhase t * ρ * (relativePhase t)ᴴ +
    relativePhase (-t) * ρ * (relativePhase (-t))ᴴ)

theorem relativePhase_unitary (t : ℝ) :
    relativePhase t * (relativePhase t)ᴴ = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [relativePhase, Matrix.mul_apply, Fin.sum_univ_succ,
      Complex.mul_conj]
  exact Circle.normSq_coe (Circle.exp t)

theorem relativePhase_time_add (s t : ℝ) :
    relativePhase (s + t) = relativePhase s * relativePhase t := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [relativePhase, Matrix.mul_apply, Fin.sum_univ_succ, Circle.exp_add]

theorem coherentState_trace : Matrix.trace coherentState = 1 := by
  norm_num [coherentState, Matrix.trace, Fin.sum_univ_succ]

theorem coherentState_idempotent : coherentState * coherentState = coherentState := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [coherentState, Matrix.mul_apply, Fin.sum_univ_succ]

theorem phaseMixture_zero : phaseMixture 0 coherentState = coherentState := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [phaseMixture, relativePhase, coherentState, Matrix.mul_apply, Fin.sum_univ_succ]

theorem phaseMixture_dephased :
    phaseMixture (Real.pi / 2) coherentState = (1/2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [phaseMixture, relativePhase, coherentState, Matrix.mul_apply, Fin.sum_univ_succ,
      Circle.coe_exp, Complex.ofReal_div, Complex.exp_mul_I]
  all_goals norm_num
  linear_combination -Complex.I_mul_I

theorem phaseMixture_revival : phaseMixture (2 * Real.pi) coherentState = coherentState := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [phaseMixture, relativePhase, coherentState, Matrix.mul_apply, Fin.sum_univ_succ,
      Circle.coe_exp, Complex.ofReal_mul, Complex.exp_mul_I]

theorem dephased_state_differs :
    (1/2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) ≠ coherentState := by
  intro h
  have h01 := congrFun (congrFun h 0) 1
  norm_num [coherentState] at h01

end GaugeGravityMeasurementObstructions

#print axioms GaugeGravityMeasurementObstructions.planck_square_from_printed_G
#print axioms GaugeGravityMeasurementObstructions.printed_planck_square_has_extra_c
#print axioms GaugeGravityMeasurementObstructions.printed_planck_compatibility_forces_c_one
#print axioms GaugeGravityMeasurementObstructions.energy_to_mass_restores_c_five
#print axioms GaugeGravityMeasurementObstructions.diagonal_sixteen_determinant
#print axioms GaugeGravityMeasurementObstructions.diagonal_sixteen_trace
#print axioms GaugeGravityMeasurementObstructions.equal_couplings_do_not_identify_sum_and_product
#print axioms GaugeGravityMeasurementObstructions.pairSwap_involution
#print axioms GaugeGravityMeasurementObstructions.invariant_sixteen_weights_not_constant
#print axioms GaugeGravityMeasurementObstructions.simultaneous_sign_change_preserves_bilinear
#print axioms GaugeGravityMeasurementObstructions.complexRepresentative_ne_zero
#print axioms GaugeGravityMeasurementObstructions.rotatedRepresentative_ne_zero
#print axioms GaugeGravityMeasurementObstructions.first_real_part_ne_zero
#print axioms GaugeGravityMeasurementObstructions.second_real_part_ne_zero
#print axioms GaugeGravityMeasurementObstructions.same_complex_ray
#print axioms GaugeGravityMeasurementObstructions.different_real_rays
#print axioms GaugeGravityMeasurementObstructions.real_part_does_not_descend
#print axioms GaugeGravityMeasurementObstructions.boost_preserves_minkowski_form
#print axioms GaugeGravityMeasurementObstructions.future_causal_order_preserved
#print axioms GaugeGravityMeasurementObstructions.imaginary_time_factor_not_unit_modulus
#print axioms GaugeGravityMeasurementObstructions.relativePhase_unitary
#print axioms GaugeGravityMeasurementObstructions.relativePhase_time_add
#print axioms GaugeGravityMeasurementObstructions.coherentState_trace
#print axioms GaugeGravityMeasurementObstructions.coherentState_idempotent
#print axioms GaugeGravityMeasurementObstructions.phaseMixture_zero
#print axioms GaugeGravityMeasurementObstructions.phaseMixture_dephased
#print axioms GaugeGravityMeasurementObstructions.phaseMixture_revival
#print axioms GaugeGravityMeasurementObstructions.dephased_state_differs
