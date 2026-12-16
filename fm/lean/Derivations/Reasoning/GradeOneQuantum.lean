import Aleph.Sciences.Quantum.DerivationDagQMClosure
import WitnessedDifference.BornNormalizationLaws
import Tfqm.GleasonCyclotomicObstruction
import Tfqm.Imported.LegacyTopLevel.Level21DiscreteRegge

namespace Reasoning.GradeOneQuantum

theorem ds_qm072_bit_shadow_q1_q4_obstruction_and_p7_c10_bloch_refutation : type_of% @QuantumMechanics.DerivationDagQMClosure.ds_qm072_bit_shadow_q1_q4_obstruction_and_p7_c10_bloch_refutation :=
  @QuantumMechanics.DerivationDagQMClosure.ds_qm072_bit_shadow_q1_q4_obstruction_and_p7_c10_bloch_refutation

open WitnessedDifference.FiniteHermitianization

def cube (q : Q) := q*q*q

theorem hypercharge_cubic (nc : Q) :
    nc*(2*cube (1/6) - cube (2/3) - cube (-1/3)) + (2*cube (-1/2) - cube (-1)) = (3-nc)/4 := by
  have quark : 2*cube (1/6) - cube (2/3) - cube (-1/3) = -(4 : Q)⁻¹ := by decide
  have lepton : 2*cube (-1/2) - cube (-1) = 3 * (4 : Q)⁻¹ := by decide
  rw [quark, lepton, Q.div_def, Q.sub_eq_add_neg, Q.add_mul, Q.neg_mul, Q.mul_neg, Q.add_comm]

def report (a b : Q) : Q × Q := (a*a/(a*a+b*b), b*b/(a*a+b*b))
def mixed (a b : Q) := report (a+b) (a-b)

theorem mixer_collision :
    report 1 1 = (1/2,1/2) ∧ report 1 (-1) = report 1 1 ∧
    mixed 1 1 = (1,0) ∧ mixed 1 (-1) = (0,1) ∧
    ¬ ∃ f : Q × Q → Q × Q, ∀ a b, f (report a b) = mixed a b := by
  refine ⟨by decide, by decide, by decide, by decide, ?_⟩
  rintro ⟨f, hf⟩
  have he : report 1 1 = report 1 (-1) := by decide
  have hne : mixed 1 1 ≠ mixed 1 (-1) := by decide
  exact hne ((hf 1 1).symm.trans ((congrArg f he).trans (hf 1 (-1))))

theorem normalize_idempotent : type_of% @WitnessedDifference.BornNormalizationLaws.normalize_idempotent :=
  @WitnessedDifference.BornNormalizationLaws.normalize_idempotent

theorem normalize_scale_invariant : type_of% @WitnessedDifference.BornNormalizationLaws.normalize_scale_invariant :=
  @WitnessedDifference.BornNormalizationLaws.normalize_scale_invariant

theorem normalize_zero_iff : type_of% @WitnessedDifference.BornNormalizationLaws.normalize_zero_iff :=
  @WitnessedDifference.BornNormalizationLaws.normalize_zero_iff

theorem normalize_pos_iff : type_of% @WitnessedDifference.BornNormalizationLaws.normalize_pos_iff :=
  @WitnessedDifference.BornNormalizationLaws.normalize_pos_iff

theorem normalize_le_iff : type_of% @WitnessedDifference.BornNormalizationLaws.normalize_le_iff :=
  @WitnessedDifference.BornNormalizationLaws.normalize_le_iff

theorem normalize_lt_iff : type_of% @WitnessedDifference.BornNormalizationLaws.normalize_lt_iff :=
  @WitnessedDifference.BornNormalizationLaws.normalize_lt_iff

theorem normalize_eq_iff : type_of% @WitnessedDifference.BornNormalizationLaws.normalize_eq_iff :=
  @WitnessedDifference.BornNormalizationLaws.normalize_eq_iff

theorem all_cabello_checks_do_not_certify_psd : type_of% @HilbertWalk.GleasonCyclotomicObstruction.all_cabello_checks_do_not_certify_psd :=
  @HilbertWalk.GleasonCyclotomicObstruction.all_cabello_checks_do_not_certify_psd

theorem scalar_sum_does_not_certify_closure : type_of% @MSSN.Level21.scalar_sum_does_not_certify_closure :=
  @MSSN.Level21.scalar_sum_does_not_certify_closure

open WitnessedDifference.FiniteHermitianization
open WitnessedDifference.ConditionalCoordinateLift
open WitnessedDifference.BornNormalizationLaws

/-- On a supplied finite sector list, squared norms equal to the sector weights
give the same normalized report. Nonnegativity and a positive total are explicit. -/
theorem born_redundancy {I : Type} (indices : List I) (normSq w : I → Q)
    (same : ∀ i, normSq i = w i) (nonneg : ∀ j ∈ indices, 0 ≤ w j)
    (pos : 0 < sectorTotal indices w) :
    (∀ i ∈ indices, 0 ≤ normalizedWeight indices normSq i) ∧
    sectorTotal indices (normalizedWeight indices normSq) = 1 ∧
    ∀ i, normalizedWeight indices normSq i = normalizedWeight indices w i := by
  have he : normSq = w := funext same
  subst normSq
  exact ⟨fun i hi => (normalize_unit_interval indices w nonneg pos hi).1,
    normalized_unit_sum indices w (Q.ne_of_gt pos), fun _ => rfl⟩

/-- On nonzero totals the two profiles differ by one nonzero common factor
exactly when their normalized coordinates agree. -/
theorem ray_quotient_classification {I : Type} (indices : List I) (u v : I → Q)
    (hu : sectorTotal indices u ≠ 0) (hv : sectorTotal indices v ≠ 0) :
    (∀ i, normalizedWeight indices u i = normalizedWeight indices v i) ↔
    ∃ a : Q, a ≠ 0 ∧ ∀ i, u i = a * v i := by
  constructor
  · intro same
    refine ⟨sectorTotal indices u * (sectorTotal indices v)⁻¹,
      Q.mul_ne_zero hu (fun h => hv (by
        have eq := Q.mul_inv_cancel (sectorTotal indices v) hv
        rw [h, Q.mul_zero] at eq
        exact False.elim ((by decide : (0 : Q) ≠ 1) eq))), ?_⟩
    intro i
    have h := same i
    unfold normalizedWeight at h
    have h' := (Q.div_eq_iff hu).mp h
    rw [h', Q.div_def]
    rat_ring
  · rintro ⟨a, ha, factor⟩ i
    have h : u = fun j => a * v j := funext factor
    rw [h]
    exact normalize_scale_invariant indices v a ha hv i

open HilbertWalk.GleasonCyclotomicObstruction

/-- This integral matrix is four times the trace-one rational candidate. -/
def fourRho : SymMat4 := ⟨0, -1, 0, 0, 2, 0, 1, 2, 0, 0⟩
def rayValue (m : SymMat4) (den : Rat) (v : Vec4) : Rat :=
  (quad_form m v : Rat) / (den * (norm_sq4 v : Rat))

theorem finite_frame_outside_psd :
    fourRho.m00 + fourRho.m11 + fourRho.m22 + fourRho.m33 = 4 ∧
    cabello18.all (fun v => decide (0 ≤ rayValue fourRho 4 v)) = true ∧
    cabello_contexts.all (fun ctx => decide ((ctx.map (rayValue fourRho 4)).sum = 1)) = true ∧
    (quad_form fourRho ⟨2,1,0,0⟩ : Rat) / 4 = -1 / 2 := by decide

/-- The rows for (0,1,0,0), (1,1,0,0) and (1,-1,0,0) force the
same negative quadratic value for every candidate with these readings.
Entries a,b,c denote the upper 2×2 block in units 1/d. -/
theorem frame_forces_negative (a b c d : Int) (positive : 0 < d)
    (axis : 2*c = d) (plus : a+2*b+c = 0) (minus : a-2*b+c = d) :
    2*(4*a+4*b+c) = -d ∧ 4*a+4*b+c < 0 := ⟨by omega, by omega⟩

/-- The raw quadratic form on w equals -1. The unit-ray expectation is -1/2. -/
theorem bad_matrix_readouts :
    w_witness = ⟨0,0,1,1⟩ ∧ (quad_form M_bad w_witness : Rat) / 2 = -1 ∧
    rayValue M_bad 2 w_witness = -1 / 2 := by decide

open MSSN.Level21

def reverseLoop : Mat := mul (mul (mul rotXZ rotYZ) (transpose rotXZ)) (transpose rotYZ)

theorem commutator_and_reverse :
    col loopProduct 0 = [0,0,1,0] ∧ scalarSum = 0 ∧ loopProduct ≠ identity ∧
    mul loopProduct reverseLoop = identity ∧ mul reverseLoop loopProduct = identity := by decide

end Reasoning.GradeOneQuantum
