import Gln.AutomorphicForms.GeneralLinear.LocalZetaFunction.TruncatedZetaOperators
import Gln.AutomorphicForms.GeneralLinear.Proofs.EisensteinSums.BigCell.NearIdentity

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.LocalConjugationBounds
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.AdelicAnalysis GeneralLinearForms.LocalZetaFunction
open GeneralLinearForms.Proofs₂.EisensteinSectionLevel (eb eb.mul eb.mono)

section nf
variable {K : Type} [NormedField K] {n : ℕ}

def T (h : GL (Fin n) K) (x : Mx n K) : Mx n K := of.symm (h⁻¹.val * of x * h.val)

theorem of_T (h : GL (Fin n) K) (x : Mx n K) : of (T h x) = h⁻¹.val * of x * h.val := rfl

theorem T_T (h : GL (Fin n) K) (x : Mx n K) : T h⁻¹ (T h x) = x := by
  apply of.injective
  rw [of_T, of_T, inv_inv]
  calc h.val * (h⁻¹.val * of x * h.val) * h⁻¹.val = (h.val * h⁻¹.val) * of x * (h.val * h⁻¹.val) := by simp only [Matrix.mul_assoc]
    _ = of x := by rw [← Units.val_mul, mul_inv_cancel]; simp

theorem T_cont (h : GL (Fin n) K) : Continuous (T h) := by
  have : Continuous fun x : Mx n K => h⁻¹.val * (of x : Matrix (Fin n) (Fin n) K) * h.val :=
    (continuous_const.matrix_mul continuous_id).matrix_mul continuous_const
  exact this

def ConjugationHomeomorph (h : GL (Fin n) K) : Mx n K ≃ₜ Mx n K where
  toFun := T h
  invFun := T h⁻¹
  left_inv := T_T h
  right_inv x := by have := T_T h⁻¹ x; rwa [inv_inv] at this
  continuous_toFun := T_cont h
  continuous_invFun := T_cont _

theorem det_T (h : GL (Fin n) K) (x : Mx n K) : (of (T h x)).det = (of x).det := by rw [of_T, det_units_conj']
theorem tr_T (h : GL (Fin n) K) (x : Mx n K) : (of (T h x)).trace = (of x).trace := by rw [of_T, trace_units_conj']

theorem extendByZero_conjugation (f : GL (Fin n) K → ℂ) (h : GL (Fin n) K) (x : Mx n K) : ex0 f (T h x) = ex0 (fun y => f (h⁻¹ * y * h)) x := by
  have e : IsUnit (of (T h x)) ↔ IsUnit (of x) := by rw [isUnit_iff_isUnit_det, isUnit_iff_isUnit_det, det_T]
  unfold ex0
  by_cases hu : IsUnit (of x)
  · rw [dif_pos hu, dif_pos (e.2 hu)]
    congr 1
    exact Units.ext (by simp [of_T])
  · rw [dif_neg hu, dif_neg fun h' => hu (e.1 h')]

theorem T_mp [ProperSpace K] [MeasurableSpace K] [BorelSpace K] (μ : Measure K)
    (hl : ∀ g : GL (Fin n) K, (muM μ n n).map (fun x => of.symm (g.val * of x)) = ENNReal.ofReal (‖g.val.det‖⁻¹ ^ n) • muM μ n n)
    (hr : ∀ g : GL (Fin n) K, (muM μ n n).map (fun x => of.symm (of x * g.val)) = ENNReal.ofReal (‖g.val.det‖⁻¹ ^ n) • muM μ n n)
    (h : GL (Fin n) K) : MeasurePreserving (T h) (muM μ n n) (muM μ n n) := by
  refine ⟨(T_cont h).measurable, ?_⟩
  have c1 : Continuous fun x : Mx n K => (of.symm (h⁻¹.val * of x) : Mx n K) := by
    have : Continuous fun x : Mx n K => h⁻¹.val * (of x : Matrix (Fin n) (Fin n) K) := continuous_const.matrix_mul continuous_id
    exact this
  have c2 : Continuous fun x : Mx n K => (of.symm (of x * h.val) : Mx n K) := by
    have : Continuous fun x : Mx n K => (of x : Matrix (Fin n) (Fin n) K) * h.val := continuous_id.matrix_mul continuous_const
    exact this
  have e : T h = (fun x : Mx n K => (of.symm (of x * h.val) : Mx n K)) ∘ fun x : Mx n K => (of.symm (h⁻¹.val * of x) : Mx n K) := rfl
  rw [e, ← Measure.map_map c2.measurable c1.measurable, hl, Measure.map_smul _ c2.measurable.aemeasurable, hr, smul_smul, ← ENNReal.ofReal_mul (by positivity), ← mul_pow, ← mul_inv, ← norm_mul,
    ← det_mul, ← Units.val_mul, inv_mul_cancel]
  simp
end nf

end GeneralLinearForms.Proofs₂.LocalConjugationBounds
