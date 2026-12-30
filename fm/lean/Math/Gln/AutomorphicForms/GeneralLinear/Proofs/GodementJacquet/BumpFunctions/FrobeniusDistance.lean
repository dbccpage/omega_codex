import Gln.AutomorphicForms.GeneralLinear.GodementJacquet.SphericalSquareEstimates

open Matrix Topology Filter MeasureTheory
open scoped Classical

noncomputable section
namespace GeneralLinearForms.GodementJacquet.ConjugationInvariantBump
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory

def qd {n : ℕ} (x : Fin n → Fin n → ℝ) : ℝ := ∑ i, ∑ j, (x j i - (1 : Matrix (Fin n) (Fin n) ℝ) j i) ^ 2

theorem sq_entry_sub_one_le_frobeniusDistSq {n : ℕ} (x : Fin n → Fin n → ℝ) (a b : Fin n) :
    (x a b - (1 : Matrix (Fin n) (Fin n) ℝ) a b) ^ 2 ≤ qd x := by
  unfold qd
  refine le_trans ?_ (Finset.single_le_sum (f := fun i => ∑ j, (x j i - (1 : Matrix (Fin n) (Fin n) ℝ) j i) ^ 2)
    (fun i _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ b))
  exact Finset.single_le_sum (f := fun j => (x j b - (1 : Matrix (Fin n) (Fin n) ℝ) j b) ^ 2)
    (fun j _ => sq_nonneg _) (Finset.mem_univ a)

theorem contDiff_qd {n : ℕ} {m : WithTop ℕ∞} : ContDiff ℝ m (qd (n := n)) := by
  unfold qd
  refine ContDiff.sum fun i _ => ContDiff.sum fun j _ => ?_
  exact ((contDiff_apply_apply ℝ ℝ j i).sub contDiff_const).pow 2

theorem frobeniusDistSq_eq_trace {n : ℕ} (x : Fin n → Fin n → ℝ) : qd x = trace ((of x - 1)ᵀ * (of x - 1)) := by
  simp only [qd, trace, mul_apply, sq, diag_apply, transpose_apply, Matrix.sub_apply, of_apply]

theorem tr_conj {n : ℕ} (Y o : Matrix (Fin n) (Fin n) ℝ) (ho : o * oᵀ = 1) :
    trace ((oᵀ * Y * o)ᵀ * (oᵀ * Y * o)) = trace (Yᵀ * Y) := by
  have h1 : (oᵀ * Y * o)ᵀ * (oᵀ * Y * o) = oᵀ * (Yᵀ * Y) * o := by
    simp only [transpose_mul, transpose_transpose, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc o oᵀ, ho, Matrix.one_mul]
  rw [h1, trace_mul_comm, ← Matrix.mul_assoc, ho, Matrix.one_mul]

theorem qd_orthogonal_conj {n : ℕ} (o : Matrix (Fin n) (Fin n) ℝ) (ho : o * oᵀ = 1) (x : Fin n → Fin n → ℝ) :
    qd (of.symm (oᵀ * of x * o)) = qd x := by
  have hoo : oᵀ * o = 1 := mul_eq_one_comm.mp ho
  have h2 : oᵀ * of x * o - 1 = oᵀ * (of x - 1) * o := by
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hoo]
  rw [frobeniusDistSq_eq_trace, frobeniusDistSq_eq_trace, Equiv.apply_symm_apply, h2, tr_conj _ _ ho]

theorem unit_ball (n : ℕ) : ∃ ε > 0, ∀ x : Fin n → Fin n → ℝ,
    (∀ a b, |x a b - (1 : Matrix (Fin n) (Fin n) ℝ) a b| < ε) → IsUnit (of x) := by
  have hc : Continuous fun x : Fin n → Fin n → ℝ => (of x).det :=
    Continuous.matrix_det (by exact continuous_id)
  have ho : IsOpen {x : Fin n → Fin n → ℝ | (of x).det ≠ 0} := isOpen_ne_fun hc continuous_const
  have h1 : (of.symm (1 : Matrix (Fin n) (Fin n) ℝ)) ∈ {x : Fin n → Fin n → ℝ | (of x).det ≠ 0} := by
    simp
  obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.mp ho _ h1
  refine ⟨ε, hε, fun x hx => ?_⟩
  have hm : x ∈ Metric.ball (of.symm (1 : Matrix (Fin n) (Fin n) ℝ)) ε := by
    rw [Metric.mem_ball, dist_pi_lt_iff hε]
    intro a
    rw [dist_pi_lt_iff hε]
    intro b
    rw [Real.dist_eq]
    simpa using hx a b
  have := hb hm
  simp only [Set.mem_ofPred_eq] at this
  exact (Matrix.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 this)

end GeneralLinearForms.GodementJacquet.ConjugationInvariantBump
