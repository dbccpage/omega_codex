import Gln.AutomorphicForms.GeneralLinear.Proofs.LocalZetaFunction.WhittakerFunctional.MeanProductFormula
import Gln.AutomorphicForms.GeneralLinear.Proofs.LocalZetaFunction.SchwartzBruhat.Majorant

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.WhittakerFunctionalStabilization
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.GodementJacquet GeneralLinearForms.EisensteinSums GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.LocalZetaFunction GeneralLinearForms.WhittakerRays
open GeneralLinearForms.Proofs₂.BigCellSupportInduction GeneralLinearForms.Proofs₂.UnipotentMeanProductFormula
open GeneralLinearForms.Proofs₂.MirabolicExpansionPart1 (uni_apply blk_apply uni_add)
open GeneralLinearForms.Proofs₂.EisensteinSums_Lib_blk

theorem prod_zpow' {ι : Type} (s : Finset ι) (a : ℝ) (ha : a ≠ 0) (f : ι → ℤ) : ∏ x ∈ s, a ^ f x = a ^ ∑ x ∈ s, f x := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih => rw [Finset.prod_insert hx, Finset.sum_insert hx, ih, zpow_add₀ ha]

theorem dN_succ (i : ℕ) : dN (i + 1) = dN i + ∑ p : Blk (i + 1) 1, (p.1.2.val : ℤ) := by
  rw [← (eB i).sum_comp]
  have : ∀ s : Fin i, (((eB i s).1.2 : Fin (i + 1)).val : ℤ) = (s.val : ℤ) + 1 := by
    intro s
    show (((eC i 1 (Sum.inr s)) : Fin (i + 1)).val : ℤ) = _
    rw [eS]; simp
  simp only [this]
  unfold dN
  rw [Fin.sum_univ_succ]
  simp only [Fin.sum_univ_succ, Fin.succ_lt_succ_iff, Fin.val_succ, Fin.succ_pos, Fin.not_lt_zero, lt_self_iff_false, if_false, if_true, zero_add, Fin.val_zero]
  push_cast
  rw [add_comm]
  congr 1
  · refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    split_ifs <;> ring

variable {k : Type} [Field k] [NumberField k] {v : Pl k} {i : ℕ}

theorem ball (hb : AdeleComponentProperties k) (hq : 2 ≤ q v) (μ : Measure (v.adicCompletion k))
    (hs : ∀ a : v.adicCompletion k, a ≠ 0 → μ.map (a * ·) = ENNReal.ofReal ‖a‖⁻¹ • μ) (m m' : ℤ) :
    μ (Metric.closedBall 0 ((q v : ℝ) ^ m)) = ENNReal.ofReal ((q v : ℝ) ^ (m - m')) * μ (Metric.closedBall 0 ((q v : ℝ) ^ m')) := by
  obtain ⟨ϖ, hϖ⟩ := GeneralLinearForms.Proofs₂.SchwartzBruhatMajorant.exUnif v
  have hq0 : (0 : ℝ) < q v := by linarith
  have h1 : ‖ϖ.val‖ = (q v : ℝ) ^ (-(1 : ℤ)) := ((hb.nrm v _).2.1 1).1 hϖ
  set a : v.adicCompletion k := ϖ.val ^ (m - m') with ha
  have ha0 : a ≠ 0 := zpow_ne_zero _ ϖ.ne_zero
  have hn : ‖a‖ = (q v : ℝ) ^ (m' - m) := by
    rw [ha, norm_zpow, h1, ← _root_.zpow_mul]; congr 1; ring
  have := congrArg (fun ν => ν (Metric.closedBall (0 : v.adicCompletion k) ((q v : ℝ) ^ m'))) (hs a ha0)
  simp only [Measure.smul_apply, smul_eq_mul] at this
  rw [Measure.map_apply (continuous_const_mul a).measurable Metric.isClosed_closedBall.measurableSet, hn, ← _root_.zpow_neg, neg_sub] at this
  rw [← this]
  congr 1
  ext x
  simp only [Metric.mem_closedBall, dist_zero_right, Set.mem_preimage, norm_mul, hn]
  rw [show m' = (m' - m) + m by ring, zpow_add₀ hq0.ne']
  simp only [add_sub_cancel_right]
  exact (mul_le_mul_iff_right₀ (zpow_pos hq0 _)).symm

theorem lam_ratio (hb : AdeleComponentProperties k) (hq : 2 ≤ q v) (μ : Measure (v.adicCompletion k)) [SigmaFinite μ]
    (hs : ∀ a : v.adicCompletion k, a ≠ 0 → μ.map (a * ·) = ENNReal.ofReal ‖a‖⁻¹ • μ) (r r' : ℤ) :
    (Measure.pi fun _ => μ) (Lam v i r) = ENNReal.ofReal ((q v : ℝ) ^ ((r - r') * ∑ p : Blk (i + 1) 1, (p.1.2.val : ℤ))) * (Measure.pi fun _ => μ) (Lam v i r') := by
  have hq0 : (0 : ℝ) < q v := by linarith
  rw [Lam_pi, Lam_pi, Measure.pi_pi, Measure.pi_pi, Finset.mul_sum, ← prod_zpow' _ _ hq0.ne', ENNReal.ofReal_prod_of_nonneg (fun _ _ => (zpow_pos hq0 _).le),
    ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun p _ => ?_
  rw [ball hb hq μ hs (r * p.1.2.val) (r' * p.1.2.val), sub_mul]

end GeneralLinearForms.Proofs₂.WhittakerFunctionalStabilization
