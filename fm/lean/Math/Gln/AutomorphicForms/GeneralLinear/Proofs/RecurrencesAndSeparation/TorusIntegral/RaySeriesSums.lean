import Gln.AutomorphicForms.GeneralLinear.Proofs.RecurrencesAndSeparation.TorusIntegral.Measurability

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

namespace GeneralLinearForms.Proofs₂.LocalTorusIntegral
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.RecurrencesAndSeparation GeneralLinearForms.LocalZetaFunction GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory
open GeneralLinearForms.GodementJacquet.TateLocalIntegral (Ctx ScaleCoordinate int_D norm_eq_of_norm_sub_lt₅)
open GeneralLinearForms.GodementJacquet.FinitePlaceTestFunctionBounds (IsUniformlyLocallyConstantBounded uniformlyLocallyConstant_of_aux isLocallyConstant_and_hasCompactSupport_of_ul)

variable {k : Type} [Field k] [NumberField k] {v : Pl k} {n : ℕ}

theorem norm_diagonalRestriction_le {L : GL (Fin n) (v.adicCompletion k) → ℂ} {B : ℝ} (hB : ∀ g, ‖L g‖ ≤ B) (d : Fin n → v.adicCompletion k) : ‖dL L d‖ ≤ B := by
  unfold dL
  split_ifs
  · exact hB _
  · rw [norm_zero]; exact (norm_nonneg _).trans (hB 1)

theorem fac_le {s : ℂ} (hs : ((n : ℝ) + 1) / 2 ≤ s.re) {R : ℝ} (hR : 1 ≤ R) {d : Fin n → v.adicCompletion k} (hd : ‖d‖ ≤ R) :
    ‖fac s d‖ ≤ ∏ i : Fin n, Real.exp ((s.re - ((n : ℝ) + 1) / 2 + i.val) * Real.log R) := by
  unfold fac
  rw [norm_prod]
  refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun i _ => ?_
  rw [Complex.norm_exp, Complex.re_mul_ofReal]
  have e : (s - ((n : ℂ) + 1) / 2 + (i.val : ℂ)).re = s.re - ((n : ℝ) + 1) / 2 + i.val := by simp
  rw [e]
  refine Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left ?_ (by have : (0 : ℝ) ≤ i.val := Nat.cast_nonneg _; linarith))
  by_cases z : d i = 0
  · rw [z, norm_zero, Real.log_zero]; exact Real.log_nonneg hR
  · exact Real.log_le_log (norm_pos_iff.2 z) ((norm_le_pi_norm d i).trans hd)

theorem fac_meas (s : ℂ) : Measurable (fac s : (Fin n → v.adicCompletion k) → ℂ) := by
  unfold fac
  refine Finset.measurable_prod _ fun i _ => ?_
  fun_prop

theorem f_int [ProperSpace (v.adicCompletion k)] {μ : Measure (v.adicCompletion k)} [μ.IsAddHaarMeasure] {ϖ : v.adicCompletion k} {ρ : ℝ} (hc : Ctx μ ϖ ρ) (C : AdelicGLComponentProperties k n)
    {t : v.adicCompletion k} (ht : t ≠ 0) {L : GL (Fin n) (v.adicCompletion k) → ℂ} (hL : HasLevelAlong v (MonoidHom.id _) t L) {B : ℝ} (hB : ∀ g, ‖L g‖ ≤ B)
    {ϑ : (Fin n → v.adicCompletion k) → ℂ} (hϑ : IsUniformlyLocallyConstantBounded ϑ) {s : ℂ} (hs : ((n : ℝ) + 1) / 2 ≤ s.re) :
    Integrable (fun d => dL L d * ϑ d * fac s d) (Measure.pi fun _ => μ) := by
  obtain ⟨B', hB'⟩ := (isLocallyConstant_and_hasCompactSupport_of_ul hϑ).1.continuous.bounded_above_of_compact_support (isLocallyConstant_and_hasCompactSupport_of_ul hϑ).2
  have hm : Measurable fun d => dL L d * ϑ d * fac s d := ((measurable_dL_of_Lj hc C ht hL).mul (isLocallyConstant_and_hasCompactSupport_of_ul hϑ).1.continuous.measurable).mul (fac_meas s)
  obtain ⟨-, R, R0, h2⟩ := hϑ
  have B0 : 0 ≤ B := (norm_nonneg _).trans (hB 1)
  have io : IntegrableOn (fun d => dL L d * ϑ d * fac s d) (Metric.closedBall 0 (max 1 R)) (Measure.pi fun _ => μ) := by
    refine Measure.integrableOn_of_bounded (M := B * B' * ∏ i : Fin n, Real.exp ((s.re - ((n : ℝ) + 1) / 2 + i.val) * Real.log (max 1 R)))
      (isCompact_closedBall _ _).measure_lt_top.ne hm.aestronglyMeasurable ?_
    refine (ae_restrict_iff' measurableSet_closedBall).2 (Eventually.of_forall fun d hd => ?_)
    rw [norm_mul, norm_mul]
    exact mul_le_mul (mul_le_mul (norm_diagonalRestriction_le hB d) (hB' d) (norm_nonneg _) B0) (fac_le hs (le_max_left _ _) (by simpa using hd)) (norm_nonneg _)
      (mul_nonneg B0 ((norm_nonneg _).trans (hB' 0)))
  refine io.integrable_of_forall_notMem_eq_zero fun d hd => ?_
  have : ϑ d = 0 := by
    by_contra z
    exact hd (by simpa using (h2 d z).trans (le_max_right _ _))
  rw [this]; simp

theorem raySeries_evaluation (ϖ : (v.adicCompletion k)ˣ) (t : v.adicCompletion k) (h : GL (Fin n) (v.adicCompletion k)) : IsFiniteSumOfRaySeries v ϖ t fun Λ _ => Λ h := by
  refine ⟨0, fun _ => 0, fun _ => 0, 1, fun _ => 0, fun _ => Finsupp.single h 1, 0, fun i => i.elim0, fun Λ _ _ s _ => ?_⟩
  simp [act]

theorem Rs_tsum_qs_pow_mul_act (ϖ : (v.adicCompletion k)ˣ) (t : v.adicCompletion k) (ν : GL (Fin n) (v.adicCompletion k) →₀ ℂ) (hν : AveragesToDiagonalUnitFixed v t ν) :
    IsFiniteSumOfRaySeries v ϖ t fun Λ s => ∑' j : ℕ, qs v s ^ j * (√(q v) ^ (j * (n - 1)) * act ν Λ (blockScalarDiagonal 1 (ϖ ^ j))) := by
  refine ⟨1, fun _ => 0, fun _ => ν, 0, fun _ => 0, fun _ => 0, 0, fun _ => hν, fun Λ _ _ s _ => ?_⟩
  simp

theorem raySeries_sum (hA : RaySeriesSumClosure) (ϖ : (v.adicCompletion k)ˣ) (t : v.adicCompletion k) {ι : Type} (S : Finset ι) (𝓘 : ι → (GL (Fin n) (v.adicCompletion k) → ℂ) → ℂ → ℂ)
    (h : ∀ i ∈ S, IsFiniteSumOfRaySeries v ϖ t (𝓘 i)) : IsFiniteSumOfRaySeries v ϖ t fun Λ s => ∑ i ∈ S, 𝓘 i Λ s := by
  induction S using Finset.induction_on with
  | empty => simpa using (hA k v n ϖ t).1
  | insert a S ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hA k v n ϖ t).2.1 _ _ (h a (Finset.mem_insert_self _ _)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

end GeneralLinearForms.Proofs₂.LocalTorusIntegral
