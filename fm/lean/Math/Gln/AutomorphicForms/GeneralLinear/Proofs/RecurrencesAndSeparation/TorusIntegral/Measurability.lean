import Gln.AutomorphicForms.GeneralLinear.Proofs.RecurrencesAndSeparation.TorusIntegral.FiniteSum

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

namespace GeneralLinearForms.Proofs₂.LocalTorusIntegral
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.RecurrencesAndSeparation GeneralLinearForms.LocalZetaFunction GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory
open GeneralLinearForms.GodementJacquet.TateLocalIntegral (Ctx ScaleCoordinate int_D norm_eq_of_norm_sub_lt₅)
open GeneralLinearForms.GodementJacquet.FinitePlaceTestFunctionBounds (IsUniformlyLocallyConstantBounded uniformlyLocallyConstant_of_aux isLocallyConstant_and_hasCompactSupport_of_ul)

variable {k : Type} [Field k] [NumberField k] {v : Pl k} {n : ℕ}

theorem normCpow_eq_exp (hq : 1 < q v) (s : ℂ) : qs v s = exp (-(Real.log (q v) : ℂ) * s) := by
  have h0 : (q v : ℂ) ≠ 0 := by exact_mod_cast (by linarith : q v ≠ 0)
  rw [qs, Complex.cpow_def_of_ne_zero h0, ← Complex.ofReal_log (by linarith)]
  congr 1; ring

theorem qs_zpow_eq_exp (hq : 1 < q v) (s : ℂ) (m : ℤ) : qs v s ^ m = exp (-(m : ℂ) * (Real.log (q v) : ℂ) * s) := by
  rw [normCpow_eq_exp hq, ← Complex.exp_int_mul]; congr 1; ring

theorem fac_eq {μ : Measure (v.adicCompletion k)} {ϖ : v.adicCompletion k} (hc : Ctx μ ϖ (q v)⁻¹) (hq : 1 < q v) {x : Fin n → v.adicCompletion k} (hx : ∀ i, x i ≠ 0) :
    ∃ (m : ℤ) (c : ℂ), ∀ s, fac s x = c * qs v s ^ m := by
  choose m hm using fun i => hc.disc (x i) (hx i)
  have hl : ∀ i, Real.log ‖x i‖ = -(m i) * Real.log (q v) := fun i => by rw [hm, Real.log_zpow, Real.log_inv]; ring
  refine ⟨∑ i, m i, exp (∑ i : Fin n, (((n : ℂ) + 1) / 2 - i.val) * (m i) * (Real.log (q v) : ℂ)), fun s => ?_⟩
  unfold fac
  rw [qs_zpow_eq_exp hq, ← Complex.exp_add, ← Complex.exp_sum]
  congr 1
  push_cast
  rw [← Finset.sum_neg_distrib, Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hl]; push_cast; ring

theorem factor_scale_coordinate (s : ℂ) {i0 : Fin n} (h0 : i0.val = 0) {a : v.adicCompletion k} (ha : a ≠ 0) {d : Fin n → v.adicCompletion k} (hd : d i0 ≠ 0) :
    fac s (ScaleCoordinate i0 a d) = exp ((s - (n + 1) / 2) * Real.log ‖a‖) * fac s d := by
  unfold fac
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i0), ← Finset.mul_prod_erase Finset.univ (fun i : Fin n => exp ((s - (n + 1) / 2 + i.val) * Real.log ‖d i‖)) (Finset.mem_univ i0),
    ← mul_assoc, GeneralLinearForms.GodementJacquet.TateLocalIntegral.Da_apply_self, norm_mul, Real.log_mul (norm_ne_zero_iff.2 ha) (norm_ne_zero_iff.2 hd), ← Complex.exp_add, h0]
  congr 1
  · congr 1; push_cast; ring
  · exact Finset.prod_congr rfl fun i hi => by rw [GeneralLinearForms.GodementJacquet.TateLocalIntegral.Da_apply_of_ne (Finset.ne_of_mem_erase hi)]

theorem sq_exp (hq : 1 < q v) : ((√(q v) : ℝ) : ℂ) = exp ((Real.log (q v) : ℂ) / 2) := by
  rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos (by linarith), Complex.ofReal_exp]
  congr 1; push_cast; ring

theorem kap (hq : 1 < q v) (hn : 0 < n) (s : ℂ) (e : ℤ) (j : ℕ) {a : v.adicCompletion k} (ha : ‖a‖ = q v ^ (-(e + j))) :
    (‖a‖ : ℂ) * exp ((s - (n + 1) / 2) * Real.log ‖a‖) = (exp (e * ((n : ℂ) - 1) / 2 * (Real.log (q v) : ℂ)) * qs v s ^ e) * (qs v s ^ j * (√(q v) : ℂ) ^ (j * (n - 1))) := by
  have hp : 0 < ‖a‖ := by rw [ha]; exact zpow_pos (by linarith) _
  have hl : Real.log ‖a‖ = -(e + j) * Real.log (q v) := by rw [ha, Real.log_zpow]; push_cast; ring
  have e1 : (‖a‖ : ℂ) = exp (Real.log ‖a‖ : ℝ) := by rw [← Complex.ofReal_exp, Real.exp_log hp]
  rw [e1, qs_zpow_eq_exp hq, normCpow_eq_exp hq, sq_exp hq, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add, hl]
  congr 1
  rw [Nat.cast_mul, Nat.cast_sub hn]
  push_cast; ring

theorem dL_Da_eq_dL_translate_dia (L : GL (Fin n) (v.adicCompletion k) → ℂ) {i0 : Fin n} (h0 : i0.val = 0) (a : (v.adicCompletion k)ˣ) (d : Fin n → v.adicCompletion k) :
    dL L (ScaleCoordinate i0 a.val d) = dL (fun x => L (blockScalarDiagonal 1 a * x)) d := by
  by_cases h : ∀ i, d i ≠ 0
  · have h' : ∀ i, ScaleCoordinate i0 a.val d i ≠ 0 := fun i => by
      by_cases e : i = i0
      · subst e; rw [GeneralLinearForms.GodementJacquet.TateLocalIntegral.Da_apply_self]; exact mul_ne_zero a.ne_zero (h i)
      · rw [GeneralLinearForms.GodementJacquet.TateLocalIntegral.Da_apply_of_ne e]; exact h i
    unfold dL
    rw [dif_pos h, dif_pos h']
    congr 1
    refine Units.ext ?_
    show Matrix.diagonal _ = Matrix.diagonal _ * Matrix.diagonal _
    rw [Matrix.diagonal_mul_diagonal]
    congr 1
    funext i
    by_cases e : i = i0
    · subst e; simp [GeneralLinearForms.GodementJacquet.TateLocalIntegral.Da_apply_self, h0]
    · have : ¬ i.val < 1 := fun hh => e (Fin.ext (by omega))
      simp [GeneralLinearForms.GodementJacquet.TateLocalIntegral.Da_apply_of_ne e, this]
  · have h' : ¬ ∀ i, ScaleCoordinate i0 a.val d i ≠ 0 := fun h' => h fun i hi => h' i (by
      by_cases e : i = i0
      · subst e; rw [GeneralLinearForms.GodementJacquet.TateLocalIntegral.Da_apply_self, hi, mul_zero]
      · rw [GeneralLinearForms.GodementJacquet.TateLocalIntegral.Da_apply_of_ne e, hi])
    unfold dL
    rw [dif_neg h, dif_neg h']

theorem measurable_dL_of_Lj [ProperSpace (v.adicCompletion k)] {μ : Measure (v.adicCompletion k)} {ϖ : v.adicCompletion k} {ρ : ℝ} (hc : Ctx μ ϖ ρ) (C : AdelicGLComponentProperties k n) {t : v.adicCompletion k} (ht : t ≠ 0)
    {L : GL (Fin n) (v.adicCompletion k) → ℂ} (hL : HasLevelAlong v (MonoidHom.id _) t L) : Measurable (dL L) := by
  have hU : IsOpen {d : Fin n → v.adicCompletion k | ∀ i, d i ≠ 0} := by
    rw [Set.setOf_forall]
    exact isOpen_iInter_of_finite fun i => isOpen_ne.preimage (continuous_apply i)
  have e : dL L = Set.piecewise {d : Fin n → v.adicCompletion k | ∀ i, d i ≠ 0} (dL L) fun _ => 0 := by
    funext d
    by_cases h : d ∈ {d : Fin n → v.adicCompletion k | ∀ i, d i ≠ 0}
    · rw [Set.piecewise_eq_of_mem _ _ _ h]
    · rw [Set.piecewise_eq_of_notMem _ _ _ h]; exact dif_neg h
  rw [e]
  refine ContinuousOn.measurable_piecewise (fun d hd => ContinuousAt.continuousWithinAt ?_) continuousOn_const hU.measurableSet
  refine (continuousAt_const (y := dL L d)).congr ?_
  have ev : ∀ᶠ d' in 𝓝 d, ∀ i, ‖d' i - d i‖ < ‖d i‖ * min 1 ‖t‖ := Filter.eventually_all.2 fun i => by
    have hcn : Continuous fun d' : Fin n → v.adicCompletion k => ‖d' i - d i‖ := by fun_prop
    have h1 := hcn.tendsto d
    simp only [sub_self, norm_zero] at h1
    exact h1.eventually_lt_const (mul_pos (norm_pos_iff.2 (hd i)) (lt_min one_pos (norm_pos_iff.2 ht)))
  filter_upwards [ev] with d' h
  refine (dL_eq_of_norm_sub_le hc C hL hd (fun i => (h i).trans_le (mul_le_of_le_one_right (norm_nonneg _) (min_le_left _ _))) fun i => (h i).le.trans ?_).symm
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right (min_le_right _ _) (norm_nonneg _)

end GeneralLinearForms.Proofs₂.LocalTorusIntegral
