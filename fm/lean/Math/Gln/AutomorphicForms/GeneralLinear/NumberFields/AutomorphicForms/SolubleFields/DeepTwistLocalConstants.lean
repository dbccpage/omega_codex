import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.SolubleFields.DescentSteps
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.SolubleFields.InductionLemmas
import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.RankinSelbergPairs.TwistFactors
import Gln.AutomorphicForms.GeneralLinear.NumberFields.HeckeAlgebras.SteinbergConverse.SphericalWhittaker

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace GeneralLinearForms.OneLevel.Deep
open GeneralLinearForms.LocalZetaFunction GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.Main.Top GeneralLinearForms.Proofs₂.LocalZetaStability GeneralLinearForms.EpsilonFactors₂.DeepTwists
open GeneralLinearForms.Proofs₂.BigCellSupportInduction (chr_cont continuous_of_Lj_id)
open GeneralLinearForms.Proofs₂.RecurrencesAndSeparation_Lib_klS (KlS)

variable {k : Type} [Field k] [NumberField k] {v : Pl k} {n : ℕ} {t : v.adicCompletion k} {b : (v.adicCompletion k)ˣ}

theorem ball_iff (t1 : ‖t‖ < 1) (e : ‖b.val‖ * ‖t‖ ^ 2 = 1) (x : Mx n (v.adicCompletion k)) :
    ‖t‖ * ‖of.symm (b.val • (1 : Matrix (Fin n) (Fin n) _)) - x‖ ≤ 1 ↔ ∃ κ ∈ PrincipalCongruenceSubgroup₉ v n t, of x = b.val • κ.val := by
  have b0 : 0 < ‖b.val‖ := norm_pos_iff.2 b.ne_zero
  have tp : 0 < ‖t‖ := (norm_nonneg _).lt_of_ne fun z => by simp [← z] at e
  have key : ∀ z : Mx n (v.adicCompletion k), ‖t‖ * ‖b.val • z‖ ≤ 1 ↔ ‖z‖ ≤ ‖t‖ := fun z => by
    rw [norm_smul, ← e, ← mul_assoc, show ‖b.val‖ * ‖t‖ ^ 2 = ‖t‖ * ‖b.val‖ * ‖t‖ by ring, mul_le_mul_iff_right₀ (by positivity)]
  refine ⟨fun h => ?_, fun ⟨κ, hκ, h⟩ => ?_⟩
  · obtain ⟨κ, hκ, ek⟩ := kap (adelic_analysis_basis_statement k) t1 ((b.val)⁻¹ • x - of.symm 1) ((key _).1 (by
      rw [smul_sub, smul_smul, mul_inv_cancel₀ b.ne_zero, one_smul, norm_sub_rev]; exact h))
    refine ⟨κ, hκ, ?_⟩
    rw [ek]
    show of x = b.val • (1 + ((b.val)⁻¹ • of x - 1))
    rw [add_sub_cancel, smul_smul, mul_inv_cancel₀ b.ne_zero, one_smul]
  · obtain rfl : x = of.symm (b.val • κ.val) := by rw [← h]; rfl
    rw [norm_sub_rev, show of.symm (b.val • κ.val) - of.symm (b.val • (1 : Matrix (Fin n) (Fin n) _)) = b.val • of.symm (κ.val - 1) from (smul_sub b.val κ.val 1).symm, key]
    exact (pi_norm_le_iff_of_nonneg tp.le).2 fun i => (pi_norm_le_iff_of_nonneg tp.le).2 (hκ.2 i)

theorem zt (μ : Measure (v.adicCompletion k)) [μ.IsAddHaarMeasure] (h : Chr (fun x => psi (ev v x)) 1) (t1 : ‖t‖ < 1) (e : ‖b.val‖ * ‖t‖ ^ 2 = 1) {Φ : G k n → ℂ} {C R : ℝ} (hC : ∀ g, ‖Φ g‖ ≤ C)
    {t' : v.adicCompletion k} (t'0 : t' ≠ 0) (hL : HasLevelAlong v (finitePlaceEmbedding v) t' Φ) (hR : ‖b.val‖ ≤ R) (hΦ : ∀ z, ∀ κ ∈ PrincipalCongruenceSubgroup₉ v n t, κ.val = 1 + of z → ∀ g, Φ (g * finitePlaceEmbedding v κ) = Φ g * psi (ev v (b * (of z).trace)))
    {Ω : ℂ} (ce : ∀ g, Φ (g * finitePlaceEmbedding v (blockScalarDiagonal n b)) = Ω * Φ g) (g : G k n) (s : ℂ) (hs : (n + 1 : ℝ) / 2 < s.re) : LocalGodementJacquetZeta μ (finitePlaceEmbedding v) (fun x => TruncatedTraceCharacter₂ v n R (-x)) Φ s g =
      (muM μ n n).real (Metric.closedBall 0 ‖t‖⁻¹) * (Ω * Φ g * psi (ev v (-(n * b))) * exp ((s - (n + 1) / 2) * Real.log (‖b.val‖ ^ n))) := by
  have : ProperSpace (v.adicCompletion k) := (s_GodementJacquet_St_lcF k v).1
  have hB := adelic_analysis_basis_statement k
  have tp : 0 < ‖t‖ := (norm_nonneg _).lt_of_ne fun z => by simp [← z] at e
  have b0 : 0 < ‖b.val‖ := norm_pos_iff.2 b.ne_zero
  have hR' : 1 ≤ ‖t‖ * R := by nlinarith [mul_pos b0 tp]
  have : (muM μ n n).IsAddHaarMeasure := by
    have : (Measure.pi fun _ : Fin n => μ).IsAddHaarMeasure := inferInstance
    have : SigmaFinite (Measure.pi fun _ : Fin n => μ) := inferInstance
    exact Measure.pi.isAddHaarMeasure _
  set f : GL (Fin n) (v.adicCompletion k) → ℂ := fun y => Φ (g * finitePlaceEmbedding v y) with hf
  have fm : Measurable (ex0 f) := (zeta_integrand_integrable _ μ _ _ (s_GodementJacquet_St_lcF2 k v μ inferInstance) n 0).1 f
    (continuous_of_Lj_id hB t'0 fun κ hκ y => show Φ (g * finitePlaceEmbedding v (y * κ)) = Φ (g * finitePlaceEmbedding v y) by rw [map_mul, ← mul_assoc, hL κ hκ])
  have C0 : 0 ≤ C := (norm_nonneg _).trans (hC 1)
  have cd : Continuous fun x : Mx n (v.adicCompletion k) => (of x).det := Continuous.matrix_det (A := fun x => of x) continuous_id
  obtain ⟨A, hA⟩ := (isCompact_closedBall 0 R).exists_bound_of_continuousOn cd.continuousOn
  have hw : 0 ≤ (s - (n + 1) / 2).re := by simpa using hs.le
  generalize hw' : s - (n + 1) / 2 = w at hw
  set F : Mx n (v.adicCompletion k) → ℂ := fun x => ex0 f x * TruncatedTraceCharacter₂ v n R (-x) * exp (w * Real.log ‖(of x).det‖) with hF
  have it : Integrable F (muM μ n n) := by
    refine (integrableOn_iff_integrable_of_support_subset (s := Metric.closedBall 0 R) fun x hx => ?_).1
      (Measure.integrableOn_of_bounded (M := C * 1 * Real.exp (w.re * A)) (fin_bd μ Metric.isBounded_closedBall).ne (Measurable.aestronglyMeasurable ?_)
        ((ae_restrict_mem Metric.isClosed_closedBall.measurableSet).mono fun x hx => ?_))
    · by_contra c
      exact hx (by simp [hF, TruncatedTraceCharacter₂, show ¬‖x‖ ≤ R by simpa using c])
    · refine (fm.mul (Measurable.ite (measurableSet_le (by fun_prop) measurable_const) ?_ measurable_const)).mul ?_
      · exact ((chr_cont h).comp (Continuous.matrix_trace (A := fun x : Mx n (v.adicCompletion k) => of (-x)) continuous_neg)).measurable
      · exact (measurable_const.mul (measurable_ofReal.comp cd.norm.measurable.log)).cexp
    · rw [norm_mul, norm_mul, norm_exp, re_mul_ofReal]
      gcongr
      · unfold ex0; split_ifs; exacts [hC _, by simpa]
      · unfold TruncatedTraceCharacter₂; split_ifs; exacts [chi_le hB h _, by simp]
      · exact (Real.log_le_self (norm_nonneg _)).trans (hA x hx)
  set B : Mx n (v.adicCompletion k) := of.symm (b.val • 1) with hB'
  have Fi : ∀ x z, ∀ κ ∈ PrincipalCongruenceSubgroup₉ v n t, κ.val = 1 + of z → F (of.symm (of x * κ.val)) = F x * psi (ev v (of (B - x) * of z).trace) := fun x z κ hκ e => by
    have big := ((s_LocalZetaFunction_St_ball k v n _ 1 t R h t1.le (b0.trans_le hR)).2.1 hR').2.2.1
    have e1 : ex0 f (of.symm (of x * κ.val)) = ex0 f x * psi (ev v (b * (of z).trace)) := by
      rw [extendZero_mul_right]; unfold ex0; split_ifs
      · rw [← hΦ z κ hκ e, mul_assoc, ← map_mul]
      · simp
    have e2 : TruncatedTraceCharacter₂ v n R (-of.symm (of x * κ.val)) = TruncatedTraceCharacter₂ v n R (-x) * psi (ev v (-(of x * of z).trace)) := by
      unfold TruncatedTraceCharacter₂
      rw [norm_neg, norm_neg]
      by_cases c : ‖x‖ ≤ R
      · rw [ite_eq_left c, ite_eq_left (show ‖_‖ ≤ R from big x c κ hκ), ← h.add, e]
        exact congrArg (psi <| ev v ·) (show (-(of x * (1 + of z))).trace = (-of x).trace + _ by simp [mul_add, add_comm])
      · rw [ite_eq_right c, zero_mul, ite_eq_right fun c' => c ?_]
        have := big _ c' κ⁻¹ (kl_inv_mem hB hκ)
        rwa [show of.symm (of (of.symm (of x * κ.val)) * κ⁻¹.val) = x from (Tr κ).left_inv x] at this
    have e3 : (of (B - x) * of z).trace = b * (of z).trace + -(of x * of z).trace := by
      show ((b.val • 1 - of x) * of z).trace = _
      rw [sub_mul, smul_mul_assoc, one_mul, trace_sub, trace_smul, smul_eq_mul, sub_eq_add_neg]
    simp only [hF, Equiv.apply_symm_apply, e1, e2, e3, det_mul, norm_mul, det_kl hκ, mul_one]
    rw [h.add]; ring
  have mem : ∀ x, x ∈ Metric.closedBall B ‖t‖⁻¹ ↔ ‖t‖ * ‖B - x‖ ≤ 1 := fun x => by rw [mem_closedBall_iff_norm', ← le_div_iff₀' tp, one_div]
  have ms : MeasurableSet (Metric.closedBall B ‖t‖⁻¹) := Metric.isClosed_closedBall.measurableSet
  have z := integral_eq_zero_of_character_equivariant μ h (norm_pos_iff.1 tp) t1 (it.indicator ms.compl) B (fun x hx => Set.indicator_of_notMem (Set.notMem_compl_iff.2 ((mem x).2 hx)) _) fun x z κ hκ ez => by
    have : of.symm (of x * κ.val) ∈ Metric.closedBall B ‖t‖⁻¹ ↔ x ∈ Metric.closedBall B ‖t‖⁻¹ := by
      rw [mem, mem, ball_iff t1 e, ball_iff t1 e]
      refine ⟨fun ⟨y, hy, ey⟩ => ⟨y * κ⁻¹, (KlS hB (adelicAnalysis_aux_three_holds k n) v t).mul_mem hy (kl_inv_mem hB hκ), ?_⟩, fun ⟨y, hy, ey⟩ => ⟨y * κ, (KlS hB (adelicAnalysis_aux_three_holds k n) v t).mul_mem hy hκ, ?_⟩⟩
      · rw [Units.val_mul, ← smul_mul_assoc, ← ey, Equiv.apply_symm_apply, Units.mul_inv_cancel_right]
      · rw [Units.val_mul, ← smul_mul_assoc, ← ey, Equiv.apply_symm_apply]
    simp only [Set.indicator_apply, Set.mem_compl_iff, this]
    split_ifs
    · simp
    · exact Fi x z κ hκ ez
  have dv : (blockScalarDiagonal n b : GL (Fin n) (v.adicCompletion k)).val = b.val • 1 := by ext i j; simp [blockScalarDiagonal, diagonal_apply, one_apply]
  have FB : F B = Ω * Φ g * psi (ev v (-(n * b))) * exp (w * Real.log (‖b.val‖ ^ n)) := by
    have nB : ‖-B‖ ≤ R := by
      rw [norm_neg]
      refine (pi_norm_le_iff_of_nonneg (b0.le.trans hR)).2 fun i => (pi_norm_le_iff_of_nonneg (b0.le.trans hR)).2 fun j => ?_
      by_cases ij : i = j <;> simp [hB', one_apply, ij, hR, b0.le.trans hR]
    have e1 : ex0 f B = Ω * Φ g := by rw [hB', ← dv, Pairs.extendByZero_val]; exact ce g
    have e2 : (of (-B)).trace = -(n * b) := by show (-(b.val • (1 : Matrix (Fin n) (Fin n) _))).trace = _; simp [mul_comm]
    simp only [hF, e1, TruncatedTraceCharacter₂, ite_eq_left nB, e2]
    simp [hB']
  rw [integral_indicator ms.compl] at z
  rw [LocalGodementJacquetZeta, hw']
  show ∫ x, F x ∂_ = _
  rw [← integral_add_compl ms it, z, add_zero, setIntegral_congr_fun ms (g := fun _ => F B) fun x hx => ?_, setIntegral_const, FB, Measure.real, Measure.addHaar_closedBall_center]
  · rfl
  obtain ⟨κ, hκ, ek⟩ := (ball_iff t1 e x).1 ((mem x).1 hx)
  have := Fi B (of.symm (κ.val - 1)) κ hκ (by simp)
  rw [sub_self, show of B * κ.val = of x by rw [ek, hB', Equiv.apply_symm_apply, smul_mul_assoc, one_mul], show of (0 : Mx n (v.adicCompletion k)) = 0 from rfl,
    zero_mul, trace_zero, h.one 0 (by simp), mul_one] at this
  exact this

end GeneralLinearForms.OneLevel.Deep
