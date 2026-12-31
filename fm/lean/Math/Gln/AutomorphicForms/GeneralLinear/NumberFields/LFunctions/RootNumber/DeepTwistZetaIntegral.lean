import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.RootNumber.RamifiedCharacters

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical Topology

noncomputable section
namespace GeneralLinearForms.EpsilonFactors₂.DeepTwists
open GeneralLinearForms.LocalZetaFunction GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.Main.Top GeneralLinearForms.Proofs₂.LocalZetaStability
open GeneralLinearForms.Proofs₂.BigCellSupportInduction (chr_cont continuous_of_Lj_id)
open GeneralLinearForms.Proofs₂.DeepTwistGaussSums (det_near nrm_one)

variable {k : Type} [Field k] [NumberField k] {v : Pl k} {n : ℕ} (μ : Measure (v.adicCompletion k)) [μ.IsAddHaarMeasure] {ρ : ℝ} {t : v.adicCompletion k}

theorem det_kl {κ} (hκ : κ ∈ PrincipalCongruenceSubgroup₉ v n t) : ‖κ.val.det‖ = 1 := (Proofs₂.CuspFormsOnGL1.val_one (adelic_analysis_basis_statement k) _).1 (Proofs₂.IntegralOperatorLevel₂.valued_det_maximalCompact_eq_one v κ hκ.1)

theorem integral_eq_zero_of_character_equivariant {χ : v.adicCompletion k → ℂ} (h : Chr χ ρ) (t0 : t ≠ 0) (t1 : ‖t‖ < 1) {F : Mx n (v.adicCompletion k) → ℂ} (hF : Integrable F (muM μ n n)) (B : Mx n (v.adicCompletion k))
    (Fl : ∀ x, ‖t‖ * ‖B - x‖ ≤ ρ → F x = 0) (Fi : ∀ x z, ∀ κ ∈ PrincipalCongruenceSubgroup₉ v n t, κ.val = 1 + of z → F (of.symm (of x * κ.val)) = F x * χ (of (B - x) * of z).trace) : ∫ x, F x ∂muM μ n n = 0 := by
  haveI : ProperSpace (v.adicCompletion k) := (s_GodementJacquet_St_lcF k v).1
  have hB := adelic_analysis_basis_statement k
  haveI : SFinite (muM μ n n) := by unfold muM; infer_instance
  set m := muM μ n n with hm
  set Bt := Metric.closedBall (0 : Mx n (v.adicCompletion k)) ‖t‖ with hBt
  haveI f2 : IsFiniteMeasure (m.restrict Bt) := ⟨by simpa using fin_bd μ Metric.isBounded_closedBall⟩
  have s1 : ∀ z ∈ Bt, ∫ x, F x * χ (of (B - x) * of z).trace ∂m = ∫ x, F x ∂m := fun z hz => by
    obtain ⟨κ, hκ, e⟩ := kap hB t1 z (by simpa [hBt] using hz)
    have hL := ((s_GodementJacquet_St_lin _ μ _ _ (s_GodementJacquet_St_lcF2 k v μ inferInstance)).2 n n).2.2.2 κ
    simp only [det_kl hκ, inv_one, one_pow, ENNReal.ofReal_one, one_smul] at hL
    rw [← (⟨(Tr κ).continuous.measurable, hL⟩ : MeasurePreserving (Tr κ) m m).integral_comp (Tr κ).measurableEmbedding F]
    exact integral_congr_ae (Eventually.of_forall fun x => (Fi x z κ hκ e).symm)
  have cc : Continuous fun p : Mx n (v.adicCompletion k) × Mx n (v.adicCompletion k) => χ (of (B - p.2) * of p.1).trace :=
    (chr_cont h).comp (Continuous.matrix_mul (A := fun p : Mx n _ × Mx n (v.adicCompletion k) => of (B - p.2)) (B := fun p => of p.1) (show Continuous fun p : _ × Mx n _ => B - p.2 by fun_prop) continuous_fst).matrix_trace
  have sw := integral_integral_swap (f := fun z x => F x * χ (of (B - x) * of z).trace)
    ((hF.comp_snd (m.restrict Bt)).mul_bdd cc.aestronglyMeasurable (Eventually.of_forall fun p => chi_le hB h _))
  rw [setIntegral_congr_fun Metric.isClosed_closedBall.measurableSet s1, setIntegral_const, integral_congr_ae (f := fun x => ∫ z in Bt, _ ∂m) (g := 0) (Eventually.of_forall fun x => by
    rcases le_or_gt (‖t‖ * ‖B - x‖) ρ with l | l
    · simp [Fl x l]
    · exact inner0 hB μ h t0 _ l _)] at sw
  simpa [(vol_pos μ (norm_pos_iff.2 t0)).ne', hm, hBt] using sw

theorem zt (h : Chr (fun x => psi (ev v x)) ρ) (t0 : t ≠ 0) (t1 : ‖t‖ < 1) {Φ : G k n → ℂ} {C R : ℝ} (hC : ∀ g, ‖Φ g‖ ≤ C) {t' ϖ b : v.adicCompletion k} (t'0 : t' ≠ 0) (hL : HasLevelAlong v (finitePlaceEmbedding v) t' Φ)
    (ϖ1 : ‖ϖ‖ < 1) (hb : ρ ≤ ‖t‖ * (‖b‖ * ‖ϖ‖)) (hR : ρ ≤ ‖t‖ * R) (hΦ : ∀ z, ∀ κ ∈ PrincipalCongruenceSubgroup₉ v n t, κ.val = 1 + of z → ∀ g, Φ (g * finitePlaceEmbedding v κ) = Φ g * psi (ev v (b * (of z).trace))) (g : G k n) :
    ∃ c : ℂ, ∀ s : ℂ, (n + 1 : ℝ) / 2 < s.re → LocalGodementJacquetZeta μ (finitePlaceEmbedding v) (fun x => TruncatedTraceCharacter₂ v n R (-x)) Φ s g = c * exp ((s - (n + 1) / 2) * Real.log (‖b‖ ^ n)) := by
  haveI : ProperSpace (v.adicCompletion k) := (s_GodementJacquet_St_lcF k v).1
  have hB := adelic_analysis_basis_statement k
  have tp := norm_pos_iff.2 t0
  have b0 : b * ϖ ≠ 0 := fun e => by rw [← norm_mul b, e] at hb; simpa using h.pos.trans_le hb
  set f : GL (Fin n) (v.adicCompletion k) → ℂ := fun y => Φ (g * finitePlaceEmbedding v y) with hf
  have fm : Measurable (ex0 f) := (zeta_integrand_integrable _ μ _ _ (s_GodementJacquet_St_lcF2 k v μ inferInstance) n 0).1 f
    (continuous_of_Lj_id hB t'0 fun κ hκ y => show Φ (g * finitePlaceEmbedding v (y * κ)) = Φ (g * finitePlaceEmbedding v y) by rw [map_mul, ← mul_assoc, hL κ hκ])
  have C0 : 0 ≤ C := (norm_nonneg _).trans (hC 1)
  have cd : Continuous fun x : Mx n (v.adicCompletion k) => (of x).det := Continuous.matrix_det (A := fun x => of x) continuous_id
  obtain ⟨A, hA⟩ := (isCompact_closedBall 0 R).exists_bound_of_continuousOn cd.continuousOn
  have it : ∀ w : ℂ, 0 ≤ w.re → Integrable (fun x => ex0 f x * TruncatedTraceCharacter₂ v n R (-x) * exp (w * Real.log ‖(of x).det‖)) (muM μ n n) := fun w hw => by
    refine (integrableOn_iff_integrable_of_support_subset (s := Metric.closedBall 0 R) fun x hx => ?_).1
      (Measure.integrableOn_of_bounded (M := C * 1 * Real.exp (w.re * A)) (fin_bd μ Metric.isBounded_closedBall).ne (Measurable.aestronglyMeasurable ?_)
        ((ae_restrict_mem Metric.isClosed_closedBall.measurableSet).mono fun x hx => ?_))
    · by_contra c
      exact hx (by simp [TruncatedTraceCharacter₂, show ¬‖x‖ ≤ R by simpa using c])
    · refine (fm.mul (Measurable.ite (measurableSet_le (by fun_prop) measurable_const) ?_ measurable_const)).mul ?_
      · exact ((chr_cont h).comp (Continuous.matrix_trace (A := fun x : Mx n (v.adicCompletion k) => of (-x)) continuous_neg)).measurable
      · exact (measurable_const.mul (measurable_ofReal.comp cd.norm.measurable.log)).cexp
    · rw [norm_mul, norm_mul, norm_exp, re_mul_ofReal]
      gcongr
      · unfold ex0; split_ifs; exacts [hC _, by simpa]
      · unfold TruncatedTraceCharacter₂; split_ifs; exacts [chi_le hB h _, by simp]
      · exact (Real.log_le_self (norm_nonneg _)).trans (hA x hx)
  refine ⟨∫ x, ex0 f x * TruncatedTraceCharacter₂ v n R (-x) * exp (0 * Real.log ‖(of x).det‖) ∂muM μ n n, fun s hs => ?_⟩
  have i1 := it (s - (n + 1) / 2) (by simpa using hs.le)
  have i2 := (it 0 le_rfl).mul_const (exp ((s - (n + 1) / 2) * Real.log (‖b‖ ^ n)))
  rw [← integral_mul_const, ← sub_eq_zero]
  refine (integral_sub i1 i2).symm.trans (integral_eq_zero_of_character_equivariant μ h t0 t1 (i1.sub i2) (of.symm (b • 1)) (fun x hx => ?_) fun x z κ hκ e => ?_)
  · have b0' := left_ne_zero_of_mul b0
    have := nrm_one _ ((det_near hB v ϖ (right_ne_zero_of_mul b0) ϖ1.le (b⁻¹ • x) fun i j => by
      have := (norm_le_pi_norm _ j).trans ((norm_le_pi_norm _ i).trans (le_of_mul_le_mul_left (hx.trans hb) tp))
      rw [← inv_mul_le_iff₀ (norm_pos_iff.2 b0'), ← norm_inv, ← norm_mul, ← norm_neg] at this
      convert this using 2
      simp [mul_sub, b0']).trans_lt ϖ1)
    rw [show of (b⁻¹ • x) = b⁻¹ • of x from rfl, det_smul, norm_mul, norm_pow, Fintype.card_fin, norm_inv, inv_pow, inv_mul_eq_one₀ (pow_ne_zero _ (norm_ne_zero_iff.2 b0'))] at this
    simp [← this]
  · have big := ((s_LocalZetaFunction_St_ball k v n _ ρ t R h t1.le (pos_of_mul_pos_right (h.pos.trans_le hR) tp.le)).2.1 hR).2.2.1
    have e1 : ex0 f (of.symm (of x * κ.val)) = ex0 f x * psi (ev v (b * (of z).trace)) := by
      rw [extendZero_mul_right]; unfold ex0; split_ifs
      · rw [← hΦ z κ hκ e, mul_assoc, ← map_mul]
      · simp
    have e2 : TruncatedTraceCharacter₂ v n R (-of.symm (of x * κ.val)) = TruncatedTraceCharacter₂ v n R (-x) * psi (ev v (-(of x * of z).trace)) := by
      unfold TruncatedTraceCharacter₂
      rw [norm_neg, norm_neg]
      by_cases c : ‖x‖ ≤ R
      · rw [if_pos c, if_pos (show ‖_‖ ≤ R from big x c κ hκ), ← h.add, e]
        exact congrArg (psi <| ev v ·) (show (-(of x * (1 + of z))).trace = (-of x).trace + _ by simp [mul_add, add_comm])
      · rw [if_neg c, zero_mul, if_neg fun c' => c ?_]
        have := big _ c' κ⁻¹ (kl_inv_mem hB hκ)
        rwa [show of.symm (of (of.symm (of x * κ.val)) * κ⁻¹.val) = x from (Tr κ).left_inv x] at this
    have e3 : (of (of.symm (b • 1) - x) * of z).trace = b * (of z).trace + -(of x * of z).trace := by
      show ((b • 1 - of x) * of z).trace = _
      rw [sub_mul, smul_mul_assoc, one_mul, trace_sub, trace_smul, smul_eq_mul, sub_eq_add_neg]
    simp only [Pi.sub_apply, Equiv.apply_symm_apply, e1, e2, e3, det_mul, norm_mul, det_kl hκ, mul_one]
    rw [h.add]; ring

end GeneralLinearForms.EpsilonFactors₂.DeepTwists
