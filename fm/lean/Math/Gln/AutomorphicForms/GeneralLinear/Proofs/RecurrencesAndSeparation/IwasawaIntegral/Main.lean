import Gln.AutomorphicForms.GeneralLinear.Proofs.RecurrencesAndSeparation.IwasawaIntegral.TriangularBound

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

namespace GeneralLinearForms.Proofs₂.LocalIwasawaIntegral
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.RecurrencesAndSeparation GeneralLinearForms.LocalZetaFunction GeneralLinearForms.AdelicAnalysis GeneralLinearForms.Proofs₂.RecurrencesAndSeparation_Lib_kl GeneralLinearForms.Proofs₂.RecurrencesAndSeparation_Lib_klS GeneralLinearForms.Proofs₂.RecurrencesAndSeparation_Lib_loc GeneralLinearForms.Proofs₂.SchwartzBruhatInvariance GeneralLinearForms.Proofs₂.RecurrencesAndSeparation_Lib_avg GeneralLinearForms.Proofs₂.WhittakerZetaIntegral₂ GeneralLinearForms.Proofs₂.ClassAdmissibilityAction GeneralLinearForms.Proofs₂.RecurrenceCompactIntegrability

variable {k : Type} [Field k] [NumberField k] {n : ℕ} {v : Pl k}

theorem continuous_of_congruence_invariant (Bs : AdeleComponentProperties k) (C : AdelicGLComponentProperties k n) {t : v.adicCompletion k} (t0 : t ≠ 0) {Λ : GL (Fin n) (v.adicCompletion k) → ℂ} (hL : HasLevelAlong v (MonoidHom.id _) t Λ) : Continuous Λ := by
  refine IsLocallyConstant.continuous ((IsLocallyConstant.iff_eventually_eq _).2 fun y => ?_)
  have : (fun y' => y⁻¹ * y') ⁻¹' (KlS Bs C v t : Set (GL (Fin n) (v.adicCompletion k))) ∈ 𝓝 y :=
    (continuous_const.mul continuous_id).continuousAt.preimage_mem_nhds ((isOpen_congruenceSubgroup₄ Bs C v t0).mem_nhds (by simp [(KlS Bs C v t).one_mem]))
  filter_upwards [this] with y' hy'
  have e : y' = y * (y⁻¹ * y') := by group
  rw [e]
  exact hL _ hy' _

set_option maxHeartbeats 1000000 in
theorem main : AdelicAnalysis.St_bas → AdelicAnalysis.St_cmp → AdelicAnalysis.St_psi → GodementJacquet.AdicCompletionProperMeasure → GodementJacquet.St_lcF2 → GodementJacquet.St_lin → LocalZetaFunction.St_chr → GodementJacquet.ZetaIntegrandIntegrable → GodementJacquet.St_nu → GodementJacquet.BorelIwasawaIntegration → ConverseTheoremPreliminaries.St_f1 → ZetaIntegralFiniteDecomposition := by
  intro hb hc _ lcF lcF2 _ _ zi nu ibor _ k _ _ v μ hμ n t t0 Ψ hΨ
  have Bs := hb k
  have C := hc k n
  have pr : ProperSpace (v.adicCompletion k) := (lcF k v).1
  have Lc := lcF2 k v μ hμ
  have zi1 := ((zi (v.adicCompletion k) μ (KO v) (TsF _) Lc) n 0).1
  obtain ⟨t₁, t₁0, -, hfix⟩ := schwartzBruhat_biinvariant_congruence_subgroup Bs C v hΨ
  obtain ⟨t', t'0, le1, le2⟩ : ∃ t' : v.adicCompletion k, t' ≠ 0 ∧ ‖t'‖ ≤ ‖t‖ ∧ ‖t'‖ ≤ ‖t₁‖ := by
    by_cases h : ‖t‖ ≤ ‖t₁‖
    · exact ⟨t, t0, le_rfl, h⟩
    · exact ⟨t₁, t₁0, (not_le.1 h).le, le_rfl⟩
  have sub : ∀ {s : v.adicCompletion k}, ‖t'‖ ≤ ‖s‖ → ∀ κ ∈ PrincipalCongruenceSubgroup₉ v n t', κ ∈ PrincipalCongruenceSubgroup₉ v n s := fun h κ hκ => ⟨hκ.1, fun a b => (hκ.2 a b).trans h⟩
  obtain ⟨ν, hν⟩ := nu (v.adicCompletion k) n (KO v n) (Lc.cpt n).1
  obtain ⟨c, c0, hmap⟩ := (ibor (v.adicCompletion k) μ (KO v) (TsF _) Lc n).2 ν hν
  obtain ⟨ε, εs, ε1, ε2⟩ := exists_mean_of_relIndex_ne_zero (KO v n) (KlS Bs C v t') (congruenceSubgroup_relIndex_ne_zero Bs C v t'0 (Lc.cpt n).1)
  obtain ⟨R, hR⟩ := (show IsCompact (tsupport Ψ) from hΨ.2).exists_bound_of_continuousOn (f := fun x : Mx n (v.adicCompletion k) => x) continuous_id.continuousOn
  have R0 : 0 ≤ max R 0 := le_max_right _ _
  have supp : ∀ y ∈ KO v n, ∀ b : Tri n → v.adicCompletion k, b ∉ Metric.closedBall (0 : Tri n → v.adicCompletion k) (max R 0) → Ψ (of.symm (tri b * y.val)) = 0 := fun y hy b hb' => by
    by_contra h
    refine hb' ?_
    rw [mem_closedBall_zero_iff]
    exact tri_bd Bs C hy b R0 ((hR _ (subset_tsupport _ h)).trans (le_max_left _ _))
  have cc : (c : ℂ) ≠ 0 := by exact_mod_cast c0.ne'
  refine ⟨ε.support.card, fun i => (ε.support.equivFin.symm i).1, fun i b => (c : ℂ)⁻¹ * ε (ε.support.equivFin.symm i).1 * Ψ (of.symm (tri b * (ε.support.equivFin.symm i).1.val)), fun i => ⟨εs _ (ε.support.equivFin.symm i).2, ?_, ?_⟩, fun Λ ⟨CΛ, hCΛ⟩ hL s hs => ?_⟩
  · exact (hΨ.1.comp_continuous (continuous_triangular_mul _)).comp fun z => (c : ℂ)⁻¹ * ε (ε.support.equivFin.symm i).1 * z
  · refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : Tri n → v.adicCompletion k) (max R 0)) fun b hb' => ?_
    by_contra h
    exact hb' (by beta_reduce; rw [supp _ (εs _ (ε.support.equivFin.symm i).2) b h, mul_zero])
  · obtain ⟨w, hw⟩ : ∃ w : ℂ, w = s - (n + 1) / 2 := ⟨_, rfl⟩
    have w0 : 0 ≤ w.re := by
      rw [hw]
      have : ((n : ℂ) + 1) / 2 = (((n : ℝ) + 1) / 2 : ℝ) := by push_cast; rfl
      rw [this, Complex.sub_re, Complex.ofReal_re]; linarith
    have hL' : HasLevelAlong v (MonoidHom.id _) t' Λ := fun κ hκ g => hL κ (sub le1 κ hκ) g
    have cΛ := continuous_of_congruence_invariant Bs C t0 hL
    have mG := measurable_zetaIntegrand zi1 cΛ hΨ.1.continuous w
    obtain ⟨B, bG⟩ := exists_bound_zetaIntegrand hCΛ hΨ.1.continuous hΨ.2 w0
    have iG : Integrable (LocalZetaIntegrand₃ Λ Ψ w) (muM μ n n) := int_cpt (Measure.pi fun _ : Fin n => Measure.pi fun _ : Fin n => μ) mG (show IsCompact (tsupport Ψ) from hΨ.2) (isClosed_tsupport Ψ).measurableSet bG fun x hx => by
      unfold LocalZetaIntegrand₃; rw [image_eq_zero_of_notMem_tsupport hx]; simp
    have RI := fun {κ} (hκ : κ ∈ PrincipalCongruenceSubgroup₉ v n t') x => Gz_mul_right_of_mem_Kl Bs hL' (fun κ hκ x => (hfix κ (sub le2 κ hκ) x).2) w hκ x
    have key := iwasawa_integration_formula₂ μ ν hν hmap c0 mG bG iG ε εs ε1 fun b => ε2 _ fun z hz _ g => by
      beta_reduce
      have := RI hz (of.symm (tri b * g.val))
      rw [← this, Units.val_mul, ← Matrix.mul_assoc]
      rfl
    rw [zetaIntegral_eq_integral_localZetaIntegrand, ← hw]
    have e1 : ∫ x, LocalZetaIntegrand₃ Λ Ψ w x ∂muM μ n n = (c : ℂ)⁻¹ * ((c : ℂ) * ∫ x, LocalZetaIntegrand₃ Λ Ψ w x ∂muM μ n n) := by rw [← mul_assoc, inv_mul_cancel₀ cc, one_mul]
    rw [e1, key]
    have term : ∀ y ∈ ε.support, ∀ b : Tri n → v.adicCompletion k, ((∏ i : Fin n, ‖b (dgT i)‖ ^ i.val : ℝ) : ℂ) * (ε y * LocalZetaIntegrand₃ Λ Ψ w (of.symm (tri b * y.val))) =
        (c : ℂ) * (ex0 (fun g => Λ (g * y)) (of.symm (tri b)) * ((c : ℂ)⁻¹ * ε y * Ψ (of.symm (tri b * y.val))) * ∏ i : Fin n, exp ((w + i.val) * Real.log ‖b (dgT i)‖)) := fun y hy b => by
      have := triangular_integrand_pointwise_eq Bs Λ Ψ w (εs y hy) b
      rw [mul_left_comm, this]
      field_simp
    have cρ : Continuous fun b : Tri n → v.adicCompletion k => ((∏ i : Fin n, ‖b (dgT i)‖ ^ i.val : ℝ) : ℂ) :=
      Complex.continuous_ofReal.comp (continuous_finset_prod _ fun i _ => ((continuous_apply _).norm).pow _)
    obtain ⟨Bρ, hBρ⟩ := (isCompact_closedBall (0 : Tri n → v.adicCompletion k) (max R 0)).exists_bound_of_continuousOn cρ.continuousOn
    have ii : ∀ y ∈ ε.support, Integrable (fun b : Tri n → v.adicCompletion k => ((∏ i : Fin n, ‖b (dgT i)‖ ^ i.val : ℝ) : ℂ) * (ε y * LocalZetaIntegrand₃ Λ Ψ w (of.symm (tri b * y.val)))) (Measure.pi fun _ : Tri n => μ) := fun y hy => by
      have z0 : ∀ b ∉ Metric.closedBall (0 : Tri n → v.adicCompletion k) (max R 0), ((∏ i : Fin n, ‖b (dgT i)‖ ^ i.val : ℝ) : ℂ) * (ε y * LocalZetaIntegrand₃ Λ Ψ w (of.symm (tri b * y.val))) = 0 := fun b hb' => by
        unfold LocalZetaIntegrand₃; rw [supp y (εs y hy) b hb']; simp
      refine int_cpt _ (cρ.measurable.mul (measurable_const.mul (mG.comp (continuous_triangular_mul y).measurable))) (isCompact_closedBall (0 : Tri n → v.adicCompletion k) (max R 0)) Metric.isClosed_closedBall.measurableSet
        (C := max Bρ 0 * (‖ε y‖ * max B 0)) (fun b => ?_) z0
      by_cases hb' : b ∈ Metric.closedBall (0 : Tri n → v.adicCompletion k) (max R 0)
      · rw [norm_mul, norm_mul]
        exact mul_le_mul ((hBρ b hb').trans (le_max_left _ _)) (mul_le_mul_of_nonneg_left ((bG _).trans (le_max_left _ _)) (norm_nonneg _)) (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (le_max_right _ _)
      · rw [z0 b hb', norm_zero]
        exact mul_nonneg (le_max_right _ _) (mul_nonneg (norm_nonneg _) (le_max_right _ _))
    have e2 : ∀ b : Tri n → v.adicCompletion k, (∏ i : Fin n, ‖b (dgT i)‖ ^ i.val : ℝ) • ∑ y ∈ ε.support, ε y * LocalZetaIntegrand₃ Λ Ψ w (of.symm (tri b * y.val)) =
        ∑ y ∈ ε.support, ((∏ i : Fin n, ‖b (dgT i)‖ ^ i.val : ℝ) : ℂ) * (ε y * LocalZetaIntegrand₃ Λ Ψ w (of.symm (tri b * y.val))) := fun b => by
      rw [Complex.real_smul, Finset.mul_sum]
    simp only [e2]
    rw [integral_finset_sum _ ii, Finset.mul_sum]
    refine Eq.trans ?_ (Equiv.sum_comp ε.support.equivFin.symm (fun y : ε.support => TriangularZetaIntegral₂ μ (fun b => (c : ℂ)⁻¹ * ε y.1 * Ψ (of.symm (tri b * y.1.val))) (fun g => Λ (g * y.1)) s)).symm
    rw [← Finset.sum_coe_sort ε.support]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [integral_congr_ae (.of_forall fun b => term y.1 y.2 b), integral_const_mul, ← mul_assoc, inv_mul_cancel₀ cc, one_mul]
    unfold TriangularZetaIntegral₂
    rw [hw]

end GeneralLinearForms.Proofs₂.LocalIwasawaIntegral
