import Gln.AutomorphicForms.GeneralLinear.Proofs.LocalZetaFunction.Stability.CharacterBallIntegral

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.LocalZetaStability
open GeneralLinearForms.LocalZetaFunction GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.GodementJacquet
open GeneralLinearForms.Proofs₂.BigCellSupportInduction (chr_cont continuous_of_Lj_id)

variable {k : Type} [Field k] [NumberField k] {v : Pl k} {n : ℕ}

theorem core (hB : AdeleComponentProperties k) [ProperSpace (v.adicCompletion k)] (μ : Measure (v.adicCompletion k)) [μ.IsAddHaarMeasure] {χ : v.adicCompletion k → ℂ} {ρ : ℝ}
    (h : Chr χ ρ) {t : v.adicCompletion k} (t0 : t ≠ 0) (t1 : ‖t‖ < 1)
    (hmp : ∀ κ ∈ PrincipalCongruenceSubgroup₉ v n t, MeasurePreserving (Tr κ) (muM μ n n) (muM μ n n))
    {D : Set (Mx n (v.adicCompletion k))} (Db : Bornology.IsBounded D)
    (Ds : ∀ x ∈ D, ∀ κ ∈ PrincipalCongruenceSubgroup₉ v n t, of.symm (of x * κ.val) ∈ D) (Dl : ∀ x ∈ D, ρ < ‖t‖ * ‖x‖)
    (G : Mx n (v.adicCompletion k) → ℂ) (Gm : Measurable G) (B : ℝ) (GB : ∀ x, ‖G x‖ ≤ B)
    (Gi : ∀ x, ∀ κ ∈ PrincipalCongruenceSubgroup₉ v n t, G (of.symm (of x * κ.val)) = G x) (Dm : MeasurableSet D) :
    ∫ x in D, G x * χ (of x).trace ∂muM μ n n = 0 := by
  set m := muM μ n n with hm
  set Bt := Metric.closedBall (0 : Mx n (v.adicCompletion k)) ‖t‖ with hBt
  have tp : 0 < ‖t‖ := norm_pos_iff.2 t0
  haveI f1 : IsFiniteMeasure (m.restrict D) := ⟨by simpa using fin_bd μ Db⟩
  haveI f2 : IsFiniteMeasure (m.restrict Bt) := ⟨by simpa using fin_bd μ Metric.isBounded_closedBall⟩
  have s1 : ∀ z ∈ Bt, ∫ x in D, G x * χ (of x).trace * χ (of x * of z).trace ∂m = ∫ x in D, G x * χ (of x).trace ∂m := by
    intro z hz
    obtain ⟨κ, hκ, e⟩ := kap hB t1 z (by simpa [hBt] using hz)
    have := (hmp κ hκ).setIntegral_preimage_emb (Tr κ).measurableEmbedding (fun x => G x * χ (of x).trace) D
    have hp : (Tr κ) ⁻¹' D = D := by
      ext x
      refine ⟨fun hx => ?_, fun hx => Ds x hx κ hκ⟩
      have := Ds _ hx κ⁻¹ (kl_inv_mem hB hκ)
      rwa [show of.symm (of (Tr κ x) * κ⁻¹.val) = x from (Tr κ).left_inv x] at this
    rw [hp] at this
    rw [← this]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    show _ = G (of.symm (of x * κ.val)) * χ (of x * κ.val).trace
    rw [Gi x κ hκ, e, mul_add, mul_one, Matrix.trace_add, h.add]
    exact mul_assoc _ _ _
  have cc : Continuous fun p : Mx n (v.adicCompletion k) × Mx n (v.adicCompletion k) => χ (of p.2 * of p.1).trace := by
    refine (chr_cont h).comp ?_
    show Continuous fun p : Matrix (Fin n) (Fin n) (v.adicCompletion k) × Matrix (Fin n) (Fin n) (v.adicCompletion k) => (p.2 * p.1).trace
    exact (continuous_snd.matrix_mul continuous_fst).matrix_trace
  have c1 : Continuous fun x : Mx n (v.adicCompletion k) => χ (of x).trace := by
    refine (chr_cont h).comp ?_
    show Continuous fun p : Matrix (Fin n) (Fin n) (v.adicCompletion k) => p.trace
    exact continuous_id.matrix_trace
  have B0 : 0 ≤ B := (norm_nonneg _).trans (GB 0)
  have hint : Integrable (Function.uncurry fun (z x : Mx n (v.adicCompletion k)) => G x * χ (of x).trace * χ (of x * of z).trace) ((m.restrict Bt).prod (m.restrict D)) := by
    refine Integrable.of_bound (Measurable.aestronglyMeasurable ?_) B (Eventually.of_forall fun p => ?_)
    · exact ((Gm.comp measurable_snd).mul (c1.measurable.comp measurable_snd)).mul cc.measurable
    · show ‖G p.2 * χ (of p.2).trace * χ (of p.2 * of p.1).trace‖ ≤ B
      rw [norm_mul, norm_mul]
      calc _ ≤ B * 1 * 1 := mul_le_mul (mul_le_mul (GB _) (chi_le hB h _) (norm_nonneg _) B0) (chi_le hB h _) (norm_nonneg _) (by simpa using B0)
        _ = B := by ring
  have sw := integral_integral_swap hint
  rw [setIntegral_congr_fun Metric.isClosed_closedBall.measurableSet s1, setIntegral_const,
    setIntegral_congr_fun Dm (fun x hx => inner0 hB μ h t0 x (Dl x hx) (G x * χ (of x).trace))] at sw
  simp only [integral_zero, Complex.real_smul, mul_eq_zero, Complex.ofReal_eq_zero] at sw
  exact sw.resolve_left (vol_pos μ tp).ne'

theorem main : AdelicAnalysis.St_bas → GodementJacquet.St_lcF2 → GodementJacquet.St_lin → AdelicAnalysis.St_cmp → NumberFieldPlaces.St_q1 → GodementJacquet.AdicCompletionProperMeasure → GodementJacquet.ZetaIntegrandIntegrable → St_stab := by
  intro hbas hlc2 hlin _ _ hlc hzi k _ _ v n μ _ H _ j Φ χ ρ t Λ Λ' C hχ t0 t1 hL hC hΛ hΛ' β ⟨Bβ, hβ⟩ βm βi g
  haveI : ProperSpace (v.adicCompletion k) := (hlc k v).1
  have hB := hbas k
  have hmp : ∀ κ ∈ PrincipalCongruenceSubgroup₉ v n t, MeasurePreserving (Tr κ) (muM μ n n) (muM μ n n) := by
    intro κ hκ
    have hL := ((hlin (v.adicCompletion k) μ _ _ (hlc2 k v μ inferInstance)).2 n n).2.2.2 κ
    have hd : ‖κ.val.det‖ = 1 := by
      have := (((hbas k).nrm v κ.val.det).2.1 0).1 (by rw [GeneralLinearForms.Proofs₂.IntegralOperatorLevel₂.valued_det_maximalCompact_eq_one v κ hκ.1]; simp)
      simpa using this
    rw [hd] at hL
    simp only [inv_one, one_pow, ENNReal.ofReal_one, one_smul] at hL
    exact ⟨(Tr κ).continuous.measurable, hL⟩
  set f : GL (Fin n) (v.adicCompletion k) → ℂ := fun y => Φ (g * j y) with hf
  have fl : HasLevelAlong v (MonoidHom.id _) t f := fun κ hκ y => by
    show Φ (g * j (y * κ)) = Φ (g * j y)
    rw [map_mul, ← mul_assoc, hL κ hκ]
  have fm : Measurable (ex0 f) := ((hzi (v.adicCompletion k) μ _ _ (hlc2 k v μ inferInstance)) n 0).1 f (continuous_of_Lj_id hB t0 fl)
  have C0 : 0 ≤ C := (norm_nonneg _).trans (hC 1)
  have fb : ∀ x, ‖ex0 f x‖ ≤ C := fun x => by
    unfold ex0; split_ifs
    · exact hC _
    · simpa using C0
  set G : Mx n (v.adicCompletion k) → ℂ := fun x => ex0 f x * β x with hG
  have Gm : Measurable G := fm.mul βm
  have GB : ∀ x, ‖G x‖ ≤ C * Bβ := fun x => by
    rw [hG, norm_mul]; exact mul_le_mul (fb x) (hβ x) (norm_nonneg _) C0
  have Gi : ∀ x, ∀ κ ∈ PrincipalCongruenceSubgroup₉ v n t, G (of.symm (of x * κ.val)) = G x := fun x κ hκ => by
    show ex0 f (of.symm (of x * κ.val)) * β (of.symm (of x * κ.val)) = ex0 f x * β x
    rw [extendZero_mul_right, βi x κ hκ, show (fun y => f (y * κ)) = f from funext fun y => fl κ hκ y]
  have key : ∀ L L' : Set (Mx n (v.adicCompletion k)), Big t ρ L → Big t ρ L' → ∫ x in L \ L', G x * χ (of x).trace ∂muM μ n n = 0 := by
    intro L L' hL hL'
    refine core hB μ hχ t0 t1 hmp (hL.2.1.subset Set.diff_subset) (fun x hx κ hκ => ⟨hL.2.2.1 x hx.1 κ hκ, fun hh => hx.2 ?_⟩)
      (fun x hx => not_le.1 fun hh => hx.2 (hL'.2.2.2 x hh)) G Gm _ GB Gi (hL.1.diff hL'.1)
    have := hL'.2.2.1 _ hh κ⁻¹ (kl_inv_mem hB hκ)
    rwa [show of.symm (of (of.symm (of x * κ.val)) * κ⁻¹.val) = x from (Tr κ).left_inv x] at this
  have c1 : Continuous fun x : Mx n (v.adicCompletion k) => χ (of x).trace := by
    refine (chr_cont hχ).comp ?_
    show Continuous fun p : Matrix (Fin n) (Fin n) (v.adicCompletion k) => p.trace
    exact continuous_id.matrix_trace
  have io : ∀ L L' : Set (Mx n (v.adicCompletion k)), Big t ρ L → Big t ρ L' →
      LocalMatrixIntegral μ j (fun x => TruncatedTraceCharacter χ L x * β x) Φ g = ∫ x in L ∩ L', G x * χ (of x).trace ∂muM μ n n := by
    intro L L' hL hL'
    haveI f1 : IsFiniteMeasure ((muM μ n n).restrict L) := ⟨by simpa using fin_bd μ hL.2.1⟩
    have hi : IntegrableOn (fun x => G x * χ (of x).trace) L (muM μ n n) := by
      refine Integrable.of_bound (Gm.mul c1.measurable).aestronglyMeasurable (C * Bβ) (Eventually.of_forall fun x => ?_)
      rw [norm_mul]
      calc _ ≤ C * Bβ * 1 := mul_le_mul (GB x) (chi_le hB hχ _) (norm_nonneg _) ((norm_nonneg _).trans (GB x))
        _ = _ := mul_one _
    have := integral_inter_add_diff hL'.1 hi
    rw [key L L' hL hL', add_zero] at this
    rw [this, ← integral_indicator hL.1]
    unfold LocalMatrixIntegral
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    show ex0 f x * (TruncatedTraceCharacter χ L x * β x) = _
    unfold TruncatedTraceCharacter
    by_cases hx : x ∈ L
    · rw [Set.indicator_of_mem hx, if_pos hx]; ring
    · rw [Set.indicator_of_notMem hx, if_neg hx]; ring
  rw [io Λ Λ' hΛ hΛ', io Λ' Λ hΛ' hΛ, Set.inter_comm]

end GeneralLinearForms.Proofs₂.LocalZetaStability
