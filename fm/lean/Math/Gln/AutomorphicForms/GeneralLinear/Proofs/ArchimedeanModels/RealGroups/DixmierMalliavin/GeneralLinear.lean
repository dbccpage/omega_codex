import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanModels.RealGroups.DixmierMalliavin.InvariantDensity

open NumberField Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate Topology SchwartzMap ContDiff

noncomputable section
namespace GeneralLinearForms.Proofs₂.DixmierMalliavinGeneralLinear
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanParameters GeneralLinearForms.ArchimedeanModels
open GeneralLinearForms.Proofs₂.MatrixDerivatives

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}

theorem bound (K : Set (Mx n 𝕜)) (hc : IsCompact K) (hK : K ⊆ U n 𝕜) : ∃ ρ : ℝ, ∀ x : GL (Fin n) 𝕜, vl x ∈ K → HasEntriesBoundedBy ρ x := by
  have h1 : ContinuousOn (fun y : Mx n 𝕜 => (y, (fun a b => (Matrix.of y)⁻¹ a b : Mx n 𝕜))) K :=
    continuousOn_id.prodMk (continuousOn_pi.2 fun a => continuousOn_pi.2 fun b => ((contDiffOn_matrix_inv_entry₂ a b).continuousOn).mono hK)
  obtain ⟨C, hC⟩ := hc.exists_bound_of_continuousOn h1
  refine ⟨C, fun x hx a b => ⟨?_, ?_⟩⟩
  · exact ((norm_le_pi_norm (vl x a) b).trans (norm_le_pi_norm (vl x) a)).trans ((le_max_left _ _).trans (hC _ hx))
  · have e : x.inv a b = (fun a b => (Matrix.of (vl x))⁻¹ a b : Mx n 𝕜) a b := by
      show (x⁻¹).val a b = (x.val)⁻¹ a b
      rw [Matrix.coe_units_inv]
    rw [e]
    exact ((norm_le_pi_norm ((fun a b => (Matrix.of (vl x))⁻¹ a b : Mx n 𝕜) a) b).trans (norm_le_pi_norm (fun a b => (Matrix.of (vl x))⁻¹ a b : Mx n 𝕜) a)).trans
      ((le_max_right _ _).trans (hC _ hx))

theorem exB (G c : Mx n 𝕜 → ℂ) (F : GL (Fin n) 𝕜 → ℂ) (y : Mx n 𝕜) :
    ex0 (fun x : GL (Fin n) 𝕜 => G (vl x) * c (vl x) * detModulusPow (vl x) * F x) y = G y * (c y * detModulusPow y) * ex0 F y := by
  by_cases hy : y ∈ U n 𝕜
  · obtain ⟨x, rfl⟩ := exists_toMatrix_eq_of_mem hy
    rw [extendZero_apply_toMatrix, extendZero_apply_toMatrix]; ring
  · rw [extendByZero_of_notMem_invertible _ hy, extendByZero_of_notMem_invertible _ hy, mul_zero]

theorem main : LaplacianPowerFundamentalSolution → DixmierMalliavinFactorisation₂ := by
  intro hA 𝕜 _ _ _ μ n hSD
  have := hSD.1
  have := FiniteDimensional.proper_rclike 𝕜 𝕜
  have hHaar : (muM μ n n).IsAddHaarMeasure := by
    unfold muM
    have : (Measure.pi fun _ : Fin n => μ).IsAddHaarMeasure := inferInstance
    have : SigmaFinite (Measure.pi fun _ : Fin n => μ) := inferInstance
    infer_instance
  obtain ⟨r, hr, hrU⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (U_open.mem_nhds (mem_U (1 : GL (Fin n) 𝕜)))
  set K : Set (Mx n 𝕜) := Metric.closedBall (vl 1) r with hKdef
  have hKc : IsCompact K := isCompact_closedBall _ _
  obtain ⟨ρ, hρ⟩ := bound K hKc hrU
  refine ⟨ρ, fun N => ?_⟩
  obtain ⟨χ, hχ1, -, hχ3, -, hχ5⟩ := exists_contDiff_tsupport_subset (n := ⊤) (Metric.closedBall_mem_nhds (vl (1 : GL (Fin n) 𝕜)) hr)
  have hc0 : Good K (fun y => (χ y : ℂ)) :=
    ⟨Complex.ofRealCLM.contDiff.comp hχ3, (tsupport_comp_subset (g := fun t : ℝ => (t : ℂ)) Complex.ofReal_zero χ).trans hχ1⟩
  obtain ⟨d, m, e, G, hG, hform⟩ := hA (Mx n 𝕜) (muM μ n n) hHaar (vl 1) N
  have hT0 : IsSupportedDifferentialOperator K (fun f y => (χ y : ℂ) * ex0 (wordDerivative [] f) y) := IsSupportedDifferentialOperator.single hc0 []
  have hTs := fun {f : GL (Fin n) 𝕜 → ℂ} (hf : Sm f) => hT0.smooth hrU hKc.isClosed hf
  obtain ⟨S, b, h1, h2⟩ := hT0.iter hrU e m
  have hgm := fun w => Good.mul U_open hrU le_rfl (h1 w) (contDiffOn_detModulusPow (𝕜 := 𝕜) (n := n))
  have hex : ∀ w, ex0 (fun x : GL (Fin n) 𝕜 => G (vl x) * b w (vl x) * detModulusPow (vl x)) = fun y => G y * (b w y * detModulusPow y) := by
    intro w; funext y
    by_cases hy : y ∈ U n 𝕜
    · obtain ⟨x, rfl⟩ := exists_toMatrix_eq_of_mem hy
      rw [extendZero_apply_toMatrix]; ring
    · rw [extendByZero_of_notMem_invertible _ hy, ((h1 w).ev hrU hy).eq_of_nhds]; simp
  refine ⟨S, fun w x => G (vl x) * b w (vl x) * detModulusPow (vl x), fun w _ => ⟨?_, ?_, ?_⟩, fun f hf g => ?_⟩
  · rw [hex w]
    have hs : tsupport (fun y => G y * (b w y * detModulusPow y)) ⊆ K := (tsupport_mul_subset_right (f := G) (g := fun y => b w y * detModulusPow y)).trans (hgm w).2
    refine ⟨hG.continuous.mul (hgm w).1.continuous, hKc.of_isClosed_subset (isClosed_tsupport _) hs, fun y hy => ?_⟩
    exact (Matrix.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 (hrU (hs hy)))
  · rw [hex w]
    exact hG.mul ((hgm w).1.of_le (by exact_mod_cast le_top))
  · intro x hx
    refine hρ x ((h1 w).2 (subset_tsupport _ ?_))
    intro h0
    apply hx
    beta_reduce
    rw [show b w (vl x) = 0 from h0]; simp
  · have hfg := smoothGL_translate_left hf g
    have h3 := hform _ (hTs hfg).1 (hKc.of_isClosed_subset (isClosed_tsupport _) (hTs hfg).2)
    have h4 : ((χ (vl 1) : ℝ) : ℂ) * ex0 (wordDerivative [] fun x => f (g * x)) (vl 1) = f g := by
      rw [hχ5, extendZero_apply_toMatrix]
      show ((1 : ℝ) : ℂ) * f (g * 1) = f g
      simp
    rw [h4] at h3
    rw [h3]
    have h5 : ∀ y, G y * ((LpF e)^[m] (fun y => (χ y : ℂ) * ex0 (wordDerivative [] fun x => f (g * x)) y)) y = ∑ w ∈ S, G y * (b w y * ex0 (wordDerivative w fun x => f (g * x)) y) := by
      intro y
      have h6 := h2 _ hfg y
      beta_reduce at h6
      rw [h6, Finset.mul_sum]
    simp only [h5]
    rw [integral_finset_sum]
    · refine Finset.sum_congr rfl fun w _ => ?_
      unfold GeneralLinearIntegral
      refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
      beta_reduce
      rw [exB G (b w), wdk_comp_mul_left]
      by_cases hy : y ∈ U n 𝕜
      · have := detModulusPow_ne_zero hy
        show _ = _ / detModulusPow y
        field_simp
      · rw [extendByZero_of_notMem_invertible _ hy]; simp
    · intro w _
      have hq := Good.mul U_open hrU le_rfl (h1 w) ((smooth_iff_contDiffOn_extendZero _).1 (smoothGL_wordDeriv hfg w))
      refine (hG.continuous.mul hq.1.continuous).integrable_of_hasCompactSupport ?_
      exact hKc.of_isClosed_subset (isClosed_tsupport _) ((tsupport_mul_subset_right (f := G) (g := fun y => b w y * ex0 (wordDerivative w fun x => f (g * x)) y)).trans hq.2)

end GeneralLinearForms.Proofs₂.DixmierMalliavinGeneralLinear
