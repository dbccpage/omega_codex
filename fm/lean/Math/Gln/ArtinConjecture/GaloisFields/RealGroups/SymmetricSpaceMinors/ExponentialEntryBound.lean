import Gln.ArtinConjecture.GaloisFields.RealGroups.SymmetricSpaceMinors.MinorProductContinuous
import Gln.ArtinConjecture.GaloisFields.RealGroups.SymmetricSpaceMinors.EntireConstantOnReals
import Gln.ArtinConjecture.GaloisFields.Statements.SymmetricSpaceMinors.ExponentialPoints
set_option autoImplicit false
set_option maxHeartbeats 800000
open Matrix MeasureTheory
open scoped ComplexOrder
noncomputable section
namespace ArtinGaloisProofs.ka3
open ArtinGalois.KA
variable {N : ℕ}

theorem exp_entry_bound (X : Matrix (Fin N) (Fin N) ℂ) (R : ℝ) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ s : ℂ, ‖s‖ ≤ R → ∀ i j, ‖NormedSpace.exp (s • X) i j‖ ≤ B := by
  have hc : Continuous (fun s : ℂ => ∑ i, ∑ j, ‖NormedSpace.exp (s • X) i j‖) :=
    continuous_finsetSum _ (fun i _ => continuous_finsetSum _
      (fun j _ => (exp_entry_diff X i j).continuous.norm))
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0:ℂ) R).exists_bound_of_continuousOn hc.continuousOn
  refine ⟨max C 1, le_max_right _ _, fun s hs i j => ?_⟩
  have h1 := hC s (by rw [Metric.mem_closedBall, dist_zero_right]; exact hs)
  have h2 := entry_le_mnorm (NormedSpace.exp (s • X)) i j
  unfold entrywiseNorm at h2
  rw [Real.norm_eq_abs] at h1
  exact h2.trans ((le_abs_self _).trans (h1.trans (le_max_left _ _)))

theorem ggH (Y : Matrix (Fin N) (Fin N) ℝ) (hY : Yᵀ = -Y) (u : Matrix (Fin N) (Fin N) ℂ)
    (hu : u ∈ Matrix.unitaryGroup (Fin N) ℂ) :
    (NormedSpace.exp (aY Y) * u) * (NormedSpace.exp (aY Y) * u)ᴴ =
      NormedSpace.exp (aY Y) * NormedSpace.exp (aY Y) := by
  have hu' : u * uᴴ = 1 := by
    have := Matrix.mem_unitaryGroup_iff.1 hu; rwa [star_eq_conjTranspose] at this
  rw [conjTranspose_mul, conjTranspose_exp_hermitian_of_skew Y hY, Matrix.mul_assoc, ← Matrix.mul_assoc u uᴴ, hu',
    Matrix.one_mul]

theorem norm_oC_apply_le_one (o : Matrix.orthogonalGroup (Fin N) ℝ) (i j : Fin N) : ‖orthogonalToComplexMatrix₂ o i j‖ ≤ 1 := by
  simp only [orthogonalToComplexMatrix₂, map_apply, Complex.coe_algebraMap, Complex.norm_real]
  exact entry_le_one (𝕜 := ℝ) _ o.2 i j

theorem continuous_oC_apply (i j : Fin N) : Continuous (fun o : Matrix.orthogonalGroup (Fin N) ℝ => orthogonalToComplexMatrix₂ o i j) :=
  Complex.continuous_ofReal.comp ((continuous_apply j).comp ((continuous_apply i).comp
    continuous_subtype_val))

theorem det_oC_ne_zero (o : Matrix.orthogonalGroup (Fin N) ℝ) : (orthogonalToComplexMatrix₂ o).det ≠ 0 := by
  intro h; have := norm_det_orthogonal_complexify o; rw [h, norm_zero] at this; exact zero_ne_one this

theorem main (l : Fin N → ℤ) (κ : ℕ) (hN : 0 < N) (hκ : 1 ≤ κ)
    (hgap : ∀ i j : Fin N, i < j → (κ : ℤ) ≤ l j - l i)
    (μ : Measure (Matrix.orthogonalGroup (Fin N) ℝ)) [IsProbabilityMeasure μ] [μ.IsMulRightInvariant]
    (Y : Matrix (Fin N) (Fin N) ℝ) (hY : Yᵀ = -Y) (u : Matrix (Fin N) (Fin N) ℂ)
    (hu : u ∈ Matrix.unitaryGroup (Fin N) ℂ) :
    ‖∫ o, vec l (orthogonalToComplexMatrix₂ o * (NormedSpace.exp (aY Y) * u)) ∂μ‖ ≤
      (∏ j : Fin N, ((N.factorial : ℝ) * (N:ℝ) ^ N) ^ (ee l j).natAbs) * ((N:ℝ) ^ 6) ^ (κ:ℝ) *
        entrywiseNorm ((NormedSpace.exp (aY Y) * u)⁻¹ * (NormedSpace.exp (aY Y) * u).map (starRingEnd ℂ)) ^
          (-(κ:ℝ)) := by
  have hgap1 : ∀ i j : Fin N, i < j → (1:ℤ) ≤ l j - l i :=
    fun i j h => le_trans (by exact_mod_cast hκ) (hgap i j h)
  set E := NormedSpace.exp (aY Y) with hE
  set g := E * u with hg
  have hg0 : g.det ≠ 0 := by
    intro h0
    have := det_h Y u 1 hu
    rw [det_mul, ← hg, h0, mul_zero, norm_zero] at this
    exact zero_ne_one this
  have hP : ∀ o : Matrix.orthogonalGroup (Fin N) ℝ, ((orthogonalToComplexMatrix₂ o * g) * (orthogonalToComplexMatrix₂ o * g)ᴴ).PosDef ∧
      ((orthogonalToComplexMatrix₂ o * g) * (orthogonalToComplexMatrix₂ o * g)ᴴ) * ((orthogonalToComplexMatrix₂ o * g) * (orthogonalToComplexMatrix₂ o * g)ᴴ).map (starRingEnd ℂ) = 1 ∧
      ((orthogonalToComplexMatrix₂ o * g) * (orthogonalToComplexMatrix₂ o * g)ᴴ).det = 1 := by
    intro o
    refine ⟨posDef_mul_conjTranspose_cartan Y u o hu, ?_, det_p Y u o hu⟩
    rw [hhH Y u o hY hu, map_conj_oC_mul_exp_sq_mul_conjTranspose, conj_exp_sq_mul_conj_exp_neg_sq_eq_one]
  have hpos : ∀ (o : Matrix.orthogonalGroup (Fin N) ℝ) (j : Fin N),
      0 < (dMin ((orthogonalToComplexMatrix₂ o * g) * (orthogonalToComplexMatrix₂ o * g)ᴴ) j.val j.isLt.le).re := by
    intro o j
    rw [dMin_eq]
    have := one_le_f _ (hP o).1 (hP o).2.1 (hP o).2.2 j.val
    linarith
  have hgent : ∀ i j, ‖g i j‖ ≤ entrywiseNorm g + 1 := fun i j => by linarith [entry_le_mnorm g i j]
  have hmn0 : 0 ≤ entrywiseNorm g := Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => norm_nonneg _))
  set F : ℂ → Matrix.orthogonalGroup (Fin N) ℝ → ℂ := fun t o =>
    qq l (orthogonalToComplexMatrix₂ o * NormedSpace.exp (t • cY Y) * g) * MinorPowerFactor l (orthogonalToComplexMatrix₂ o * g) with hF
  have hreal : ∀ t : ℝ, ∫ o, F t o ∂μ = ∫ o, vec l (orthogonalToComplexMatrix₂ o * g) ∂μ := by
    intro t
    let k : Matrix.orthogonalGroup (Fin N) ℝ := ⟨NormedSpace.exp (t • Y), orth_exp Y hY t⟩
    rw [← integral_right μ (fun o => vec l (orthogonalToComplexMatrix₂ o * g)) k]
    refine integral_congr_ae (Filter.Eventually.of_forall (fun o => ?_))
    have hk : orthogonalToComplexMatrix₂ (o * k) = orthogonalToComplexMatrix₂ o * NormedSpace.exp ((t:ℂ) • cY Y) := by
      show ((o : Matrix (Fin N) (Fin N) ℝ) * NormedSpace.exp (t • Y)).map (algebraMap ℝ ℂ) = _
      rw [Matrix.map_mul, map_exp_smul_eq_exp_complexify]; rfl
    simp only [hF]
    rw [vec_eq, hk]
    congr 1
    apply minorPowerFactor_congr
    set kc := NormedSpace.exp ((t:ℂ) • cY Y)
    calc (orthogonalToComplexMatrix₂ o * g) * (orthogonalToComplexMatrix₂ o * g)ᴴ = orthogonalToComplexMatrix₂ o * (g * gᴴ) * (orthogonalToComplexMatrix₂ o)ᴴ := by
          simp only [conjTranspose_mul, Matrix.mul_assoc]
      _ = orthogonalToComplexMatrix₂ o * (kc * (g * gᴴ) * kcᴴ) * (orthogonalToComplexMatrix₂ o)ᴴ := by rw [hg, ggH Y hY u hu, exp_smul_complexify_conj_exp_sq Y hY t]
      _ = (orthogonalToComplexMatrix₂ o * kc * g) * (orthogonalToComplexMatrix₂ o * kc * g)ᴴ := by simp only [conjTranspose_mul, Matrix.mul_assoc]
  have hentF : ∀ (o : Matrix.orthogonalGroup (Fin N) ℝ) i j,
      Differentiable ℂ (fun t : ℂ => (orthogonalToComplexMatrix₂ o * NormedSpace.exp (t • cY Y) * g) i j) := by
    intro o i j
    simp only [mul_apply]
    exact Differentiable.fun_sum (fun m _ => (Differentiable.fun_sum (fun k _ =>
      (differentiable_const _).mul (exp_entry_diff _ k m))).mul (differentiable_const _))
  have hdetF : ∀ (o : Matrix.orthogonalGroup (Fin N) ℝ) (t : ℂ),
      (orthogonalToComplexMatrix₂ o * NormedSpace.exp (t • cY Y) * g).det ≠ 0 := by
    intro o t
    rw [det_mul, det_mul]
    exact mul_ne_zero (mul_ne_zero (det_oC_ne_zero o) (det_exp_ne _)) hg0
  have hdiff : ∀ o, Differentiable ℂ (fun t => F t o) := fun o =>
    (differentiable_qq l hgap1 _ (hentF o) (hdetF o)).mul (differentiable_const _)
  have hmeas : ∀ t, AEStronglyMeasurable (F t) μ := by
    intro t
    refine Continuous.aestronglyMeasurable ?_
    refine (continuous_minorProduct l hgap1 (fun o => orthogonalToComplexMatrix₂ o * NormedSpace.exp (t • cY Y) * g) (fun i j => ?_)
      (fun o => hdetF o t)).mul (continuous_minorPowerFactor l (fun o => orthogonalToComplexMatrix₂ o * g) (fun i j => ?_) hpos)
    · simp only [mul_apply]
      exact continuous_finsetSum _ (fun m _ => (continuous_finsetSum _ (fun k _ =>
        (continuous_oC_apply i k).mul continuous_const)).mul continuous_const)
    · simp only [mul_apply]
      exact continuous_finsetSum _ (fun k _ => (continuous_oC_apply i k).mul continuous_const)
  have hRf1 : ∀ o : Matrix.orthogonalGroup (Fin N) ℝ, ‖MinorPowerFactor l (orthogonalToComplexMatrix₂ o * g)‖ ≤
      PrincipalMinorProduct ((orthogonalToComplexMatrix₂ o * g) * (orthogonalToComplexMatrix₂ o * g)ᴴ) ^ (-(κ:ℝ)) :=
    fun o => norm_Rf_le_Dp_rpow_neg l κ hgap _ (hP o).1 (hP o).2.1 (hP o).2.2
  have hRf : ∀ o : Matrix.orthogonalGroup (Fin N) ℝ, ‖MinorPowerFactor l (orthogonalToComplexMatrix₂ o * g)‖ ≤ 1 := by
    intro o
    refine (hRf1 o).trans (Real.rpow_le_one_of_one_le_of_nonpos
      (one_le_D _ (hP o).1 (hP o).2.1 (hP o).2.2) ?_)
    simp
  have hbound : ∀ R : ℝ, ∃ M : ℝ, ∀ t : ℂ, ‖t‖ ≤ R → ∀ o, ‖F t o‖ ≤ M := by
    intro R
    obtain ⟨BE, hBE1, hBE⟩ := exp_entry_bound (cY Y) R
    set B : ℝ := (N:ℝ) * ((N:ℝ) * (1 * BE) * (entrywiseNorm g + 1)) + BE with hB
    have hB0 : 0 ≤ (N:ℝ) * ((N:ℝ) * (1 * BE) * (entrywiseNorm g + 1)) := by positivity
    have hB1 : 1 ≤ B := by linarith
    have hBE' : BE ≤ B := by linarith
    refine ⟨(∏ j : Fin N, ((N.factorial : ℝ) * B ^ N) ^ (ee l j).natAbs) * 1, fun t ht o => ?_⟩
    simp only [hF]
    rw [norm_mul]
    refine mul_le_mul ?_ (hRf o) (norm_nonneg _) (Finset.prod_nonneg (fun _ _ => by positivity))
    refine norm_minorProduct_le l hgap1 _ B hB1 (fun i j => ?_) ?_
    · have h1 := entry_mul_le _ _ _ _ (norm_oC_apply_le_one o) (hBE t ht)
      have h2 := entry_mul_le _ _ _ _ h1 hgent
      exact (h2 i j).trans (by linarith)
    · rw [det_mul, det_mul, norm_mul, norm_mul, norm_det_orthogonal_complexify, one_mul]
      have hgn : ‖g.det‖ = 1 := by rw [hg, ← Matrix.one_mul (E * u)]; have := det_h Y u 1 hu; simpa [orthogonalToComplexMatrix₂] using this
      rw [hgn, mul_one]
      have hinv := congrArg det (exp_mul_exp_neg (t • cY Y))
      rw [det_mul, det_one, ← neg_smul] at hinv
      have hb2 : ‖(NormedSpace.exp ((-t) • cY Y)).det‖ ≤ (N.factorial : ℝ) * B ^ N := by
        have := det_bound (NormedSpace.exp ((-t) • cY Y)) B
          (fun i j => (hBE (-t) (by rw [norm_neg]; exact ht) i j).trans hBE')
        simpa using this
      have hn := congrArg norm hinv
      rw [norm_mul, norm_one] at hn
      have hpos2 : 0 < ‖(NormedSpace.exp ((-t) • cY Y)).det‖ := by
        rcases (norm_nonneg (NormedSpace.exp ((-t) • cY Y)).det).lt_or_eq with h | h
        · exact h
        · rw [← h, mul_zero] at hn; exact absurd hn zero_ne_one
      rw [inv_le_iff_one_le_mul₀' (by have := one_le_K (N := N) B hB1; linarith)]
      calc (1:ℝ) = ‖(NormedSpace.exp (t • cY Y)).det‖ * ‖(NormedSpace.exp ((-t) • cY Y)).det‖ :=
            hn.symm
        _ ≤ ‖(NormedSpace.exp (t • cY Y)).det‖ * ((N.factorial : ℝ) * B ^ N) :=
            mul_le_mul_of_nonneg_left hb2 (norm_nonneg _)
        _ = _ := mul_comm _ _
  have hG : Differentiable ℂ (fun t => ∫ o, F t o ∂μ) := diff_integral μ F hdiff hmeas hbound
  have h0 : ∫ o, F 0 o ∂μ = ∫ o, vec l (orthogonalToComplexMatrix₂ o * g) ∂μ := by
    have := hreal 0; rwa [Complex.ofReal_zero] at this
  have hmI : ∫ o, F (-Complex.I) o ∂μ = ∫ o, F 0 o ∂μ :=
    const_of_real hG (fun t => by
      show ∫ o, F (t:ℂ) o ∂μ = ∫ o, F 0 o ∂μ
      rw [hreal t, h0]) (-Complex.I)
  have hEu : NormedSpace.exp ((-Complex.I) • cY Y) * g = u := by
    rw [neg_smul, hg, ← Matrix.mul_assoc, show Complex.I • cY Y = aY Y from rfl, exp_neg_mul_exp,
      Matrix.one_mul]
  have hFI : ∀ o, F (-Complex.I) o = qq l (orthogonalToComplexMatrix₂ o * u) * MinorPowerFactor l (orthogonalToComplexMatrix₂ o * g) := by
    intro o
    simp only [hF]
    rw [Matrix.mul_assoc, hEu]
  have hid : ∫ o, vec l (orthogonalToComplexMatrix₂ o * g) ∂μ = ∫ o, qq l (orthogonalToComplexMatrix₂ o * u) * MinorPowerFactor l (orthogonalToComplexMatrix₂ o * g) ∂μ := by
    rw [← h0, ← hmI]
    exact integral_congr_ae (Filter.Eventually.of_forall hFI)
  set Mg := entrywiseNorm (g⁻¹ * g.map (starRingEnd ℂ)) with hMg
  have hMg_pos : 0 < Mg := by
    by_contra hc
    rw [not_lt] at hc
    have hz : g⁻¹ * g.map (starRingEnd ℂ) = 0 := by
      ext i j; exact norm_le_zero_iff.1 ((entry_le_mnorm _ i j).trans hc)
    have hc2 : g * (g⁻¹ * g.map (starRingEnd ℂ)) = g.map (starRingEnd ℂ) :=
      Matrix.mul_nonsing_inv_cancel_left g _ (isUnit_iff_ne_zero.2 hg0)
    rw [hz, Matrix.mul_zero] at hc2
    have hd := congrArg det hc2
    have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
    rw [det_zero, ← RingHom.mapMatrix_apply, ← RingHom.map_det] at hd
    exact hg0 ((map_eq_zero _).1 hd.symm)
  have hN1 : (1:ℝ) ≤ N := by exact_mod_cast hN
  have hN6 : (0:ℝ) < (N:ℝ) ^ 6 := by positivity
  have hpt : ∀ o : Matrix.orthogonalGroup (Fin N) ℝ, ‖qq l (orthogonalToComplexMatrix₂ o * u) * MinorPowerFactor l (orthogonalToComplexMatrix₂ o * g)‖ ≤
      (∏ j : Fin N, ((N.factorial : ℝ) * (N:ℝ) ^ N) ^ (ee l j).natAbs) * ((N:ℝ) ^ 6) ^ (κ:ℝ) *
        Mg ^ (-(κ:ℝ)) := by
    intro o
    have hq1 : ‖qq l (orthogonalToComplexMatrix₂ o * u)‖ ≤ ∏ j : Fin N, ((N.factorial : ℝ) * (N:ℝ) ^ N) ^ (ee l j).natAbs := by
      refine norm_minorProduct_le l hgap1 _ (N:ℝ) hN1 (fun i j => ?_) ?_
      · have := entry_mul_le _ _ _ _ (norm_oC_apply_le_one o) (entry_le_one u hu) i j
        simpa using this
      · rw [det_mul, norm_mul, norm_det_orthogonal_complexify, det_unit u hu, one_mul]
        exact inv_le_one_of_one_le₀ (one_le_K _ hN1)
    set p := (orthogonalToComplexMatrix₂ o * g) * (orthogonalToComplexMatrix₂ o * g)ᴴ
    have hDle : Mg ≤ (N:ℝ) ^ 6 * PrincipalMinorProduct p := by
      rw [hMg, hg, gramMatrix_eq Y u o hu]
      apply mnorm_conjugate_le_pow_six_mul u o hu
      intro i k
      have hpb : orthogonalToComplexMatrix₂ o * (NormedSpace.exp (-aY Y) * NormedSpace.exp (-aY Y)) * (orthogonalToComplexMatrix₂ o)ᴴ =
          p.map (starRingEnd ℂ) := by
        rw [← map_conj_oC_mul_exp_sq_mul_conjTranspose, ← hhH Y u o hY hu]
      rw [hpb, map_apply, Complex.norm_conj]
      exact entry_le p (hP o).1 (hP o).2.1 (hP o).2.2 i k
    have hD1 := one_le_D p (hP o).1 (hP o).2.1 (hP o).2.2
    have hR : ‖MinorPowerFactor l (orthogonalToComplexMatrix₂ o * g)‖ ≤ ((N:ℝ) ^ 6) ^ (κ:ℝ) * Mg ^ (-(κ:ℝ)) := by
      refine (hRf1 o).trans ?_
      have hx : 0 < Mg / (N:ℝ) ^ 6 := div_pos hMg_pos hN6
      have hxy : Mg / (N:ℝ) ^ 6 ≤ PrincipalMinorProduct p := by rw [div_le_iff₀ hN6]; linarith
      refine (Real.rpow_le_rpow_of_nonpos hx hxy (by simp)).trans (le_of_eq ?_)
      rw [Real.div_rpow hMg_pos.le hN6.le, Real.rpow_neg hN6.le, div_inv_eq_mul, mul_comm]
    rw [norm_mul, mul_assoc]
    exact mul_le_mul hq1 hR (norm_nonneg _) (Finset.prod_nonneg (fun _ _ => by positivity))
  rw [hid]
  have := norm_integral_le_of_norm_le_const (μ := μ) (Filter.Eventually.of_forall hpt)
  rwa [probReal_univ, mul_one] at this

end ArtinGaloisProofs.ka3

namespace ArtinGalois.SymmetricSpacePolarPoints

theorem boundAtPolarPoints_holds : BoundAtPolarPoints := by
  intro N l κ hN hκ hgap μ hμ hR
  refine ⟨(∏ j : Fin N, ((N.factorial : ℝ) * (N:ℝ) ^ N) ^ (ArtinGaloisProofs.ka3.ee l j).natAbs) *
    ((N:ℝ) ^ 6) ^ (κ:ℝ), fun Y hY u hu => ?_⟩
  exact ArtinGaloisProofs.ka3.main l κ hN hκ hgap μ Y hY u hu

end ArtinGalois.SymmetricSpacePolarPoints
