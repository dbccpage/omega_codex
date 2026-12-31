import Gln.AutomorphicForms.GeneralLinear.EisensteinSums.GodementJacquetLevelOne

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.EisensteinLogarithmicBound
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanModels GeneralLinearForms.EisensteinSums

theorem logb {𝕜 : Type} [RCLike 𝕜] {n : ℕ} (β : Mx n 𝕜 → ℂ) (h : Cpt β) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x ∈ tsupport β, |Real.log (md (of x).det)| ≤ B := by
  have hc : ContinuousOn (fun x : Mx n 𝕜 => Real.log (md (of x).det)) (tsupport β) := by
    apply ContinuousOn.log
    · unfold md
      have : Continuous fun x : Mx n 𝕜 => (of x).det := Continuous.matrix_det continuous_id
      exact (this.norm.pow _).continuousOn
    · intro x hx
      have hu : IsUnit (of x).det := (Matrix.isUnit_iff_isUnit_det _).1 (h.2.2 hx)
      unfold md
      exact pow_ne_zero _ (norm_ne_zero_iff.2 hu.ne_zero)
  obtain ⟨B, hB⟩ := IsCompact.exists_bound_of_continuousOn h.2.1 hc
  exact ⟨max B 0, le_max_right _ _, fun x hx => (hB x hx).trans (le_max_left _ _)⟩

theorem norm_modulus_pow_le_exp {𝕜 : Type} [RCLike 𝕜] (t : 𝕜) (w : ℂ) (B : ℝ) (h : |Real.log (md t)| ≤ B) :
    ‖mp t w‖ ≤ Real.exp (B * ‖w‖) := by
  unfold mp
  rw [Complex.norm_exp]
  apply Real.exp_le_exp.2
  have e : (w * (Real.log (md t) : ℂ)).re = w.re * Real.log (md t) := by simp
  rw [e]
  calc w.re * Real.log (md t) ≤ |w.re * Real.log (md t)| := le_abs_self _
    _ = |w.re| * |Real.log (md t)| := abs_mul _ _
    _ ≤ ‖w‖ * B := mul_le_mul (Complex.abs_re_le_norm w) h (abs_nonneg _) (norm_nonneg _)
    _ = B * ‖w‖ := mul_comm _ _

theorem fin (A D : ℝ) (hA : 0 ≤ A) : ∃ C : ℝ, ∀ t : ℝ, 0 ≤ t → A * Real.exp (D * t) ≤ C * Real.exp (C * t) :=
  ⟨max A D, fun _ ht => mul_le_mul (le_max_left _ _) (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (le_max_right _ _) ht))
    (Real.exp_pos _).le (hA.trans (le_max_left _ _))⟩

theorem main : CompactSupportZetaIntegral := by
  intro 𝕜 _ _ _ μ ι _ n Ψ m hμ hΨ hm
  obtain ⟨M0, hM0⟩ := hm
  have hM : ∀ x, ‖m x‖ ≤ max M0 0 := fun x => (hM0 x).trans (le_max_left _ _)
  have hMn : 0 ≤ max M0 0 := le_max_right _ _
  generalize max M0 0 = M at hM hMn
  choose B hB0 hB using fun i => logb (Ψ i) (hΨ i)
  choose P hP using fun i => (hΨ i).2.1.exists_bound_of_continuous (hΨ i).1
  have s1 : SigmaFinite μ := inferInstance
  have j1 : (Measure.pi fun _ : Fin n => μ).IsAddHaarMeasure := inferInstance
  have j2 : (muM μ n n).IsAddHaarMeasure := by unfold muM; infer_instance
  have i1 : SigmaFinite (muM μ n n) := inferInstance
  set K : Set (ι → Mx n 𝕜) := Set.pi Set.univ fun i => tsupport (Ψ i) with hK
  have hKc : IsCompact K := isCompact_univ_pi fun i => (hΨ i).2.1
  set ν := Measure.pi fun _ : ι => muM μ n n with hν
  have hKf : ν K < ⊤ := hKc.measure_lt_top
  have hP0 : 0 ≤ ∏ i, P i := Finset.prod_nonneg fun i _ => (norm_nonneg _).trans (hP i 0)
  have hS0 : 0 ≤ ∑ i, B i := Finset.sum_nonneg fun i _ => hB0 i
  obtain ⟨C, hC⟩ := fin ((∏ i, P i) * M * Real.exp ((∑ i, B i) * (((n : ℝ) + 1) / 2)) * ν.real K) (∑ i, B i)
    (by positivity)
  refine ⟨C, fun s => le_trans ?_ (hC ‖s‖ (norm_nonneg _))⟩
  unfold ArchimedeanZetaIntegral₃
  have hz : ∀ X, X ∉ K → ZIi Ψ m s X = 0 := by
    intro X hX
    simp only [hK, Set.mem_pi, Set.mem_univ, true_implies, not_forall] at hX
    obtain ⟨i, hi⟩ := hX
    unfold ZIi
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (f := fun i => Ψ i (X i)) (image_eq_zero_of_notMem_tsupport hi)]
    simp
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hz]
  have hw : ‖s - ((n : ℂ) + 1) / 2‖ ≤ ‖s‖ + ((n : ℝ) + 1) / 2 := by
    refine (norm_sub_le _ _).trans (add_le_add le_rfl (le_of_eq ?_))
    have : ((n : ℂ) + 1) / 2 = ((((n : ℝ) + 1) / 2 : ℝ) : ℂ) := by push_cast; ring
    rw [this, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have hb : ∀ X ∈ K, ‖ZIi Ψ m s X‖ ≤ (∏ i, P i) * M * Real.exp ((∑ i, B i) * (‖s‖ + ((n : ℝ) + 1) / 2)) := by
    intro X hX
    unfold ZIi
    rw [norm_mul, norm_mul, norm_prod, norm_prod]
    have h1 : ∏ i, ‖Ψ i (X i)‖ ≤ ∏ i, P i := Finset.prod_le_prod₀ (fun i _ => norm_nonneg _) fun i _ => hP i _
    have h2 : ‖(if h : ∀ i, IsUnit (of (X i)) then m fun i => (h i).unit else 0)‖ ≤ M := by
      split_ifs
      · exact hM _
      · simpa using hMn
    have h3 : ∏ i, ‖mp (of (X i)).det (s - ((n : ℂ) + 1) / 2)‖ ≤ Real.exp ((∑ i, B i) * (‖s‖ + ((n : ℝ) + 1) / 2)) := by
      rw [Finset.sum_mul, Real.exp_sum]
      refine Finset.prod_le_prod₀ (fun i _ => norm_nonneg _) fun i _ => ?_
      refine (norm_modulus_pow_le_exp _ _ (B i) (hB i _ (hX i (Set.mem_univ i)))).trans (Real.exp_le_exp.2 ?_)
      exact mul_le_mul_of_nonneg_left hw (hB0 i)
    exact mul_le_mul (mul_le_mul h1 h2 (norm_nonneg _) hP0) h3 (Finset.prod_nonneg fun i _ => norm_nonneg _) (mul_nonneg hP0 hMn)
  refine (norm_setIntegral_le_of_norm_le_const hKf hb).trans (le_of_eq ?_)
  rw [mul_add, Real.exp_add]
  ring

end GeneralLinearForms.Proofs₂.EisensteinLogarithmicBound
