import Gln.ArtinConjecture.GaloisFields.Analysis.ThetaSeries.RadialDerivative
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
open NumberField Matrix MeasureTheory Complex ArtinSoluble.Z.K Filter Topology Set
open scoped Classical ContDiff ComplexOrder
noncomputable section
namespace ArtinGaloisProofs.ThetaSmoothness
open ArtinGalois.Z
variable {J : Type} [Fintype J] [DecidableEq J]


theorem partial_fderiv (h1a : T1a) (h1b : ThetaDecayAtZero) [Nonempty J] {α : Frac J} (hα : Good α) (j0 : J)
    {H : J → J → ℂ} (hH : H ∈ Dom J) (A : J → J → J → ℂ) (v : J → J → ℂ) :
    fderiv ℂ (fun G => ray j0 α G A) H v = ∫ r in Ioi (0 : ℝ), fderiv ℂ (Fr j0 α r) (H, A) (v, 0) ∧
      Integrable (fun r => fderiv ℂ (Fr j0 α r) (H, A) (v, 0)) (volume.restrict (Ioi (0 : ℝ))) := by
  obtain ⟨hd, hint⟩ := ray_fderiv h1a h1b hα j0 (z0 := (H, A)) ⟨hH, mem_univ _⟩
  have hc0 := hd.comp H (hasFDerivAt_prodMk_left (𝕜 := ℂ) H A)
  have hc : HasFDerivAt (fun G => ray j0 α G A)
      ((∫ r in Ioi (0 : ℝ), fderiv ℂ (Fr j0 α r) (H, A)).comp (ContinuousLinearMap.inl ℂ _ _)) H := hc0
  refine ⟨?_, hint.apply_continuousLinearMap (v, 0)⟩
  rw [hc.fderiv, ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply,
    ContinuousLinearMap.integral_apply hint]

theorem f_norm (α : Frac J) (H : J → J → ℂ) (B : J → J → J → ℂ) {t : ℝ} (ht : 0 < t) :
    ‖theta α (t • H) (t • B)‖ = t ^ Fintype.card J * ‖theta α (t • H) B‖ := by
  rw [f_eq, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht]

theorem f_zero [Nonempty J] (α : Frac J) (H : J → J → ℂ) (B : J → J → J → ℂ) :
    theta α ((0 : ℝ) • H) ((0 : ℝ) • B) = 0 := by
  rw [f_eq]; simp [zero_pow Fintype.card_ne_zero]

theorem closed (h1a : T1a) (h1b : ThetaDecayAtZero) [Nonempty J] {α : Frac J} (hα : Good α) (j0 : J)
    {H : J → J → ℂ} (hH : H ∈ Dom J) (B : J → J → J → ℂ) :
    fderiv ℂ (fun G => ray j0 α G B) H (B j0) =
      ∑ j with j ≠ j0, fderiv ℂ (fun G => ray j0 α G (Function.update B j (B j0))) H (B j) := by
  rw [← sub_eq_zero]
  obtain ⟨ea, ia⟩ := partial_fderiv h1a h1b hα j0 hH B (B j0)
  have hcs := fun j => partial_fderiv h1a h1b hα j0 hH (Function.update B j (B j0)) (B j)
  have ic : Integrable (fun r => ∑ j with j ≠ j0,
      fderiv ℂ (Fr j0 α r) (H, Function.update B j (B j0)) (B j, 0)) (volume.restrict (Ioi (0 : ℝ))) :=
    integrable_finset_sum _ fun j _ => (hcs j).2
  rw [ea, Finset.sum_congr rfl fun j _ => (hcs j).1, ← integral_finset_sum _ fun j _ => (hcs j).2,
    ← integral_sub ia ic, setIntegral_congr_fun measurableSet_Ioi
      (fun r hr => pointwise h1a hα j0 hH B hr)]
  have hint : IntegrableOn (fd α j0 H B) (Ioi 0) := by
    refine (ia.sub ic).congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    exact pointwise h1a hα j0 hH B hr
  obtain ⟨K, hK, hKb⟩ := theta_bound h1a h1b hα (Set.singleton_subset_iff.2 hH) isCompact_singleton
    (Fintype.card J + 1)
  set c : ℝ := K * (1 + ‖B‖) ^ Fintype.card J with hc
  have hsmall : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → ‖theta α (t • H) (t • B)‖ ≤ c * t := by
    intro t h0 h1
    rcases h0.eq_or_lt with h | h
    · subst h; rw [f_zero]; simp
    rw [f_norm α H B h]
    have hb := hKb H rfl B t h
    rw [if_pos h1] at hb
    have hp : t ^ Fintype.card J * t ^ (Fintype.card J + 1) ≤ t := by
      rw [← pow_add]
      simpa using pow_le_pow_of_le_one h0 h1 (show 1 ≤ Fintype.card J + (Fintype.card J + 1) by omega)
    have hc0 : 0 ≤ c := by positivity
    calc t ^ Fintype.card J * ‖theta α (t • H) B‖ ≤ t ^ Fintype.card J * (c * t ^ (Fintype.card J + 1)) := by
          gcongr
      _ = c * (t ^ Fintype.card J * t ^ (Fintype.card J + 1)) := by ring
      _ ≤ c * t := by gcongr
  have hlarge : ∀ t : ℝ, 1 < t → ‖theta α (t • H) (t • B)‖ ≤ c * t⁻¹ := by
    intro t h1
    have h : 0 < t := by linarith
    rw [f_norm α H B h]
    have hb := hKb H rfl B t h
    rw [if_neg (not_le.2 h1)] at hb
    calc t ^ Fintype.card J * ‖theta α (t • H) B‖ ≤ t ^ Fintype.card J * (c * (t ^ (Fintype.card J + 1))⁻¹) := by
          gcongr
      _ = c * t⁻¹ := by rw [pow_succ]; field_simp
  have hcont : ContinuousWithinAt (fun t : ℝ => theta α (t • H) (t • B)) (Ici 0) 0 := by
    rw [ContinuousWithinAt, f_zero]
    refine squeeze_zero_norm' (a := fun t => c * t) ?_ ?_
    · have h1 : ∀ᶠ t in 𝓝[Ici 0] (0 : ℝ), t < 1 :=
        (eventually_lt_nhds one_pos).filter_mono nhdsWithin_le_nhds
      filter_upwards [h1, self_mem_nhdsWithin] with t ht ht0
      exact hsmall t ht0 ht.le
    · have : Tendsto (fun t : ℝ => c * t) (𝓝[Ici 0] 0) (𝓝 (c * 0)) :=
        ((tendsto_id (x := 𝓝 (0 : ℝ))).const_mul c).mono_left nhdsWithin_le_nhds
      simpa using this
  have htop : Tendsto (fun t : ℝ => theta α (t • H) (t • B)) atTop (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun t => c * t⁻¹) ?_ ?_
    · filter_upwards [eventually_gt_atTop 1] with t ht
      exact hlarge t ht
    · simpa using tendsto_inv_atTop_zero.const_mul c
  rw [integral_Ioi_of_hasDerivAt_of_tendsto hcont (fun r hr => f_hasDeriv h1a hα j0 hH B hr) hint htop,
    f_zero, sub_zero]

end ArtinGaloisProofs.ThetaSmoothness

theorem ArtinGalois.Z.t2_holds : ArtinGalois.Z.T2 := by
  unfold ArtinGalois.Z.T2
  intro h1a h1b J _ _ _ α hα j0
  exact ⟨fun z hz => (ArtinGaloisProofs.ThetaSmoothness.ray_fderiv h1a h1b hα j0 hz).1.differentiableAt.differentiableWithinAt,
    fun H hH B => ArtinGaloisProofs.ThetaSmoothness.closed h1a h1b hα j0 hH B⟩
