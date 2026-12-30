import Gln.ArtinConjecture.GaloisFields.LFunctions.ConfigurationMean.TermBound
import Gln.ArtinConjecture.GaloisFields.Analysis.IntegralEstimates.LineShift
set_option autoImplicit false
open MeasureTheory Complex Filter Topology
open scoped ContDiff
noncomputable section
namespace ArtinGaloisProofs.NonemptyConfigurationTerms
open ArtinGalois.AW

theorem hat_decay' {η : ℝ → ℂ} (M : ℕ) (A₀ A₁ D : ℝ) (hc : ContDiff ℝ M η) (hsup : tsupport η ⊆ Set.Icc A₀ A₁)
    (hb : ∀ m ≤ M, ∀ ν, ‖iteratedDeriv m η ν‖ ≤ D) (hA : A₀ ≤ A₁) (hA1 : 0 ≤ A₁) (w : ℂ) (h0 : 0 ≤ w.re) :
    ‖hat η w‖ * (1 + ‖w‖) ^ M ≤ 2 ^ M * (2 * ((A₁ - A₀) * D * Real.exp (w.re * A₁))) := by
  have hs : HasCompactSupport η := HasCompactSupport.of_support_subset_isCompact isCompact_Icc
    ((subset_tsupport η).trans hsup)
  have hD : 0 ≤ D := (norm_nonneg _).trans (hb 0 (Nat.zero_le M) 0)
  have hm : ∀ m ≤ M, ‖hat (iteratedDeriv m η) w‖ ≤ (A₁ - A₀) * D * Real.exp (w.re * A₁) := by
    intro m hm
    have hz : ∀ ν : ℝ, ν ∉ Set.Icc A₀ A₁ → iteratedDeriv m η ν * exp (w * ν) = 0 := by
      intro ν hν
      have he : η =ᶠ[𝓝 ν] fun _ => 0 := notMem_tsupport_iff_eventuallyEq.mp fun hh => hν (hsup hh)
      rw [he.iteratedDeriv_eq m]
      simp
    unfold hat
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hz]
    refine (norm_setIntegral_le_of_norm_le_const (C := D * Real.exp (w.re * A₁)) measure_Icc_lt_top
      fun ν hν => ?_).trans (le_of_eq ?_)
    · rw [norm_mul, Complex.norm_exp]
      gcongr
      · exact hb m hm ν
      · simp only [mul_re, ofReal_re, ofReal_im, mul_zero, sub_zero]
        exact mul_le_mul_of_nonneg_left hν.2 h0
    · rw [measureReal_def, Real.volume_Icc, ENNReal.toReal_ofReal (by linarith)]
      ring
  have hA' := hm 0 (Nat.zero_le M)
  have hB := hm M le_rfl
  rw [ArtinGaloisProofs.DeterminantLineShift.hat_iteratedDeriv w M η hc hs, norm_mul, norm_pow, norm_neg] at hB
  rw [iteratedDeriv_zero] at hA'
  have hp : (1 + ‖w‖) ^ M ≤ 2 ^ M * (1 + ‖w‖ ^ M) := by
    refine (add_pow_le zero_le_one (norm_nonneg w) M).trans ?_
    rw [one_pow]
    gcongr
    · exact one_le_two
    · exact Nat.sub_le M 1
  calc ‖hat η w‖ * (1 + ‖w‖) ^ M ≤ ‖hat η w‖ * (2 ^ M * (1 + ‖w‖ ^ M)) := by gcongr
    _ = 2 ^ M * (‖hat η w‖ + ‖w‖ ^ M * ‖hat η w‖) := by ring
    _ ≤ 2 ^ M * (2 * ((A₁ - A₀) * D * Real.exp (w.re * A₁))) := by gcongr; linarith

theorem st_deriv_bdd (m : ℕ) : ∃ D : ℝ, ∀ x, ‖iteratedDeriv m Real.smoothTransition x‖ ≤ D := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · exact ⟨1, fun x => by
      rw [iteratedDeriv_zero, Real.norm_eq_abs, abs_of_nonneg (Real.smoothTransition.nonneg x)]
      exact Real.smoothTransition.le_one x⟩
  · have hcont : Continuous (iteratedDeriv m Real.smoothTransition) :=
      Real.smoothTransition.contDiff.continuous_iteratedDeriv m (by exact_mod_cast le_top)
    have hsupp : HasCompactSupport (iteratedDeriv m Real.smoothTransition) := by
      refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := (0 : ℝ)) (b := 1)) ?_
      intro x hx
      by_contra hn
      apply hx
      simp only [Set.mem_Icc, not_and_or, not_le] at hn
      rcases hn with h | h
      · have he : Real.smoothTransition =ᶠ[𝓝 x] fun _ => 0 :=
          (eventually_lt_nhds h).mono fun y hy => Real.smoothTransition.zero_of_nonpos hy.le
        rw [he.iteratedDeriv_eq m]; simp [iteratedDeriv_const, hm.ne']
      · have he : Real.smoothTransition =ᶠ[𝓝 x] fun _ => 1 :=
          (eventually_gt_nhds h).mono fun y hy => Real.smoothTransition.one_of_one_le hy.le
        rw [he.iteratedDeriv_eq m]; simp [iteratedDeriv_const, hm.ne']
    obtain ⟨D, hD⟩ := hcont.norm.bddAbove_range_of_hasCompactSupport hsupp.norm
    exact ⟨D, fun x => hD ⟨x, rfl⟩⟩

theorem norm_iteratedDeriv_smoothTransition_affine_le (m : ℕ) (c : ℝ) (s : ℝ) (hs : s = 1 ∨ s = -1) (D : ℝ)
    (hD : ∀ x, ‖iteratedDeriv m Real.smoothTransition x‖ ≤ D) (x : ℝ) :
    ‖iteratedDeriv m (fun ν => Real.smoothTransition (s * ν + c)) x‖ ≤ D := by
  rcases hs with rfl | rfl
  · simp only [one_mul]
    rw [iteratedDeriv_comp_add_const]; exact hD _
  · have : (fun ν => Real.smoothTransition (-1 * ν + c)) = fun ν => Real.smoothTransition (-ν + c) := by
      funext ν; ring_nf
    have h2 := iteratedDeriv_comp_neg m (fun y => Real.smoothTransition (y + c)) x
    beta_reduce at h2
    rw [this, h2, norm_smul, iteratedDeriv_comp_add_const]
    simp only [norm_pow, norm_neg, norm_one, one_pow, one_mul]
    exact hD _

theorem two_st_bdd (M : ℕ) : ∃ D : ℝ, ∀ c₁ c₂ : ℝ, ∀ m ≤ M, ∀ ν,
    ‖iteratedDeriv m (fun ν : ℝ => ((Real.smoothTransition (ν + c₁) * η₀ (ν - c₂) : ℝ) : ℂ)) ν‖ ≤ D := by
  have hS := fun m => st_deriv_bdd m
  choose S hS using hS
  refine ⟨∑ m ∈ Finset.range (M + 1), ∑ i ∈ Finset.range (m + 1), (m.choose i : ℝ) * |S i| * |S (m - i)|,
    fun c₁ c₂ m hm ν => ?_⟩
  have hf : ContDiff ℝ ∞ (fun ν : ℝ => Real.smoothTransition (1 * ν + c₁)) :=
    (Real.smoothTransition.contDiff (n := ⊤)).comp (by fun_prop : ContDiff ℝ ∞ fun ν : ℝ => 1 * ν + c₁)
  have hg : ContDiff ℝ ∞ (fun ν : ℝ => Real.smoothTransition (-1 * ν + (1 + c₂))) :=
    (Real.smoothTransition.contDiff (n := ⊤)).comp (by fun_prop : ContDiff ℝ ∞ fun ν : ℝ => -1 * ν + (1 + c₂))
  have hle : ((m : ℕ∞) : WithTop ℕ∞) ≤ ∞ := WithTop.coe_le_coe.mpr le_top
  have heq : (fun ν : ℝ => ((Real.smoothTransition (ν + c₁) * η₀ (ν - c₂) : ℝ) : ℂ)) =
      (Complex.ofRealLI : ℝ →ₗᵢ[ℝ] ℂ) ∘ fun ν => Real.smoothTransition (1 * ν + c₁) *
        Real.smoothTransition (-1 * ν + (1 + c₂)) := by
    funext ν; simp only [Function.comp, η₀, Complex.ofRealLI_apply]; congr 2 <;> ring_nf
  rw [heq, ← norm_iteratedFDeriv_eq_norm_iteratedDeriv,
    LinearIsometry.norm_iteratedFDeriv_comp_left _ (hf.mul hg).contDiffAt hle]
  refine (norm_iteratedFDeriv_mul_le hf hg ν hle).trans ?_
  have hin : ∑ i ∈ Finset.range (m + 1), (m.choose i : ℝ) * ‖iteratedFDeriv ℝ i
      (fun ν : ℝ => Real.smoothTransition (1 * ν + c₁)) ν‖ *
      ‖iteratedFDeriv ℝ (m - i) (fun ν : ℝ => Real.smoothTransition (-1 * ν + (1 + c₂))) ν‖ ≤
      ∑ i ∈ Finset.range (m + 1), (m.choose i : ℝ) * |S i| * |S (m - i)| := by
    refine Finset.sum_le_sum fun i _ => ?_
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, norm_iteratedFDeriv_eq_norm_iteratedDeriv]
    gcongr
    · exact (norm_iteratedDeriv_smoothTransition_affine_le i c₁ 1 (Or.inl rfl) (S i) (hS i) ν).trans (le_abs_self _)
    · exact (norm_iteratedDeriv_smoothTransition_affine_le (m - i) (1 + c₂) (-1) (Or.inr rfl) (S (m - i)) (hS (m - i)) ν).trans (le_abs_self _)
  refine hin.trans ?_
  have hmem : m ∈ Finset.range (M + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hm)
  refine Finset.single_le_sum (f := fun m => ∑ i ∈ Finset.range (m + 1), (m.choose i : ℝ) * |S i| * |S (m - i)|)
    (fun n _ => Finset.sum_nonneg fun i _ => by positivity) hmem

theorem ηlo_eq {B : Base} (W : TowerWithFamilies B) (i : W.Fam) : ArtinGalois.A9.ηlo W i =
    fun ν : ℝ => ((Real.smoothTransition (ν + ((2 * ArtinGalois.HankelTransformContinuation.aa B + 3) * ArtinGalois.A9.lX W i + 1)) *
      η₀ (ν - ArtinGalois.A9.lX W i / 20) : ℝ) : ℂ) := by
  funext ν; simp only [ArtinGalois.A9.ηlo]; ring_nf

theorem tsupport_two_st (c₁ c₂ : ℝ) : tsupport (fun ν : ℝ => ((Real.smoothTransition (ν + c₁) *
    η₀ (ν - c₂) : ℝ) : ℂ)) ⊆ Set.Icc (-c₁) (1 + c₂) := by
  refine closure_minimal ?_ isClosed_Icc
  intro ν hν
  simp only [Function.mem_support, ne_eq, Complex.ofReal_eq_zero, mul_eq_zero, not_or] at hν
  constructor
  · by_contra h; exact hν.1 (Real.smoothTransition.zero_of_nonpos (by linarith))
  · by_contra h; exact hν.2 (by unfold η₀; exact Real.smoothTransition.zero_of_nonpos (by linarith))

theorem hat_line_int (C : ℝ) (hC : 0 ≤ C) : ∃ K₀ : ℝ, 0 ≤ K₀ ∧ ∀ c₁ c₂ x : ℝ, 0 ≤ x → 0 ≤ 1 + c₂ → -c₁ ≤ 1 + c₂ →
    let η := fun ν : ℝ => ((Real.smoothTransition (ν + c₁) * η₀ (ν - c₂) : ℝ) : ℂ)
    Integrable (fun υ : ℝ => ‖hat η ((x : ℂ) + υ * I)‖ * (1 + |υ|) ^ C) ∧
    ∫ υ : ℝ, ‖hat η ((x : ℂ) + υ * I)‖ * (1 + |υ|) ^ C ≤ K₀ * ((1 + c₂ + c₁) * Real.exp (x * (1 + c₂))) := by
  set M : ℕ := ⌈C⌉₊ + 2 with hM
  obtain ⟨D, hD⟩ := two_st_bdd M
  have hD0 : 0 ≤ D := (norm_nonneg _).trans (hD 0 0 0 (Nat.zero_le _) 0)
  refine ⟨Real.pi * (2 ^ M * (2 * D)), by positivity, fun c₁ c₂ x hx hA1 hA => ?_⟩
  intro η
  have hcd : ContDiff ℝ M η := by
    have : ContDiff ℝ M (fun ν : ℝ => Real.smoothTransition (ν + c₁) * η₀ (ν - c₂)) := by
      unfold η₀
      exact ((Real.smoothTransition.contDiff).comp (by fun_prop)).mul
        ((Real.smoothTransition.contDiff).comp (by fun_prop))
    exact Complex.ofRealCLM.contDiff.comp this
  have hsup := tsupport_two_st c₁ c₂
  have hcs : HasCompactSupport η := HasCompactSupport.of_support_subset_isCompact isCompact_Icc
    ((subset_tsupport η).trans hsup)
  have hcont : Continuous (hat η) := (ArtinGaloisProofs.DeterminantLineShift.hat_differentiable hcd.continuous hcs).continuous
  set S := 2 ^ M * (2 * ((1 + c₂ - -c₁) * D * Real.exp (x * (1 + c₂)))) with hS
  have hpt : ∀ υ : ℝ, ‖hat η ((x : ℂ) + υ * I)‖ * (1 + |υ|) ^ C ≤ S * (1 + υ ^ 2)⁻¹ := by
    intro υ
    have hw := hat_decay' M (-c₁) (1 + c₂) D hcd hsup (fun m hm ν => hD c₁ c₂ m hm ν) hA hA1 ((x : ℂ) + υ * I)
      (by simpa using hx)
    simp only [add_re, ofReal_re, mul_re, ofReal_im, I_re, mul_zero, I_im, mul_one, sub_self, add_zero] at hw
    have h1 : 1 + |υ| ≤ 1 + ‖(x : ℂ) + υ * I‖ := by
      have := Complex.abs_im_le_norm ((x : ℂ) + υ * I)
      simp only [add_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re, mul_zero, add_zero, zero_add] at this
      linarith
    have hb1 : (1 : ℝ) ≤ 1 + |υ| := by linarith [abs_nonneg υ]
    have hCM : C ≤ (M : ℝ) - 2 := by
      have := Nat.le_ceil C; rw [hM]; push_cast; linarith
    have hsq : 1 + υ ^ 2 ≤ (1 + |υ|) ^ 2 := by nlinarith [abs_nonneg υ, sq_abs υ]
    have hpos : 0 < 1 + υ ^ 2 := by positivity
    have e1 : (1 + |υ|) ^ C ≤ (1 + |υ|) ^ ((M : ℝ) - 2) := Real.rpow_le_rpow_of_exponent_le hb1 hCM
    have e2 : (1 + |υ|) ^ ((M : ℝ) - 2) * (1 + |υ|) ^ 2 = (1 + |υ|) ^ M := by
      rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_add (by linarith)]; congr 1; push_cast; ring
    have e3 : ‖hat η ((x : ℂ) + υ * I)‖ * (1 + |υ|) ^ M ≤ S := by
      refine le_trans ?_ hw
      gcongr
    rw [le_mul_inv_iff₀ hpos]
    calc ‖hat η ((x : ℂ) + υ * I)‖ * (1 + |υ|) ^ C * (1 + υ ^ 2)
        ≤ ‖hat η ((x : ℂ) + υ * I)‖ * (1 + |υ|) ^ ((M : ℝ) - 2) * (1 + |υ|) ^ 2 := by gcongr
      _ = ‖hat η ((x : ℂ) + υ * I)‖ * (1 + |υ|) ^ M := by rw [mul_assoc, e2]
      _ ≤ S := e3
  have hmeas : AEStronglyMeasurable (fun υ : ℝ => ‖hat η ((x : ℂ) + υ * I)‖ * (1 + |υ|) ^ C) volume :=
    ((hcont.comp (by fun_prop)).norm.mul (by fun_prop)).aestronglyMeasurable
  have hint : Integrable (fun υ : ℝ => ‖hat η ((x : ℂ) + υ * I)‖ * (1 + |υ|) ^ C) :=
    Integrable.mono' (integrable_inv_one_add_sq.const_mul S) hmeas
      (Eventually.of_forall fun υ => by
        rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]; exact hpt υ)
  refine ⟨hint, ?_⟩
  calc ∫ υ : ℝ, ‖hat η ((x : ℂ) + υ * I)‖ * (1 + |υ|) ^ C ≤ ∫ υ : ℝ, S * (1 + υ ^ 2)⁻¹ :=
        integral_mono hint (integrable_inv_one_add_sq.const_mul S) hpt
    _ = S * Real.pi := by rw [integral_const_mul, integral_univ_inv_one_add_sq]
    _ = Real.pi * (2 ^ M * (2 * D)) * ((1 + c₂ + c₁) * Real.exp (x * (1 + c₂))) := by rw [hS]; ring

end ArtinGaloisProofs.NonemptyConfigurationTerms
