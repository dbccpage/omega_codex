import Mathlib
open MeasureTheory Filter Topology
open scoped ENNReal
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula
namespace C
namespace FundamentalDomainFolding
variable {G : Type} [Group G] [MeasurableSpace G] [MeasurableMul G] {μ : Measure G} [μ.IsMulLeftInvariant]
  {Γ : Subgroup G} [Countable Γ]
def Wt (Γ : Subgroup G) (α : G → ℝ) : Prop := Measurable α ∧ (∀ m, 0 ≤ α m) ∧ ∀ m, HasSum (fun γ : Γ => α (γ.1 * m)) 1
theorem tsum_ofReal_eq_one_of_hasSum {β : Γ → ℝ} (h0 : ∀ γ, 0 ≤ β γ) (h : HasSum β 1) : ∑' γ, ENNReal.ofReal (β γ) = 1 := by
  rw [← ENNReal.ofReal_tsum_of_nonneg h0 h.summable, h.tsum_eq]; simp
theorem lintegral_weight_mul_eq_of_hasSum_one {α β : G → ℝ} (hα : Wt Γ α) (hβm : Measurable β) (hβ0 : ∀ m, 0 ≤ β m) {H : G → ℝ≥0∞} (hH : Measurable H)
    (hi : ∀ γ ∈ Γ, ∀ m, H (γ * m) = H m) (hs : ∀ m, H m ≠ 0 → HasSum (fun γ : Γ => β (γ.1 * m)) 1) :
    ∫⁻ m, ENNReal.ofReal (β m) * H m ∂μ = ∫⁻ m, ENNReal.ofReal (α m) * H m ∂μ := by
  have hαm : Measurable fun m => ENNReal.ofReal (α m) := hα.1.ennreal_ofReal
  have hβe : Measurable fun m => ENNReal.ofReal (β m) := hβm.ennreal_ofReal
  have e1 : ∀ m, ENNReal.ofReal (β m) * H m =
      ∑' γ : Γ, ENNReal.ofReal (β m) * H m * ENNReal.ofReal (α (γ.1 * m)) := fun m => by
    rw [ENNReal.tsum_mul_left, tsum_ofReal_eq_one_of_hasSum (fun γ => hα.2.1 _) (hα.2.2 m), mul_one]
  have e2 : ∀ γ : Γ, ∫⁻ m, ENNReal.ofReal (β m) * H m * ENNReal.ofReal (α (γ.1 * m)) ∂μ =
      ∫⁻ m, ENNReal.ofReal (β (γ.1⁻¹ * m)) * H m * ENNReal.ofReal (α m) ∂μ := fun γ => by
    have := lintegral_mul_left_eq_self (μ := μ) (fun m => ENNReal.ofReal (β (γ.1⁻¹ * m)) * H m * ENNReal.ofReal (α m)) γ.1
    rw [← this]
    refine lintegral_congr fun m => ?_
    rw [inv_mul_cancel_left, hi γ.1 γ.2]
  have e3 : ∀ m, ENNReal.ofReal (α m) * H m =
      ∑' γ : Γ, ENNReal.ofReal (β (γ.1⁻¹ * m)) * H m * ENNReal.ofReal (α m) := fun m => by
    by_cases h : H m = 0
    · simp [h]
    have hs' : ∑' γ : Γ, ENNReal.ofReal (β (γ.1⁻¹ * m)) = 1 := by
      have := tsum_ofReal_eq_one_of_hasSum (Γ := Γ) (β := fun γ => β (γ.1 * m)) (fun γ => hβ0 _) (hs m h)
      rw [← this]
      exact (Equiv.inv Γ).tsum_eq (fun γ : Γ => ENNReal.ofReal (β (γ.1 * m)))
    rw [ENNReal.tsum_mul_right, ENNReal.tsum_mul_right, hs', one_mul, mul_comm]
  calc _ = ∫⁻ m, ∑' γ : Γ, ENNReal.ofReal (β m) * H m * ENNReal.ofReal (α (γ.1 * m)) ∂μ := lintegral_congr e1
    _ = ∑' γ : Γ, ∫⁻ m, ENNReal.ofReal (β m) * H m * ENNReal.ofReal (α (γ.1 * m)) ∂μ :=
        lintegral_tsum fun γ => ((hβe.mul hH).mul (hαm.comp (measurable_const_mul _))).aemeasurable
    _ = ∑' γ : Γ, ∫⁻ m, ENNReal.ofReal (β (γ.1⁻¹ * m)) * H m * ENNReal.ofReal (α m) ∂μ := tsum_congr e2
    _ = ∫⁻ m, ∑' γ : Γ, ENNReal.ofReal (β (γ.1⁻¹ * m)) * H m * ENNReal.ofReal (α m) ∂μ :=
        (lintegral_tsum fun γ => (((hβe.comp (measurable_const_mul _)).mul hH).mul hαm).aemeasurable).symm
    _ = _ := lintegral_congr fun m => (e3 m).symm
theorem integral_weight_eq_real {α β : G → ℝ} (hα : Wt Γ α) (hβm : Measurable β) (hβ0 : ∀ m, 0 ≤ β m) {H : G → ℝ} (hH : Measurable H)
    (hi : ∀ γ ∈ Γ, ∀ m, H (γ * m) = H m) (hs : ∀ m, H m ≠ 0 → HasSum (fun γ : Γ => β (γ.1 * m)) 1)
    (hI : Integrable (fun m => α m * H m) μ) :
    Integrable (fun m => β m * H m) μ ∧ ∫ m, β m * H m ∂μ = ∫ m, α m * H m ∂μ := by
  have hL : ∀ f : ℝ → ℝ≥0∞, f 0 = 0 → Measurable f → ∫⁻ m, ENNReal.ofReal (β m) * f (H m) ∂μ = ∫⁻ m, ENNReal.ofReal (α m) * f (H m) ∂μ := fun f f0 fm =>
    lintegral_weight_mul_eq_of_hasSum_one hα hβm hβ0 (fm.comp hH) (fun γ h m => by simp only [hi γ h m])
      (fun m h => hs m fun e => h (by rw [e, f0]))
  have hm : Measurable fun m => β m * H m := hβm.mul hH
  have hI' : Integrable (fun m => β m * H m) μ := by
    refine ⟨hm.aestronglyMeasurable, ?_⟩
    have a1 := hI.2
    unfold HasFiniteIntegral at a1 ⊢
    have e : ∀ (a : G → ℝ) (ha : ∀ m, 0 ≤ a m), ∀ m, ‖a m * H m‖ₑ = ENNReal.ofReal (a m) * (fun x : ℝ => ‖x‖ₑ) (H m) := fun a ha m => by
      rw [enorm_mul, Real.enorm_of_nonneg (ha m)]
    simp only [e β hβ0, e α hα.2.1] at a1 ⊢
    rwa [hL _ (by simp) (by fun_prop)]
  refine ⟨hI', ?_⟩
  have e : ∀ (a : G → ℝ) (ha : ∀ m, 0 ≤ a m) , Integrable (fun m => a m * H m) μ →
      ∫ m, a m * H m ∂μ = (∫⁻ m, ENNReal.ofReal (a m) * ENNReal.ofReal (H m) ∂μ).toReal -
        (∫⁻ m, ENNReal.ofReal (a m) * ENNReal.ofReal (-H m) ∂μ).toReal := fun a ha hi' => by
    rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part hi']
    congr 2 <;> refine lintegral_congr fun m => ?_
    · rw [ENNReal.ofReal_mul (ha m)]
    · rw [← mul_neg, ENNReal.ofReal_mul (ha m)]
  rw [e β hβ0 hI', e α hα.2.1 hI, hL _ (by simp) (by fun_prop), hL (fun x => ENNReal.ofReal (-x)) (by simp) (by fun_prop)]
theorem integral_weight_mul_eq {α β : G → ℝ} (hα : Wt Γ α) (hβm : Measurable β) (hβ0 : ∀ m, 0 ≤ β m) {H : G → ℂ} (hH : Measurable H)
    (hi : ∀ γ ∈ Γ, ∀ m, H (γ * m) = H m) (hs : ∀ m, H m ≠ 0 → HasSum (fun γ : Γ => β (γ.1 * m)) 1)
    (hI : Integrable (fun m => (α m : ℂ) * H m) μ) :
    Integrable (fun m => (β m : ℂ) * H m) μ ∧ ∫ m, (β m : ℂ) * H m ∂μ = ∫ m, (α m : ℂ) * H m ∂μ := by
  have re : ∀ a : G → ℝ, (fun m => RCLike.re ((a m : ℂ) * H m)) = fun m => a m * (H m).re := fun a => by
    funext m; simp
  have im : ∀ a : G → ℝ, (fun m => RCLike.im ((a m : ℂ) * H m)) = fun m => a m * (H m).im := fun a => by
    funext m; simp
  have h1 := integral_weight_eq_real (H := fun m => (H m).re) hα hβm hβ0 (Complex.measurable_re.comp hH)
    (fun γ h m => by simp only [hi γ h m]) (fun m h => hs m fun e => h (by simp [e]))
    (by have := hI.re; rwa [re] at this)
  have h2 := integral_weight_eq_real (H := fun m => (H m).im) hα hβm hβ0 (Complex.measurable_im.comp hH)
    (fun γ h m => by simp only [hi γ h m]) (fun m h => hs m fun e => h (by simp [e]))
    (by have := hI.im; rwa [im] at this)
  have hI' : Integrable (fun m => (β m : ℂ) * H m) μ := by
    have : (fun m => (β m : ℂ) * H m) = fun m => (((β m * (H m).re : ℝ) : ℂ) + ((β m * (H m).im : ℝ) : ℂ) * Complex.I) := by
      funext m; apply Complex.ext <;> simp
    rw [this]
    exact h1.1.ofReal.add (h2.1.ofReal.mul_const _)
  refine ⟨hI', ?_⟩
  have e := integral_re_add_im (𝕜 := ℂ) hI
  have e' := integral_re_add_im (𝕜 := ℂ) hI'
  rw [← e, ← e', re, re, im, im, h1.2, h2.2]
theorem lim_zero {α : G → ℝ} (hα : Wt Γ α) {F : G → ℂ} (hF : Measurable F)
    (hi : ∀ γ ∈ Γ, ∀ m, F (γ * m) = F m) (hI : Integrable (fun m => (α m : ℂ) * F m) μ)
    (a : ℕ → G) (hr : ∀ n, μ.map (· * a n) = μ) (s : ℕ → ℝ) {D : G → ℂ} {B : G → ℝ} (hB : Integrable (fun m => α m * B m) μ)
    (hdom : ∀ n m, ‖(F (m * a n) - F m) / s n‖ ≤ B m)
    (hlim : ∀ᵐ m ∂μ, Tendsto (fun n => (F (m * a n) - F m) / s n) atTop (𝓝 (D m))) :
    Integrable (fun m => (α m : ℂ) * D m) μ ∧ ∫ m, (α m : ℂ) * D m ∂μ = 0 := by
  have z : ∀ n, ∫ m, (α m : ℂ) * ((F (m * a n) - F m) / s n) ∂μ = 0 := fun n => by
    have hα' : Wt Γ (fun m => α (m * (a n)⁻¹)) := ⟨hα.1.comp (measurable_mul_const _), fun m => hα.2.1 _,
      fun m => by simpa only [mul_assoc] using hα.2.2 (m * (a n)⁻¹)⟩
    have u := integral_weight_mul_eq (β := fun m => α (m * (a n)⁻¹)) hα hα'.1 hα'.2.1 hF hi (fun m _ => hα'.2.2 m) hI
    have mp : MeasurePreserving (· * a n) μ μ := ⟨measurable_mul_const _, hr n⟩
    have emb := (MeasurableEquiv.mulRight (a n)).measurableEmbedding
    have i1 : Integrable (fun m => (α m : ℂ) * F (m * a n)) μ := by
      have := (mp.integrable_comp_emb emb).2 u.1
      simpa only [Function.comp_def, mul_inv_cancel_right] using this
    have e1 : ∫ m, (α m : ℂ) * F (m * a n) ∂μ = ∫ m, (α m : ℂ) * F m ∂μ := by
      rw [← u.2, ← mp.integral_comp emb (fun m => ((α (m * (a n)⁻¹) : ℝ) : ℂ) * F m)]
      simp only [mul_inv_cancel_right]
    have e2 : (fun m => (α m : ℂ) * ((F (m * a n) - F m) / s n)) =
        fun m => ((α m : ℂ) * F (m * a n) - (α m : ℂ) * F m) / s n := by
      funext m; ring
    rw [e2, integral_div, integral_sub i1 hI, e1, sub_self, zero_div]
  have meas : ∀ n, AEStronglyMeasurable (fun m => (α m : ℂ) * ((F (m * a n) - F m) / s n)) μ := fun n =>
    (((Complex.measurable_ofReal.comp hα.1).mul (((hF.comp (measurable_mul_const _)).sub hF).div_const _))).aestronglyMeasurable
  have bd : ∀ n, ∀ᵐ m ∂μ, ‖(α m : ℂ) * ((F (m * a n) - F m) / s n)‖ ≤ α m * B m := fun n => .of_forall fun m => by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hα.2.1 m)]
    exact mul_le_mul_of_nonneg_left (hdom n m) (hα.2.1 m)
  have lim' : ∀ᵐ m ∂μ, Tendsto (fun n => (α m : ℂ) * ((F (m * a n) - F m) / s n)) atTop (𝓝 ((α m : ℂ) * D m)) :=
    hlim.mono fun m h => h.const_mul _
  have t := tendsto_integral_of_dominated_convergence (fun m => α m * B m) meas hB bd lim'
  simp only [z] at t
  have i2 : AEStronglyMeasurable (fun m => (α m : ℂ) * D m) μ :=
    aestronglyMeasurable_of_tendsto_ae atTop meas lim'
  refine ⟨⟨i2, ?_⟩, (tendsto_nhds_unique t tendsto_const_nhds).symm ▸ rfl⟩
  refine (hasFiniteIntegral_of_dominated_convergence (bound := fun m => α m * B m) hB.2 bd lim')
theorem int_sat {α : G → ℝ} (hα : Wt Γ α) {C : Set G} (hC : MeasurableSet C) (hf : μ C ≠ ⊤) {B : G → ℝ} (hB : Measurable B)
    {c : ℝ} (hb : ∀ m, |B m| ≤ c) (hs : ∀ m, B m ≠ 0 → ∃ γ ∈ Γ, γ * m ∈ C) : Integrable (fun m => α m * B m) μ := by
  refine ⟨(hα.1.mul hB).aestronglyMeasurable, ?_⟩
  have hαm : Measurable fun m => ENNReal.ofReal (α m) := hα.1.ennreal_ofReal
  have hind : ∀ m, ‖α m * B m‖ₑ ≤ ENNReal.ofReal (α m) * (ENNReal.ofReal c * ∑' γ : Γ, C.indicator 1 (γ.1 * m)) := fun m => by
    rw [enorm_mul, Real.enorm_of_nonneg (hα.2.1 m)]
    refine mul_le_mul_right ?_ _
    by_cases h : B m = 0
    · simp [h]
    obtain ⟨γ, hγ, hm⟩ := hs m h
    have : (1 : ℝ≥0∞) ≤ ∑' γ : Γ, C.indicator 1 (γ.1 * m) :=
      le_trans (by simp [hm]) (ENNReal.le_tsum (⟨γ, hγ⟩ : Γ))
    calc ‖B m‖ₑ ≤ ENNReal.ofReal c := by
          rw [Real.enorm_eq_ofReal_abs]; exact ENNReal.ofReal_le_ofReal (hb m)
      _ ≤ _ := le_mul_of_one_le_right zero_le this
  have e2 : ∀ γ : Γ, ∫⁻ m, ENNReal.ofReal (α m) * C.indicator 1 (γ.1 * m) ∂μ =
      ∫⁻ m, ENNReal.ofReal (α (γ.1⁻¹ * m)) * C.indicator 1 m ∂μ := fun γ => by
    rw [← lintegral_mul_left_eq_self (μ := μ) (fun m => ENNReal.ofReal (α (γ.1⁻¹ * m)) * C.indicator 1 m) γ.1]
    simp only [inv_mul_cancel_left]
  have mi : Measurable (C.indicator (1 : G → ℝ≥0∞)) := measurable_one.indicator hC
  have tot : ∫⁻ m, ENNReal.ofReal (α m) * ∑' γ : Γ, C.indicator 1 (γ.1 * m) ∂μ = μ C := by
    simp only [← ENNReal.tsum_mul_left]
    rw [lintegral_tsum (f := fun (γ : Γ) m => ENNReal.ofReal (α m) * C.indicator 1 (γ.1 * m)) fun γ => (hαm.mul (mi.comp (measurable_const_mul _))).aemeasurable]
    simp only [e2]
    rw [← lintegral_tsum (f := fun (γ : Γ) m => ENNReal.ofReal (α (γ.1⁻¹ * m)) * C.indicator 1 m) fun γ => ((hαm.comp (measurable_const_mul _)).mul mi).aemeasurable]
    simp only [ENNReal.tsum_mul_right]
    have s1 : ∀ m, ∑' γ : Γ, ENNReal.ofReal (α (γ.1⁻¹ * m)) = 1 := fun m => by
      rw [← tsum_ofReal_eq_one_of_hasSum (Γ := Γ) (β := fun γ => α (γ.1 * m)) (fun γ => hα.2.1 _) (hα.2.2 m)]
      exact (Equiv.inv Γ).tsum_eq (fun γ : Γ => ENNReal.ofReal (α (γ.1 * m)))
    simp only [s1, one_mul]
    rw [lintegral_indicator_one hC]
  unfold HasFiniteIntegral
  calc ∫⁻ m, ‖α m * B m‖ₑ ∂μ ≤ ∫⁻ m, ENNReal.ofReal c * (ENNReal.ofReal (α m) * ∑' γ : Γ, C.indicator 1 (γ.1 * m)) ∂μ :=
        lintegral_mono fun m => (hind m).trans (le_of_eq (by ring))
    _ = ENNReal.ofReal c * μ C := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, tot]
    _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf.lt_top
theorem iso_null (a : ℚ → G) (ha : ∀ s t, a (s + t) = a s * a t) (hr : ∀ s, μ.map (· * a s) = μ) {S C C' : Set G}
    (hS : MeasurableSet S) (hC : MeasurableSet C) (hC' : μ C' ≠ ⊤) (hsub : ∀ s : ℚ, 0 ≤ s → s ≤ 1 → ∀ m ∈ C, m * a s ∈ C') (ε : ℚ) (hε : 0 < ε) :
    μ (C ∩ {m | m ∈ S ∧ ∀ q : ℚ, 0 < |q| → |q| < ε → m * a q ∉ S}) = 0 := by
  set Z := C ∩ {m | m ∈ S ∧ ∀ q : ℚ, 0 < |q| → |q| < ε → m * a q ∉ S} with hZ
  have hZm : MeasurableSet Z := by
    have hP : MeasurableSet {m | ∀ q : ℚ, 0 < |q| → |q| < ε → m * a q ∉ S} := by
      have : {m | ∀ q : ℚ, 0 < |q| → |q| < ε → m * a q ∉ S} = ⋂ q : ℚ, ⋂ (_ : 0 < |q|), ⋂ (_ : |q| < ε), (fun m => m * a q) ⁻¹' Sᶜ := by
        ext m; simp
      rw [this]
      exact MeasurableSet.iInter fun q => MeasurableSet.iInter fun _ => MeasurableSet.iInter fun _ => (measurable_mul_const _) hS.compl
    exact hC.inter (hS.inter hP)
  by_contra hx
  obtain ⟨L, hL⟩ := ENNReal.exists_nat_mul_gt hx hC'
  have a0 : a 0 = 1 := by
    have := ha 0 0
    simpa using this
  have ainv : ∀ s, a (-s) * a s = 1 := fun s => by rw [← ha]; simp [a0]
  set δ : ℚ := min ε 1 / (L + 1) with hδ
  have hm : (0 : ℚ) < min ε 1 := lt_min hε one_pos
  have hL1 : (0 : ℚ) < L + 1 := by positivity
  have δ0 : 0 < δ := div_pos hm hL1
  have δL : ∀ l : ℕ, l < L → l * δ < min ε 1 := fun l hl => by
    rw [hδ, ← mul_div_assoc, div_lt_iff₀ hL1]
    have : (l : ℚ) < L + 1 := by exact_mod_cast (by omega : l < L + 1)
    nlinarith
  let T : ℕ → Set G := fun l => (fun m => m * a (-(l * δ))) ⁻¹' Z
  have Tm : ∀ l, MeasurableSet (T l) := fun l => (measurable_mul_const _) hZm
  have Tμ : ∀ l, μ (T l) = μ Z := fun l => by
    have := hr (-(l * δ))
    conv_rhs => rw [← this]
    rw [Measure.map_apply (measurable_mul_const _) hZm]
  have Tsub : ∀ l, l < L → T l ⊆ C' := fun l hl m hm' => by
    have h1 := hsub (l * δ) (by positivity) ((δL l hl).le.trans (min_le_right _ _)) _ hm'.1
    have : m * a (-(l * δ)) * a (l * δ) = m := by rw [mul_assoc, ainv, mul_one]
    rwa [this] at h1
  have Td : ∀ l ∈ Finset.range L, ∀ l' ∈ Finset.range L, l < l' → Disjoint (T l) (T l') := fun l hl l' hl' hll => by
    rw [Set.disjoint_left]
    intro m h1 h2
    have hl1 := Finset.mem_range.1 hl
    have hl2 := Finset.mem_range.1 hl'
    have b1 := δL l hl1
    have b2 := δL l' hl2
    have c0 : (l : ℚ) < l' := by exact_mod_cast hll
    set q : ℚ := l * δ - l' * δ with hq
    have qn : q < 0 := by rw [hq]; nlinarith
    have ql : |q| < ε := by
      rw [abs_of_neg qn, hq]
      have : (0 : ℚ) ≤ l * δ := by positivity
      have : l' * δ < ε := b2.trans_le (min_le_left _ _)
      linarith
    have e : m * a (-(l * δ)) * a q = m * a (-(l' * δ)) := by
      rw [mul_assoc, ← ha]
      congr 2
      rw [hq]; ring
    exact h1.2.2 q (abs_pos.2 qn.ne) ql (e ▸ h2.2.1)
  have sum : ∑ l ∈ Finset.range L, μ (T l) ≤ μ C' := by
    rw [← measure_biUnion_finset (fun l hl l' hl' hne => ?_) fun l _ => Tm l]
    · exact measure_mono (Set.iUnion₂_subset fun l hl => Tsub l (Finset.mem_range.1 hl))
    · rcases lt_or_gt_of_ne hne with h | h
      · exact Td l hl l' hl' h
      · exact (Td l' hl' l hl h).symm
  simp only [Tμ, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at sum
  exact absurd sum (not_le.2 hL)
end FundamentalDomainFolding
end C
end TwistedTraceFormula
