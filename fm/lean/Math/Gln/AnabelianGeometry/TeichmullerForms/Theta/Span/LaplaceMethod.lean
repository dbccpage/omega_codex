import Mathlib

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Theta.Span
open Filter Topology MeasureTheory Metric Real ComplexConjugate
open scoped InnerProductSpace

variable {d : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {α : Type*} {𝓕 : Filter α}

theorem eventually_forall_mem {Y : Type*} [TopologicalSpace Y] {K : Set Y} (hK : IsCompact K)
    {P : α → Y → Prop} (h : ∀ y ∈ K, ∀ᶠ q in 𝓕 ×ˢ 𝓝 y, P q.1 q.2) : ∀ᶠ a in 𝓕, ∀ y ∈ K, P a y :=
  (Eventually.curry (p := fun q => P q.1 q.2) (hK.mem_prod_nhdsSet_of_forall h)).mono
    fun _ h => h.self_of_nhdsSet

theorem norm_circleAverage_le_const {f : ℂ → ℂ} {C : ℝ} (h : ∀ ζ, ‖ζ‖ = 1 → ‖f ζ‖ ≤ C) :
    ‖circleAverage f 0 1‖ ≤ C := by
  have := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := 2 * π)
    fun θ _ => h (circleMap 0 1 θ) (by simp)
  rw [circleAverage_def, norm_smul, norm_inv, inv_mul_le_iff₀ (by simp [pi_pos])]
  simpa [mul_comm] using this

theorem integral_circleAverage {h : (Fin d → ℂ) → ℂ} {b : ℝ → ℝ} (hh : Continuous h)
    (hb : Integrable fun u : Fin d → ℂ => b ‖u‖) (hle : ∀ u, ‖h u‖ ≤ b ‖u‖) :
    Integrable (fun u => circleAverage (fun ζ => h (ζ • u)) 0 1) ∧
      ∫ u, circleAverage (fun ζ => h (ζ • u)) 0 1 = ∫ u, h u := by
  have hi : Integrable (Function.uncurry fun u θ => h (circleMap 0 1 θ • u))
      (volume.prod (volume.restrict (Set.Ioc 0 (2 * π)))) :=
    (hb.comp_fst _).mono' (Continuous.aestronglyMeasurable (by fun_prop))
      (.of_forall fun q => (hle _).trans (by simp [norm_smul]))
  have hrot (θ : ℝ) : ∫ u, h (circleMap 0 1 θ • u) = ∫ u, h u := by
    have m := volume_preserving_pi fun _ : Fin d => (rotation (Circle.exp θ)).measurePreserving
    conv_rhs => rw [← m.map_eq, integral_map m.aemeasurable hh.aestronglyMeasurable]
    simp [circleMap, Pi.smul_def]
  simp only [circleAverage_def, intervalIntegral.integral_of_le two_pi_pos.le]
  refine ⟨hi.integral_prod_left.smul ((2 * π)⁻¹), ?_⟩
  rw [integral_smul, integral_integral_swap hi]
  simp only [hrot, setIntegral_const, volume_real_Ioc_of_le two_pi_pos.le, sub_zero,
    inv_smul_smul₀ two_pi_pos.ne']

theorem tendsto_integral_sub_value {h g : ℕ → (Fin d → ℂ) → ℂ} {m : (Fin d → ℂ) → ℂ} {b : ℝ → ℝ} {C : ℝ}
    (hb : Integrable fun u : Fin d → ℂ => b ‖u‖) (hm : Integrable m)
    (hrot : ∀ (ζ : ℂ) u, ‖ζ‖ = 1 → m (ζ • u) = m u) (hh : ∀ n, Continuous (h n))
    (hle : ∀ᶠ n in atTop, ∀ u, ‖h n u‖ ≤ b ‖u‖) (hg₀ : ∀ᶠ n in atTop, ‖g n 0‖ ≤ C)
    (hg : ∀ u, ∀ᶠ q in atTop ×ˢ 𝓝 u, DifferentiableAt ℂ (g q.1) q.2)
    (hlim : ∀ u, Tendsto (fun q : ℕ × _ => h q.1 q.2 - m u * g q.1 q.2) (atTop ×ˢ 𝓝 u) (𝓝 0)) :
    Tendsto (fun n => (∫ u, h n u) - (∫ u, m u) * g n 0) atTop (𝓝 0) := by
  have hav := hle.mono fun n => integral_circleAverage (hh n) hb
  have := tendsto_integral_filter_of_dominated_convergence (μ := volume) (l := atTop) (f := fun _ => 0)
    (F := fun n u => circleAverage (fun ζ => h n (ζ • u)) 0 1 - m u * g n 0) (fun u => b ‖u‖ + ‖m u‖ * C)
    (hav.mono fun n h => (h.1.sub (hm.mul_const _)).1) ?_ (hb.add (hm.norm.mul_const C))
    (.of_forall fun u => ?_)
  · rw [integral_zero] at this
    refine this.congr' (hav.mono fun n h => ?_)
    simp only [integral_sub h.1 (hm.mul_const _), h.2, integral_mul_const]
  · filter_upwards [hle, hg₀] with n h₁ h₂
    exact .of_forall fun u => norm_sub_le_of_le
      (norm_circleAverage_le_const fun ζ hζ => by simpa [norm_smul, hζ] using h₁ (ζ • u))
      (norm_mul_le_of_le le_rfl h₂)
  have T (ζ : ℂ) : Tendsto (Prod.map (id : ℕ → ℕ) (· • u)) (atTop ×ˢ 𝓝 ζ) (atTop ×ˢ 𝓝 (ζ • u)) :=
    tendsto_id.prodMap (tendsto_id.smul_const u)
  refine nhds_basis_closedBall.tendsto_right_iff.2 fun ε hε => ?_
  filter_upwards [eventually_forall_mem (isCompact_closedBall (0 : ℂ) |1|)
      (P := fun n ζ => DifferentiableAt ℂ (g n) (ζ • u)) fun ζ _ => (T ζ).eventually (hg _),
    eventually_forall_mem (𝓕 := atTop) (isCompact_sphere (0 : ℂ) 1)
      (P := fun n ζ => h n (ζ • u) - m u * g n (ζ • u) ∈ closedBall 0 ε) fun ζ hζ => by
        rw [← hrot ζ u (by simpa using hζ)]
        exact (T ζ).eventually ((hlim _).eventually (closedBall_mem_nhds _ hε))] with n h₁ h₂
  have hd : DifferentiableOn ℂ (fun ζ : ℂ => m u * g n (ζ • u)) (closedBall 0 |1|) := fun ζ hζ =>
    (((h₁ ζ hζ).comp ζ (differentiableAt_id.smul_const u)).const_mul _).differentiableWithinAt
  have e := (hd.diffContOnCl_ball le_rfl).circleAverage
  rw [zero_smul] at e
  rw [mem_closedBall_zero_iff, ← e, ← circleAverage_fun_sub
    (ContinuousOn.circleIntegrable' (by have := hh n; fun_prop))
    (hd.continuousOn.mono sphere_subset_closedBall).circleIntegrable']
  exact norm_circleAverage_le_const fun ζ hζ => by simpa using h₂ ζ (by simpa)

theorem integrable_exp_neg_norm_sq {a : ℝ} (ha : 0 < a) :
    Integrable fun u : Fin d → ℂ => exp (-(a * ‖u‖ ^ 2)) := by
  obtain ⟨k, hk⟩ := exists_gt (Module.finrank ℝ (Fin d → ℂ) : ℝ)
  have hk₀ : 0 ≤ k := (Nat.cast_nonneg _).trans hk.le
  refine ((integrable_one_add_norm hk).const_mul (exp (k ^ 2 / a))).mono'
    (Continuous.aestronglyMeasurable (by fun_prop)) (.of_forall fun u => ?_)
  rw [norm_of_nonneg (exp_pos _).le, rpow_def_of_pos (by positivity), ← exp_add, exp_le_exp]
  have h₁ := log_le_sub_one_of_pos (x := 1 + ‖u‖) (by positivity)
  have h₂ : k * ‖u‖ - a * ‖u‖ ^ 2 ≤ k ^ 2 / a := by
    rw [le_div_iff₀ ha]; nlinarith [sq_nonneg (k - 2 * a * ‖u‖)]
  nlinarith

def cosine (w v : H) : ℝ := ‖⟪w, v⟫_ℂ‖ / (‖w‖ * ‖v‖)

theorem cosine_nonneg (w v : H) : 0 ≤ cosine w v := by unfold cosine; positivity

theorem cosine_self {v : H} (h : v ≠ 0) : cosine v v = 1 := by simp [cosine, sq, h]

theorem cosine_smul {c : ℂ} (hc : c ≠ 0) (w : H) : cosine (c • w) = cosine w := by
  ext v
  rw [cosine, inner_smul_left, norm_mul, norm_smul, Complex.norm_conj, mul_assoc,
    mul_div_mul_left _ _ (by simpa), cosine]

theorem tendsto_cosine {f g : α → H} {w v : H} (hf : Tendsto f 𝓕 (𝓝 w)) (hg : Tendsto g 𝓕 (𝓝 v))
    (hw : w ≠ 0) (hv : v ≠ 0) : Tendsto (fun a => cosine (f a) (g a)) 𝓕 (𝓝 (cosine w v)) :=
  (hf.inner hg).norm.div (hf.norm.mul hg.norm) (by positivity)

def area (w v : H) : ℝ := (‖w‖ * ‖v‖) ^ 2 - ‖⟪w, v⟫_ℂ‖ ^ 2

theorem area_smul (c : ℂ) (w v : H) : area w (c • v) = ‖c‖ ^ 2 * area w v := by
  simp only [area, inner_smul_right, norm_mul, norm_smul]; ring

theorem area_sub (w v : H) : area w (v - w) = area w v := by
  have e : ⟪w, w⟫_ℂ = (‖w‖ ^ 2 : ℝ) := by simp
  simp only [area, inner_sub_right, mul_pow, norm_sub_rev v, norm_sub_sq (𝕜 := ℂ) w, e, Complex.sq_norm,
    Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im,
    RCLike.re_to_complex]
  ring

theorem one_sub_cosine_sq {w v : H} (hw : w ≠ 0) (hv : v ≠ 0) :
    1 - cosine w v ^ 2 = area w v / (‖w‖ * ‖v‖) ^ 2 := by
  unfold cosine area; field_simp

theorem tendsto_pow_exp {l : α → ℕ} {c : α → ℝ} {t : ℝ} (hc : Tendsto c 𝓕 (𝓝 1))
    (h : Tendsto (fun a => l a * (1 - c a ^ 2)) 𝓕 (𝓝 t)) :
    Tendsto (fun a => c a ^ l a) 𝓕 (𝓝 (exp (-t / 2))) := by
  have hpos := hc.eventually (lt_mem_nhds one_pos)
  have h' := h.neg.div (hc.pow 2) (by simp)
  rw [one_pow, div_one] at h'
  have : Tendsto (fun a => l a * log (c a ^ 2)) 𝓕 (𝓝 (-t)) := by
    refine h'.squeeze' h.neg (hpos.mono fun a ha => ?_) (hpos.mono fun a ha => ?_)
    · grw [← one_sub_inv_le_log_of_pos (by positivity)]
      apply le_of_eq; simp only [Pi.div_apply]; field_simp; ring
    · grw [log_le_sub_one_of_pos (by positivity)]; linarith
  refine (this.div_const 2).rexp.congr' (hpos.mono fun a ha => ?_)
  simp only [log_pow]
  rw [← rpow_natCast, rpow_def_of_pos ha]; congr 1; push_cast; ring

section scaling
variable {l : ℕ → ℕ} {z : ℕ → Fin d → ℂ} {z₀ : Fin d → ℂ} {v : (Fin d → ℂ) → H}

theorem tendsto_rescale (hl : Tendsto l atTop atTop) (hz : Tendsto z atTop (𝓝 z₀)) (u : Fin d → ℂ) :
    Tendsto (fun q : ℕ × _ => z q.1 + (√(l q.1))⁻¹ • q.2) (atTop ×ˢ 𝓝 u) (𝓝 z₀) := by
  simpa using (hz.comp tendsto_fst).add
    (((tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp hl)).inv_tendsto_atTop.comp
      tendsto_fst).smul (tendsto_snd (g := 𝓝 u)))

theorem exists_profile (hl : Tendsto l atTop atTop) (hz : Tendsto z atTop (𝓝 z₀))
    (hv : AnalyticAt ℂ v z₀) (h₀ : v z₀ ≠ 0) :
    ∃ m : (Fin d → ℂ) → ℝ, Continuous m ∧ (∀ u, 0 < m u) ∧ (∀ (ζ : ℂ) u, ‖ζ‖ = 1 → m (ζ • u) = m u) ∧
      ∀ u, Tendsto (fun q : ℕ × _ => cosine (v (z q.1)) (v (z q.1 + (√(l q.1))⁻¹ • q.2)) ^ l q.1)
        (atTop ×ˢ 𝓝 u) (𝓝 (m u)) := by
  refine ⟨fun u => exp (-(area (v z₀) (fderiv ℂ v z₀ u) / (‖v z₀‖ * ‖v z₀‖) ^ 2) / 2),
    by unfold area; fun_prop, fun _ => exp_pos _, fun ζ u h => by simp [area_smul, h], fun u => ?_⟩
  have z₁ := hz.comp (tendsto_fst (g := 𝓝 u))
  have z₂ := tendsto_rescale hl hz u
  have v₁ := hv.continuousAt.tendsto.comp z₁
  have v₂ := hv.continuousAt.tendsto.comp z₂
  refine tendsto_pow_exp (cosine_self h₀ ▸ tendsto_cosine v₁ v₂ h₀ h₀) ?_
  have hu : Tendsto (fun q : ℕ × (Fin d → ℂ) => (√(l q.1) : ℂ) • (z q.1 + (√(l q.1))⁻¹ • q.2 - z q.1))
      (atTop ×ˢ 𝓝 u) (𝓝 u) := by
    refine tendsto_snd.congr' (((hl.eventually_gt_atTop 0).prod_inl _).mono fun q hq => ?_)
    dsimp only
    rw [add_sub_cancel_left, Complex.coe_smul, smul_inv_smul₀ (by positivity)]
  have hΔ : Tendsto (fun q : ℕ × (Fin d → ℂ) =>
      (√(l q.1) : ℂ) • (v (z q.1 + (√(l q.1))⁻¹ • q.2) - v (z q.1))) (atTop ×ˢ 𝓝 u) (𝓝 (fderiv ℂ v z₀ u)) := by
    have := ((Asymptotics.isLittleO_one_iff ℝ).1 (((Asymptotics.isBigO_refl _ _).smul_isLittleO
      (hv.hasStrictFDerivAt.isLittleO.comp_tendsto (z₂.prodMk_nhds z₁))).trans_isBigO (hu.isBigO_one ℝ))).add
        (((fderiv ℂ v z₀).continuous.tendsto u).comp hu)
    simpa only [Function.comp_def, zero_add, map_smul, ← smul_add, sub_add_cancel] using this
  refine ((((v₁.norm.mul hΔ.norm).pow 2).sub ((v₁.inner (𝕜 := ℂ) hΔ).norm.pow 2)).div
    ((v₁.norm.mul v₂.norm).pow 2) (by positivity)).congr' ?_
  filter_upwards [v₁.eventually_ne h₀, v₂.eventually_ne h₀] with q h₁ h₂
  simp only [Function.comp_apply, Pi.div_apply] at h₁ h₂ ⊢
  rw [← area, area_smul, area_sub, one_sub_cosine_sq h₁ h₂]
  simp [mul_div_assoc]

end scaling

structure IsSesquiholomorphic (U : Set (Fin d → ℂ)) (Ψ : (Fin d → ℂ) → (Fin d → ℂ) → ℂ) : Prop where
  diagonal : ContinuousOn (fun z => Ψ z z) U
  left : ∀ z, DifferentiableOn ℂ (Ψ · z) U
  right : ∀ z, DifferentiableOn ℂ (fun z' => conj (Ψ z z')) U

structure IsCutoff (U : Set (Fin d → ℂ)) (v : (Fin d → ℂ) → H) (χ : (Fin d → ℂ) → ℝ) : Prop where
  isOpen : IsOpen U
  analytic : AnalyticOnNhd ℂ v U
  ne_zero : ∀ z, v z ≠ 0
  continuous : Continuous χ
  compact : HasCompactSupport χ
  subset : tsupport χ ⊆ U
  mem : ∀ z, χ z ∈ Set.Icc 0 1

def localIntegral (v : (Fin d → ℂ) → H) (χ : (Fin d → ℂ) → ℝ) (l : ℕ) (J : (Fin d → ℂ) → ℂ) : ℂ :=
  √l ^ Module.finrank ℝ (Fin d → ℂ) • ∫ z, χ z • (J z / (‖v z‖ ^ l) ^ 2)

namespace IsCutoff
variable {U : Set (Fin d → ℂ)} {v : (Fin d → ℂ) → H} {χ : (Fin d → ℂ) → ℝ} (h : IsCutoff U v χ) {C : ℝ}
include h

theorem continuous_integrand {J : (Fin d → ℂ) → ℂ} (hJ : ContinuousOn J U) (l : ℕ) :
    Continuous fun z => χ z • (J z / (‖v z‖ ^ l) ^ 2) := by
  have := h.analytic.continuousOn
  exact (h.continuous.continuousOn.smul (hJ.div (g := fun z => ((‖v z‖ : ℂ) ^ l) ^ 2) (by fun_prop)
    fun z _ => by simp [h.ne_zero])).continuous_of_tsupport_subset h.isOpen
      ((tsupport_smul_subset_left _ _).trans h.subset)

theorem integrable {J : (Fin d → ℂ) → ℂ} (hJ : ContinuousOn J U) (l : ℕ) :
    Integrable fun z => χ z • (J z / (‖v z‖ ^ l) ^ 2) :=
  (h.continuous_integrand hJ l).integrable_of_hasCompactSupport h.compact.smul_right

theorem norm_integrand_le {w : H} (hw : ‖w‖ = 1) {l : ℕ} {z : Fin d → ℂ} {c : ℂ} (hc : ‖c‖ ≤ C * ‖v z‖ ^ l) :
    ‖χ z • (c * ⟪v z, w⟫_ℂ ^ l / (‖v z‖ ^ l) ^ 2)‖ ≤ χ z * (C * cosine w (v z) ^ l) := by
  have := h.ne_zero z
  have hχ := (h.mem z).1
  simp only [norm_smul, norm_div, norm_mul, norm_pow, Complex.norm_real, norm_norm, norm_of_nonneg hχ,
    cosine, hw, one_mul, div_pow, norm_inner_symm w]
  grw [hc]
  apply le_of_eq; field_simp

variable {l : ℕ → ℕ} {w : ℕ → H} {Ψ : ℕ → (Fin d → ℂ) → (Fin d → ℂ) → ℂ}

theorem tendsto_far (hC : 0 ≤ C) (hl : Tendsto l atTop atTop) (hw : ∀ n, ‖w n‖ = 1)
    (hle : ∀ n z z', ‖Ψ n z z'‖ ≤ C * ‖v z‖ ^ l n) {w' : ℕ → H} {w₀ : H} (hw' : Tendsto w' atTop (𝓝 w₀))
    (hw₀ : w₀ ≠ 0) (he : ∀ᶠ n in atTop, cosine (w n) = cosine (w' n)) (hfar : ∀ z ∈ U, cosine w₀ (v z) < 1) :
    Tendsto (fun n => localIntegral v χ (l n) fun z => Ψ n z z * ⟪v z, w n⟫_ℂ ^ l n) atTop (𝓝 0) := by
  have T {β : Type} {𝓖 : Filter β} {f : β → H} (hf : Tendsto f 𝓖 (𝓝 w₀)) (z) (hz : z ∈ tsupport χ) :=
    tendsto_cosine (hf.comp tendsto_fst)
      ((h.analytic z (h.subset hz)).continuousAt.tendsto.comp tendsto_snd) hw₀ (h.ne_zero z)
  obtain ⟨η, hη, hη₀, hη₁⟩ := ((eventually_forall_mem (𝓕 := 𝓝[<] (1 : ℝ)) h.compact
    (P := fun η z => cosine w₀ (v z) < η) fun z hz => (T tendsto_const_nhds z hz).eventually_lt
      (tendsto_fst.mono_right nhdsWithin_le_nhds) (hfar z (h.subset hz))).and (Ioo_mem_nhdsLT one_pos)).exists
  have lim := ((tendsto_pow_const_mul_const_pow_of_lt_one (Module.finrank ℝ (Fin d → ℂ)) hη₀.le hη₁).comp
    hl).mul_const ((∫ z, χ z) * C)
  rw [zero_mul] at lim
  refine squeeze_zero_norm' ?_ lim
  filter_upwards [he, eventually_forall_mem h.compact (P := fun n z => cosine (w' n) (v z) ≤ η)
    fun z hz => (T hw' z hz).eventually_le_const (hη z hz)] with n h₁ h₂
  have hI := norm_integral_le_of_norm_le (μ := volume)
    ((h.continuous.integrable_of_hasCompactSupport h.compact).mul_const (C * η ^ l n))
    (.of_forall fun z => (h.norm_integrand_le (hw n) (hle n z z)).trans (by
      by_cases hz : χ z = 0
      · simp [hz]
      rw [h₁]; gcongr
      exacts [(h.mem z).1, cosine_nonneg _ _, h₂ z (subset_tsupport _ hz)]))
  have hs : √(l n) ≤ l n := sqrt_le_iff.2 ⟨by positivity, mod_cast Nat.le_self_pow two_ne_zero _⟩
  rw [localIntegral, norm_smul, norm_of_nonneg (by positivity)]
  grw [hs, hI, integral_mul_const]
  apply le_of_eq; simp only [Function.comp_apply]; ring

theorem tendsto_near (hC : 0 ≤ C) (hl : Tendsto l atTop atTop) (hw : ∀ n, ‖w n‖ = 1)
    (hle : ∀ n z z', ‖Ψ n z z'‖ ≤ C * ‖v z‖ ^ l n) (hΨ : ∀ n, IsSesquiholomorphic U (Ψ n)) {a : ℝ} (ha : 0 < a)
    (hdecay : ∀ z ∈ U, ∀ z' ∈ U, cosine (v z) (v z') ≤ exp (-(a * ‖z' - z‖ ^ 2))) {z : ℕ → Fin d → ℂ}
    {z₀ : Fin d → ℂ} (hz : Tendsto z atTop (𝓝 z₀)) (hz₀ : z₀ ∈ U)
    (he : ∀ᶠ n in atTop, cosine (w n) = cosine (v (z n))) :
    ∃ ρ > 0, Tendsto (fun n => localIntegral v χ (l n) (fun z => Ψ n z z * ⟪v z, w n⟫_ℂ ^ l n) -
      (χ z₀ * ρ : ℝ) * (Ψ n (z n) (z n) / ⟪w n, v (z n)⟫_ℂ ^ l n)) atTop (𝓝 0) := by
  obtain ⟨m, hm, hpos, hrot, hlim⟩ := exists_profile hl hz (h.analytic z₀ hz₀) (h.ne_zero z₀)
  let Z (n) (u : Fin d → ℂ) := z n + (√(l n))⁻¹ • u
  have hZ (u) : Tendsto (fun q : ℕ × _ => Z q.1 q.2) (atTop ×ˢ 𝓝 u) (𝓝 z₀) := tendsto_rescale hl hz u
  have hU := h.isOpen.mem_nhds hz₀
  replace hlim (u) : Tendsto (fun q : ℕ × _ => cosine (w q.1) (v (Z q.1 q.2)) ^ l q.1) (atTop ×ˢ 𝓝 u)
      (𝓝 (m u)) := (hlim u).congr' ((he.prod_inl _).mono fun q hq => by simp only [hq, Z])
  have hgauss : ∀ᶠ n in atTop, ∀ u, Z n u ∈ U → cosine (w n) (v (Z n u)) ^ l n ≤ exp (-(a * ‖u‖ ^ 2)) := by
    filter_upwards [he, hz.eventually hU, hl.eventually_gt_atTop 0] with n h₁ h₂ h₃ u hu
    rw [h₁]
    refine (pow_le_pow_left₀ (cosine_nonneg _ _) (hdecay _ h₂ _ hu) _).trans (le_of_eq ?_)
    rw [← exp_nat_mul]; congr 1
    simp [Z, norm_smul, mul_pow]; field_simp
  have hint : Integrable fun u => m u ^ 2 := by
    refine (integrable_exp_neg_norm_sq ha).mono' (hm.pow 2).aestronglyMeasurable (.of_forall fun u => ?_)
    have T : Tendsto (fun n : ℕ => (n, u)) atTop (atTop ×ˢ 𝓝 u) := tendsto_id.prodMk tendsto_const_nhds
    have h₁ := le_of_tendsto ((hlim u).comp T)
      ((hgauss.and (((hZ u).comp T).eventually hU)).mono fun n hn => hn.1 u hn.2)
    have h₂ : exp (-(a * ‖u‖ ^ 2)) ≤ 1 := exp_le_one_iff.2 (neg_nonpos.2 (by positivity))
    rw [norm_of_nonneg (sq_nonneg _)]; nlinarith [hpos u]
  refine ⟨∫ u, m u ^ 2, integral_pos_of_integrable_nonneg_nonzero (hm.pow 2) hint (fun _ => sq_nonneg _)
    (pow_pos (hpos 0) 2).ne', ?_⟩
  have hnorm (n y) : ‖⟪w n, v y⟫_ℂ ^ l n‖ = cosine (w n) (v y) ^ l n * ‖v y‖ ^ l n := by
    rw [← mul_pow, cosine, hw, one_mul, div_mul_cancel₀ _ (by simp [h.ne_zero]), norm_pow]
  have hdiv {n y} {c : ℂ} {B : ℝ} (hc : ‖c‖ ≤ B * ‖v y‖ ^ l n) :
      ‖c / ⟪w n, v y⟫_ℂ ^ l n‖ ≤ B / cosine (w n) (v y) ^ l n := by
    grw [norm_div, hc, hnorm, mul_div_mul_right _ _ (by simp [h.ne_zero])]
  have hne (u) : ∀ᶠ q : ℕ × _ in atTop ×ˢ 𝓝 u, ⟪w q.1, v (Z q.1 q.2)⟫_ℂ ^ l q.1 ≠ 0 :=
    ((hlim u).eventually_ne (hpos u).ne').mono fun q hq => norm_ne_zero_iff.1 <| by
      rw [hnorm]; exact mul_ne_zero hq (by simp [h.ne_zero])
  let J (n y) := χ y • (Ψ n y y * ⟪v y, w n⟫_ℂ ^ l n / (‖v y‖ ^ l n) ^ 2)
  have hJ (n) : Continuous (J n) := h.continuous_integrand
    ((hΨ n).diagonal.mul ((h.analytic.continuousOn.inner continuousOn_const).pow _)) _
  refine (tendsto_integral_sub_value (h := fun n u => J n (Z n u)) (C := C)
    (g := fun n u => Ψ n (Z n u) (z n) / ⟪w n, v (Z n u)⟫_ℂ ^ l n) (m := fun u => (χ z₀ * m u ^ 2 : ℝ))
    (b := fun r => C * exp (-(a * r ^ 2))) ((integrable_exp_neg_norm_sq ha).const_mul C)
    (hint.const_mul _).ofReal (fun ζ u hζ => by rw [hrot ζ u hζ]) (fun n => (hJ n).comp (by fun_prop))
    (hgauss.mono fun n hn u => ?_) (he.mono fun n hn => ?_) (fun u => ?_) fun u => ?_).congr fun n => ?_
  · refine (h.norm_integrand_le (hw n) (hle _ _ _)).trans ?_
    by_cases hχ : χ (Z n u) = 0
    · rw [hχ, zero_mul]; positivity
    have := (h.mem (Z n u)).1
    grw [hn u (h.subset (subset_tsupport _ hχ)), (h.mem _).2, one_mul]
  · exact (hdiv (hle _ _ _)).trans (by simp [Z, hn, cosine_self (h.ne_zero _)])
  · filter_upwards [hne u, (hZ u).eventually hU] with q h₁ h₂
    exact DifferentiableAt.comp (f := Z q.1) q.2 ((((hΨ q.1).left (z q.1)).differentiableAt
      (h.isOpen.mem_nhds h₂)).mul ((((innerSL ℂ (w q.1)).differentiableAt.comp _
        (h.analytic _ h₂).differentiableAt).pow (l q.1)).inv h₁)) (by fun_prop)
  · obtain ⟨R, hR, hball⟩ := Metric.mem_nhds_iff.1 hU
    have z₁ := hz.comp (tendsto_fst (g := 𝓝 u))
    have hweight := ((h.continuous.tendsto z₀).comp (hZ u)).mul ((hlim u).pow 2)
    have lim := (hweight.norm.mul (((((hZ u).dist (tendsto_const_nhds (x := z₀))).add
      (z₁.dist (tendsto_const_nhds (x := z₀)))).const_mul (2 * C / R)).div (hlim u) (hpos u).ne')).add
        ((hweight.sub_const (χ z₀ * m u ^ 2)).norm.mul ((tendsto_const_nhds (x := C)).div (hlim u) (hpos u).ne'))
    simp only [dist_self, add_zero, mul_zero, zero_div, sub_self, norm_zero, zero_mul, Pi.div_apply,
      Function.comp_apply] at lim
    refine squeeze_zero_norm' ?_ lim
    filter_upwards [hne u, (hZ u).eventually (ball_mem_nhds _ hR), z₁.eventually (ball_mem_nhds _ hR)]
    rintro ⟨n, u'⟩
    dsimp only [Function.comp_apply]
    generalize Z n u' = y
    intro h₁ h₂ h₃
    have schwarz {y'} (hy : y' ∈ ball z₀ R) := Complex.dist_le_div_mul_dist_of_mapsTo_ball
      (R₂ := 2 * C * ‖v y‖ ^ l n) (((hΨ n).right y).mono hball) (fun y' _ => by
        rw [mem_closedBall, Complex.dist_conj_conj, dist_eq_norm]
        linarith [norm_sub_le_of_le (hle n y y') (hle n y z₀)]) hy
    simp only [Complex.dist_conj_conj] at schwarz
    have hΔ : ‖Ψ n y y - Ψ n y (z n)‖ ≤ 2 * C / R * (dist y z₀ + dist (z n) z₀) * ‖v y‖ ^ l n := by
      grw [← dist_eq_norm, dist_triangle_right _ _ (Ψ n y z₀), schwarz h₂, schwarz h₃]
      apply le_of_eq; ring
    refine le_of_eq_of_le (congrArg _ ?_) (norm_add_le_of_le
      (norm_mul_le_of_le (Complex.norm_real _).le (hdiv hΔ))
      (norm_mul_le_of_le (Complex.norm_real _).le (hdiv (hle n y (z n)))))
    have e := Complex.conj_mul' (⟪w n, v y⟫_ℂ ^ l n)
    rw [hnorm, map_pow, inner_conj_symm, ← eq_div_iff h₁] at e
    have : (‖v y‖ : ℂ) ≠ 0 := by simp [h.ne_zero]
    simp only [J, e, Complex.real_smul]
    generalize ⟪w n, v y⟫_ℂ ^ l n = b at h₁
    push_cast; field_simp; ring
  · rw [integral_complex_ofReal, integral_const_mul,
      Measure.integral_comp_inv_smul_of_nonneg volume (fun u => J n (z n + u)) (sqrt_nonneg _),
      integral_add_left_eq_self]
    simp only [Z, smul_zero, add_zero]; rfl

end IsCutoff
end MainClauses.AnabelianReciprocity.Forms.Theta.Span
