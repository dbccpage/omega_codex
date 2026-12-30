import Gln.AbelianVarieties.MumfordTate.TateForms.AutomorphicForms.ModularLambda.Defs
import Gln.AbelianVarieties.MumfordTate.TateForms.AutomorphicForms.ModularLambda.IdentityTheoremCuspForms

open Matrix Topology Filter Complex
open UpperHalfPlane hiding I
open PowerSeries hiding exp sin cos
open scoped MatrixGroups Real
noncomputable section
namespace MumfordTateTateForms.Q.Le
open MumfordTateTateForms.V (UniversalCover₂)
variable {K : IntermediateField ℚ ℂ} {n : ℕ}

variable {lq h k : ℂ → ℂ} {N : ℕ} {p q : ℂ⟦X⟧}
theorem HasExponentialExpansion.add (a : HasExponentialExpansion lq N h p) (b : HasExponentialExpansion lq N k q) : HasExponentialExpansion lq N (fun w => h w + k w) (p + q) := by
  refine ⟨fun t ht => ?_, fun w hw => ?_⟩
  · simpa [add_mul] using (a.1 t ht).add (b.1 t ht)
  · simpa [At, add_mul] using (a.2 w hw).add (b.2 w hw)
theorem HasExponentialExpansion.mul (a : HasExponentialExpansion lq N h p) (b : HasExponentialExpansion lq N k q) : HasExponentialExpansion lq N (fun w => h w * k w) (p * q) := by
  exact ⟨fun t ht => (series_value_cauchy_product (a.1 t ht).hasSum (b.1 t ht).hasSum).summable,
    fun w hw => series_value_cauchy_product (a.2 w hw) (b.2 w hw)⟩
theorem HasExponentialExpansion.const (c : ℂ) : HasExponentialExpansion lq N (fun _ => c) (C c) := by
  have key : ∀ z : ℂ, HasSum (fun j => coeff j (C c : ℂ⟦X⟧) * z ^ j) c := fun z => by
    have := hasSum_single (f := fun j => coeff j (C c : ℂ⟦X⟧) * z ^ j) 0 (fun j hj => by simp [coeff_C, hj])
    simpa using this
  exact ⟨fun t _ => (key t).summable, fun w _ => key _⟩
theorem HasExponentialExpansion.up {p : ℤ⟦X⟧} (a : HasExponentialExpansion lq 1 h (zs p)) (hN : N ≠ 0) : ∃ p', HasExponentialExpansion lq N h (zs p') := by
  classical
  let p' : ℤ⟦X⟧ := .mk fun m => if N ∣ m then coeff (m / N) p else 0
  have inj : Function.Injective (fun j : ℕ => N * j) := fun i j e =>
    Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hN) e
  have comp : ∀ z : ℂ, (fun m => coeff m (zs p') * z ^ m) ∘ (fun j => N * j) =
      fun j => coeff j (zs p) * (z ^ N) ^ j := by
    intro z; funext j
    simp [p', coeff_map, Nat.mul_div_cancel_left j (Nat.pos_of_ne_zero hN), pow_mul]
  have zero : ∀ z : ℂ, ∀ m ∉ Set.range (fun j => N * j), coeff m (zs p') * z ^ m = 0 := by
    intro z m hm
    have : ¬ N ∣ m := fun ⟨j, hj⟩ => hm ⟨j, hj.symm⟩
    simp [p', coeff_map, this]
  refine ⟨p', fun t ht => ?_, fun w hw => ?_⟩
  · rw [← inj.summable_iff (zero t), comp]
    exact a.1 _ (by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) ht hN)
  · have hN' : (N : ℂ) ≠ 0 := by exact_mod_cast hN
    have hz : exp (lq w / N) ^ N = exp (lq w / ((1 : ℕ) : ℂ)) := by
      rw [← Complex.exp_nat_mul, Nat.cast_one, div_one]; congr 1; field_simp
    have := a.2 w hw
    unfold At
    rw [← inj.hasSum_iff (zero _), comp, hz]
    exact this
theorem HasQExpansion₂.comp (a : HasQExpansion₂ N h p) (hl : ∀ w, 0 < w.im → (lq w).re < 0) : HasExponentialExpansion lq N (fun w => h (lq w / (π * I))) p := by
  refine ⟨a.1, fun w hw => ?_⟩
  have e : π * I * (lq w / (π * I)) = lq w := by field_simp
  have him : 0 < (lq w / (π * I)).im := by
    rw [im_div_pi_mul_I]; exact div_pos (by linarith [hl w hw]) Real.pi_pos
  have := a.2 _ him
  simp only at this
  rwa [e] at this
theorem HasQExpansion₂.inv {p : ℤ⟦X⟧} (a : HasQExpansion₂ 1 h (zs p)) (h1 : constantCoeff p = 1) (h0 : ∀ τ ∈ LambdaComplexDomain, h τ ≠ 0) :
    ∃ p', constantCoeff p' = 1 ∧ HasQExpansion₂ 1 (fun τ => (h τ)⁻¹) (zs p') := by
  obtain ⟨hR, hA⟩ := a
  have hq1 : ∀ τ : ℂ, 0 < τ.im → ‖exp (π * I * τ / ((1 : ℕ) : ℂ))‖ < 1 := by
    intro τ hτ
    rw [Complex.norm_exp]
    apply Real.exp_lt_one_iff.2
    simp [Complex.mul_re]
    nlinarith [Real.pi_pos]
  have hfh : ∀ τ : ℂ, 0 < τ.im → ∑' j, coeff j (zs p) * exp (π * I * τ / ((1 : ℕ) : ℂ)) ^ j = h τ :=
    fun τ hτ => (hA τ hτ).tsum_eq
  have key := series_value_invOfUnit hR h1 (fun q q0 hq => by
    obtain ⟨him, e⟩ := log_div_pi_mul_I_im_pos_and_exp q0 hq
    have := hfh _ him
    rw [e] at this
    rw [this]
    exact h0 _ him)
  refine ⟨invOfUnit p 1, by simp, fun t ht => (key t ht).summable, fun τ hτ => ?_⟩
  have := key _ (hq1 τ hτ)
  rwa [hfh τ hτ] at this
theorem HasQExpansion₂.der (a : HasQExpansion₂ 1 h p) : DifferentiableOn ℂ h LambdaComplexDomain ∧ HasQExpansion₂ 1 (fun τ => deriv h τ / (π * I)) (.mk fun j => j * coeff j p) := by
  let c : ℕ → ℂ := fun j => (j : ℂ) * (π * I)
  let F : ℕ → ℂ → ℂ := fun j τ => coeff j p * exp (c j * τ)
  have hF : ∀ j τ, HasDerivAt (F j) (coeff j p * (exp (c j * τ) * (c j * 1))) τ := fun j τ =>
    (((hasDerivAt_id' τ).const_mul (c j)).cexp).const_mul (coeff j p)
  have hsum : ∀ τ : ℂ, 0 < τ.im → HasSum (fun j => F j τ) (h τ) := by
    intro τ hτ
    have := a.2 τ hτ
    unfold At at this
    convert this using 2 with j
    simp only [F, c, Nat.cast_one, div_one, ← Complex.exp_nat_mul]
    ring_nf
  have bound : ∀ s : ℝ, ∀ j (τ : ℂ), s ≤ τ.im → ‖F j τ‖ ≤ ‖coeff j p‖ * Real.exp (-π * s) ^ j := by
    intro s j τ hs
    simp only [F, norm_mul, Complex.norm_exp]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    rw [← Real.exp_nat_mul]
    apply Real.exp_le_exp.2
    simp [c, Complex.mul_re]
    nlinarith [mul_nonneg (mul_nonneg (Nat.cast_nonneg (α := ℝ) j) Real.pi_pos.le) (sub_nonneg.2 hs)]
  have main : ∀ τ0 : ℂ, 0 < τ0.im → DifferentiableAt ℂ h τ0 ∧
      HasSum (fun j => coeff j p * (exp (c j * τ0) * (c j * 1))) (deriv h τ0) := by
    intro τ0 h0
    have hs0 : 0 < τ0.im / 2 := by positivity
    have hU : IsOpen {τ : ℂ | τ0.im / 2 < τ.im} := isOpen_lt continuous_const Complex.continuous_im
    have hτU : τ0 ∈ {τ : ℂ | τ0.im / 2 < τ.im} := by show τ0.im / 2 < τ0.im; linarith
    have hr0 : 0 ≤ Real.exp (-π * (τ0.im / 2)) := (Real.exp_pos _).le
    have hr1 : Real.exp (-π * (τ0.im / 2)) < 1 := Real.exp_lt_one_iff.2 (by nlinarith [Real.pi_pos])
    have hu := summable_of_radius_one a.1 hr0 hr1
    have hdf : ∀ j, DifferentiableOn ℂ (F j) {τ : ℂ | τ0.im / 2 < τ.im} := fun j τ _ =>
      (hF j τ).differentiableAt.differentiableWithinAt
    have hle : ∀ j (w : ℂ), w ∈ {τ : ℂ | τ0.im / 2 < τ.im} →
        ‖F j w‖ ≤ ‖coeff j p‖ * Real.exp (-π * (τ0.im / 2)) ^ j := fun j w hw => bound _ j w (le_of_lt hw)
    have heq : h =ᶠ[𝓝 τ0] fun w => ∑' j, F j w := by
      filter_upwards [hU.mem_nhds hτU] with w hw
      exact (hsum w (lt_trans hs0 hw)).tsum_eq.symm
    have hd := differentiableOn_tsum_of_summable_norm hu hdf hU hle
    refine ⟨((hd τ0 hτU).differentiableAt (hU.mem_nhds hτU)).congr_of_eventuallyEq heq, ?_⟩
    have := hasSum_deriv_of_summable_norm hu hdf hU hle hτU
    rw [heq.deriv_eq]
    convert this using 2 with j
    exact (hF j τ0).deriv.symm
  have hAt : ∀ τ : ℂ, 0 < τ.im → At (.mk fun j => j * coeff j p) (exp (π * I * τ / ((1 : ℕ) : ℂ)))
      (deriv h τ / (π * I)) := by
    intro τ hτ
    have hπ : (π : ℂ) * I ≠ 0 := mul_ne_zero (by exact_mod_cast Real.pi_ne_zero) I_ne_zero
    have := ((main τ hτ).2).div_const (π * I)
    unfold At
    convert this using 2 with j
    simp only [coeff_mk, c, Nat.cast_one, div_one, ← Complex.exp_nat_mul, mul_assoc]
    field_simp
  refine ⟨fun τ hτ => (main τ hτ).1.differentiableWithinAt, fun t ht => ?_, fun τ hτ => hAt τ hτ⟩
  by_cases t0 : t = 0
  · subst t0
    refine summable_of_ne_finset_zero (s := ∅) fun j _ => ?_
    rcases j with _ | j <;> simp
  · obtain ⟨him, e⟩ := log_div_pi_mul_I_im_pos_and_exp t0 ht
    have := (hAt _ him).summable
    rwa [e] at this
theorem HasQExpansion₂.lim (a : HasQExpansion₂ N h p) (hN : N ≠ 0) : Tendsto (fun τ : ℍ => h τ) atImInfty (𝓝 (constantCoeff p)) ∧
    ∀ c > 0, ∃ B, ∀ τ : ℍ, c ≤ τ.im → ‖h τ‖ ≤ B := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero hN
  have hπN : 0 < π / N := div_pos Real.pi_pos hN'
  have hq : ∀ τ : ℍ, ‖exp (π * I * (τ : ℂ) / N)‖ = Real.exp (-(π / N) * τ.im) := by
    intro τ; rw [Complex.norm_exp]; congr 1
    simp [Complex.div_natCast_re, Complex.mul_re]; ring
  have hr : ∀ c : ℝ, 0 < c → 0 < Real.exp (-(π / N) * c) ∧ Real.exp (-(π / N) * c) < 1 := fun c hc =>
    ⟨Real.exp_pos _, Real.exp_lt_one_iff.2 (by nlinarith)⟩
  have hle : ∀ c : ℝ, ∀ τ : ℍ, c ≤ τ.im → ‖exp (π * I * (τ : ℂ) / N)‖ ≤ Real.exp (-(π / N) * c) := by
    intro c τ h; rw [hq]; exact Real.exp_le_exp.2 (by nlinarith)
  have est : ∀ c : ℝ, 0 < c → ∀ τ : ℍ, c ≤ τ.im → ‖h τ - constantCoeff p‖ ≤
      ‖exp (π * I * (τ : ℂ) / N)‖ * ∑' j, ‖coeff (j + 1) p‖ * Real.exp (-(π / N) * c) ^ j :=
    fun c hc τ hτ => power_series_tail_estimate (summable_of_radius_one a.1 (hr c hc).1.le (hr c hc).2) (hle c τ hτ) (a.2 τ τ.2)
  have hT : ∀ c : ℝ, 0 ≤ ∑' j, ‖coeff (j + 1) p‖ * Real.exp (-(π / N) * c) ^ j :=
    fun c => tsum_nonneg fun j => by positivity
  have him : Tendsto (fun τ : ℍ => τ.im) atImInfty atTop := tendsto_comap
  refine ⟨?_, fun c hc => ⟨‖constantCoeff p‖ + Real.exp (-(π / N) * c) *
    ∑' j, ‖coeff (j + 1) p‖ * Real.exp (-(π / N) * c) ^ j, fun τ hτ => ?_⟩⟩
  · rw [tendsto_iff_norm_sub_tendsto_zero]
    have lim : Tendsto (fun τ : ℍ => Real.exp (-(π / N) * τ.im) *
        ∑' j, ‖coeff (j + 1) p‖ * Real.exp (-(π / N) * 1) ^ j) atImInfty (𝓝 0) := by
      rw [show (0 : ℝ) = 0 * ∑' j, ‖coeff (j + 1) p‖ * Real.exp (-(π / N) * 1) ^ j by ring]
      exact (Real.tendsto_exp_atBot.comp (him.const_mul_atTop_of_neg (by linarith))).mul_const _
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ lim
    filter_upwards [him.eventually_ge_atTop 1] with τ hτ
    rw [← hq]; exact est 1 one_pos τ hτ
  · have := est c hc τ hτ
    have h2 := mul_le_mul_of_nonneg_right (hle c τ hτ) (hT c)
    have h3 := norm_le_insert' (h τ) (constantCoeff p)
    linarith
theorem Ari.add (a : Ari p) (b : Ari q) : Ari (p + q) := by
  obtain ⟨⟨c, hc, hi⟩, hf⟩ := a
  obtain ⟨⟨d, hd, hj⟩, hg⟩ := b
  refine ⟨⟨c * d, mul_ne_zero hc hd, fun j => ?_⟩, ?_⟩
  · have : ((c * d : ℕ) : ℂ) * coeff j (p + q) = d * (c * coeff j p) + c * (d * coeff j q) := by
      simp only [map_add]; push_cast; ring
    rw [this]
    exact ((isIntegral_natCast_complex₂ d).mul (hi j)).add ((isIntegral_natCast_complex₂ c).mul (hj j))
  · refine (hf.image2 (· + ·) hg).subset ?_
    rintro _ ⟨σ, rfl⟩
    exact ⟨_, ⟨σ, rfl⟩, _, ⟨σ, rfl⟩, (map_add _ _ _).symm⟩
theorem Ari.mul (a : Ari p) (b : Ari q) : Ari (p * q) := by
  obtain ⟨⟨c, hc, hi⟩, hf⟩ := a
  obtain ⟨⟨d, hd, hj⟩, hg⟩ := b
  refine ⟨⟨c * d, mul_ne_zero hc hd, fun j => ?_⟩, ?_⟩
  · rw [coeff_mul, Finset.mul_sum]
    refine IsIntegral.sum _ fun kl _ => ?_
    have : ((c * d : ℕ) : ℂ) * (coeff kl.1 p * coeff kl.2 q) = (c * coeff kl.1 p) * (d * coeff kl.2 q) := by
      push_cast; ring
    rw [this]; exact (hi _).mul (hj _)
  · refine (hf.image2 (· * ·) hg).subset ?_
    rintro _ ⟨σ, rfl⟩
    exact ⟨_, ⟨σ, rfl⟩, _, ⟨σ, rfl⟩, (map_mul _ _ _).symm⟩
theorem Ari.const {c : ℂ} (a : IsAlgebraic ℚ c) : Ari (C c) := by
  have hz : IsAlgebraic ℤ c := (IsFractionRing.isAlgebraic_iff ℤ ℚ ℂ).2 a
  obtain ⟨y, hy, hi⟩ := hz.exists_integral_multiple
  refine ⟨⟨y.natAbs, Int.natAbs_ne_zero.2 hy, fun j => ?_⟩, ?_⟩
  · rcases j with _ | j
    · have key : ((y.natAbs : ℕ) : ℂ) * c = y • c ∨ ((y.natAbs : ℕ) : ℂ) * c = -(y • c) := by
        rw [zsmul_eq_mul]
        have : ((y.natAbs : ℕ) : ℂ) = ((|y| : ℤ) : ℂ) := by rw [← Int.natCast_natAbs, Int.cast_natCast]
        rw [this]
        rcases abs_choice y with e | e <;> rw [e]
        · left; rfl
        · right; push_cast; ring
      rw [coeff_C, if_pos rfl]
      rcases key with e | e <;> rw [e]
      exacts [hi, hi.neg]
    · simp [coeff_C]; exact isIntegral_zero
  · have hi' : IsIntegral ℚ c := a.isIntegral
    refine (((minpoly ℚ c).rootSet_finite ℂ).image (fun a : ℂ => (C a : ℂ⟦X⟧))).subset ?_
    rintro _ ⟨σ, rfl⟩
    refine ⟨σ c, ?_, by simp [cj]⟩
    rw [Polynomial.mem_rootSet]
    refine ⟨minpoly.ne_zero hi', ?_⟩
    have := Polynomial.aeval_algHom_apply (σ : ℂ →+* ℂ).toRatAlgHom c (minpoly ℚ c)
    rw [minpoly.aeval, map_zero] at this
    exact this
theorem intSeries_arithmetic_and_conj_fixed (p : ℤ⟦X⟧) : Ari (zs p) ∧ ∀ σ, cj σ (zs p) = zs p := by
  have e : ∀ σ : ℂ ≃+* ℂ, cj σ (zs p) = zs p := fun σ => by
    ext j; simp [coeff_map, map_intCast]
  refine ⟨⟨⟨1, one_ne_zero, fun j => ?_⟩, ?_⟩, e⟩
  · simpa [coeff_map] using isIntegral_algebraMap (R := ℤ) (A := ℂ) (x := coeff j p)
  · exact (Set.finite_singleton (zs p)).subset (by rintro _ ⟨σ, rfl⟩; exact e σ)
theorem At.uniq {r : ℝ} (hr : 0 < r) (a : ∀ z : ℂ, z ≠ 0 → ‖z‖ < r → At p z 0) : p = 0 := by
  exact series_eq_zero_of_values_zero hr a
theorem hol_zero {S : Finset ℂ} {x : Pl S} {F : UniversalCover₂ x → ℂ} (hF : Hol F) {κ : ℂ → UniversalCover₂ x} {r : ℝ} (hr : 0 < r)
    (l : Lifts κ fun q => r * q) (a : ∀ w, 0 < w.im → F (κ w) = 0) : F = 0 := by
  exact holomorphic_on_cover_identity_theorem hF hr l a
theorem van (k : ℕ) (F : ℂ → ℂ) (hF : DifferentiableOn ℂ F LambdaComplexDomain) (hT : ∀ τ ∈ LambdaComplexDomain, F (τ + 1) = F τ)
    (hS : ∀ τ ∈ LambdaComplexDomain, F (-1 / τ) = τ ^ k * F τ) (l : Tendsto (fun τ : ℍ => F τ) atImInfty (𝓝 0))
    (hk : k < 12 ∨ k = 12 ∧ ∃ τ ∈ LambdaComplexDomain, F τ = 0) : ∀ τ ∈ LambdaComplexDomain, F τ = 0 := by
  obtain ⟨f, hf⟩ := level_one_cusp_form_of_transformation k F hF hT hS l
  have key : f = 0 := by
    rcases hk with hk | ⟨rfl, τ0, hτ0, hz⟩
    · exact (rank_zero_iff_forall_zero.mp (CuspForm.rank_eq_zero_of_weight_lt_twelve (by exact_mod_cast hk))) f
    · obtain ⟨c, hc⟩ := CuspForm.exists_smul_discriminant_of_weight_eq_twelve f
      have hΔ := ModularForm.discriminant_ne_zero (UpperHalfPlane.mk τ0 hτ0)
      have h1 : (c • CuspForm.discriminant) (UpperHalfPlane.mk τ0 hτ0) = 0 := by
        rw [hc, hf]; simpa using hz
      have h2 : c * ModularForm.discriminant (UpperHalfPlane.mk τ0 hτ0) = 0 := by simpa using h1
      have hc0 : c = 0 := (mul_eq_zero.1 h2).resolve_right hΔ
      rw [← hc, hc0, zero_smul]
  intro τ hτ
  have := hf (UpperHalfPlane.mk τ hτ)
  rw [key] at this
  simpa using this.symm


end MumfordTateTateForms.Q.Le
