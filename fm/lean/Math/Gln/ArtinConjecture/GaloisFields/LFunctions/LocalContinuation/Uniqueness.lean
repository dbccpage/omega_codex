import Mathlib
set_option autoImplicit false
open Complex Filter Topology
noncomputable section
namespace ArtinGaloisProofs.LocalFactorLogarithmicSeries

section fac
variable {ι : Type} [Fintype ι] (c : ι → ℂ) (κ : ι → ℂ) (σ : ι → Bool)
def wf (k : ι) (u : ℂ) : ℂ := c k * exp (κ k * u)
def NumeratorFactorProduct (u : ℂ) : ℂ := ∏ k, (if σ k then 1 - wf c κ k u else 1)
def DenominatorFactorProduct (u : ℂ) : ℂ := ∏ k, (if σ k then 1 else 1 - wf c κ k u)
def SignedFactorProduct (u : ℂ) : ℂ := ∏ k, (if σ k then 1 - wf c κ k u else (1 - wf c κ k u)⁻¹)

theorem eq_numeratorFactorProduct_mul_inv_denominator (u : ℂ) : SignedFactorProduct c κ σ u = NumeratorFactorProduct c κ σ u * (DenominatorFactorProduct c κ σ u)⁻¹ := by
  rw [SignedFactorProduct, NumeratorFactorProduct, DenominatorFactorProduct, ← Finset.prod_inv_distrib, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun k _ => ?_
  by_cases h : σ k <;> simp [h]

theorem wf_diff (k : ι) : Differentiable ℂ (wf c κ k) := by
  unfold wf; fun_prop

theorem Nf_diff : Differentiable ℂ (NumeratorFactorProduct c κ σ) := by
  unfold NumeratorFactorProduct
  have : ∀ k, Differentiable ℂ (fun u => if σ k then 1 - wf c κ k u else 1) := by
    intro k; by_cases h : σ k
    · simp only [h, if_true]; exact (differentiable_const _).sub (wf_diff c κ k)
    · simp only [h]; exact differentiable_const _
  exact Differentiable.fun_finsetProd fun k _ => this k

theorem Df_diff : Differentiable ℂ (DenominatorFactorProduct c κ σ) := by
  unfold DenominatorFactorProduct
  have : ∀ k, Differentiable ℂ (fun u => if σ k then 1 else 1 - wf c κ k u) := by
    intro k; by_cases h : σ k
    · simp only [h]; exact differentiable_const _
    · simp only [h]; exact (differentiable_const _).sub (wf_diff c κ k)
  exact Differentiable.fun_finsetProd fun k _ => this k

theorem zero_one_sub_countable (a b : ℂ) (hb : b ≠ 0) : {u : ℂ | 1 - a * exp (b * u) = 0}.Countable := by
  by_cases ha : a = 0
  · simp [ha]
  refine (Set.countable_range fun n : ℤ => (log a⁻¹ + n * (2 * Real.pi * I)) / b).mono ?_
  intro u hu
  simp only [Set.mem_setOf_eq] at hu
  have e : exp (b * u) = exp (log a⁻¹) := by
    rw [exp_log (inv_ne_zero ha)]
    field_simp
    linear_combination -hu
  obtain ⟨n, hn⟩ := exp_eq_exp_iff_exists_int.1 e
  exact ⟨n, by simp only; rw [← hn]; field_simp⟩

theorem Df_zero_countable (hκ : ∀ k, σ k = false → κ k ≠ 0) : {u : ℂ | DenominatorFactorProduct c κ σ u = 0}.Countable := by
  have hsub : {u : ℂ | DenominatorFactorProduct c κ σ u = 0} ⊆ ⋃ k ∈ {k | σ k = false}, {u : ℂ | 1 - c k * exp (κ k * u) = 0} := by
    intro u hu
    simp only [Set.mem_setOf_eq, DenominatorFactorProduct, Finset.prod_eq_zero_iff, Finset.mem_univ, true_and] at hu
    obtain ⟨k, hk⟩ := hu
    by_cases h : σ k
    · simp [h] at hk
    · simp only [h] at hk
      simp only [Set.mem_iUnion, Set.mem_setOf_eq]
      exact ⟨k, by simpa using h, hk⟩
  refine Set.Countable.mono hsub ?_
  exact Set.Countable.biUnion (Set.to_countable _) fun k hk => zero_one_sub_countable _ _ (hκ k hk)
end fac

section cont
def psi (a : ℝ) (w : ℂ) : ℂ := ((Real.exp w.re - a : ℝ) : ℂ) + (w.im : ℂ) * I

theorem psi_re (a : ℝ) (w : ℂ) : (psi a w).re = Real.exp w.re - a := by simp [psi, Complex.exp_ofReal_re]
theorem psi_im (a : ℝ) (w : ℂ) : (psi a w).im = w.im := by simp [psi]

theorem psi_cont (a : ℝ) : Continuous (psi a) := by
  unfold psi; fun_prop

theorem psi_inj (a : ℝ) : Function.Injective (psi a) := by
  intro w w' h
  have h1 := congrArg Complex.re h
  have h2 := congrArg Complex.im h
  rw [psi_re, psi_re] at h1
  rw [psi_im, psi_im] at h2
  exact Complex.ext (Real.exp_injective (by linarith)) h2

theorem half_diff_countable (a : ℝ) (Z : Set ℂ) (hZ : Z.Countable) :
    IsPreconnected {u : ℂ | -a < u.re ∧ u ∉ Z} := by
  have e : {u : ℂ | -a < u.re ∧ u ∉ Z} = psi a '' (psi a ⁻¹' Z)ᶜ := by
    ext u
    simp only [Set.mem_setOf_eq, Set.mem_image, Set.mem_compl_iff, Set.mem_preimage]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨⟨Real.log (u.re + a), u.im⟩, ?_, ?_⟩
      · have : psi a ⟨Real.log (u.re + a), u.im⟩ = u := by
          apply Complex.ext
          · rw [psi_re]; simp only; rw [Real.exp_log (by linarith)]; ring
          · rw [psi_im]
        rw [this]; exact h2
      · apply Complex.ext
        · rw [psi_re]; simp only; rw [Real.exp_log (by linarith)]; ring
        · rw [psi_im]
    · rintro ⟨w, hw, rfl⟩
      refine ⟨?_, hw⟩
      rw [psi_re]; linarith [Real.exp_pos w.re]
  rw [e]
  have hr : 1 < Module.rank ℝ ℂ := by
    rw [← Module.finrank_eq_rank, Complex.finrank_real_complex]; norm_num
  exact ((hZ.preimage (psi_inj a)).isConnected_compl_of_one_lt_rank hr).isPreconnected.image _
    (psi_cont a).continuousOn

variable {ι : Type} [Fintype ι] (c : ι → ℂ) (κ : ι → ℂ) (σ : ι → Bool)

theorem exist_U (ϑ M : ℝ) (hM : -ϑ / 8 < M) (hκ : ∀ k, σ k = false → κ k ≠ 0)
    (hD : ∀ u : ℂ, |u.re| < ϑ / 8 → DenominatorFactorProduct c κ σ u ≠ 0) (hDM : DenominatorFactorProduct c κ σ M ≠ 0) :
    ∃ U : Set ℂ, IsOpen U ∧ IsPreconnected U ∧ (M : ℂ) ∈ U ∧ U ⊆ {u : ℂ | -ϑ / 8 < u.re} ∧
      {u : ℂ | |u.re| < ϑ / 8} ⊆ U ∧ DifferentiableOn ℂ (SignedFactorProduct c κ σ) U := by
  refine ⟨{u : ℂ | -ϑ / 8 < u.re ∧ u ∉ {u : ℂ | DenominatorFactorProduct c κ σ u = 0}}, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (isOpen_lt continuous_const Complex.continuous_re).inter
      (isOpen_ne_fun (Df_diff c κ σ).continuous continuous_const)
  · have := half_diff_countable (ϑ / 8) _ (Df_zero_countable c κ σ hκ)
    simpa [neg_div] using this
  · exact ⟨by simpa using hM, hDM⟩
  · exact fun u hu => hu.1
  · intro u hu
    simp only [Set.mem_setOf_eq] at hu ⊢
    exact ⟨by linarith [neg_abs_le u.re, (show -ϑ / 8 = -(ϑ / 8) by ring)], hD u hu⟩
  · have h1 : DifferentiableOn ℂ (fun u => NumeratorFactorProduct c κ σ u * (DenominatorFactorProduct c κ σ u)⁻¹)
        {u : ℂ | -ϑ / 8 < u.re ∧ u ∉ {u : ℂ | DenominatorFactorProduct c κ σ u = 0}} :=
      (Nf_diff c κ σ).differentiableOn.mul ((Df_diff c κ σ).differentiableOn.inv fun u hu => hu.2)
    exact h1.congr fun u _ => eq_numeratorFactorProduct_mul_inv_denominator c κ σ u

theorem uniq_M (ϑ M : ℝ) (hϑ : 0 < ϑ) (U : Set ℂ) (G : ℂ → ℂ) (hU : IsOpen U) (hpc : IsPreconnected U)
    (hMU : (M : ℂ) ∈ U) (hS : {u : ℂ | |u.re| < ϑ / 8} ⊆ U) (hG : DifferentiableOn ℂ G U)
    (hGe : ∀ u : ℂ, |u.re| < ϑ / 8 → G u = SignedFactorProduct c κ σ u)
    (hD : ∀ u : ℂ, |u.re| < ϑ / 8 → DenominatorFactorProduct c κ σ u ≠ 0) (hDM : DenominatorFactorProduct c κ σ M ≠ 0) :
    G M = SignedFactorProduct c κ σ M := by
  have ha : AnalyticOnNhd ℂ (fun u => G u * DenominatorFactorProduct c κ σ u) U :=
    (hG.mul (Df_diff c κ σ).differentiableOn).analyticOnNhd hU
  have hb : AnalyticOnNhd ℂ (NumeratorFactorProduct c κ σ) U := (Nf_diff c κ σ).differentiableOn.analyticOnNhd hU
  have hS0 : (0 : ℂ) ∈ {u : ℂ | |u.re| < ϑ / 8} := by simp; linarith
  have hopen : IsOpen {u : ℂ | |u.re| < ϑ / 8} :=
    isOpen_lt (continuous_abs.comp Complex.continuous_re) continuous_const
  have hev : (fun u => G u * DenominatorFactorProduct c κ σ u) =ᶠ[𝓝 0] NumeratorFactorProduct c κ σ := by
    filter_upwards [hopen.mem_nhds hS0] with u hu
    rw [hGe u hu, eq_numeratorFactorProduct_mul_inv_denominator, mul_assoc, inv_mul_cancel₀ (hD u hu), mul_one]
  have := ha.eqOn_of_preconnected_of_eventuallyEq hb hpc (hS hS0) hev hMU
  simp only at this
  rw [eq_numeratorFactorProduct_mul_inv_denominator, ← this, mul_assoc, mul_inv_cancel₀ hDM, mul_one]
end cont

end ArtinGaloisProofs.LocalFactorLogarithmicSeries
