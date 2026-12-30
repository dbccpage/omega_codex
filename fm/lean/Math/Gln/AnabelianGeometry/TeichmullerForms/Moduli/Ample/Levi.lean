import Gln.AnabelianGeometry.TeichmullerForms.Transfer.Analytic.Domain

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Moduli.Ample
open Filter Topology InnerProductSpace Laplacian Transfer.Analytic

def LeviAtLeast (u : ℂ → ℝ) (c : ℝ) : Prop :=
  ∃ h r : ℂ → ℝ, HarmonicAt h 0 ∧ h 0 = u 0 ∧ ContinuousAt r 0 ∧ c ≤ r 0 ∧
    ∀ᶠ s in 𝓝 0, h s + ‖s‖ ^ 2 * r s ≤ u s

theorem tendsto_second_difference {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {u : E → ℝ} {a : E}
    (hu : ContDiffAt ℝ 2 u a) (e : E) :
    Tendsto (fun t : ℝ => (u (a + t • e) + u (a + t • -e) - (u a + u a)) / t ^ 2) (𝓝[≠] 0)
      (𝓝 (fderiv ℝ (fderiv ℝ u) a e e)) := by
  have hl (e : E) (t : ℝ) : HasDerivAt (fun t : ℝ => a + t • e) e t := by
    simpa using (hasDerivAt_id t).smul_const e
  have ht (e : E) : Tendsto (fun t : ℝ => a + t • e) (𝓝 0) (𝓝 a) := by
    simpa using (hl e 0).continuousAt.tendsto
  have h₁ (e : E) : ∀ᶠ t : ℝ in 𝓝 0, HasDerivAt (fun t : ℝ => u (a + t • e)) (fderiv ℝ u (a + t • e) e) t :=
    ((ht e).eventually (hu.eventually (by simp))).mono fun t h =>
      (h.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t (hl e t)
  have h₂ (e : E) : HasDerivAt (fun t : ℝ => fderiv ℝ u (a + t • e) e) (fderiv ℝ (fderiv ℝ u) a e e) 0 := by
    simpa using (((hu.fderiv_right (m := 1) le_rfl).differentiableAt
      one_ne_zero).hasFDerivAt.comp_hasDerivAt_of_eq 0 (hl e 0) (by simp)).clm_apply (hasDerivAt_const _ e)
  refine HasDerivAt.lhopital_zero_nhdsNE (g' := fun t => 2 * t)
    (((h₁ e).and (h₁ (-e))).mono (fun t h => (h.1.add h.2).sub_const _) |>.filter_mono nhdsWithin_le_nhds)
    (.of_forall fun t => by simpa using hasDerivAt_pow 2 t)
    (eventually_nhdsWithin_of_forall fun t h => mul_ne_zero two_ne_zero h)
    (.mono_left (tendsto_sub_nhds_zero_iff.2 ?_) nhdsWithin_le_nhds)
    (((continuous_pow 2).tendsto' 0 0 (by simp)).mono_left nhdsWithin_le_nhds) ?_
  · exact (hu.continuousAt.tendsto.comp (ht e)).add (hu.continuousAt.tendsto.comp (ht (-e)))
  · convert ((h₂ e).fun_add (h₂ (-e))).tendsto_slope_zero.div_const 2 using 2
    · simp; ring
    · simp

theorem LeviAtLeast.le_levi {d : ℕ} {M : RiemannDomain d} {φ : M → ℝ} {p : M} {ξ : Fin d → ℂ} {c : ℝ}
    (hc : LeviAtLeast (fun s => φ (sheet p (M.proj p + s • ξ))) c) (hφ : SmoothAt ℝ φ p) :
    c ≤ levi φ p ξ := by
  obtain ⟨h, r, hh, h₀, hr, hle, H⟩ := hc
  have hs := contDiffAt_infty.1 hφ 2
  have hd (ξ) : diff (diff φ · ξ) p ξ = fderiv ℝ (fderiv ℝ fun x => φ (sheet p x)) (M.proj p) ξ ξ := by
    rw [diff, EventuallyEq.fderiv_eq ((eventually_diff_sheet φ p).mono fun _ e => DFunLike.congr_fun e ξ),
      fderiv_clm_apply ((hs.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero) (by simp)]
    simp
  have ht (e : ℂ) : Tendsto (fun t : ℝ => t • e) (𝓝[≠] 0) (𝓝 0) :=
    (Continuous.tendsto' (by fun_prop) _ _ (by simp)).mono_left nhdsWithin_le_nhds
  have key (e : ℂ) (he : ‖e‖ = 1) :
      r 0 + r 0 ≤ diff (diff φ · (e • ξ)) p (e • ξ) - fderiv ℝ (fderiv ℝ h) 0 e e := by
    rw [hd]
    refine le_of_tendsto_of_tendsto ((hr.tendsto.comp (ht e)).add (hr.tendsto.comp (ht (-e))))
      ((tendsto_second_difference hs _).sub (tendsto_second_difference hh.1 e)) ?_
    filter_upwards [(ht e).eventually H, (ht (-e)).eventually H, self_mem_nhdsWithin]
      with t h₁ h₂ (ht : t ≠ 0)
    simp only [norm_smul, norm_neg, he, mul_one, Real.norm_eq_abs, sq_abs, smul_assoc, neg_smul] at h₁ h₂
    rw [← sub_div, le_div_iff₀ (by positivity)]
    simp only [Function.comp_apply, zero_add, h₀, zero_smul, add_zero]
    linarith
  have h₁ := hh.2.self_of_nhds
  have h₂ := key 1 (by simp)
  simp only [laplacian_eq_iteratedFDeriv_complexPlane, iteratedFDeriv_two_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Pi.zero_apply, one_smul] at h₁ h₂
  rw [levi]
  linarith [key .I (by simp)]

end MainClauses.AnabelianReciprocity.Forms.Moduli.Ample
