import Gln.AnabelianGeometry.TeichmullerForms.Moduli.Kobayashi.Lifting

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Moduli.Kobayashi
open Polynomial Filter Topology Metric

variable {I : Type} {l : Filter I}

theorem tendsto_det {J : Type} [Fintype J] [DecidableEq J] (M : I → J → J → ℂ) {Q : J → ℂ[X]}
    (hQ : LinearIndependent ℂ Q) {a : ℂ} (ha : ∃ j, (Q j).eval a ≠ 0) {v : I → ℂ → J → ℂ}
    (hv : ∀ z j, Tendsto (v · z j) l (𝓝 ((Q j).eval z)))
    (h : ∀ δ > 0, ∃ᶠ z in 𝓝[≠] a, ∀ᶠ i in l, ∀ k, ‖∑ j, M i k j * v i z j‖ ≤ δ) :
    Tendsto (fun i => (Matrix.of (M i)).det) l (𝓝 0) := by
  refine (tendsto_iff_ultrafilter _ _ _).2 fun u hu => ?_
  have (i : I) : ∃ c : ℂ, ‖(c, c • M i)‖ = 1 := by
    have := norm_smul_inv_norm (𝕜 := ℂ) (x := ((1 : ℂ), M i)) (by simp)
    rw [Prod.smul_mk, smul_eq_mul, mul_one] at this
    exact ⟨_, this⟩
  choose c hc using this
  obtain ⟨⟨s, N⟩, h1, hN : Tendsto (fun i => (c i, c i • M i)) u _⟩ :=
    (isCompact_sphere 0 1).ultrafilter_le_nhds' (u.map fun i => (c i, c i • M i))
      (Eventually.of_forall (f := (u : Filter I)) fun i => mem_sphere_zero_iff_norm.2 (hc i))
  have key (k δ) (hδ : δ > 0) : ∃ᶠ z in 𝓝[≠] a, ‖(∑ j, N k j • Q j).eval z‖ ≤ ‖s‖ * δ := (h δ hδ).mono fun z hz => by
    simp only [eval_finsetSum, eval_smul]
    refine le_of_tendsto_of_tendsto (tendsto_finsetSum _ fun j _ =>
      ((hN.snd_nhds.apply_nhds k).apply_nhds j).mul ((hv z j).mono_left hu)).norm (hN.fst_nhds.norm.mul_const δ) ?_
    filter_upwards [hu hz] with i hi
    simpa [mul_assoc, ← Finset.mul_sum] using mul_le_mul_of_nonneg_left (hi k) (norm_nonneg (c i))
  have hs : s ≠ 0 := by
    rintro rfl
    obtain rfl : N = 0 := funext₂ fun k => Fintype.linearIndependent_iff.1 hQ _ <| eq_zero_of_infinite_isRoot _ <|
      frequently_cofinite_iff_infinite.1 (((key k 1 one_pos).mono (by simp)).filter_mono (nhdsNE_le_cofinite a))
    simp at h1
  have hd : (Matrix.of N).det = 0 := Matrix.exists_mulVec_eq_zero_iff.1 ⟨(Q · |>.eval a), Function.ne_iff.2 ha,
    funext fun k => norm_le_zero_iff.1 <| le_of_forall_gt_imp_ge_of_dense fun δ hδ => by
      simpa [eval_finsetSum, mul_div_cancel₀, hs, Matrix.mulVec, dotProduct] using
        le_of_tendsto_of_frequently (Polynomial.continuousWithinAt _).norm (key k (δ / ‖s‖) (by positivity))⟩
  have := ((continuous_id.matrix_det.tendsto (Matrix.of N)).comp hN.snd_nhds).div (hN.fst_nhds.pow (Fintype.card J))
    (pow_ne_zero _ hs)
  rw [id, hd, zero_div] at this
  exact this.congr' ((hN.fst_nhds.eventually_ne hs).mono fun i hi =>
    div_eq_of_eq_mul (pow_ne_zero _ hi) ((Matrix.det_smul (.of (M i)) _).trans (mul_comm _ _)))

variable {A : Type} [CommRing A] {t : I → A →+* ℂ} {t₀ : A →+* ℂ} (ht : ∀ a, Tendsto (t · a) l (𝓝 (t₀ a)))
include ht

theorem tendsto_eval₂ (p : A[X]) {z : I → ℂ} {z₀ : ℂ} (hz : Tendsto z l (𝓝 z₀)) :
    Tendsto (fun i => p.eval₂ (t i) (z i)) l (𝓝 (p.eval₂ t₀ z₀)) := by
  simp only [eval₂_eq_sum_range]
  exact tendsto_finsetSum _ fun k _ => (ht _).mul (hz.pow k)

theorem exists_large_disc {Δ : A[X]} (hΔ : Δ.Monic) {a : ℂ} (ha : (X - C a) ^ 2 ∣ Δ.map t₀) (N : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ ρ : ℕ, ∀ᶠ z in 𝓝[≠] a, ∀ᶠ i in l, N * ‖Δ.eval₂ (t i) z‖ < δ * ‖(ρ * (z - a)) ^ 2‖ ∧
      ∀ ζ ∈ ball 0 1, Δ.eval₂ (t i) (a + (z - a) * Complex.exp (ρ * ζ)) ≠ 0 := by
  obtain ⟨P, hP⟩ := ha
  obtain ⟨ρ, hρ⟩ := ((((tendsto_pow_atTop two_ne_zero).comp tendsto_natCast_atTop_atTop).const_mul_atTop
    hδ).eventually_gt_atTop (N * ‖P.eval a‖)).exists
  have h0 := eventually_nhdsWithin_iff.1
    ((finite_setOfPred_isRoot (hΔ.map t₀).ne_zero).eventually_cofinite_notMem.filter_mono (nhdsNE_le_cofinite a))
  have h1 : ∀ᶠ z in 𝓝 a, ∀ ζ ∈ closedBall 0 1, z ≠ a → Δ.eval₂ t₀ (a + (z - a) * Complex.exp (ρ * ζ)) ≠ 0 :=
    (isCompact_closedBall _ _).eventually_forall_of_forall_eventually fun ζ _ => by
      simpa [eval_map, sub_eq_zero] using (Continuous.tendsto'
        (f := fun p : ℂ × ℂ => a + (p.1 - a) * Complex.exp (ρ * p.2)) (by fun_prop) (a, ζ) a (by simp)).eventually h0
  refine ⟨ρ, eventually_nhdsWithin_iff.2 ?_⟩
  filter_upwards [h1, (P.continuousAt.tendsto.norm.const_mul N).eventually_lt_const hρ] with z h1 h2 (hz : z ≠ a)
  refine (((tendsto_eval₂ ht Δ tendsto_const_nhds).norm.const_mul N).eventually_lt_const ?_).and ?_
  · have := mul_lt_mul_of_pos_right h2 (pow_pos (norm_sub_pos_iff.2 hz) 2)
    simp [← eval_map, hP] at this ⊢
    linarith
  · have : ∀ᶠ p in l ×ˢ 𝓝ˢ (closedBall 0 1), Δ.eval₂ (t p.1) (a + (z - a) * Complex.exp (ρ * p.2)) ≠ 0 :=
      (isCompact_closedBall _ _).mem_prod_nhdsSet_of_forall fun ζ hζ =>
        (tendsto_eval₂ (t := fun p : I × ℂ => t p.1) (fun a => (ht a).comp tendsto_fst) Δ
          (((tendsto_snd.const_mul _).cexp.const_mul _).const_add _)).eventually_ne (h1 ζ hζ hz)
    exact this.curry.mono fun i hi ζ hζ => hi.self_of_nhdsSet ζ (ball_subset_closedBall hζ)

end MainClauses.AnabelianReciprocity.Forms.Moduli.Kobayashi
