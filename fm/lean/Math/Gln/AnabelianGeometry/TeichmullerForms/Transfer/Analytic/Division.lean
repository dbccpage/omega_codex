import Gln.AnabelianGeometry.TeichmullerForms.Transfer.Analytic.HormanderEstimate

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Transfer.Analytic
open Filter Topology Set MeasureTheory Complex ComplexConjugate

variable {d : ℕ} {M : RiemannDomain d} {J : Type*} {S : Finset J} {u : J → M → ℂ} {f g : M → ℂ} {E E' φ : M → ℝ}

def bergman (E : M → ℝ) : Submodule ℂ (M → ℂ) where
  carrier := {f | (∀ p, SmoothAt ℂ f p) ∧ MemLp (fun p => f p / E p) 2}
  zero_mem' := ⟨fun _ => smoothAt_const 0, by simp⟩
  add_mem' h h' := ⟨fun p => (h.1 p).add (h'.1 p), by simpa [add_div, Pi.add_def] using h.2.add h'.2⟩
  smul_mem' c _ h := ⟨fun p => (smoothAt_const c).mul (h.1 p), by simpa [mul_div_assoc] using h.2.const_mul c⟩

theorem memLp_div_iff (hE : Continuous E) (hf : Continuous f) :
    MemLp (fun p => f p / E p) 2 ↔ Integrable fun p => ‖f p‖ ^ 2 / E p ^ 2 := by
  rw [memLp_two_iff_integrable_sq_norm (Measurable.aestronglyMeasurable (by fun_prop))]
  simp [div_pow]

theorem mem_bergman (hE : Continuous E) :
    f ∈ bergman E ↔ (∀ p, SmoothAt ℂ f p) ∧ Integrable fun p => ‖f p‖ ^ 2 / E p ^ 2 :=
  and_congr_right fun h => memLp_div_iff hE (continuous_of_smoothAt h)

structure IsWeight (E : M → ℝ) : Prop where
  continuous : Continuous E
  pos : ∀ p, 0 < E p

theorem IsWeight.mul (h : IsWeight E) (h' : IsWeight E') : IsWeight fun p => E p * E' p :=
  ⟨h.1.mul h'.1, fun p => mul_pos (h.2 p) (h'.2 p)⟩

theorem IsWeight.div (h : IsWeight E) (h' : IsWeight E') : IsWeight fun p => E p / E' p :=
  ⟨h.1.div h'.1 fun p => (h'.2 p).ne', fun p => div_pos (h.2 p) (h'.2 p)⟩

theorem IsWeight.pow (h : IsWeight E) (n : ℕ) : IsWeight fun p => E p ^ n := ⟨h.1.pow n, fun p => pow_pos (h.2 p) n⟩

theorem memLp_mul_div (h : IsWeight E) (h' : IsWeight E') (hf : f ∈ bergman E) (hg : Continuous g) (c : ℝ)
    (hc : ∀ p, ‖g p‖ * E p ≤ c * E' p) : MemLp (fun p => f p * g p / E' p) 2 := by
  have := h'.1
  have := continuous_of_smoothAt hf.1
  refine hf.2.of_le_mul (c := c) (Measurable.aestronglyMeasurable (by fun_prop)) (ae_of_all _ fun p => ?_)
  rw [norm_div, norm_div, norm_mul, Complex.norm_of_nonneg (h.2 p).le, Complex.norm_of_nonneg (h'.2 p).le, mul_div,
    div_le_div_iff₀ (h'.2 p) (h.2 p)]
  linear_combination ‖f p‖ * hc p

theorem mul_mem_bergman (h : IsWeight E) (h' : IsWeight E') (hf : f ∈ bergman E) (hg : ∀ p, SmoothAt ℂ g p) (c : ℝ)
    (hc : ∀ p, ‖g p‖ * E p ≤ c * E' p) : f * g ∈ bergman E' :=
  ⟨fun p => (hf.1 p).mul (hg p), memLp_mul_div h h' hf (continuous_of_smoothAt hg) c hc⟩

theorem bergman_mono (h : IsWeight E) (h' : IsWeight E') (c : ℝ) (hc : ∀ p, E p ≤ c * E' p) : bergman E ≤ bergman E' :=
  fun f hf => by simpa using mul_mem_bergman (g := 1) h h' hf (fun _ => smoothAt_const 1) c (by simpa)

theorem bergman_congr (h : IsWeight E) (h' : IsWeight E') (c : ℝ) (hc : ∀ p, |Real.log (E p) - Real.log (E' p)| ≤ c) :
    bergman E = bergman E' := by
  refine le_antisymm (bergman_mono h h' c.exp fun p => ?_) (bergman_mono h' h c.exp fun p => ?_) <;>
  · rw [← Real.exp_log (h.2 p), ← Real.exp_log (h'.2 p), ← Real.exp_add, Real.exp_le_exp]
    linarith [abs_le.1 (hc p)]

theorem mem_of_contraction {V H : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (T : V →ₗ[ℂ] H) (hT : ∀ x, T x = 0 → x = 0) (U : Submodule ℂ V) {κ : ℝ} (hκ : κ < 1)
    (h : ∀ x, ∃ y ∈ U, ‖T (x - y)‖ ^ 2 ≤ κ * ‖T x‖ ^ 2) (x : V) : x ∈ U := by
  obtain ⟨_, ⟨y, hy, rfl⟩, ho⟩ := Submodule.HasOrthogonalProjection.exists_orthogonal (K := U.map T) (T x)
  rw [← map_sub] at ho
  obtain ⟨y', h1, h2⟩ := h (x - y)
  rw [map_sub, norm_sub_sq (𝕜 := ℂ), inner_eq_zero_symm.1 (ho _ ⟨y', h1, rfl⟩), map_zero] at h2
  have h3 : T (x - y) = 0 := by
    by_contra h0
    nlinarith [sq_nonneg ‖T y'‖, pow_pos (norm_pos_iff.2 h0) 2]
  exact sub_eq_zero.1 (hT _ h3) ▸ hy

variable (E) in
def bergmanToLp : bergman E →ₗ[ℂ] Lp ℂ 2 (volume : Measure M) where
  toFun f := f.2.2.toLp
  map_add' f g := MemLp.toLp_congr _ (f.2.2.add g.2.2) (ae_of_all _ fun _ => add_div ..)
  map_smul' c f := MemLp.toLp_congr _ (f.2.2.const_smul c) (ae_of_all _ fun _ => mul_div_assoc ..)

theorem bergmanToLp_apply (f : bergman E) : ∀ᵐ p, bergmanToLp E f p = f.1 p / E p := f.2.2.coeFn_toLp

theorem norm_bergmanToLp (f : bergman E) : ‖bergmanToLp E f‖ ^ 2 = ∫ p, ‖f.1 p‖ ^ 2 / E p ^ 2 := by
  rw [norm_sq_eq_integral]
  exact integral_congr_ae ((bergmanToLp_apply f).mono fun p hp => by simp [hp, div_pow])

theorem bergman_le_of_contraction (hE : IsWeight E) [FiniteDimensional ℂ (bergman E)] {U : Submodule ℂ (M → ℂ)} {κ : ℝ}
    (hκ : κ < 1) (h : ∀ f ∈ bergman E, ∃ g ∈ bergman E, g ∈ U ∧
      ∫ p, ‖f p - g p‖ ^ 2 / E p ^ 2 ≤ κ * ∫ p, ‖f p‖ ^ 2 / E p ^ 2) : bergman E ≤ U := by
  refine fun f hf => mem_of_contraction (bergmanToLp E) (fun g hg => ?_) (U.comap (bergman E).subtype) hκ (fun f => ?_) ⟨f, hf⟩
  · refine Subtype.ext (Measure.eq_of_ae_eq (μ := volume) ?_ (continuous_of_smoothAt g.2.1) continuous_zero)
    filter_upwards [Lp.eq_zero_iff_ae_eq_zero.1 hg, bergmanToLp_apply g] with p a b
    simpa [(hE.2 p).ne'] using b.symm.trans a
  · obtain ⟨g, h1, h2, h3⟩ := h f f.2
    exact ⟨⟨g, h1⟩, h2, by simpa only [norm_bergmanToLp, Submodule.coe_sub, Pi.sub_apply] using h3⟩

theorem norm_orthogonal_sq_le (a b : J → ℂ) {i : J} (hi : i ∈ S) {Q : ℝ} {P : ℂ} (hQ : ∑ k ∈ S, ‖a k‖ ^ 2 = Q)
    (hP : ∑ k ∈ S, conj (a k) * b k = P) (h0 : 0 < Q) :
    ‖Q * b i - P * a i‖ ^ 2 ≤ (Q - ‖a i‖ ^ 2) * (Q * ∑ k ∈ S, ‖b k‖ ^ 2 - ‖P‖ ^ 2) := by
  classical
  have h1 : ∑ k ∈ S, conj (a k) * (Q * b k - P * a k) = 0 := by
    simp only [mul_sub, mul_left_comm (conj (a _)), Finset.sum_sub_distrib, ← Finset.mul_sum, hP, conj_mul',
      ← ofReal_pow, ← ofReal_sum, hQ]
    ring
  have e k : ‖Q * b k - P * a k‖ ^ 2 =
      Q ^ 2 * ‖b k‖ ^ 2 + ‖P‖ ^ 2 * ‖a k‖ ^ 2 - 2 * Q * (conj P * (conj (a k) * b k)).re := by
    simp [Complex.sq_norm, normSq_apply]; ring
  have h2 : ∑ k ∈ S, ‖Q * b k - P * a k‖ ^ 2 = Q * (Q * ∑ k ∈ S, ‖b k‖ ^ 2 - ‖P‖ ^ 2) := by
    simp only [e, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← re_sum, hP, hQ, conj_mul',
      ← ofReal_pow, ofReal_re]
    ring
  have := norm_sum_mul_sq_le (S.erase i) (fun k => conj (a k)) fun k => Q * b k - P * a k
  simp only [Finset.sum_erase_eq_sub hi, h1, h2, norm_conj, hQ, zero_sub, norm_neg, norm_mul] at this
  exact le_of_mul_le_mul_left (by linarith) h0

theorem norm_delBar_conj_div_le {p : M} (hu : ∀ i ∈ S, SmoothAt ℂ (u i) p) {i : J} (hi : i ∈ S) {Q : M → ℝ}
    (hQ : ∀ q, Q q = ∑ k ∈ S, ‖u k q‖ ^ 2) (h0 : 0 < Q p) (ξ : Fin d → ℂ) :
    ‖delBar (fun q => conj (u i q) * ((Q q)⁻¹ : ℝ)) p ξ‖ ^ 2 ≤
      (Q p - ‖u i p‖ ^ 2) / Q p ^ 2 * levi (fun q => Real.log (Q q)) p ξ := by
  have hs := (smoothPshAt_sum_norm_sq hu).1
  have hl := levi_log_sum_norm_sq ξ hu (hQ p ▸ h0.ne')
  have h1 := diff_sum_norm_sq ξ hu 1
  have h2 := diff_sum_norm_sq ξ hu I
  simp only [← hQ, one_smul] at hs hl h1 h2
  generalize hP : ∑ k ∈ S, conj (u k p) * diff (u k) p ξ = P at hl h1 h2
  have e : delBar (fun q => conj (u i q) * ((Q q)⁻¹ : ℝ)) p ξ =
      conj (Q p * diff (u i) p ξ - P * u i p) * ((Q p ^ 2)⁻¹ : ℝ) := by
    rw [delBar_mul _ (hu i hi).real.conj (hs.inv h0.ne').ofReal]
    simp only [delBar, diff_conj _ (hu i hi).real, diff_ofReal _ (hs.inv h0.ne'),
      diff_comp_real _ hs (hasDerivAt_inv h0.ne'), h1, h2, (hu i hi).diff_smul]
    rw [show (Q p)⁻¹ = Q p * (Q p ^ 2)⁻¹ by field_simp]
    generalize (Q p ^ 2)⁻¹ = r
    apply Complex.ext <;> simp <;> ring
  rw [e, hl, norm_mul, norm_conj, Complex.norm_of_nonneg (by positivity)]
  linear_combination (Q p ^ 2)⁻¹ ^ 2 * norm_orthogonal_sq_le _ _ hi (hQ p).symm hP h0

theorem bergman_le_span_mul (hM : M.IsPseudoconvex) (hφ : ∀ p, SmoothPshAt φ p) (hu : ∀ p, ∀ i ∈ S, SmoothAt ℂ (u i) p)
    {N : M → ℝ} (hN : IsWeight N) (hQ : ∀ p, N p ^ 2 = ∑ i ∈ S, ‖u i p‖ ^ 2) {m : ℝ} (h0 : 0 < m) (hm : S.card ≤ m)
    (hE : IsWeight E) (he : ∀ p, Real.exp (φ p + m * Real.log (N p ^ 2)) = E p ^ 2)
    (hfin : FiniteDimensional ℂ (bergman fun p => E p * N p)) :
    (bergman fun p => E p * N p) ≤ Submodule.span ℂ (u '' S) * bergman E := by
  refine bergman_le_of_contraction (hE.mul hN) (κ := (S.card - 1) / m) ((div_lt_one h0).2 (by linarith)) fun f hf => ?_
  have hp p := pow_pos (hN.2 p) 2
  have hs p := (smoothPshAt_sum_norm_sq (hu p)).1
  have hl p := smoothPshAt_log_sum_norm_sq (hu p) (hQ p ▸ (hp p).ne')
  simp only [← hQ] at hs hl
  have hsq p i (hi : i ∈ S) : ‖u i p‖ ^ 2 ≤ N p ^ 2 :=
    hQ p ▸ Finset.single_le_sum (f := fun i => ‖u i p‖ ^ 2) (fun _ _ => sq_nonneg _) hi
  have hle p i (hi : i ∈ S) : ‖u i p‖ ≤ N p := le_of_sq_le_sq (hsq p i hi) (hN.2 p).le
  let w i p : ℂ := conj (u i p) * ((N p ^ 2)⁻¹ : ℝ)
  let a i p := ‖f p‖ ^ 2 * ((N p ^ 2 - ‖u i p‖ ^ 2) / (N p ^ 2) ^ 2) / m
  have ha p i (hi : i ∈ S) : 0 ≤ a i p := by have := sub_nonneg.2 (hsq p i hi); positivity
  have hsum p : ∑ i ∈ S, a i p / E p ^ 2 = (S.card - 1) / m * (‖f p‖ ^ 2 / (E p * N p) ^ 2) := by
    simp only [a, ← Finset.sum_div, ← Finset.mul_sum, Finset.sum_sub_distrib, ← hQ, Finset.sum_const, nsmul_eq_mul]
    field_simp [(hN.2 p).ne']
  have hai i (hi : i ∈ S) : Integrable fun p => a i p / E p ^ 2 := by
    have := hE.1; have := hN.1
    have := continuous_of_smoothAt hf.1
    have := continuous_of_smoothAt (hu · i hi)
    refine (((mem_bergman (hE.mul hN).1).1 hf).2.const_mul ((S.card - 1) / m)).mono'
      (Measurable.aestronglyMeasurable (by simp only [a]; fun_prop)) (ae_of_all _ fun p => ?_)
    have h k hk := div_nonneg (ha p k hk) (sq_nonneg (E p))
    rw [← hsum, Real.norm_of_nonneg (h i hi)]
    exact Finset.single_le_sum h hi
  have key i (hi : i ∈ S) : ∃ h ∈ bergman E, Integrable (fun p => ‖f p * w i p - h p‖ ^ 2 / E p ^ 2) ∧
      ∫ p, ‖f p * w i p - h p‖ ^ 2 / E p ^ 2 ≤ ∫ p, a i p / E p ^ 2 := by
    have hw p : SmoothAt ℝ (w i) p := (hu p i hi).real.conj.mul ((hs p).inv (hp p).ne').ofReal
    have hv p := (hf.1 p).real.mul (hw p)
    obtain ⟨h, h1, h2⟩ := hormander_estimate hM (fun p => (hφ p).add ((hl p).const_mul h0.le)) hv (ha · i hi)
      (by simpa only [he] using hai i hi) fun p ξ => by
        rw [delBar_mul _ (hf.1 p).real (hw p), (hf.1 p).delBar_eq_zero, mul_zero, add_zero, norm_mul,
          levi_add _ (hφ p).1 ((hl p).const_mul h0.le).1, levi_const_mul _ (hl p).1, mul_add, ← mul_assoc,
          div_mul_cancel₀ _ h0.ne']
        linear_combination ‖f p‖ ^ 2 * norm_delBar_conj_div_le (hu p) hi hQ (hp p) ξ + mul_nonneg (ha p i hi) ((hφ p).2 ξ)
    simp only [he] at h2
    have h3 := memLp_mul_div (hE.mul hN) hE hf (continuous_of_smoothAt hw) 1 fun p => by
      have := hN.2 p; have := hE.2 p
      simp only [w, norm_mul, norm_conj, Complex.norm_of_nonneg (inv_pos.2 (hp p)).le]
      field_simp
      exact hle p i hi
    have h4 := (memLp_div_iff hE.1 (continuous_of_smoothAt fun p => (hv p).sub (h1 p).real)).2 h2.1
    exact ⟨h, ⟨h1, by simpa [Pi.sub_def, sub_div] using h3.sub h4⟩, h2⟩
  choose! h h1 h2 h3 using key
  refine ⟨∑ i ∈ S, h i * u i, sum_mem fun i hi => mul_mem_bergman hE (hE.mul hN) (h1 i hi) (hu · i hi) 1 fun p => by
    nlinarith [hle p i hi, hE.2 p],
    sum_mem fun i hi => Submodule.mul_mem_mul_rev (Submodule.subset_span ⟨i, hi, rfl⟩) (h1 i hi), ?_⟩
  have := Finset.sum_le_sum h3
  simp only [← integral_finsetSum _ h2, ← integral_finsetSum _ hai, hsum, integral_const_mul] at this
  refine (integral_mono_of_nonneg (ae_of_all _ fun p => by positivity) (integrable_finsetSum _ h2)
    (ae_of_all _ fun p => ?_)).trans this
  have e : ∑ i ∈ S, w i p * u i p = 1 := by
    simp only [w, mul_right_comm _ _ (u _ p), conj_mul', ← Finset.sum_mul, ← ofReal_pow, ← ofReal_sum, ← hQ]
    rw [← ofReal_mul, mul_inv_cancel₀ (hp p).ne', ofReal_one]
  have := norm_sum_mul_sq_le S (fun i => f p * w i p - h i p) (u · p)
  simp only [sub_mul, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum, e, mul_one, ← hQ] at this
  simp only [Finset.sum_apply, Pi.mul_apply, ← Finset.sum_div, mul_pow, div_mul_eq_div_div_swap]
  exact div_le_div_of_nonneg_right ((div_le_iff₀ (hp p)).2 this) (sq_nonneg _)

end MainClauses.AnabelianReciprocity.Forms.Transfer.Analytic
