import Mathlib

open MeasureTheory Real
open scoped SchwartzMap FourierTransform ContDiff

namespace GeneralLinearForms.Proofs₂.PartialFourierDecay
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]

lemma slc (Ψ : 𝓢(E × F, ℂ)) (w : F) : ContDiff ℝ ∞ (fun z : E => Ψ (z, w)) :=
  (Ψ.smooth ⊤).comp (by fun_prop)

lemma sl (Ψ : 𝓢(E × F, ℂ)) (m : ℕ) (z : E) (w : F) :
    ‖iteratedFDeriv ℝ m (fun z : E => Ψ (z, w)) z‖ ≤ ‖iteratedFDeriv ℝ m Ψ (z, w)‖ := by
  have e : (fun z : E => Ψ (z, w)) = (fun p : E × F => Ψ (p + (0, w))) ∘ (ContinuousLinearMap.inl ℝ E F) := by
    funext z; simp
  have hc : ContDiff ℝ ∞ (fun p : E × F => Ψ (p + (0, w))) := (Ψ.smooth ⊤).comp (by fun_prop)
  rw [e, ContinuousLinearMap.iteratedFDeriv_comp_right _ hc z (i := m) (by exact_mod_cast le_top), iteratedFDeriv_comp_add_right]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  have h1 : ∏ _i : Fin m, ‖ContinuousLinearMap.inl ℝ E F‖ ≤ 1 :=
    Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun _ _ => ContinuousLinearMap.norm_inl_le_one ℝ E F
  have h2 : (ContinuousLinearMap.inl ℝ E F) z + (0, w) = (z, w) := by simp
  rw [h2]
  exact mul_le_of_le_one_right (norm_nonneg _) h1

lemma dec (Ψ : 𝓢(E × F, ℂ)) (m a N : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (z : E) (w : F),
    ‖iteratedFDeriv ℝ m Ψ (z, w)‖ ≤ C * (1 + ‖z‖) ^ (-(a : ℝ)) * ((1 + ‖w‖) ^ N)⁻¹ := by
  refine ⟨2 ^ (a + N) * (Finset.Iic (a + N, m)).sup (fun m => SchwartzMap.seminorm ℝ m.1 m.2) Ψ, by positivity, fun z w => ?_⟩
  have h := SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℝ) (m := (a + N, m)) le_rfl le_rfl Ψ (z, w)
  have h1 : (1 + ‖z‖) ^ a * (1 + ‖w‖) ^ N ≤ (1 + ‖(z, w)‖) ^ (a + N) := by
    rw [pow_add]
    apply mul_le_mul _ _ (by positivity) (by positivity)
    · exact pow_le_pow_left₀ (by positivity) (by linarith [norm_fst_le (z, w)]) _
    · exact pow_le_pow_left₀ (by positivity) (by linarith [norm_snd_le (z, w)]) _
  rw [Real.rpow_neg (by positivity), Real.rpow_natCast, mul_assoc, ← mul_inv, ← div_eq_mul_inv, le_div_iff₀ (by positivity), mul_comm]
  exact (mul_le_mul_of_nonneg_right h1 (norm_nonneg _)).trans h

variable [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] (ν : Measure E) [ν.IsAddHaarMeasure]

lemma ib (Ψ : 𝓢(E × F, ℂ)) (m N : ℕ) : ∃ C : ℝ, ∀ w : F,
    Integrable (fun z : E => ‖iteratedFDeriv ℝ m (fun z : E => Ψ (z, w)) z‖) ν ∧
    (∫ z, ‖iteratedFDeriv ℝ m (fun z : E => Ψ (z, w)) z‖ ∂ν) * (1 + ‖w‖) ^ N ≤ C := by
  obtain ⟨C, hC, h⟩ := dec Ψ m (Module.finrank ℝ E + 1) N
  have hi : Integrable (fun z : E => (1 + ‖z‖) ^ (-((Module.finrank ℝ E + 1 : ℕ) : ℝ))) ν :=
    integrable_one_add_norm (by push_cast; linarith)
  refine ⟨C * ∫ z : E, (1 + ‖z‖) ^ (-((Module.finrank ℝ E + 1 : ℕ) : ℝ)) ∂ν, fun w => ?_⟩
  have hi2 : Integrable (fun z : E => C * (1 + ‖z‖) ^ (-((Module.finrank ℝ E + 1 : ℕ) : ℝ)) * ((1 + ‖w‖) ^ N)⁻¹) ν :=
    (hi.const_mul C).mul_const _
  have hb : ∀ z : E, ‖iteratedFDeriv ℝ m (fun z : E => Ψ (z, w)) z‖ ≤
      C * (1 + ‖z‖) ^ (-((Module.finrank ℝ E + 1 : ℕ) : ℝ)) * ((1 + ‖w‖) ^ N)⁻¹ := fun z => (sl Ψ m z w).trans (h z w)
  have hcont : Continuous (fun z : E => ‖iteratedFDeriv ℝ m (fun z : E => Ψ (z, w)) z‖) :=
    ((slc Ψ w).continuous_iteratedFDeriv (by exact_mod_cast le_top)).norm
  have hint : Integrable (fun z : E => ‖iteratedFDeriv ℝ m (fun z : E => Ψ (z, w)) z‖) ν :=
    hi2.mono' hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun z => by rw [norm_norm]; exact hb z)
  refine ⟨hint, ?_⟩
  have h1 := integral_mono hint hi2 hb
  rw [integral_mul_const, integral_const_mul] at h1
  have hp : 0 < (1 + ‖w‖) ^ N := by positivity
  calc _ ≤ (C * ∫ z : E, (1 + ‖z‖) ^ (-((Module.finrank ℝ E + 1 : ℕ) : ℝ)) ∂ν) * ((1 + ‖w‖) ^ N)⁻¹ * (1 + ‖w‖) ^ N :=
        mul_le_mul_of_nonneg_right h1 hp.le
    _ = _ := by rw [mul_assoc, inv_mul_cancel₀ hp.ne', mul_one]

lemma four {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] (L : E →L[ℝ] W →L[ℝ] ℝ) (Ψ : 𝓢(E × F, ℂ)) (n N : ℕ) :
    ∃ C : ℝ, ∀ (z0 : E) (v : W) (w : F),
      |L z0 v| ^ n * ‖VectorFourier.fourierIntegral 𝐞 ν L.toLinearMap₁₂ (fun z : E => Ψ (z, w)) v‖ * (1 + ‖w‖) ^ N ≤ ‖z0‖ ^ n * C := by
  choose C hC using fun m => ib ν Ψ m N
  refine ⟨2 ^ n * ∑ m ∈ Finset.range (n + 1), C m, fun z0 v w => ?_⟩
  have h := VectorFourier.pow_mul_norm_iteratedFDeriv_fourierIntegral_le (μ := ν) (K := 0) (N := n) (k := 0) (n := n) L
    ((slc Ψ w).of_le (by exact_mod_cast le_top))
    (fun k m hk _ => by
      have : k = 0 := by simpa using hk
      subst this
      simpa using (hC m w).1) le_rfl le_rfl z0 v
  simp only [pow_zero, one_mul, mul_one, zero_add, Finset.range_one, Finset.singleton_product,
      Finset.sum_map, Function.Embedding.coeFn_mk, norm_iteratedFDeriv_zero, Nat.cast_zero, mul_zero] at h
  have hp : 0 ≤ (1 + ‖w‖) ^ N := by positivity
  refine (mul_le_mul_of_nonneg_right h hp).trans ?_
  rw [mul_assoc, mul_assoc, Finset.sum_mul]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact Finset.sum_le_sum fun m _ => by
    convert (hC m w).2 using 2
    exact integral_congr_ae (Filter.Eventually.of_forall fun v => by
      show ‖v‖ ^ (0 : ℕ) * ‖iteratedFDeriv ℝ m (fun z => Ψ (z, w)) v‖ = _
      rw [pow_zero, one_mul])

lemma cont {W : Type} [TopologicalSpace W] [FirstCountableTopology W] (e : E → W → ℂ) (he : Continuous fun p : E × W => e p.1 p.2) (h1 : ∀ z v, ‖e z v‖ ≤ 1)
    (Ψ : 𝓢(E × F, ℂ)) : Continuous (fun p : W × F => ∫ z, Ψ (z, p.2) * e z p.1 ∂ν) := by
  obtain ⟨C, hC, h⟩ := dec Ψ 0 (Module.finrank ℝ E + 1) 0
  have hi : Integrable (fun z : E => (1 + ‖z‖) ^ (-((Module.finrank ℝ E + 1 : ℕ) : ℝ))) ν :=
    integrable_one_add_norm (by push_cast; linarith)
  apply continuous_of_dominated (bound := fun z => C * (1 + ‖z‖) ^ (-((Module.finrank ℝ E + 1 : ℕ) : ℝ)))
  · intro p
    have : Continuous fun z : E => Ψ (z, p.2) * e z p.1 :=
      (Ψ.continuous.comp (by fun_prop)).mul (he.comp (f := fun z : E => (z, p.1)) (by fun_prop))
    exact this.aestronglyMeasurable
  · intro p
    refine Filter.Eventually.of_forall fun z => ?_
    have := h z p.2
    simp only [norm_iteratedFDeriv_zero, pow_zero, inv_one, mul_one] at this
    rw [norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (h1 _ _)).trans this
  · exact hi.const_mul C
  · refine Filter.Eventually.of_forall fun z => ?_
    exact (Ψ.continuous.comp (by fun_prop)).mul (he.comp (f := fun p : W × F => (z, p.1)) (by fun_prop))

end GeneralLinearForms.Proofs₂.PartialFourierDecay
