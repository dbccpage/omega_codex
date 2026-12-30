import Gln.ArtinConjecture.GaloisFields.TraceFormula.SpectralLimit.ExponentialSeries
set_option autoImplicit false
open MeasureTheory Complex Filter Topology
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.SpectralSideMean
open ArtinGalois.AW ArtinGalois.AW.Places

variable {B : Base} (W : TowerWithFamilies B)

def cfn (i : W.Fam) (μ : B.P →₀ ℕ) : W.K → ℂ := fun g => MvPowerSeries.coeff μ (QuadraticExpSeries fun p => W.x i p g)

def weightedMonomialSum (i : W.Fam) (a : B.P → ℂ) (ω : (B.P →₀ ℕ) → ℝ) (g : W.K) : ℂ :=
  ∑' μ, (ω μ : ℂ) * (mono a μ * cfn W i μ g)

theorem spectral_side_dyadic_estimate (hB : B.toPlaces.HasBoundedNormMultiplicity)
    (M s ε w : ℝ) (hε : 0 < ε) (hs : 2 ≤ s) (hsw : 1 + ε + w < s) (hw : 0 ≤ w) :
    ∃ K, 0 ≤ K ∧ ∀ (i : W.Fam), IsProbabilityMeasure W.μK →
      (∀ μ : B.P →₀ ℕ, (∀ p ∈ μ.support, pl p ∉ W.S) → cfn W i μ ∈ W.LenK i (len μ)) →
      (∀ l, ∀ f ∈ W.LenK i l, Measurable f ∧ ∃ M, ∀ g, ‖f g‖ ≤ M) →
      Monotone (W.LenK i) → ∀ (mw : W.Mem i → ℂ) (A : ℝ), 0 ≤ A →
      (∀ l, 1 ≤ l → ∀ f ∈ W.LenK i l, ∀ b, (∀ g, ‖f g‖ ≤ b) →
        ‖(∑ τ, mw τ * f (W.ev i τ).2) - ∫ g, f g ∂W.μK‖ ≤ A * l ^ w * b) →
      (∀ p g, ‖W.x i p g‖ ≤ M) →
      ∀ (a : B.P → ℂ), (∀ p, ‖a p‖ ≤ M * (nm p : ℝ) ^ (-s)) → (∀ p, pl p ∈ W.S → a p = 0) →
      ∀ (ω : (B.P →₀ ℕ) → ℝ), (∀ μ, 0 ≤ ω μ ∧ ω μ ≤ 1) → ∀ Y₀ : ℝ, 0 < Y₀ →
      (∀ μ, (len μ : ℝ) ≤ Y₀ → ω μ = 0) →
      (∀ g, HasSum (fun μ => (ω μ : ℂ) * (mono a μ * cfn W i μ g)) (weightedMonomialSum W i a ω g)) ∧
      ‖(∑ τ, mw τ * weightedMonomialSum W i a ω (W.ev i τ).2) - ∫ g, weightedMonomialSum W i a ω g ∂W.μK‖ ≤ A * K * Y₀ ^ (-(s - 1 - ε - w)) ∧
      ∀ g, ‖weightedMonomialSum W i a ω g‖ ≤ K * Y₀ ^ (-(s - 1 - ε)) := by
  obtain ⟨Kt, hKt0, hKt⟩ := triv_block B.toPlaces hB M s ε (by linarith) hε
  obtain ⟨Ks, hKs0, hKs⟩ := sum_bound B.toPlaces hB M s ε hε (by linarith)
  have hκ' : 0 < s - 1 - ε - w := by linarith
  have hr' : (2 : ℝ) ^ (-(s - 1 - ε - w)) < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  refine ⟨max (Kt / (1 - (2 : ℝ) ^ (-(s - 1 - ε - w)))) Ks, le_max_of_le_right hKs0, ?_⟩
  intro i hprob hLen hmeas hmono mw A hA hΨ hx a ha haS ω hω Y₀ hY₀ hωY
  have hsumg : ∀ g, Summable (fun μ => ‖mono a μ * cfn W i μ g‖) := fun g =>
    (hasSum_quadraticExpSeries_exp B.toPlaces hB M s hs (fun p => W.x i p g) a (fun p => hx p g) ha).1
  have htn : ∀ μ g, ‖(ω μ : ℂ) * (mono a μ * cfn W i μ g)‖ ≤ ‖mono a μ * cfn W i μ g‖ := by
    intro μ g; rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hω μ).1]
    exact mul_le_of_le_one_left (norm_nonneg _) (hω μ).2
  have hHas : ∀ g, HasSum (fun μ => (ω μ : ℂ) * (mono a μ * cfn W i μ g)) (weightedMonomialSum W i a ω g) := fun g =>
    (Summable.of_norm_bounded (hsumg g) (htn · g)).hasSum
  have hzero : ∀ μ, (len μ : ℝ) ≤ Y₀ → ∀ g, (ω μ : ℂ) * (mono a μ * cfn W i μ g) = 0 := by
    intro μ h g; rw [hωY μ h]; simp
  have hfinb : ∀ (g : W.K) (F : Finset (B.P →₀ ℕ)),
      ∑ μ ∈ F, ‖(ω μ : ℂ) * (mono a μ * cfn W i μ g)‖ ≤ Ks * Y₀ ^ (-(s - 1 - ε)) := by
    intro g F
    rw [← Finset.sum_filter_of_ne (p := fun μ => Y₀ < len μ) (fun μ _ h => by
      by_contra h'; exact h (by rw [hzero μ (not_lt.mp h') g, norm_zero]))]
    refine (Finset.sum_le_sum fun μ _ => htn μ g).trans ?_
    exact hKs (fun p => W.x i p g) a (fun p => hx p g) ha Y₀ hY₀ _ (fun μ hμ => (Finset.mem_filter.mp hμ).2)
  have hsup : ∀ g, ‖weightedMonomialSum W i a ω g‖ ≤ Ks * Y₀ ^ (-(s - 1 - ε)) := by
    intro g
    refine (norm_tsum_le_tsum_norm (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (htn · g) (hsumg g))).trans ?_
    exact tsum_le_of_sum_le' (by positivity) (hfinb g)
  refine ⟨hHas, ?_, fun g => (hsup g).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))⟩
  have hMo := ArtinGalois.MeanValueTheory.basicEstimates_holds.1.1 B.toPlaces hB
  have hfinJ : ∀ J : ℕ, {μ : B.P →₀ ℕ | (len μ : ℝ) ≤ (2 : ℝ) ^ J}.Finite := fun J => (hMo.2.1 ((2 : ℝ) ^ J)).2
  let FJ : ℕ → Finset (B.P →₀ ℕ) := fun J => (hfinJ J).toFinset
  have hFJ : Tendsto FJ atTop atTop := by
    refine tendsto_atTop_finset_of_monotone (fun J J' hJ μ hμ => ?_) (fun μ => ⟨jOf μ, ?_⟩)
    · simp only [FJ, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hμ ⊢
      exact hμ.trans (pow_le_pow_right₀ (by norm_num) hJ)
    · simp only [FJ, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]; exact len_le_jOf μ
  let tm : (B.P →₀ ℕ) → W.K → ℂ := fun μ g => (ω μ : ℂ) * (mono a μ * cfn W i μ g)
  have htmL : ∀ μ, tm μ ∈ W.LenK i (len μ) := by
    intro μ
    by_cases hS : ∀ p ∈ μ.support, pl p ∉ W.S
    · have : tm μ = ((ω μ : ℂ) * mono a μ) • cfn W i μ := by funext g; simp [tm, mul_assoc]
      rw [this]; exact Submodule.smul_mem _ _ (hLen μ hS)
    · obtain ⟨p, hp, hpS⟩ : ∃ p ∈ μ.support, pl p ∈ W.S := by
        by_contra h; exact hS fun p hp hpS => h ⟨p, hp, hpS⟩
      have h0 : mono a μ = 0 := by
        unfold mono Finsupp.prod
        exact Finset.prod_eq_zero hp (by
          show a p ^ μ p = 0
          rw [haS p hpS, zero_pow (Finsupp.mem_support_iff.mp hp)])
      have : tm μ = 0 := by funext g; simp [tm, h0]
      rw [this]; exact Submodule.zero_mem _
  have hint : ∀ μ, Integrable (tm μ) W.μK := fun μ => by
    obtain ⟨hm, Mb, hMb⟩ := hmeas _ _ (htmL μ)
    exact Integrable.of_bound hm.aestronglyMeasurable Mb (Filter.Eventually.of_forall hMb)
  let Λ : (W.K → ℂ) → ℂ := fun f => (∑ τ, mw τ * f (W.ev i τ).2) - ∫ g, f g ∂W.μK
  have hlin : ∀ F : Finset (B.P →₀ ℕ), Λ (fun g => ∑ μ ∈ F, tm μ g) = ∑ μ ∈ F, Λ (tm μ) := by
    intro F
    simp only [Λ, Finset.sum_sub_distrib]
    rw [integral_finsetSum F (fun μ _ => hint μ)]
    congr 1
    simp_rw [Finset.mul_sum]; exact Finset.sum_comm
  have hblock : ∀ (j : ℕ) (F : Finset (B.P →₀ ℕ)), (∀ μ ∈ F, jOf μ = j) →
      ‖∑ μ ∈ F, Λ (tm μ)‖ ≤ (A * Kt) * ((2 : ℝ) ^ j) ^ (-(s - 1 - ε - w)) := by
    intro j F hF
    rw [← hlin]
    have hmem : (fun g => ∑ μ ∈ F, tm μ g) ∈ W.LenK i ((2 : ℝ) ^ j) := by
      have : (fun g => ∑ μ ∈ F, tm μ g) = ∑ μ ∈ F, tm μ := by funext g; simp
      rw [this]
      exact Submodule.sum_mem _ fun μ hμ => hmono (hF μ hμ ▸ len_le_jOf μ) (htmL μ)
    have hb : ∀ g, ‖∑ μ ∈ F, tm μ g‖ ≤ Kt * ((2 : ℝ) ^ j) ^ (-(s - 1 - ε)) := by
      intro g
      refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun μ _ => htn μ g).trans ?_)
      exact hKt (fun p => W.x i p g) a j F (fun p => hx p g) ha hF
    have := hΨ _ (one_le_pow₀ (by norm_num)) _ hmem _ hb
    refine this.trans (le_of_eq ?_)
    have h2 : (0 : ℝ) < (2 : ℝ) ^ j := by positivity
    rw [show -(s - 1 - ε - w) = w + -(s - 1 - ε) by ring, Real.rpow_add h2]; ring
  have hJb : ∀ J, ‖Λ (fun g => ∑ μ ∈ FJ J, tm μ g)‖ ≤
      A * Kt * (Y₀ ^ (-(s - 1 - ε - w)) / (1 - (2 : ℝ) ^ (-(s - 1 - ε - w)))) := by
    intro J
    rw [hlin, ← Finset.sum_filter_of_ne (p := fun μ => Y₀ < len μ) (fun μ _ h => by
      by_contra h'
      apply h
      have : tm μ = 0 := funext fun g => hzero μ (not_lt.mp h') g
      simp [Λ, this])]
    exact dyadic jOf (fun μ => Λ (tm μ)) (A * Kt) _ Y₀ hκ' hY₀ (mul_nonneg hA hKt0) hblock _
      (fun μ hμ => (Finset.mem_filter.mp hμ).2.trans_le (len_le_jOf μ))
  have hpt : ∀ g, Tendsto (fun J => ∑ μ ∈ FJ J, tm μ g) atTop (𝓝 (weightedMonomialSum W i a ω g)) := by
    intro g
    have := hHas g; unfold HasSum at this; simp only [SummationFilter.unconditional_filter] at this
    exact this.comp hFJ
  have hlim : Tendsto (fun J => Λ (fun g => ∑ μ ∈ FJ J, tm μ g)) atTop (𝓝 (Λ (weightedMonomialSum W i a ω))) := by
    refine Tendsto.sub (tendsto_finsetSum _ fun τ _ => (hpt _).const_mul _) ?_
    refine tendsto_integral_of_dominated_convergence (fun _ => Ks * (1 / 2 : ℝ) ^ (-(s - 1 - ε))) (fun J => ?_)
      (integrable_const _) (fun J => Filter.Eventually.of_forall fun g => ?_) (Filter.Eventually.of_forall hpt)
    · exact (Finset.measurable_sum _ fun μ _ => (hmeas _ _ (htmL μ)).1).aestronglyMeasurable
    · refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun μ _ => htn μ g).trans ?_)
      refine hKs (fun p => W.x i p g) a (fun p => hx p g) ha (1 / 2) (by norm_num) _ fun μ _ => ?_
      have : (1 : ℝ) ≤ len μ := by exact_mod_cast len_pos hB μ
      linarith
  refine (le_of_tendsto' hlim.norm hJb).trans ?_
  calc A * Kt * (Y₀ ^ (-(s - 1 - ε - w)) / (1 - (2 : ℝ) ^ (-(s - 1 - ε - w))))
      = A * (Kt / (1 - (2 : ℝ) ^ (-(s - 1 - ε - w)))) * Y₀ ^ (-(s - 1 - ε - w)) := by ring
    _ ≤ A * max (Kt / (1 - (2 : ℝ) ^ (-(s - 1 - ε - w)))) Ks * Y₀ ^ (-(s - 1 - ε - w)) := by
        gcongr; exact le_max_left _ _

end ArtinGaloisProofs.SpectralSideMean
