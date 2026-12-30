import Gln.ArtinConjecture.GaloisFields.TraceFormula.GeometricSide.MeanOnLine
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000
open NumberField Filter Topology Complex MeasureTheory
open scoped ENNReal
noncomputable section
namespace ArtinGaloisProofs.GeometricSideMeanSymmetry
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.PW ArtinGalois.AW ArtinGalois.AW.Places

variable {k : Fld} [NumberField k] [IsCMField k] {k' L K : Fld} [NumberField K] [NumberField L] {hS : Setting k k' L K}

lemma offS_zero₂ (T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS) (Tw : Tower2 k) (n : ℕ) (gc : ArtinGalois.TwistedNonvanishingTowers₂.GoodnessConstants) : IsSupportedOffS T Tw n gc 0 :=
  fun p hp => by simp at hp

lemma mon_mem (T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS) (Tw : Tower2 k) (n : ℕ) (gc : ArtinGalois.TwistedNonvanishingTowers₂.GoodnessConstants) (i : ArtinGalois.PW.Fam Tw)
    (μ : (places k).P →₀ ℕ) (h : IsSupportedOffS T Tw n gc μ) : mon T Tw n gc i μ ∈ (W0 T Tw n gc).LenK i (len μ) :=
  Submodule.subset_span ⟨μ, h, le_rfl, rfl⟩

lemma len_zero : len (0 : (places k).P →₀ ℕ) = 1 := by
  unfold len; exact Finsupp.prod_zero_index

def rkF (T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS) {m : ℕ} (π : Fin m → Form k) : ℕ := ∑ a, (base T).rank (π a)

lemma total_rank_perm (T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS) {m : ℕ} (π : Fin m → Form k) (e : Equiv.Perm (Fin m)) :
    rkF T (π ∘ e) = rkF T π :=
  Fintype.sum_equiv e _ _ fun a => rfl

lemma ofReal_pos (h y : ℝ) (hy : 0 ≤ y) : ENNReal.ofReal (h * y) = ENNReal.ofReal (max h 0 * y) := by
  rcases le_or_gt 0 h with h0 | h0
  · rw [max_eq_left h0]
  · rw [max_eq_right h0.le, zero_mul, ENNReal.ofReal_zero]
    exact ENNReal.ofReal_of_nonpos (mul_nonpos_of_nonpos_of_nonneg h0.le hy)

def patch (A B : ConfigurationMeasure k) (p : ℕ → Prop) [DecidablePred p] : ConfigurationMeasure k where
  ν := fun {m} π => if p m then A.ν π else B.ν π
  d := fun {m} π t => if p m then A.d π t else B.d π t
  fin := fun m π => by
    by_cases h : p m
    · simp only [h, if_true]; exact A.fin m π
    · simp only [h, if_false]; exact B.fin m π
  sym := fun m π e => by
    by_cases h : p m
    · simp only [h, if_true]; exact A.sym m π e
    · simp only [h, if_false]; exact B.sym m π e

section
variable (T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS) (Tw : Tower2 k) (n : ℕ) (gc : ArtinGalois.TwistedNonvanishingTowers₂.GoodnessConstants) (R : ℕ) (M : ℝ) (hM : 0 ≤ M)
  (hRN : R < Tw.N)
  (hTF : ∀ π : Form k, (base T).rank π < Tw.N → ∀ x₀ : ℝ, ∃ K₁ > (0 : ℝ), ∀ i, Differentiable ℂ (eps Tw i π) ∧
    ∀ u : ℂ, |u.re| ≤ x₀ → K₁⁻¹ * Tw.X i.1 ^ (-((base T).rank π * u.re)) ≤ ‖eps Tw i π u‖ ∧
      ‖eps Tw i π u‖ ≤ K₁ * Tw.X i.1 ^ (-((base T).rank π * u.re)))
  (O₆ : ℝ) (h6 : ∀ σ₀ : ℝ, ∃ K₁ : ℝ, ∀ i l, 1 ≤ l → ∀ f ∈ (W0 T Tw n gc).LenK i l, ∀ (m m' : ℕ) (π : Fin m → Form k)
    (ρ : Fin m' → Form k), ∑ a, (base T).rank (π a) ≤ R → ∑ a, (base T).rank (ρ a) ≤ 2 * R →
    ∃ G, IsMean (W0 T Tw n gc) (th R) i f π ρ G ∧ ∀ σ z, 0 ≤ σ → σ ≤ σ₀ → Reg (th R) σ z →
      ‖G z‖ ≤ K₁ * l ^ (σ + O₆) * (W0 T Tw n gc).integralLpNorm 2 f)
  (hst : ∀ π : Form k, (base T).rank ((base T).star π) = (base T).rank π)
  (σ₁ : ℝ) (hσ₁ : σ₁ ≤ M)
  (h6H : ∀ i (m : ℕ) (π : Fin m → Form k) σ t, ∑ a, (base T).rank (π a) ≤ R → σ₁ ≤ σ →
    ‖ContinuedMean (W0 T Tw n gc) (th R) i 1 π (line σ t) - 1‖ ≤ 1 / 2)

include hM hRN hTF hσ₁ h6H in
lemma norm_epsilonWeightedMean_lower_bound (i : ArtinGalois.PW.Fam Tw) {m : ℕ} (π : Fin m → Form k) (hπ : rkF T π ≤ R) :
    ∃ b > (0 : ℝ), ∀ t, b ≤ ‖EpsilonWeightedMean T Tw n gc R M i (mon T Tw n gc i 0) π t‖ ∧
      ‖∏ a, eps Tw i (π a) (line M t a)‖ * (1 / 2) ≤ ‖EpsilonWeightedMean T Tw n gc R M i (mon T Tw n gc i 0) π t‖ := by
  obtain ⟨-, b, B, hb, hbB⟩ := eps_prod (T := T) (Tw := Tw) (R := R) (M := M) hM hRN hTF π hπ i
  refine ⟨b * (1 / 2), by positivity, fun t => ?_⟩
  have hmc : 1 / 2 ≤ ‖ContinuedMean (W0 T Tw n gc) (th R) i (mon T Tw n gc i 0) π (line M t)‖ := by
    rw [mon_zero]
    have h := h6H i m π M t hπ hσ₁
    have := norm_sub_norm_le (1 : ℂ) (ContinuedMean (W0 T Tw n gc) (th R) i 1 π (line M t))
    rw [norm_sub_rev] at this
    simp only [norm_one] at this
    linarith
  have h3 : ‖∏ a, eps Tw i (π a) (line M t a)‖ * (1 / 2) ≤ ‖EpsilonWeightedMean T Tw n gc R M i (mon T Tw n gc i 0) π t‖ := by
    unfold EpsilonWeightedMean; rw [norm_mul]
    exact mul_le_mul_of_nonneg_left hmc (norm_nonneg _)
  have h2 : b * (1 / 2) ≤ ‖∏ a, eps Tw i (π a) (line M t a)‖ * (1 / 2) :=
    mul_le_mul_of_nonneg_right (hbB t).1 (by norm_num)
  exact ⟨h2.trans h3, h3⟩

def E0f (i0 : ArtinGalois.PW.Fam Tw) {m : ℕ} (π : Fin m → Form k) (t : Fin m → ℝ) : ℂ :=
  if rkF T π ≤ R then EpsilonWeightedMean T Tw n gc R M i0 (mon T Tw n gc i0 0) π t else 1

include hM hRN hTF h6 hst in
lemma measurable_baseMean (i0 : ArtinGalois.PW.Fam Tw) (m : ℕ) (π : Fin m → Form k) : Measurable (E0f T Tw n gc R M i0 π) := by
  unfold E0f
  by_cases h : rkF T π ≤ R
  · simp only [h, if_true]
    exact (epsilonWeightedMean_continuous_bounded T Tw n gc R M hM hRN hTF O₆ h6 hst i0 _ 1 le_rfl
      (by simpa [len_zero] using mon_mem T Tw n gc i0 0 (offS_zero₂ T Tw n gc)) π h).2.1.measurable
  · simp only [h, if_false]; exact measurable_const

include hM hRN hTF hσ₁ h6H in
lemma exists_bound_inv_baseMean (i0 : ArtinGalois.PW.Fam Tw) (m : ℕ) (π : Fin m → Form k) : ∃ B, ∀ t, ‖(E0f T Tw n gc R M i0 π t)⁻¹‖ ≤ B := by
  unfold E0f
  by_cases h : rkF T π ≤ R
  · obtain ⟨b, hb, hbt⟩ := norm_epsilonWeightedMean_lower_bound T Tw n gc R M hM hRN hTF σ₁ hσ₁ h6H i0 π h
    refine ⟨b⁻¹, fun t => ?_⟩
    simp only [h, if_true, norm_inv]
    exact inv_anti₀ hb (hbt t).1
  · exact ⟨1, fun t => by simp [h]⟩

include hM hRN hTF h6 hst in
lemma baseMean_perm (i0 : ArtinGalois.PW.Fam Tw) (m : ℕ) (π : Fin m → Form k) (e : Equiv.Perm (Fin m)) (t : Fin m → ℝ) :
    E0f T Tw n gc R M i0 (π ∘ e) (t ∘ e) = E0f T Tw n gc R M i0 π t := by
  unfold E0f
  rw [total_rank_perm]
  by_cases h : rkF T π ≤ R
  · simp only [h, if_true]
    exact epsilonWeightedMean_perm T Tw n gc R M hM hRN hTF O₆ h6 hst i0 _ 1 le_rfl
      (by simpa [len_zero] using mon_mem T Tw n gc i0 0 (offS_zero₂ T Tw n gc)) π h e t
  · simp only [h, if_false]
end

end ArtinGaloisProofs.GeometricSideMeanSymmetry
