import Gln.ArtinConjecture.GaloisFields.TraceFormula.GeometricSide.ScaledMeasure
import Gln.ForMathlib.Compatibility.MemLp
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
open NumberField Filter Topology Complex MeasureTheory
open scoped ENNReal
noncomputable section
namespace ArtinGaloisProofs.GeometricSideMeanSymmetry
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.PW ArtinGalois.AW ArtinGalois.AW.Places

variable {k : Fld} [NumberField k] [IsCMField k] {k' L K : Fld} [NumberField K] [NumberField L] {hS : Setting k k' L K}

lemma mon_zero (T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS) (Tw : Tower2 k) (n : ℕ) (gc : ArtinGalois.TwistedNonvanishingTowers₂.GoodnessConstants) (i : ArtinGalois.PW.Fam Tw) :
    mon T Tw n gc i 0 = 1 := by
  funext x
  show mono (fun p => (W0 T Tw n gc).x i p x) (0 : (base T).P →₀ ℕ) = 1
  unfold mono
  exact Finsupp.prod_zero_index

lemma reg_line {ϑ : ℝ} (hϑ : 0 < ϑ) {m : ℕ} (σ : ℝ) (t : Fin m → ℝ) :
    Reg ϑ σ ((line σ t, -line σ t) : (Fin m → ℂ) × (Fin m → ℂ)) :=
  ⟨fun i => by simp [line]; linarith, fun j => by simp [line]; linarith⟩

def EpsilonWeightedMean (T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS) (Tw : Tower2 k) (n : ℕ) (gc : ArtinGalois.TwistedNonvanishingTowers₂.GoodnessConstants) (R : ℕ) (M : ℝ) (i : ArtinGalois.PW.Fam Tw)
    (f : (W0 T Tw n gc).K → ℂ) {m : ℕ} (π : Fin m → Form k) (t : Fin m → ℝ) : ℂ :=
  (∏ a, eps Tw i (π a) (line M t a)) * ContinuedMean (W0 T Tw n gc) (th R) i f π (line M t)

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

include hM hRN hTF in
lemma eps_prod {m : ℕ} (π : Fin m → Form k) (hπ : ∑ a, (base T).rank (π a) ≤ R) (i : ArtinGalois.PW.Fam Tw) :
    Continuous (fun t : Fin m → ℝ => ∏ a, eps Tw i (π a) (line M t a)) ∧
    ∃ b B : ℝ, 0 < b ∧ ∀ t, b ≤ ‖∏ a, eps Tw i (π a) (line M t a)‖ ∧ ‖∏ a, eps Tw i (π a) (line M t a)‖ ≤ B := by
  have hr : ∀ a, (base T).rank (π a) < Tw.N := fun a =>
    lt_of_le_of_lt ((Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ a)).trans hπ) hRN
  choose K hK hKs using fun a => hTF (π a) (hr a) M
  have hre : ∀ (t : Fin m → ℝ) a, |(line M t a).re| ≤ M := fun t a => by simp [line, abs_of_nonneg hM]
  refine ⟨continuous_finset_prod _ fun a _ => ((hKs a i).1.continuous).comp (by unfold line; fun_prop), ?_⟩
  refine ⟨∏ a, (K a)⁻¹ * Tw.X i.1 ^ (-((base T).rank (π a) * M)), ∏ a, K a * Tw.X i.1 ^ (-((base T).rank (π a) * M)),
    Finset.prod_pos fun a _ => mul_pos (inv_pos.2 (hK a)) (Real.rpow_pos_of_pos ?_ _), fun t => ⟨?_, ?_⟩⟩
  · exact lt_of_lt_of_le zero_lt_one (one_le_pow₀ (T_one Tw i.1))
  · rw [norm_prod]
    refine Finset.prod_le_prod₀ (fun a _ => (mul_pos (inv_pos.2 (hK a)) (Real.rpow_pos_of_pos ?_ _)).le) fun a _ => ?_
    · exact lt_of_lt_of_le zero_lt_one (one_le_pow₀ (T_one Tw i.1))
    · have := ((hKs a i).2 (line M t a) (hre t a)).1
      simpa [line] using this
  · rw [norm_prod]
    refine Finset.prod_le_prod₀ (fun a _ => norm_nonneg _) fun a _ => ?_
    have := ((hKs a i).2 (line M t a) (hre t a)).2
    simpa [line] using this

include hM hRN hTF h6 hst in
lemma epsilonWeightedMean_continuous_bounded (i : ArtinGalois.PW.Fam Tw) (f : (W0 T Tw n gc).K → ℂ) (l : ℝ) (hl : 1 ≤ l) (hf : f ∈ (W0 T Tw n gc).LenK i l)
    {m : ℕ} (π : Fin m → Form k) (hπ : ∑ a, (base T).rank (π a) ≤ R) :
    (∃ G, IsMean (W0 T Tw n gc) (th R) i f π (fun a => (base T).star (π a)) G) ∧
    Continuous (EpsilonWeightedMean T Tw n gc R M i f π) ∧ ∃ B, ∀ t, ‖EpsilonWeightedMean T Tw n gc R M i f π t‖ ≤ B := by
  obtain ⟨K₁, hK₁⟩ := h6 M
  have hρ : ∑ a, (base T).rank ((base T).star (π a)) ≤ 2 * R := by
    simp only [hst]; omega
  obtain ⟨G, hG, hGb⟩ := hK₁ i l hl f hf m m π _ hπ hρ
  have hϑ : 0 < th R := by unfold th; positivity
  obtain ⟨hc, b, B, hb, hbB⟩ := eps_prod (T := T) (Tw := Tw) (R := R) (M := M) hM hRN hTF π hπ i
  refine ⟨⟨G, hG⟩, hc.mul (continuous_continuedMean_line _ hϑ hG hM), B * (K₁ * l ^ (M + O₆) * (W0 T Tw n gc).integralLpNorm 2 f), fun t => ?_⟩
  unfold EpsilonWeightedMean
  rw [norm_mul, continuedMean_eq _ hϑ hG (line_mem hϑ hM t)]
  exact mul_le_mul (hbB t).2 (hGb M _ hM le_rfl (reg_line hϑ M t)) (norm_nonneg _)
    ((norm_nonneg _).trans (hbB t).2)

include hM hRN hTF h6 hst in
lemma epsilonWeightedMean_perm (i : ArtinGalois.PW.Fam Tw) (f : (W0 T Tw n gc).K → ℂ) (l : ℝ) (hl : 1 ≤ l) (hf : f ∈ (W0 T Tw n gc).LenK i l)
    {m : ℕ} (π : Fin m → Form k) (hπ : ∑ a, (base T).rank (π a) ≤ R) (e : Equiv.Perm (Fin m)) (t : Fin m → ℝ) :
    EpsilonWeightedMean T Tw n gc R M i f (π ∘ e) (t ∘ e) = EpsilonWeightedMean T Tw n gc R M i f π t := by
  obtain ⟨⟨G, hG⟩, -⟩ := epsilonWeightedMean_continuous_bounded T Tw n gc R M hM hRN hTF O₆ h6 hst i f l hl hf π hπ
  have hϑ : 0 < th R := by unfold th; positivity
  have hp := continuedMean_perm _ hϑ hG e hM t
  unfold EpsilonWeightedMean
  exact congrArg₂ (· * ·) (Fintype.prod_equiv e _ _ fun a => rfl) hp

end
end ArtinGaloisProofs.GeometricSideMeanSymmetry
