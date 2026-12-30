import Gln.ArtinConjecture.GaloisFields.HarmonicAnalysis.SpectralDisintegration.RestrictedOperatorsKey
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option maxHeartbeats 800000
open NumberField Filter Complex MeasureTheory
open scoped Classical ENNReal
noncomputable section
namespace ArtinGaloisProofs.SpectralDisintegrationKey
open ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AutomorphicHeckeAnalysis.HeckeFunctionalCalculus ArtinGalois.AutomorphicHeckeAnalysis.Kx

theorem mul_boundedMeasurable {Y : Type} [MeasurableSpace Y] {f g : Y → ℂ} (hf : IsBoundedMeasurable₃ f) (hg : IsBoundedMeasurable₃ g) : IsBoundedMeasurable₃ (f * g) := by
  obtain ⟨hf, A, hA⟩ := hf; obtain ⟨hg, B, hB⟩ := hg
  refine ⟨hf.mul hg, A * B, fun x => ?_⟩
  rw [Pi.mul_apply, norm_mul]
  exact mul_le_mul (hA x) (hB x) (norm_nonneg _) ((norm_nonneg _).trans (hA x))

theorem boundedMeasurable_pow {Y : Type} [MeasurableSpace Y] {f : Y → ℂ} (hf : IsBoundedMeasurable₃ f) (n : ℕ) : IsBoundedMeasurable₃ (f ^ n) := by
  induction n with
  | zero => simpa using (boundedMeasurable_one (Y := Y))
  | succ n ih => rw [pow_succ]; exact mul_boundedMeasurable ih hf

theorem star_boundedMeasurable {Y : Type} [MeasurableSpace Y] {m : Y → ℂ} (h : IsBoundedMeasurable₃ m) : IsBoundedMeasurable₃ (star m) := by
  obtain ⟨hm, B, hB⟩ := h
  exact ⟨continuous_star.measurable.comp hm, B, fun x => by simpa using hB x⟩

section ClippedCoordinate
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {Y : Type} [MeasurableSpace Y]

theorem calc_pow (Ψ : (Y → ℂ) → H →L[ℂ] H) (hmul : ∀ m m', IsBoundedMeasurable₃ m → IsBoundedMeasurable₃ m' → Ψ (m * m') = Ψ m * Ψ m')
    {f : Y → ℂ} (hf : IsBoundedMeasurable₃ f) (n : ℕ) : Ψ (f ^ (n + 1)) = Ψ f ^ (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, hmul _ _ (boundedMeasurable_pow hf _) hf, ih, ← pow_succ]

theorem calc_ind (Ψ : (Y → ℂ) → H →L[ℂ] H) (μ : H → Measure Y) (h1 : Ψ 1 = 1)
    (hn : ∀ m, IsBoundedMeasurable₃ m → ∀ w, ‖Ψ m w‖ ^ 2 = ∫ y, ‖m y‖ ^ 2 ∂μ w)
    (hadd : ∀ m m', IsBoundedMeasurable₃ m → IsBoundedMeasurable₃ m' → Ψ (m + m') = Ψ m + Ψ m') (hsmul : ∀ (c : ℂ) m, IsBoundedMeasurable₃ m → Ψ (c • m) = c • Ψ m)
    (s : Set Y) (hs : MeasurableSet s) (hae : ∀ w, ∀ᵐ y ∂μ w, y ∈ s) :
    Ψ (s.indicator (1 : Y → ℂ)) = 1 := by
  set ind : Y → ℂ := s.indicator (1 : Y → ℂ) with hind
  have hb : IsBoundedMeasurable₃ ind :=
    ⟨measurable_const.indicator hs, 1, fun y => by by_cases h : y ∈ s <;> simp [hind, h]⟩
  set f : Y → ℂ := (1 : Y → ℂ) + (-1 : ℂ) • ind with hfdef
  have hb' : IsBoundedMeasurable₃ f := boundedMeasurable_add boundedMeasurable_one (boundedMeasurable_smul _ hb)
  ext w
  have e := hn f hb' w
  have e0 : ∫ y, ‖f y‖ ^ 2 ∂μ w = 0 := by
    refine integral_eq_zero_of_ae ?_
    filter_upwards [hae w] with y hy
    simp [hfdef, hind, hy]
  rw [e0, hfdef, hadd _ _ boundedMeasurable_one (boundedMeasurable_smul _ hb), hsmul _ _ hb, h1, sq_eq_zero_iff, norm_eq_zero] at e
  simp only [neg_one_smul, ← sub_eq_add_neg] at e
  rw [ContinuousLinearMap.sub_apply, ContinuousLinearMap.one_apply, sub_eq_zero] at e
  rw [ContinuousLinearMap.one_apply]
  exact e.symm
end ClippedCoordinate

end ArtinGaloisProofs.SpectralDisintegrationKey
