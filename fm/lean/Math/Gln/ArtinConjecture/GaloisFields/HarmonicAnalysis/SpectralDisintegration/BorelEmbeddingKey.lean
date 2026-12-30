import Gln.ArtinConjecture.GaloisFields.HarmonicAnalysis.SpectralDisintegration.SmoothingAdjointKey
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option maxHeartbeats 800000
open NumberField Filter Complex MeasureTheory
open scoped Classical ENNReal
noncomputable section
namespace ArtinGaloisProofs.SpectralDisintegrationKey
open ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities

theorem countable_pl' (F : Type) [Field F] [NumberField F] : Countable (RamanujanSelberg.Pl F) := by
  have : Countable (𝓞 F) := (Module.Free.chooseBasis ℤ (𝓞 F)).equivFun.toEquiv.injective.countable
  have : Countable (Ideal (𝓞 F)) :=
    Function.Surjective.countable (f := fun s : Finset (𝓞 F) => Ideal.span (s : Set (𝓞 F)))
      fun I => (IsNoetherian.noetherian I)
  exact Function.Injective.countable (f := fun v : RamanujanSelberg.Pl F => v.asIdeal) fun _ _ h =>
    IsDedekindDomain.HeightOneSpectrum.ext h

theorem measurable_tan' : Measurable Real.tan := by
  have : Real.tan = fun x => Real.sin x / Real.cos x := funext Real.tan_eq_sin_div_cos
  rw [this]; exact Real.measurable_sin.div Real.measurable_cos

theorem exists_G0 (k : Type) [Field k] [NumberField k] : ∃ (G₀ : Dat k → ℝ) (xi : ℝ → Dat k), Measurable G₀ ∧
    Measurable xi ∧ (∀ x, |G₀ x| ≤ 2) ∧ ∀ x, xi (G₀ x) = x := by
  haveI : Countable (RamanujanSelberg.Pl k) := countable_pl' k
  have he := MeasureTheory.measurableEmbedding_embeddingReal (Dat k)
  obtain ⟨g', hg', hge⟩ := he.exists_measurable_extend measurable_id (fun _ => ⟨fun _ _ => 0⟩)
  refine ⟨fun x => Real.arctan (MeasureTheory.embeddingReal (Dat k) x), fun y => g' (Real.tan y),
    Real.measurable_arctan.comp he.measurable, hg'.comp measurable_tan', fun x => ?_, fun x => ?_⟩
  · have h1 := Real.neg_pi_div_two_lt_arctan (MeasureTheory.embeddingReal (Dat k) x)
    have h2 := Real.arctan_lt_pi_div_two (MeasureTheory.embeddingReal (Dat k) x)
    have h3 := Real.pi_lt_four
    rw [abs_le]; constructor <;> linarith
  · simp only [Real.tan_arctan]
    exact congrFun hge x

theorem boundedMeasurable_one {Y : Type} [MeasurableSpace Y] : IsBoundedMeasurable₃ (1 : Y → ℂ) := ⟨measurable_const, 1, fun _ => by simp⟩

theorem boundedMeasurable_add {Y : Type} [MeasurableSpace Y] {f g : Y → ℂ} (hf : IsBoundedMeasurable₃ f) (hg : IsBoundedMeasurable₃ g) : IsBoundedMeasurable₃ (f + g) := by
  obtain ⟨hf, A, hA⟩ := hf; obtain ⟨hg, B, hB⟩ := hg
  exact ⟨hf.add hg, A + B, fun x => (norm_add_le _ _).trans (add_le_add (hA x) (hB x))⟩

theorem boundedMeasurable_smul {Y : Type} [MeasurableSpace Y] (c : ℂ) {f : Y → ℂ} (hf : IsBoundedMeasurable₃ f) : IsBoundedMeasurable₃ (c • f) := by
  obtain ⟨hf, A, hA⟩ := hf
  exact ⟨hf.const_smul c, ‖c‖ * A, fun x => by
    rw [Pi.smul_apply, smul_eq_mul, norm_mul]; exact mul_le_mul_of_nonneg_left (hA x) (norm_nonneg c)⟩

theorem boundedMeasurable_integrable {Y : Type} [MeasurableSpace Y] {μ : Measure Y} [IsFiniteMeasure μ] {f : Y → ℂ} (hf : IsBoundedMeasurable₃ f) :
    Integrable f μ := by
  obtain ⟨hf, A, hA⟩ := hf
  exact Integrable.of_bound hf.aestronglyMeasurable A (Eventually.of_forall hA)

theorem psi_inner {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {Y : Type} [MeasurableSpace Y]
    (Ψ : (Y → ℂ) → H →L[ℂ] H) (μ : Measure Y) [IsFiniteMeasure μ] (a : H) (h1 : Ψ 1 = 1)
    (hn : ∀ m, IsBoundedMeasurable₃ m → ‖Ψ m a‖ ^ 2 = ∫ y, ‖m y‖ ^ 2 ∂μ)
    (hadd : ∀ m m', IsBoundedMeasurable₃ m → IsBoundedMeasurable₃ m' → Ψ (m + m') = Ψ m + Ψ m') (hsmul : ∀ (c : ℂ) m, IsBoundedMeasurable₃ m → Ψ (c • m) = c • Ψ m)
    (m : Y → ℂ) (hm : IsBoundedMeasurable₃ m) : inner ℂ a (Ψ m a) = ∫ y, m y ∂μ := by
  have hmi : Integrable m μ := boundedMeasurable_integrable hm
  have hm2 : Integrable (fun y => ‖m y‖ ^ 2) μ := by
    obtain ⟨hmm, A, hA⟩ := hm
    exact Integrable.of_bound (hmm.norm.pow_const 2).aestronglyMeasurable (A ^ 2) (Eventually.of_forall fun y => by
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      exact pow_le_pow_left₀ (norm_nonneg _) (hA y) 2)
  have ha : ‖a‖ ^ 2 = μ.real Set.univ := by
    have := hn 1 boundedMeasurable_one
    rw [h1] at this
    simpa using this
  have key : ∀ c : ℂ, (c * inner ℂ a (Ψ m a)).re = (c * ∫ y, m y ∂μ).re := by
    intro c
    have e1 : Ψ (1 + c • m) a = a + c • Ψ m a := by
      rw [hadd _ _ boundedMeasurable_one (boundedMeasurable_smul c hm), hsmul c m hm, h1]; rfl
    have e2 := hn (1 + c • m) (boundedMeasurable_add boundedMeasurable_one (boundedMeasurable_smul c hm))
    rw [e1, norm_add_sq (𝕜 := ℂ), inner_smul_right, norm_smul, mul_pow, hn m hm, ha] at e2
    have e3 : ∀ y, ‖(1 + c • m) y‖ ^ 2 = 1 + 2 * (c * m y).re + ‖c‖ ^ 2 * ‖m y‖ ^ 2 := by
      intro y
      simp only [Pi.add_apply, Pi.one_apply, Pi.smul_apply, smul_eq_mul]
      rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, Complex.normSq_add,
        Complex.normSq_one, Complex.normSq_mul]
      simp [Complex.mul_re]
      ring
    simp only [e3] at e2
    have i1 : Integrable (fun _ : Y => (1 : ℝ)) μ := integrable_const _
    have i2 : Integrable (fun y => 2 * (c * m y).re) μ := ((hmi.const_mul c).re).const_mul 2
    have i3 : Integrable (fun y => ‖c‖ ^ 2 * ‖m y‖ ^ 2) μ := hm2.const_mul _
    have ire : ∫ y, (c * m y).re ∂μ = (c * ∫ y, m y ∂μ).re := by
      rw [← integral_const_mul]
      have := integral_re (hmi.const_mul c)
      simpa only [RCLike.re_to_complex] using this
    rw [integral_add (f := fun y => 1 + 2 * (c * m y).re) (g := fun y => ‖c‖ ^ 2 * ‖m y‖ ^ 2) (i1.add i2) i3,
      integral_add (f := fun _ => (1 : ℝ)) (g := fun y => 2 * (c * m y).re) i1 i2, integral_const, integral_const_mul,
      integral_const_mul, ire] at e2
    simp only [smul_eq_mul, mul_one, RCLike.re_to_complex] at e2
    linarith
  apply Complex.ext
  · simpa using key 1
  · have := key (-I)
    simpa [Complex.mul_re] using this

end ArtinGaloisProofs.SpectralDisintegrationKey
