import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanRankinSelberg.TriangularIntegrals.ExponentGap

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.LeftTriangularIntegral
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanWhittakerIntegrals GeneralLinearForms.JacquetFunctionals GeneralLinearForms.ArchimedeanRankinSelberg GeneralLinearForms.Proofs₂.ArchimedeanCharacterProperties

variable {𝕜 : Type} [RCLike 𝕜] {n r : ℕ}

theorem sc : SecondCountableTopology (GL (Fin n) 𝕜) := by
  have h1 : SecondCountableTopology (Matrix (Fin n) (Fin n) 𝕜) := inferInstanceAs (SecondCountableTopology (Fin n → Fin n → 𝕜))
  have h2 : SecondCountableTopology (Matrix (Fin n) (Fin n) 𝕜)ᵐᵒᵖ := MulOpposite.opHomeomorph.symm.isInducing.secondCountableTopology
  exact Units.isEmbedding_embedProduct.isInducing.secondCountableTopology

lemma zer (hr : r ≤ n) (hn : 0 < n) (W : GL (Fin n) 𝕜 → ℂ) (X : List CharacterEntry) (f : GL (Fin r) 𝕜 → ℂ) (o : GL (Fin r) 𝕜) (b : Tri r → 𝕜) (a₀ : Fin r) (h0 : b (dgT a₀) = 0) :
    UnfoldedZetaIntegrand hr W X f (o, b) = 0 := by
  unfold UnfoldedZetaIntegrand
  apply mul_eq_zero_of_right
  refine Finset.prod_eq_zero (Finset.mem_univ a₀) ?_
  apply mul_eq_zero_of_right
  have hm : md (0 : 𝕜) = 0 := by
    have : dd 𝕜 ≠ 0 := (Module.finrank_pos (R := ℝ) (M := 𝕜)).ne'
    simp [md, this]
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  dsimp only
  rw [h0, hm, Real.zero_rpow (by linarith)]
  simp

variable [MeasurableSpace 𝕜] [BorelSpace 𝕜]

theorem characterDiagonal_meas (x : CharacterEntry) (a : Fin r) : Measurable fun b : Tri r → 𝕜 => ch x (ArchimedeanRankinSelberg.du b a) := by
  have h1 : Measurable (cc : 𝕜 → ℂ) := by unfold cc; fun_prop
  have h2 : Measurable (md : 𝕜 → ℝ) := by unfold md; fun_prop
  have h3 : Measurable fun t : 𝕜 => if t = 0 then ch x (1 : 𝕜ˣ) else (cc t / ‖t‖) ^ x.1 * exp (x.2 * Real.log (md t)) := by
    refine Measurable.ite (measurableSet_singleton 0) measurable_const (Measurable.mul ?_ (by fun_prop))
    exact Measurable.pow_const (h1.div (by fun_prop)) _
  have e : (fun b : Tri r → 𝕜 => ch x (ArchimedeanRankinSelberg.du b a)) = (fun t : 𝕜 => if t = 0 then ch x (1 : 𝕜ˣ) else (cc t / ‖t‖) ^ x.1 * exp (x.2 * Real.log (md t))) ∘ fun b : Tri r → 𝕜 => b (dgT a) := by
    funext b
    simp only [Function.comp, ArchimedeanRankinSelberg.du]
    split_ifs <;> rfl
  rw [e]
  exact h3.comp (measurable_pi_apply (dgT a))

theorem G_meas (hr : r ≤ n) (W : GL (Fin n) 𝕜 → ℂ) (hW : Continuous W) (X : List CharacterEntry) (f : GL (Fin r) 𝕜 → ℂ) (hf : Continuous f) (σ : Fin r → ℝ) :
    Measurable fun p : GL (Fin r) 𝕜 × (Tri r → 𝕜) => UnfoldedZetaIntegrand hr W X f p * ∏ a, (md (p.2 (dgT a)) ^ σ a : ℝ) := by
  have := sc (𝕜 := 𝕜) (n := r)
  have h2 : Measurable (md : 𝕜 → ℝ) := by unfold md; fun_prop
  have hd : ∀ (a : Fin r) (s : ℝ), Measurable fun p : GL (Fin r) 𝕜 × (Tri r → 𝕜) => ((md (p.2 (dgT a)) ^ s : ℝ) : ℂ) := fun a s =>
    Complex.measurable_ofReal.comp ((h2.comp ((measurable_pi_apply _).comp measurable_snd)).pow_const _)
  unfold UnfoldedZetaIntegrand
  simp only [← map_mul]
  refine Measurable.mul (Measurable.mul (Measurable.mul ?_ ?_) ?_) ?_
  · exact (hf.comp (continuous_const_mul _)).measurable.comp measurable_fst
  · exact (hW.comp (GeneralLinearForms.Proofs₂.RankinSelbergBaseFubini.cont_up 𝕜 hr)).measurable.comp ((LowerTriangularIntegration.measurable_lw.comp measurable_snd).mul measurable_fst)
  · exact Finset.measurable_prod _ fun a _ => ((characterDiagonal_meas _ a).comp measurable_snd).mul (hd a _)
  · exact Complex.measurable_ofReal.comp (Finset.measurable_prod _ fun a _ => (h2.comp ((measurable_pi_apply _).comp measurable_snd)).pow_const _)

lemma ae_ne (μ : Measure 𝕜) [μ.IsAddHaarMeasure] : ∀ᵐ t : Fin r → 𝕜 ∂(Measure.pi fun _ => μ), ∀ i, t i ≠ 0 := by
  rw [ae_all_iff]
  intro i
  have h0 : ∀ᵐ x : 𝕜 ∂μ, x ≠ 0 := by
    have : ({0}ᶜ : Set 𝕜) ∈ ae μ := compl_mem_ae_iff.mpr (measure_singleton 0)
    filter_upwards [this] with x hx using hx
  exact (Measure.quasiMeasurePreserving_eval (fun _ : Fin r => μ) i).ae h0

theorem lint1 (hflw : PrincipalSeriesLowerTriangularValues) (hcn : ∀ (x : CharacterEntry) (t : 𝕜ˣ), ‖ch x t‖ = md t.val ^ x.2.re) (μ : Measure 𝕜) [SigmaFinite μ] (ν : Measure (GL (Fin r) 𝕜)) (hν : NuK ν) (hr : r ≤ n) (hn : 0 < n)
    (W : GL (Fin n) 𝕜 → ℂ) (X X' : List CharacterEntry) (f F : GL (Fin r) 𝕜 → ℂ) (σ : Fin r → ℝ)
    (hF : F ∈ NormalisedPrincipalSeries (𝕜 := 𝕜) (n := r) X') (hX : ∀ a, (xr r X' a).2.re = (xr r X a).2.re + σ a) (hFo : ∀ o, IsUnitaryGL o → F (wl r * o) = f (wl r * o)) :
    ∫⁻ p, ‖UnfoldedZetaIntegrand hr W X f p * ∏ a, (md (p.2 (dgT a)) ^ σ a : ℝ)‖ₑ ∂(ν.prod (Measure.pi fun _ => μ)) ≤
      ∫⁻ p : GL (Fin r) 𝕜 × (Tri r → 𝕜), ‖F (wl r * (ArchimedeanWhittakerIntegrals.lw p.2 * p.1))‖ₑ * ENNReal.ofReal (WeightedWhittakerNorm hr W (ArchimedeanWhittakerIntegrals.lw p.2 * p.1)) * ENNReal.ofReal (∏ a : Fin r, md (p.2 (dgT a)) ^ (-(a.val : ℝ) - 1)) ∂ν.prod (Measure.pi fun _ => μ) := by
  have := hν.1
  refine lintegral_mono_ae ?_
  have hk : ∀ᵐ p ∂ν.prod (Measure.pi fun _ : Tri r => μ), IsUnitaryGL p.1 := Measure.quasiMeasurePreserving_fst.ae hν.2.1
  filter_upwards [hk] with ⟨o, b⟩ ho
  by_cases hb : ∀ a, b (dgT a) ≠ 0
  · have := step1 hflw hcn hr W X X' f F σ hF hX o b ho hb (by rw [hFo o ho])
    rw [← Complex.ofReal_prod] at this
    rw [← ofReal_norm_eq_enorm, this, ENNReal.ofReal_mul (mul_nonneg (norm_nonneg _) (Ar_nonneg _ _ _)), ENNReal.ofReal_mul (norm_nonneg _), ofReal_norm_eq_enorm]
  · push Not at hb
    obtain ⟨a₀, h0⟩ := hb
    simp [zer hr hn W X f o b a₀ h0]

end GeneralLinearForms.Proofs₂.LeftTriangularIntegral
