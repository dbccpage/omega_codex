import Gln.AutomorphicForms.GeneralLinear.ArchimedeanRankinSelberg.TorusBoundsConcatenation

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology SchwartzMap

noncomputable section
namespace GeneralLinearForms.Proofs₂.BlockInduction
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanRankinSelberg

open GeneralLinearForms.JacquetFunctionals

theorem blockDiag_one_mul_blockDiag_one {n₁ n₂ : ℕ} (m₁ : GL (Fin n₁) ℝ) (m₂ : GL (Fin n₂) ℝ) : bl (1 : GL (Fin n₁) ℝ) m₂ * bl m₁ (1 : GL (Fin n₂) ℝ) = bl m₁ m₂ := by
  apply Units.ext
  simp [bl, Matrix.fromBlocks_multiply]

theorem modulusPow_neg_mul_modulusPow (t : ℝ) (s : ℂ) : mp t (-s) * mp t s = 1 := by
  simp only [mp, ← Complex.exp_add]; simp

theorem norm_addChar_real₂ (x : ℝ) : ‖ek x‖ = 1 := by
  have : ek x = Complex.exp (((2 * Real.pi * dd ℝ * x : ℝ) : ℂ) * I) := by
    simp only [ek]; congr 1; push_cast; simp; ring
  rw [this, Complex.norm_exp_ofReal_mul_I]

theorem addChar_mul_addChar_neg_real (x : ℝ) : ek x * ek (-x) = 1 := by
  simp only [ek, ← Complex.exp_add]; simp

theorem contDiff_ek_crn {n₁ n₂ : ℕ} : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun v : Fin n₂ → Fin n₁ → ℝ => ek (lowerLeftEntry v)) := by
  have h1 : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun v : Fin n₂ → Fin n₁ → ℝ => lowerLeftEntry v) := by
    unfold lowerLeftEntry
    refine ContDiff.sum fun a _ => ContDiff.sum fun b _ => ?_
    split_ifs
    · exact (contDiff_apply_apply ℝ ℝ a b)
    · exact contDiff_const
  have h2 : (fun v : Fin n₂ → Fin n₁ → ℝ => ek (lowerLeftEntry v)) = fun v => Complex.exp (2 * Real.pi * I * dd ℝ * ((lowerLeftEntry v : ℝ) : ℂ)) := by
    funext v; simp [ek]
  rw [h2]
  exact (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp h1)).cexp

theorem blockIntegral_right_translate (μ : Measure ℝ) {n₁ n₂ : ℕ} (L₁ L₂ : List CharacterEntry) (f : GL (Fin (n₁ + n₂)) ℝ → ℂ) (g h : GL (Fin (n₁ + n₂)) ℝ) :
    BlockJacquetFunctional μ L₁ L₂ (fun x => f (x * g)) h = BlockJacquetFunctional μ L₁ L₂ f (h * g) := by
  simp only [BlockJacquetFunctional, ArchimedeanRankinSelberg.P2, mul_assoc]

theorem nz (μ : Measure ℝ) (hμ : IsSelfDualMeasure μ) (hlnz : JacquetFunctionalNonzero) (hqcl : ExistsInducedFunctionOnOpenCell) (n₁ n₂ : ℕ) (L₁ L₂ : List CharacterEntry) (h1 : L₁.length = n₁) (h2 : L₂.length = n₂) :
    ∃ f ∈ NormalisedPrincipalSeries (𝕜 := ℝ) (n := n₁ + n₂) (L₁ ++ L₂), ConcatenatedJacquetIntegral μ L₁ L₂ f ≠ 0 := by
  obtain ⟨φ₁, hφ₁, l1⟩ := hlnz ℝ μ n₁ 1 hμ one_ne_zero L₁ h1
  obtain ⟨φ₂, hφ₂, l2⟩ := hlnz ℝ μ n₂ 1 hμ one_ne_zero L₂ h2
  have := hμ.1
  have j1 : (Measure.pi fun _ : Fin n₁ => μ).IsAddHaarMeasure := inferInstance
  have : (muM μ n₂ n₁).IsAddHaarMeasure := by unfold muM; infer_instance
  let b : ContDiffBump (0 : Fin n₂ → Fin n₁ → ℝ) := ⟨1, 2, one_pos, by norm_num⟩
  let ρ : (Fin n₂ → Fin n₁ → ℝ) → ℂ := fun v => ((b v : ℝ) : ℂ) * ek (lowerLeftEntry v)
  have hρ1 : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ρ := (Complex.ofRealCLM.contDiff.comp b.contDiff).mul contDiff_ek_crn
  have hρ2 : HasCompactSupport ρ := (b.hasCompactSupport.comp_left (g := fun x : ℝ => (x : ℂ)) (by simp)).mul_right
  obtain ⟨f, hf, hff⟩ := hqcl n₁ n₂ L₁ L₂ h1 h2 φ₁ hφ₁ φ₂ hφ₂ ρ hρ1 hρ2
  refine ⟨f, hf, ?_⟩
  have hLQ : ∀ v, BlockJacquetFunctional μ L₁ L₂ f (lo v * blockSwap₃ n₁ n₂) = lam μ 1 L₁ φ₁ * lam μ 1 L₂ φ₂ * ρ v := by
    intro v
    have hP : ∀ m₁ : GL (Fin n₁) ℝ, ArchimedeanRankinSelberg.P2 μ L₂ f (bl m₁ (1 : GL (Fin n₂) ℝ) * (lo v * blockSwap₃ n₁ n₂)) = (φ₁ m₁ * mp m₁.val.det ((n₂ : ℂ) / 2) * ρ v) * lam μ 1 L₂ φ₂ := by
      intro m₁
      have : (fun m₂ : GL (Fin n₂) ℝ => f (bl (1 : GL (Fin n₁) ℝ) m₂ * (bl m₁ (1 : GL (Fin n₂) ℝ) * (lo v * blockSwap₃ n₁ n₂))) * mp m₂.val.det ((n₁ : ℂ) / 2)) =
          (φ₁ m₁ * mp m₁.val.det ((n₂ : ℂ) / 2) * ρ v) • φ₂ := by
        funext m₂
        rw [← mul_assoc, blockDiag_one_mul_blockDiag_one, ← mul_assoc, hff, neg_div]
        have := modulusPow_neg_mul_modulusPow m₂.val.det ((n₁ : ℂ) / 2)
        simp only [Pi.smul_apply, smul_eq_mul]
        linear_combination (φ₁ m₁ * φ₂ m₂ * mp m₁.val.det ((n₂ : ℂ) / 2) * ρ v) * this
      simp only [ArchimedeanRankinSelberg.P2]
      rw [this, map_smul, smul_eq_mul]
    have : (fun m₁ : GL (Fin n₁) ℝ => ArchimedeanRankinSelberg.P2 μ L₂ f (bl m₁ (1 : GL (Fin n₂) ℝ) * (lo v * blockSwap₃ n₁ n₂)) * mp m₁.val.det (-(n₂ : ℂ) / 2)) = (ρ v * lam μ 1 L₂ φ₂) • φ₁ := by
      funext m₁
      rw [hP, neg_div]
      have := modulusPow_neg_mul_modulusPow m₁.val.det ((n₂ : ℂ) / 2)
      simp only [Pi.smul_apply, smul_eq_mul]
      linear_combination (φ₁ m₁ * ρ v * lam μ 1 L₂ φ₂) * this
    simp only [BlockJacquetFunctional]
    rw [this, map_smul, smul_eq_mul]; ring
  have hJ : ConcatenatedJacquetIntegral μ L₁ L₂ f = lam μ 1 L₁ φ₁ * lam μ 1 L₂ φ₂ * ((∫ v, b v ∂muM μ n₂ n₁ : ℝ) : ℂ) := by
    simp only [ConcatenatedJacquetIntegral, hLQ]
    rw [← integral_complex_ofReal, ← integral_const_mul]
    congr 1; funext v
    have := addChar_mul_addChar_neg_real (lowerLeftEntry v)
    simp only [ρ]
    linear_combination (lam μ 1 L₁ φ₁ * lam μ 1 L₂ φ₂ * ((b v : ℝ) : ℂ)) * this
  rw [hJ]
  exact mul_ne_zero (mul_ne_zero l1 l2) (by exact_mod_cast (b.integral_pos (μ := muM μ n₂ n₁)).ne')

theorem main : ArchimedeanWhittaker.WhittakerFunctionalUniqueness₄ → ArchimedeanWhittaker.St_lam → JacquetFunctionals.InducedSpaceStability → JacquetFunctionals.SmoothNormPolynomialGrowth → JacquetFunctionalNonzero → ExistsInducedFunctionOnOpenCell → RadicalIntegralFunctional → ConcatenationTorusBound → RadicalIntegralConvergence → TorusBoundForAppend := by
  intro hunq _ hk1d _ hlnz hqcl hjfn hlqb hjcv μ hμ n₁ n₂ L₁ L₂ h1 h2 e₁ e₂ T1 T2 s1 s2 g12
  obtain ⟨-, J, hJ, hJc, hJt⟩ := hjfn μ hμ n₁ n₂ L₁ L₂ h1 h2 e₁ e₂ T1 T2 s1 s2 g12
  obtain ⟨a, ha⟩ := hunq ℝ μ (n₁ + n₂) 1 hμ one_ne_zero (L₁ ++ L₂) J hJc hJt
  obtain ⟨f₁, hf₁, hnz⟩ := nz μ hμ hlnz hqcl n₁ n₂ L₁ L₂ h1 h2
  have ha0 : a ≠ 0 := by
    intro h0
    apply hnz
    rw [← hJ f₁ hf₁, ha f₁ hf₁, h0, zero_mul]
  obtain ⟨K, C₁, hq⟩ := hlqb μ hμ n₁ n₂ L₁ L₂ h1 h2 e₁ e₂ T1 T2
  obtain ⟨C₂, hc⟩ := hjcv μ hμ n₁ n₂ e₁ e₂ s1 s2 g12
  refine ⟨K, ‖a‖⁻¹ * |C₁| * |C₂|, fun f hf B hB y t o hy ho => ?_⟩
  obtain ⟨hcont, hbd⟩ := hq f hf B hB
  have hB0 : 0 ≤ B := le_trans (norm_nonneg _) (hB [] (by simp) 1 (by simp [IsUnitaryGL]))
  set g := y * dg t * o with hg
  set Qq : ℝ := ∏ i : Fin (n₁ + n₂), md (t i).val ^ (ap n₂ e₂ e₁ i.val + (((n₁ + n₂ : ℕ) : ℝ) - 1) / 2 - i.val) with hQq
  have hQ0 : 0 ≤ Qq := Finset.prod_nonneg fun i _ => Real.rpow_nonneg (by unfold md; positivity) _
  have hfg : (fun x => f (x * g)) ∈ NormalisedPrincipalSeries (𝕜 := ℝ) (n := n₁ + n₂) (L₁ ++ L₂) := (hk1d ℝ _ _ f f hf hf).2.2.2.2 g
  have hW : Wf μ 1 (L₁ ++ L₂) f g = a⁻¹ * ConcatenatedJacquetIntegral μ L₁ L₂ (fun x => f (x * g)) := by
    rw [← hJ _ hfg, ha _ hfg]; simp only [Wf]; field_simp
  have hJb : ∀ ε > 0, ‖ConcatenatedJacquetIntegral μ L₁ L₂ (fun x => f (x * g))‖ ≤ (|C₁| * B + ε) * (|C₂| * Qq) := by
    intro ε hε
    set c : ℝ := |C₁| * B + ε with hc'
    have hc0 : 0 < c := by positivity
    let Φ : GL (Fin (n₁ + n₂)) ℝ → ℝ≥0∞ := fun h => ENNReal.ofReal (‖BlockJacquetFunctional μ L₁ L₂ f h‖ / c)
    have hΦm : Measurable Φ := (hcont.norm.div_const c).measurable.ennreal_ofReal
    have hΦb : ∀ (y : GL (Fin (n₁ + n₂)) ℝ) (t : Fin (n₁ + n₂) → ℝˣ) (o : GL (Fin (n₁ + n₂)) ℝ), Uni y → IsUnitaryGL o →
        Φ (y * dg t * o) ≤ ENNReal.ofReal (∏ i : Fin (n₁ + n₂), md (t i).val ^ (ap n₁ e₁ e₂ i.val + (((n₁ + n₂ : ℕ) : ℝ) - 1) / 2 - i.val)) := by
      intro y t o hy ho
      apply ENNReal.ofReal_le_ofReal
      rw [div_le_iff₀ hc0]
      have hp : 0 ≤ ∏ i : Fin (n₁ + n₂), md (t i).val ^ (ap n₁ e₁ e₂ i.val + (((n₁ + n₂ : ℕ) : ℝ) - 1) / 2 - i.val) :=
        Finset.prod_nonneg fun i _ => Real.rpow_nonneg (by unfold md; positivity) _
      refine le_trans (hbd y t o hy ho) ?_
      have : C₁ * B ≤ c := by rw [hc']; nlinarith [le_abs_self C₁]
      nlinarith
    have h3 := hc Φ hΦm hΦb y t o hy ho
    have h4 : ‖ConcatenatedJacquetIntegral μ L₁ L₂ (fun x => f (x * g))‖ₑ ≤ ENNReal.ofReal c * ∫⁻ v, Φ (lo v * blockSwap₃ n₁ n₂ * g) ∂muM μ n₂ n₁ := by
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine le_trans (enorm_integral_le_lintegral_enorm _) (le_of_eq ?_)
      congr 1; funext v
      rw [blockIntegral_right_translate, enorm_mul, ← ofReal_norm_eq_enorm (ek _), norm_addChar_real₂, ENNReal.ofReal_one, mul_one, ← ENNReal.ofReal_mul hc0.le, mul_div_cancel₀ _ hc0.ne', ofReal_norm_eq_enorm]
    have h5 : ‖ConcatenatedJacquetIntegral μ L₁ L₂ (fun x => f (x * g))‖ₑ ≤ ENNReal.ofReal (c * (|C₂| * Qq)) := by
      refine le_trans h4 ?_
      rw [ENNReal.ofReal_mul hc0.le]
      gcongr
      refine le_trans h3 (ENNReal.ofReal_le_ofReal ?_)
      exact mul_le_mul_of_nonneg_right (le_abs_self C₂) hQ0
    rw [← ofReal_norm_eq_enorm] at h5
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp h5
  have hJb' : ‖ConcatenatedJacquetIntegral μ L₁ L₂ (fun x => f (x * g))‖ ≤ |C₁| * B * (|C₂| * Qq) := by
    by_contra hlt
    push_neg at hlt
    set D := ‖ConcatenatedJacquetIntegral μ L₁ L₂ (fun x => f (x * g))‖ - |C₁| * B * (|C₂| * Qq) with hD
    have hD0 : 0 < D := by rw [hD]; linarith
    have hP0 : 0 ≤ |C₂| * Qq := by positivity
    have := hJb (D / (2 * (|C₂| * Qq + 1))) (by positivity)
    have h6 : D / (2 * (|C₂| * Qq + 1)) * (|C₂| * Qq) ≤ D / 2 := by
      rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    nlinarith
  rw [hW, norm_mul, norm_inv]
  calc ‖a‖⁻¹ * ‖ConcatenatedJacquetIntegral μ L₁ L₂ (fun x => f (x * g))‖ ≤ ‖a‖⁻¹ * (|C₁| * B * (|C₂| * Qq)) := by gcongr
    _ = ‖a‖⁻¹ * |C₁| * |C₂| * B * Qq := by ring

end GeneralLinearForms.Proofs₂.BlockInduction
