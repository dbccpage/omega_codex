import Gln.AutomorphicForms.GeneralLinear.ArchimedeanParameters.Uniqueness
import Gln.AutomorphicForms.GeneralLinear.ArchimedeanRankinSelberg.Majorants

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.RankinSelbergFamilies₂
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanParameters GeneralLinearForms.ArchimedeanRankinSelberg

variable {𝕜 : Type} [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜] {n r : ℕ}

theorem ae_unitary_fst (μ : Measure 𝕜) [μ.IsAddHaarMeasure] (ν : Measure (GL (Fin r) 𝕜)) (hν : NuK ν) :
    ∀ᵐ p ∂(ν.prod (Measure.pi fun _ : Fin r => μ)), IsUnitaryGL p.1 := by
  have := hν.1
  exact Measure.quasiMeasurePreserving_fst.ae hν.2.1

theorem bdR (μ : Measure 𝕜) [μ.IsAddHaarMeasure] (ν : Measure (GL (Fin r) 𝕜)) (hν : NuK ν) (F : GL (Fin r) 𝕜 → ℂ) (hF : INi μ ν F)
    (G : GL (Fin r) 𝕜 × (Fin r → 𝕜) → ℝ) (hG : Integrable G (ν.prod (Measure.pi fun _ => μ))) (c : ℝ)
    (h : ∀ p, IsUnitaryGL p.1 → ‖inI F p.1 p.2‖ ≤ c * G p) : ‖UnipotentQuotientIntegral₄ μ ν F‖ ≤ c * ∫ p, G p ∂(ν.prod (Measure.pi fun _ => μ)) := by
  have := hν.1
  have e : UnipotentQuotientIntegral₄ μ ν F = ∫ p, inI F p.1 p.2 ∂(ν.prod (Measure.pi fun _ => μ)) := (integral_prod _ hF).symm
  rw [e, ← integral_const_mul]
  exact norm_integral_le_of_norm_le (hG.const_mul c) ((ae_unitary_fst μ ν hν).mono fun p hp => h p hp)

theorem inner_archDualZetaIntegrand_eq_integral (μ : Measure 𝕜) (W : GL (Fin n) 𝕜 → ℂ) (W' : GL (Fin r) 𝕜 → ℂ) (s : ℂ) (o : GL (Fin r) 𝕜) (t : Fin r → 𝕜) :
    inI (archDualZetaIntegrand μ W W' s) o t = ∫ Y, inI (dualZetaUnipotentIntegrand W W' s Y) o t ∂muM μ r (n - r - 1) := by
  unfold inI
  split_ifs with h
  · simp only [archDualZetaIntegrand, dualZetaUnipotentIntegrand, integral_mul_const]
  · simp

theorem bdL (μ : Measure 𝕜) [μ.IsAddHaarMeasure] (ν : Measure (GL (Fin r) 𝕜)) (hν : NuK ν) (W : GL (Fin n) 𝕜 → ℂ) (W' : GL (Fin r) 𝕜 → ℂ) (s : ℂ)
    (hF : INi μ ν (archDualZetaIntegrand μ W W' s))
    (G : (GL (Fin r) 𝕜 × (Fin r → 𝕜)) × (Fin r → Fin (n - r - 1) → 𝕜) → ℝ)
    (hG : Integrable G ((ν.prod (Measure.pi fun _ => μ)).prod (muM μ r (n - r - 1)))) (c : ℝ)
    (h : ∀ p, IsUnitaryGL p.1.1 → ‖inI (dualZetaUnipotentIntegrand W W' s p.2) p.1.1 p.1.2‖ ≤ c * G p) :
    ‖zd μ ν W W' s‖ ≤ c * ∫ p, G p ∂((ν.prod (Measure.pi fun _ => μ)).prod (muM μ r (n - r - 1))) := by
  have := hν.1
  have h1 : SigmaFinite (Measure.pi fun _ : Fin (n - r - 1) => μ) := inferInstance
  have : SigmaFinite (muM μ r (n - r - 1)) := Measure.pi.sigmaFinite (fun _ : Fin r => Measure.pi fun _ : Fin (n - r - 1) => μ)
  have e : zd μ ν W W' s = ∫ p, inI (archDualZetaIntegrand μ W W' s) p.1 p.2 ∂(ν.prod (Measure.pi fun _ => μ)) := (integral_prod _ hF).symm
  rw [e, integral_prod _ hG, ← integral_const_mul]
  refine norm_integral_le_of_norm_le (hG.integral_prod_left.const_mul c) ?_
  filter_upwards [ae_unitary_fst μ ν hν, hG.prod_right_ae] with p hp hGp
  rw [inner_archDualZetaIntegrand_eq_integral, ← integral_const_mul]
  exact norm_integral_le_of_norm_le (hGp.const_mul c) (Eventually.of_forall fun Y => h (p, Y) hp)

theorem family_bound_aux (heb : ArchimedeanWhittakerIntegrals.GammaFactorsEntireGaussianDecay) (L : Multiset CharacterEntry) (a b : ℝ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ s : ℂ, a ≤ s.re → s.re ≤ b → ‖GaussianGammaProductLeft 𝕜 L s‖ ≤ C ∧ ‖GaussianGammaProductRight 𝕜 L s‖ ≤ C := by
  by_cases hL : L = 0
  · exact ⟨1, zero_le_one, fun s _ _ => by simp [hL, GaussianGammaProductLeft, GaussianGammaProductRight]⟩
  · obtain ⟨C, hC⟩ := (heb 𝕜 L).2.2 hL a b
    have key : ∀ s : ℂ, C * Real.exp (-s.im ^ 2 / 2) ≤ |C| := fun s => by
      have h1 : Real.exp (-s.im ^ 2 / 2) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith [sq_nonneg s.im])
      calc C * Real.exp (-s.im ^ 2 / 2) ≤ |C| * Real.exp (-s.im ^ 2 / 2) := by gcongr; exact le_abs_self C
        _ ≤ |C| * 1 := by gcongr
        _ = |C| := mul_one _
    exact ⟨|C|, abs_nonneg C, fun s h1 h2 => ⟨((hC s h1 h2).1).trans (key s), ((hC s h1 h2).2).trans (key s)⟩⟩

end GeneralLinearForms.Proofs₂.RankinSelbergFamilies₂
