import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanParameters.OrderOfZero.SchwartzIntegrability

open Filter Complex Matrix MeasureTheory
open scoped Classical ENNReal Topology SchwartzMap

noncomputable section
namespace GeneralLinearForms.Proofs₂.RankinSelbergColumnUnfolding
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanParameters GeneralLinearForms.ArchimedeanWhittakerIntegrals GeneralLinearForms.Proofs₂.KernelMeasurableIntegrable

variable {𝕜 : Type} [RCLike 𝕜] {n r : ℕ}

def P0 (hr : r ≤ n) (W : GL (Fin n) 𝕜 → ℂ) (W' : GL (Fin r) 𝕜 → ℂ) (s : ℂ) : GL (Fin n) 𝕜 × GL (Fin r) 𝕜 → ℂ :=
  fun z => archZetaIntegrand hr (fun g => W (g * z.1)) W' s z.2

theorem P0_cont (hr : r ≤ n) (W : GL (Fin n) 𝕜 → ℂ) (W' : GL (Fin r) 𝕜 → ℂ) (s : ℂ) (hW : Continuous W) (hW' : Continuous W') : Continuous (P0 hr W W' s) := by
  unfold P0 archZetaIntegrand
  exact ((hW.comp (((GeneralLinearForms.Proofs₂.RankinSelbergBaseFubini.cont_up 𝕜 hr).comp continuous_snd).mul continuous_fst)).mul (hW'.comp continuous_snd)).mul ((continuous_modulus_pow_det _).comp continuous_snd)

variable [MeasurableSpace 𝕜] [BorelSpace 𝕜]

theorem ident (μ : Measure 𝕜) [μ.IsAddHaarMeasure] (ν : Measure (GL (Fin r) 𝕜)) [IsProbabilityMeasure ν] (hae : ∀ᵐ o ∂ν, IsUnitaryGL o) (hr : r < n)
    (W : GL (Fin n) 𝕜 → ℂ) (W' : GL (Fin r) 𝕜 → ℂ) (hW : IsWhittakerTypeWithGauges 1 W) (hW' : Continuous W') (s : ℂ) (φ : 𝓢(Fin r → 𝕜, ℂ)) (Φ : (Fin r → 𝕜) → ℂ)
    (hφ : ∀ x, ∫ y, φ y * ek (∑ i, y i * x i) ∂(Measure.pi fun _ => μ) = Φ (-x)) (G : Og 𝕜 r → ℝ) (M : ℕ)
    (hG : Integrable G (ν.prod (Measure.pi fun _ => μ)))
    (hb : ∀ (y : Fin r → 𝕜) (p : Og 𝕜 r), IsUnitaryGL p.1 → ‖J0 (P0 hr.le W W' s) (RankinSelbergDefinitions.col r (-y)) p‖ ≤ (1 + ‖y‖) ^ M * G p) :
    zetaWithLastRowTest μ ν hr.le W W' Φ s = ∫ y, φ y * ze μ ν hr.le (fun g => W (g * RankinSelbergDefinitions.col r (-y))) W' s ∂(Measure.pi fun _ => μ) := by
  obtain ⟨h1, h2⟩ := swap μ ν hae (P0 hr.le W W' s) (P0_cont hr.le W W' s hW.1 hW') φ G M hG hb
  have e1 : ∀ p : Og 𝕜 r, inI (fun x => archZetaIntegrand hr.le W W' s x * Φ (ArchimedeanWhittaker.lastRow₃ x)) p.1 p.2 =
      ∫ y, φ y * J0 (P0 hr.le W W' s) (RankinSelbergDefinitions.col r (-y)) p ∂(Measure.pi fun _ => μ) := by
    intro p
    have e0 : (fun x => archZetaIntegrand hr.le W W' s x * Φ (ArchimedeanWhittaker.lastRow₃ x)) = fun a => 1 * ∫ y, φ y * P0 hr.le W W' s (RankinSelbergDefinitions.col r (-y), a) ∂(Measure.pi fun _ => μ) := by
      funext a
      rw [one_mul]
      have e2 : ∀ y, φ y * P0 hr.le W W' s (RankinSelbergDefinitions.col r (-y), a) = archZetaIntegrand hr.le W W' s a * (φ y * ek (∑ i, y i * (-(ArchimedeanWhittaker.lastRow₃ a)) i)) := by
        intro y
        unfold P0 archZetaIntegrand
        simp only
        have h3 := W_col hr W hW a (-y) 1
        rw [mul_one, mul_one] at h3
        have h4 : ∑ i, ArchimedeanWhittaker.lastRow₃ a i * (-y) i = ∑ i, y i * (-(ArchimedeanWhittaker.lastRow₃ a)) i := Finset.sum_congr rfl fun i _ => by simp only [Pi.neg_apply]; ring
        rw [h3, h4]; ring
      simp only [e2]
      rw [integral_const_mul, hφ, neg_neg]
    rw [e0, iwasawaIntegrand_const_mul_integral, one_mul]
    rfl
  have hF : Integrable (fun p : Og 𝕜 r => inI (fun x => archZetaIntegrand hr.le W W' s x * Φ (ArchimedeanWhittaker.lastRow₃ x)) p.1 p.2) (ν.prod (Measure.pi fun _ => μ)) := by
    simp only [e1]
    exact h1.integral_prod_right
  calc zetaWithLastRowTest μ ν hr.le W W' Φ s = ∫ p : Og 𝕜 r, inI (fun x => archZetaIntegrand hr.le W W' s x * Φ (ArchimedeanWhittaker.lastRow₃ x)) p.1 p.2 ∂(ν.prod (Measure.pi fun _ => μ)) := (integral_prod _ hF).symm
    _ = ∫ p : Og 𝕜 r, ∫ y, φ y * J0 (P0 hr.le W W' s) (RankinSelbergDefinitions.col r (-y)) p ∂(Measure.pi fun _ => μ) ∂(ν.prod (Measure.pi fun _ => μ)) := by simp only [e1]
    _ = ∫ y, ∫ p : Og 𝕜 r, φ y * J0 (P0 hr.le W W' s) (RankinSelbergDefinitions.col r (-y)) p ∂(ν.prod (Measure.pi fun _ => μ)) ∂(Measure.pi fun _ => μ) :=
      (integral_integral_swap (f := fun y p => φ y * J0 (P0 hr.le W W' s) (RankinSelbergDefinitions.col r (-y)) p) h1).symm
    _ = _ := integral_congr_ae (Eventually.of_forall fun y => by
      simp only
      rw [integral_const_mul, integral_prod _ (h2 y)]
      rfl)

end GeneralLinearForms.Proofs₂.RankinSelbergColumnUnfolding
