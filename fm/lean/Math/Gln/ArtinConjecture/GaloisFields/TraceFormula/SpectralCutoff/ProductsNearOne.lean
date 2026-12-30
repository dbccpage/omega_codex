import Gln.ArtinConjecture.GaloisFields.Parts.Part08
import Gln.ForMathlib.Compatibility.MemLp
import Gln.ArtinConjecture.GaloisFields.TraceFormula.SpectralCutoff.EmptyConfiguration
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField Complex MeasureTheory
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.a12_fin5z
open DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.AsaiFamilyMasses ArtinGalois.AutomorphicHeckeAnalysis.Fz ArtinGalois.AutomorphicHeckeAnalysis.QuotientContinuityMean

section
variable {k : Fld} [NumberField k] [IsCMField k] {k' L K : Fld} [NumberField K] [NumberField L]
  {hS : Setting k k' L K} (T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS) (Tw : Tower2 k) (n : ℕ)

theorem om_eq_of_goodC (gc gc' : ArtinGalois.TwistedNonvanishingTowers₂.GoodnessConstants) : om T Tw n gc = om T Tw n gc' := rfl
theorem dn_gc (gc gc' : ArtinGalois.TwistedNonvanishingTowers₂.GoodnessConstants) (σ : ℝ) (i : ArtinGalois.PW.Fam Tw) {m : ℕ} (π : Fin m → (ArtinGalois.PW.base T).Form) :
    dn T Tw n gc σ i π = dn T Tw n gc' σ i π := rfl
theorem pairFactor_eq (gc gc' : ArtinGalois.TwistedNonvanishingTowers₂.GoodnessConstants) (D : ArtinGalois.PW.WeightMassData T Tw) : (ArtinGalois.PW.worldOfWeightMass T Tw n gc D).pf = (W0 T Tw n gc').pf := rfl
theorem worldOfWeightMass_mean_eq (gc gc' : ArtinGalois.TwistedNonvanishingTowers₂.GoodnessConstants) (D : ArtinGalois.PW.WeightMassData T Tw) :
    (ArtinGalois.PW.worldOfWeightMass T Tw n gc D).placewiseMean = (W0 T Tw n gc').placewiseMean := rfl
theorem J_w (gc gc' : ArtinGalois.TwistedNonvanishingTowers₂.GoodnessConstants) (D : ArtinGalois.PW.WeightMassData T Tw) : (ArtinGalois.PW.worldOfWeightMass T Tw n gc D).J = (W0 T Tw n gc').J := rfl
theorem worldOfWeightMass_lengthFiltration_eq (gc gc' : ArtinGalois.TwistedNonvanishingTowers₂.GoodnessConstants) (D : ArtinGalois.PW.WeightMassData T Tw) :
    (ArtinGalois.PW.worldOfWeightMass T Tw n gc D).LenK = (W0 T Tw n gc').LenK := rfl
theorem worldOfWeightMass_norm_eq (gc gc' : ArtinGalois.TwistedNonvanishingTowers₂.GoodnessConstants) (D : ArtinGalois.PW.WeightMassData T Tw) :
    (ArtinGalois.PW.worldOfWeightMass T Tw n gc D).integralLpNorm = (W0 T Tw n gc').integralLpNorm := rfl
theorem worldOfWeightMass_measure_eq (gc gc' : ArtinGalois.TwistedNonvanishingTowers₂.GoodnessConstants) (D : ArtinGalois.PW.WeightMassData T Tw) :
    (ArtinGalois.PW.worldOfWeightMass T Tw n gc D).μK = (W0 T Tw n gc').μK := rfl
theorem worldOfWeightMass_weight_eq (gc : ArtinGalois.TwistedNonvanishingTowers₂.GoodnessConstants) (m : ∀ i, ArtinGalois.PW.Mem Tw i → ℝ) :
    (ArtinGalois.PW.worldOfWeightMass T Tw n gc (Dom T Tw n gc m)).ω = om T Tw n gc := rfl
theorem T_w (gc : ArtinGalois.TwistedNonvanishingTowers₂.GoodnessConstants) (D : ArtinGalois.PW.WeightMassData T Tw) (i : ArtinGalois.PW.Fam Tw) :
    (ArtinGalois.PW.worldOfWeightMass T Tw n gc D).T i = Tw.T i.1 := rfl
theorem X_w (gc : ArtinGalois.TwistedNonvanishingTowers₂.GoodnessConstants) (D : ArtinGalois.PW.WeightMassData T Tw) (i : ArtinGalois.PW.Fam Tw) (hN : Tw.N = 2 * n + 1) :
    (ArtinGalois.PW.worldOfWeightMass T Tw n gc D).X i = Tw.X i.1 := by
  show Tw.T i.1 ^ (2 * n + 1) = Tw.T i.1 ^ Tw.N
  rw [hN]
end

theorem y_eq (A : ℕ) (C₁ C : ℝ) : (⟨A, C₁, C⟩ : Consts).y = th (2 * A + 1) / 20 := by
  simp [Consts.y, Consts.ϑ, Consts.R, th]
theorem R_eq (A : ℕ) (C₁ C : ℝ) : (⟨A, C₁, C⟩ : Consts).R = 2 * A + 1 := rfl

theorem prod_norm_le {m : ℕ} (x : Fin m → ℂ) (B : ℝ) (hx : ∀ a, ‖x a‖ ≤ B) : ‖∏ a, x a‖ ≤ B ^ m := by
  rw [norm_prod]
  calc ∏ a, ‖x a‖ ≤ ∏ _a : Fin m, B := Finset.prod_le_prod₀ (fun a _ => norm_nonneg _) (fun a _ => hx a)
    _ = B ^ m := by simp

theorem prod_sub_one_le : ∀ (m : ℕ) (x : Fin m → ℂ) (B ε : ℝ), 1 ≤ B → (∀ a, ‖x a‖ ≤ B) → (∀ a, ‖x a - 1‖ ≤ ε) →
    ‖∏ a, x a - 1‖ ≤ m * B ^ m * ε
  | 0, x, B, ε, _, _, _ => by simp
  | m + 1, x, B, ε, hB, hx, he => by
    rw [Fin.prod_univ_succ]
    have ih := prod_sub_one_le m (fun a => x a.succ) B ε hB (fun a => hx _) (fun a => he _)
    have hε : 0 ≤ ε := (norm_nonneg _).trans (he 0)
    have hBm : 1 ≤ B ^ m := one_le_pow₀ hB
    have hx0 := hx 0
    have e : x 0 * ∏ a : Fin m, x a.succ - 1 = x 0 * (∏ a : Fin m, x a.succ - 1) + (x 0 - 1) := by ring
    rw [e]
    calc ‖x 0 * (∏ a : Fin m, x a.succ - 1) + (x 0 - 1)‖
        ≤ ‖x 0‖ * ‖∏ a : Fin m, x a.succ - 1‖ + ‖x 0 - 1‖ := by
          refine (norm_add_le _ _).trans ?_; rw [norm_mul]
      _ ≤ B * (m * B ^ m * ε) + ε :=
          add_le_add (mul_le_mul hx0 ih (norm_nonneg _) (by linarith)) (he 0)
      _ ≤ ((m + 1 : ℕ) : ℝ) * B ^ (m + 1) * ε := by
          push_cast
          have h1 : ε ≤ B ^ m * B * ε := by
            have : 1 ≤ B ^ m * B := by nlinarith
            nlinarith
          rw [pow_succ]
          nlinarith [h1]

theorem cfg_bd {m : ℕ} (d F P : (Fin m → ℝ) → ℂ) (box bad : Set (Fin m → ℝ)) (S δ Bm : ℝ)
    (hd : Continuous d) (hF : Continuous F) (hP : Continuous P) (hbox : MeasurableSet box)
    (hS : ∀ t, ‖F t‖ ≤ S) (hPb : ∀ t, ‖P t‖ ≤ Bm) (hδ : 0 ≤ δ) (hB : 0 ≤ Bm)
    (hgood : ∀ t, t ∉ bad → t ∈ box ∧ ‖P t - 1‖ ≤ δ) (hfin : ∫⁻ t, ENNReal.ofReal ‖d t‖ ≠ ⊤) :
    ‖(∫ t, d t * F t) - ∫ t in box, d t * P t * F t‖ₑ ≤
      ENNReal.ofReal S * (ENNReal.ofReal δ * (∫⁻ t, ENNReal.ofReal ‖d t‖) +
        ENNReal.ofReal (1 + Bm) * ∫⁻ t, bad.indicator (fun t => ENNReal.ofReal ‖d t‖) t) := by
  have hS0 : 0 ≤ S := (norm_nonneg _).trans (hS 0)
  have hdi : Integrable d := ⟨hd.aestronglyMeasurable, by
    unfold HasFiniteIntegral; simpa [ofReal_norm] using hfin.lt_top⟩
  have hdF : Integrable (fun t => d t * F t) := by
    refine (hdi.norm.const_mul S).mono' (hd.mul hF).aestronglyMeasurable (ae_of_all _ fun t => ?_)
    rw [norm_mul, mul_comm S]
    exact mul_le_mul_of_nonneg_left (hS t) (norm_nonneg _)
  have hintegrableTriple : Integrable (fun t => d t * P t * F t) := by
    refine (hdi.norm.const_mul (Bm * S)).mono' ((hd.mul hP).mul hF).aestronglyMeasurable (ae_of_all _ fun t => ?_)
    rw [norm_mul, norm_mul]
    have := mul_le_mul (hPb t) (hS t) (norm_nonneg _) hB
    nlinarith [norm_nonneg (d t), norm_nonneg (P t), norm_nonneg (F t)]
  rw [← integral_indicator hbox, ← integral_sub hdF (hintegrableTriple.indicator hbox)]
  refine (enorm_integral_le_lintegral_enorm _).trans ?_
  have hpt : ∀ t, ‖d t * F t - box.indicator (fun t => d t * P t * F t) t‖ₑ ≤
      ENNReal.ofReal S * (ENNReal.ofReal δ * ENNReal.ofReal ‖d t‖ +
        ENNReal.ofReal (1 + Bm) * bad.indicator (fun t => ENNReal.ofReal ‖d t‖) t) := by
    intro t
    have hreal : ‖d t * F t - box.indicator (fun t => d t * P t * F t) t‖ ≤
        S * (δ * ‖d t‖ + (1 + Bm) * bad.indicator (fun t => ‖d t‖) t) := by
      by_cases ht : t ∈ bad
      · rw [Set.indicator_of_mem ht]
        have h1 : ‖box.indicator (fun t => d t * P t * F t) t‖ ≤ ‖d t‖ * Bm * S := by
          by_cases hb : t ∈ box
          · rw [Set.indicator_of_mem hb, norm_mul, norm_mul]
            have := mul_le_mul (hPb t) (hS t) (norm_nonneg _) hB
            nlinarith [norm_nonneg (d t), norm_nonneg (P t), norm_nonneg (F t)]
          · rw [Set.indicator_of_notMem hb, norm_zero]; positivity
        have h2 : ‖d t * F t‖ ≤ ‖d t‖ * S := by
          rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hS t) (norm_nonneg _)
        calc _ ≤ ‖d t * F t‖ + ‖box.indicator (fun t => d t * P t * F t) t‖ := norm_sub_le _ _
          _ ≤ ‖d t‖ * S + ‖d t‖ * Bm * S := add_le_add h2 h1
          _ ≤ S * (δ * ‖d t‖ + (1 + Bm) * ‖d t‖) := by
            nlinarith [norm_nonneg (d t), mul_nonneg (mul_nonneg hS0 hδ) (norm_nonneg (d t))]
      · rw [Set.indicator_of_notMem ht]
        obtain ⟨hb, hp⟩ := hgood t ht
        rw [Set.indicator_of_mem hb]
        have e : d t * F t - d t * P t * F t = d t * F t * (1 - P t) := by ring
        rw [e, norm_mul, norm_mul, norm_sub_rev]
        have := mul_le_mul (hS t) hp (norm_nonneg _) hS0
        nlinarith [norm_nonneg (d t), norm_nonneg (F t), norm_nonneg (P t - 1)]
    have hind : bad.indicator (fun t => ENNReal.ofReal ‖d t‖) t = ENNReal.ofReal (bad.indicator (fun t => ‖d t‖) t) := by
      by_cases ht : t ∈ bad <;> simp [ht]
    rw [hind, ← ENNReal.ofReal_mul hδ, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity)
      (by have : 0 ≤ bad.indicator (fun t => ‖d t‖) t := Set.indicator_nonneg (fun _ _ => norm_nonneg _) t
          positivity), ← ENNReal.ofReal_mul hS0, ← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal hreal
  refine (lintegral_mono hpt).trans (le_of_eq ?_)
  have hm1 : Measurable fun t => ENNReal.ofReal ‖d t‖ := hd.norm.measurable.ennreal_ofReal
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_add_left (hm1.const_mul _),
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
end ArtinGaloisProofs.a12_fin5z
