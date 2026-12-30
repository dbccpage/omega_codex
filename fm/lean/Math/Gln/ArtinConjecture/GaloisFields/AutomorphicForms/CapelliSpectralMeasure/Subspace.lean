import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.CapelliSpectralMeasure.LevelMonotone
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.DerivativeStability.Main
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField Filter Topology Complex MeasureTheory Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.CapelliSmoothing
open ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AutomorphicHeckeAnalysis.CapelliSmoothingStatements

lemma P_smul {k : Type} [Field k] [NumberField k] {r : ℕ} (Z : Fix k r) (h : RamanujanSelberg.G k r → ℂ) (c : ℂ) :
    Z.P (c • h) = c • Z.P h := by
  funext g
  simp only [Fix.P, Pi.smul_apply, smul_eq_mul]
  rw [← integral_const_mul]
  congr 1; funext u
  rw [tsum_mul_left]; ring

end ArtinGaloisProofs.CapelliSmoothing

theorem ArtinGalois.AutomorphicHeckeAnalysis.CapelliSmoothingStatements.inHLin_holds : ArtinGalois.AutomorphicHeckeAnalysis.CapelliSmoothingStatements.InHLin := by
  intro k _ _ r Z hr Sg w₁ w₂ c h1 h2
  have hP := ArtinGaloisProofs.DerivativeStability.poincareMeasurableAdditive_holds k r Z hr
  refine ⟨h1.1.add (h2.1.const_smul c), fun a g => ?_, fun v hv x hx g => ?_, h1.2.2.2.1.add (h2.2.2.2.1.const_smul c),
    fun e he => ?_⟩
  · simp only [Pi.add_apply, Pi.smul_apply, h1.2.1 a g, h2.2.1 a g]
  · simp only [Pi.add_apply, Pi.smul_apply, h1.2.2.1 v hv x hx g, h2.2.2.1 v hv x hx g]
  · have hc : 0 < ‖c‖ + 1 := by positivity
    obtain ⟨f₁, c₁, s₁, i₁, e₁⟩ := h1.2.2.2.2 (e / 2) (by positivity)
    obtain ⟨f₂, c₂, s₂, i₂, e₂⟩ := h2.2.2.2.2 (e / 2 / (‖c‖ + 1)) (by positivity)
    refine ⟨f₁ + c • f₂, c₁.add (c₂.const_smul c), s₁.add (s₂.smul_left), fun v hv x hx g => ?_, ?_⟩
    · simp only [Pi.add_apply, Pi.smul_apply, (i₁ v hv x hx g).1, (i₁ v hv x hx g).2, (i₂ v hv x hx g).1,
        (i₂ v hv x hx g).2, and_self]
    · obtain ⟨m₁, hadd⟩ := hP f₁ (c • f₂) c₁ s₁ (c₂.const_smul c) (s₂.smul_left)
      have m₂ := (hP f₂ f₂ c₂ s₂ c₂ s₂).1
      have e3 : w₁ + c • w₂ - Z.P (f₁ + c • f₂) = (w₁ - Z.P f₁) + c • (w₂ - Z.P f₂) := by
        rw [hadd, ArtinGaloisProofs.CapelliSmoothing.P_smul, smul_sub]; abel
      rw [e3]
      have a1 : AEStronglyMeasurable (w₁ - Z.P f₁) (Z.μ.restrict Z.D) :=
        (h1.1.aestronglyMeasurable.sub m₁).restrict
      have a2 : AEStronglyMeasurable (c • (w₂ - Z.P f₂)) (Z.μ.restrict Z.D) :=
        ((h2.1.aestronglyMeasurable.sub m₂).const_smul c).restrict
      refine (eLpNorm_add_le (by norm_num)).trans ?_
      rw [eLpNorm_const_smul]
      calc eLpNorm (w₁ - Z.P f₁) 2 (Z.μ.restrict Z.D) + ‖c‖ₑ * eLpNorm (w₂ - Z.P f₂) 2 (Z.μ.restrict Z.D)
          ≤ ENNReal.ofReal (e / 2) + ENNReal.ofReal ‖c‖ * ENNReal.ofReal (e / 2 / (‖c‖ + 1)) := by
            rw [ofReal_norm_eq_enorm]; exact add_le_add e₁ (mul_le_mul' le_rfl e₂)
        _ = ENNReal.ofReal (e / 2 + ‖c‖ * (e / 2 / (‖c‖ + 1))) := by
            rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul (norm_nonneg _)]
        _ ≤ ENNReal.ofReal e := by
            apply ENNReal.ofReal_le_ofReal
            have : ‖c‖ * (e / 2 / (‖c‖ + 1)) ≤ e / 2 := by
              rw [mul_div_assoc']; rw [div_le_iff₀ hc]; nlinarith [norm_nonneg c]
            linarith
