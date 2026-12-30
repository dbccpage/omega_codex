import Gln.ArtinConjecture.GaloisFields.Statements.ConverseTheorem.TestPolynomialContourShift
set_option autoImplicit false
set_option linter.unusedVariables false
set_option maxHeartbeats 800000
open NumberField Filter Topology Complex MeasureTheory
open scoped Classical
noncomputable section
namespace ArtinGalois.AutomorphicHeckeAnalysis.TruncationTailPieces
open ArtinGalois.AutomorphicHeckeAnalysis ArtinGalois.AutomorphicHeckeAnalysis.MatchedResidues ArtinGalois.AutomorphicHeckeAnalysis.Pl ArtinGalois.AutomorphicHeckeAnalysis.Pt
open DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.AsaiFamilyMasses

def TA : Prop := Ana → ArtinGalois.SliceCentralCharacter.Coef → ∀ R r, r < R → ForallTwistData fun k _ _ _ _ _ _ _ _ T gc =>
  ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ Tw : Tower2 k, Tw.N = 2 * n + 1 → ∃ O₁ : ℝ,
  ∀ (c : Cf (base T) (r + 1)) (x : Fin c.1 → ℂ) (σ θ B : ℝ), 0 ≤ θ → θ ≤ th R / 100 → θ ≤ σ →
    σ + θ + 1 ≤ B → ∃ K₂ : ℝ,
    ∀ (i : Fam Tw) (Y : ℝ), 1 ≤ Y → ∀ (m' : ℕ) (π' : Fin m' → Form k), ∑ a, (base T).rank (π' a) ≤ R →
    ∀ s : Fin m' → ℂ, (∀ j, |(s j).re - σ| ≤ θ) → ∀ t : Fin c.1 → ℝ,
      ‖ContinuedCutSeriesMean T Tw n gc R i c.2.1 π' s Y (line B t) -
        D (bd T Tw n gc c.2.1 (line B t)) (ShiftedDualDifferenceSum T Tw n gc π' s) *
          ContinuedDifferenceMean T Tw n gc R i 1 π' (Fin.append (fun a => conjugateDualForm (π' a)) c.2.1) (s, Fin.append (-s) (line B t))‖ ≤
      K₂ * Y ^ (σ + θ + O₁ - B)

def TailIntegrandsIntegrable : Prop := Ana → ArtinGalois.SliceCentralCharacter.Coef → ∀ R r, r < R → ForallTwistData fun k _ _ _ _ _ _ _ _ T gc =>
  ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ Tw : Tower2 k, Tw.N = 2 * n + 1 →
  ∀ (c : Cf (base T) (r + 1)) (x : Fin c.1 → ℂ) (σ θ B : ℝ), 0 ≤ θ → θ ≤ th R / 100 → θ ≤ σ →
    σ + θ + 1 ≤ B → ∃ K₃ : ℝ,
    ∀ (i : Fam Tw) (Y : ℝ), 1 ≤ Y → ∀ (m' : ℕ) (π' : Fin m' → Form k), ∑ a, (base T).rank (π' a) ≤ R →
    ∀ s : Fin m' → ℂ, (∀ j, |(s j).re - σ| ≤ θ) →
      Integrable (fun t => wt T Tw n gc i c.2.1 x (line B t) * ContinuedCutSeriesMean T Tw n gc R i c.2.1 π' s Y (line B t)) ∧
      Integrable (fun t => TestMeanIntegrand T Tw n gc R i c.2.1 x π' s (line B t)) ∧
      Integrable (fun t => wt T Tw n gc i c.2.1 x (line B t)) ∧
      ∫ t, ‖wt T Tw n gc i c.2.1 x (line B t)‖ ≤ K₃ * (W0 T Tw n gc).X i ^ (((r + 1 : ℕ) : ℝ) * B)

end ArtinGalois.AutomorphicHeckeAnalysis.TruncationTailPieces

namespace ArtinGaloisProofs.MeanTailBound
open ArtinGalois.AutomorphicHeckeAnalysis ArtinGalois.AutomorphicHeckeAnalysis.MatchedResidues ArtinGalois.AutomorphicHeckeAnalysis.Pl ArtinGalois.AutomorphicHeckeAnalysis.Pt ArtinGalois.AutomorphicHeckeAnalysis.TruncationTailPieces
open DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.AsaiFamilyMasses

theorem truncation_tail_of_pieces (hA : TA) (hB : TailIntegrandsIntegrable) : ArtinGalois.AutomorphicHeckeAnalysis.Pt.ContourShiftTailInput := by
  unfold ArtinGalois.AutomorphicHeckeAnalysis.Pt.ContourShiftTailInput ArtinGalois.AutomorphicHeckeAnalysis.Pt.Tail
  intro ha hc R r hr k _ _ k' L K _ _ hS T gc hk
  obtain ⟨n₁, h₁⟩ := hA ha hc R r hr k k' L K hS T gc hk
  obtain ⟨n₂, h₂⟩ := hB ha hc R r hr k k' L K hS T gc hk
  refine ⟨max n₁ n₂, fun n hn Tw hN => ?_⟩
  obtain ⟨O₁, hO⟩ := h₁ n (le_of_max_le_left hn) Tw hN
  refine ⟨O₁, fun c x σ θ B hθ hθR hθσ hB' => ?_⟩
  obtain ⟨K₂, hK₂⟩ := hO c x σ θ B hθ hθR hθσ hB'
  obtain ⟨K₃, hK₃⟩ := h₂ n (le_of_max_le_right hn) Tw hN c x σ θ B hθ hθR hθσ hB'
  refine ⟨|K₂| * K₃, fun i Y hY m' π' hπ' s hs => ?_⟩
  obtain ⟨i1, i2, i3, hw⟩ := hK₃ i Y hY m' π' hπ' s hs
  rw [← mul_sub, ← integral_sub i1 i2, norm_mul]
  have hpi : ‖((2 * Real.pi : ℂ) ^ (c.1 : ℕ))⁻¹‖ ≤ 1 := by
    rw [norm_inv, norm_pow]
    apply inv_le_one_of_one_le₀
    apply one_le_pow₀
    rw [Complex.norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
    nlinarith [Real.pi_gt_three]
  set E := Y ^ (σ + θ + O₁ - B) with hE
  have hEn : 0 ≤ E := Real.rpow_nonneg (by linarith) _
  have hpt : ∀ t, ‖wt T Tw n gc i c.2.1 x (line B t) * ContinuedCutSeriesMean T Tw n gc R i c.2.1 π' s Y (line B t) -
      TestMeanIntegrand T Tw n gc R i c.2.1 x π' s (line B t)‖ ≤ ‖wt T Tw n gc i c.2.1 x (line B t)‖ * (|K₂| * E) := by
    intro t
    have e : wt T Tw n gc i c.2.1 x (line B t) * ContinuedCutSeriesMean T Tw n gc R i c.2.1 π' s Y (line B t) -
        TestMeanIntegrand T Tw n gc R i c.2.1 x π' s (line B t) = wt T Tw n gc i c.2.1 x (line B t) *
        (ContinuedCutSeriesMean T Tw n gc R i c.2.1 π' s Y (line B t) - D (bd T Tw n gc c.2.1 (line B t)) (ShiftedDualDifferenceSum T Tw n gc π' s) *
          ContinuedDifferenceMean T Tw n gc R i 1 π' (Fin.append (fun a => conjugateDualForm (π' a)) c.2.1) (s, Fin.append (-s) (line B t))) := by
      unfold TestMeanIntegrand; ring
    rw [e, norm_mul]
    gcongr
    exact (hK₂ i Y hY m' π' hπ' s hs t).trans (by gcongr; exact le_abs_self _)
  have hint := norm_integral_le_of_norm_le (i3.norm.mul_const (|K₂| * E)) (Filter.Eventually.of_forall hpt)
  rw [integral_mul_const] at hint
  have h0 : 0 ≤ ∫ t, ‖wt T Tw n gc i c.2.1 x (line B t)‖ * (|K₂| * E) :=
    integral_nonneg fun t => by positivity
  rw [integral_mul_const] at h0
  calc _ ≤ 1 * ((∫ t, ‖wt T Tw n gc i c.2.1 x (line B t)‖) * (|K₂| * E)) := by
        gcongr
    _ ≤ 1 * ((K₃ * (W0 T Tw n gc).X i ^ (((r + 1 : ℕ) : ℝ) * B)) * (|K₂| * E)) := by gcongr
    _ = _ := by ring
end ArtinGaloisProofs.MeanTailBound
