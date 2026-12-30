import Gln.ArtinConjecture.GaloisFields.LFunctions.HighRankBound.IntegrandHypotheses
set_option autoImplicit false
open MeasureTheory Complex Filter Topology Metric
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.A6High
open ArtinGalois ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.AW.TowerWithFamilies ArtinGalois.A6 ArtinGalois.LabelledConfigurationBounds

variable {B : Base} {W : TowerWithFamilies B} {c : Consts} {i : W.Fam}

lemma mkNu (hAx : W.Ax c) (hNu : MeanValueSeriesProperties.ComplexMeasureProperties) {σ Kν : ℝ} (hσ0 : 0 < σ) (hσ1 : σ ≤ 2 * c.y) (hK : 0 ≤ Kν)
    (hmass : ∀ (Φ : List (Ptc B) → ℂ) (b : ℝ),
      (∀ cf : List (Ptc B), (∀ ξ ∈ cf, W.Pool c i ξ.1 ∧ ξ.2.re = σ ∧ |ξ.2.im| ≤ 3 * W.H c i) → ‖Φ cf‖ ≤ b) →
        ‖W.nu c i σ Φ‖ ≤ Kν * b) : MeasureLineHypotheses W c i σ Kν := by
  obtain ⟨hfin, -, -, hrest⟩ := hNu B c W hAx i
  obtain ⟨hlin, hfub⟩ := hrest σ hσ0 hσ1
  have hH : 0 ≤ W.H c i := by
    unfold TowerWithFamilies.H; exact Real.rpow_nonneg (by linarith [hAx.T1 i]) _
  exact ⟨hH, fun π => (hAx.a4.rank π).1, hfin, hK, hlin, fun U _ m _ Φ b hb h => hfub U m Φ b hb h, hmass⟩

lemma norm_kY_le {Kk Y ρ : ℝ} (hkk : ∀ α : ℂ, 0 < α.re → α.re ≤ 1 → ‖kk α‖ ≤ Kk / α.re * (1 + α.im ^ 2)⁻¹)
    (hY : 0 < Y) (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (θ : ℝ) :
    ‖kY Y ρ θ‖ ≤ Y ^ ρ * (Kk / ρ) * (1 + θ ^ 2)⁻¹ := by
  unfold kY
  rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hY]
  have hre : ((ρ : ℂ) + θ * I).re = ρ := by simp
  have him : ((ρ : ℂ) + θ * I).im = θ := by simp
  have := hkk ((ρ : ℂ) + θ * I) (by rw [hre]; exact hρ) (by rw [hre]; exact hρ1)
  rw [hre, him] at this
  rw [hre]
  calc Y ^ ρ * ‖kk (↑ρ + ↑θ * I)‖ ≤ Y ^ ρ * (Kk / ρ * (1 + θ ^ 2)⁻¹) :=
        mul_le_mul_of_nonneg_left this (by positivity)
    _ = _ := by ring

end ArtinGaloisProofs.A6High
