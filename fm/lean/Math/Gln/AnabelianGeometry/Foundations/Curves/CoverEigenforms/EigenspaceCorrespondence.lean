import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.CoverEigenforms.PullbackMultiples
import Gln.AnabelianGeometry.Foundations.Statements.CurvesAndJacobians.Part18

noncomputable section
open Classical
namespace PadicSections.G.Mv
open PadicSections.G.ThetaVarieties

theorem eg_zpow {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω] {C₁ : Cv k Ω} {G : Type} [CommGroup G]
    {ρ : G →* (C₁.F ≃ₐ[Ω] C₁.F)} {χ : G →* Ωˣ} {y : C₁.F} (h : IsCharacterEigenvector ρ χ y) (m : ℤ) :
    IsCharacterEigenvector ρ (χ ^ m) (y ^ m) := by
  intro g
  rw [map_zpow₀, h g]
  simp [Algebra.smul_def, mul_zpow, map_zpow₀, Units.val_zpow_eq_zpow_val]

theorem dict_of_kd1_ca0 (hKd1 : CoverDifferentialsSecondProperty) (hCa0 : CartierOperatorStatement) : CoverEigenDictionary := by
  intro p k Ω _ _ _ hp hU C Cm hC hCm Δ G _ _ hcard j ρ hCov Δm hΔm χ₁ y₁ Dy D hy hEg hdiv hpu σ hσ E
  obtain ⟨hCaj, -, hχ⟩ := hKd1 p k Ω hp hU C Cm hC hCm Δ G hcard j ρ hCov Δm hΔm
  have hCa := hCa0 p k k Ω hp hU Cm hCm Δm
  refine ⟨fun H => ?_, ?_⟩
  · exact ((hχ (χ₁ ^ (σ * (p : ℤ) ^ E))).2 (y₁ ^ (σ * (p : ℤ) ^ E)) ((σ * (p : ℤ) ^ E) • Dy)
      (zpow_ne_zero _ hy) (eg_zpow hEg _) (isDivOf_zpow₃ hdiv _)).2 _ (pu_zsmul_of_pu hpu _) H
  · intro e he h
    induction e with
    | zero => simp
    | succ e ih =>
      rw [Function.iterate_succ_apply', ih (by omega), Function.iterate_succ_apply']
      have hy' : y₁ ^ (σ * (p : ℤ) ^ (E - e)) = (y₁ ^ (σ * (p : ℤ) ^ (E - (e + 1)))) ^ p := by
        rw [← zpow_natCast, ← zpow_mul]
        congr 1
        have h2 : E - e = (E - (e + 1)) + 1 := by omega
        rw [h2, pow_succ]
        ring
      rw [hy', hCa.2.1.2.1, hCaj]

end PadicSections.G.Mv
