import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.IsotypicPicard.CartierInjectiveCoverStatement
import Gln.AnabelianGeometry.Foundations.Curves.CoverEigenforms.PullbackMultiples

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

theorem isCharacterEigenvector_pow {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω] {C₁ : Cv k Ω} {G : Type} [Group G]
    {ρ : G →* (C₁.F ≃ₐ[Ω] C₁.F)} {χ : G →* Ωˣ} {y : C₁.F} (h : IsCharacterEigenvector ρ χ y) (m : ℕ) :
    IsCharacterEigenvector ρ (χ ^ m) (y ^ m) := by
  intro g
  rw [map_pow, h g, smul_pow, MonoidHom.pow_apply, Units.val_pow_eq_pow_val]

theorem eq_zero_of_eigenvector_of_cartier_eq_zero (hKd1 : CoverDifferentialsSecondProperty) (hCa0 : CartierOperatorStatement) {p : ℕ} {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω]
    (hp : p.Prime) (hU : IsUniversalDomain p k k Ω) {C₀ Cm : Cv k Ω} (hC₀ : C₀.IsCurveModel) (hCm : Cm.IsCurveModel) (Δ : CoordinateDerivation₂ C₀)
    {G : Type} [Group G] [Fintype G] (hcard : ¬ p ∣ Fintype.card G) (j : C₀.F →ₐ[Ω] Cm.F)
    (ρ : G →* (Cm.F ≃ₐ[Ω] Cm.F)) (hCov : Cov C₀ Cm j ρ) (Δm : CoordinateDerivation₂ Cm) (hΔm : Δm.t₀ = j Δ.t₀)
    (χ₁ : G →* Ωˣ) (y₁ : Cm.F) (Dy : Cm.Dv) (D : C₀.Dv) (hy : y₁ ≠ 0) (hEg : IsCharacterEigenvector ρ χ₁ y₁)
    (hdiv : B.IsDivOf Ω Cm.F y₁ Dy) (hpu : ZarhinThetaJacobians.IsDivisorPullback₂ j D Dy)
    (hInj : Set.InjOn (Δ.CartierOperator p) (Δ.FormsWithBoundedPoles (p • D) : Set C₀.F)) :
    ∀ u ∈ Δm.FormsWithBoundedPoles 0, IsCharacterEigenvector ρ (χ₁ ^ p) u → Δm.CartierOperator p u = 0 → u = 0 := by
  intro u hu hEu hCu
  obtain ⟨hCaj, -, hχ⟩ := hKd1 p k Ω hp hU C₀ Cm hC₀ hCm Δ G hcard j ρ hCov Δm hΔm
  have hCa := hCa0 p k k Ω hp hU Cm hCm Δm
  have hd := isDivOf_zpow₃ hdiv (p : ℤ)
  have hP := pu_zsmul_of_pu hpu (p : ℤ)
  simp only [zpow_natCast, natCast_zsmul] at hd hP
  obtain ⟨h₀, hh₀, rfl⟩ := ((hχ (χ₁ ^ p)).2 (y₁ ^ p) (p • Dy) (pow_ne_zero _ hy) (isCharacterEigenvector_pow hEg p) hd).2
    (p • D) hP u |>.mp ⟨hu, hEu⟩
  rw [hCa.2.1.2.1, hCaj] at hCu
  have h1 : j (Δ.CartierOperator p h₀) = 0 := (mul_eq_zero.mp hCu).resolve_left hy
  have h2 : Δ.CartierOperator p h₀ = 0 := by
    have := j.injective (h1.trans (map_zero j).symm); exact this
  have h3 : h₀ = 0 := by
    have hz : Δ.CartierOperator p 0 = 0 := by
      have := (hCa0 p k k Ω hp hU C₀ hC₀ Δ).2.1.1 0 0
      simp at this; exact this
    exact hInj hh₀ (Submodule.zero_mem _) (h2.trans hz.symm)
  rw [h3, map_zero, mul_zero]

end PadicSections.G.Mv
