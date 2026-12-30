import Mathlib.Analysis.SpecialFunctions.Elliptic.Weierstrass
import Mathlib.Analysis.Complex.UpperHalfPlane.Topology

noncomputable section
open UpperHalfPlane

namespace PadicSections.GrothendieckTeichmullerTheory.R

def DoubledPeriodPair (τ : ℍ) : PeriodPair where
  ω₁ := 2 * (τ : ℂ)
  ω₂ := 2
  indep := by
    rw [LinearIndependent.pair_iff]
    intro s t h
    have him := congrArg Complex.im h
    have hre := congrArg Complex.re h
    simp at him hre
    have hτ : 0 < (τ : ℂ).im := τ.2
    have hs : s = 0 := by
      rcases him with h1 | h1
      · exact h1
      · exact absurd h1 (by simpa using hτ.ne')
    subst hs
    simp at hre
    exact ⟨rfl, by linarith⟩

theorem Lt_ω₁ (τ : ℍ) : (DoubledPeriodPair τ).ω₁ = 2 * (τ : ℂ) := rfl
theorem Lt_ω₂ (τ : ℍ) : (DoubledPeriodPair τ).ω₂ = 2 := rfl

end PadicSections.GrothendieckTeichmullerTheory.R
