import Gln.Functoriality.SmallRank.LFunctions.UnitaryZetaIntegrals.Statements02
import Gln.Functoriality.SmallRank.PadicGroups.SymplecticModels.MirabolicDescent
open NumberField IsDedekindDomain Matrix
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryLift.UnitaryFunctionalUniqueness
open AdelicSymplecticBasics (Pl Fv toV)
open SymplecticTransfer
theorem unitaryMultiplicityOneLastStage_holds : UnitaryMultiplicityOneLastStage := by
  intro E _ _ _ n v ψ _ _ P hP 𝒲 hW B hB hB'
  have a : ∀ (m : (Fin 2 → ℂ) →ₗ[ℂ] ℂ) (W : 𝒲), ∃ c : ℂ, ∀ y : P, m (B y W) = c * y.1 1 := fun m W => by
    obtain ⟨g, hg⟩ := LinearMap.exists_extend (m ∘ₗ B.flip W)
    have e : ∀ y : P, g y.1 = m (B y W) := fun y => LinearMap.congr_fun hg y
    obtain ⟨c, hc⟩ := hP.uniq g fun u hu y hy => by
      have := hB u hu ⟨y, hy⟩ W
      have r := e (hP.rinv.rep u ⟨y, hy⟩)
      have r' := e ⟨y, hy⟩
      simp only at r'
      rw [this, map_smul, smul_eq_mul, ← r'] at r
      exact r
    exact ⟨c, fun y => (e y).symm.trans (hc y.1 y.2)⟩
  have b : ∀ (m : (Fin 2 → ℂ) →ₗ[ℂ] ℂ) (y : P), ∃ c : ℂ, ∀ W : 𝒲, m (B y W) = c * W.1 1 := fun m y => by
    obtain ⟨g, hg⟩ := LinearMap.exists_extend (m ∘ₗ B y)
    have e : ∀ W : 𝒲, g W.1 = m (B y W) := fun W => LinearMap.congr_fun hg W
    obtain ⟨c, hc⟩ := hW.2.2 g fun x hx W hW' => by
      have := hB' x hx y ⟨W, hW'⟩
      have r := e (hW.1.1.rep x ⟨W, hW'⟩)
      have r' := e ⟨W, hW'⟩
      simp only at r'
      rw [this, map_smul, smul_eq_mul, ← r'] at r
      exact r
    exact ⟨c, fun W => (e W).symm.trans (hc W.1 W.2)⟩
  by_cases h : ∃ (y₀ : P) (W₀ : 𝒲), y₀.1 1 ≠ 0 ∧ W₀.1 1 ≠ 0
  · obtain ⟨y₀, W₀, hy, hw⟩ := h
    obtain ⟨l, l0, hl⟩ := LocalHarmonicAnalysis.FourierJacobiUniqueness.exists_ne_zero_functional_apply_eq_zero (B y₀ W₀)
    refine ⟨l, l0, fun y W => ?_⟩
    obtain ⟨c, hc⟩ := a l W
    obtain ⟨d, hd⟩ := b l y₀
    have d0 : d = 0 := by
      have := (hd W₀).symm.trans hl
      exact (mul_eq_zero.1 this).resolve_right hw
    have c0 : c = 0 := by
      have := (hc y₀).symm.trans ((hd W).trans (by rw [d0, zero_mul]))
      exact (mul_eq_zero.1 this).resolve_right hy
    rw [hc, c0, zero_mul]
  · push Not at h
    refine ⟨LinearMap.proj 0, fun e => by simpa using LinearMap.congr_fun e 1, fun y W => ?_⟩
    by_cases hy : y.1 1 = 0
    · obtain ⟨c, hc⟩ := a (LinearMap.proj 0) W
      rw [hc, hy, mul_zero]
    · obtain ⟨c, hc⟩ := b (LinearMap.proj 0) y
      rw [hc, h y W hy, mul_zero]
end UnitaryLift.UnitaryFunctionalUniqueness
