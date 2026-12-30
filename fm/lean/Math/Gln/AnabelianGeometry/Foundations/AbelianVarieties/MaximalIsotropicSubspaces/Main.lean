import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.MaximalIsotropicSubspaces.LevelMatrices
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaStatements.LevelImages

noncomputable section

open Classical Matrix

namespace PadicSections.G.ZarhinThetaJacobians

open PadicSections.B PadicSections.G.ThetaVarieties

theorem zKm_of (hPg : InfinitelyManyLevelsIsomorphic) (hMx1 : TorsionMapsHaveIntegralMatrices) (hGs : AutomorphismMatrixIsSimilitude) : ZKm := by
  intro p K k Ω _ _ _ _ _ _ _ hp hUm h T hT hfg l _ ζ n _ ι Ψ hlp hζ hTl W hW hG
  have hσ : ∀ σ : Ω ≃ₐ[K] Ω, ∃ g : Matrix n n ℚ_[l], GlS ι σ g := fun σ => by
    obtain ⟨g, hg, -⟩ := hGs p K k Ω hp hUm h T hT l ζ n ι Ψ hlp hζ hTl σ
    exact ⟨g, hg⟩
  have hMi : ∀ m ≥ 1, IsStableMaximalIsotropic T (l ^ (2 * m)) (torsionLevelSubgroup ι W m) := fun m _ =>
    Mi_torsionLevelSubgroup hTl hζ W hW hG hσ m
  obtain ⟨m₀, -, hP⟩ := hPg p K k Ω hp hUm h T hT hfg l (torsionLevelSubgroup ι W) Fact.out hlp hMi
  obtain ⟨Q, hQ, hQi⟩ := exists_integral_matrix_range_eq W
  have hQW : ∀ y, Q *ᵥ y ∈ W := fun y => hQ ▸ LinearMap.mem_range_self _ y
  choose e he ū u u' hAd hrel using hP
  choose A B hA hAi hBi hAB hAW using fun a =>
    exists_integral_matrices_mul_eq_pow_smul hMx1 hTl W hW Q hQi hQW (ū a) (u a) (u' a) (hrel a)
  have hl0 : (l : ℚ_[l]) ≠ 0 := by exact_mod_cast (Fact.out : l.Prime).ne_zero
  refine padicVector_lim W Ψ hW (Submodule.span ℚ_[l] (MatricesOfMapsWithAdjoint k ι ι)) Q hQ _ (pow_ne_zero (2 * m₀) hl0) A B
    (fun a => Submodule.subset_span ⟨u a, ⟨u' a, hAd a⟩, hA a⟩) hAi hBi hAB
    (fun a x w hx hw hwi => (hAW a x w hx hw hwi).trans ?_)
  rw [norm_pow, norm_pow]
  exact pow_le_pow_of_le_one (norm_nonneg _) Padic.norm_p_lt_one.le (by have := he a; omega)

end PadicSections.G.ZarhinThetaJacobians
