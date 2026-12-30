import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorBound.Defs
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorBound.GradedPieces.EigenvectorProducts
namespace AbsoluteGrothendieck.SenOperatorTraceBound.MagnusGradedPieces
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.MagnusFoxCusps AbsoluteGrothendieck.TruncatedMagnusSeries AbsoluteGrothendieck.TruncatedMagnusSeries.TruncatedSeriesAlgebra AbsoluteGrothendieck.SenOperatorTraceBound
noncomputable section
variable (p : ℕ) [Fact p.Prime]

section
variable {R : ℕ} (Θ : W0 R 4 → W0 R 4 → ℂ_[p])
open Submodule

theorem span_eigenvectorProducts_le_comap_fallingFactorialFour (hD : IsDer p Θ) (n : ℕ) (hn : n ≤ 3) :
    span ℂ_[p] (eigenvectorProducts p Θ n) ≤ (seriesOfLengthGe p (n + 2)).comap (SenFallingFactorialFour p Θ) :=
  span_le.mpr fun x hx => low_fallingFactorialFour_of_mem_eigenvectorProducts p Θ hD n hn x hx

theorem span_eigenvectorProducts_le_comap_fallingFactorialFive (hD : IsDer p Θ) (n : ℕ) (hn : n ≤ 4) :
    span ℂ_[p] (eigenvectorProducts p Θ n) ≤ (seriesOfLengthGe p (n + 2)).comap (SenFallingFactorialFour p Θ * (tt p Θ - 4)) :=
  span_le.mpr fun x hx => low_fallingFactorialFive_of_mem_eigenvectorProducts p Θ hD n hn x hx

theorem low_senFallingFactorialFour_of_low (hD : IsDer p Θ) {D : ℕ} (y : W0 R 4 → ℂ_[p]) (hy : Low p D y) :
    Low p D (SenFallingFactorialFour p Θ y) := by
  have h := low_senFallingFactorialFour_sub_smul p Θ hD (D := D) (x := 0) (c := 0) (α := 1) (y := y)
    (by rw [map_zero, smul_zero, sub_zero]; exact (seriesOfLengthGe p D).zero_mem) (by rw [smul_zero, sub_zero]; exact hy)
  rwa [smul_zero, sub_zero] at h

theorem low_four_senFallingFactorialFour_of_low_three (hS : Str p Θ) (y : W0 R 4 → ℂ_[p]) (hy : Low p 3 y) : Low p 4 (SenFallingFactorialFour p Θ y) := by
  obtain ⟨v, hv, r, hr, rfl⟩ := mem_sup.mp (gr_span p Θ hS 3 y hy)
  rw [map_add]
  exact (seriesOfLengthGe p 4).add_mem (gr_low_mono p (by norm_num) _ (span_eigenvectorProducts_le_comap_fallingFactorialFour p Θ hS.1 3 le_rfl hv))
    (low_senFallingFactorialFour_of_low p Θ hS.1 r hr)

theorem low_four_senFallingFactorialFour_of_low_two (hS : Str p Θ) (y : W0 R 4 → ℂ_[p]) (hy : Low p 2 y) : Low p 4 (SenFallingFactorialFour p Θ y) := by
  obtain ⟨v, hv, r, hr, rfl⟩ := mem_sup.mp (gr_span p Θ hS 2 y hy)
  rw [map_add]
  exact (seriesOfLengthGe p 4).add_mem (span_eigenvectorProducts_le_comap_fallingFactorialFour p Θ hS.1 2 (by norm_num) hv) (low_four_senFallingFactorialFour_of_low_three p Θ hS r hr)

theorem low_three_senFallingFactorialFour_of_low_one (hS : Str p Θ) (y : W0 R 4 → ℂ_[p]) (hy : Low p 1 y) : Low p 3 (SenFallingFactorialFour p Θ y) := by
  obtain ⟨v, hv, r, hr, rfl⟩ := mem_sup.mp (gr_span p Θ hS 1 y hy)
  rw [map_add]
  exact (seriesOfLengthGe p 3).add_mem (span_eigenvectorProducts_le_comap_fallingFactorialFour p Θ hS.1 1 (by norm_num) hv)
    (gr_low_mono p (by norm_num) _ (low_four_senFallingFactorialFour_of_low_two p Θ hS r hr))

theorem fallingFactorialFive_eq_zero_of_low_three (hS : Str p Θ) (y : W0 R 4 → ℂ_[p]) (hy : Low p 3 y) :
    (SenFallingFactorialFour p Θ * (tt p Θ - 4)) y = 0 := by
  obtain ⟨v, hv, r, hr, rfl⟩ := mem_sup.mp (gr_span p Θ hS 3 y hy)
  obtain ⟨v', hv', r', hr', rfl⟩ := mem_sup.mp (gr_span p Θ hS 4 r hr)
  have h0 : r' = 0 := gr_low_five p (d := 4 + 1) le_rfl hr'
  subst h0
  rw [add_zero, map_add]
  refine gr_low_five p (d := 5) le_rfl ((seriesOfLengthGe p 5).add_mem (span_eigenvectorProducts_le_comap_fallingFactorialFive p Θ hS.1 3 (by norm_num) hv) ?_)
  exact gr_low_mono p (by norm_num) _ (span_eigenvectorProducts_le_comap_fallingFactorialFive p Θ hS.1 4 le_rfl hv')

end
end
end AbsoluteGrothendieck.SenOperatorTraceBound.MagnusGradedPieces
