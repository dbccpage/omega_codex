import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SecondMomentCircles.ThreeFormsVanishing.TransformDecay
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SecondMomentCircles.Statements.VanishingCriterion

namespace AbsoluteGrothendieck.SecondMomentDistributions.ThreeFormsVanishing
open AbsoluteGrothendieck.SecondMomentDistributions
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem lt_L3coreE_of (hD1 : D1_Cut p) (hD2L : LocallyConstantHasLevel p) (hD3 : LevelFourierExpansion p) (hD3C : ExistsLevelCharacters p)
    (hU1 : U1_Cut p) (hU2 : U2_Cut p) (hSEP : SeparationProperty p) (hOB : LatticeOrbitBound p) (hpermOrbitBound : CommutingPermOrbitSumBound p)
    (hSP : StationaryPhaseFourierBound p) (hW : W_Cut p) : L3coreE_Cut p :=
  lt_L3core_asm p hD1 hU2 hW (lt_NuBdd_thm p hOB hD2L)
    (lt_NuDec_thm p hU1 hD3 hD3C hSP hpermOrbitBound hSEP)

theorem fourierBoundedOnCharacters_of_fourierBound {ι : Type} [Fintype ι] (μ : Dist p (Lat p ι)) (B : ℝ) (h : FT p μ B) :
    FourierBoundedOnCharacters p μ B := by
  intro e he n δ χ hχ
  apply h χ
  · rw [hχ]
    apply (he.2 _).2
    simp
  · intro x y
    rw [hχ, hχ, hχ, ← he.1]
    congr 1
    rw [← add_div]
    congr 1
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [Pi.add_apply, PadicInt.coe_add, mul_add]

theorem lt_L3core_of (hD1 : D1_Cut p) (hD2L : LocallyConstantHasLevel p) (hD3 : LevelFourierExpansion p) (hD3C : ExistsLevelCharacters p)
    (hU1 : U1_Cut p) (hU2 : U2_Cut p) (hSEP : SeparationProperty p) (hOB : LatticeOrbitBound p) (hpermOrbitBound : CommutingPermOrbitSumBound p)
    (hSP : StationaryPhaseFourierBound p) (hW : W_Cut p) : L3core_Cut p := by
  intro μ B N' N u hN' hN'N hO hFT
  exact lt_L3coreE_of p hD1 hD2L hD3 hD3C hU1 hU2 hSEP hOB hpermOrbitBound hSP hW μ B N' N u hN' hN'N hO
    (fourierBoundedOnCharacters_of_fourierBound p μ B hFT)

end
end AbsoluteGrothendieck.SecondMomentDistributions.ThreeFormsVanishing
