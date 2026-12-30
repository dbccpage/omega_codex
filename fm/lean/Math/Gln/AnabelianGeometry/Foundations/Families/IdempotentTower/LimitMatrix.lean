import Mathlib
import Gln.AnabelianGeometry.Foundations.Families.IdempotentTower.AdicLift
import Gln.AnabelianGeometry.Foundations.Families.IdempotentTower.MatrixCompatibility

noncomputable section

namespace PadicSections
namespace G
namespace IdempotentTowerLimitMatrix

open TruncatedWittModel IdempotentCornerMaps

theorem s2_holds : PadicSections.G.IdempotentCornerMaps.S2 := by
  intro W _ p Sg Md hAx _ hc Sl e e' g he _ hg _ _ rh rh' b b' hb hb'
  have hx : ∀ i j, ∃ x : W, ∀ κ, Ideal.Quotient.mk (Ideal.span {p ^ κ}) x =
      LinearMap.toMatrix (b' κ) (b κ) (cornerMap Md κ (e κ) (g κ) (e' κ)) i j := fun i j =>
    AdicLiftOfCompatibleSystem.lift hc _ (fun κ =>
      (MatrixCompatibility.toMatrix_cornerMap_eq_red Md hAx Sl e e' g he hg rh rh' b b' hb hb' κ i j).symm)
  choose x hxx using hx
  exact ⟨Matrix.of x, fun κ => by ext i j; simp [hxx]⟩

end IdempotentTowerLimitMatrix
end G
end PadicSections
