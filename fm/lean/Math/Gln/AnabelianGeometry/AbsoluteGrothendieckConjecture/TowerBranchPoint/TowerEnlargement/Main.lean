import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowerBranchPoint.TowerEnlargement.Points
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowerBranchPoint.Statement

namespace AbsoluteGrothendieck.W82.En
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.L0 AbsoluteGrothendieck.CrossedProductTowers AbsoluteGrothendieck.CrossedProductTowers.E3
set_option autoImplicit false
noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : Ctx p} {A : Arith X}

variable (p) in
theorem towerEnlargementToStabilizer_of_in₂ (h : In p) : TowerEnlargementToStabilizer p := by
  intro X A T V _ hV hT hMx
  have H : towerEnlargementHypotheses X A := ⟨h.h.gal, h.h.om, h.h.conj, h.h.pnt, h.h.gi, h.h.cuspCondition₂⟩
  exact ⟨enlargedTower₂ H T hT hV hMx, RingEquiv.refl T.KK, enlargement_tower H T hT hV hMx, enlargement_mx_top H T hT hV hMx,
    fun n G io q hq => isPt_enlargement_of_isPt H T hT hV hMx G io q hq⟩

end
end AbsoluteGrothendieck.W82.En
