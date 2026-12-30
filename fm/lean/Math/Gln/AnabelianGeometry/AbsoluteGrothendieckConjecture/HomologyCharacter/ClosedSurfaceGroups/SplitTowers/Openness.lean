import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.UnramifiedTowers.OpennessWithWeights
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HomologyCharacter.ClosedSurfaceGroups.CompleteCurves.Statement

namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceGroupGalois.L0.Arith
end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceGroupGalois.L0.Arith
namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceGroupGalois.L0.Base
export _root_.AbsoluteGrothendieck.ClosedSurfaceGroupGalois.L0.Base (F H0 g hyp α β ρ)
end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceGroupGalois.L0.Base
namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.UnramifiedTowerOpen
export _root_.AbsoluteGrothendieck.UnramifiedTowerOpen (unramifiedTowerGroupOpen_holds)
end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.UnramifiedTowerOpen
namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers
export _root_.AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceGroupGalois.L0 (Arith)
end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers
namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.CrossedProductTowers.Pre0
end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.CrossedProductTowers.Pre0


namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.UnramifiedTowerOpen
variable (p : ℕ) [Fact p.Prime]

theorem unramifiedTowerOpen_Op : AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.TowerGroupOpen p := by
  intro X A T hT
  let X0 : CurveHodgeTateWeights.R.Ctx p :=
    { H0 := X.H0, F := X.F, ρ := X.ρ, p2 := X.hyp.1.1, H0_open := X.hyp.1.2.1,
      proP := X.hyp.1.2.2.1, act := X.hyp.1.2.2.2.2.1 }
  let A0 : CurveHodgeTateWeights.R.Arith X0 := ⟨A.G1, A.G1_open, A.ρ1, A.cont, A.mem, A.res⟩
  let T0 : CurveHodgeTateWeights.R.Pre0 A0 :=
    { KK := T.KK, E := T.E, act := T.act, faith := T.faith, semi := T.semi, cont := T.cont,
      img := T.img, D_closed := T.D_closed, fixX := T.fixX, fin := T.fin }
  refine unramifiedTowerGroupOpen_holds p X0 A0 X.g X.α X.β T0 X.hyp.2.1 (fun O d hd => ?_) hT
  have h : SemidirectProduct.inl d ∈ T.E := hd.1
  have h1 := T.cusp O ⟨_, h⟩ rfl fun z => by
    have h2 := hd.2 z
    simp only [CurveHodgeTateWeights.R.Pre0.a, dif_pos (show SemidirectProduct.inl d ∈ T0.E from h)] at h2
    exact h2
  exact SemidirectProduct.inl_injective ((congrArg Subtype.val h1).trans (map_one _).symm)

end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.UnramifiedTowerOpen
