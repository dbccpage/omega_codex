import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeights.FixedFieldTower.ArithmeticAction
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.HodgeTateWeights.SemilinearTower.Statement

namespace AbsoluteGrothendieck.CurveHodgeTateWeights.FixedFieldTower
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions

noncomputable section
variable {p : ℕ} [Fact p.Prime] {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F]
  [T2Space F] [TotallyDisconnectedSpace F] {G1 : Subgroup (padicAbsGaloisGroup p)} {H0 : Subgroup (padicInertiaSubgroup p)}
  {ρ1 : G1 →* MulAut F} {ρ : H0 →* MulAut F}

def actionContextAtEveryPrime (hp : 2 ≤ p) (hF : ProP p F) (hA : CurveSurfaceGroup.Act p ρ1 ρ) : R.CtxAtEveryPrime p where
  H0 := H0
  F := F
  ρ := ρ
  p2 := hp
  H0_open := isOpen_inertia_subgroup_of_curveSurfaceGroup_act hA
  proP := hF
  act := arithmeticAction_of_act hA

def contextArithActionAtEveryPrime (hp : 2 ≤ p) (hF : ProP p F) (hA : CurveSurfaceGroup.Act p ρ1 ρ) : R.ArithAtEveryPrime (actionContextAtEveryPrime hp hF hA) where
  G1 := G1
  G1_open := hA.1
  ρ1 := ρ1
  cont := hA.2.1
  mem := hA.2.2.1
  res := hA.2.2.2

end

end AbsoluteGrothendieck.CurveHodgeTateWeights.FixedFieldTower
