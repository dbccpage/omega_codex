import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPCurveGroup.Assembly.CuspsAndCapping
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ProPCurveGroup.Statement

namespace AbsoluteGrothendieck.CurveSurfaceGroup
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.L0 AbsoluteGrothendieck.L1 AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch

noncomputable section
variable {p : ℕ} [Fact p.Prime]

variable (p) in
structure as_B_atEveryPrime : Prop where
  grp : CurveGroupExists p
  pow : Pow_Cut p
  vals : CuspCharacterValues p
  free : FreenessStatement p
  cup : CupProductNondegenerate p
  mark : MarkingTheorem p
  cap : Cap_Cut p
  vz : CuspValuesPadicIntStatement p
  lay : Lay_Cut
  sec : Sec_Cut p
  rho : Rho_Cut p
  mk' : Mk_Cut p
  inn : Inn_Cut
  quo : 2 ≤ p → Quo_Cut p
  w01 : WeightsZeroOrOneAtEveryPrime p

end

end AbsoluteGrothendieck.CurveSurfaceGroup
