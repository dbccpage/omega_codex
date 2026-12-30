import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part20.Part03.StatementPart01

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.IrreducibleMotivesCurve
open Filter Topology ProPGrothendieck.CuspidalExtension ProPGrothendieck.MotivicMarkedExtensions.CurveAtEachPlace
open AbsoluteGrothendieck.ProcyclicUniformWeights (Cyc)
def NcU : Prop := Z.A0 fun p _ _ _ _ _ P E _ _ _ _ _ _ _ _ X => SurfaceActionLimitTower.IsHyperbolicCurveArithmeticGroup p {p} (CuspGroups₄ X.S) X.j.toMonoidHom X.π.toMonoidHom → LocalExtensionCondition X → CurveTowers.A.CompletedCyclicLayersMotivic p (CuspGroups₄ X.S) X.j.toMonoidHom X.π.toMonoidHom ∧
  (∀ z : P, (∀ᶠ e : E in 𝓝 1, ∃ q : P, e * X.j z * e⁻¹ ∈ (Cyc (q * z * q⁻¹)).map X.j.toMonoidHom) → z ∈ ⋃₀ CuspGroups₄ X.S) ∧ ∀ ι, G.TripodAuxCondition X ι
end ProPGrothendieck.MotivicMarkedExtensions.IrreducibleMotivesCurve
