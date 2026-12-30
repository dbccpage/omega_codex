import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.NormalisedGroupStatements
import Gln.AnabelianGeometry.AtEveryPrime.ProPGrothendieckConjecture.SurfaceGroupActions.Statements.SurfaceGroup
import Gln.AnabelianGeometry.AtEveryPrime.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.SenTheory.TameDefs


noncomputable section

namespace ProPGrothendieck.IR
open AbsoluteGrothendieck AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions Filter Topology Matrix
open ProPGrothendieck.SurfaceGroupOuterActions (FrAtEveryPrime Fam bc IsNaturalTensorDerivation IsNilpotentPartAtEveryPrime IsInducedOperatorAtEveryPrime IsInertiaSectionWithSenOperatorsAtEveryPrime PowerTraceConditionOutsideAtEveryPrime HasIntegralEigenvalues₂AtEveryPrime IsMultiplicationOnMetabelianJetsAtEveryPrime IsPolynomialInHomsOnAtEveryPrime ActionLogarithmAtEveryPrime)
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom IsOpenActionStableSubgroupAtEveryPrime IsDifferenceNilpotentLayerAtEveryPrime)
open ProPGrothendieck.MarkedSurfaceGroups (IsOpenCharacteristicSubgroup)

def AbelianTowerOverLayerAtEveryPrime : Prop := SurfaceGroupOuterActions.ForAllFrattiniTrivialActionsAtEveryPrime fun p _ X => ∀ O : Subgroup X.Q, IsOpenCharacteristicSubgroup O → ∃ c, ∀ n, ∃ N, (∀ y, y ∈ N ↔ y ∈ O ∧ ∀ f : X.Q → ZMod (p ^ n), IsZeroExtendedHom O f → f y = 0) ∧ IsOpenCharacteristicSubgroup N ∧ IsDifferenceNilpotentLayerAtEveryPrime N (c * p ^ n) ∧
  N.relIndex O = p ^ (n * (O.index * (2 * X.g - 2) + 2))

def UniversalFrameExistsAtEveryPrime : Prop := ∀ (p : ℕ) [Fact p.Prime] (Y : SurfaceActionWeightCriterion.ClosedProPSurfaceGroupAtEveryPrime p), ∃ (X : FrAtEveryPrime p) (φ : X.Q ≃ₜ* Y.Q) (N : OpenSubgroup Y.Q), Function.Injective X.κ ∧ ∀ (k : MulAut Y.Q) (u : ℤ_[p]ˣ), Continuous k → (∀ q, (k q)⁻¹ * q ∈ N) ∨ k ∈ MulAut.conj.range →
  NodalSurfaceGroup.ActsOnSecondHomologyBy p (tp Y.a) (tp Y.b) k u → ∃ e, X.χ e = u ∧ ∀ q, φ (X.κ e q) = k (φ q)

end ProPGrothendieck.IR
