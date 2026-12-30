import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.AffineAction.PlaneShiftStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.AffineAction.SaturatedLogarithmStatements

noncomputable section
namespace ProPGrothendieck.SO.A
open ProPGrothendieck.VirtuallySolubleAction ProPGrothendieck.IR ProPGrothendieck.SO.P
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open ProPGrothendieck.MarkedSurfaceGroups (IsOpenCharacteristicSubgroup)
open ProPGrothendieck.HyperbolicCurves (lg)
open ProPGrothendieck.SO.F (HasGeneralizedWeight)
def ExactWeightModInner : Prop := ForallAutomorphismPairWithLogs fun p _ Y t s L _ => ∃ G, (∀ T, VirtuallySolubleAction.ForAllFrattiniTrivialCompactGroups T → T p Y.Q G) ∧ In Y ≤ G ∧ s ∈ G ∧ t ∈ G ∧ ∀ U, IsOpenCharacteristicSubgroup U → ∀ (n : ℕ) c γ α, IsOneWeightModulo (U.map MulAut.conj) (.single s 1) (.single (t ^ n * MulAut.conj c) γ) α (α + L) 1
def RationalWeightPlane : Prop := ForallAutomorphismPairWithLogs fun p _ Y t s L _ => ∀ U, IsOpenCharacteristicSubgroup U → ∀ (l : Y.Q → ℂ_[p]) (α : ℚ), IsZeroExtendedHom U l → lg t (lg t l) = 0 → HasGeneralizedWeight s (α * L) (lg t l) → (∀ y, IsRootDifference (.zpowers t) U y → lg t l y = 0) → lg t l ≠ 0 →
  ∃ x a, (∀ y, x y ∈ (zC p).range) ∧ (∀ y, IsRootDifference (.zpowers t) U y → x y = 0) ∧ IsWeightPlane (p := p) (.single s 1) (.single t 1) (α * L) (α * L + L) U x a
def OneRootOnEachCoset : Prop := ForallAutomorphismPairWithLogs fun p _ Y t _ _ _ => ∀ U, IsOpenCharacteristicSubgroup U → ∀ x : Y.Q → ℂ_[p], IsZeroExtendedHom U x → x ≠ 0 → lg t x = 0 → (∀ y, IsRootDifference (.zpowers t) U y → x y = 0) → ∀ ψ ∈ FiniteOrderCharacters₂ p U, ∃ n ≠ 0, ∃ c ∈ U, (∃ N, IsUnipotentLogarithm U (t ^ (n : ℕ)) N) ∧ IsUnipotentOnCoset x ψ (t ^ n * MulAut.conj c)
def OfK : Prop := (AffineActionFrame → ExactWeightModInner → RationalWeightPlane) ∧ (AffineActionFrame → RootsMapOntoRoots → OneRootOnEachCoset) ∧ (AffineActionFrame → ExactWeightModInner → RationalWeightPlane → OneRootOnEachCoset → NoOneRootShiftedPlane → NoPositiveBottomWithOneRoot)
end ProPGrothendieck.SO.A
