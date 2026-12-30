import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part20.Part03.StatementPart01
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyThree.Main
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyTwo.Main
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part24.Main

namespace ProPGrothendieck.MotivicMarkedExtensions.CurveAtEachPlace.Z
open ProPGrothendieck.CuspidalExtension
open ProPGrothendieck.MeasureValuedCocycles (Pf cy)
open AbsoluteGrothendieck.L0 (Qb)
section
variable {p : ℕ} [Fact p.Prime] {g n : ℕ} {K Ω P E : Type} [Field K] [Field Ω] [Algebra K Ω] [Group P] [TopologicalSpace P] [Group E] [TopologicalSpace E] (X : Mx (cy p K Ω) g n P E) (ι : Ω →+* Qb p)
def ForallCurveCriterionData (R : Prop → Prop) : Prop := ∀ (F : Type) [Field F] [Algebra (Qb p) F] [IsAlgClosed F] (M : IntermediateField (Qb p) F) C (h : Ge M →* P), SurfaceActionLimitTower.IsHyperbolicCurveProGroup p {p} (CuspGroups₄ X.S) M C h → CurveTowers.Lo ι h X.j.toMonoidHom X.π.toMonoidHom → R (CurveTowers.W.IsOrdinaryCanonicalOnCusp h)
end
def CurveOverClosure : Prop := A0 fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ X => ∀ ι, IsLocalCurveAction X ι (CuspGroups₄ X.S) id → ¬ ForallCurveCriterionData X ι fun _ => False
def MarkedMotivesCurveAtPlaces : Prop := ForallMarkedExtensions fun p _ g _ _ _ _ _ _ _ _ _ _ _ _ _ X => 2 ≤ g → LocalExtensionCondition X → ∀ ι, (¬ ForallCurveCriterionData X ι fun _ => False) ∧ ForallCurveCriterionData X ι (· → SurfaceActionLimitTower.IsHyperbolicCurveArithmeticGroup p {p} (CuspGroups₄ X.S) X.j.toMonoidHom X.π.toMonoidHom)
def ForallCurveClauses (T : (_ _ _ : Prop) → ((Prop → Prop) → Prop) → Prop) : Prop := SO.ForallSurfaceGroups fun p _ Y => ∀ (K Ω E : Type) [Field K] [NumberField K] [Field Ω] [Algebra K Ω] [IsAlgClosure K Ω] [Group E] [TopologicalSpace E] [Pf E] (X : Mx (cy p K Ω) Y.g 0 Y.Q E) ι,
  T (LocalExtensionCondition X) (¬ ForallCurveCriterionData X ι fun _ => False) (SurfaceActionLimitTower.IsCompleteCurveGroup₂ p X.π.toMonoidHom) fun R => ∀ (W : BranchedGaloisCover (Qb p) Y.Q) N, W.IsFreeOnPlacesWithGenus Y.g → CurveTowers.M.IsNormalFormOfCurve W N → CurveTowers.M.Lc W N ι X.j.toMonoidHom X.π.toMonoidHom → R (∃ (v : AbsoluteValue W.KK ℝ) (D : _) (x : _), IsNonarchimedean v ∧
    (∀ c : Qb p, v (algebraMap _ _ c) = ‖c‖) ∧ x ∈ fx (Qb p) W.af ⊤ ∧ D x = 1 ∧ (CurveTowers.G.IsTowerFrame W v D x ⊤ ∧ CurveTowers.V.HasFormAtWeierstrassPoint W v D x N ∨ CurveTowers.X.HasLogFormOfOrderOnDisc W v D N x (2 * Y.g - 2)))
def TowerAtEachPlace : Prop := ForallCurveClauses fun _ c _ t => c → ¬ t fun _ => False
def ClosedMotivesTowerGiveCurve : Prop := ForallCurveClauses fun l _ g t => l → (¬ t fun _ => False) ∧ t (· → g)
end ProPGrothendieck.MotivicMarkedExtensions.CurveAtEachPlace.Z
