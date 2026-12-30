import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part20.Reduction.Part02
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Statements.Part09

namespace ProPGrothendieck.MotivicMarkedExtensions.CurveAtEachPlace.Z
open ProPGrothendieck.CuspidalExtension
open ProPGrothendieck.MeasureValuedCocycles (Pf cy)
def A0 (T : ∀ (p : ℕ) [Fact p.Prime] (g n : ℕ) (K Ω P E : Type) [Field K] [Field Ω] [Algebra K Ω] [Group P] [TopologicalSpace P] [Pf P] [Group E] [TopologicalSpace E], Mx (cy p K Ω) g n P E → Prop) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (g n : ℕ) (K Ω P E : Type) [Field K] [NumberField K] [Field Ω] [Algebra K Ω] [IsAlgClosure K Ω] [Group P] [TopologicalSpace P] [Pf P] [Group E] [TopologicalSpace E] [Pf E]
    (X : Mx (cy p K Ω) g n P E), p ≠ 2 → 3 ≤ 2 * g + n → T p g n K Ω P E X
def MotivesGiveCurveAllTypes : Prop := A0 fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ X => LocalExtensionCondition X → ∀ ι, IsLocalCurveAction X ι (CuspGroups₄ X.S) id
def FirstCurveCriterionStatement : Prop := A0 fun p _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ X => SurfaceActionLimitTower.IsHyperbolicCurveArithmeticGroup p {p} (CuspGroups₄ X.S) X.j.toMonoidHom X.π.toMonoidHom → LocalExtensionCondition X
def GenusTwoMembersExist : Prop := ∀ q : ℕ, q.Prime → q ≠ 2 → (¬ A0 fun p _ _ n _ _ _ _ _ _ _ _ _ _ _ _ X => p = q → n = 0 → ¬ LocalExtensionCondition X) ∧ ¬ A0 fun p _ g n _ _ _ _ _ _ _ _ _ _ _ _ X => p = q → 2 ≤ g → n ≠ 0 → ¬ LocalExtensionCondition X
section
open Multiplicative Filter Topology Function AbsoluteGrothendieck AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.SurfaceActionLimitTower.M Matrix
open ProPGrothendieck.MeasureValuedCocycles (Pf)
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open ProPGrothendieck.SurfaceGroupOuterActions.K (HasWeightsZeroOneAlong)
open AbsoluteGrothendieck.ProcyclicUniformWeights (Cyc)
open AbsoluteGrothendieck.MarkedGraphOfGroups (CuspidalGraphOfGroups)
open Subgroup (centralizer)
open ProPGrothendieck.MotivicMarkedExtensions.W
def SecondCurveCriterionStatement : Prop := A0 fun p _ _ _ _ _ P E _ _ _ _ _ _ _ _ X => LocalExtensionCondition X → ∀ ι (N : Subgroup (E × padicAbsGaloisGroup p)) (κ : N →* MulAut P), ↑N = PairsOverPlace (p := p) X.π.toMonoidHom ι → (∀ z d, X.j (κ z d) = z.1.1 * X.j d * z.1.1⁻¹) →
  ∀ O : OpenSubgroup P, HasWeightsZeroOneKilling κ ((MonoidHom.snd _ _).comp N.subtype) O.toSubgroup (⋃₀ CuspGroups₄ X.S)
end
end ProPGrothendieck.MotivicMarkedExtensions.CurveAtEachPlace.Z
