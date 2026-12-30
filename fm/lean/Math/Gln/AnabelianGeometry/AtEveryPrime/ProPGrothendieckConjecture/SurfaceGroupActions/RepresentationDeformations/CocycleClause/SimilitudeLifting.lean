import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.CocycleClause.SimilitudeLifting
import Gln.AnabelianGeometry.AtEveryPrime.ProPGrothendieckConjecture.SurfaceGroupActions.Statements.FrattiniTrivialAction


noncomputable section

namespace ProPGrothendieck.SurfaceGroupOuterActions.A
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions Filter Matrix
attribute [local instance 100] LieRing.ofAssociativeRing

def A1AtEveryPrime : Prop := ForAllFrattiniTrivialActionsAtEveryPrime fun p _ X => (∀ δ < 1, ∃ δ' < 1, ∃ C, ∀ e M f, HasGeometricDifferenceBoundAtEveryPrime M δ f → HasGeometricDifferenceBoundAtEveryPrime (C * M) δ' (ActionLogarithmAtEveryPrime e f) ∧ TendstoUniformly
    (fun (k : ℕ) q => ((p : ℂ_[p]) ^ k)⁻¹ * (f (X.κ (e ^ p ^ k) q) - f q)) (ActionLogarithmAtEveryPrime e f) atTop) ∧ ∀ (O : Subgroup X.Q) c, IsOpen (O : Set X.Q) → (∀ f, IsKilledByAugmentationPowerAtEveryPrime O c f → ∃ M, ∃ δ < 1, HasGeometricDifferenceBoundAtEveryPrime M δ f) ∧
  ∀ f e, IsKilledByAugmentationPowerAtEveryPrime O c f → IsKilledByAugmentationPowerAtEveryPrime O c (ActionLogarithmAtEveryPrime e f)

def A2AtEveryPrime : Prop := ForAllFrattiniTrivialActionsAtEveryPrime fun p _ X => ∀ (O : Subgroup X.Q) c, IsOpen (O : Set X.Q) → ∃ (d : ℕ) (ρ : _) (φ : Fin d → _), TransformsByAtEveryPrime ρ φ ∧ LinearIndependent ℚ_[p] φ ∧ (∀ f, IsKilledByAugmentationPowerAtEveryPrime O c f → ∃ x, f = cbAtEveryPrime φ x) ∧
    ((∀ e, ∀ q ∈ O, X.κ e q ∈ O) → ∀ x, IsKilledByAugmentationPowerAtEveryPrime O c (cbAtEveryPrime φ x))

theorem logarithm_bounds_of_parts_atEveryPrime (a : A1AtEveryPrime) (b : A2AtEveryPrime) : LogarithmConvergenceBoundsAtEveryPrime := fun p _ X => ⟨(a p X).1, fun O c h => ⟨((a p X).2 O c h).1, ((a p X).2 O c h).2, b p X O c h⟩⟩

end ProPGrothendieck.SurfaceGroupOuterActions.A
