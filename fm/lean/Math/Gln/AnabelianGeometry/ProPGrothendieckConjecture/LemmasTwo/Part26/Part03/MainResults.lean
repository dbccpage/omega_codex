import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Statement
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MeasureValuedCocycles.Statements.ProfiniteGroups

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.T1
open ProPGrothendieck.CurveTowers
open AbsoluteGrothendieck.L0 (Qb)
section
variable {K κ P E : Type} [Field K] [Field κ] [Algebra K κ] [Group P] [TopologicalSpace P] [Group E] [TopologicalSpace E] (j : P →* E) (π : E →* (κ ≃ₐ[K] κ))
def GoodReductionMotivicAtP (g p : ℕ) : Prop := ∃ (_ : Fact p.Prime) (Ω : Type) (_ : Field Ω) (_ : Algebra (Qb p) Ω) (_ : IsAlgClosed Ω) (M : IntermediateField (Qb p) Ω) (h : Ge M →* P) (ι : κ →+* Qb p),
  IsFunctionFieldOfGenus (Qb p) M g ∧ SurfaceActionLimitTower.IsHyperbolicCurveProGroup p Set.univ {{1}} M ∅ h ∧ Lo ι h j π ∧ (∃ v, HasGoodReductionAt₂ M v) ∧ IsMotivicExtension p j π
def IsGaloisExtensionByGroup : Prop := Continuous j ∧ Function.Injective j ∧ Continuous π ∧ Function.Surjective π ∧ π.ker = j.range
end
def ForallGaloisGroupExtensions (R : ∀ (K κ P E : Type) [Field K] [Field κ] [Algebra K κ] [Group P] [TopologicalSpace P] [Group E] [TopologicalSpace E], (P →* E) → (E →* (κ ≃ₐ[K] κ)) → Prop) : Prop :=
  ∀ (K κ P E : Type) [Field K] [Field κ] [Algebra K κ] [IsAlgClosure K κ] [Group P] [TopologicalSpace P] [MeasureValuedCocycles.Pf P] [Group E] [TopologicalSpace E] [MeasureValuedCocycles.Pf E] j π, IsGaloisExtensionByGroup j π → R K κ P E j π
def C1 : Prop := ForallGaloisGroupExtensions fun _ _ _ _ _ _ _ _ _ _ _ j π => ∀ g, {p | GoodReductionMotivicAtP j π g p}.Infinite → ∃ p, p.Prime ∧ SurfaceActionLimitTower.IsHyperbolicCurveArithmeticGroup p Set.univ {{1}} j π
def C0 : Prop := ∀ g ≥ 2, ¬ ForallGaloisGroupExtensions fun K _ _ _ _ _ _ _ _ _ _ j π => NumberField K → {p | GoodReductionMotivicAtP j π g p}.Finite
end ProPGrothendieck.MotivicMarkedExtensions.T1
