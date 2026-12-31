import Gln.ArtinConjecture.GaloisFields.Statements.DeRhamDuality.CupProductOnCone
set_option autoImplicit false
open NumberField Matrix MeasureTheory ArtinGalois.Z ArtinGalois.CupProductOnCone
open scoped Classical
noncomputable section
namespace ArtinGalois.PointwiseConeHomotopy
def PointwiseHomotopyOperator : Prop := ∀ (K : Type) [Field K] [NumberField K] (N : ℕ) (X₀ : Setup K N), ∃ ε : ℤˣ,
  ∀ (X : Setup K N) (hm : X.q + X.q' + 1 = Fintype.card X.ι), Fix X X₀ →
    ∀ (η : X.ValuedDifferentialForm X.q), X.Closed0 false η → ∀ β : X.ValuedDifferentialForm X.q', X.Closed0 true β →
    ∃ T : FiniteAdelicGeneralLinear₂ K N → (Fin (Fintype.card X.ι - 1) → X.H) → ℂ,
      (∀ (g : GL (Fin N) K) a, ∀ u ∈ X.U, ∀ y, (∀ i, y i ∈ X.cone) →
        T (iK K N g * a * u) (fun i => X.act g (y i)) = T a y) ∧
      (∀ a y, (∀ i, y i ∈ X.cone) → (∀ x ∈ convexHull ℝ (Set.range y), η x a = 0) → T a y = 0) ∧
      (Fintype.card X.ι - 1 = 0 → ∀ a a' y, T a y = T a' y) ∧
      ∀ (e : Fintype.card X.ι = Fintype.card X.ι - 1 + 1) (a : FiniteAdelicGeneralLinear₂ K N) (σ : Fin (Fintype.card X.ι) → X.Z),
        (∀ i, (σ i).1 ∈ X.cone) →
        sint X hm β η a σ = ((ε : ℤ) : ℂ) * capTerm X hm β η a σ +
          ∑ k : Fin (Fintype.card X.ι - 1 + 1), (-1 : ℂ) ^ k.val * T a (fun i => (σ (e ▸ k.succAbove i)).1)

def AlexanderWhitneyHomotopyOfPointwise : Prop := PointwiseHomotopyOperator → AlexanderWhitneyHomotopy
end ArtinGalois.PointwiseConeHomotopy
