import Gln.ArtinConjecture.GaloisFields.Statements.DeRhamDuality.DeRhamOnLists
import Gln.ArtinConjecture.GaloisFields.Statements.DeRhamDuality.PoincareDuality
set_option autoImplicit false
open NumberField Matrix MeasureTheory
open scoped Classical ContDiff
noncomputable section
namespace ArtinGalois.CyclePoincareDualitySplit
open ArtinGalois.Z ArtinSoluble
def FinDimQ : Prop := ∀ (K : IntermediateField ℚ Qb) [NumberField K] [IsTotallyComplex K] (N : ℕ) (X : Setup K N),
  X.Std → ∃ (m : ℕ) (b : Fin m → X.ValuedDifferentialForm X.q), (∀ i, X.Closed0 false (b i)) ∧
    ∀ β, X.Closed0 false β → ∃ c : Fin m → ℂ, ArtinGalois.StraightSimplexDeRham.AreCohomologousForms X false β (∑ i, c i • b i)

def Nondeg : Prop := ∀ (K : IntermediateField ℚ Qb) [NumberField K] [IsTotallyComplex K] (N : ℕ) (X : Setup K N),
  X.Std → ∀ D : Set X.Z, X.IsStrictFundamentalDomain D → ∀ β : X.ValuedDifferentialForm X.q, X.Closed0 false β →
    (∀ η' : X.ValuedDifferentialForm X.q', X.Closed true η' → X.pair D η' β = 0) → ArtinGalois.StraightSimplexDeRham.AreCohomologousForms X false β 0


def PairStokes : Prop := ∀ (K : IntermediateField ℚ Qb) [NumberField K] [IsTotallyComplex K] (N : ℕ) (X : Setup K N),
  X.Std → ∀ D : Set X.Z, X.IsStrictFundamentalDomain D → ∀ (η' : X.ValuedDifferentialForm X.q') (β₁ β₂ : X.ValuedDifferentialForm X.q), X.Closed true η' →
    X.Closed0 false β₁ → X.Closed0 false β₂ → ArtinGalois.StraightSimplexDeRham.AreCohomologousForms X false β₁ β₂ → X.pair D η' β₁ = X.pair D η' β₂
def PairInt : Prop := ∀ (K : IntermediateField ℚ Qb) [NumberField K] [IsTotallyComplex K] (N : ℕ) (X : Setup K N)
  (D : Set X.Z), X.IsStrictFundamentalDomain D → ∀ (η' : X.ValuedDifferentialForm X.q') (β : X.ValuedDifferentialForm X.q), X.Closed true η' → X.Closed0 false β →
    IntegrableOn (fun z => X.top z.1 (η' z.1 z.2.out) (β z.1 z.2.out)) (X.slab D) X.μ
def CyclePoincareDualOfPairing : Prop := FinDimQ → Nondeg → PairInt → PairStokes → ArtinGalois.PoincareDualCycles.CyclePoincareDuality
end ArtinGalois.CyclePoincareDualitySplit
