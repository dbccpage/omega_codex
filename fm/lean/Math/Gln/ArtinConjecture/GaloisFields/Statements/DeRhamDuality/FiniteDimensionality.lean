import Gln.ArtinConjecture.GaloisFields.Statements.DeRhamDuality.DualCycles
import Gln.ArtinConjecture.GaloisFields.Statements.DeRhamDuality.DeRhamOnLists
set_option autoImplicit false
open NumberField Matrix MeasureTheory
open scoped Classical ContDiff
noncomputable section
namespace ArtinGalois.DeRhamListComparison
open ArtinGalois.Z ArtinGalois.FundamentalChainEigenclass ArtinGalois.StraightSimplexDeRham ArtinSoluble
open ArtinSoluble.Z.K (cob)

section
variable {K : Type} [Field K] [NumberField K] {N : ℕ}

abbrev Coc (X : Setup K N) : Type := List (GL (Fin N) K) → FiniteAdelicGeneralLinear₂ K N → X.δ → ℂ

structure IsInvariantCochain (X : Setup K N) (θ : Coc X) : Prop where
  nil : θ [] = 0
  left : ∀ γ s a, θ (s.map (γ * ·)) (iK K N γ * a) = X.ρ false γ *ᵥ θ s a
  right : ∀ u ∈ X.U, ∀ s a, θ s (a * u) = θ s a
end

def ListFinG : Prop := ∀ (K : IntermediateField ℚ Qb) [NumberField K] [IsTotallyComplex K] (N : ℕ) (X : Setup K N),
  X.Std → ∃ (m : ℕ) (b : Fin m → Coc X), ∀ θ : Coc X, IsInvariantCochain X θ → cob θ = 0 → (∀ s, s.length ≠ X.q + 1 → θ s = 0) →
    ∃ (c : Fin m → ℂ) (β : Coc X), IsInvariantCochain X β ∧ θ = ∑ i, c i • b i + cob β

def DeRhamSurjectiveAllDegrees : Prop := ∀ (K : IntermediateField ℚ Qb) [NumberField K] [IsTotallyComplex K] (N : ℕ) (X : Setup K N),
  X.Std → ∀ θ : Coc X, IsInvariantCochain X θ → cob θ = 0 → (∀ s, s.length ≠ X.q + 1 → θ s = 0) →
    ∃ w : X.ValuedDifferentialForm X.q, X.Closed0 false w ∧ ∃ β : Coc X, IsInvariantCochain X β ∧ θ - dRγ X w = cob β

def DeRhamInjectiveAllDegrees : Prop := ∀ (K : IntermediateField ℚ Qb) [NumberField K] [IsTotallyComplex K] (N : ℕ) (X : Setup K N),
  X.Std → ∀ ζ₁ ζ₂ : X.ValuedDifferentialForm X.q, X.Closed0 false ζ₁ → X.Closed0 false ζ₂ → ∀ β : Coc X, IsInvariantCochain X β →
    dRγ X ζ₁ - dRγ X ζ₂ = cob β → AreCohomologousForms X false ζ₁ ζ₂

section
variable {K : Type} [Field K] [NumberField K] {N : ℕ} {X : Setup K N} {n : ℕ}
def FiniteDimOfDeRhamBijective : Prop := ListFinG → DeRhamSurjectiveAllDegrees → DeRhamInjectiveAllDegrees → ArtinGalois.CyclePoincareDualitySplit.FinDimQ
