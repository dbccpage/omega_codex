import Gln.Functoriality.SmallRank.Statements.SymplecticTransfer.ReducedHypotheses
open NumberField IsDedekindDomain Matrix MeasureTheory Filter
noncomputable section
namespace WhittakerFunctionals
open SymplecticTransfer AdelicSymplecticBasics
variable {F : Type} [Field F] [NumberField F] {n : ℕ} {v : Pl F}
def IsWhittakerFunctionalSqInt {ι : Type} [Fintype ι] [DecidableEq ι] [LinearOrder ι] (ψ : AddChar (Fv F v) Circle)
    (δ : SqInt v ι) (lam : δ.V →ₗ[ℂ] ℂ) : Prop := ∀ u : GL ι (Fv F v),
  (∀ a b, b ≤ a → u.val a b = (1 : Matrix ι ι (Fv F v)) a b) →
  ∀ x, lam (δ.π u x) = (ψ (supA u.val) : ℂ) * lam x
def GenericWithUniqueness (𝔣 : Fam n v) (ψ : AddChar (Fv F v) Circle) : Prop := ∀ i, ∃ lam : (𝔣.δ i).V →ₗ[ℂ] ℂ,
  lam ≠ 0 ∧ IsWhittakerFunctionalSqInt ψ (𝔣.δ i) lam ∧ ∀ lam', IsWhittakerFunctionalSqInt ψ (𝔣.δ i) lam' → ∃ c : ℂ, lam' = c • lam
def WhittakerFunctionalOfInduced : Prop := ∀ (F : Type) [Field F] [NumberField F] (n : ℕ) (v : Pl F)
  (ψ : AddChar (Fv F v) Circle) (𝔣 : Fam n v), Continuous ψ → ψ ≠ 1 → LeviBruhatDecomposition v n → GenericWithUniqueness 𝔣 ψ → InJac 𝔣 ψ
end WhittakerFunctionals
