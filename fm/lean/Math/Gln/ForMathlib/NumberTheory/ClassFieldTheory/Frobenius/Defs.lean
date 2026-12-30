import Gln.ForMathlib.NumberTheory.ClassFieldTheory.IdealGroup
import Gln.ForMathlib.NumberTheory.NumberField.PrimesAbove

noncomputable section
namespace ClassFieldTheory
open NumberField Filter AlgebraicNumberTheory
open scoped Classical IsMulCommutative

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]

def IsFrobeniusAbove (v : NonzeroPrime K) (σ : Gal(L/K)) : Prop :=
  ∃ w : NonzeroPrime L, w.under (𝓞 K) = v ∧ IsArithFrobAt (𝓞 K) σ w.asIdeal

variable (L) in
def frobeniusElement (v : NonzeroPrime K) : Gal(L/K) := if h : ∃ σ : Gal(L/K), IsFrobeniusAbove v σ then h.choose else 1

variable (L) in
def artinMap [IsAbelianGalois K L] : IdealGroup K →* Gal(L/K) := idealLift (frobeniusElement L)

def MatchesCofinitely (ψ : Gal(L/K) →* ℂˣ) (χ : NonzeroPrime K → ℂˣ) : Prop :=
  ∀ᶠ v : NonzeroPrime K in cofinite, ∀ σ : Gal(L/K), IsFrobeniusAbove v σ → ψ σ = χ v

def IsGaloisCofinitely {K : Type} [Field K] [NumberField K] (χ : NonzeroPrime K → ℂˣ) : Prop :=
  ∃ (L : Type) (_ : Field L) (_ : NumberField L) (_ : Algebra K L) (_ : IsGalois K L)
    (ψ : Gal(L/K) →* ℂˣ), MatchesCofinitely ψ χ

end ClassFieldTheory
