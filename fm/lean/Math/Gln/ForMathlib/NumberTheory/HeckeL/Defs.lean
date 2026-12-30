import Mathlib.NumberTheory.LSeries.Basic
import Mathlib.Analysis.Calculus.DSlope
import Gln.ForMathlib.BasicLemmas
import Gln.ForMathlib.NumberTheory.HeckeCharacters.Defs

open scoped NumberField

noncomputable section

namespace Science.HeckeL

open Science.HeckeCharacters

variable {K : Type*} [Field K] [NumberField K]

def idealCoeff (f : Ideal (𝓞 K) → ℂ) (n : ℕ) : ℂ :=
  ∑ᶠ a ∈ {a : Ideal (𝓞 K) | Ideal.absNorm a = n}, f a

open scoped Classical in
def principal (q : Ideal (𝓞 K)) : Ideal (𝓞 K) →*₀ ℂ where
  toFun a := if a ≠ ⊥ ∧ IsCoprime a q then 1 else 0
  map_zero' := by simp
  map_one' := ite_eq_left ⟨one_ne_zero, isCoprime_one_left⟩
  map_mul' a b := by
    have : (a * b ≠ ⊥ ∧ IsCoprime (a * b) q) ↔ (a ≠ ⊥ ∧ IsCoprime a q) ∧ (b ≠ ⊥ ∧ IsCoprime b q) := by
      rw [Ne, Ideal.mul_eq_bot, IsCoprime.mul_left_iff]; tauto
    rw [if_congr this rfl rfl, ite_and]
    split_ifs <;> ring

def rayPrincipals (q : Ideal (𝓞 K)) : Set (Ideal (𝓞 K)) :=
  {c | ∃ γ : 𝓞 K, γ ≠ 0 ∧ γ - 1 ∈ q ∧ IsTotallyPositive (γ : K) ∧ c = Ideal.span {γ}}

def RayEquiv (q a b : Ideal (𝓞 K)) : Prop :=
  ∃ c ∈ rayPrincipals q, ∃ d ∈ rayPrincipals q, a * c = b * d

def heckeE (χ : Ideal (𝓞 K) →*₀ ℂ) : ℂ → ℂ :=
  Classical.epsilon fun E : ℂ → ℂ => DifferentiableOn ℂ E {s | 0 < s.re} ∧
    ∀ s : ℂ, 1 < s.re → E s = (s - 1) * LSeries (idealCoeff χ) s

def heckeL (χ : Ideal (𝓞 K) →*₀ ℂ) (s : ℂ) : ℂ :=
  dslope (heckeE χ) 1 s + heckeE χ 1 / (s - 1)

end Science.HeckeL
