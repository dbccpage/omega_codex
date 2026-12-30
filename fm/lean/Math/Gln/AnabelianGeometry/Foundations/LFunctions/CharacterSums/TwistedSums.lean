import Mathlib
import Gln.AnabelianGeometry.Foundations.FinitenessOfRationalPoints.MainTheorem.FunctionFieldStatement
import Gln.AnabelianGeometry.Foundations.Statements.MarkedCurves.WeilSchmidt
import Gln.AnabelianGeometry.Foundations.LFunctions.CharacterSums.BoundStatement

noncomputable section

namespace PadicSections
namespace G
namespace PuncturedLineFrobeniusOrbits

def IsTwistedSumData (F' K' : Type) [Field F'] [Fintype F'] [Field K'] [Algebra F' K']
    (Si : Finset (B.HPlace F' K')) (y : K') (j : ℕ) (Z : Finset (B.HPlace F' K'))
    (nv : B.HPlace F' K' → F'ˣ) : Prop :=
  (∀ V : B.HPlace F' K', V ∈ Z ↔ V ∉ Si ∧ 0 < V.deg ∧ V.deg ∣ j) ∧
  ∀ V ∈ Z, V.1.valuation
    (y ^ ((Fintype.card F' ^ V.deg - 1) / (Fintype.card F' - 1)) - algebraMap F' K' (nv V : F')) < 1

def twistedPlaceSum {F' K' : Type} [Field F'] [Field K'] [Algebra F' K'] (Z : Finset (B.HPlace F' K'))
    (nv : B.HPlace F' K' → F'ˣ) (ch : F'ˣ →* ℂˣ) (j : ℕ) : ℂ :=
  ∑ V ∈ Z, (V.deg : ℂ) * ((ch (nv V) : ℂˣ) : ℂ) ^ (j / V.deg)

def HeckeLFunctionPolynomial : Prop :=
  ∀ (F' K' : Type) [Field F'] [Fintype F'] [Field K'] [Algebra F' K'] (g₀ : ℤ)
    (Si : Finset (B.HPlace F' K')) (Xs : Finset (B.HPlace F' K')) (y : K')
    (yv : B.HPlace F' K' → F'ˣ) (ch : F'ˣ →* ℂˣ),
    B.IsFunField F' K' → B.IsGenus F' K' g₀ → y ≠ 0 →
    (∀ V : B.HPlace F' K', V ∉ Si → V.1.valuation y = 1) →
    (∀ V : B.HPlace F' K', V ∈ Xs ↔ V.deg = 1 ∧ V ∉ Si) →
    (∀ V ∈ Xs, V.1.valuation (y - algebraMap F' K' (yv V : F')) < 1) →
    ¬ (∀ V ∈ Xs, ∀ W ∈ Xs, ch (yv V) = ch (yv W)) →
    ∃ zs : Multiset ℂ, (Multiset.card zs : ℝ) ≤ 2 * (g₀ : ℝ) - 2 + ∑ V ∈ Si, (V.deg : ℝ) ∧
      ∀ j : ℕ, 1 ≤ j → ∀ (Z : Finset (B.HPlace F' K')) (nv : B.HPlace F' K' → F'ˣ),
        IsTwistedSumData F' K' Si y j Z nv → twistedPlaceSum Z nv ch j = -(zs.map (· ^ j)).sum

def KummerTwistedCounts : Prop :=
  HR.WeilSchmidtFrobenius →
  ∀ (F' K' : Type) [Field F'] [Fintype F'] [Field K'] [Algebra F' K'] (g₀ : ℤ)
    (Si : Finset (B.HPlace F' K')) (Xs : Finset (B.HPlace F' K')) (y : K')
    (yv : B.HPlace F' K' → F'ˣ) (ch : F'ˣ →* ℂˣ),
    B.IsFunField F' K' → B.IsGenus F' K' g₀ → y ≠ 0 →
    (∀ V : B.HPlace F' K', V ∉ Si → V.1.valuation y = 1) →
    (∀ V : B.HPlace F' K', V ∈ Xs ↔ V.deg = 1 ∧ V ∉ Si) →
    (∀ V ∈ Xs, V.1.valuation (y - algebraMap F' K' (yv V : F')) < 1) →
    ¬ (∀ V ∈ Xs, ∀ W ∈ Xs, ch (yv V) = ch (yv W)) →
    ∃ a : ℕ, 1 ≤ a ∧ ∃ C : ℝ, ∀ j : ℕ, 1 ≤ j →
      ∀ (Z : Finset (B.HPlace F' K')) (nv : B.HPlace F' K' → F'ˣ),
        IsTwistedSumData F' K' Si y (a * j) Z nv →
        ‖twistedPlaceSum Z nv ch (a * j)‖ ≤ C * Real.sqrt (Fintype.card F') ^ (a * j)

def ExistsTwistedSumData : Prop :=
  ∀ (F' K' : Type) [Field F'] [Fintype F'] [Field K'] [Algebra F' K']
    (Si : Finset (B.HPlace F' K')) (y : K'),
    B.IsFunField F' K' → y ≠ 0 → (∀ V : B.HPlace F' K', V ∉ Si → V.1.valuation y = 1) →
    ∀ j : ℕ, 1 ≤ j → ∃ (Z : Finset (B.HPlace F' K')) (nv : B.HPlace F' K' → F'ˣ),
      IsTwistedSumData F' K' Si y j Z nv

end PuncturedLineFrobeniusOrbits
end G
end PadicSections
