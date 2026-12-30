import Mathlib
import Gln.AnabelianGeometry.Foundations.FinitenessOfRationalPoints.MainTheorem.FunctionFieldStatement

namespace PadicSections
namespace G

def constSet (ka Om : Type) [Finite ka] [Field Om] : Set Om :=
  {x | ∃ n : ℕ, 1 ≤ n ∧ x ^ (Nat.card ka ^ n) = x}

noncomputable def ConstantFieldCompositum₃ (ka K : Type) [Finite ka] [Field K] :
    IntermediateField K (AlgebraicClosure K) :=
  IntermediateField.adjoin K (constSet ka (AlgebraicClosure K))

noncomputable def proL (ka K : Type) [Finite ka] [Field K] (l : ℕ) :
    IntermediateField (ConstantFieldCompositum₃ ka K) (AlgebraicClosure K) :=
  ⨆ E : {E : IntermediateField (ConstantFieldCompositum₃ ka K) (AlgebraicClosure K) //
      FiniteDimensional (ConstantFieldCompositum₃ ka K) E ∧ IsGalois (ConstantFieldCompositum₃ ka K) E ∧
        ∃ a : ℕ, Module.finrank (ConstantFieldCompositum₃ ka K) E = l ^ a}, E.1

noncomputable abbrev M (ka K : Type) [Finite ka] [Field K] (l : ℕ) :
    IntermediateField K (AlgebraicClosure K) :=
  (proL ka K l).restrictScalars K

abbrev Gal (ka K : Type) [Finite ka] [Field K] (l : ℕ) : Type :=
  M ka K l ≃ₐ[K] M ka K l

def ActsAs (ka K : Type) [Finite ka] [Field K] (l : ℕ) (g : Gal ka K l) (j : ℕ) : Prop :=
  ∀ x : M ka K l, (x : AlgebraicClosure K) ∈ constSet ka (AlgebraicClosure K) →
    g x = x ^ (Nat.card ka ^ j)

end G

def ProLAnabelianCharTwo : Prop :=
  ∀ (l : ℕ), l.Prime → l ≠ 2 →
  ∀ (ka₁ ka₂ K₁ K₂ : Type) [Field ka₁] [Finite ka₁] [CharP ka₁ 2] [Field ka₂] [Finite ka₂]
    [CharP ka₂ 2] [Field K₁] [Algebra ka₁ K₁] [Field K₂] [Algebra ka₂ K₂],
    Nat.card ka₁ = Nat.card ka₂ → B.IsFunField ka₁ K₁ → B.IsFunField ka₂ K₂ →
    ∀ al : G.Gal ka₂ K₂ l ≃ₜ* G.Gal ka₁ K₁ l,
      (∀ (g : G.Gal ka₂ K₂ l) (j : ℕ), j ≤ 1 →
        (G.ActsAs ka₂ K₂ l g j ↔ G.ActsAs ka₁ K₁ l (al g) j)) →
      ∃ th : G.M ka₂ K₂ l ≃+* G.M ka₁ K₁ l,
        ∀ (g : G.Gal ka₂ K₂ l) (x : G.M ka₂ K₂ l), al g (th x) = th (g x)

end PadicSections
