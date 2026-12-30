import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.Curves.HyperellipticReduction.Statements

noncomputable section

open Polynomial

namespace PadicSections
namespace K

universe u

def S1DivJ : Prop := ∀ (K F : Type u) [Field K] [IsAlgClosed K] [CharZero K] [Field F]
  [Algebra K F] (f : K[X]) (g : ℕ) (_C : KCurve K F f), KSmooth f g → ∀ n : ℕ, 1 ≤ n →
  (PadicSections.B.Pic0Tors K F n : Set (PadicSections.B.PicardZero K F)).Finite

def ChevalleyExtensionOfPlaces : Prop := ∀ (K L : Type u) [Field K] [IsAlgClosed K] [Field L] [Algebra K L]
  (A : Subalgebra K L) (φ : A →ₐ[K] K), ∃ O : ValuationSubring L,
    (∀ a : A, (a : L) ∈ O ∧ O.valuation ((a : L) - algebraMap K L (φ a)) < 1) ∧
    ∀ z ∈ O, ∃ c : K, O.valuation (z - algebraMap K L c) < 1

def KummerGenericPointsSpecialize : Prop := ∀ (K L : Type u) [Field K] [IsAlgClosed K] [Field L] [Algebra K L]
  (g : ℕ) (F : Fin g → K[X]) (c d : Fin g → L), (2 : K) ≠ 0 →
  (∀ i, Squarefree (F i) ∧ 1 ≤ (F i).natDegree) → AlgebraicIndependent K c →
  (∀ i, d i ^ 2 = aeval (c i) (F i)) → ∀ α β : Fin g → K, (∀ i, β i ^ 2 = (F i).eval (α i)) →
  ∃ φ : Algebra.adjoin K (Set.range c ∪ Set.range d) →ₐ[K] K, ∀ i,
    φ ⟨c i, Algebra.subset_adjoin (Or.inl ⟨i, rfl⟩)⟩ = α i ∧
    φ ⟨d i, Algebra.subset_adjoin (Or.inr ⟨i, rfl⟩)⟩ = β i

def S1DivAut : Prop := ∀ (L : Type u) [Field L] [IsAlgClosed L] [CharZero L] (E : Subfield L)
  (z : L), ¬ IsAlgebraic E z →
  Set.Infinite {w : L | ∃ σ : L ≃+* L, (∀ e ∈ E, σ e = e) ∧ σ z = w}

def S1DivMk : Prop := ∀ (K : Type u) [Field K] (f : K[X]) (g : ℕ), KSmooth f g →
  ∃ (F : Type u) (_ : Field F) (_ : Algebra K F) (C : KCurve K F f),
    ∀ σ : K ≃+* K, f.map (σ : K →+* K) = f → ∃ s : F ≃+* F, C.Lifts σ s

end K
end PadicSections

end
