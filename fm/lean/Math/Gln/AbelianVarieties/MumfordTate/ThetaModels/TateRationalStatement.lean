import Gln.AbelianVarieties.MumfordTate.ThetaModels.Foundations.AbelianVariety.AlgebraicHomomorphisms
import Gln.AbelianVarieties.MumfordTate.TateForms.AbelianVarieties.ThetaSystems.Defs

open Abc.AbelianVariety Abc.AbelianVariety.Torus Abc.Galois AlgebraicGeometry

namespace MumfordTateTateForms

def TateRational : Prop :=
  ∀ (K : IntermediateField ℚ (AlgebraicClosure ℚ)) [NumberField K]
    (e : AlgebraicClosure ℚ →+* ℂ) (A : Variety K) (g : ℕ), varietyDimension A = g →
    (∃ (U : A.X.left.Opens) (t : Fin g → Γ(A.X.left, U)) (u : (Fin g → ℂ) →+ ComplexPoints A e),
      IsExponential t u) ∧
    ∀ (U : A.X.left.Opens) (t : Fin g → Γ(A.X.left, U)) (u : (Fin g → ℂ) →+ ComplexPoints A e),
      IsExponential t u →
      Nonempty (Module.Basis (Fin (g + g)) ℤ u.ker) ∧
      ∀ b : Module.Basis (Fin (g + g)) ℤ u.ker,
        (∀ (l : ℕ) [Fact l.Prime] (σ : ℂ ≃+* ℂ) (h : ∀ z ∈ K, σ (e z) = e z),
          ∃! R, IsTateMatrix u (fun i => (b i : Fin g → ℂ)) l (conjugation A h) R) ∧
        ∀ k : ℕ, ∃ W : Submodule ℚ ((Fin (2 * k) → Fin (g + g)) → ℚ), ∀ (l : ℕ) [Fact l.Prime],
          (padicSpan W l : Set _) = TateForms u (fun i => (b i : Fin g → ℂ))
            (G := fun σ => ∀ z ∈ K, σ (e z) = e z) (fun _ h => conjugation A h) l k

end MumfordTateTateForms
