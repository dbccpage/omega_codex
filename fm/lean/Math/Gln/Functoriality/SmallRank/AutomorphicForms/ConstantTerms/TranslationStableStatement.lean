import Gln.Functoriality.SmallRank.AutomorphicForms.ConstantTerms.HeckeActionStatement

namespace CellEstimates.MirabolicSeriesAndConstantTerms

def TranslationStableSpanSeveralVariables : Prop :=
  ∀ (r : ℕ) (α β : Fin r → ℝ) (Q Q' : Fin r → Polynomial ℂ), (∀ i, Irrational (α i / β i)) →
    (∀ i, (Q i).eval 0 ≠ 0) → (∀ i, (Q' i).eval 0 ≠ 0) →
    ∃ E : Submodule ℂ ((Fin r → ℝ) → ℂ), FiniteDimensional ℂ E ∧ (∀ e ∈ E, Differentiable ℝ e) ∧
      (∀ e ∈ E, ∀ t, (fun z => e (z + t)) ∈ E) ∧
      ∀ (B : Type) [NormedAddCommGroup B] [NormedSpace ℂ B] [CompleteSpace B] (H : (Fin r → ℝ) → B),
        Continuous H → (∀ i, Kills (Q i) i (α i) H) → (∀ i, Kills (Q' i) i (β i) H) → InTensor E H

noncomputable def coordinatePartialDeriv₂ {r : ℕ} {B : Type} [NormedAddCommGroup B] [NormedSpace ℂ B] (i : Fin r)
    (H : (Fin r → ℝ) → B) : (Fin r → ℝ) → B := fun z => fderiv ℝ H z (Pi.single i 1)

noncomputable def constCoeffDiffOperator {r : ℕ} {B : Type} [NormedAddCommGroup B] [NormedSpace ℂ B] :
    List (Fin r × ℂ) → ((Fin r → ℝ) → B) → (Fin r → ℝ) → B
  | [], H => H
  | p :: l, H => constCoeffDiffOperator l (coordinatePartialDeriv₂ p.1 H - p.2 • H)

def DiffOp : Prop :=
  ∀ (r : ℕ) (B I : Type) [NormedAddCommGroup B] [NormedSpace ℂ B]
    (E : Submodule ℂ ((Fin r → ℝ) → ℂ)) [FiniteDimensional ℂ E], (∀ e ∈ E, Differentiable ℝ e) →
    (∀ e ∈ E, ∀ t, (fun z => e (z + t)) ∈ E) → ∀ h : I → (Fin r → ℝ) → B, (∀ i, InTensor E (h i)) →
    (∃ i, h i ≠ 0) → ∃ (D : List (Fin r × ℂ)) (s : Fin r → ℂ), (∃ i, constCoeffDiffOperator D (h i) ≠ 0) ∧
      ∀ i z t, constCoeffDiffOperator D (h i) (z + t) = Complex.exp (∑ j, s j * t j) • constCoeffDiffOperator D (h i) z

end CellEstimates.MirabolicSeriesAndConstantTerms
