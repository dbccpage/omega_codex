import Gln.Functoriality.SmallRank.GaloisRepresentations.Crystallinity.ArbitraryWeightStatement
open scoped NumberField Matrix Classical
open NumberField
open UnitaryBaseChange UnitaryTraceFormula
set_option linter.unusedVariables false
noncomputable section
namespace Crystallinity
def FrameTwoNegativePlaces : Prop := ForallCMFields fun E _ _ _ => UnitaryLift.Unr E → ∀ (b : ℕ) (i₀ i₁ : AutomorphicRepresentationsGL.CP E), i₀ ≠ i₁ →
  ∃ (𝔅 : Type) (_ : Ring 𝔅) (_ : Algebra E 𝔅) (_ : StarRing 𝔅) (_ : StarModule E 𝔅) (_ : FiniteDimensional E 𝔅)
    (A : Arc (E := E) 𝔅 (b + 1)) (q : HermitianMatrixFrame A), Emb A ∧ ∃ j₀ j₁, A.φ j₀ = AutomorphicRepresentationsGL.coE i₀ ∧ A.φ j₁ = AutomorphicRepresentationsGL.coE i₁ ∧ A.p j₀ = b ∧ A.p j₁ = b ∧
      ∀ j, j ≠ j₀ → j ≠ j₁ → ∀ p, A.sg j p = 1
def EulerPoincareTraceIsTrace : Prop := ∀ b, ∃ k₀, 1 ≤ k₀ ∧ ForallCMAlgebraFrames fun E _ _ N 𝔅 _ _ _ _ _ A q => N = b + 1 → Emb A →
  ∀ (i₀ i₁ : AutomorphicRepresentationsGL.CP E) j₀ j₁, j₀ ≠ j₁ → A.φ j₀ = AutomorphicRepresentationsGL.coE i₀ → A.φ j₁ = AutomorphicRepresentationsGL.coE i₁ → A.p j₀ = b → A.p j₁ = b →
  (∃ j, j ≠ j₀ ∧ j ≠ j₁) → (∀ j, j ≠ j₀ → j ≠ j₁ → ∀ p, A.sg j p = 1) → ∀ l : AlgebraicWeight₂ A, IsArithmeticProgressionAt k₀ (wt l) i₀ → IsArithmeticProgressionAt k₀ (wt l) i₁ →
  ∃ M, TrU M l
def EulerPoincareTraceIsTraceReduction : Prop := LocalInputs₃ → EulerPoincareTraceIsTrace
def EvenRankReductionOfGroup : Prop := FrameTwoNegativePlaces → EulerPoincareTraceIsTrace → EvenRankReduction
end Crystallinity
