import Gln.Functoriality.SmallRank.RealGroups.ArchimedeanWhittaker.RealComplexStatement
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped Classical Matrix.Norms.Operator ComplexConjugate
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryWhittaker
open AutomorphicRepresentationsGL RankinSelbergTheory ArchimedeanWhittakerTheory ArchimedeanWhittakerTheory.R
def TrueL' : Prop := ∀ (K : Type) [Field K] [NumberField K] (m n : ℕ) e l k e' l' k', IsDiscreteSeriesBlockData k → IsDiscreteSeriesBlockData k' →
  (∀ w (i j : Fin m), 0 < k w i → j.val = i.val + 1 → (e w i + e w j + k w i + 1) % 2 = 0) →
  (∀ w (i j : Fin n), 0 < k' w i → j.val = i.val + 1 → (e' w i + e' w j + k' w i + 1) % 2 = 0) →
  ∃ iL iL' : ℂ → Par K m × Par K n → ℂ, (∀ s, Differentiable ℂ (iL s) ∧ Differentiable ℂ (iL' s)) ∧
    (∀ R : ℝ, ∃ C : ℝ, ∀ s p, |s.re| ≤ R → ‖p‖ ≤ R → ‖iL s p‖ ≤ C * Real.exp (C * |s.im|) ∧ ‖iL' s p‖ ≤ C * Real.exp (C * |s.im|)) ∧
    ∀ p : Par K m × Par K n, Differentiable ℂ (iL · p) ∧ Differentiable ℂ (iL' · p) ∧
      (∀ s, Str 0 ⊤ s (cn k p.1) (cn k' p.2) → iL s p ≠ 0) ∧ (∀ s, Str ⊥ 1 s (cn k p.1) (cn k' p.2) → iL' s p ≠ 0) ∧
      BaseChangeAndInduction.MeromorphicEq (fun s => iL s p / iL' s p) (TateGammaProduct e l (bp k p.1) e' l' (bp k' p.2)) ∧
      (∀ s : ℂ, 1 + 2 * ‖p‖ ≤ |s.im| → iL s p ≠ 0 ∧ iL' s p ≠ 0) ∧
      (∀ a b : ℝ, ∃ C : ℝ, ∀ s : ℂ, a ≤ s.re → s.re ≤ b → 1 + 2 * ‖p‖ ≤ |s.im| →
        ‖(iL s p)⁻¹‖ ≤ C * Real.exp (C * |s.im|) ∧ ‖(iL' s p)⁻¹‖ ≤ C * Real.exp (C * |s.im|)) ∧
      ∀ σ : ℝ, ∃ (C : ℝ) (N : ℕ), ∀ s : ℂ, s.re = σ → 1 + 2 * ‖p‖ ≤ |s.im| →
        ‖iL s p / iL' s p‖ ≤ C * |s.im| ^ N ∧ ‖iL' s p / iL s p‖ ≤ C * |s.im| ^ N
end UnitaryWhittaker
