import Gln.AutomorphicForms.GeneralLinear.DeterminantOperators.Defs

open NumberField Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology SchwartzMap

noncomputable section
namespace GeneralLinearForms.DeterminantOperators
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanModels GeneralLinearForms.WhittakerRays

def DeterminantOperatorFourier : Prop := ∀ (k : Type) [Field k] [NumberField k] (n : ℕ) (σ : k →+* ℂ) (b : (Fin (n * n) → EE k) → ℂ) (u : Fin (n * n) → EE k), ContDiff ℝ (⊤ : ℕ∞) b → HasCompactSupport b →
  tE (Dsg σ b) u = (2 * Real.pi * I) ^ n * sS σ (coordinateDet u) * tE b u
def DeterminantOperatorSmoothCommute : Prop := ∀ (k : Type) [Field k] [NumberField k] (n : ℕ) (σ : k →+* ℂ) (b : (Fin (n * n) → EE k) → ℂ), ContDiff ℝ (⊤ : ℕ∞) b →
  ContDiff ℝ (⊤ : ℕ∞) (Dsg σ b) ∧ tsupport (Dsg σ b) ⊆ tsupport b ∧ ∀ σ', Dsg σ (Dsg σ' b) = Dsg σ' (Dsg σ b)
def DeterminantOperatorTestFunctions : Prop := ∀ (𝕜 : Type) [RCLike 𝕜] (n : ℕ) (β : Mx n 𝕜 → ℂ), TFl β → TFl (MatrixDetOperator β) ∧ tsupport (MatrixDetOperator β) ⊆ tsupport β
def ArchimedeanPlaceCoordinates : Prop := ∀ (k : Type) [Field k] [NumberField k] (σ : k →+* ℂ),
  (∀ (e : (InfinitePlace.mk σ).Completion ≃+* ℝ) (t : ℝ), pinf ((Pi.single (M := fun w : InfinitePlace k => w.Completion) (InfinitePlace.mk σ) (e.symm t), 0) : Ad k) = uS σ t) ∧
  ∀ e : (InfinitePlace.mk σ).Completion ≃+* ℂ, Continuous e → (∀ x : k, e (algebraMap k _ x) = σ x) →
    ∀ t : ℂ, pinf ((Pi.single (M := fun w : InfinitePlace k => w.Completion) (InfinitePlace.mk σ) (e.symm t), 0) : Ad k) = uS σ t
def EmbeddingRingMapSection : Prop := ∀ (k : Type) [Field k] [NumberField k] (σ : k →+* ℂ), sS σ 1 = 1 ∧ (∀ x y, sS σ (x * y) = sS σ x * sS σ y) ∧ (∀ x y, sS σ (x + y) = sS σ x + sS σ y) ∧ Continuous (sS σ) ∧
  (∀ (r : ℝ) x, sS σ (r • x) = r * sS σ x) ∧ (∀ c, sS σ (uS σ c) = if (InfinitePlace.mk σ).IsReal then (c.re : ℂ) else c) ∧ (∀ c c', uS σ (c + c') = uS σ c + uS σ c') ∧ (∀ (r : ℝ) c, uS σ (r * c) = r • uS σ c) ∧
  (∀ σ' c, InfinitePlace.mk σ' ≠ InfinitePlace.mk σ → sS σ' (uS σ c) = 0) ∧ (∀ x, sS (ComplexEmbedding.conjugate σ) x = conj (sS σ x)) ∧ ∀ x : k, sS σ (mixedEmbedding k x) = σ x

end GeneralLinearForms.DeterminantOperators
