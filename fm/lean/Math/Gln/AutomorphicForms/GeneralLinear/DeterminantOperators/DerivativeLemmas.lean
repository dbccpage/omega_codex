import Gln.AutomorphicForms.GeneralLinear.DeterminantOperators.FourierSupportCommutation

open NumberField Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology SchwartzMap

noncomputable section
namespace GeneralLinearForms.DeterminantOperators
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanModels GeneralLinearForms.WhittakerRays

def DetArchimedeanInclusion : Prop := ∀ (k : Type) [Field k] [NumberField k] (𝕜 : Type) [RCLike 𝕜] (n : ℕ) (w : InfinitePlace k) (e : w.Completion ≃+* 𝕜) (y : GL (Fin n) 𝕜),
  GeneralLinearGroup.det (infinitePlaceEmbedding w e y) = GeneralLinearGroup.det (infinitePlaceEmbedding w e (blockScalarDiagonal 1 (dt y) : GL (Fin 1) 𝕜))
def ArchimedeanInclusionContinuous : Prop := ∀ (k : Type) [Field k] [NumberField k] (n : ℕ) (σ : k →+* ℂ), (∀ e : (InfinitePlace.mk σ).Completion ≃+* ℝ, Continuous (infinitePlaceEmbedding (n := n) _ e)) ∧
  ∀ e : (InfinitePlace.mk σ).Completion ≃+* ℂ, Continuous e → (∀ x : k, e (algebraMap k _ x) = σ x) → Continuous (infinitePlaceEmbedding (n := n) _ e)
def TranslateIntegralHasLevel : Prop := ∀ (k : Type) [Field k] [NumberField k] [TrivialFieldCondition k] [AdeleTopologyProperties k] (f : Form k) (S : Finset (Pl k)) (a : Pl k → Multiset ℂ), Par f S a → ∃ (m : Measure (G k f.n)) (M : (Ad k)ˣ), IsFiniteMeasure m ∧ IsModulus₂ S M ∧
  InCuspidalClass f (fun g => ∫ y, f.φ (g * y) ∂m) ∧ Lev Set.univ M (fun g => ∫ y, f.φ (g * y) ∂m) ∧ ∀ v ∉ S, Sat v (fun g => ∫ y, f.φ (g * y) ∂m) (a v)

def ArchimedeanTraceOfSection : Prop := ∀ (k : Type) [Field k] [NumberField k] (σ : k →+* ℂ) (c : ℂ) (y : EE k), Algebra.trace ℝ (EE k) (uS σ c * y) = dgS σ * (c * sS σ y).re
def PartialDerivativeSmoothCommute : Prop := ∀ (k : Type) [Field k] [NumberField k] (m : ℕ) (σ : k →+* ℂ) (p : Fin m) (b : (Fin m → EE k) → ℂ), ContDiff ℝ (⊤ : ℕ∞) b →
  ContDiff ℝ (⊤ : ℕ∞) (dS σ p b) ∧ tsupport (dS σ p b) ⊆ tsupport b ∧ (∀ σ' p', dS σ p (dS σ' p' b) = dS σ' p' (dS σ p b)) ∧
  (∀ b', ContDiff ℝ (⊤ : ℕ∞) b' → dS σ p (fun x => b x + b' x) = fun x => dS σ p b x + dS σ p b' x) ∧ ∀ c : ℂ, dS σ p (fun x => c * b x) = fun x => c * dS σ p b x
def PartialDerivativeFourier : Prop := ∀ (k : Type) [Field k] [NumberField k] (m : ℕ) (σ : k →+* ℂ) (p : Fin m) (b : (Fin m → EE k) → ℂ) (u : Fin m → EE k), ContDiff ℝ (⊤ : ℕ∞) b → HasCompactSupport b →
  tE (dS σ p b) u = 2 * Real.pi * I * sS σ (u p) * tE b u

end GeneralLinearForms.DeterminantOperators
