import Gln.AutomorphicForms.GeneralLinear.LocalZetaFunction.GodementJacquetLemmas

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.LocalZetaFunction
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.AdelicAnalysis GeneralLinearForms.SpinorDefinitions GeneralLinearForms.MatrixZetaIntegrals GeneralLinearForms.GammaMultiplicativity

def BallIndicator {k : Type} [Field k] [NumberField k] {n : ℕ} (u : Pl k) (t : u.adicCompletion k) (x₀ : Mx n (u.adicCompletion k)) : Mx n (u.adicCompletion k) → ℂ := fun x => if ‖x - x₀‖ ≤ ‖t‖ then 1 else 0
def TestFunctionBallDecomposition : Prop := ∀ (k : Type) [Field k] [NumberField k] (v : Pl k) (n : ℕ), ∀ Ψ ∈ TsF (v.adicCompletion k) n, ∃ (t : v.adicCompletion k) (X : Finset (Mx n (v.adicCompletion k))), t ≠ 0 ∧ ∀ x, Ψ x = ∑ x₀ ∈ X, Ψ x₀ * BallIndicator v t x₀ x
def BallIndicatorTransform : Prop := ∀ (k : Type) [Field k] [NumberField k] (v : Pl k) (n : ℕ) (μ : Measure (v.adicCompletion k)) (D : (Ad k)ˣ) (t : v.adicCompletion k) (x₀ y : Mx n (v.adicCompletion k)), μ.IsAddHaarMeasure → IsDif D → t ≠ 0 → 0 < (μ {x | ‖x‖ ≤ 1}).toReal ∧ Integrable (BallIndicator v t x₀) (muM μ n n) ∧
  LocalMatrixFourierTransform₂ v μ (BallIndicator v t x₀) y = if ∀ a b, ‖t * y a b‖ ≤ ‖pv v D.val‖ then (((‖t‖ * (μ {x | ‖x‖ ≤ 1}).toReal) ^ (n * n) : ℝ) : ℂ) * conj (psi (ev v (∑ a, ∑ b, x₀ a b * y a b))) else 0
def BumpTransformBallIndicators : Prop := ∀ (k : Type) [Field k] [NumberField k] [AdeleTopologyProperties k] (n : ℕ) (ε : ℝ) b, Bump (k := k) (n := n) ε b → ∃ b' : (Fin (n * n) → EE k) → ℂ, Continuous b' ∧ (∀ N : ℕ, ∃ C, ∀ u, ‖b' u‖ * (1 + ‖u‖) ^ N ≤ C) ∧
  ∀ (D : (Ad k)ˣ) (P : Finset (Pl k)) (μ : ∀ u : Pl k, Measure (u.adicCompletion k)), IsDif D → (∀ u, (μ u).IsAddHaarMeasure) → ∃ (c : ℝ) (d : (Ad k)ˣ), 0 < c ∧ pinf d.val = 1 ∧ (∀ u ∈ P, pv u d.val = 1) ∧
    (∀ u ∉ P, ‖pv u d.val‖ = ‖pv u D.val‖) ∧ ∀ (t : ∀ u : Pl k, u.adicCompletion k) (x₀ : ∀ u : Pl k, Mx n (u.adicCompletion k)), (∀ u ∈ P, t u ≠ 0) → Continuous (AdelicProductTestFunction P (fun u => BallIndicator u (t u) (x₀ u)) fun x => (b x : ℂ)) ∧ HasCompactSupport (AdelicProductTestFunction P (fun u => BallIndicator u (t u) (x₀ u)) fun x => (b x : ℂ)) ∧
      ∀ y, ft (AdelicProductTestFunction P (fun u => BallIndicator u (t u) (x₀ u)) fun x => (b x : ℂ)) y = c * AdelicProductTestFunction P (fun u => LocalMatrixFourierTransform₂ u (μ u) (BallIndicator u (t u) (x₀ u))) b' fun i => (d⁻¹).val * y i

end GeneralLinearForms.LocalZetaFunction
