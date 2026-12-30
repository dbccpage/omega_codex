import Gln.AutomorphicForms.GeneralLinear.LocalZetaFunction.TestFunctionTransforms

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.LocalZetaFunction
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.AdelicAnalysis GeneralLinearForms.SpinorDefinitions GeneralLinearForms.MatrixZetaIntegrals GeneralLinearForms.GammaMultiplicativity

def CharacterTrivialOnUnitIdeles : Prop := ∀ (k : Type) [Field k] [NumberField k] (χ : (Ad k)ˣ →* ℂ) (R : Finset (Pl k)) (e : Pl k → ℂ), IsChar χ → IsTrivialAtInfinityAndOn₂ R χ → ∀ z : (Ad k)ˣ, (∀ u ∉ R, ‖pv u z.val‖ = 1 ∧ (IsUnramifiedWithValueAt χ u (e u) ∨ pv u z.val = 1)) → χ z = 1
def St_idx : Prop := ∀ (k : Type) [Field k] [NumberField k] [AdeleTopologyProperties k] (n : ℕ) (T : Finset (Pl k)) (M N : (Ad k)ˣ), (∀ l ∈ T, ‖pv l N.val‖ ≤ ‖pv l M.val‖ ∧ ‖pv l M.val‖ ≤ 1) → ∃ κ : ℝ, 0 < κ ∧ ∀ F : G k n → ℂ, (∀ l ∈ T, ∀ x ∈ PrincipalCongruenceSubgroup₉ l n (pv l M.val), ∀ y, F (y * finitePlaceEmbedding l x) = F y) →
  ∫ y in {y | y ∈ AdelicPrincipalCongruenceSet n M ∧ ∀ l ∈ T, gv l y ∈ PrincipalCongruenceSubgroup₉ l n (pv l N.val)}, F y ∂Measure.haar = κ * ∫ y in AdelicPrincipalCongruenceSet n M, F y ∂Measure.haar
def SchwartzBruhatProductIntegrable : Prop := ∀ (k : Type) [Field k] [NumberField k] [AdeleTopologyProperties k] (n : ℕ) (P : Finset (Pl k)) (Ψ : ∀ u : Pl k, Mx n (u.adicCompletion k) → ℂ) (b : (Fin (n * n) → EE k) → ℂ) (c : (Ad k)ˣ) (F : G k n → ℂ) (w : ℂ), (∀ u ∈ P, Ψ u ∈ TsF (u.adicCompletion k) n) → Continuous b → (∀ N : ℕ, ∃ C, ∀ u, ‖b u‖ * (1 + ‖u‖) ^ N ≤ C) → pinf c.val = 1 → Bc F → (n : ℝ) * n + 1 < w.re →
  Integrable (fun y : G k n => AdelicProductTestFunction P Ψ b (fun i => c.val * MatrixZetaIntegrals.vec y.val i) * F y * exp (w * lnd y)) Measure.haar ∧ Integrable (fun y : G k n => AdelicProductTestFunction P Ψ b (fun i => c.val * MatrixZetaIntegrals.vec y.valᵀ i) * F y * exp (w * lnd y)) Measure.haar

end GeneralLinearForms.LocalZetaFunction
