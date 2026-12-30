import Gln.AutomorphicForms.GeneralLinear.LocalZetaFunction.GodementJacquetLemmas

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.LocalZetaFunction
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.AdelicAnalysis GeneralLinearForms.SpinorDefinitions GeneralLinearForms.MatrixZetaIntegrals GeneralLinearForms.GammaMultiplicativity

def GodementJacquetIntegralOffPlace : Prop := ∀ (k : Type) [Field k] [NumberField k] [AdeleTopologyProperties k] (v : Pl k) (n : ℕ) (μ : ∀ u : Pl k, Measure (u.adicCompletion k)) S T M N χ e ζ (g : Sys k) (φ : G k n → ℂ) (ε : ℝ) b, 0 < n → v ∈ S → Tw2 v S T M N μ n χ e ζ → Vec (S ∪ T) M g φ → (∀ u ∈ S, ‖pv u M.val‖ < 1) → Bump (k := k) (n := n) ε b →
  ∃ κ : ℝ, 0 < κ ∧ ∀ s w L : ℂ, (n : ℝ) * n + 2 < s.re → w = s + (n - 1) / 2 → HasProd (fun u : {u // u ∉ S ∪ T} => (eulerFactorPolynomial (g u) (e u * qs u.1 s))⁻¹) L →
    ∫ y in CongruenceSetAt v n (pv v M.val), AdelicProductTestFunction (S ∪ T) (PsW v T M N χ fun _ => 1) (fun x => (b x : ℂ)) (MatrixZetaIntegrals.vec y.val) * (TranslatedInnerProduct φ φ y * χ (GeneralLinearGroup.det y)) * exp (w * lnd y) ∂Measure.haar = κ * L * A0 M (fun x => (b x : ℂ)) φ w
def GodementJacquetDualIntegral : Prop := ∀ (k : Type) [Field k] [NumberField k] [AdeleTopologyProperties k] (v : Pl k) (n : ℕ) (μ : ∀ u : Pl k, Measure (u.adicCompletion k)) S T M N χ e ζ (g : Sys k) (φ : G k n → ℂ) (b' : (Fin (n * n) → EE k) → ℂ) (d : (Ad k)ˣ) (r : ℂ), 0 < n → v ∈ S → (∀ u, (μ u).IsAddHaarMeasure) → Tw2 v S T M N μ n χ e ζ →
  Vec (S ∪ T) M g φ → (∀ u ∈ S, ‖pv u M.val‖ < 1) → Continuous b' → (∀ N' : ℕ, ∃ C, ∀ u, ‖b' u‖ * (1 + ‖u‖) ^ N' ≤ C) → pinf d.val = 1 → (∀ u ∈ S ∪ T, pv u d.val = 1) →
  ∃ c b₁ : ℂ, ∀ s w L' : ℂ, (n : ℝ) * n + 2 < s.re → w = s + (n - 1) / 2 → HasProd (fun u : {u // u ∉ S ∪ T} => (eulerFactorPolynomial ((g u).map (·⁻¹)) ((e u)⁻¹ * qs u.1 s))⁻¹) L' →
    ∫ y : G k n, AdelicProductTestFunction (S ∪ T) (Function.update (fun u => LocalMatrixFourierTransform₂ u (μ u) (PsW v T M N χ (fun _ => 0) u)) v fun x => r * IK v (pv v M.val) x) b' (fun i => (d⁻¹).val * MatrixZetaIntegrals.vec y.valᵀ i) * conj (TranslatedInnerProduct φ φ y * χ (GeneralLinearGroup.det y)) * exp (w * lnd y) ∂Measure.haar
      = c * exp (b₁ * s) * B0 (S.erase v) M μ b' φ w * L'
def GodementJacquetExplicitEquation : Prop := ∀ (k : Type) [Field k] [NumberField k] [TrivialFieldCondition k] [AdeleTopologyProperties k] (v : Pl k) (μ : ∀ u : Pl k, Measure (u.adicCompletion k)) (f : Form k) φ (S : Finset (Pl k)) (M : (Ad k)ˣ) (c : ℤ → ℂ) (P Q : ℂ[X]), (∀ u, (μ u).IsAddHaarMeasure) → v ∈ S → InCuspidalClass f φ → IsModulus₂ Set.univ M → Lev Set.univ M φ → (∀ u ∈ S, ‖pv u M.val‖ < 1) →
  IsSimpleVector v M φ → HasScalarZetaCoefficients v (μ v) f c → Rep v f.n c P Q → ∃ A B : ℂ → ℂ, ∀ T N χ e ζ (g : Sys k), Tw2 v S T M N μ f.n χ e ζ → Vec (S ∪ T) M g φ → ∃ (Z : ℂ → ℂ) (c' b₁ : ℂ) (σ : ℝ), Differentiable ℂ Z ∧ Z ≠ 0 ∧ c' ≠ 0 ∧
    ∀ s : ℂ, σ < s.re → ∀ L L' : ℂ, HasProd (fun u : {u // u ∉ S ∪ T} => (eulerFactorPolynomial (g u) (e u * qs u.1 s))⁻¹) L → HasProd (fun u : {u // u ∉ S ∪ T} => (eulerFactorPolynomial ((g u).map (·⁻¹)) ((e u)⁻¹ * qs u.1 s))⁻¹) L' →
      Q.eval (ζ * qs v s) * Z s = P.eval (ζ * qs v s) * A s * L ∧ Z (1 - s) = c' * exp (b₁ * s) * B s * L'
def St_ch2 : Prop := ∀ (k : Type) [Field k] [NumberField k], ∃ h : ℕ, 0 < h ∧ ∀ (χ : (Ad k)ˣ →* ℂ) (e : Pl k → ℂ), IsChar χ → (∀ u, IsUnramifiedWithValueAt χ u (e u)) → (∀ z : (Ad k)ˣ, (∀ u, pv u z.val = 1) → χ z = 1) → ∀ u, e u ^ h = 1

end GeneralLinearForms.LocalZetaFunction
