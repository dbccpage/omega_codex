import Gln.AutomorphicForms.GeneralLinear.LocalZetaFunction.TestFunctionDefs

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.LocalZetaFunction
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.AdelicAnalysis GeneralLinearForms.SpinorDefinitions GeneralLinearForms.MatrixZetaIntegrals

structure Aux {k : Type} [Field k] [NumberField k] (v : Pl k) (S T : Finset (Pl k)) (D M N a : (Ad k)ˣ) (χ : (Ad k)ˣ →* ℂ) (e : Pl k → ℂ) : Prop where
  dif : IsDif D ∧ ∀ u ∉ S, ‖pv u D.val‖ = 1
  mem : v ∈ S ∧ Disjoint S T ∧ T.Nonempty
  dp : TwistingDatum T N a χ ∧ ∀ u ∈ T, ‖pv u N.val‖ < 1
  md : IsModulus₂ S M ∧ ∀ u ∈ S, ‖pv u M.val‖ < 1
  un : ∀ u ∉ T, IsUnramifiedWithValueAt χ u (e u) ∧ ‖e u‖ = 1

def St_pi : Prop := ∀ (k : Type) [Field k] [NumberField k] [AdeleTopologyProperties k] (n : ℕ) (ω : (Ad k)ˣ → ℂ) (a a' b : G k n → ℂ), 0 < n → (∀ z, ‖ω z‖ = 1) → Au ω a → Au ω a' → Au ω b →
  Bc (TranslatedInnerProduct a b) ∧ (∀ c : ℂ, TranslatedInnerProduct (c • a + a') b = c • TranslatedInnerProduct a b + TranslatedInnerProduct a' b) ∧ (∀ y, conj (TranslatedInnerProduct a b y) = TranslatedInnerProduct b a y⁻¹) ∧ 0 ≤ (TranslatedInnerProduct a a 1).re ∧ (TranslatedInnerProduct a a 1 = 0 → a = 0) ∧
  ∀ x y, TranslatedInnerProduct (fun g => a (g * x)) (fun g => b (g * x)) (x * y * x⁻¹) = TranslatedInnerProduct a b y
def St_cau : Prop := ∀ (k : Type) [Field k] [NumberField k] [AdeleTopologyProperties k] (f : Form k) φ (S : Finset (Pl k)), InCuspidalClass f φ → ∃ ω : (Ad k)ˣ → ℂ, (∀ z, ‖ω z‖ = 1) ∧ ∀ ψ ∈ spn S φ, Au ω ψ
def SimpleVectorExists : Prop := ∀ (k : Type) [Field k] [NumberField k] [TrivialFieldCondition k] [AdeleTopologyProperties k] (v : Pl k) (f : Form k) φ M, InCuspidalClass f φ → Lev {v} M φ → ∃ φ' ∈ LevelPartOfTranslateSpan v M φ, φ' ≠ 0 ∧ IsSimpleVector v M φ'
def St_eM : Prop := ∀ (k : Type) [Field k] [NumberField k] [AdeleTopologyProperties k] (v : Pl k) (f : Form k) φ M (ω : (Ad k)ˣ → ℂ), InCuspidalClass f φ → ‖pv v M.val‖ ≤ 1 → ∀ b ∈ spn {v} φ, ∃ b' ∈ LevelPartOfTranslateSpan v M φ, ∀ a, Au ω a → Au ω b → (∀ z, ‖ω z‖ = 1) → Lev {v} M a → TranslatedInnerProduct a b 1 = TranslatedInnerProduct a b' 1
def St_schur : Prop := ∀ (k : Type) [Field k] [NumberField k] [TrivialFieldCondition k] [AdeleTopologyProperties k] (v : Pl k) (f : Form k) φ M, InCuspidalClass f φ → ‖pv v M.val‖ ≤ 1 → IsSimpleVector v M φ → ∀ a ∈ LevelPartOfTranslateSpan v M φ, ∀ b ∈ LevelPartOfTranslateSpan v M φ, ∀ y ∈ CongruenceSetAt v f.n (pv v M.val),
  TranslatedInnerProduct a b y * TranslatedInnerProduct φ φ 1 = TranslatedInnerProduct a b 1 * TranslatedInnerProduct φ φ y
def GodementJacquetCoefficientIntegral : Prop := ∀ (k : Type) [Field k] [NumberField k] [AdeleTopologyProperties k] (n : ℕ) S M a (φ : G k n → ℂ) χ (Φ : (Fin (n * n) → Ad k) → ℂ) (u : Pl k) (σ₀ : ℝ), 0 < n → Vec S M a φ → IsChar χ → Continuous Φ → HasCompactSupport Φ →
  (∀ x : Matrix (Fin n) (Fin n) (Ad k), pv u x.det = 0 → Φ (MatrixZetaIntegrals.vec x) = 0 ∧ ft Φ (MatrixZetaIntegrals.vec x) = 0) →
  (∀ σ ≥ σ₀, Integrable (fun y : G k n => Φ (MatrixZetaIntegrals.vec y.val) * exp (σ * lnd y)) Measure.haar ∧ Integrable (fun y : G k n => ft Φ (MatrixZetaIntegrals.vec y.valᵀ) * exp (σ * lnd y)) Measure.haar) →
  ∃ Z : ℂ → ℂ, Differentiable ℂ Z ∧ ∀ w : ℂ, σ₀ ≤ w.re → Z w = ∫ y, Φ (MatrixZetaIntegrals.vec y.val) * (TranslatedInnerProduct φ φ y * χ (GeneralLinearGroup.det y)) * exp (w * lnd y) ∂Measure.haar ∧
    Z (n - w) = ∫ y, ft Φ (MatrixZetaIntegrals.vec y.valᵀ) * conj (TranslatedInnerProduct φ φ y * χ (GeneralLinearGroup.det y)) * exp (w * lnd y) ∂Measure.haar
def St_aux : Prop := ∀ (k : Type) [Field k] [NumberField k] [AdeleTopologyProperties k] (v : Pl k) (S₀ : Finset (Pl k)) (M : (Ad k)ˣ), IsModulus₂ S₀ M → ‖pv v M.val‖ < 1 → ∃ S T D M' N a χ e, S₀ ⊆ S ∧ Aux v S T D M' N a χ e ∧ pv v M'.val = pv v M.val ∧ ∀ u, ‖pv u M'.val‖ ≤ ‖pv u M.val‖
def GluedTestFunctionFourierTransform : Prop := ∀ (k : Type) [Field k] [NumberField k] [AdeleTopologyProperties k] (v : Pl k) (n : ℕ) S T D M N a χ e (ε : ℝ) b (μ : Measure (v.adicCompletion k)) [μ.IsAddHaarMeasure], Aux v S T D M N a χ e → Bump (k := k) (n := n) ε b →
  ∃ Θ' : (Fin (n * n) → Ad k) → ℂ, Nov v Θ' ∧ Measurable Θ' ∧ (∀ u ∈ T, ∀ x : Matrix (Fin n) (Fin n) (Ad k), pv u x.det = 0 → ThV v T (M * N) a b (MatrixZetaIntegrals.vec x) = 0 ∧ Θ' (MatrixZetaIntegrals.vec x) = 0) ∧
  ∀ Ψ ∈ TsF (v.adicCompletion k) n, Continuous (gluing₂ v Ψ (ThV v T (M * N) a b)) ∧ HasCompactSupport (gluing₂ v Ψ (ThV v T (M * N) a b)) ∧
    ft (gluing₂ v Ψ (ThV v T (M * N) a b)) = gluing₂ v (LocalMatrixFourierTransform₂ v μ Ψ) Θ' ∧ ∀ P : ℕ, ∃ (C : ℝ) (c : (Ad k)ˣ), ∀ x, ‖gluing₂ v Ψ (ThV v T (M * N) a b) x‖ ≤ C * ∏ i, gz P c (x i) ∧ ‖gluing₂ v (LocalMatrixFourierTransform₂ v μ Ψ) Θ' x‖ ≤ C * ∏ i, gz P c (x i)
def AuxiliaryIntegralProperty : Prop := ∀ (k : Type) [Field k] [NumberField k] [AdeleTopologyProperties k] (n : ℕ) (σ : ℝ), n * n + 1 < σ → ∃ P : ℕ, ∀ (C : ℝ) (c : (Ad k)ˣ) (F : G k n → ℂ), Measurable F → (∀ y, ‖F y‖ ≤ C * ∏ i, gz P c (MatrixZetaIntegrals.vec y.val i)) →
  Integrable (fun y => F y * exp (σ * lnd y)) Measure.haar

end GeneralLinearForms.LocalZetaFunction
