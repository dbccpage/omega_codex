import Gln.AutomorphicForms.GeneralLinear.ArchimedeanModels.LocalFunctionalEquation
import Gln.AutomorphicForms.GeneralLinear.GammaMultiplicativity.GodementJacquetSeveralPlaces

open NumberField Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology SchwartzMap

noncomputable section
namespace GeneralLinearForms.ArchimedeanModels
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.WhittakerRays GeneralLinearForms.ArchimedeanParameters GeneralLinearForms.SpinorDefinitions GeneralLinearForms.ArchimedeanWhittaker

variable {k : Type} [Field k] [NumberField k] {𝕜 : Type} [RCLike 𝕜] {ι : Type} [Fintype ι] {n : ℕ}

def tE {m : ℕ} (b : (Fin m → RankinSelbergDefinitions.EE k) → ℂ) (u : Fin m → RankinSelbergDefinitions.EE k) : ℂ := ∫ x, conj (ee (x ⬝ᵥ u)) * b x
def bT (A : UniformInfinitePlaces k 𝕜 ι) (Ψ : ι → GodementJacquet.Mx n 𝕜 → ℂ) (x : Fin (n * n) → RankinSelbergDefinitions.EE k) : ℂ := ∏ i, Ψ i fun a c => A.E (x (finProdFinEquiv (a, c))) i
def RDe {m : ℕ} (b : (Fin m → RankinSelbergDefinitions.EE k) → ℂ) : Prop := ∀ N : ℕ, ∃ C, ∀ u, ‖b u‖ * (1 + ‖u‖) ^ N ≤ C

def DualLaplaceIntegralsEntire : Prop := ∀ (X : Type) [MeasurableSpace X] (μ : Measure X) (F F' : X → ℂ) (l : X → ℝ) (m σ₀ : ℝ), Measurable l → 0 ≤ m →
  (∀ σ ≥ σ₀, Integrable (fun x => F x * exp (σ * l x)) μ ∧ Integrable (fun x => F' x * exp (σ * l x)) μ) →
  (∀ ρ : ℝ → ℂ, Measurable ρ → (∃ σ ≥ σ₀, ∀ x, ‖ρ x‖ ≤ Real.exp (σ * x)) → (∃ σ ≥ σ₀, ∀ x, ‖ρ (-x)‖ * Real.exp (m * x) ≤ Real.exp (σ * x)) →
    ∫ x, F x * ρ (l x) ∂μ = ∫ x, F' x * (ρ (-l x) * exp (m * l x)) ∂μ) → ∃ Z : ℂ → ℂ, Differentiable ℂ Z ∧
  (∀ s : ℂ, σ₀ ≤ s.re → Z s = ∫ x, F x * exp (s * l x) ∂μ ∧ Z (m - s) = ∫ x, F' x * exp (s * l x) ∂μ) ∧
  ∀ σ ≥ σ₀, ∀ s : ℂ, |s.re| + m ≤ σ → ‖Z s‖ ≤ ∫ x, ‖F x‖ * Real.exp (σ * l x) ∂μ + ∫ x, ‖F' x‖ * Real.exp (σ * l x) ∂μ
def GlobalGodementJacquetContinuation : Prop := ∀ (k : Type) [Field k] [NumberField k] [AdeleTopologyProperties k] (n : ℕ) S M a (φ : G k n → ℂ) χ (Φ : (Fin (n * n) → Ad k) → ℂ) (u : Pl k) (σ₀ : ℝ), 0 < n → MatrixZetaIntegrals.Vec S M a φ → IsChar χ → Continuous Φ → HasCompactSupport Φ →
  (∀ x : Matrix (Fin n) (Fin n) (Ad k), pv u x.det = 0 → Φ (MatrixZetaIntegrals.vec x) = 0 ∧ AdelicAnalysis.ft Φ (MatrixZetaIntegrals.vec x) = 0) →
  (∀ σ ≥ σ₀, Integrable (fun y : G k n => Φ (MatrixZetaIntegrals.vec y.val) * exp (σ * lnd y)) Measure.haar ∧ Integrable (fun y : G k n => AdelicAnalysis.ft Φ (MatrixZetaIntegrals.vec y.valᵀ) * exp (σ * lnd y)) Measure.haar) →
  ∃ Z : ℂ → ℂ, ArchimedeanWhittaker.IsEntireBoundedInStrips Z ∧ ∀ w : ℂ, σ₀ ≤ w.re → Z w = ∫ y, Φ (MatrixZetaIntegrals.vec y.val) * (TranslatedInnerProduct φ φ y * χ (GeneralLinearGroup.det y)) * exp (w * lnd y) ∂Measure.haar ∧
    Z (n - w) = ∫ y, AdelicAnalysis.ft Φ (MatrixZetaIntegrals.vec y.valᵀ) * conj (TranslatedInnerProduct φ φ y * χ (GeneralLinearGroup.det y)) * exp (w * lnd y) ∂Measure.haar
def AdelicFourierTransformOfProduct : Prop := ∀ (k : Type) [Field k] [NumberField k] [AdeleTopologyProperties k] (n : ℕ) (D : (Ad k)ˣ) (P : Finset (Pl k)) (μ : ∀ u : Pl k, Measure (u.adicCompletion k)), IsDif D → (∀ u, (μ u).IsAddHaarMeasure) → ∃ (c : ℝ) (d : (Ad k)ˣ), 0 < c ∧ pinf d.val = 1 ∧ (∀ u ∈ P, pv u d.val = 1) ∧
    (∀ u ∉ P, ‖pv u d.val‖ = ‖pv u D.val‖) ∧ ∀ b : (Fin (n * n) → RankinSelbergDefinitions.EE k) → ℂ, ContDiff ℝ (⊤ : ℕ∞) b → HasCompactSupport b → Continuous (tE b) ∧ RDe (tE b) ∧
    ∀ Ψ : ∀ u : Pl k, GodementJacquet.Mx n (u.adicCompletion k) → ℂ, (∀ u ∈ P, Ψ u ∈ GodementJacquet.TsF (u.adicCompletion k) n) → Continuous (LocalZetaFunction.AdelicProductTestFunction P Ψ b) ∧ HasCompactSupport (LocalZetaFunction.AdelicProductTestFunction P Ψ b) ∧
      ∀ y, AdelicAnalysis.ft (LocalZetaFunction.AdelicProductTestFunction P Ψ b) y = c * LocalZetaFunction.AdelicProductTestFunction P (fun u => LocalZetaFunction.LocalMatrixFourierTransform₂ u (μ u) (Ψ u)) (tE b) fun i => (d⁻¹).val * y i
def GlobalZetaIntegralFactorisation : Prop := ∀ (k : Type) [Field k] [NumberField k] [AdeleTopologyProperties k] (n : ℕ) (μ : ∀ u : Pl k, Measure (u.adicCompletion k)) T M N χ e ζ, 0 < n → GammaMultiplicativity.UnitaryTwistSeveralPlaces ∅ T M N μ n χ e ζ → ∃ κ : ℝ, 0 < κ ∧
  ∀ (g : Sys k) (φ : G k n → ℂ) (b : (Fin (n * n) → RankinSelbergDefinitions.EE k) → ℂ), MatrixZetaIntegrals.Vec T M g φ → Continuous b → RDe b → ∀ s w L : ℂ, (n : ℝ) * n + 2 < s.re → w = s + (n - 1) / 2 → HasProd (fun u : {u // u ∉ T} => (eulerFactorPolynomial (g u) (e u * qs u.1 s))⁻¹) L →
    ∫ y : G k n, LocalZetaFunction.AdelicProductTestFunction T (GammaMultiplicativity.SeveralPlaceTestFunctions ∅ T M N χ fun _ _ => 1) b (MatrixZetaIntegrals.vec y.val) * (TranslatedInnerProduct φ φ y * χ (GeneralLinearGroup.det y)) * exp (w * lnd y) ∂Measure.haar = κ * L * LocalZetaFunction.A0 M b φ w
def DualZetaIntegralFactorisation : Prop := ∀ (k : Type) [Field k] [NumberField k] [AdeleTopologyProperties k] (n : ℕ) (μ : ∀ u : Pl k, Measure (u.adicCompletion k)) T M N χ e ζ (ω : (Ad k)ˣ → ℂ) (d : (Ad k)ˣ), 0 < n → (∀ u, (μ u).IsAddHaarMeasure) → GammaMultiplicativity.UnitaryTwistSeveralPlaces ∅ T M N μ n χ e ζ → pinf d.val = 1 → (∀ u ∈ T, pv u d.val = 1) →
  ∃ (c : ℂ) (b₁ : ℝ), ∀ (g : Sys k) (φ : G k n → ℂ) (b' : (Fin (n * n) → RankinSelbergDefinitions.EE k) → ℂ), MatrixZetaIntegrals.Vec T M g φ → (∀ z y, φ (blockScalarDiagonal n z * y) = ω z * φ y) → Continuous b' → RDe b' →
  ∀ s w L' : ℂ, (n : ℝ) * n + 2 < s.re → w = s + (n - 1) / 2 → HasProd (fun u : {u // u ∉ T} => (eulerFactorPolynomial ((g u).map (·⁻¹)) ((e u)⁻¹ * qs u.1 s))⁻¹) L' →
    ∫ y : G k n, LocalZetaFunction.AdelicProductTestFunction T (fun u => LocalZetaFunction.LocalMatrixFourierTransform₂ u (μ u) (GammaMultiplicativity.SeveralPlaceTestFunctions ∅ T M N χ (fun _ _ => 1) u)) b' (fun i => (d⁻¹).val * MatrixZetaIntegrals.vec y.valᵀ i) * conj (TranslatedInnerProduct φ φ y * χ (GeneralLinearGroup.det y)) * exp (w * lnd y) ∂Measure.haar
      = c * exp (b₁ * s) * LocalZetaFunction.B0 ∅ M μ b' φ w * L'

def HaarIntegralOfPartsAtInfinity : Prop := ∀ (k : Type) [Field k] [NumberField k] [AdeleTopologyProperties k] (𝕜 : Type) [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜] (μ : Measure 𝕜) (ι : Type) [Fintype ι] (A : UniformInfinitePlaces k 𝕜 ι) (n : ℕ) (M : (Ad k)ˣ), μ.IsAddHaarMeasure → ∃ c₀ : ℝ, 0 < c₀ ∧
  ∀ F : (ι → GL (Fin n) 𝕜) → ℂ, Continuous F →
    (IntegrableOn (fun y : G k n => F fun i => gA A i y) (LocalZetaFunction.AdelicPrincipalCongruenceSet n M) Measure.haar ↔ Integrable (fun X : ι → GodementJacquet.Mx n 𝕜 => (if h : ∀ i, IsUnit (of (X i)) then F fun i => (h i).unit else 0) / ∏ i, (md (of (X i)).det : ℂ) ^ n) (Measure.pi fun _ : ι => GodementJacquet.muM μ n n)) ∧
    ∫ y in LocalZetaFunction.AdelicPrincipalCongruenceSet n M, F (fun i => gA A i y) ∂Measure.haar = c₀ * ∫ X : ι → GodementJacquet.Mx n 𝕜, (if h : ∀ i, IsUnit (of (X i)) then F fun i => (h i).unit else 0) / ∏ i, (md (of (X i)).det : ℂ) ^ n ∂Measure.pi fun _ : ι => GodementJacquet.muM μ n n
def ArchimedeanProductFourierTransform : Prop := ∀ (k : Type) [Field k] [NumberField k] (𝕜 : Type) [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜] (μ : Measure 𝕜) (ι : Type) [Fintype ι] (A : UniformInfinitePlaces k 𝕜 ι) (n : ℕ), μ.IsAddHaarMeasure → ∃ c₁ : ℝ, 0 < c₁ ∧
  ∀ (Ψ : ι → GodementJacquet.Mx n 𝕜 → ℂ) u, tE (bT A Ψ) u = c₁ * bT A (fun i X => MatrixFourierTransform₂ μ (Ψ i) fun a c => -X c a) u
def St_cof : Prop := ∀ (𝕜 : Type) [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜] (μ : Measure 𝕜), IsSelfDualMeasure μ → ∀ (n : ℕ) (Ψ : 𝓢(GodementJacquet.Mx n 𝕜, ℂ)), ∃ Θ : ℕ → 𝓢(GodementJacquet.Mx n 𝕜, ℂ), (∀ m, HasCompactSupport (Θ m)) ∧
  ∀ (P : ℕ) (ε : ℝ), 0 < ε → ∃ m₀, ∀ m ≥ m₀, ∀ x, ‖Θ m x - Ψ x‖ * (1 + ‖x‖) ^ P ≤ ε ∧ ‖MatrixFourierTransform₂ μ (Θ m) x - MatrixFourierTransform₂ μ Ψ x‖ * (1 + ‖x‖) ^ P ≤ ε
def WeightedSupNormZetaIntegralBound : Prop := ∀ (𝕜 : Type) [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜] (μ : Measure 𝕜) (ι : Type) [Fintype ι] (n : ℕ) (σ : ℝ), μ.IsAddHaarMeasure → ((n : ℝ) + 1) / 2 ≤ σ → ∃ (P : ℕ) (C : ℝ),
  ∀ (Ψ : ι → GodementJacquet.Mx n 𝕜 → ℂ) (m : (ι → GL (Fin n) 𝕜) → ℂ) (B : ι → ℝ) (K : ℝ), (∀ i, Continuous (Ψ i)) → Continuous m → (∀ i x, ‖Ψ i x‖ * (1 + ‖x‖) ^ P ≤ B i) → (∀ x, ‖m x‖ ≤ K) →
  ∀ s : ℂ, s.re = σ → Integrable (ZIi Ψ m s) (Measure.pi fun _ : ι => GodementJacquet.muM μ n n) ∧ ‖ArchimedeanZetaIntegral₃ μ Ψ m s‖ ≤ C * K * ∏ i, B i
def InvariantSpaceUnitaryCentralCharacter : Prop := ∀ (k : Type) [Field k] [NumberField k] [TrivialFieldCondition k] [AdeleTopologyProperties k] (f : Form k) (M : (Ad k)ˣ) (𝒰 : Submodule ℂ (AdelicBoundedContinuous k f.n)), IsClosedInvariantFormSpace f M 𝒰 → ∃ ω : (Ad k)ˣ → ℂ, (∀ z, ‖ω z‖ = 1) ∧ ∀ v ∈ 𝒰, LocalZetaFunction.Au ω (v : G k f.n → ℂ)
def TwistedEulerProductConvergence : Prop := ∀ (k : Type) [Field k] [NumberField k] (T : Finset (Pl k)) (a : Sys k) (e : Pl k → ℂ) (n : ℕ) (c σ : ℝ), (∀ u ∉ T, (a u).card ≤ n ∧ ‖e u‖ = 1 ∧ ∀ z ∈ a u, ‖z‖ ≤ q u ^ c) → c + 1 < σ →
  ∃ C : ℝ, ∀ s : ℂ, s.re = σ → ∃ L : ℂ, GammaMultiplicativity.LR T a e s L ∧ L ≠ 0 ∧ ‖L‖ ≤ C
def CompactSupportPoissonEquation : Prop := ∀ (k : Type) [Field k] [NumberField k] [TrivialFieldCondition k] [AdeleTopologyProperties k] (𝕜 : Type) [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜] (μ : Measure 𝕜) (ι : Type) [Fintype ι] (A : UniformInfinitePlaces k 𝕜 ι) (f : Form k) (M : (Ad k)ˣ) (𝒰 : Submodule ℂ (AdelicBoundedContinuous k f.n)) (M₀ : ℕ) (T : Finset (Pl k)) (a : Sys k), IsSelfDualMeasure μ → DeepCharacters.IsPlacesOverModulus M₀ T → Par f T a → IsModulus₂ T M → IsClosedInvariantFormSpace f M 𝒰 → (∀ v ∈ 𝒰, ∀ u ∉ T, Sat u v (a u)) → ∃ j₀ : ℕ, ∀ j ≥ j₀, ∀ χ : DirichletCharacter ℂ (M₀ ^ (2 * j)), DeepCharacters.Dch M₀ j χ →
  ∃ (c : ℂ) (b σ : ℝ), c ≠ 0 ∧ ∀ (Ψ : ι → 𝓢(GodementJacquet.Mx f.n 𝕜, ℂ)), (∀ i, HasCompactSupport (Ψ i)) → ∀ φ ∈ 𝒰, ∃ I : ℂ → ℂ, IsEntireBoundedInStrips I ∧ ∀ s : ℂ, σ < s.re → ∀ L L' : ℂ, GammaMultiplicativity.LR T a (DeepCharacters.dc χ) s L → GammaMultiplicativity.LR T (GammaMultiplicativity.iv a) (fun u => (DeepCharacters.dc χ u)⁻¹) s L' →
    I s = L * ArchimedeanZetaIntegral₃ μ (fun i => Ψ i) (fun x => GodementJacquet.ip (fun g => φ (g * pj A x)) φ) s ∧ I (1 - s) = c * exp (b * s) * L' * ArchimedeanZetaIntegral₃ μ (fun i => MatrixFourierTransform₂ μ (Ψ i)) (fun x => GodementJacquet.ip (fun g => φ (g * (pj A x)⁻¹)) φ) s

end GeneralLinearForms.ArchimedeanModels
