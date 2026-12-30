import Gln.AutomorphicForms.GeneralLinear.EisensteinSums.MatrixPoissonSummation
import Gln.AutomorphicForms.GeneralLinear.ArchimedeanModels.ArchimedeanFactors
import Gln.AutomorphicForms.GeneralLinear.ArchimedeanParameters.MatrixCoefficients

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology SchwartzMap

noncomputable section
namespace GeneralLinearForms.EisensteinSums
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanModels GeneralLinearForms.ArchimedeanParameters GeneralLinearForms.GammaMultiplicativity GeneralLinearForms.SpinorDefinitions

def GodementJacquetLevelOneIntegral : Prop := ∀ (k : Type) [Field k] [NumberField k] [AdeleTopologyProperties k] (n : ℕ) (μ : ∀ u : Pl k, Measure (u.adicCompletion k)) (M : (Ad k)ˣ) (g : Sys k) (φ : G k n → ℂ) (Ψ : ∀ u : Pl k, Mx n (u.adicCompletion k) → ℂ) (b : (Fin (n * n) → EE k) → ℂ) (s w : ℂ),
  0 < n → MatrixZetaIntegrals.Vec ∅ M g φ → Continuous b → RDe b → (n : ℝ) * n + 2 < s.re → w = s + (n - 1) / 2 →
  (∀ L, LR ∅ g 1 s L → ∫ y : G k n, LocalZetaFunction.AdelicProductTestFunction ∅ Ψ b (MatrixZetaIntegrals.vec y.val) * TranslatedInnerProduct φ φ y * exp (w * lnd y) ∂Measure.haar = L * LocalZetaFunction.A0 M b φ w) ∧
  ∀ L, LR ∅ (iv g) 1 s L → ∫ y : G k n, LocalZetaFunction.AdelicProductTestFunction ∅ Ψ b (MatrixZetaIntegrals.vec y.valᵀ) * conj (TranslatedInnerProduct φ φ y) * exp (w * lnd y) ∂Measure.haar = L * LocalZetaFunction.B0 ∅ M μ b φ w
def CompactSupportZetaIntegral : Prop := ∀ (𝕜 : Type) [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜] (μ : Measure 𝕜) (ι : Type) [Fintype ι] (n : ℕ) (Ψ : ι → Mx n 𝕜 → ℂ) (m : (ι → GL (Fin n) 𝕜) → ℂ), μ.IsAddHaarMeasure → (∀ i, Cpt (Ψ i)) → (∃ C, ∀ x, ‖m x‖ ≤ C) →
  ∃ C : ℝ, ∀ s, ‖ArchimedeanZetaIntegral₃ μ Ψ m s‖ ≤ C * Real.exp (C * ‖s‖)
def RealGammaFactorsNoZerosFar : Prop := ∀ L : Multiset CharacterEntry, ∃ σ : ℝ, (∀ s : ℂ, σ < s.re → GaussianGammaProductLeft ℝ L s ≠ 0) ∧ ∀ s : ℂ, s.re < -σ → GaussianGammaProductRight ℝ L s ≠ 0
def ExistsTestFunctionVanishingSingular : Prop := ∀ (μ : Measure ℝ) (ι : Type) [Fintype ι] (n : ℕ) (β : ι → 𝓢(Mx n ℝ, ℂ)), μ.IsAddHaarMeasure → (∀ i, Cpt (β i)) → ∃ (Ψ : ι → 𝓢(Mx n ℝ, ℂ)) (c : ℂ), c ≠ 0 ∧ (∀ i, Cpt (Ψ i)) ∧ (∀ i y, (of y).det = 0 → MatrixFourierTransform₂ μ (Ψ i) y = 0) ∧
  ∀ (m : (ι → GL (Fin n) ℝ) → ℂ) (s : ℂ), ArchimedeanZetaIntegral₃ μ (fun i => MatrixFourierTransform₂ μ (Ψ i)) m s = c * ArchimedeanZetaIntegral₃ μ (fun i => MatrixFourierTransform₂ μ (β i)) m (s + 2)
def RealPlaceTestFunctionsExist : Prop := ∀ (μ : Measure ℝ) (ι : Type) [Fintype ι] (n : ℕ) (L : ι → List CharacterEntry) (m : (ι → GL (Fin n) ℝ) → ℂ), IsSelfDualMeasure μ → Continuous m → (∃ C, ∀ x, ‖m x‖ ≤ C) → (∀ i, GG μ (MonoidHom.mulSingle (fun _ : ι => GL (Fin n) ℝ) i) (L i) m) → m 1 ≠ 0 →
  ∃ Ψ : ι → 𝓢(Mx n ℝ, ℂ), (∀ i, Cpt (Ψ i)) ∧ (∀ i y, (of y).det = 0 → MatrixFourierTransform₂ μ (Ψ i) y = 0) ∧ ∃ s, ArchimedeanZetaIntegral₃ μ (fun i => Ψ i) m s ≠ 0

end GeneralLinearForms.EisensteinSums
