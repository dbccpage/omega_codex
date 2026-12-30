import Gln.AutomorphicForms.GeneralLinear.ArchimedeanRankinSelberg.Statement
import Gln.AutomorphicForms.GeneralLinear.JacquetFunctionals.FirstRowIntegral
import Gln.AutomorphicForms.GeneralLinear.ArchimedeanWhittakerIntegrals.MellinKernels

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology SchwartzMap

noncomputable section
namespace GeneralLinearForms.ArchimedeanRankinSelberg
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanWhittakerIntegrals

open GeneralLinearForms.JacquetFunctionals

def UnipotentIntegralBound {𝕜 : Type} [RCLike 𝕜] [MeasurableSpace 𝕜] (μ : Measure 𝕜) (n : ℕ) (L : List CharacterEntry) : Prop := ∃ C : ℝ, ∀ f ∈ NormalisedPrincipalSeries (𝕜 := 𝕜) (n := n) L, ∀ B : ℝ, (∀ o, IsUnitaryGL o → ‖f o‖ ≤ B) →
  Integrable (fun x => f (wl n * nN x)) (Measure.pi fun _ => μ) ∧ ∫ x, ‖f (wl n * nN x)‖ ∂(Measure.pi fun _ => μ) ≤ C * B
def eK (n : ℕ) (L : List CharacterEntry) (i : Fin (n + 1)) : ℝ := if i.val < n then (L.getD (n - 1 - i.val) 0).2.re + (n : ℝ) / 2 - i.val else (L.getD n 0).2.re - (n : ℝ) / 2

def St_gram : Prop := ∀ (𝕜 : Type) [RCLike 𝕜] (n : ℕ) (y : GL (Fin n) 𝕜) (t : Fin n → 𝕜ˣ) (o : GL (Fin n) 𝕜) (j : ℕ), Uni y → IsUnitaryGL o →
  (((y * dg t * o).val * (y * dg t * o).val.conjTranspose).submatrix (Subtype.val : {a : Fin n // j ≤ a.val} → Fin n) Subtype.val).det =
    ((∏ a : {a : Fin n // j ≤ a.val}, ‖(t a.1).val‖ ^ 2 : ℝ) : 𝕜)
def IwasawaTorusProductFormula : Prop := ∀ (𝕜 : Type) [RCLike 𝕜] (n : ℕ) (x : Fin n → 𝕜) (y : GL (Fin (n + 1)) 𝕜) (t : Fin (n + 1) → 𝕜ˣ) (o : GL (Fin (n + 1)) 𝕜), Uni y → IsUnitaryGL o →
  sg (n + 1) * ur x = y * dg t * o → ∀ j : Fin (n + 1), ∏ a : {a : Fin (n + 1) // j ≤ a}, ‖(t a.1).val‖ ^ 2 = 1 + ∑ k : {k : Fin n // k.val < j.val}, ‖x k.1‖ ^ 2
def UnipotentIntegralTransformLowerRank : Prop := ∀ (𝕜 : Type) [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜] (μ : Measure 𝕜), μ.IsAddHaarMeasure → ∀ (n : ℕ) (L : List CharacterEntry), ∀ f ∈ NormalisedPrincipalSeries (𝕜 := 𝕜) (n := n + 1) L, ∀ (y : GL (Fin (n + 1)) 𝕜) (t : Fin (n + 1) → 𝕜ˣ) (g : GL (Fin (n + 1)) 𝕜), Uni y →
  ∫⁻ z, ‖f (up (Nat.le_succ n) (wl n * nN z) * (y * dg t * g))‖ₑ ∂(Measure.pi fun _ => μ) =
    ENNReal.ofReal (∏ i, md (t i).val ^ eK n L i) * ∫⁻ z, ‖f (up (Nat.le_succ n) (wl n * nN z) * g)‖ₑ ∂(Measure.pi fun _ => μ)
def St_beta : Prop := ∀ (𝕜 : Type) [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜] (μ : Measure 𝕜), μ.IsAddHaarMeasure → ∀ c : ℝ, c < -(dd 𝕜 : ℝ) / 2 → ∃ K : ℝ, 0 < K ∧ ∀ A : ℝ, 0 < A →
  Integrable (fun x : 𝕜 => (A + ‖x‖ ^ 2) ^ c) μ ∧ ∫ x : 𝕜, (A + ‖x‖ ^ 2) ^ c ∂μ = K * A ^ (c + (dd 𝕜 : ℝ) / 2)
def St_nest : Prop := ∀ (𝕜 : Type) [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜] (μ : Measure 𝕜), μ.IsAddHaarMeasure → ∀ (n : ℕ) (c : Fin n → ℝ), (∀ j : Fin n, ∑ k : {k : Fin n // j ≤ k}, c k.1 < -((n : ℝ) - j.val) * (dd 𝕜 : ℝ) / 2) →
  Integrable (fun x : Fin n → 𝕜 => ∏ j : Fin n, (1 + ∑ k : {k : Fin n // k ≤ j}, ‖x k.1‖ ^ 2) ^ c j) (Measure.pi fun _ => μ)
def UnipotentConvergenceRankStep : Prop := ∀ (𝕜 : Type) [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜] (μ : Measure 𝕜), μ.IsAddHaarMeasure → ∀ (n : ℕ) (L : List CharacterEntry), L.length = n + 1 → L.Pairwise (fun x y => y.2.re < x.2.re) → UnipotentIntegralBound μ n L → UnipotentIntegralBound μ (n + 1) L

end GeneralLinearForms.ArchimedeanRankinSelberg
