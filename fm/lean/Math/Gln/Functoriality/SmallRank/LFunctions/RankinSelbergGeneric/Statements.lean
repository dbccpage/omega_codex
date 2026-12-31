import Gln.Functoriality.SmallRank.RealGroups.ArchimedeanWhittaker.Defs
import Gln.Functoriality.SmallRank.LFunctions.RankinSelbergUnfolding.EqualRankDuality
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped Classical ComplexConjugate ENNReal
set_option linter.unusedVariables false
noncomputable section
namespace RankinSelbergTheory.GenericDualIntegral
open AutomorphicRepresentationsGL ArchimedeanWhittakerTheory
open AutomorphicComparison (GLv Rp)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (IsArchimedeanUnitriangular psi)
section defs
variable {K : Type} [Field K] [NumberField K] {n m : ℕ}
def DualEulerFactorisation (Q Ψ Ψd : ℂ → ℂ) (Z Zd : Pl K → ℂ → ℂ) : Prop := ∃ (I : ℂ → ℂ) (x₀ : ℝ), Differentiable ℂ I ∧
  ∀ s : ℂ, x₀ < s.re → (∀ a, HasProd (fun v => Z v s) a → I s = Q s * Ψ s * a) ∧
    ∀ a, HasProd (fun v => Zd v s) a → I (1 - s) = Q (1 - s) * Ψd s * a
structure AutomorphicWithWhittakerFactorisation (φ' : G K m → ℂ) (w' : ArchimedeanGL₃ K m → ℂ) (W' : ∀ v : Pl K, GLv (Fin m) v → ℂ) : Prop where
  au : Au φ'
  mg : ∃ r B, HasModerateGrowth₃ r B φ'
  cen : ∃ z : ℂ, ∀ (τ : ℝ) g, φ' (scA (aI τ) * g) = Complex.exp (z * τ) * φ' g
  wk : PartialWhittakerCoefficient (χb K false) 1 φ' = pW w' W'
  wc : Continuous w'
  wN : IsArchimedeanUnipotentEquivariant false w'
  ae : AeS W'
  cont : ∀ v, Continuous (W' v)
  eqv : ∀ v u, SymplecticTransfer.UniT u → ∀ g, W' v (u * g) = ((psi v)⁻¹ (SymplecticTransfer.supA u.val) : ℂ) * W' v g
def wt (w : ArchimedeanGL₃ K m → ℂ) (h : ArchimedeanGL₃ K m) : ℂ := w (ArchimedeanAntidiagonal K m * tI h)
def Base (ν : Measure (ArchimedeanGL₃ K m)) (A B w₀ : ArchimedeanGL₃ K m → ℂ) (x : ℕ → ℝ) : Prop := IsGaugeIntegrable ν A (fun r => x r) ∧ IsGaugeIntegrable ν B (fun _ => ⊥) ∧
  ArchimedeanZetaIntegral ν B (wt w₀) ≠ 0 ∧ ∀ w, Continuous w → IsArchimedeanUnipotentEquivariant false w → Differentiable ℂ (ArchimedeanZetaIntegral ν B (wt w))
end defs
def WhittakerGaugeLowerRank : Prop := ∀ (K : Type) [Field K] [NumberField K] (n m : ℕ) (h : m < n) (ν : Measure (ArchimedeanGL₃ K m)) (φ : G K n → ℂ), 0 < m →
  IsSec ν → IsSmoothBoundedCuspidal φ → ∃ x : ℕ → ℝ, IsGaugeIntegrable ν (fun g => PartialWhittakerCoefficient (χb K true) 1 φ (archimedeanEmbedding h.le g, 1)) fun r => x r
def WhittakerGaugeEqualRank : Prop := ∀ (K : Type) [Field K] [NumberField K] (n : ℕ) (ν : Measure (ArchimedeanGL₃ K n)) (U : Subgroup (GF K n)) φy a z, 0 < n →
  IsSec ν → IsOpen (U : Set (GF K n)) → EqualRankIntegral.Ker U φy a z →
  ∃ x : ℕ → ℝ, IsGaugeIntegrable ν (fun g => PartialWhittakerCoefficient (χb K true) 1 (EqualRankIntegral.AK' φy a) (g, 1)) fun r => x r
def KernelUnfolding : Prop := ∀ (K : Type) [Field K] [NumberField K] (n : ℕ) (μ : Measure (G K n)) DP DN (U : Subgroup (GF K n)) (L r : ℕ),
  0 < n → μ.IsHaarMeasure → IsRationalFundamentalDomain (n - 1) μ DP → IsRationalFundamentalDomain 0 μ DN → IsOpen (U : Set (GF K n)) → 0 < L →
  ∃ σ₀ : ℝ, ∀ s : ℂ, σ₀ < s.re → ∀ φy a z (b : (Fin n → FiniteAdeles₄ K) → ℂ) (Mb : ℝ) (φ₂ : G K n → ℂ) (B₂ : ℝ), EqualRankIntegral.Ker U φy a z →
    EqualRankIntegral.IsBoundedLatticeSupported b L Mb → Au φ₂ → HasModerateGrowth₃ r B₂ φ₂ → ∀ β : Bool,
    IntegrableOn (fun g => PartialWhittakerCoefficient (χb K β) 1 (EqualRankIntegral.AK' φy a) g * PartialWhittakerCoefficient (χb K !β) 1 φ₂ g * EqualRankIntegral.ρE b s g) DN μ ∧
    ∫ y, EqualRankIntegral₂ μ DP (φy y) φ₂ (pureTensor₃ (a y) b) s ∂μI K (Fin n) =
      ∫ g in DN, PartialWhittakerCoefficient (χb K β) 1 (EqualRankIntegral.AK' φy a) g * PartialWhittakerCoefficient (χb K !β) 1 φ₂ g * EqualRankIntegral.ρE b s g ∂μ
def UniformDualIntegralLowerRank : Prop := ∀ (K : Type) [Field K] [NumberField K] (n m : ℕ) (ρ : Cusp K (Fin n)) (w₀ : ArchimedeanGL₃ K m → ℂ), 0 < m → m < n →
  ρ.Unitary → Continuous w₀ → IsArchimedeanUnipotentEquivariant false w₀ → w₀ (ArchimedeanAntidiagonal K m) ≠ 0 → ∃ ν A B x, Base ν A B w₀ x ∧
    ∀ W φ' w' W', Adm true ρ W → AutomorphicWithWhittakerFactorisation φ' w' W' → DualEulerFactorisation 1 (ArchimedeanZetaIntegral ν A w') (ArchimedeanZetaIntegral ν B (wt w')) (fun v => PsiJ (psi v) 0 (W v) (W' v))
      fun v => PsiJ (psi v) (n - m - 1) (SymplecticTransfer.rt (partialLongWeylElement₂ n m v) (tilde (W v))) (tilde (W' v))
def UniformDualIntegralEqualRank : Prop := ∀ (K : Type) [Field K] [NumberField K] (n : ℕ) (ρ : Cusp K (Fin n)) (w₀ : ArchimedeanGL₃ K n → ℂ), 0 < n →
  ρ.Unitary → Continuous w₀ → IsArchimedeanUnipotentEquivariant false w₀ → w₀ (ArchimedeanAntidiagonal K n) ≠ 0 → ∃ ν A B x, Base ν A B w₀ x ∧
    ∀ W φ' w' W' Φ, Adm true ρ W → AutomorphicWithWhittakerFactorisation φ' w' W' → AdmΦ Φ → ∃ c : ℂ, DualEulerFactorisation (fun s => (s - 1 - c) * (s - c)) (ArchimedeanZetaIntegral ν A w')
      (ArchimedeanZetaIntegral ν B (wt w')) (fun v => PsiE (W v) (W' v) (Φ v)) fun v => PsiE (tilde (W v)) (tilde (W' v)) (hat (psi v) (Φ v))
end RankinSelbergTheory.GenericDualIntegral
