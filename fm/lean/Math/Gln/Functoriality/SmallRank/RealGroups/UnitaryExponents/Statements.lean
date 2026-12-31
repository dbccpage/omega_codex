import Gln.Functoriality.SmallRank.LFunctions.RankinSelberg.EqualRankStatements
import Gln.Functoriality.SmallRank.RealGroups.LanglandsClassification.Main
import Gln.Functoriality.SmallRank.AutomorphicForms.WhittakerFunctions.Factorisation
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped Classical ComplexConjugate InnerProductSpace ENNReal
set_option linter.unusedVariables false
noncomputable section
namespace RankinSelbergTheory.H
open AutomorphicRepresentationsGL AutomorphicRepresentationsGL.BadulescuRenardClassification SymplecticTransfer LocalHarmonicAnalysis.NumberFieldFlath
open LocalHarmonicAnalysis.FlathNumberField (ArchimedeanCompletionProduct AdeleRingProduct φK adelicMatrixHom₂ jG)
def UnitaryExponentBoundComplexPlaces : Prop := ∀ (K : Type) [Field K] [NumberField K] (n : ℕ) (π : Cusp K (Fin n)), 0 < n → π.Unitary →
  ∀ w φ, HasComplexParameter (jC w) π.1 φ → ∀ a ∈ φ, |a.2.re| < 1 / 2
def Low : Prop := ∀ (n : ℕ) (A : URep (LocalHarmonicAnalysis.Lr.G ℂ n)) (a : A.E) (p : Fin n → ℤ × ℂ) (j : ℕ), a ≠ 0 →
  Antitone (fun i => (p i).2.re) →
  Maps (MonoidHom.id _) (Submodule.span ℂ (principalSeriesKFinite fun i => chC (p i).1 (p i).2)) (LocalHarmonicAnalysis.Lr.MatrixCoefficientModule A a) →
  LocalHarmonicAnalysis.Lr.Brk (fun i => (p i).2.re) j → 0 < j → j < n →
  ∃ (u v : A.E) (L : ℝ), u ∈ KFiniteVectorSpace A ∧ v ∈ KFiniteVectorSpace A ∧ 0 < L ∧
    Tendsto (fun t : ℝ => t ^ (-((j : ℝ) * (n - j) - 2 * LocalHarmonicAnalysis.Lr.L.sj j (fun i => (p i).2.re))) *
      ‖⟪u, A.ρ (LocalHarmonicAnalysis.Lr.L.at' ℂ n j t) v⟫_ℂ‖) (𝓝[>] 0) (𝓝 L)
def nw {K : Type} [Field K] [NumberField K] {n : ℕ} (w : CP K) (x : AdelicRowVector K (Fin n)) : ℝ := ∑ i, ‖(x i).1.2 w‖ ^ 2
def Off {K : Type} [Field K] [NumberField K] {n : ℕ} (w : CP K) (x x' : AdelicRowVector K (Fin n)) : Prop :=
  ∀ i, (x i).1.1 = (x' i).1.1 ∧ (∀ v, v ≠ w → (x i).1.2 v = (x' i).1.2 v) ∧ (x i).2 = (x' i).2
def GoodΦ {K : Type} [Field K] [NumberField K] {n : ℕ} (w : CP K) (Φ : AdelicRowVector K (Fin n) → ℂ) : Prop :=
  RapidDecayWithFourier Φ ∧ (∀ x, (Φ x).im = 0 ∧ 0 ≤ (Φ x).re) ∧ FT Φ 0 ≠ 0 ∧
    ∃ (Φw : ℝ → ℝ) (Φ' : AdelicRowVector K (Fin n) → ℝ), Measurable Φw ∧ Measurable Φ' ∧ (∀ r, 0 ≤ Φw r) ∧ (∀ x, 0 ≤ Φ' x) ∧
      (∀ x x', Off w x x' → Φ' x = Φ' x') ∧ ∀ x, Φ x = (Φw (nw w x) * Φ' x : ℝ)
def HasProductWhittakerFunction {K : Type} [Field K] [NumberField K] {n : ℕ} (π : Cusp K (Fin n)) (φ : G K n → ℂ) : Prop :=
  φ ∈ π.1 ∧ IsSmoothBoundedCuspidal φ ∧ ∃ (w : ArchimedeanGL₃ K n → ℂ) (W : ∀ v : Pl K, AutomorphicComparison.GLv (Fin n) v → ℂ), Continuous w ∧ Adm true π W ∧
    PartialWhittakerCoefficient (χb K true) 1 φ = pW w W
def hw {K : Type} [Field K] [NumberField K] {n : ℕ} (w : CP K) (τ : ℝ) (g : G K n) : ℝ :=
  (‖(g.1.2 w).val.det‖ ^ 2) ^ τ * nw w (lr g) ^ (-(n : ℝ) * τ)
def PsiConv : Prop := ∀ (K : Type) [Field K] [NumberField K] (n : ℕ) (π : Cusp K (Fin n)) (w : CP K), 0 < n → π.Unitary →
  ∃ Φ : AdelicRowVector K (Fin n) → ℂ, GoodΦ w Φ ∧ ∀ (μ : Measure (G K n)) DN, μ.IsHaarMeasure → IsRationalFundamentalDomain 0 μ DN →
    ∀ φ, HasProductWhittakerFunction π φ → ∃ ε C : ℝ, 0 < ε ∧ ∀ σ τ : ℝ, 1 < σ → σ ≤ 2 → |τ| ≤ ε →
      ENNReal.ofReal (σ - 1) * ∫⁻ g in DN, ‖PartialWhittakerCoefficient (χb K true) 1 φ g‖ₑ ^ 2 * ‖Φ (lr g)‖ₑ * ENNReal.ofReal (ad g ^ σ * adI g.1 ^ τ) ∂μ
        ≤ ENNReal.ofReal C
def L2PairingResidueBound : Prop := ∀ (K : Type) [Field K] [NumberField K] (n : ℕ) (π : Cusp K (Fin n)), 0 < n → π.Unitary →
  ∀ (μ : Measure (G K n)) DN (μ₁ : Measure (G1 K (Fin n))) D₁, μ.IsHaarMeasure → IsRationalFundamentalDomain 0 μ DN → μ₁.IsHaarMeasure →
    SymplecticTransfer.IsSubgroupFundamentalDomain (Γ1 K (Fin n)) D₁ μ₁ → ∃ c : ℝ, 0 < c ∧ ∀ (φ φ' : G K n → ℂ) (Φ : AdelicRowVector K (Fin n) → ℂ) (B δ : ℝ), φ ∈ π.1 → φ' ∈ π.1 →
      IsSmoothBoundedCuspidal φ → IsSmoothBoundedCuspidal φ' → RapidDecayWithFourier Φ → 0 ≤ B → 0 < δ → (∀ σ : ℝ, 1 < σ → σ ≤ 1 + δ → ENNReal.ofReal (σ - 1) * ∫⁻ g in DN, ‖PartialWhittakerCoefficient (χb K true) 1 φ g‖ₑ *
        ‖PartialWhittakerCoefficient (χb K true) 1 φ' g‖ₑ * ‖Φ (lr g)‖ₑ * ENNReal.ofReal (ad g ^ σ) ∂μ ≤ ENNReal.ofReal B) →
      ‖∫ g in D₁, φ g.1 * conj (φ' g.1) ∂μ₁‖ * ‖FT Φ 0‖ ≤ c * B
def KFiniteMajorantComplexPlace : Prop := ∀ (K : Type) [Field K] [NumberField K] (n : ℕ) (w : CP K) (f : G K n → ℂ), Continuous f →
  IsRightTranslationFinite ((jC w) '' (UnitaryMaximalCompact ℂ (Fin n) : Set _)) f → ∃ C : ℝ, ∀ g,
    ‖f g‖ ^ 2 ≤ C * ∫ k : LocalHarmonicAnalysis.Lr.MaximalCompactGL ℂ n, ‖f (g * jC w k.1)‖ ^ 2 ∂LocalHarmonicAnalysis.Lr.hm (LocalHarmonicAnalysis.Lr.MaximalCompactGL ℂ n)
def CoefSpan : Prop := ∀ (K : Type) [Field K] [NumberField K] (n : ℕ) (π : Cusp K (Fin n)) (w : CP K) (D : LocalHarmonicAnalysis.NumberFieldFlath.Dat π)
  (h : D.s.re = 0) (A : URep (LocalHarmonicAnalysis.Lr.G ℂ n)) (μ₁ : Measure (G1 K (Fin n))) D₁, 0 < n → π.Unitary → μ₁.IsHaarMeasure →
  SymplecticTransfer.IsSubgroupFundamentalDomain (Γ1 K (Fin n)) D₁ μ₁ → LocalHarmonicAnalysis.BoundedIntertwiners A (LocalHarmonicAnalysis.ur (RankinSelbergTheory.WhittakerModels.tE D h)) (jC w) ≠ ⊥ → ∀ u ∈ KFiniteVectorSpace A, ∀ v ∈ KFiniteVectorSpace A,
    ∃ (m : ℕ) (c : Fin m → ℂ) (φ φ' : Fin m → G K n → ℂ), (∀ i, φ i ∈ Submodule.span ℂ {φ | HasProductWhittakerFunction π φ} ∧
      φ' i ∈ Submodule.span ℂ {φ | HasProductWhittakerFunction π φ} ∧ IsSmoothBoundedCuspidal (φ i) ∧ IsSmoothBoundedCuspidal (φ' i) ∧ IsRightTranslationFinite ((jC w) '' (UnitaryMaximalCompact ℂ (Fin n) : Set _)) (φ i) ∧
      IsRightTranslationFinite ((jC w) '' (UnitaryMaximalCompact ℂ (Fin n) : Set _)) (φ' i)) ∧
    ∀ g, ⟪u, A.ρ g v⟫_ℂ = ∑ i, c i * ∫ x in D₁, φ i (x.1 * jC w g) * conj (φ' i x.1) ∂μ₁
def Up : Prop := ∀ (K : Type) [Field K] [NumberField K] (n : ℕ) (π : Cusp K (Fin n)) (w : CP K), 0 < n → π.Unitary →
  ∀ (μ₁ : Measure (G1 K (Fin n))) D₁, μ₁.IsHaarMeasure → SymplecticTransfer.IsSubgroupFundamentalDomain (Γ1 K (Fin n)) D₁ μ₁ →
    ∀ φ φ', φ ∈ Submodule.span ℂ {φ | HasProductWhittakerFunction π φ} → φ' ∈ Submodule.span ℂ {φ | HasProductWhittakerFunction π φ} → IsSmoothBoundedCuspidal φ → IsSmoothBoundedCuspidal φ' → IsRightTranslationFinite ((jC w) '' (UnitaryMaximalCompact ℂ (Fin n) : Set _)) φ →
      IsRightTranslationFinite ((jC w) '' (UnitaryMaximalCompact ℂ (Fin n) : Set _)) φ' → ∀ j, 0 < j → j < n → ∃ ε C : ℝ, 0 < ε ∧ ∀ t : ℝ, 0 < t → t ≤ 1 →
        ‖∫ g in D₁, φ (g.1 * jC w (LocalHarmonicAnalysis.Lr.L.at' ℂ n j t)) * conj (φ' g.1) ∂μ₁‖ ≤ C * t ^ ((j : ℝ) * (n - j) - (1 - ε) * j)
def Glue : Prop := Low → Up → CoefSpan → RankinSelbergTheory.WhittakerModels.ScOf → UnitaryExponentBoundComplexPlaces
end RankinSelbergTheory.H
