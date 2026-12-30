import Gln.Functoriality.Icosahedral.ConverseTheoremStatement
import Gln.Functoriality.SmallRank.RealGroups.ArchimedeanWhittaker.Defs
import Gln.Functoriality.SmallRank.LFunctions.RankinSelberg.EqualRankStatements
import Gln.Functoriality.SmallRank.RealGroups.UnitaryExponents.Statements
import Gln.Functoriality.SmallRank.Statements.CuspForms.Defs
open NumberField Filter MeasureTheory Complex Matrix
open scoped Classical
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace IcosahedralArtin.Cv
open AutomorphicRepresentationsGL hiding WBC
open AutomorphicComparison (GLv)
open LocalHarmonicAnalysis.FlathNumberField (ArchimedeanCompletionProduct)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (IsArchimedeanUnitriangular)
open RankinSelbergTheory (archimedeanEmbedding adI pW Adm Fac ArchimedeanGL₃ IsSec)
open UnitaryConverseTheorem.Cp (IsGaugeBounded dualWhittaker₃)
section one
variable {n : ℕ}
def cjG (b : Bool) : GL (Fin n) ℂ →* GL (Fin n) ℂ := if b then MonoidHom.id _ else GeneralLinearGroup.map (starRingEnd ℂ)
def dC (l : List (Bool × Fin n × Fin n)) (w : GL (Fin n) ℂ → ℂ) : GL (Fin n) ℂ → ℂ :=
  l.foldr (fun p f => RamanujanSelberg.elementaryLieDerivative (cjG p.1) p.2.1 p.2.2 f) w
def torC (x : Fin n → ℝ) : GL (Fin n) ℂ := ⟨diagonal fun i => (Real.exp (x i) : ℂ), diagonal fun i => (Real.exp (-x i) : ℂ),
  by rw [diagonal_mul_diagonal, ← diagonal_one]; congr; ext i; rw [← ofReal_mul, ← Real.exp_add]; simp,
  by rw [diagonal_mul_diagonal, ← diagonal_one]; congr; ext i; rw [← ofReal_mul, ← Real.exp_add]; simp⟩
def complexSharpGauge (ε : ℝ) (N : ℕ) (x : Fin n → ℝ) : ℝ := Real.exp (2 * ∑ i, (((n : ℝ) - 1) / 2 - i.val) * x i) *
  ∏ i : Fin n, ∏ j : Fin n, if j.val = i.val + 1 then Real.exp (ε * |x i - x j|) / (1 + Real.exp (x i - x j)) ^ N else 1
end one
def ComplexSharpGaugeBound : Prop := ∀ (n : ℕ) (ι : Type) (w : ι → GL (Fin n) ℂ → ℂ) (b : Bool) (lam : Bool → Multiset ℂ), (∀ c, ∀ z ∈ lam c, z.re = 0) →
  (∀ a c, RamanujanSelberg.InfAt (cjG c) (w a) (lam c)) → (∀ a u g, SymplecticTransfer.UniT u → w a (u * g) = RankinSelbergTheory.c1 b u * w a g) →
  (∀ l, ∃ C, ∀ a g, ‖dC l (w a) g‖ ≤ C) → ∀ ε > (0 : ℝ), ∀ N, ∃ C, ∀ a x, ‖w a (torC x)‖ ≤ C * complexSharpGauge ε N x
section
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
def HasSharpGauge (W : ArchimedeanGL₃ K n → ℂ) : Prop := ∀ ε > (0 : ℝ), ∀ N, ∃ C, ∀ (x : CP K → Fin n → ℝ) (t κ : ArchimedeanGL₃ K n), (∀ v, t.2 v = torC (x v)) →
  (∀ v, κ.2 v ∈ UnitaryMaximalCompact ℂ (Fin n)) → ‖W (t * κ)‖ ≤ C * ∏ v, complexSharpGauge ε N (x v)
def WhI (b : Bool) (W : ArchimedeanGL₃ K n → ℂ) : Prop := Continuous W ∧ ∀ u, IsArchimedeanUnitriangular u → ∀ g, W (u * g) = RankinSelbergTheory.cb b u * W g
def wtI (N : ℕ) (h : ArchimedeanGL₃ K 2) : ℝ := ∏ v, ((1 + ‖(h.2 v).val 1 0‖ + ‖(h.2 v).val 1 1‖) ^ N)⁻¹
def L2b (ν : Measure (ArchimedeanGL₃ K 2)) (σ : ℝ) (w : ArchimedeanGL₃ K 2 → ℂ) : Prop := ∃ N : ℕ, Integrable (fun h => ‖w h‖ ^ 2 * adI h ^ σ * wtI N h) ν
end
def ForAllTotallyComplexFields (P : ∀ (K : Type) [Field K] [NumberField K], Prop) : Prop := ∀ (K : Type) [Field K] [NumberField K] [IsTotallyComplex K], P K
def G2 : Prop := ForAllTotallyComplexFields fun K _ _ => ∀ (τ : Cusp K (Fin 2)) (w : ArchimedeanGL₃ K 2 → ℂ), τ.Unitary → Continuous w → Fac false τ w →
  ∃ σ : ℝ, 0 < σ ∧ σ < 1 ∧ ∀ ν, IsSec ν → L2b ν σ w ∧ L2b ν σ (TotallyRealFunctoriality.dualWhittakerArchimedean w)
def CauchySchwarzConvergenceZero : Prop := ForAllTotallyComplexFields fun K _ _ => ∀ (W : ArchimedeanGL₃ K 5 → ℂ) (w : ArchimedeanGL₃ K 2 → ℂ) ν (σ : ℝ), IsSec ν → WhI true W → WhI false w → HasSharpGauge W → 0 < σ →
  L2b ν σ w → ∃ M, ContinuesZetaIntegralGL2 ν (σ / 2) (fun h => W (archimedeanEmbedding two_le_five h) * w h) M
def CauchySchwarzConvergenceTwo : Prop := ForAllTotallyComplexFields fun K _ _ => ∀ (l : Measure (Fin 2 → Fin 2 → ArchimedeanCompletionProduct K)) (B : ArchimedeanGL₃ K 5 → ℂ) (w : ArchimedeanGL₃ K 2 → ℂ) ν (σ : ℝ), l.IsAddHaarMeasure →
  IsSec ν → WhI false B → WhI true w → HasSharpGauge B → 0 < σ → L2b ν σ w → ∃ M, ContinuesZetaIntegralGL2 ν (σ / 2) (fun h => ArchMatrixIntegral l B h * w h) M
def InfinitesimalCharacterZeroFamily : Prop := ForAllTotallyComplexFields fun K _ _ => ∀ P : Cusp K (Fin 5), P.Unitary → (∀ τ, P.inf τ = Multiset.replicate 5 0) →
  RankinSelbergTheory.Ind P 0 0 0 0 ∧ ∃ 𝒲 : Set (ArchimedeanGL₃ K 5 → ℂ), (∀ ω : Hecke K, (∀ x, ω.χ (x, 1) = 1) → TotallyRealFunctoriality.WhittakerFamily (n := 4) ω 𝒲) ∧
    ∀ W ∈ 𝒲, Fac true P W ∧ HasSharpGauge W ∧ HasSharpGauge (TotallyRealFunctoriality.dualWhittakerArchimedean W) ∧ WhI false (TotallyRealFunctoriality.dualWhittakerArchimedean W)
def PureTensorGauge : Prop := AllK fun K _ _ => ∀ (P : Cusp K (Fin 5)) (ω : Hecke K) (𝒲 : Set (ArchimedeanGL₃ K 5 → ℂ)), P.Unitary → TotallyRealFunctoriality.WhittakerFamily (n := 4) ω 𝒲 →
  ∀ W ∈ 𝒲, ∀ X, Adm true P X → IsGaugeBounded (n := 4) true (pW W X) ∧ IsGaugeBounded (n := 4) false (dualWhittaker₃ (pW W X))
def FX : Prop := AllK fun K _ _ => ∀ (b : Bool) (φ : GG K 5 → ℂ), RankinSelbergTheory.IsSmoothBoundedCuspidal φ → IsGaugeBounded (n := 4) b (RankinSelbergTheory.PartialWhittakerCoefficient (RankinSelbergTheory.χb K b) 1 φ) →
  UnitaryConverseTheorem.Cp.ser (n := 4) (RankinSelbergTheory.PartialWhittakerCoefficient (RankinSelbergTheory.χb K b) 1 φ) = φ
open CharactersWithLocalConditions
def ArchimedeanEquationOfGlobal : Prop := ∀ (k : Fld) [NumberField k] (l : Measure (Fin 2 → Fin 2 → ArchimedeanCompletionProduct k)), l.IsAddHaarMeasure → ∃ C : ℂ, C ≠ 0 ∧
  ∀ (P : Cusp k (Fin 5)) (τ : Cusp k (Fin 2)) a b (W : ArchimedeanGL₃ k 5 → ℂ) (w : ArchimedeanGL₃ k 2 → ℂ) ν (α : ℝ) M Md, P.Unitary → τ.Unitary → RankinSelbergTheory.Gam P τ a b →
    Continuous W → Continuous w → Fac true P W → Fac false τ w →
    (∀ X, Adm true P X → IsGaugeBounded (n := 4) true (pW W X) ∧ IsGaugeBounded (n := 4) false (dualWhittaker₃ (pW W X))) → IsSec ν → α < 1 / 2 →
    ContinuesZetaIntegralGL2 ν α (fun h => W (archimedeanEmbedding two_le_five h) * w h) M → ContinuesZetaIntegralGL2 ν α (fun h => ArchMatrixIntegral l (TotallyRealFunctoriality.dualWhittakerArchimedean W) h * TotallyRealFunctoriality.dualWhittakerArchimedean w h) Md →
    ∀ s : ℂ, α < s.re → s.re < 1 - α → Md (1 - s) * b s = C * a s * M s
def ExistsCuspFormGL5ZeroInfChar : Prop := ∀ (k : Fld) [NumberField k] [IsCMField k], ∃ P : Cusp k (Fin 5), P.Unitary ∧ ∀ τ, P.inf τ = Multiset.replicate 5 0
def ArchimedeanEquationGL5GL2 : Prop := ∀ (k : Fld) [NumberField k] [IsCMField k] (l : Measure (Fin 2 → Fin 2 → ArchimedeanCompletionProduct k)), l.IsAddHaarMeasure →
  ∃ (𝒲 : Set (ArchimedeanGL₃ k 5 → ℂ)) (C : ℂ), C ≠ 0 ∧ (∀ ω : Hecke k, (∀ x, ω.χ (x, 1) = 1) → TotallyRealFunctoriality.WhittakerFamily (n := 4) ω 𝒲) ∧
    ∀ τ : Cusp k (Fin 2), τ.Unitary → ∃ e u l' z, ∃ α : ℝ, RankinSelbergTheory.Ind τ e u l' z ∧ (∀ v, τ.parC v = Finset.univ.val.map fun i => (l' v i, z v i)) ∧
      0 ≤ α ∧ α < 1 / 2 ∧ ContinuousOn (ArchimedeanWhittakerTheory.TateGammaProduct (n := 5) 0 0 0 e l' (u, z)) {s | α < s.re ∧ s.re < 1 - α} ∧
      ArchFE5 l 𝒲 τ α fun s => C * ArchimedeanWhittakerTheory.TateGammaProduct (n := 5) 0 0 0 e l' (u, z) s
def GL2Reduction : Prop := RankinSelbergTheory.H.PsiConv → G2
def InfinitesimalCharacterZeroFamilyTheorem : Prop := ComplexSharpGaugeBound → InfinitesimalCharacterZeroFamily
def ArchimedeanEquationStatement : Prop := UnitaryConverseTheorem.Cp.Conv → SeriesInvariance → FX
def FunctionalEquationZeroReduction : Prop := UnitaryConverseTheorem.Cp.Conv → PeriodIdentityU → PeriodIdentityV → UnfoldingGL2 → ConvergesFarRightZero → ConvergesFarRightTwo → FX → ArchimedeanEquationOfGlobal
def TArch5 : Prop := ArchimedeanWhittakerTheory.MbX → ExistsCuspFormGL5ZeroInfChar → InfinitesimalCharacterZeroFamily → PureTensorGauge → G2 → CauchySchwarzConvergenceZero → CauchySchwarzConvergenceTwo → ArchimedeanEquationOfGlobal → ArchimedeanEquationGL5GL2
end IcosahedralArtin.Cv
