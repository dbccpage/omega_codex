import Gln.AutomorphicForms.GeneralLinear.GammaMultiplicativity.TwistedSeriesOrders
import Gln.AutomorphicForms.GeneralLinear.GammaMultiplicativity.FirstRowBlockMatrices

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.GammaMultiplicativity
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ReductionTheory GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.LocalZetaFunction GeneralLinearForms.RecurrencesAndSeparation GeneralLinearForms.IwahoriForms GeneralLinearForms.LabelledPrincipalSeries

variable {k : Type} [Field k] [NumberField k] (v : Pl k) {n : ℕ} {ϖ : (v.adicCompletion k)ˣ} {t : v.adicCompletion k}
def e0 (χ : (v.adicCompletion k)ˣ → ℂ) (x : v.adicCompletion k) : ℂ := if h : x = 0 then 0 else χ (Units.mk0 x h)
def characterInvGammaFactor (η : CharactersOfLevelTrivialAt v ϖ t) (x : CharactersOfLevelTrivialAt v ϖ t × ℂ) : LaurentSeries ℂ := if x.1 = η then invGammaLaurentSeries (q v) x.2 else 1
def auxiliaryLocalDatum₂ (η : CharactersOfLevelTrivialAt v ϖ t) (F : GL (Fin n) (v.adicCompletion k) → ℂ) : GL (Fin n) (v.adicCompletion k) → ℂ := fun g => F g * cx v η.1⁻¹ (GeneralLinearGroup.det g)
def localDetTwist (η : CharactersOfLevelTrivialAt v ϖ t) (φ : G k n → ℂ) : G k n → ℂ := fun g => φ g * cx v η.1⁻¹ (GeneralLinearGroup.det (gv v g))
def torusCharacterCoeff (μ : Measure (v.adicCompletion k)) (ξ : CharactersOfLevelTrivialAt v ϖ t) (i : ℕ) (F : GL (Fin n) (v.adicCompletion k) → ℂ) (g : GL (Fin n) (v.adicCompletion k)) (j : ℕ) : ℂ :=
  (∫ x in {x : v.adicCompletion k | ‖x‖ = 1}, e0 v (fun u => cx v ξ.1⁻¹ u * F (ai n i (ϖ ^ j * u) * g)) x ∂μ) / (μ {x : v.adicCompletion k | ‖x‖ = 1}).toReal
def EventuallyKilledByShift (μ : Measure (v.adicCompletion k)) (ξ : CharactersOfLevelTrivialAt v ϖ t) (i : ℕ) (F : GL (Fin n) (v.adicCompletion k) → ℂ) (p : ℂ[X]) : Prop := ∀ g, ∃ k₀, ∀ j ≥ k₀, auxiliaryTransform p (torusCharacterCoeff v μ ξ i F g) j = 0
def GsX (μ : Measure (v.adicCompletion k)) (φ : G k n → ℂ) (η : CharactersOfLevelTrivialAt v ϖ t) (c : ℤ → ℂ) : Prop := (∃ e₀ : ℤ, ∀ e < e₀, c e = 0) ∧
  ∀ x₀ : GL (Fin n) (v.adicCompletion k), ∀ᶠ R : ℝ in atTop, ∀ (e : ℤ) g, LocalMatrixIntegral μ (finitePlaceEmbedding v) (restrictToDetValuation e (TruncatedTraceCharacter₂ v n R)) (localDetTwist v η fun y => φ (y * finitePlaceEmbedding v x₀)) g = c e * localDetTwist v η (fun y => φ (y * finitePlaceEmbedding v x₀)) g
structure RamifiedPrincipalType (i : ℕ) (L : List (CharactersOfLevelTrivialAt v ϖ t × ℂ)) (F : GL (Fin n) (v.adicCompletion k) → ℂ) : Prop where
  len : L.length = i
  nz : ∀ x ∈ L, x.2 ≠ 0
  ty : ∀ y g, Uni y → F (y * g) = psi (ev v (sup i y)) * F g
  tor : ∀ (τ : Fin n → (v.adicCompletion k)ˣ) g, (∀ j, i ≤ j.val → τ j = 1) → F (dg τ * g) = (∏ j : Fin n, chL L j (τ j) * ((‖(τ j).val‖ ^ (((n : ℝ) - 1) / 2 - j.val) : ℝ) : ℂ)) * F g
  lev : ∃ t' : v.adicCompletion k, t' ≠ 0 ∧ HasLevelAlong v (MonoidHom.id _) t' F
def RamifiedStageSeries (μ : Measure (v.adicCompletion k)) {i l : ℕ} (h : i + l = n) (F : GL (Fin n) (v.adicCompletion k) → ℂ) (c : CharactersOfLevelTrivialAt v ϖ t → ℤ → ℂ) : Prop := ∀ η, (∃ e₀ : ℤ, ∀ e < e₀, c η e = 0) ∧
  ∀ g, ∀ᶠ R : ℝ in atTop, ∀ (e : ℤ) x, LocalMatrixIntegral μ (MonoidHom.id _) (restrictToDetValuation e (TruncatedTraceCharacter₂ v l R)) (NormalizedBlockRestriction v h (auxiliaryLocalDatum₂ v η F) g) x = c η e * NormalizedBlockRestriction v h (auxiliaryLocalDatum₂ v η F) g x
def RamifiedSeriesFactorisation (n l : ℕ) (L : List (CharactersOfLevelTrivialAt v ϖ t × ℂ)) (c₀ c : CharactersOfLevelTrivialAt v ϖ t → ℤ → ℂ) : Prop := ∀ η, ∃ (C : ℂ) (a : ℤ), C ≠ 0 ∧
  ls (fun e => ((q v ^ ((e : ℝ) * (n + 1) / 2) : ℝ) : ℂ) * c₀ η e) = HahnSeries.single a C * (L.map (characterInvGammaFactor v η)).prod * ls fun e => ((q v ^ ((e : ℝ) * (l + 1) / 2) : ℝ) : ℂ) * c η e
structure RamifiedExponentRemoval (μ : Measure (v.adicCompletion k)) (φ : G k n → ℂ) (c₀ : CharactersOfLevelTrivialAt v ϖ t → ℤ → ℂ) (i l : ℕ) (h : i + l = n) (L : List (CharactersOfLevelTrivialAt v ϖ t × ℂ)) (F : GL (Fin n) (v.adicCompletion k) → ℂ) (c : CharactersOfLevelTrivialAt v ϖ t → ℤ → ℂ) : Prop where
  ty : RamifiedPrincipalType v i L F
  ne : F ≠ 0
  rel : ∀ m : GL (Fin n) (v.adicCompletion k) →₀ ℂ, aJ v m φ = 0 → act m F = 0
  ser : RamifiedStageSeries v μ h F c
  gen : RamifiedSeriesFactorisation v n l L c₀ c

end GeneralLinearForms.GammaMultiplicativity
