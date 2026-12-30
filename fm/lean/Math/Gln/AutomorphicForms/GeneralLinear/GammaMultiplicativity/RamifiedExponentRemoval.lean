import Gln.AutomorphicForms.GeneralLinear.GammaMultiplicativity.RamifiedFirstRow
import Gln.AutomorphicForms.GeneralLinear.IwahoriForms.LocalCharactersTwists

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.GammaMultiplicativity
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ReductionTheory GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.LocalZetaFunction GeneralLinearForms.RecurrencesAndSeparation GeneralLinearForms.IwahoriForms GeneralLinearForms.LabelledPrincipalSeries

def TwistedOrderGivesRationalSeries : Prop := ∀ (k : Type) [Field k] [NumberField k] [TrivialFieldCondition k] [AdeleTopologyProperties k] (v : Pl k) (μ : Measure (v.adicCompletion k)) [μ.IsAddHaarMeasure] ϖ t (f : Form k) φ (η : CharactersOfLevelTrivialAt v ϖ t) o, IsUniformiserAndLevel v ϖ t → InCuspidalClass f φ → GivesTwistPoleOrders f η o →
  ∃ (c : ℤ → ℂ) (P Q : ℂ[X]), GsX v μ φ η c ∧ P ≠ 0 ∧ Q ≠ 0 ∧ (∀ z : ℂ, z ≠ 0 → o z = (Q.rootMultiplicity z⁻¹ : ℤ) - P.rootMultiplicity z⁻¹) ∧
    ((Q : PowerSeries ℂ) : LaurentSeries ℂ) * ls (fun e => ((q v ^ ((e : ℝ) * (f.n + 1) / 2) : ℝ) : ℂ) * c e) = ((P : PowerSeries ℂ) : LaurentSeries ℂ)
def SeriesScalarsTransferByRelations : Prop := ∀ (k : Type) [Field k] [NumberField k] (v : Pl k) (μ : Measure (v.adicCompletion k)) [μ.IsAddHaarMeasure] ϖ t (n : ℕ) (φ : G k n → ℂ) (F : GL (Fin n) (v.adicCompletion k) → ℂ) (c₀ : CharactersOfLevelTrivialAt v ϖ t → ℤ → ℂ) (t' : v.adicCompletion k), IsUniformiserAndLevel v ϖ t →
  t' ≠ 0 → HasLevelAlong v (finitePlaceEmbedding v) t' φ → (∀ m : GL (Fin n) (v.adicCompletion k) →₀ ℂ, aJ v m φ = 0 → act m F = 0) → (∀ η, GsX v μ φ η (c₀ η)) → RamifiedStageSeries v μ (zero_add n) F c₀
def ExistsRamifiedInitialStage : Prop := ∀ (k : Type) [Field k] [NumberField k] [TrivialFieldCondition k] [AdeleTopologyProperties k] (v : Pl k) (μ : Measure (v.adicCompletion k)) [μ.IsAddHaarMeasure] ϖ t (f : Form k) φ (c₀ : CharactersOfLevelTrivialAt v ϖ t → ℤ → ℂ), IsUniformiserAndLevel v ϖ t → InCuspidalClass f φ → (∀ η, GsX v μ φ η (c₀ η)) →
  ∃ F, RamifiedExponentRemoval v μ φ c₀ 0 f.n (zero_add _) [] F c₀
def CommonEventualRecurrence : Prop := ∀ (k : Type) [Field k] [NumberField k] [TrivialFieldCondition k] [AdeleTopologyProperties k] (v : Pl k) (μ : Measure (v.adicCompletion k)) [μ.IsAddHaarMeasure] ϖ t (f : Form k) φ (c₀ : CharactersOfLevelTrivialAt v ϖ t → ℤ → ℂ) i l h L F c, IsUniformiserAndLevel v ϖ t → InCuspidalClass f φ →
  RamifiedExponentRemoval v μ φ c₀ i (l + 1) h L F c → ∃ p : ℂ[X], p ≠ 0 ∧ ∀ ξ : CharactersOfLevelTrivialAt v ϖ t, EventuallyKilledByShift v μ ξ i F p
def EventualRecurrenceRootRemoval : Prop := ∀ (k : Type) [Field k] [NumberField k] [TrivialFieldCondition k] [AdeleTopologyProperties k] (v : Pl k) (μ : Measure (v.adicCompletion k)) [μ.IsAddHaarMeasure] ϖ t (f : Form k) φ (c₀ : CharactersOfLevelTrivialAt v ϖ t → ℤ → ℂ) i l (h : i + (l + 1) = f.n) L F c (ξ : CharactersOfLevelTrivialAt v ϖ t) (P : ℂ[X]) (ρ : ℂ),
  IsUniformiserAndLevel v ϖ t → InCuspidalClass f φ → RamifiedExponentRemoval v μ φ c₀ i (l + 1) h L F c → ρ ≠ 0 → EventuallyKilledByShift v μ ξ i F (P * (X - C ρ)) → ¬ EventuallyKilledByShift v μ ξ i F P → ∃ F' : GL (Fin f.n) (v.adicCompletion k) → ℂ,
    RamifiedPrincipalType v (i + 1) (L ++ [(ξ, ρ * ((q v ^ (((f.n : ℝ) - 1) / 2 - i) : ℝ) : ℂ))]) F' ∧ F' ≠ 0 ∧ (∀ m : GL (Fin f.n) (v.adicCompletion k) →₀ ℂ, aJ v m φ = 0 → act m F' = 0) ∧ RamifiedStageSeries v μ h F' c
def RamifiedStageStep : Prop := ∀ (k : Type) [Field k] [NumberField k] (v : Pl k) (μ : Measure (v.adicCompletion k)) [μ.IsAddHaarMeasure] ϖ t (n i l : ℕ) (h : i + (l + 1) = n) (h' : i + 1 + l = n) (x : CharactersOfLevelTrivialAt v ϖ t × ℂ) (F' : GL (Fin n) (v.adicCompletion k) → ℂ) (c : CharactersOfLevelTrivialAt v ϖ t → ℤ → ℂ),
  IsUniformiserAndLevel v ϖ t → x.2 ≠ 0 → F' ≠ 0 → (∃ t' : v.adicCompletion k, t' ≠ 0 ∧ HasLevelAlong v (MonoidHom.id _) t' F') → (∀ (r : Blk (l + 1) 1 → v.adicCompletion k) g, F' (lo h (uni r) * g) = F' g) →
  (∀ τ g, F' (ai n i τ * g) = cx v x.1.1 τ * chU v [x.2] 0 τ * ((‖τ.val‖ ^ (((n : ℝ) - 1) / 2 - i) : ℝ) : ℂ) * F' g) → RamifiedStageSeries v μ h F' c →
  ∃ c' : CharactersOfLevelTrivialAt v ϖ t → ℤ → ℂ, RamifiedStageSeries v μ h' F' c' ∧ ∀ η, ∃ (C : ℂ) (a : ℤ), C ≠ 0 ∧
    ls (fun e => ((q v ^ ((e : ℝ) * (l + 1 + 1) / 2) : ℝ) : ℂ) * c η e) = HahnSeries.single a C * characterInvGammaFactor v η x * ls fun e => ((q v ^ ((e : ℝ) * (l + 1) / 2) : ℝ) : ℂ) * c' η e
def NextStageTransformationLaws : Prop := ∀ (k : Type) [Field k] [NumberField k] (v : Pl k) ϖ t (n i l : ℕ) (h : i + (l + 1) = n) (L : List (CharactersOfLevelTrivialAt v ϖ t × ℂ)) (x : CharactersOfLevelTrivialAt v ϖ t × ℂ) (F' : GL (Fin n) (v.adicCompletion k) → ℂ), RamifiedPrincipalType v (i + 1) (L ++ [x]) F' →
  (∀ (r : Blk (l + 1) 1 → v.adicCompletion k) g, F' (lo h (uni r) * g) = F' g) ∧ ∀ τ g, F' (ai n i τ * g) = cx v x.1.1 τ * chU v [x.2] 0 τ * ((‖τ.val‖ ^ (((n : ℝ) - 1) / 2 - i) : ℝ) : ℂ) * F' g
def St_inR : Prop := ∀ (k : Type) [Field k] [NumberField k] (v : Pl k) ϖ t (n i l : ℕ) (h : i + (l + 1) = n) (L : List (CharactersOfLevelTrivialAt v ϖ t × ℂ)) (F' : GL (Fin n) (v.adicCompletion k) → ℂ), L.length = n → Ind (chL L) F' →
  (∀ (r : Blk (l + 1) 1 → v.adicCompletion k) g, F' (lo h (uni r) * g) = F' g) ∧ ∀ τ g, F' (ai n i τ * g) = cx v (L.getD i (1, 1)).1.1 τ * chU v [(L.getD i (1, 1)).2] 0 τ * ((‖τ.val‖ ^ (((n : ℝ) - 1) / 2 - i) : ℝ) : ℂ) * F' g
def EventualVanishingOfCoefficients : Prop := ∀ (k : Type) [Field k] [NumberField k] [TrivialFieldCondition k] [AdeleTopologyProperties k] (v : Pl k) (μ : Measure (v.adicCompletion k)) [μ.IsAddHaarMeasure] ϖ t (f : Form k) φ (c₀ : CharactersOfLevelTrivialAt v ϖ t → ℤ → ℂ) i l h L F c (η : CharactersOfLevelTrivialAt v ϖ t), IsUniformiserAndLevel v ϖ t → InCuspidalClass f φ →
  RamifiedExponentRemoval v μ φ c₀ i (l + 1) h L F c → (∀ g, ∃ k₀, ∀ j ≥ k₀, torusCharacterCoeff v μ η i F g j = 0) → ∃ e₁ : ℤ, ∀ e > e₁, c η e = 0
def RankZeroCoefficientsVanish : Prop := ∀ (k : Type) [Field k] [NumberField k] (v : Pl k) (μ : Measure (v.adicCompletion k)) [μ.IsAddHaarMeasure] ϖ t (n i : ℕ) (h : i + 0 = n) (F : GL (Fin n) (v.adicCompletion k) → ℂ) (c : CharactersOfLevelTrivialAt v ϖ t → ℤ → ℂ), F ≠ 0 → RamifiedStageSeries v μ h F c →
  ∀ η, ∀ e ≠ 0, c η e = 0
def FinalStagePrincipalSeriesRelations : Prop := ∀ (k : Type) [Field k] [NumberField k] [TrivialFieldCondition k] [AdeleTopologyProperties k] (v : Pl k) (μ : Measure (v.adicCompletion k)) [μ.IsAddHaarMeasure] ϖ t (f : Form k) φ M (c₀ : CharactersOfLevelTrivialAt v ϖ t → ℤ → ℂ) h L F c, IsUniformiserAndLevel v ϖ t → InCuspidalClass f φ → ‖pv v M.val‖ ≤ 1 → IsSimpleVector v M φ →
  RamifiedExponentRemoval v μ φ c₀ f.n 0 h L F c → HasFullPrincipalSeriesRelations f L
def PenultimateStageCentralCharacter : Prop := ∀ (k : Type) [Field k] [NumberField k] [TrivialFieldCondition k] [AdeleTopologyProperties k] (v : Pl k) (μ : Measure (v.adicCompletion k)) [μ.IsAddHaarMeasure] ϖ t (f : Form k) φ (c₀ : CharactersOfLevelTrivialAt v ϖ t → ℤ → ℂ) i h L F c, IsUniformiserAndLevel v ϖ t → InCuspidalClass f φ →
  (∀ x : (v.adicCompletion k)ˣ, ‖x.val - 1‖ ≤ ‖t‖ → ∀ y, φ (y * finitePlaceEmbedding v (blockScalarDiagonal f.n x)) = φ y) → RamifiedExponentRemoval v μ φ c₀ i 1 h L F c → ∃ ξ : CharactersOfLevelTrivialAt v ϖ t, ¬ ∀ g, ∃ k₀, ∀ j ≥ k₀, torusCharacterCoeff v μ ξ i F g j = 0
def SimpleVectorKeepsCentralInvariance : Prop := ∀ (k : Type) [Field k] [NumberField k] [TrivialFieldCondition k] [AdeleTopologyProperties k] (v : Pl k) (f : Form k), Eigen f → ∃ φ M, InCuspidalClass f φ ∧ ‖pv v M.val‖ ≤ 1 ∧ IsSimpleVector v M φ ∧
  ∀ x : (v.adicCompletion k)ˣ, (∀ y, f.φ (y * finitePlaceEmbedding v (blockScalarDiagonal f.n x)) = f.φ y) → ∀ y, φ (y * finitePlaceEmbedding v (blockScalarDiagonal f.n x)) = φ y
def RamifiedFactorProductOverList : Prop := ∀ (k : Type) [Field k] [NumberField k] (v : Pl k) ϖ t (L : List (CharactersOfLevelTrivialAt v ϖ t × ℂ)) (η : CharactersOfLevelTrivialAt v ϖ t), (L.map (characterInvGammaFactor v η)).prod = (((L.filter fun x => x.1 = η).map Prod.snd).map (invGammaLaurentSeries (q v))).prod ∧
  ∀ z : ℂ, ((L.filter fun x => x.1 = η).map Prod.snd).count z = L.count (η, z)
def PolynomialQuotientOrderConstantCase : Prop := ∀ (q₀ : ℝ) (P Q : ℂ[X]) (α : List ℂ) (G : LaurentSeries ℂ) (c' : ℤ → ℂ) (C : ℂ) (a : ℤ), 1 < q₀ → P ≠ 0 → Q ≠ 0 → (0 : ℂ) ∉ α → C ≠ 0 → (∀ e ≠ 0, c' e = 0) → ((Q : PowerSeries ℂ) : LaurentSeries ℂ) * G = ((P : PowerSeries ℂ) : LaurentSeries ℂ) →
  G = HahnSeries.single a C * (α.map (invGammaLaurentSeries q₀)).prod * ls c' → ∀ t ≠ 0, (Q.rootMultiplicity t⁻¹ : ℤ) - P.rootMultiplicity t⁻¹ = (α.count t : ℤ) - α.count (t / q₀)

end GeneralLinearForms.GammaMultiplicativity
