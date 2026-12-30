import Gln.AutomorphicForms.GeneralLinear.TemperedEverywhere.Defs

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.FiniteTemperedness
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.AdaptedFunctions

def St_alg : Prop := ∀ r I : ℕ, ∃ d : ℕ, ∀ (E : Type) [AddCommGroup E] [Module ℂ E] [FiniteDimensional ℂ E] (U : Fin r → Module.End ℂ E) (κ : Fin I → Module.End ℂ E), (∀ a b, Commute (U a) (U b)) →
  Submodule.span ℂ {x | ∃ a b, ∃ u ∈ Algebra.adjoin ℂ (Set.range U), x = κ a * u * κ b} = ⊤ → Module.finrank ℂ E ≤ d
def St_rec : Prop := ∀ (k : Type) [Field k] [NumberField k] [AdeleTopologyProperties k] (v : Pl k) (n : ℕ) ϖ t, LabelledPrincipalSeries.IsUniformiserAndLevel v ϖ t → ∃ d : ℕ, ∀ h φ hφ (i : ℕ), 0 < i → i ≤ n → ∃ p : ℂ[X], p.Monic ∧ p.natDegree = d ∧
  ∀ c : k, c = 1 ∨ c = -1 → ∀ w ∈ LocalFunctionSpan v c ⟨n, h, φ, hφ⟩ t, ∀ κ ∈ KO v n, ∀ l : Fin n → ℤ, (∀ a b : Fin n, a.val + 1 = i → b.val = i → l b ≤ l a) →
    ∑ j ∈ Finset.range (d + 1), p.coeff j * w (dg (fun a => ϖ ^ l a) * blockScalarDiagonal i ϖ ^ j * κ) = 0
def RecurrenceSequenceGrowth : Prop := ∀ D : ℕ, ∃ C : ℝ, ∀ (r : ℝ) (c : ℤ → ℂ) (k₀ : ℤ) (p : ℂ[X]), 0 < r → p.Monic → p.natDegree = D → (∀ j ≥ k₀, ∑ i ∈ Finset.range (D + 1), p.coeff i * c (j + i) = 0) → EventuallyRecurrentNoZeroInDisc r c →
  ∀ j : ℕ, (‖c (k₀ + j)‖ * r ^ j) ^ 2 ≤ C * ((j : ℝ) + 1) ^ (2 * D) * ∑ i ∈ Finset.range D, (‖c (k₀ + i)‖ * r ^ i) ^ 2
def St_42 : Prop := ∀ (k : Type) [Field k] [NumberField k] [AdeleTopologyProperties k] (v : Pl k) (m : ℕ) (h : 0 < m) ϖ t, LabelledPrincipalSeries.IsUniformiserAndLevel v ϖ t → ∃ (k₀ : ℤ) (D : ℕ) (C : ℝ), ∀ φ hφ, ∀ w ∈ LocalFunctionSpan v 1 ⟨m + 1, m.succ_pos, φ, hφ⟩ t,
  (∀ (l : Fin m → ℤ), ∀ κ ∈ KO v m, w (up m.le_succ (dg (fun a => ϖ ^ l a) * κ)) ≠ 0 → k₀ ≤ ∑ a, l a) ∧ ∀ φ' hφ', ∀ w' ∈ LocalFunctionSpan v (-1) ⟨m, h, φ', hφ'⟩ t, EventuallyRecurrentNoZeroInDisc √(q v) (AdaptedFunctions.cf v ϖ w w') →
    ∀ j : ℕ, ‖AdaptedFunctions.cf v ϖ w w' (k₀ + j)‖ ^ 2 * q v ^ j ≤ C * ((j : ℝ) + 1) ^ (2 * D) * ∑ i ∈ Finset.range D, ‖AdaptedFunctions.cf v ϖ w w' (k₀ + i)‖ ^ 2
def LevelVectorSumOfSimpleVectors : Prop := ∀ (k : Type) [Field k] [NumberField k] [AdeleTopologyProperties k] (v : Pl k) (f : Form k) φ M, InCuspidalClass f φ → ‖pv v M.val‖ ≤ 1 → Lev {v} M φ → ∃ (N : ℕ) (ψ : Fin N → G k f.n → ℂ), φ = ∑ r, ψ r ∧
  ∀ r, InCuspidalClass f (ψ r) ∧ LocalZetaFunction.IsSimpleVector v M (ψ r) ∧ ∀ c : k, c ≠ 0 → ∃ w κ, GammaMultiplicativity.WhittakerFactorsAtPlace₂ v c (ψ r) w κ
def LocalFunctionalEquationTempered : Prop := ∀ (k : Type) [Field k] [NumberField k] [AdeleTopologyProperties k] (v : Pl k) (m : ℕ) (h : 0 < m) ϖ φ₀ hφ φ₀' hφ' φ φ' w κ w' κ' (μ : GL (Fin (m + 1)) (v.adicCompletion k) →₀ ℂ), Unif v ϖ → WPr k → Rb k 0 →
  Form.IsTemperedAtAlmostAllPlaces ⟨m + 1, m.succ_pos, φ₀, hφ⟩ → Form.IsTemperedAtAlmostAllPlaces ⟨m, h, φ₀', hφ'⟩ → InCuspidalClass ⟨m + 1, m.succ_pos, φ₀, hφ⟩ φ → InCuspidalClass ⟨m, h, φ₀', hφ'⟩ φ' → GammaMultiplicativity.WhittakerFactorsAtPlace₂ v 1 φ w κ → GammaMultiplicativity.WhittakerFactorsAtPlace₂ v (-1) φ' w' κ' →
  HasCompactSupportModUnipotent (fun x : GL (Fin m) _ => act μ w (GammaMultiplicativity.th (up m.le_succ x))) → EventuallyRecurrentNoZeroInDisc √(q v) (AdaptedFunctions.cf v ϖ (act μ w) w')
def St_good : Prop := ∀ (k : Type) [Field k] [NumberField k] [AdeleTopologyProperties k] (v : Pl k) (m : ℕ) φ₀ hφ φ w κ (μ : GL (Fin (m + 1)) (v.adicCompletion k) →₀ ℂ), 0 < m → WPr k → Rb k 0 → HasIwahoriTypePlaces k m →
  Form.IsTemperedAtAlmostAllPlaces ⟨m + 1, m.succ_pos, φ₀, hφ⟩ → InCuspidalClass ⟨m + 1, m.succ_pos, φ₀, hφ⟩ φ → GammaMultiplicativity.WhittakerFactorsAtPlace₂ v 1 φ w κ → HasCompactSupportModUnipotent (fun x : GL (Fin m) _ => act μ w (GammaMultiplicativity.th (up m.le_succ x))) → HasTemperedWhittakerBound v (act μ w)
def St_ptF : Prop := ∀ (k : Type) [Field k] [NumberField k] [AdeleTopologyProperties k] (v : Pl k) (m : ℕ) φ₀ hφ, (0 < m → ∀ φ w κ (μ : GL (Fin (m + 1)) (v.adicCompletion k) →₀ ℂ), InCuspidalClass ⟨m + 1, m.succ_pos, φ₀, hφ⟩ φ → GammaMultiplicativity.WhittakerFactorsAtPlace₂ v 1 φ w κ →
  HasCompactSupportModUnipotent (fun x : GL (Fin m) _ => act μ w (GammaMultiplicativity.th (up m.le_succ x))) → HasTemperedWhittakerBound v (act μ w)) → PtF v φ₀ hφ
def St_coef : Prop := ∀ (k : Type) [Field k] [NumberField k] [AdeleTopologyProperties k] (v : Pl k) (m : ℕ) φ₀ hφ ψ Ξ (c : GL (Fin (m + 1)) (v.adicCompletion k) → ℂ), PtF v φ₀ hφ → InCuspidalClass ⟨m + 1, m.succ_pos, φ₀, hφ⟩ ψ → HarishChandraFunctionProperties 1 Ξ →
  (∀ μ : GL (Fin (m + 1)) (v.adicCompletion k) →₀ ℂ, LocalZetaFunction.aJ v μ ψ = 0 → μ.sum (fun x a => a * c x) = 0) → {x | ∀ h, c (x * h) = c h} ∈ 𝓝 1 → AdaptedFunctions.XiB Ξ c
def St_endF : Prop := ∀ (k : Type) [Field k] [NumberField k] [AdeleTopologyProperties k] (v : Pl k) (m : ℕ) φ₀ hφ ψ, PtF v φ₀ hφ → InCuspidalClass ⟨m + 1, m.succ_pos, φ₀, hφ⟩ ψ → HasAlmostSquareIntegrableCoefficient (finitePlaceEmbedding v) ψ ∧
  ∀ φ (u : ℝ) (i : ℕ) (c : ℂ), IsCuspForm φ → IsPositiveScalarInvariant (ClassicalMaassForms.tw u φ) → IsPositiveScalarInvariant (ClassicalMaassForms.tw u ψ) → ip (ClassicalMaassForms.tw u φ) (ClassicalMaassForms.tw u ψ) ≠ 0 → i ≤ m + 1 → IsUOperatorEigenfunction v i φ c → ‖c‖ ≤ √(q v) ^ (i * (m + 1 - i))

end GeneralLinearForms.FiniteTemperedness
