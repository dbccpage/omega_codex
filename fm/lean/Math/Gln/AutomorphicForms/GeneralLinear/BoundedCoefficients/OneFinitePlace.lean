import Gln.AutomorphicForms.GeneralLinear.Background.BoundsEveryFinitePlace
import Gln.AutomorphicForms.GeneralLinear.TemperedEverywhere.Statement

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.BoundedCoefficients
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.AdaptedFunctions

section
variable {K : Type} [NormedField K] {m : ℕ}
def nd (g : GL (Fin (m + 1)) K) : ℝ := (∑ a, ∑ b, ‖g.val a b‖) ^ (m + 1) / ‖g.val.det‖
structure MajorantWithLpBound (d : ℕ) (Ξ : GL (Fin (m + 1)) K → ℝ) : Prop where
  p : HarishChandraFunctionProperties d Ξ
  maj : ∀ (ν : Measure (GL (Fin (m + 1)) K)) (σ : ℝ) (Y : Type) (W : Y → GL (Fin (m + 1)) K → ℂ) Ω, ν.IsHaarMeasure → 0 ≤ σ → (∀ y, NormInvariantUnipotentCentre (W y)) → UniformTorusBound d σ W → IsCompact Ω →
    ∃ C : ℝ, ∀ y g, ∫⁻ z in Ω, ‖W y (z * g)‖ₑ ∂ν ≤ ENNReal.ofReal (C * (Ξ g * nd g ^ (d * σ)))
  lp : ∀ p σ : ℝ, 0 ≤ σ → σ < 1 / 2 → 2 < p * (1 - 2 * σ) → ∀ μ : Measure (GeneralLinearGroup.det : GL (Fin (m + 1)) K →* Kˣ).ker, μ.IsHaarMeasure →
    MemLp (fun h => Ξ h.1 * nd h.1 ^ (d * σ)) (ENNReal.ofReal p) μ
end
section
variable {k : Type} [Field k] [NumberField k] {m : ℕ} (δ : ℝ) (v : Pl k)
def GdD (w : GL (Fin (m + 1)) (v.adicCompletion k) → ℂ) : Prop := ∀ σ : ℝ, δ < σ → ∃ C : ℝ, ∀ t, ∀ κ ∈ KO v m, ‖w (up m.le_succ (dg t * κ))‖ ≤ C * bd 1 σ t
def PtD [AdeleTopologyProperties k] (φ : G k (m + 1) → ℂ) (h : IsCuspForm φ) : Prop := ∀ ψ y, InCuspidalClass ⟨m + 1, m.succ_pos, φ, h⟩ ψ → gv v y = 1 → ∀ σ : ℝ, δ < σ → UniformTorusBound 1 σ fun _ : Unit => AdaptedFunctions.lw v 1 ψ y
end
def ExistsFinitePlaceXiFunction : Prop := ∀ (k : Type) [Field k] [NumberField k] (v : Pl k) (m : ℕ), ∃ Ξ : GL (Fin (m + 1)) (v.adicCompletion k) → ℝ, MajorantWithLpBound 1 Ξ
def St_42 : Prop := ∀ (k : Type) [Field k] [NumberField k] [AdeleTopologyProperties k] (v : Pl k) (m : ℕ) (h : 0 < m) ϖ t (r : ℝ), LabelledPrincipalSeries.IsUniformiserAndLevel v ϖ t → 0 < r → ∃ (k₀ : ℤ) (D : ℕ) (C : ℝ), ∀ φ hφ, ∀ w ∈ LocalFunctionSpan v 1 ⟨m + 1, m.succ_pos, φ, hφ⟩ t,
  (∀ (l : Fin m → ℤ), ∀ κ ∈ KO v m, w (up m.le_succ (dg (fun a => ϖ ^ l a) * κ)) ≠ 0 → k₀ ≤ ∑ a, l a) ∧ ∀ φ' hφ', ∀ w' ∈ LocalFunctionSpan v (-1) ⟨m, h, φ', hφ'⟩ t, EventuallyRecurrentNoZeroInDisc r (AdaptedFunctions.cf v ϖ w w') →
    ∀ j : ℕ, ‖AdaptedFunctions.cf v ϖ w w' (k₀ + j)‖ ^ 2 * r ^ (2 * j) ≤ C * ((j : ℝ) + 1) ^ (2 * D) * ∑ i ∈ Finset.range D, ‖AdaptedFunctions.cf v ϖ w w' (k₀ + i)‖ ^ 2
def LocalFunctionalEquation₂ : Prop := ∀ (k : Type) [Field k] [NumberField k] [AdeleTopologyProperties k] (v : Pl k) (m : ℕ) (h : 0 < m) (δ : ℝ) ϖ φ₀ hφ φ₀' hφ' φ φ' w κ w' κ' (μ : GL (Fin (m + 1)) (v.adicCompletion k) →₀ ℂ), Unif v ϖ → WPr k → WhittakerExponentBound.T1F k →
  Bdd ⟨m + 1, m.succ_pos, φ₀, hφ⟩ δ → Form.IsTemperedAtAlmostAllPlaces ⟨m, h, φ₀', hφ'⟩ → InCuspidalClass ⟨m + 1, m.succ_pos, φ₀, hφ⟩ φ → InCuspidalClass ⟨m, h, φ₀', hφ'⟩ φ' → GammaMultiplicativity.WhittakerFactorsAtPlace₂ v 1 φ w κ → GammaMultiplicativity.WhittakerFactorsAtPlace₂ v (-1) φ' w' κ' →
  HasCompactSupportModUnipotent (fun x : GL (Fin m) _ => act μ w (GammaMultiplicativity.th (up m.le_succ x))) → EventuallyRecurrentNoZeroInDisc (q v ^ (1 / 2 - δ)) (AdaptedFunctions.cf v ϖ (act μ w) w')
def St_good : Prop := ∀ (k : Type) [Field k] [NumberField k] [AdeleTopologyProperties k] (v : Pl k) (m : ℕ) (δ : ℝ) φ₀ hφ φ w κ (μ : GL (Fin (m + 1)) (v.adicCompletion k) →₀ ℂ), 0 < m → WPr k → WhittakerExponentBound.T1F k → HasIwahoriTypePlaces k m →
  Bdd ⟨m + 1, m.succ_pos, φ₀, hφ⟩ δ → InCuspidalClass ⟨m + 1, m.succ_pos, φ₀, hφ⟩ φ → GammaMultiplicativity.WhittakerFactorsAtPlace₂ v 1 φ w κ → HasCompactSupportModUnipotent (fun x : GL (Fin m) _ => act μ w (GammaMultiplicativity.th (up m.le_succ x))) → GdD δ v (act μ w)
def St_ptF : Prop := ∀ (k : Type) [Field k] [NumberField k] [AdeleTopologyProperties k] (v : Pl k) (m : ℕ) (δ : ℝ) φ₀ hφ, (0 < m → ∀ φ w κ (μ : GL (Fin (m + 1)) (v.adicCompletion k) →₀ ℂ), InCuspidalClass ⟨m + 1, m.succ_pos, φ₀, hφ⟩ φ → GammaMultiplicativity.WhittakerFactorsAtPlace₂ v 1 φ w κ →
  HasCompactSupportModUnipotent (fun x : GL (Fin m) _ => act μ w (GammaMultiplicativity.th (up m.le_succ x))) → GdD δ v (act μ w)) → PtD δ v φ₀ hφ
def St_coef : Prop := ∀ (k : Type) [Field k] [NumberField k] [AdeleTopologyProperties k] (v : Pl k) (m : ℕ) (δ : ℝ) φ₀ hφ ψ Ξ (c : GL (Fin (m + 1)) (v.adicCompletion k) → ℂ), 0 ≤ δ → PtD δ v φ₀ hφ → InCuspidalClass ⟨m + 1, m.succ_pos, φ₀, hφ⟩ ψ → MajorantWithLpBound 1 Ξ →
  (∀ μ : GL (Fin (m + 1)) (v.adicCompletion k) →₀ ℂ, LocalZetaFunction.aJ v μ ψ = 0 → μ.sum (fun x a => a * c x) = 0) → {x | ∀ h, c (x * h) = c h} ∈ 𝓝 1 → ∀ σ, δ < σ → ∃ C : ℝ, ∀ h, ‖c h‖ ≤ C * (Ξ h * nd h ^ σ)
def St_end : Prop := ∀ (k : Type) [Field k] [NumberField k] [AdeleTopologyProperties k] (v : Pl k) (m : ℕ) (δ : ℝ) φ₀ hφ ψ, 0 ≤ δ → PtD δ v φ₀ hφ → InCuspidalClass ⟨m + 1, m.succ_pos, φ₀, hφ⟩ ψ → (δ < 1 / 2 → LpAt (2 / (1 - 2 * δ)) (finitePlaceEmbedding v) ψ) ∧
  ∀ (i : ℕ) (c : ℂ), 0 < i → i ≤ m → IsUOperatorEigenfunction v i ψ c → ‖c‖ ≤ √(q v) ^ (i * (m + 1 - i)) * q v ^ ((min i (m + 1 - i) : ℕ) * δ)
def St_bd : Prop := ∀ (k : Type) [Field k] [NumberField k], WPr k → WhittakerExponentBound.T1F k → FinitePlaceBoundOfAlmostEverywhere k
def St_Bd : Prop := LastBd

end GeneralLinearForms.BoundedCoefficients
