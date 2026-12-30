import Gln.AutomorphicForms.GeneralLinear.JacquetShalikaBound.ParsevalUnfolding

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate BoundedContinuousFunction ContDiff ENNReal Matrix.Norms.Operator Topology

noncomputable section
namespace GeneralLinearForms.JacquetShalikaBound
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions

open GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.MirabolicExpansion GeneralLinearForms.SmoothVectors₃ GeneralLinearForms.RankinSelbergIntegrals
def SmallDeterminantPartPole : Prop := ∀ (k : Type) [Field k] [NumberField k] [AdeleTopologyProperties k] (n : ℕ) η (φ : AdelicBoundedContinuous k n) M F, 0 < n → IsChar η → IsCuspidalFunction₂ φ → (∀ z g, φ (blockScalarDiagonal n z * g) = η z * φ g) → IsModulus₂ Set.univ M → IsBumpVanishingAtZero F →
  ∃ K P : ℝ, (φ ≠ 0 → 0 < ∫ x, F x → 0 < P) ∧ ∀ σ : ℝ, 1 < σ → σ ≤ 2 →
    UnfoldedWhittakerSquareIntegral φ 1 M F {g | lnd g < 0} σ ≤ ENNReal.ofReal (P / (σ - 1) + K) ∧ ENNReal.ofReal (P / (σ - 1) - K) ≤ UnfoldedWhittakerSquareIntegral φ 1 M F {g | lnd g < 0} σ
def LargeDeterminantPartBounded : Prop := ∀ (k : Type) [Field k] [NumberField k] [AdeleTopologyProperties k] (n : ℕ) (φ : AdelicBoundedContinuous k n) M₁ M F, 0 < n → IsInvariantRationalUnipotentFromRow n φ → IsSmoothVector₃ φ → IsIntegralAdele₂ M₁.val → Lev Set.univ M₁ φ → IsModulus₂ Set.univ M → IsBumpVanishingAtZero F →
  ∃ B : ℝ, ∀ σ : ℝ, σ ≤ 2 → UnfoldedWhittakerSquareIntegral φ 1 M F {g | 0 ≤ lnd g} σ ≤ ENNReal.ofReal B
def LocalFactorPieriBound : Prop := ∀ (k : Type) [Field k] [NumberField k] [AdeleTopologyProperties k] (n : ℕ) (φ : AdelicBoundedContinuous k n) (v : Pl k) a D t M F, 0 < n → IsInvariantRationalUnipotentFromRow n φ → Sat v φ a → a.prod ≠ 0 → IsDif D → Base 1 D {v}ᶜ t →
  (∀ i, i.val + 1 = n → t i = 1) → ‖pv v M.val‖ = 1 → co 1 0 φ (dg t) ≠ 0 → IsBumpVanishingAtZero F →
  ∃ s : (Fin n → ℤ) → ℂ, Pieri a s ∧ s 0 = 1 ∧ ∃ C : ℝ, ∀ σ : ℝ, 1 ≤ σ → σ ≤ 2 →
    (∑' j : ℕ, ENNReal.ofReal (‖s (pad n fun _ : Fin 1 => j)‖ ^ 2 / q v ^ (σ * j))) * UnfoldedWhittakerSquareIntegral φ (dg t) M F {g | NK v g} σ ≤
      ENNReal.ofReal C * UnfoldedWhittakerSquareIntegral φ 1 M F Set.univ σ
def IntegralComparisonCuspForm : Prop := ∀ (k : Type) [Field k] [NumberField k] [AdeleTopologyProperties k] (n : ℕ) η (φ : AdelicBoundedContinuous k n) (v : Pl k) a D t M, 0 < n → In η {v}ᶜ (fun _ => a) φ → IsDif D → Base 1 D {v}ᶜ t →
  co 1 0 φ (dg t) ≠ 0 → IsModulus₂ {v}ᶜ M → ∃ (φ₂ : AdelicBoundedContinuous k n) (M₂ : (Ad k)ˣ), IsCuspidalFunction₂ φ₂ ∧ (∀ z g, φ₂ (blockScalarDiagonal n z * g) = η z * φ₂ g) ∧ φ₂ ≠ 0 ∧ IsModulus₂ Set.univ M₂ ∧
    ∀ F σ, UnfoldedWhittakerSquareIntegral φ₂ 1 M₂ F Set.univ σ ≤ UnfoldedWhittakerSquareIntegral φ (dg t) M F {g | NK v g} σ
def SatakeBoundOfPieriSummable : Prop := ∀ (n : ℕ) (a : Multiset ℂ) (s : (Fin n → ℤ) → ℂ) (Q : ℝ), 0 < n → 0 < Q → Pieri a s → s 0 ≠ 0 →
  Summable (fun j : ℕ => ‖s (pad n fun _ : Fin 1 => j)‖ ^ 2 / Q ^ j) → ∀ z ∈ a, ‖z‖ ^ 2 < Q
def SatakeParameterBoundAllNumberFields : Prop := ∀ (k : Type) [Field k] [NumberField k], SatakeSystemBackground.JacquetShalikaSatakeUnitarity k

end GeneralLinearForms.JacquetShalikaBound
