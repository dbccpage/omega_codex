import Gln.AnabelianGeometry.Foundations.Statements.FiniteLevel.PointsToLevel
noncomputable section
open Classical Filter Topology
namespace PadicSections.G.FiniteLevelTraceSums.PointsToLevelStatements
open PadicSections.G.FunctionFieldLanglands.LocalSystemEquidistribution
def PositiveDegreeSpanStatement : Prop := ForAllAffineCharts fun ka _ _ _ _ l _ A _ _ _ _ _ _ => ∀ R : FunctionFieldLanglands.LocalSystemEquidistribution.LadicGaloisSystem l A, R.Simple → Submodule.span (PadicAlgCl l) ((fun g => (R.ρ g).val) '' {g | ∃ n, 1 ≤ n ∧ Deg ka g n}) = ⊤
def PairMeanDetectsIsomorphism : Prop := ForAllAffineCharts fun ka kb _ _ _ l _ A _ _ _ a d io => ∀ (R R' : FunctionFieldLanglands.LocalSystemEquidistribution.LadicGaloisSystem l A) (γ : PadicAlgCl l), R.IsNormalizedPureSystem ka kb a → R'.IsNormalizedPureSystem ka kb a → ‖io γ‖ = 1 → ∃ X : Multiset ℂ, (∀ x ∈ X, ‖x‖ = 1) ∧
  Tendsto (fun n : ℕ => io γ ^ n * (∑ᶠ z ∈ RationalPointsOfBasicOpen ka kb a n, io (R.tr n z) * star (io (R'.tr n z))) / ((Nat.card ka : ℂ) ^ n) ^ d - (X.map (· ^ n)).sum) atTop (𝓝 0) ∧
  (1 ∈ X → ∀ n, 1 ≤ n → ∀ z ∈ RationalPointsOfBasicOpen ka kb a n, γ ^ n * R.tr n z = R'.tr n z) ∧ (R = R' → γ = 1 → 1 ∈ X)
def UnitPowerSumVanishing : Prop := ∀ a : ℂ →₀ ℂ, (∀ x ∈ a.support, ‖x‖ = 1) → Tendsto (fun n : ℕ => a.sum fun x b => b * x ^ n) atTop (𝓝 0) → a = 0
def SingleModulusStatement : Prop := ForAllAffineCharts fun ka kb _ _ _ l _ A _ _ _ a d io => ∀ (ι : Type) (J : Finset ι) (R : ι → FunctionFieldLanglands.LocalSystemEquidistribution.LadicGaloisSystem l A) (c γ : ι → PadicAlgCl l) (r : ℝ), 0 < r → (∀ i ∈ J, (R i).IsNormalizedPureSystem ka kb a ∧ ‖io (γ i)‖ = r) →
  Tendsto (fun n : ℕ => (∑ᶠ z ∈ RationalPointsOfBasicOpen ka kb a n, ‖io (∑ i ∈ J, c i * γ i ^ n * (R i).tr n z)‖ ^ 2) / (r ^ 2 * (Nat.card ka : ℝ) ^ d) ^ n) atTop (𝓝 0) →
  ∀ n, 1 ≤ n → ∀ z ∈ RationalPointsOfBasicOpen ka kb a n, ∑ i ∈ J, c i * γ i ^ n * (R i).tr n z = 0
def OfJ : Prop := (Mean → PositiveDegreeSpanStatement) ∧ (Pts → Lin → Mean → HomSystemPurityStatement → PositiveDegreeSpanStatement → PairMeanDetectsIsomorphism) ∧ (Pts → PairMeanDetectsIsomorphism → UnitPowerSumVanishing → SingleModulusStatement) ∧ (Pts → Lin → HomSystemPurityStatement → SingleModulusStatement → PurityGeneralLinear.F4)
end PadicSections.G.FiniteLevelTraceSums.PointsToLevelStatements
