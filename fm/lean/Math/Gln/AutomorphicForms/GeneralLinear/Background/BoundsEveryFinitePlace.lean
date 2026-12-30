import Gln.AutomorphicForms.GeneralLinear.Background.TemperedEveryPlace

open NumberField IsDedekindDomain MeasureTheory Matrix Filter RamanujanSelberg

noncomputable section
namespace GeneralLinearForms.SatakeSystemBackground

section
variable {F : Type} [Field F] [NumberField F]
def LpAt (p₀ : ℝ) {n : ℕ} {k : Type} [Field k] [TopologicalSpace k] (j : GL (Fin n) k →* G F n) (φ : G F n → ℂ) : Prop :=
  ∃ μ : Measure (G F n ⧸ RationalTimesCentre F n), IsProbabilityMeasure μ ∧ SMulInvariantMeasure (G F n) _ μ ∧
    ∀ ν : Measure (GeneralLinearGroup.det : GL (Fin n) k →* kˣ).ker, ν.IsHaarMeasure → ∀ p : ℝ, p₀ < p →
      MemLp (fun h => ∫ y, φ (y.out⁻¹ * j h.1) * star (φ y.out⁻¹) ∂μ) (ENNReal.ofReal p) ν
def BdF (f : Form F) (δ : ℝ) : Prop := ∀ v : Pl F,
  (δ < 1 / 2 → ∃ ψ : G F f.n → ℂ, IsCuspForm ψ ∧ (∀ᶠ u in cofinite, ∀ a, Sat u f.φ a → Sat u ψ a) ∧ LpAt (2 / (1 - 2 * δ)) (finitePlaceEmbedding v) ψ) ∧ (∀ a, Sat v f.φ a → ∀ z ∈ a, ‖z‖ ≤ q v ^ δ) ∧
  ∀ i c, 0 < i → i < f.n → IsUOperatorEigenfunction v i f.φ c → ‖c‖ ≤ √(q v) ^ (i * (f.n - i)) * q v ^ ((min i (f.n - i) : ℕ) * δ)
end
def FinitePlaceBoundOfAlmostEverywhere (k : Type) [Field k] [NumberField k] : Prop := ∀ (f : Form k) (δ : ℝ), (Bdd f δ ∨ ∀ g : Form k, g.n = f.n → Eigen g → Bdd g δ) → BdF f δ

def LastBd : Prop := (∀ (k : Type) [Field k] [NumberField k], WPr k → (∀ v : Pl k, FirstUEigenvalueBound v) → FinitePlaceBoundOfAlmostEverywhere k) ∧
  (LiftsAndProducts → PrimeInduction → ∀ (k : Type) [Field k] [NumberField k], Reach k → FinitePlaceBoundOfAlmostEverywhere k) ∧
  (LiftsAndProducts → FieldsBelow.TransfersInClass (fun _ _ _ => True) → ∀ (k : Type) [Field k] [NumberField k], FinitePlaceBoundOfAlmostEverywhere k)

end GeneralLinearForms.SatakeSystemBackground
