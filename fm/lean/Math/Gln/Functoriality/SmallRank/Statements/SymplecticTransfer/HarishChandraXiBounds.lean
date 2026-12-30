import Gln.Functoriality.SmallRank.Statements.SymplecticTransfer.TestFunctionHypotheses
open MeasureTheory
noncomputable section
namespace WhittakerFunctionals
open SymplecticTransfer AdelicSymplecticBasics
def InXi' (n : ℕ) : Prop :=
  (∃ (C : ℝ) (d : ℕ), ∀ H : Fin n → ℝ, Antitone H → (∀ i, 0 ≤ H i) →
    HarishChandraXi (dgR H) ≤ C * Real.exp (-∑ i : Fin n, ((n : ℝ) - i) * H i) * (1 + ‖H‖) ^ d) ∧
  (∀ ν : Measure (unipotentRadicalSp (wtB n) ℝ), ν.IsHaarMeasure → ∃ (C : ℝ) (d : ℕ), ∀ T : Fin n → ℝ,
    ∫⁻ x, ENNReal.ofReal (HarishChandraXi (x.1 * dgR T) / σR (x.1 * dgR T) ^ d) ∂ν ≤
      ENNReal.ofReal (C * dhalf (dgR T))) ∧
  ∀ μ : Measure (Sp n ℝ), μ.IsHaarMeasure → ∀ ε > (0 : ℝ), Integrable (fun g => HarishChandraXi g ^ (2 + ε)) μ
end WhittakerFunctionals
