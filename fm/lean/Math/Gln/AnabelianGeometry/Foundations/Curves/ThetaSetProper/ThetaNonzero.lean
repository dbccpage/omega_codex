import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.NonspecialDivisorExpansions.LocalData

noncomputable section

namespace PadicSections
namespace G
open PadicSections.B PadicSections.O

variable {k F : Type} [Field k] [Field F] [Algebra k F]

def FinPredSucc {p : ℕ} (s : Fin (p - 1)) : Fin p := ⟨(s : ℕ) + 1, by have := s.2; omega⟩

def CoordinateSeriesVector {g p : ℕ} (js : Fin g × Fin p) : MvPowerSeries (Fin g) k :=
  if (js.2 : ℕ) = 0 then MvPowerSeries.X js.1 else 0

def VariablesIdeal₂ (k : Type) [Field k] (g : ℕ) : Ideal (MvPowerSeries (Fin g) k) :=
  Ideal.span (Set.range fun j => MvPowerSeries.X j)

def ColumnsIndependentModVars : Prop :=
  ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [IsAlgClosed k] (p : ℕ) [Fact p.Prime]
    [CharP k p], p ≠ 2 → ∀ g : ℕ, IsFunField k F → IsGenus k F (g : ℤ) → 1 ≤ g →
    ∀ B : HDiv k F, IsReducedNonspecial g B → ∀ t : F, dd (k := k) t ≠ 0 →
    ∀ b c gb a, NonspecialDivisorLocalData p g B t b c gb a →
    ∀ μ : Fin g × Fin (p - 1) → k,
      (∀ js : Fin g × Fin p, ∑ r, μ r * MvPowerSeries.constantCoeff (HPsEnt p js.1 js.2 (a r js.1)) = 0) →
      μ = 0

def ArtinRingVanishing : Prop :=
  JacobsonLogDerivFormula → NilpotentIdealPowerVanishes →
  ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [IsAlgClosed k] (p : ℕ) [Fact p.Prime]
    [CharP k p], p ≠ 2 → ∀ g : ℕ, IsFunField k F → IsGenus k F (g : ℤ) → 1 ≤ g →
    ∀ B : HDiv k F, IsReducedNonspecial g B → ∀ t : F, dd (k := k) t ≠ 0 →
    ∀ b c gb a, NonspecialDivisorLocalData p g B t b c gb a →
    ∀ I : Ideal (MvPowerSeries (Fin g) k), VariablesIdeal₂ k g ^ (p ^ g + 1) ≤ I →
      (∃ σ : Fin g × Fin (p - 1) → MvPowerSeries (Fin g) k,
        (∀ r, MvPowerSeries.constantCoeff (σ r) = 0) ∧
        ∀ js : Fin g × Fin p, CoordinateSeriesVector js - ∑ r, σ r * HPsEnt p js.1 js.2 (a r js.1) ∈ I) →
      VariablesIdeal₂ k g ^ (p ^ g) ≤ I

def PowerSeriesMinorNeZero : Prop :=
  WiebeDetNeZero →
  ∀ (k : Type) [Field k] (g p : ℕ), 2 ≤ p →
  ∀ P : Fin g × Fin (p - 1) → Fin g × Fin p → MvPowerSeries (Fin g) k,
    (∀ μ : Fin g × Fin (p - 1) → k,
      (∀ js, ∑ r, μ r * MvPowerSeries.constantCoeff (P r js) = 0) → μ = 0) →
    (∀ I : Ideal (MvPowerSeries (Fin g) k), VariablesIdeal₂ k g ^ (p ^ g + 1) ≤ I →
      (∃ σ : Fin g × Fin (p - 1) → MvPowerSeries (Fin g) k,
        (∀ r, MvPowerSeries.constantCoeff (σ r) = 0) ∧
        ∀ js : Fin g × Fin p, CoordinateSeriesVector js - ∑ r, σ r * P r js ∈ I) →
      VariablesIdeal₂ k g ^ (p ^ g) ≤ I) →
    (Matrix.of fun (r js : Fin g × Fin (p - 1)) => P r (js.1, FinPredSucc js.2)).det ≠ 0

theorem hTh_of_leaves (hm : ColumnsIndependentModVars) (ha : ArtinRingVanishing) (hl : PowerSeriesMinorNeZero) : ThetaDetNeZero := by
  intro hJ hN hW k F _ _ _ _ p _ _ hp2 g hF hg hg1 B hB t htd b c gb a hD
  have hp : 2 ≤ p := (Fact.out : p.Prime).two_le
  exact hl hW k g p hp (fun r js => HPsEnt p js.1 js.2 (a r js.1))
    (hm k F p hp2 g hF hg hg1 B hB t htd b c gb a hD)
    (ha hJ hN k F p hp2 g hF hg hg1 B hB t htd b c gb a hD)

end G
end PadicSections

end
