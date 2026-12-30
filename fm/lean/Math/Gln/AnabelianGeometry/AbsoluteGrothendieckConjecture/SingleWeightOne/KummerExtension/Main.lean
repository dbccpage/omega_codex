import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SingleWeightOne.KummerExtension.HodgeTateProperty
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SingleWeightOne.KummerExtension.NormAvoidance

noncomputable section

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.KummerCocycleData AbsoluteGrothendieck.MultivariableSenOperator.Stmt

namespace AbsoluteGrothendieck.MultivariableSenOperator.Inst

theorem exists_hodgeTate_lattice_rank_two (p : ℕ) [Fact p.Prime] (hp3 : 3 ≤ p) :
    ∃ (act : padicInertiaSubgroup p →* (padicRationalSpace p (1 + 1) ≃ₗ[ℚ_[p]] padicRationalSpace p (1 + 1)))
      (c0 : padicRationalSpace p (1 + 1) →+ ℂ_[p]) (up : Fin 1 → (padicRationalSpace p (1 + 1) →+ ℂ_[p])),
      isHodgeTateLatticeAction p 1 act c0 up :=
  ⟨_, _, _, hodgeTate_kummer_extension p hp3⟩

def kummerExtPeriodNormEq : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (hp3 : 3 ≤ p), ‖kummerExtPeriod p hp3‖ = (p : ℝ) ^ ((p : ℝ) / ((p : ℝ) - 1))

theorem avoidsOmegaPowers_kummerExtPeriod_iff_ne_three (p : ℕ) [Fact p.Prime] (hp3 : 3 ≤ p)
    (hD : ‖kummerExtPeriod p hp3‖ = (p : ℝ) ^ ((p : ℝ) / ((p : ℝ) - 1))) :
    AvoidsExpRadiusMulPrimePowers p 1 (cocycleExtLinearForm (kummerExtPeriod p hp3)) ↔ p ≠ 3 :=
  avoidsOmegaPowers_iff_ne_three hp3 _ hD

theorem exists_hodgeTate_avoidsOmegaPowers (hD : kummerExtPeriodNormEq) (p : ℕ) [Fact p.Prime] (hp5 : 5 ≤ p) :
    ∃ (act : padicInertiaSubgroup p →* (padicRationalSpace p (1 + 1) ≃ₗ[ℚ_[p]] padicRationalSpace p (1 + 1)))
      (c0 : padicRationalSpace p (1 + 1) →+ ℂ_[p]) (up : Fin 1 → (padicRationalSpace p (1 + 1) →+ ℂ_[p])),
      isHodgeTateLatticeAction p 1 act c0 up ∧ AvoidsExpRadiusMulPrimePowers p 1 c0 := by
  have hp3 : 3 ≤ p := by omega
  exact ⟨_, _, _, hodgeTate_kummer_extension p hp3, (avoidsOmegaPowers_kummerExtPeriod_iff_ne_three p hp3 (hD p hp3)).2 (by omega)⟩

theorem not_avoidsOmegaPowers_kummer_three (hD : kummerExtPeriodNormEq) [Fact (Nat.Prime 3)] :
    ¬ AvoidsExpRadiusMulPrimePowers 3 1 (cocycleExtLinearForm (kummerExtPeriod 3 le_rfl)) := fun h =>
  (avoidsOmegaPowers_kummerExtPeriod_iff_ne_three 3 le_rfl (hD 3 le_rfl)).1 h rfl

end AbsoluteGrothendieck.MultivariableSenOperator.Inst
