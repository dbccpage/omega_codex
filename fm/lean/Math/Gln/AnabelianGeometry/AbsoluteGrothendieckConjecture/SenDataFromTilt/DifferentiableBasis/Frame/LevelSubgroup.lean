import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataFromTilt.DifferentiableBasis.Frame.PowerSeriesInvariance
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataFromTilt.DifferentiableBasis.MatrixPower.ScalarDerivative

namespace AbsoluteGrothendieck.SenDataFromTilt.Claim

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.BoundedMatrices AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.SenDataFromTilt.Arch Filter
  Topology

noncomputable section

variable {p : ℕ} [Fact p.Prime]

theorem cyclotomicCharValue_mul (σ τ : baseGaloisGroup p) : cyclotomicCharValue p (σ * τ) = cyclotomicCharValue p σ * cyclotomicCharValue p τ := by
  show ((inertiaCyclotomicChar p (σ * τ) : ℤ_[p]ˣ) : ℤ_[p]) = _
  rw [map_mul, Units.val_mul]

theorem norm_cyclotomicCharValue (σ : baseGaloisGroup p) : ‖cyclotomicCharValue p σ‖ = 1 := PadicInt.norm_units _

def levelSubgroupOf (H' : Subgroup (baseGaloisGroup p)) (L : ℕ) : Subgroup (baseGaloisGroup p) where
  carrier := {σ | σ ∈ H' ∧ ‖cyclotomicCharValue p σ - 1‖ ≤ (p : ℝ) ^ (-(L : ℤ))}
  mul_mem' := by
    rintro σ τ ⟨hσ, hσL⟩ ⟨hτ, hτL⟩
    refine ⟨H'.mul_mem hσ hτ, ?_⟩
    have e : cyclotomicCharValue p (σ * τ) - 1 =
        cyclotomicCharValue p σ * (cyclotomicCharValue p τ - 1) + (cyclotomicCharValue p σ - 1) := by
      rw [cyclotomicCharValue_mul]; ring
    rw [e]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ hσL)
    rw [norm_mul, norm_cyclotomicCharValue, one_mul]; exact hτL
  one_mem' := by
    refine ⟨H'.one_mem, ?_⟩
    have : cyclotomicCharValue p (1 : baseGaloisGroup p) = 1 := by
      show ((inertiaCyclotomicChar p 1 : ℤ_[p]ˣ) : ℤ_[p]) = 1
      rw [map_one, Units.val_one]
    rw [this, sub_self, norm_zero]; positivity
  inv_mem' := by
    rintro σ ⟨hσ, hσL⟩
    refine ⟨H'.inv_mem hσ, ?_⟩
    have e1 : cyclotomicCharValue p σ⁻¹ * cyclotomicCharValue p σ = 1 := by
      rw [← cyclotomicCharValue_mul, inv_mul_cancel]
      show ((inertiaCyclotomicChar p 1 : ℤ_[p]ˣ) : ℤ_[p]) = 1
      rw [map_one, Units.val_one]
    have e : cyclotomicCharValue p σ⁻¹ - 1 = -(cyclotomicCharValue p σ⁻¹ * (cyclotomicCharValue p σ - 1)) := by
      rw [mul_sub, e1]; ring
    rw [e, norm_neg, norm_mul, norm_cyclotomicCharValue, one_mul]; exact hσL

theorem levelSubgroupOf_mem {H' : Subgroup (baseGaloisGroup p)} {L : ℕ} {σ : baseGaloisGroup p} :
    σ ∈ levelSubgroupOf H' L ↔ σ ∈ H' ∧ ‖cyclotomicCharValue p σ - 1‖ ≤ (p : ℝ) ^ (-(L : ℤ)) := Iff.rfl

theorem levelSubgroupOf_open {H' : Subgroup (baseGaloisGroup p)} (hH' : IsOpen (H' : Set (baseGaloisGroup p))) (L : ℕ) :
    IsOpen ((levelSubgroupOf H' L : Subgroup (baseGaloisGroup p)) : Set (baseGaloisGroup p)) := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hb : IsOpen (Metric.closedBall (1 : ℤ_[p]) ((p : ℝ) ^ (-(L : ℤ)))) :=
    IsUltrametricDist.isOpen_closedBall _ (by positivity)
  have hc : Continuous fun σ : baseGaloisGroup p => cyclotomicCharValue p σ := inertiaCyclotomicChar_cont
  have : ((levelSubgroupOf H' L : Subgroup (baseGaloisGroup p)) : Set (baseGaloisGroup p)) =
      (H' : Set (baseGaloisGroup p)) ∩ (fun σ => cyclotomicCharValue p σ) ⁻¹' Metric.closedBall 1 ((p : ℝ) ^ (-(L : ℤ))) := by
    ext σ; simp [levelSubgroupOf_mem, dist_eq_norm]
  rw [this]
  exact hH'.inter (hb.preimage hc)

end

end AbsoluteGrothendieck.SenDataFromTilt.Claim
