import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorBound.Defs
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorBound.GradedPieces.HomogeneousParts
namespace AbsoluteGrothendieck.SenOperatorTraceBound.MagnusGradedPieces
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.MagnusFoxCusps AbsoluteGrothendieck.TruncatedMagnusSeries AbsoluteGrothendieck.TruncatedMagnusSeries.TruncatedSeriesAlgebra AbsoluteGrothendieck.SenOperatorTraceBound
noncomputable section
variable (p : ℕ) [Fact p.Prime]

section
variable {R : ℕ}

theorem ev1_mul0_of_nil0_eq_zero (a z : W0 R 4 → ℂ_[p]) (ha : a emptyWord = 0) (φ : Fin R → ℂ_[p]) :
    ev1 p (truncMul a z) φ = ev1 p a φ * z emptyWord := by
  simp only [ev1, s1, truncMul_apply_one_letter, ha, zero_mul, zero_add, Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem gr_c2_mul (a z : W0 R 4 → ℂ_[p]) (ha : Low p 1 a) (hz : Low p 1 z) (i j : Fin R) :
    truncMul a z (s2 i j) = a (s1 i) * z (s1 j) := by
  simp [truncMul_apply, Finset.sum_range_succ, gr_low_val p ha, gr_low_val p hz]

theorem gr_c3_mul (a z : W0 R 4 → ℂ_[p]) (ha : Low p 1 a) (hz : Low p 2 z) (i j k : Fin R) :
    truncMul a z (s3 i j k) = a (s1 i) * z (s2 j k) := by
  simp [truncMul_apply, Finset.sum_range_succ, gr_low_val p ha, gr_low_val p hz]

theorem gr_c4_mul (a z : W0 R 4 → ℂ_[p]) (ha : Low p 1 a) (hz : Low p 3 z) (i j k l : Fin R) :
    truncMul a z (s4 i j k l) = a (s1 i) * z (s3 j k l) := by
  simp [truncMul_apply, Finset.sum_range_succ, gr_low_val p ha, gr_low_val p hz]

theorem ev2_mul0_of_low (a z : W0 R 4 → ℂ_[p]) (ha : Low p 1 a) (hz : Low p 1 z) (φ ψ : Fin R → ℂ_[p]) :
    ev2 p (truncMul a z) φ ψ = ev1 p a φ * ev1 p z ψ := by
  simp only [ev2, gr_c2_mul p a z ha hz]
  rw [ev1, ev1, Finset.sum_mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

theorem ev3_mul0_of_low (a z : W0 R 4 → ℂ_[p]) (ha : Low p 1 a) (hz : Low p 2 z) (φ ψ χ : Fin R → ℂ_[p]) :
    ev3 p (truncMul a z) φ ψ χ = ev1 p a φ * ev2 p z ψ χ := by
  simp only [ev3, gr_c3_mul p a z ha hz]
  rw [ev1, ev2, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => by ring

theorem ev4_mul0_of_low (a z : W0 R 4 → ℂ_[p]) (ha : Low p 1 a) (hz : Low p 3 z)
    (φ ψ χ ω : Fin R → ℂ_[p]) :
    ev4 p (truncMul a z) φ ψ χ ω = ev1 p a φ * ev3 p z ψ χ ω := by
  simp only [ev4, gr_c4_mul p a z ha hz]
  rw [ev1, ev3, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun l _ => by ring

end
end
end AbsoluteGrothendieck.SenOperatorTraceBound.MagnusGradedPieces
