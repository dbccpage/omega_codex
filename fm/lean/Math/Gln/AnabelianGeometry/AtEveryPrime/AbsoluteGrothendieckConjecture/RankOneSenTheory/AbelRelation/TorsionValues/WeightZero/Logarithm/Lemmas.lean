import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.RankOneSenTheory.AbelRelation.TorsionValues.WeightZero.Logarithm.Lemmas

namespace AbsoluteGrothendieck.AbelRelationTateTwists.AbelRelation₅
open Filter Topology

noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem norm_one_add_pow_prime_sub_linear_term_le (u : ℂ_[p]) (hu : ‖u‖ ≤ 1) : ‖(1 + u) ^ p - 1 - (p : ℂ_[p]) * u‖ ≤ ‖u‖ ^ 2 := by
  obtain ⟨q, hq⟩ : ∃ q, p = q + 2 := ⟨p - 2, by have := (Fact.out : p.Prime).two_le; omega⟩
  have key := one_add_pow_sub_linear_eq_sum_choose (p := p) u q
  rw [← hq] at key
  rw [key]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun i _ => ?_
  rw [norm_mul, norm_pow]
  exact (mul_le_of_le_one_right (by positivity) (IsUltrametricDist.norm_natCast_le_one _ _)).trans (pow_le_pow_of_le_one (norm_nonneg _) hu (by omega))

end

end AbsoluteGrothendieck.AbelRelationTateTwists.AbelRelation₅
