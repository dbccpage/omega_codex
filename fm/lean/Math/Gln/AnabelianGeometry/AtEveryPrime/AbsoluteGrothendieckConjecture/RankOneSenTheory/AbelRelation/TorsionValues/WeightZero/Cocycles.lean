import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.RankOneSenTheory.AbelRelation.TorsionValues.WeightZero.Cocycles
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.SenDataFromTilt.DifferenceQuotients.Basic

namespace AbsoluteGrothendieck.AbelRelationTateTwists.AbelRelation₅
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.SenDataFromTilt.Arch Filter Topology

noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem exists_mem_norm_cyclotomicChar_sub_one_eq_atEveryPrime (H : Subgroup (padicInertiaSubgroup p)) (hH : IsOpen (H : Set (padicInertiaSubgroup p))) : ∃ (γ : padicInertiaSubgroup p) (l : ℕ), γ ∈ H ∧ 2 ≤ l ∧ ‖inertiaCyclotomicCharVal p γ - 1‖ = (p : ℝ) ^ (-(l : ℤ)) :=
  let ⟨γ, a, _, l, _, b, c⟩ := AbsoluteGrothendieck.SenDataFromTilt.D0.exists_mem_nhds_norm_cyclotomicChar_sub_one_eq_atEveryPrime (Fact.out : p.Prime).two_le H hH Set.univ Filter.univ_mem 0; ⟨γ, l, a, b, c⟩

end

end AbsoluteGrothendieck.AbelRelationTateTwists.AbelRelation₅
