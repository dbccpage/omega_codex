import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AllJets.SenExponential.TranslationProduct
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.AllJets.SenExponential.CyclotomicLogarithm
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.RankOneSenTheory.AbelRelation.TorsionValues.WeightZero.DiscApproximation

namespace AbsoluteGrothendieck.DepthThreeToAllJets.SenExponential
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.AbelRelationTateTwists.AbelRelation₅ AbsoluteGrothendieck.SenOperatorDepthTwo.Top Filter Topology

noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem hasDerivAt_polyTranslationMatrix_padicLogLimit_atEveryPrime (hp : 2 ≤ p) (ε : ℂ_[p]) (a b : ℕ) :
    HasDerivAt (fun x => polyTranslationMatrix (ε * padicLogLimit p x) a b) (ε * polyDerivativeMatrix p a b) 1 := by
  have h1 : HasDerivAt (fun s : ℂ_[p] => polyTranslationMatrix s a b) (polyDerivativeMatrix p a b) 0 := by
    have h2 : ((b - a : ℕ) : ℂ_[p]) * 0 ^ (b - a - 1) * (b.choose a : ℂ_[p]) = polyDerivativeMatrix p a b := by
      unfold polyDerivativeMatrix
      split_ifs with h
      · subst h; simp
      · rcases le_or_gt b a with h' | h'
        · rw [Nat.sub_eq_zero_of_le h']; simp
        · rw [zero_pow (by omega)]; simp
    exact h2 ▸ (hasDerivAt_pow (b - a) (0 : ℂ_[p])).mul_const _
  have h3 := h1.comp_of_eq 1 ((hasDerivAt_padicLogLimit_one_atEveryPrime p hp).const_mul ε) (by rw [padicLogLimit_one_atEveryPrime hp, mul_zero])
  rw [mul_one, mul_comm] at h3
  exact h3

end

end AbsoluteGrothendieck.DepthThreeToAllJets.SenExponential
