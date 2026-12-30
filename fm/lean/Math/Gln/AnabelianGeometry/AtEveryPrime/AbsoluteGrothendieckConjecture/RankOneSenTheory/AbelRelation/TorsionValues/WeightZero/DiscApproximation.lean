import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataFromTilt.CharacteristicP.Theorem
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataFromTilt.DifferenceQuotients.Basic
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.RankOneSenTheory.AbelRelation.TorsionValues.WeightZero.DiscApproximation
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.RankOneSenTheory.AbelRelation.TorsionValues.WeightZero.Logarithm

namespace AbsoluteGrothendieck.AbelRelationTateTwists.AbelRelation₅
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenDataFromTilt.Stmt Filter Topology

noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem padicLogLimit_one_atEveryPrime (hp : 2 ≤ p) : padicLogLimit p 1 = 0 := by
  simpa using norm_padicLogLimit_le_norm_sub_one (1 : ℂ_[p]) (by simp)

theorem padicLogLimit_map_atEveryPrime (hp : 2 ≤ p) (T : ℂ_[p] → ℂ_[p]) {x : ℂ_[p]} (hx : ‖x - 1‖ ≤ (p : ℝ)⁻¹)
    (hTx : ‖T x - 1‖ ≤ (p : ℝ)⁻¹) (hT : ContinuousAt T (padicLogLimit p x))
    (hseq : ∀ k, T (padicLogSeq x k) = padicLogSeq (T x) k) :
    T (padicLogLimit p x) = padicLogLimit p (T x) := by
  have h1 := (hT.tendsto).comp (tendsto_padicLogSeq_atEveryPrime hp x hx)
  have h2 := tendsto_padicLogSeq_atEveryPrime hp (T x) hTx
  refine tendsto_nhds_unique ?_ h2
  refine h1.congr fun k => ?_
  exact hseq k

theorem padicLogLimit_smul_atEveryPrime (hp : 2 ≤ p) (σ : padicInertiaSubgroup p) {x : ℂ_[p]} (hx : ‖x - 1‖ ≤ (p : ℝ)⁻¹) :
    σ • padicLogLimit p x = padicLogLimit p (σ • x) := by
  refine padicLogLimit_map_atEveryPrime hp (fun z => σ • z) hx ?_ ((galoisExtendCompletion_continuous (σ : padicAbsGaloisGroup p)).continuousAt)
    fun k => ?_
  · rw [← inertia_smul_one_padicComplex σ, ← inertia_smul_sub_padicComplex, norm_inertia_smul_padicComplex]; exact hx
  · simp only [padicLogSeq]
    rw [inertia_smul_mul_padicComplex, AbsoluteGrothendieck.SenDataFromTilt.KummerCocycleData.bd_smul_inv, inertia_smul_pow_padicComplex, inertia_smul_natCast_padicComplex,
      inertia_smul_sub_padicComplex, inertia_smul_pow_padicComplex, inertia_smul_one_padicComplex]

end

end AbsoluteGrothendieck.AbelRelationTateTwists.AbelRelation₅
