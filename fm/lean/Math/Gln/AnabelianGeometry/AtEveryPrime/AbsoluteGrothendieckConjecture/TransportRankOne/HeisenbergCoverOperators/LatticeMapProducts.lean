import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TransportRankOne.HeisenbergCoverOperators.LatticeMapProducts
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.GenusZero.GaussPointClasses

namespace AbsoluteGrothendieck.TransportRankOne.ConvergesOnOpenPolydisc₂
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.GaussFields.LogDerivativeLimits AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights
  AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.FreeProPHodgeTateWeights.B AbsoluteGrothendieck.SenOperatorDepthTwo.E AbsoluteGrothendieck.L0 AbsoluteGrothendieck.TransportRankOne AbsoluteGrothendieck.TransportRankOne.S0

noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem latticeMap_mul₂_atEveryPrime {X : CtxAtEveryPrime p} (M : ModAtEveryPrime X) {a b : X.F} (ha : a ∈ M.V) (hb : b ∈ M.V) :
    M.ab (a * b) = M.ab a + M.ab b := by
  have hP := M.ex.2.2.choose_spec.choose_spec.choose_spec.choose_spec.1
  funext i
  have h1 := (hP.2.2.1 i).2 _ ha _ hb
  try simp only at h1
  rw [Pi.add_apply, h1]

theorem latticeMap_one₂_atEveryPrime {X : CtxAtEveryPrime p} (M : ModAtEveryPrime X) : M.ab 1 = 0 := by
  have h := latticeMap_mul₂_atEveryPrime M (one_mem M.V) (one_mem M.V)
  rw [mul_one] at h
  exact (add_eq_left.1 h.symm)

theorem latticeMap_inv_atEveryPrime {X : CtxAtEveryPrime p} (M : ModAtEveryPrime X) {a : X.F} (ha : a ∈ M.V) : M.ab a⁻¹ = - M.ab a := by
  have h := latticeMap_mul₂_atEveryPrime M ha (inv_mem ha)
  rw [mul_inv_cancel, latticeMap_one₂_atEveryPrime] at h
  exact (neg_eq_of_add_eq_zero_right h.symm).symm

theorem latticeMap_pow_atEveryPrime {X : CtxAtEveryPrime p} (M : ModAtEveryPrime X) {a : X.F} (ha : a ∈ M.V) (n : ℕ) :
    M.ab (a ^ n) = (n : ℤ_[p]) • M.ab a := by
  induction n with
  | zero => rw [pow_zero, latticeMap_one₂_atEveryPrime, Nat.cast_zero, zero_smul]
  | succ n ih => rw [pow_succ, latticeMap_mul₂_atEveryPrime M (pow_mem ha n) ha, ih, Nat.cast_succ, add_smul, one_smul]

theorem ab_comm_atEveryPrime {X : CtxAtEveryPrime p} (M : ModAtEveryPrime X) {a b : X.F} (ha : a ∈ M.V) (hb : b ∈ M.V) :
    M.ab (a * b * a⁻¹ * b⁻¹) = 0 := by
  rw [latticeMap_mul₂_atEveryPrime M (mul_mem (mul_mem ha hb) (inv_mem ha)) (inv_mem hb),
    latticeMap_mul₂_atEveryPrime M (mul_mem ha hb) (inv_mem ha), latticeMap_mul₂_atEveryPrime M ha hb, latticeMap_inv_atEveryPrime M ha, latticeMap_inv_atEveryPrime M hb]
  abel

end

end AbsoluteGrothendieck.TransportRankOne.ConvergesOnOpenPolydisc₂
