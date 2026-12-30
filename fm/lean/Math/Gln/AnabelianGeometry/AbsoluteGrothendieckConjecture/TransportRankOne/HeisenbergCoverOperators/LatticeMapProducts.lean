import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TransportRankOne.HeisenbergCoverOperators.SenMatrixSplitting

namespace AbsoluteGrothendieck.TransportRankOne.ConvergesOnOpenPolydisc₂
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.GaussFields.LogDerivativeLimits AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights
  AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.FreeProPHodgeTateWeights.B AbsoluteGrothendieck.SenOperatorDepthTwo.E AbsoluteGrothendieck.L0 AbsoluteGrothendieck.TransportRankOne AbsoluteGrothendieck.TransportRankOne.S0
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem vecMulVec_mul_eq_vecMul {A : Type} [CommRing A] {R : ℕ} (m δ : Fin R → A) (B : Matrix (Fin R) (Fin R) A) :
    Matrix.vecMulVec m δ * B = Matrix.vecMulVec m (Matrix.vecMul δ B) := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.vecMul, dotProduct, Finset.mul_sum, mul_assoc]

theorem mul_vecMulVec_eq_mulVec {A : Type} [CommRing A] {R : ℕ} (m δ : Fin R → A) (B : Matrix (Fin R) (Fin R) A) :
    B * Matrix.vecMulVec m δ = Matrix.vecMulVec (B.mulVec m) δ := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.mulVec, dotProduct, Finset.sum_mul, mul_assoc]

theorem vecMulVec_add_vecMulVec {A : Type} [CommRing A] {R : ℕ} (m m' δ : Fin R → A) :
    Matrix.vecMulVec m δ + Matrix.vecMulVec m' δ = Matrix.vecMulVec (m + m') δ := by
  ext i j
  simp only [Matrix.add_apply, Matrix.vecMulVec_apply, Pi.add_apply, add_mul]

theorem smul_vecMulVec_eq {A : Type} [CommRing A] {R : ℕ} (s : A) (m δ : Fin R → A) :
    s • Matrix.vecMulVec m δ = Matrix.vecMulVec (s • m) δ := by
  ext i j
  simp only [Matrix.smul_apply, Matrix.vecMulVec_apply, Pi.smul_apply, smul_eq_mul, mul_assoc]

theorem latticeMap_mul₂ {X : Ctx p} (M : Mod X) {a b : X.F} (ha : a ∈ M.V) (hb : b ∈ M.V) :
    M.ab (a * b) = M.ab a + M.ab b := by
  have hP := M.ex.2.2.choose_spec.choose_spec.choose_spec.choose_spec.1
  funext i
  have h1 := (hP.2.2.1 i).2 _ ha _ hb
  try simp only at h1
  rw [Pi.add_apply, h1]

theorem latticeMap_one₂ {X : Ctx p} (M : Mod X) : M.ab 1 = 0 := by
  have h := latticeMap_mul₂ M (one_mem M.V) (one_mem M.V)
  rw [mul_one] at h
  exact (add_eq_left.1 h.symm)

theorem latticeMap_inv {X : Ctx p} (M : Mod X) {a : X.F} (ha : a ∈ M.V) : M.ab a⁻¹ = - M.ab a := by
  have h := latticeMap_mul₂ M ha (inv_mem ha)
  rw [mul_inv_cancel, latticeMap_one₂] at h
  exact (neg_eq_of_add_eq_zero_right h.symm).symm

theorem latticeMap_pow {X : Ctx p} (M : Mod X) {a : X.F} (ha : a ∈ M.V) (n : ℕ) :
    M.ab (a ^ n) = (n : ℤ_[p]) • M.ab a := by
  induction n with
  | zero => rw [pow_zero, latticeMap_one₂, Nat.cast_zero, zero_smul]
  | succ n ih => rw [pow_succ, latticeMap_mul₂ M (pow_mem ha n) ha, ih, Nat.cast_succ, add_smul, one_smul]

theorem ab_comm {X : Ctx p} (M : Mod X) {a b : X.F} (ha : a ∈ M.V) (hb : b ∈ M.V) :
    M.ab (a * b * a⁻¹ * b⁻¹) = 0 := by
  rw [latticeMap_mul₂ M (mul_mem (mul_mem ha hb) (inv_mem ha)) (inv_mem hb),
    latticeMap_mul₂ M (mul_mem ha hb) (inv_mem ha), latticeMap_mul₂ M ha hb, latticeMap_inv M ha, latticeMap_inv M hb]
  abel

end
end AbsoluteGrothendieck.TransportRankOne.ConvergesOnOpenPolydisc₂
