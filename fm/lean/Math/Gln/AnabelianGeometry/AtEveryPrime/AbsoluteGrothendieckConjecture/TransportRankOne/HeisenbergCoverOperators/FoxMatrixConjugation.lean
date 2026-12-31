import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TransportRankOne.HeisenbergCoverOperators.FoxMatrixConjugation
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TransportRankOne.HeisenbergCoverOperators.LatticeMapPullback
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TransportRankOne.HeisenbergCoverOperators.LatticeMapProducts
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TransportRankOne.HeisenbergCoverOperators.PullbackFormsIndependent
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TransportRankOne.HeisenbergCoverOperators.ReductionStatements
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TransportRankOne.PolydiscTransport.BasisDerivative

namespace AbsoluteGrothendieck.TransportRankOne.ConvergesOnOpenPolydisc₂
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.GaussFields.LogDerivativeLimits AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights
  AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.FreeProPHodgeTateWeights.B AbsoluteGrothendieck.SenOperatorDepthTwo.E AbsoluteGrothendieck.L0 AbsoluteGrothendieck.TransportRankOne AbsoluteGrothendieck.TransportRankOne.S0 AbsoluteGrothendieck.TransportRankOne.Tra

noncomputable section
variable {p : ℕ} [Fact p.Prime]

def conjugationFoxMatrixAtEveryPrime {X : CtxAtEveryPrime p} (M : ModAtEveryPrime X) (g : X.F) : Matrix (Fin M.R) (Fin M.R) (padicIntMvPowerSeries p M.h) :=
  Matrix.of fun r1 r => M.D (g * (M.b r : X.F) * g⁻¹) r1

theorem eq_conjugationFoxMatrix_atEveryPrime {X : CtxAtEveryPrime p} (M : ModAtEveryPrime X) {act c up U} (hD : DataAtEveryPrime p M act c up U) (y : SymAtEveryPrime M M) {g : X.F}
    (hy : y.Conj g) (Φ : Matrix (Fin M.R) (Fin M.R) (padicIntMvPowerSeries p M.h))
    (h : ∀ v ∈ M.V, M.D (y.φ v) = Φ.mulVec fun r => psh p (latticeMapMatrix₂ p y.q) (M.D v r)) : Φ = conjugationFoxMatrixAtEveryPrime M g := by
  refine Matrix.ext fun i r => ?_
  have h1 := congrFun (h _ (M.b r).2) i
  rw [foxDerivation_basis_eq_single₂_atEveryPrime M act c up U hD r, psh_single, Matrix.mulVec_single_one, hy.2 _ (M.b r).2] at h1
  exact h1.symm

theorem Phi_in_atEveryPrime {X : CtxAtEveryPrime p} (M : ModAtEveryPrime X) {act c up U} (hD : DataAtEveryPrime p M act c up U) {g : X.F} (hg : g ∈ M.V) :
    conjugationFoxMatrixAtEveryPrime M g = th p (M.ab g) • (1 : Matrix (Fin M.R) (Fin M.R) (padicIntMvPowerSeries p M.h)) -
      Matrix.vecMulVec (M.D g) fun r => th p (delAtEveryPrime p M r) - 1 := by
  have hF : ∀ v ∈ M.V, ∀ y ∈ M.V, M.D (v * y) = M.D v + th p (M.ab v) • M.D y := hD.2.1.1
  have h1 : M.D 1 = 0 := by
    have := hF 1 (one_mem _) 1 (one_mem _)
    rw [mul_one, latticeMap_one₂_atEveryPrime, show th p (0 : M.B) = 1 from AbsoluteGrothendieck.TransportRankOne.Pair.th_zero_eq_one, one_smul] at this
    exact add_eq_left.1 this.symm
  have h2 := hF g hg _ (inv_mem hg)
  rw [mul_inv_cancel, h1] at h2
  refine Matrix.ext fun i r => ?_
  have h3 := hF g hg _ (mul_mem (M.b r).2 (inv_mem hg))
  rw [hF _ (M.b r).2 _ (inv_mem hg), foxDerivation_basis_eq_single₂_atEveryPrime M act c up U hD r, ← mul_assoc] at h3
  have h4 := congrFun h3 i
  have h5 := congrFun h2 i
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, Pi.single_apply] at h4 h5
  simp only [conjugationFoxMatrixAtEveryPrime, Matrix.of_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
    Matrix.vecMulVec_apply, smul_eq_mul, delAtEveryPrime]
  rw [h4]
  linear_combination (-(th p (M.ab (M.b r : X.F)))) * h5

theorem exists_map_th_del_sub_one_ne_zero_atEveryPrime (hC : ClassesOfPointAtEveryPrime p) {X : CtxAtEveryPrime p} {M M' : ModAtEveryPrime X} (z : PtAtEveryPrime M) (k' : ℕ) (π : M'.B →ₗ[ℤ_[p]] M.B)
    (hV : M.IsModPowerKernel k' M'.V) (hπ : ∀ w ∈ M'.V, M.ab w = π (M'.ab w)) (J : padicIntMvPowerSeries p M'.h →+* PowerSeries z.G.CC)
    (s : M'.B → z.G.CC) (hJ : ∀ a, J (th p a) = PowerSeries.C (s a) * es (z.β (π a)))
    (hd : ∀ v ∈ M'.V, dZ p (delAtEveryPrime p M') (M'.D v) = th p (M'.ab v) - 1) :
    ∃ i0, J (th p (delAtEveryPrime p M' i0) - 1) ≠ 0 := by
  by_contra hn
  push Not at hn
  let i : Fin M.h := ⟨0, by show 0 < M.d + 1 + M.e; omega⟩
  obtain ⟨a', ha'⟩ := pull_q_atEveryPrime z k' π hV hπ (Pi.single i 1)
  obtain ⟨v, hv, rfl⟩ := latticeMap_surjective_atEveryPrime M' a'
  have h1 := congrArg J (hd v hv)
  simp only [dZ, map_sum, map_mul, hn, mul_zero, Finset.sum_const_zero] at h1
  rw [map_sub, map_one, hJ, ha', eq_comm, sub_eq_zero] at h1
  have h2 := congrArg (PowerSeries.coeff 0) h1
  have h3 := congrArg (PowerSeries.coeff 1) h1
  simp only [PowerSeries.coeff_C_mul, es, PowerSeries.coeff_rescale, PowerSeries.coeff_exp,
    PowerSeries.coeff_one] at h2 h3
  simp only [pow_zero, Nat.factorial_zero, Nat.factorial_one, Nat.cast_one, div_one, map_one, mul_one, if_true,
    pow_one, one_ne_zero, if_false] at h2 h3
  rw [h2, one_mul, ← point_beta_zero₂_atEveryPrime z] at h3
  have h4 := congrFun (sz_beta_inj_atEveryPrime hC z h3) i
  rw [Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one, Pi.zero_apply] at h4
  exact pow_ne_zero k' (Fact.out : p.Prime).ne_zero (by exact_mod_cast h4)

end

end AbsoluteGrothendieck.TransportRankOne.ConvergesOnOpenPolydisc₂
