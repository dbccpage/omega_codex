import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TransportRankOne.HeisenbergCoverOperators.PowersAndCommutators
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TransportRankOne.HeisenbergCoverOperators.LatticeMapProducts
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TransportRankOne.HeisenbergCoverOperators.OperatorsFromGroupElements

namespace AbsoluteGrothendieck.TransportRankOne.ConvergesOnOpenPolydisc₂
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.GaussFields.LogDerivativeLimits AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights
  AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.FreeProPHodgeTateWeights.B AbsoluteGrothendieck.SenOperatorDepthTwo.E AbsoluteGrothendieck.L0 AbsoluteGrothendieck.TransportRankOne AbsoluteGrothendieck.TransportRankOne.S0

noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem generatorOperatorsExist_of_groupElement_atEveryPrime (hCg : groupElementOperatorsExistAtEveryPrime p) : generatorOperatorsExistAtEveryPrime p := by
  intro X M z k i0 l0 k' M' ψ v π hcov
  obtain ⟨Cg, Cg', h1, h2, h3⟩ := hCg X M z k i0 l0 k' M' ψ v π hcov
  obtain ⟨-, -, -, -, -, hV, -, hv, -, hq, hcomm, -⟩ := hcov
  refine ⟨fun i => Cg (v i), fun i => Cg' (v i), fun i => ?_, fun i l hli => ?_⟩
  · obtain ⟨a1, a2, a3, a4, a5⟩ := h1 (v i) (hv i).1
    refine ⟨a1, a2, a3, a4, fun w hw => ?_, ?_⟩
    · rw [a5 w hw, (hv i).2, heisenbergCover_beta_neg_atEveryPrime, map_neg, neg_mul, neg_smul, ← sub_eq_add_neg]
    · have hpow : ∀ n : ℕ, 1 ≤ n → ∃ m, Cg (v i ^ n) = Cg (v i) ^ n - Matrix.vecMulVec m (deltaRowOnTranslateAtEveryPrime p z π ψ) := by
        intro n hn
        induction n, hn using Nat.le_induction with
        | base => exact ⟨0, by rw [pow_one, pow_one, vecMulVec_zero_left, sub_zero]⟩
        | succ n hn ih =>
          obtain ⟨m1, hm1⟩ := ih
          obtain ⟨m2, hm2⟩ := h2 _ (pow_mem (hv i).1 n) _ (hv i).1
          refine ⟨m1 + m2, ?_⟩
          rw [pow_succ, hm2, hm1, sub_mul, vecMulVec_mul_eq_vecMul, a3, pow_succ, ← vecMulVec_add_vecMulVec]
          abel
      obtain ⟨m1, hm1⟩ := hpow (p ^ k') (Nat.one_le_pow _ _ (Fact.out : p.Prime).pos)
      have hab : M.ab (v i ^ p ^ k') = ((p ^ k' : ℕ) : ℤ_[p]) • (- Pi.single i 1) := by
        rw [latticeMap_pow_atEveryPrime M (hv i).1, (hv i).2]
      have hmem : v i ^ p ^ k' ∈ M'.V := (hV _).2 ⟨pow_mem (hv i).1 _, fun j => by
        rw [hab, Pi.smul_apply, smul_eq_mul, Nat.cast_pow]
        exact dvd_mul_right _ _⟩
      obtain ⟨m3, hm3⟩ := h3 _ hmem
      rw [hq i, hab, point_beta_smul_atEveryPrime, heisenbergCover_beta_neg_atEveryPrime, map_one, map_one, one_mul] at hm3
      refine ⟨m3 - m1, ?_⟩
      have h4 : Cg (v i) ^ p ^ k' = Cg (v i ^ p ^ k') + Matrix.vecMulVec m1 (deltaRowOnTranslateAtEveryPrime p z π ψ) := by
        rw [hm1]; abel
      rw [h4, hm3, vecMulVec_sub_left]
      have h5 : z.G.zp ((p ^ k' : ℕ) : ℤ_[p]) * -z.β (Pi.single i 1) =
          -((p ^ k' : ℕ) : z.G.CC) * z.β (Pi.single i 1) := by
        rw [map_natCast]; ring
      rw [h5]
      abel
  · have hi := (hv i).1
    have hl := (hv l).1
    set w := v i * v l * (v i)⁻¹ * (v l)⁻¹ with hw_def
    have hwV : w ∈ M.V := mul_mem (mul_mem (mul_mem hi hl) (inv_mem hi)) (inv_mem hl)
    have hab : M.ab w = 0 := ab_comm_atEveryPrime M hi hl
    have hw' : w ∈ M'.V := (hV w).2 ⟨hwV, fun j => by rw [hab]; exact dvd_zero _⟩
    have heq : v i * v l = w * (v l * v i) := by rw [hw_def]; group
    obtain ⟨m1, hm1⟩ := h2 _ hi _ hl
    obtain ⟨m2, hm2⟩ := h2 _ hwV _ (mul_mem hl hi)
    obtain ⟨m3, hm3⟩ := h3 _ hw'
    obtain ⟨m4, hm4⟩ := h2 _ hl _ hi
    have hδ4 := (h1 _ (mul_mem hl hi)).2.2.1
    rw [hcomm i l hli, hab, point_beta_zero₂_atEveryPrime, expSeries_zero₅, mul_one] at hm3
    have hs : (PowerSeries.C (z.G.io (if i = i0 ∧ l = l0 then eps p k else 1)) : PowerSeries z.G.CC) =
        PowerSeries.C (if i = i0 ∧ l = l0 then z.G.io (eps p k) else 1) := by
      split_ifs <;> simp
    rw [hs] at hm3
    set s : PowerSeries z.G.CC := PowerSeries.C (if i = i0 ∧ l = l0 then z.G.io (eps p k) else 1)
    refine ⟨m3 + m2 - m1 + s • m4, ?_⟩
    have e1 : Cg (v i) * Cg (v l) = Cg (v i * v l) + Matrix.vecMulVec m1 (deltaRowOnTranslateAtEveryPrime p z π ψ) := by
      rw [hm1]; abel
    rw [e1, heq, hm2, hm3, sub_mul, smul_mul_assoc, one_mul, vecMulVec_mul_eq_vecMul, hδ4, hm4, smul_sub,
      ← vecMulVec_add_vecMulVec, vecMulVec_sub_left, ← vecMulVec_add_vecMulVec, ← smul_vecMulVec_eq]
    abel

end

end AbsoluteGrothendieck.TransportRankOne.ConvergesOnOpenPolydisc₂
