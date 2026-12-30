import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.PeriodMapRank.ConjugationOperators

namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem.R1
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.GaussFields.LogDerivativeLimits AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights
  AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.FreeProPHodgeTateWeights.B AbsoluteGrothendieck.SenOperatorDepthTwo.E AbsoluteGrothendieck.ClosedSurfaceGroupGalois.Up.L0 AbsoluteGrothendieck.ClosedSurfaceGroupGalois.Up.TransportRankOne
  AbsoluteGrothendieck.ClosedSurfaceGroupGalois.Up.TransportRankOne.S0 AbsoluteGrothendieck.ClosedSurfaceGroupGalois.Up.TransportRankOne.Tra AbsoluteGrothendieck.TransportRankOne.ConvergesOnOpenPolydisc₂ AbsoluteGrothendieck.TransportRankOne.FormDescentKernel AbsoluteGrothendieck.TransportRankOne.Fl AbsoluteGrothendieck.TransportRankOne.EigensectionSubspace AbsoluteGrothendieck.TransportRankOne.Pair AbsoluteGrothendieck.SenSplittingMarkedGroup.SenConjugationTransport
  AbsoluteGrothendieck.SenSplittingMarkedGroup.O AbsoluteGrothendieck.GaussPointSenTheory.SenOperator AbsoluteGrothendieck.SenSplittingMarkedGroup.OpenGroupFoxCalculus Filter Topology
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem r1_C_of (hCg : r1_Cg_St p) : r1_C_St p := by
  intro X M z k cm k' M' ψ v π hcov
  obtain ⟨Cg, Cg', h1, h2, h3⟩ := hCg X M z k cm k' M' ψ v π hcov
  obtain ⟨-, hV, -, hv, -, hq, hcomm, -⟩ := hcov
  refine ⟨fun i => Cg (v i), fun i => Cg' (v i), fun i => ?_, fun i l hli => ?_⟩
  · obtain ⟨a1, a2, a3, a4, a5⟩ := h1 (v i) (hv i).1
    refine ⟨a1, a2, a3, a4, fun w hw => ?_, ?_⟩
    · rw [a5 w hw, (hv i).2, r1_beta_neg, map_neg, neg_mul, neg_smul, ← sub_eq_add_neg]
    · have hpow : ∀ n : ℕ, 1 ≤ n → ∃ m, Cg (v i ^ n) = Cg (v i) ^ n - Matrix.vecMulVec m (r1_δ p z π ψ) := by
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
        rw [r1_ab_pow M (hv i).1, (hv i).2]
      have hmem : v i ^ p ^ k' ∈ M'.V := (hV _).2 ⟨pow_mem (hv i).1 _, fun j => by
        rw [hab, Pi.smul_apply, smul_eq_mul, Nat.cast_pow]
        exact dvd_mul_right _ _⟩
      obtain ⟨m3, hm3⟩ := h3 _ hmem
      rw [hq i, hab, r1_beta_smul, r1_beta_neg, map_one, map_one, one_mul] at hm3
      refine ⟨m3 - m1, ?_⟩
      have h4 : Cg (v i) ^ p ^ k' = Cg (v i ^ p ^ k') + Matrix.vecMulVec m1 (r1_δ p z π ψ) := by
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
    have hab : M.ab w = 0 := r1_ab_comm M hi hl
    have hw' : w ∈ M'.V := (hV w).2 ⟨hwV, fun j => by rw [hab]; exact dvd_zero _⟩
    have heq : v i * v l = w * (v l * v i) := by rw [hw_def]; group
    obtain ⟨m1, hm1⟩ := h2 _ hi _ hl
    obtain ⟨m2, hm2⟩ := h2 _ hwV _ (mul_mem hl hi)
    obtain ⟨m3, hm3⟩ := h3 _ hw'
    obtain ⟨m4, hm4⟩ := h2 _ hl _ hi
    have hδ4 := (h1 _ (mul_mem hl hi)).2.2.1
    rw [hcomm i l hli, hab, r1_beta_zero, expSeries_zero₅, mul_one] at hm3
    set s : PowerSeries z.G.CC := PowerSeries.C (z.G.io (cm i l))
    refine ⟨m3 + m2 - m1 + s • m4, ?_⟩
    have e1 : Cg (v i) * Cg (v l) = Cg (v i * v l) + Matrix.vecMulVec m1 (r1_δ p z π ψ) := by
      rw [hm1]; abel
    rw [e1, heq, hm2, hm3, sub_mul, smul_mul_assoc, one_mul, vecMulVec_mul_eq_vecMul, hδ4, hm4, smul_sub,
      ← vecMulVec_add_vecMulVec, vecMulVec_sub_left, ← vecMulVec_add_vecMulVec, ← smul_vecMulVec_eq]
    abel

theorem exists_hData_finrank_KZ_eq {X : Ctx p} {M : Mod X} (z : Pt M) (k : ℕ) (cm : Fin M.h → Fin M.h → ℂ_[p]) (k' : ℕ)
    (M' : Mod X) (ψ : AddChar M'.B ℂ_[p]) (v : Fin M.h → X.F) (π : M'.B →ₗ[ℤ_[p]] M.B)
    (hcov : r1_Cov p k cm k' M' ψ v π) :
    ∃ (h' R : ℕ) (β0 : (Fin h' → ℤ_[p]) → z.G.CC) (T : Matrix (Fin R) (Fin R) (PowerSeries z.G.CC))
      (δ : Fin R → PowerSeries z.G.CC) (C C' : Fin M.h → Matrix (Fin R) (Fin R) (PowerSeries z.G.CC)),
      EigenvalueShiftOperators p z.G z.β β0 (p ^ k') T δ C C' (fun i l => z.G.io (cm i l)) ∧
      ∀ x, z.eta x ≠ 0 → Module.finrank z.G.CC (EigensectionsInKernelDelta p β0 T δ x) = z.m x := by
  have hEx := AbsoluteGrothendieck.ClosedSurfaceGroupGalois.Up.up_Ex p
  have hCL := AbsoluteGrothendieck.ClosedSurfaceGroupGalois.Up.markedGroups_classesOfPoint p
  have hFun := AbsoluteGrothendieck.W71.discFunctionProperties_holds₃ p
  have hO := AbsoluteGrothendieck.W71.restrictionToSigmaRingHom_holds p
  have hS := AbsoluteGrothendieck.TransportRankOne.torsionTranslationRingHom_main p
  have hU : ClassesEqOnTorsionTranslates p := AbsoluteGrothendieck.W72.classes_torsionTranslate_invariant p (AbsoluteGrothendieck.W71.w71_Ex p) (AbsoluteGrothendieck.W71.gaussFieldIsometricEmbeddings_holds₂ p) hO (AbsoluteGrothendieck.W71.splittingProperty_holds p)
    (AbsoluteGrothendieck.W71.freeModuleSplittingOnSigma_holds p) (AbsoluteGrothendieck.W71.splittingOnTorsionTranslates_holds p) (AbsoluteGrothendieck.W71.eigenbasisBaseChange_holds p) hFun (AbsoluteGrothendieck.W71.functionsDirectSumDecomposition_holds p)
  have hUh := vanishingCombinationIsPullback_of_descent (r1_Desc hEx)
  obtain ⟨C, C', hCi, hCl⟩ := r1_C_of (r1_Cg hEx hFun hO hCL (AbsoluteGrothendieck.W71.twistedActionsDiscIdentity_holds p) (AbsoluteGrothendieck.ClosedSurfaceGroupGalois.Up.transportedAction_holds p) hS)
    X M z k cm k' M' ψ v π hcov
  have h0 := r1_T0_of hEx hU hUh z k cm k' M' ψ v π hcov
  have hd := r1_Dim_of hEx hU hUh (AbsoluteGrothendieck.ClosedSurfaceGroupGalois.Up.up_Iso p) hFun hS
    (eigensectionInKernel_of_hypotheses hEx hFun hO hCL hS (AbsoluteGrothendieck.W71.etaExistsUnique_holds₂ p)) X M z k cm k' M' ψ v π hcov
  exact ⟨M'.h, M'.R, fun a => z.β (π a), r1_T p z π ψ, r1_δ p z π ψ, C, C',
    ⟨fun a => r1_beta_pull_lin z π a, fun a => beta_pullback_mem_FF z π a,
      fun a => r1_pull_q z k' π hcov.2.1 hcov.2.2.2.2.2.2.2 a,
      fun i j n => coeff_senMatrix_translate_mem_FF₂ z π ψ i j n, fun r n => coeff_delta_translate_mem_FF₂ z π ψ r n, h0, hCi, hCl⟩, hd⟩

end
end AbsoluteGrothendieck.CompleteCurveLocalTheorem.R1
