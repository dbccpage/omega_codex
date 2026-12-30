import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.ClosedSurfaceGroups.PeriodMapRank.OperatorCommutators
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.SenOperatorStatements
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.ClosedSurfaceGroups.PeriodMapRank.TranslateDimensions
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.ClosedSurfaceGroups.PeriodMapRank.TranslateOperators
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.ClosedSurfaceGroups.PeriodMapRank.CuspEigenvectors
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.FreeCover.DualityAndTransport.PolydiscTransport

namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.R1
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.GaussFields.LogDerivativeLimits AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights
  AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.FreeProPHodgeTateWeights.B AbsoluteGrothendieck.SenOperatorDepthTwo.E AbsoluteGrothendieck.ClosedSurfaceClasses.Up.L0 AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Up.TransportRankOne
  AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Up.TransportRankOne.S0 AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Up.TransportRankOne.Tra AbsoluteGrothendieck.TransportRankOne.ConvergesOnOpenPolydisc₂ AbsoluteGrothendieck.TransportRankOne.FormDescentKernel AbsoluteGrothendieck.TransportRankOne.Fl AbsoluteGrothendieck.TransportRankOne.EigensectionSubspace AbsoluteGrothendieck.TransportRankOne.Pair AbsoluteGrothendieck.SenSplittingMarkedGroup.SenConjugationTransport
  AbsoluteGrothendieck.SenSplittingMarkedGroup.O AbsoluteGrothendieck.GaussPointSenTheory.SenOperator AbsoluteGrothendieck.SenSplittingMarkedGroup.OpenGroupFoxCalculus Filter Topology

noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem r1_C_of_atEveryPrime (hCg : r1_Cg_St_atEveryPrime p) : r1_C_St_atEveryPrime p := by
  intro X M z k cm k' M' ψ v π hcov
  obtain ⟨Cg, Cg', h1, hk, h2, h3⟩ := hCg X M z k cm k' M' ψ v π hcov
  obtain ⟨-, hV, -, hv, -, hq, hcomm, -⟩ := hcov
  refine ⟨fun i => Cg (v i), fun i => Cg' (v i), fun i => ?_, fun i => hk _ (hv i).1, fun i l hli => ?_⟩
  · obtain ⟨a1, a2, a3, a4, a5⟩ := h1 (v i) (hv i).1
    refine ⟨a1, a2, a3, a4, fun w hw => ?_, ?_⟩
    · rw [a5 w hw, (hv i).2, r1_beta_neg_atEveryPrime, map_neg, neg_mul, neg_smul, ← sub_eq_add_neg]
    · have hpow : ∀ n : ℕ, 1 ≤ n → ∃ m, Cg (v i ^ n) = Cg (v i) ^ n - Matrix.vecMulVec m (r1_δ_atEveryPrime p z π ψ) := by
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
        rw [r1_ab_pow_atEveryPrime M (hv i).1, (hv i).2]
      have hmem : v i ^ p ^ k' ∈ M'.V := (hV _).2 ⟨pow_mem (hv i).1 _, fun j => by
        rw [hab, Pi.smul_apply, smul_eq_mul, Nat.cast_pow]
        exact dvd_mul_right _ _⟩
      obtain ⟨m3, hm3⟩ := h3 _ hmem
      rw [hq i, hab, r1_beta_smul_atEveryPrime, r1_beta_neg_atEveryPrime, map_one, map_one, one_mul] at hm3
      refine ⟨m3 - m1, ?_⟩
      have h4 : Cg (v i) ^ p ^ k' = Cg (v i ^ p ^ k') + Matrix.vecMulVec m1 (r1_δ_atEveryPrime p z π ψ) := by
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
    have hab : M.ab w = 0 := r1_ab_comm_atEveryPrime M hi hl
    have hw' : w ∈ M'.V := (hV w).2 ⟨hwV, fun j => by rw [hab]; exact dvd_zero _⟩
    have heq : v i * v l = w * (v l * v i) := by rw [hw_def]; group
    obtain ⟨m1, hm1⟩ := h2 _ hi _ hl
    obtain ⟨m2, hm2⟩ := h2 _ hwV _ (mul_mem hl hi)
    obtain ⟨m3, hm3⟩ := h3 _ hw'
    obtain ⟨m4, hm4⟩ := h2 _ hl _ hi
    have hδ4 := (h1 _ (mul_mem hl hi)).2.2.1
    rw [hcomm i l hli, hab, r1_beta_zero_atEveryPrime, expSeries_zero₅, mul_one] at hm3
    set s : PowerSeries z.G.CC := PowerSeries.C (z.G.io (cm i l))
    refine ⟨m3 + m2 - m1 + s • m4, ?_⟩
    have e1 : Cg (v i) * Cg (v l) = Cg (v i * v l) + Matrix.vecMulVec m1 (r1_δ_atEveryPrime p z π ψ) := by
      rw [hm1]; abel
    rw [e1, heq, hm2, hm3, sub_mul, smul_mul_assoc, one_mul, vecMulVec_mul_eq_vecMul, hδ4, hm4, smul_sub,
      ← vecMulVec_add_vecMulVec, vecMulVec_sub_left, ← vecMulVec_add_vecMulVec, ← smul_vecMulVec_eq]
    abel

variable (p) in
structure r1_In_atEveryPrime : Prop where
  ex : MarkedGroupDataExist₂AtEveryPrime p
  cl : ClassesOfPointAtEveryPrime p
  gr : GradedOrGrowthStatementAtEveryPrime p
  uu : TranslatesHaveSameClassesAtEveryPrime p
  iso : KernelClassesInvariantAtEveryPrime p
  b0 : SenOperatorHypothesesAtEveryPrime p

theorem exists_cover_operators_finrank_eq_atEveryPrime (h : r1_In_atEveryPrime p) {X : CtxAtEveryPrime p} {M : ModAtEveryPrime X} (z : PtAtEveryPrime M) (k : ℕ) (cm : Fin M.h → Fin M.h → ℂ_[p]) (k' : ℕ)
    (M' : ModAtEveryPrime X) (ψ : AddChar M'.B ℂ_[p]) (v : Fin M.h → X.F) (π : M'.B →ₗ[ℤ_[p]] M.B)
    (hcov : r1_Cov_atEveryPrime p k cm k' M' ψ v π) (hcus : r1_Cus_atEveryPrime p M') :
    ∃ (R : ℕ) (Hp : (Fin R → PowerSeries z.G.CC) → Prop) (T : Matrix (Fin R) (Fin R) (PowerSeries z.G.CC))
      (δ : Fin R → PowerSeries z.G.CC) (C C' : Fin M.h → Matrix (Fin R) (Fin R) (PowerSeries z.G.CC)),
      r1_Dat z.G z.β (p ^ k') Hp T δ C C' (fun i l => z.G.io (cm i l)) ∧
      ∀ x, z.eta x ≠ 0 → Module.finrank z.G.CC (kernelEigenSpan Hp T δ x) = z.m x := by
  have hFun := AbsoluteGrothendieck.W71.discFunctionProperties_holds₃ p
  obtain ⟨C, C', hCi, hk, hCl⟩ := r1_C_of_atEveryPrime (r1_Cg_atEveryPrime h.ex hFun (AbsoluteGrothendieck.W71.restrictionToSigmaRingHom_holds p) h.cl h.b0.secA (transportedAction_holds₃_atEveryPrime p)
    (AbsoluteGrothendieck.TransportRankOne.torsionTranslationRingHom_main p)) X M z k cm k' M' ψ v π hcov
  obtain ⟨-, hV, hψ, -, -, -, -, hπ⟩ := hcov
  have hζ : IsPrimePowerTorsionPoint p (addCharBasisValues p ψ) := ⟨k, fun i => hψ _⟩
  have hle : M'.V ≤ M.V := fun w hw => ((hV w).1 hw).1
  obtain ⟨n, y, xc, hy, hC, hE, hd⟩ := r1_cusp_atEveryPrime h.ex (r1_eig_atEveryPrime h.b0.tj) z π hle hπ ψ hζ hcus
  have hX : AbsoluteGrothendieck.ClosedSurfaceGroupGalois.CuspSections.exponentialProperties fun a => z.β (π a) := by
    obtain ⟨hops, -, -, -, -, -, hL3, hm, -⟩ := hFun z.G.CC z.G.io M'.h _ z.G.io_norm (r1_beta_pull_lin_atEveryPrime z π)
    obtain ⟨l0, l1, l2, -⟩ := AbsoluteGrothendieck.W71.Ch.pointMap_padicInt_linear (io := z.G.io) (r1_beta_pull_lin_atEveryPrime z π)
    exact ⟨⟨l0, l1, l2, fun r hr f g hf hg =>
      ⟨(hops r hr f g hf hg).1, (hops r hr f g hf hg).2.1, (hops r hr f g hf hg).2.2.1⟩⟩, hL3, hm⟩
  have hG := (h.gr X M M' z π _ hle hπ rfl).2 _ hζ
  rw [hC] at hk
  obtain ⟨R, Hp, T, δ, Z, Z', h1, h2⟩ := r1_quot z.G hX (beta_pullback_mem_FF₂_atEveryPrime z π) (r1_pull_q_atEveryPrime z k' π hV hπ)
    (T := M'.TranslateGradedSenMatrix z.G (fun a => z.β (π a)) (addCharBasisValues p ψ)) (hC ▸ hG) hE (fun f r m => coeff_onS_pullback_mem_FF₃_atEveryPrime z π _ m) hd
    (coeff_translate_delta_mem_FF_atEveryPrime z π ψ) hCi hCl fun i f => hk i _ (hy f).1
  refine ⟨R, Hp, T, δ, Z, Z', h1, fun x hx => ?_⟩
  have hF := not_mem_FF_of_eta_ne_zero_atEveryPrime h.cl (AbsoluteGrothendieck.W71.etaExistsUnique_holds₂ p) z x hx
  have hn : ∀ x0 ∈ z.G.FF, ¬ Eqv (fun a => z.β (π a)) x0 x := fun x0 h0 ⟨a, ha⟩ =>
    hF (ha ▸ add_mem h0 (r1_beta_mem_atEveryPrime z _))
  rw [h2 x (fun f => hn _ (hy f).2) (hn 0 (zero_mem _))]
  exact r1_Dim_atEveryPrime h.gr h.uu h.iso z k' π hV hπ hζ (hn 0 (zero_mem _))

end

end AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.R1
