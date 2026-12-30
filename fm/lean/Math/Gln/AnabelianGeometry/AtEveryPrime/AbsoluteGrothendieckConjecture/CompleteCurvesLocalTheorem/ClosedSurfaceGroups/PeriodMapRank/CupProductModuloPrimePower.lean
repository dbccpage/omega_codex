import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.ClosedSurfaceGroups.PeriodMapRank.CupProductModuloPrimePower
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.ClosedSurfaceGroups.PeriodMapRank.OperatorCommutators
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.ClosedSurfaceGroups.PeriodMapRank.BlockPeriodMap
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.ClosedSurfaceGroups.PeriodMapRank.CupProductCoboundary
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.SenDataSplitting.GaussFieldsAndJets
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TransportRankOne.TorsionTranslates.PeriodMapRank.CupProductCoboundary

namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.R1
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.GaussFields.LogDerivativeLimits AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights
  AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.FreeProPHodgeTateWeights.B AbsoluteGrothendieck.SenOperatorDepthTwo.E AbsoluteGrothendieck.ClosedSurfaceClasses.Up.L0 AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Up.TransportRankOne
  AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Up.TransportRankOne.S0 AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Up.TransportRankOne.Tra AbsoluteGrothendieck.TransportRankOne.ConvergesOnOpenPolydisc₂ AbsoluteGrothendieck.TransportRankOne.FormDescentKernel AbsoluteGrothendieck.TransportRankOne.Fl AbsoluteGrothendieck.TransportRankOne.EigensectionSubspace AbsoluteGrothendieck.TransportRankOne.Pair AbsoluteGrothendieck.SenSplittingMarkedGroup.SenConjugationTransport
  AbsoluteGrothendieck.SenSplittingMarkedGroup.O AbsoluteGrothendieck.GaussPointSenTheory.SenOperator AbsoluteGrothendieck.SenSplittingMarkedGroup.OpenGroupFoxCalculus Filter Topology
open AbsoluteGrothendieck.TransportRankOne.Res (isCompatibleRootsOfUnity_io_eps_atEveryPrime toZModPow_eq_iff_pow_dvd_sub coboundary_modPow_of_pow_mul_coboundary)

noncomputable section
variable {p : ℕ} [Fact p.Prime]

variable (p) in
def r1_Has_atEveryPrime {X : CtxAtEveryPrime p} (M : ModAtEveryPrime X) (ψ0 : Fin M.h → Fin M.h → ℤ_[p]) : Prop :=
  ∀ k, ∃ (k' : ℕ) (M' : ModAtEveryPrime X) (ψ : AddChar M'.B ℂ_[p]) (v : Fin M.h → X.F) (π : M'.B →ₗ[ℤ_[p]] M.B), k ≤ k' ∧ r1_Cus_atEveryPrime p M' ∧
    r1_Cov_atEveryPrime p k (fun i l => eps p k ^ (PadicInt.toZModPow k (ψ0 i l)).val) k' M' ψ v π

theorem r1_M3_atEveryPrime (h : r1_In_atEveryPrime p) {X : CtxAtEveryPrime p} {M : ModAtEveryPrime X} (z : PtAtEveryPrime M) (x : z.G.CC) (hx : z.RepresentsMarkedClass₂ x) (hη : z.eta x ≠ 0)
    {L : Subfield z.G.CC} {x0 : z.G.CC} {F : Polynomial z.G.CC} (hL : GaussFieldAbelConverse.GenOver z.G.FF L x0 F)
    (hLE : ∀ σ : isometricAutFixing L, Eqv z.β x (σ.1 x)) (ψ0 : Fin M.h → Fin M.h → ℤ_[p]) (hH0 : r1_Has_atEveryPrime p M ψ0) :
    cupIsCoboundaryModPow (z.G.ext hL) (fun i σ => z.P x (sz_j z.G (gaussField_le_of_genOver z.G hL) σ) i) (z.m x) ψ0 := by
  intro k
  have hC := h.cl
  have hε := isCompatibleRootsOfUnity_io_eps_atEveryPrime (AbsoluteGrothendieck.W71.w71_Ex_atEveryPrime p) z.G
  obtain ⟨k', M', ψ, v, π, hk, hcus, hcov⟩ := hH0 k
  obtain ⟨R, Hp, T, δ, C, C', hH, hdim⟩ := exists_cover_operators_finrank_eq_atEveryPrime h z k _ k' M' ψ v π hcov hcus
  obtain ⟨j, rfl⟩ : ∃ j, k' = j + k := ⟨k' - k, by omega⟩
  have hcm : (fun i l : Fin M.h => z.G.io (eps p k ^ (PadicInt.toZModPow k (ψ0 i l)).val)) =
      fun i l : Fin M.h => z.G.io (eps p (j + k)) ^
        (PadicInt.toZModPow (j + k) ((p : ℤ_[p]) ^ j * ψ0 i l)).val := by
    funext i l
    set n := (PadicInt.toZModPow k (ψ0 i l)).val with hn
    have e0 : PadicInt.toZModPow k (ψ0 i l) = PadicInt.toZModPow k (n : ℤ_[p]) := by
      rw [map_natCast, hn, ZMod.natCast_zmod_val]
    have e : PadicInt.toZModPow (j + k) ((p : ℤ_[p]) ^ j * ψ0 i l) = ((p ^ j * n : ℕ) : ZMod (p ^ (j + k))) := by
      rw [← map_natCast (PadicInt.toZModPow (j + k)), toZModPow_eq_iff_pow_dvd_sub, Nat.cast_mul, Nat.cast_pow, ← mul_sub, pow_add]
      exact mul_dvd_mul_left _ ((toZModPow_eq_iff_pow_dvd_sub _ _ _).1 e0)
    have e1 : z.G.io (eps p (j + k)) ^ p ^ (j + k) = 1 := isCompatibleRootsOfUnity_pow_eq_one hε (j + k)
    have e2 : z.G.io (eps p (k + j)) ^ p ^ j = z.G.io (eps p k) := eps_pow_add hε k j
    rw [e, ZMod.val_natCast, ← pow_eq_pow_mod _ e1, add_comm j k, pow_mul, e2, map_pow]
  rw [hcm] at hH
  obtain ⟨n, hF, hn⟩ := finrank_mul_cupProduct_coboundary_atEveryPrime (AbsoluteGrothendieck.W71.w71_Ex_atEveryPrime p) GaussFieldAbelConverse.Mx.isometric_embedding_extension (k := j + k) (m := z.m x) z.G z.β Hp T δ C C'
    (fun i l => (p : ℤ_[p]) ^ j * ψ0 i l) L x0 F hL x
    (fun i σ => z.P x (sz_j z.G (gaussField_le_of_genOver z.G hL) σ) i) (hC X M z).2.2.1 (sz_beta_inj_atEveryPrime hC z) (r1_beta_mem_atEveryPrime z) hH
    (hdim x hη) (r1_P_hom_atEveryPrime hC z x hx (gaussField_le_of_genOver z.G hL) hLE) (fun σ => by
      have := sz_P_spec_atEveryPrime z x (sz_j z.G (gaussField_le_of_genOver z.G hL) σ) (hLE σ)
      exact sub_eq_of_eq_add' this)
  obtain ⟨n', hF', hn'⟩ := coboundary_modPow_of_pow_mul_coboundary GaussFieldAbelConverse.Mx.isometric_embedding_extension (z.G.ext hL) _ hε j k
    (fun σ τ => (z.m x : ℤ_[p]) * ∑ i, ∑ l, if l < i then ψ0 i l * z.P x (sz_j z.G (gaussField_le_of_genOver z.G hL) σ) i *
      z.P x (sz_j z.G (gaussField_le_of_genOver z.G hL) τ) l else 0) n hF (fun σ τ => by
      refine ((hn σ τ).trans (congrArg (_ * ·) (r1_B_eq (z.G.ext hL) _ _ _ σ τ))).trans ?_
      rw [mul_left_comm, map_mul _ (z.m x : ℤ_[p]), map_natCast]
      congr 2
      simp only [Finset.mul_sum, mul_ite, mul_zero, mul_assoc])
  refine ⟨n', hF', fun σ τ => (hn' σ τ).trans ?_⟩
  rw [map_mul, map_natCast]
  exact congrArg (_ * ·) (r1_B_eq (z.G.ext hL) k ψ0 (fun i σ => z.P x (sz_j z.G (gaussField_le_of_genOver z.G hL) σ) i) σ τ).symm

end

end AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.R1
