import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.PeriodMapRank.OperatorCommutators
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.PeriodMapRank.SpanningForms

namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem.R1
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.GaussFields.LogDerivativeLimits AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights
  AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.FreeProPHodgeTateWeights.B AbsoluteGrothendieck.SenOperatorDepthTwo.E AbsoluteGrothendieck.ClosedSurfaceGroupGalois.Up.L0 AbsoluteGrothendieck.ClosedSurfaceGroupGalois.Up.TransportRankOne
  AbsoluteGrothendieck.ClosedSurfaceGroupGalois.Up.TransportRankOne.S0 AbsoluteGrothendieck.ClosedSurfaceGroupGalois.Up.TransportRankOne.Tra AbsoluteGrothendieck.TransportRankOne.ConvergesOnOpenPolydisc₂ AbsoluteGrothendieck.TransportRankOne.FormDescentKernel AbsoluteGrothendieck.TransportRankOne.Fl AbsoluteGrothendieck.TransportRankOne.EigensectionSubspace AbsoluteGrothendieck.TransportRankOne.Pair AbsoluteGrothendieck.SenSplittingMarkedGroup.SenConjugationTransport
  AbsoluteGrothendieck.SenSplittingMarkedGroup.O AbsoluteGrothendieck.GaussPointSenTheory.SenOperator AbsoluteGrothendieck.SenSplittingMarkedGroup.OpenGroupFoxCalculus Filter Topology
open AbsoluteGrothendieck.TransportRankOne.Res (isCompatibleRootsOfUnity_io_eps toZModPow_eq_iff_pow_dvd_sub coboundary_modPow_of_pow_mul_coboundary)
noncomputable section
variable {p : ℕ} [Fact p.Prime]

variable (p) in
def r1_Has {X : Ctx p} (M : Mod X) (ψ0 : Fin M.h → Fin M.h → ℤ_[p]) : Prop :=
  ∀ k, ∃ (k' : ℕ) (M' : Mod X) (ψ : AddChar M'.B ℂ_[p]) (v : Fin M.h → X.F) (π : M'.B →ₗ[ℤ_[p]] M.B), k ≤ k' ∧
    r1_Cov p k (fun i l => eps p k ^ (PadicInt.toZModPow k (ψ0 i l)).val) k' M' ψ v π

theorem r1_B_eq {CC : Type} [NontriviallyNormedField CC] (S : gaussFieldSetting p CC) {h : ℕ} (k : ℕ)
    (ψ : Fin h → Fin h → ℤ_[p]) (P : Fin h → isometricAutFixing S.FF → ℤ_[p]) (σ τ : isometricAutFixing S.FF) :
    cupCochainModPow S k ψ P σ τ = PadicInt.toZModPow k (∑ i, ∑ l, if l < i then ψ i l * P i σ * P l τ else 0) := by
  simp only [cupCochainModPow, map_sum, apply_ite (PadicInt.toZModPow k), map_mul, map_zero]

theorem r1_M3 {X : Ctx p} {M : Mod X} (z : Pt M) (x : z.G.CC) (hx : z.RepresentsMarkedClass x) (hη : z.eta x ≠ 0)
    {L : Subfield z.G.CC} {x0 : z.G.CC} {F : Polynomial z.G.CC} (hL : GaussFieldAbelConverse.GenOver z.G.FF L x0 F)
    (hLE : ∀ σ : isometricAutFixing L, Eqv z.β x (σ.1 x)) (ψ0 : Fin M.h → Fin M.h → ℤ_[p]) (hH0 : r1_Has p M ψ0) :
    cupIsCoboundaryModPow (z.G.ext hL) (fun i σ => z.P x (sz_j z.G (gaussField_le_of_genOver z.G hL) σ) i) (z.m x) ψ0 := by
  intro k
  have hC := AbsoluteGrothendieck.ClosedSurfaceGroupGalois.Up.markedGroups_classesOfPoint p
  have hε := isCompatibleRootsOfUnity_io_eps (AbsoluteGrothendieck.W71.w71_Ex p) z.G
  have hZ := AbsoluteGrothendieck.TransportRankOne.CupProductCoboundary.cupProductCoboundaryImplication_holds (AbsoluteGrothendieck.W71.w71_Ex p) (AbsoluteGrothendieck.W71.discFunctionProperties_holds₃ p) (AbsoluteGrothendieck.W71.etaBoundByIndex_holds p) GaussFieldAbelConverse.Mx.isometric_embedding_extension
  obtain ⟨k', M', ψ, v, π, hk, hcov⟩ := hH0 k
  obtain ⟨h', R, β0, T, δ, C, C', hH, hdim⟩ := exists_hData_finrank_KZ_eq z k _ k' M' ψ v π hcov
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
  obtain ⟨n, hF, hn⟩ := hZ _ _ h' R (j + k) (z.m x) z.G z.β β0 T δ C C'
    (fun i l => (p : ℤ_[p]) ^ j * ψ0 i l) L x0 F hL x
    (fun i σ => z.P x (sz_j z.G (gaussField_le_of_genOver z.G hL) σ) i) (hC X M z).2.2.1 (sz_beta_inj hC z) (r1_beta_mem z) hH
    (hdim x hη) hx (r1_P_hom hC z x hx (gaussField_le_of_genOver z.G hL) hLE) (fun σ => by
      have := sz_P_spec z x (sz_j z.G (gaussField_le_of_genOver z.G hL) σ) (hLE σ)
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
end AbsoluteGrothendieck.CompleteCurveLocalTheorem.R1
