import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TransportRankOne.TorsionTranslates.PeriodMapRank.CupProductCoboundary
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TransportRankOne.PartStatements
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TransportRankOne.UniversalUnramifiedNorms.PeriodHomomorphism

namespace AbsoluteGrothendieck.TransportRankOne.Res
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.GaussFields.LogDerivativeLimits AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights
  AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.L0 AbsoluteGrothendieck.TransportRankOne AbsoluteGrothendieck.TransportRankOne.S0 Filter Topology

noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem isCompatibleRootsOfUnity_io_eps_atEveryPrime (hEx : GenusZeroDataExistAtEveryPrime p) {g : ℕ} (G : GaussField₂ p g) : isCompatibleRootsOfUnity p (fun n => G.io (eps p n)) := by
  obtain ⟨h0, h1, h2⟩ := hEx.1
  refine ⟨by simp only [h0, map_one], fun h => h1 (G.io.injective (by rw [map_one]; exact h)), fun n => ?_⟩
  simp only [← map_pow, h2]

theorem cupIsCoboundaryModPow_periodMap_atEveryPrime (hEx : GenusZeroDataExistAtEveryPrime p) (hC : ClassesOfPointAtEveryPrime p) (hE : GaussFieldAbelConverse.ExtensionStatement) (hD : EigenvalueShiftOperatorsExistAtEveryPrime p) (hZ : CupProductMultipleIsCoboundary p)
    {X : CtxAtEveryPrime p} {M : ModAtEveryPrime X} (z : PtAtEveryPrime M) (hf : M.IsFull) (hl : z.Level) (x : z.G.CC) (hx : z.Cl x)
    {L : Subfield z.G.CC} {x0 : z.G.CC} {F : Polynomial z.G.CC} (hL : GaussFieldAbelConverse.GenOver z.G.FF L x0 F)
    (hLE : ∀ σ : isometricAutFixing L, Eqv z.β x (σ.1 x)) (i0 l0 : Fin M.h) (hlt : l0 < i0) :
    cupIsCoboundaryModPow (z.G.ext hL) (fun i σ => z.P x (sz_j z.G (gaussField_le_of_genOver z.G hL) σ) i) (z.m x) (elementaryPadicMatrix i0 l0) := by
  intro k
  have hε := isCompatibleRootsOfUnity_io_eps_atEveryPrime hEx z.G
  obtain ⟨k', h', R, β0, T, δ, C, C', hk, hH, hdim⟩ := hD X M z hf hl k i0 l0 hlt
  obtain ⟨j, rfl⟩ : ∃ j, k' = j + k := ⟨k' - k, by omega⟩
  have hcm : (fun i l : Fin M.h => if i = i0 ∧ l = l0 then z.G.io (eps p k) else 1) =
      fun i l : Fin M.h => z.G.io (eps p (j + k)) ^
        (PadicInt.toZModPow (j + k) (if i = i0 ∧ l = l0 then (p : ℤ_[p]) ^ j else 0)).val := by
    funext i l
    split_ifs
    · have e : PadicInt.toZModPow (j + k) ((p : ℤ_[p]) ^ j) = ((p ^ j : ℕ) : ZMod (p ^ (j + k))) := by
        rw [← Nat.cast_pow, map_natCast]
      have e1 : z.G.io (eps p (j + k)) ^ p ^ (j + k) = 1 := isCompatibleRootsOfUnity_pow_eq_one hε (j + k)
      have e2 : z.G.io (eps p (k + j)) ^ p ^ j = z.G.io (eps p k) := eps_pow_add hε k j
      rw [e, ZMod.val_natCast, ← pow_eq_pow_mod _ e1, add_comm j k, e2]
    · simp
  rw [hcm] at hH
  obtain ⟨n, hF, hn⟩ := hZ _ _ h' R (j + k) (z.m x) z.G z.β β0 T δ C C'
    (fun i l => if i = i0 ∧ l = l0 then (p : ℤ_[p]) ^ j else 0) L x0 F hL x
    (fun i σ => z.P x (sz_j z.G (gaussField_le_of_genOver z.G hL) σ) i) (hC X M z).2.2.1 (sz_beta_inj_atEveryPrime hC z) (sz_beta_mem_atEveryPrime z) hH
    (hdim x hx) hx (sz_P_hom_atEveryPrime hC z x hx (gaussField_le_of_genOver z.G hL) hLE) (fun σ => by
      have := sz_P_spec_atEveryPrime z x (sz_j z.G (gaussField_le_of_genOver z.G hL) σ) (hLE σ)
      exact sub_eq_of_eq_add' this)
  obtain ⟨n', hF', hn'⟩ := coboundary_modPow_of_pow_mul_coboundary hE (z.G.ext hL) _ hε j k
    (fun σ τ => (z.m x : ℤ_[p]) * (z.P x (sz_j z.G (gaussField_le_of_genOver z.G hL) σ) i0 *
      z.P x (sz_j z.G (gaussField_le_of_genOver z.G hL) τ) l0)) n hF (fun σ τ => by
      refine (hn σ τ).trans ?_
      have e := cupCochainModPow_elementary (z.G.ext hL) (j + k) ((p : ℤ_[p]) ^ j) hlt
        (fun i σ => z.P x (sz_j z.G (gaussField_le_of_genOver z.G hL) σ) i) σ τ
      rw [mul_left_comm, map_mul _ (z.m x : ℤ_[p]), map_natCast]
      exact congrArg _ e)
  refine ⟨n', hF', fun σ τ => (hn' σ τ).trans ?_⟩
  have e := cupCochainModPow_elementary (z.G.ext hL) k 1 hlt (fun i σ => z.P x (sz_j z.G (gaussField_le_of_genOver z.G hL) σ) i) σ τ
  rw [map_mul, map_natCast]
  rw [one_mul] at e
  exact congrArg _ e.symm

end

end AbsoluteGrothendieck.TransportRankOne.Res
