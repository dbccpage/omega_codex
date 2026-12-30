import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.ClosedSurfaceGroups.SectionBlock.FormsOfWeight
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.ClosedSurfaceGroups.TowerOfLevels.Classes.BasisMultiplicityAction
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.ClosedSurfaceGroups.SectionBlock.FibreFormCommutes
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.ClosedSurfaceGroups.SectionBlock.FormsKillingCusps
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.SenDataSplitting.GaussFieldsAndJets

namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.SectionBlock
open AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.L0 AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.IwasawaAlgebraModules
  AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.W71.Sn AbsoluteGrothendieck.W71.Ch AbsoluteGrothendieck.W71.Js Filter Topology PowerSeries Matrix

noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : CtxAtEveryPrime p} {M : ModAtEveryPrime X}
variable {act : OpenInertiaAction p M.h} {U : padicInertiaSubgroup p → Matrix (Fin M.FreeModuleRank₂) (Fin M.FreeModuleRank₂) (padicIntMvPowerSeries p M.h)}
  {c : Fin (M.d + 1) → (padicRationalSpace p M.h →+ ℂ_[p])} {up : Fin M.e → (padicRationalSpace p M.h →+ ℂ_[p])}
  (hP : Pair p X.P.ρ M.up.V act M.up.ab)
  (hX : IsFoxDerivationMatrix (R := M.FreeModuleRank₂) (m := 0) p X.P.ρ M.up.V M.up.V act M.up.ab M.up.b Fin.elim0 M.D U)
  (hB : ClosedSurfaceClasses.IsFreeSenModuleWithJetCondition p M.d M.e M.FreeModuleRank₂ act c up U M.T M.δ (M.D '' (ClosedSurfaceGroupGalois.Up.L0.Rad X.P.x : Set X.P.F)) M.lam)
variable (z : PtAtEveryPrime M) {L : Subfield z.G.CC} {x0 : z.G.CC} {F : Polynomial z.G.CC} (hL : GaussFieldAbelConverse.GenOver z.G.FF L x0 F)
  (A : GaussFieldAbelConverse.GaussFieldArithmeticForm (z.G.ext hL)) {res : isometricAutFixing A.H →* A.U} {cc : RingAut z.G.CC → X.F} (hio : A.io = z.G.io)
  (hres : GaussFieldAbelConverse.IsRes A res) (hV : ∀ σ : isometricAutFixing A.H, cc σ.1 ∈ M.V)
  (hco : ∀ (σ τ : isometricAutFixing A.H) (u : X.H0), (u : padicInertiaSubgroup p) = res σ → cc (σ * τ).1 = cc σ.1 * X.ρ u (cc τ.1))
  (hfac : ∀ W : Subgroup X.F, IsOpen (W : Set X.F) →
    factorsThroughFiniteQuotient A.H fun σ => (QuotientGroup.mk (cc σ.1) : X.F ⧸ W))

def toIsometricAutFixingAtEveryPrime (δ : z.G.De) (h0 : δ.1 x0 = x0) : isometricAutFixing A.H :=
  ⟨δ.1, δ.2.1, fun a ha => W71.Pn.ringAut_fixes_of_genOver hL δ.1 δ.2.2 h0 a (A.H_le ha)⟩

include hres in
theorem res_toIsometricAutFixing_atEveryPrime (δ : z.G.De) (h0 : δ.1 x0 = x0) : res (toIsometricAutFixingAtEveryPrime z hL A δ h0) = 1 :=
  ((((GaussFieldAbelConverse.restrictionToOpenSubgroup_holds₂ p z.G.CC (z.G.ext hL) A).2.2.2.2 res hres).2.1 _).mpr (W71.Pn.ringAut_fixes_of_genOver hL δ.1 δ.2.2 h0))

include hres hco in
theorem cocycle_mul_of_fixes_generator_atEveryPrime (δ : z.G.De) (h0 : δ.1 x0 = x0) (τ : isometricAutFixing A.H) : cc (δ.1 * τ.1) = cc δ.1 * cc τ.1 := by
  simpa [toIsometricAutFixingAtEveryPrime] using hco (toIsometricAutFixingAtEveryPrime z hL A δ h0) τ 1 (by rw [res_toIsometricAutFixing_atEveryPrime z hL A hres]; rfl)

include hV in
theorem cocycle_mem_V_of_fixes_generator_atEveryPrime (δ : z.G.De) (h0 : δ.1 x0 = x0) : cc δ.1 ∈ M.V := hV (toIsometricAutFixingAtEveryPrime z hL A δ h0)

include hio hres in
theorem lies_over_res_atEveryPrime (σ : isometricAutFixing A.H) : z.G.IsIsometricAutomorphismOver σ.1 (res σ : padicInertiaSubgroup p) :=
  ⟨σ.2.1, fun a => by have := hres σ a; rwa [hio] at this, fun k => σ.2.2 _ (y_mem_arithmeticForm_H A k)⟩

include hP hX hB hio hres in
theorem constantCoeffForm_form_theta_atEveryPrime (hcz : ∀ j a, c j (toV p a) = form (z.c j) a) (eβ : beta p z.G.io z.G.θ c = z.β) {n : ℕ}
    {W : Matrix (Fin M.FreeModuleRank₂) (Fin n) (PowerSeries z.G.CC)} {y : Fin n → z.G.CC}
    (hW : ∀ f, IsEig z.β z.T0 (y f) fun r => W r f)
    (hR : ∀ v ∈ ClosedSurfaceGroupGalois.Up.L0.Rad X.P.x, ∃ k, (fun r => restrictToSigmaHom₂AtEveryPrime z (M.D v r)) = W *ᵥ k) (j : Fin (M.d + 1))
    (hψ : ∀ v ∈ M.up.V, constantCoeffForm₂ (fun r => z.G.io (form (z.c j) (M.δ r))) (fun r => restrictToSigmaHom₂AtEveryPrime z (M.D v r)) =
      z.G.io (form (z.c j) (M.up.ab v)))
    (hWa : ∀ f, constantCoeffForm₂ (fun r => z.G.io (form (z.c j) (M.δ r))) (fun r => W r f) = 0) (v) :
    constantCoeffForm₂ (fun r => z.G.io (form (z.c j) (M.δ r))) (ThetaConnection z.T0 v) = constantCoeffForm₂ (fun r => z.G.io (form (z.c j) (M.δ r))) v := by
  refine constantCoeffForm_theta_of_weight_one_atEveryPrime (W71.Ch.two_le_prime_of_context_atEveryPrime X) hB z.G hL A res hio hres act.G act.G_open eβ
    (fun a => (restrictToSigmaHom_apply₂_atEveryPrime z _).symm.trans (restrictToSigmaHom_th₂_atEveryPrime z a)) (LinearMap.range W.mulVecLin) ?_ ?_ _ ?_
    (fun σ hσ l => ?_) v
  · rintro _ ⟨v, hv, rfl⟩
    obtain ⟨k, hk⟩ := hR v hv
    exact ⟨k, hk.symm.trans (funext fun r => restrictToSigmaHom_apply₂_atEveryPrime z _)⟩
  · rintro _ ⟨k, rfl⟩
    exact ⟨_, (theta_mulVec_eigensections hW k).symm⟩
  · rintro _ ⟨k, rfl⟩
    simp [EigensectionsModuloSubmodule.sc_mv, constantCoeffForm_smul₂, hWa]
  have h1 := hX.2.2.2.2 ⟨res σ, hP.1 hσ⟩ hσ (M.up.b l) (M.up.b l).2
  have h2 : M.D (M.up.b l) = Pi.single l 1 := hX.2.1 l
  rw [h2, OpenGroupFoxCalculus.omv_single_eq_column] at h1
  have h3 := hψ _ ((hP.2.1 ⟨res σ, hP.1 hσ⟩ hσ _).mpr (M.up.b l).2)
  have h4 : M.D (X.P.ρ ⟨res σ, hP.1 hσ⟩ (M.up.b l)) = fun i => U (res σ) i l := h1
  have h5 : toV p (M.up.ab (X.P.ρ ⟨res σ, hP.1 hσ⟩ (M.up.b l))) = act (res σ) (toV p (M.δ l)) :=
    funext fun i => hP.2.2.2.2 ⟨res σ, hP.1 hσ⟩ hσ _ (M.up.b l).2 i
  rw [h4, ← hcz, h5, hB.1.2.2.2.2.2.1 _ hσ, map_mul, hcz] at h3
  simp only [restrictToSigmaHom_apply₂_atEveryPrime] at h3
  rw [h3, (lies_over_res_atEveryPrime z hL A hio hres σ).2.1]
  rfl

include hL in
theorem finsetAlgebraicOver_singleton_generator_atEveryPrime : finsetAlgebraicOver z.G.FF {x0} := fun _ hs => Finset.mem_singleton.mp hs ▸ W71.Pn.isAlgebraicOverSubfield_generator_of_genOver hL

include hP hB hio hres hV hco hfac in
theorem weight_zero_form_eta_eq_zero₂_atEveryPrime (l : Fin M.e) (k : Fin (M.d + 1)) :
    z.G.frm (fun i => up l (Pi.single i 1)) (fun i => z.G.hy (fun δ => M.ab (cc δ.1)) i k) = 0 := by
  have hQ := pair_of_pair_cover_atEveryPrime M act hP
  obtain ⟨u, hu⟩ := form_sub_sum_eq_coboundary (((W71.etaExistsUnique_holds₂ p _ M.h z.G).2.1 _
    (gHom_ab_comp_cocycle_atEveryPrime GaussFieldAbelConverse.restrictionToOpenSubgroup_holds₂ X M z L x0 F hL A res cc hres hV hco hfac)).1) fun i => up l (Pi.single i 1)
  set ν := fun k => z.G.frm (fun i => up l (Pi.single i 1)) (fun i => z.G.hy (fun δ => M.ab (cc δ.1)) i k) * z.G.θ k
  have hf : ∀ a, form (fun i => up l (Pi.single i 1)) a = up l (toV p a) := fun a =>
    (PointsSpecialisationsForms.Tp.continuous_addHom_toV_eq_sum _ (hB.1.2.2.2.1 l) a).symm
  have hS : hasHiggsComponents (R := 1) (fun δ _ => C (z.G.io (up l (toV p (M.ab (cc δ.1)))))) fun k _ => C (ν k) :=
    ⟨fun _ => C u, fun n => gaussField_eventually_mono hu fun δ hδ _ => ⟨fun j => by simp [show δ.1 (ν j) = ν j from hδ.1 j], by
      simp only [map_C, ← map_mul, ← map_sum, ← map_sub, ← hf, RingHom.coe_coe]
      rw [hδ.2, sub_self, map_zero]
      exact dvd_zero _⟩⟩
  refine (mul_eq_zero.1 (show ν k = 0 from ?_)).resolve_right (gaussField_theta_ne_zero₂ k)
  refine ((GaussFieldAbelConverse.axFixedFieldsTwistedInvariants_holds₂_atEveryPrime p z.G.CC (z.G.ext hL) A res (W71.Ch.two_le_prime_of_context_atEveryPrime X) hres).2.2 _ act.G_open).1 (-1) _
    (by norm_num) fun σ hσ => ?_
  have h6 := congrFun (HS_eqv (W71.w71_Ex_atEveryPrime p).1 (W71.etaExistsUnique_holds₂ p) hS (lies_over_res_atEveryPrime z hL A hio hres σ) 1
    (fun δ i k => by simp [Matrix.one_apply, apply_ite (mapSeriesCoeffs δ)]) 0 ⟨{x0}, finsetAlgebraicOver_singleton_generator_atEveryPrime z hL, fun δ hδ δ' e r => by
      have h0 := hδ x0 (Finset.mem_singleton_self _)
      have s0 : σ.1 x0 = x0 := σ.2.2 _ (GaussFieldAbelConverse.GaloisRestriction.re_x_H A)
      have h0' : δ'.1 x0 = x0 := by simpa [s0, h0] using e x0
      have h7 := congrArg M.ab (cocycle_mul_of_fixes_generator_atEveryPrime z hL A hres hco δ' h0' σ)
      have hm := hV (toIsometricAutFixingAtEveryPrime z hL A δ h0)
      rw [show δ'.1 * σ.1 = (σ * toIsometricAutFixingAtEveryPrime z hL A δ h0).1 from RingEquiv.ext e, hco σ _ ⟨_, hQ.1 hσ⟩ rfl,
        OpenGroupFoxCalculus.abelianCoords_mul hQ.2.2.1 (hV σ) ((hQ.2.1 ⟨_, hQ.1 hσ⟩ hσ _).2 hm),
        OpenGroupFoxCalculus.abelianCoords_mul hQ.2.2.1 (cocycle_mem_V_of_fixes_generator_atEveryPrime z hL A hV δ' h0') (hV σ), add_comm (M.ab (cc σ.1)), add_left_inj] at h7
      have h8 : toV p (M.ab (cc δ'.1)) = act (res σ) (toV p (M.ab (cc δ.1))) :=
        (congrArg (toV p) h7).symm.trans (funext fun i => hQ.2.2.2.2 ⟨_, hQ.1 hσ⟩ hσ _ hm i)
      simp only [one_mulVec, rescaleMapHom_C, Pi.zero_apply, map_zero, sub_zero, h8, hB.1.2.2.2.2.2.2.1 _ hσ]
      exact congrArg C ((lies_over_res_atEveryPrime z hL A hio hres σ).2.1 _).symm⟩ k) 0
  simp only [one_mulVec, rescaleMapHom_C, Pi.smul_apply, smul_eq_mul, ← map_mul, C_injective.eq_iff] at h6
  have h0 : z.G.io (chi p ((res σ : padicInertiaSubgroup p) : padicAbsGaloisGroup p)) ≠ 0 := by
    rw [← norm_ne_zero_iff, z.G.io_norm, norm_chi_eq_one]; exact one_ne_zero
  rw [ringHom_padicInt_units_zpow]
  change z.G.io (chi p ((res σ : padicInertiaSubgroup p) : padicAbsGaloisGroup p)) ^ (-1 : ℤ) * σ.1 (ν k) = ν k
  rw [show σ.1 (ν k) = _ from h6, _root_.zpow_neg_one, inv_mul_cancel_left₀ h0]

end

end AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.SectionBlock
