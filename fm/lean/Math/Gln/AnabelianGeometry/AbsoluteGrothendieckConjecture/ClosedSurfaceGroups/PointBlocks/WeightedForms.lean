import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.PointBlocks.FormsKillingCusps

namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem.Pt
open AbsoluteGrothendieck.CompleteCurveLocalTheorem.L0 AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.IwasawaAlgebraModules
  AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.W71.Sn AbsoluteGrothendieck.W71.Ch AbsoluteGrothendieck.W71.Js Filter Topology PowerSeries Matrix
noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : Ctx p} {M : Mod X}

theorem exists_form_coboundary_expansion {g h : ℕ} {G : GaussField₂ p g} {P : G.De → Fin h → ℤ_[p]} {ζ : Fin h → Fin g → G.CC} (hP : G.IsEtaFormOf P ζ)
    (cv : Fin h → ℂ_[p]) : ∃ u : G.CC, G.HoldsOnOpenGaussSubgroup fun σ =>
      (∀ k, σ.1 (G.frm cv (fun i => ζ i k) * G.θ k) = G.frm cv (fun i => ζ i k) * G.θ k) ∧
      G.io (form cv (P σ)) - ∑ k, G.frm cv (fun i => ζ i k) * G.θ k * G.zp (G.κ k σ) = σ.1 u - u := by
  obtain ⟨u, hu⟩ := hP
  refine ⟨G.frm cv u, gaussField_eventually_mono hu fun σ hσ => ?_⟩
  have h1 : ∀ a, σ.1 (G.io a) = G.io a := fun a => σ.2.2 _ (pointMap_io_mem_FF G a)
  refine ⟨fun k => by simp only [GF.frm, map_mul, map_sum, h1, hσ.1, σ.2.2 _ (theta_mem_baseField G k)], ?_⟩
  simp only [GF.frm, form, map_mul, map_sum, h1, Finset.sum_mul]
  rw [Finset.sum_comm, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← mul_sub, ← hσ.2 i, mul_sub, Finset.mul_sum, mul_comm]
  exact congrArg₂ _ rfl (Finset.sum_congr rfl fun k _ => by ring)

variable {act : OpenInertiaAction p M.h} {U : padicInertiaSubgroup p → Matrix (Fin M.FreeModuleRank) (Fin M.FreeModuleRank) (padicIntMvPowerSeries p M.h)}
  {c : Fin (M.d + 1) → (padicRationalSpace p M.h →+ ℂ_[p])} {up : Fin M.e → (padicRationalSpace p M.h →+ ℂ_[p])}
  (hP : Pair p X.P.ρ M.up.V act M.up.ab)
  (hX : IsFoxDerivationMatrix (R := M.FreeModuleRank) (m := 0) p X.P.ρ M.up.V M.up.V act M.up.ab M.up.b Fin.elim0 M.D U)
  (hB : Bare p M.d M.e M.FreeModuleRank act c up U M.T)

include hP hX hB in
theorem sum_constantCoeff_T_mul_form_delta (z : Pt M) (hcz : ∀ j a, c j (toV p a) = form (z.c j) a) (j : Fin (M.d + 1)) (r : Fin M.FreeModuleRank) :
    ∑ l, constantCoeff (z.T l r) * z.G.io (form (z.c j) (M.δ l)) = z.G.io (form (z.c j) (M.δ r)) := by
  obtain ⟨H0, H1, n1, c', hGal, hSen⟩ := hB.2
  obtain ⟨t, u0, hL⟩ := hSen.2.2.2.2.1
  have hdZ := dZ_foxDerivative_eq_th_sub_one M.up.ex.2.1 hP.2.2.1 hX.1 hX.2.1 hX.2.2.2.1
  have hH0 := W71.equivariantMapCommutesWithTheta_holds p (W71.Ch.three_le_prime₂ X) M.d M.e M.FreeModuleRank act c up U M.T hB act.G (fun r => th p (M.δ r) - 1)
    act.G_open (fun σ hσ r => by
      have h1 := hX.2.2.2.2 ⟨σ, hP.1 hσ⟩ hσ (M.up.b r) (M.up.b r).2
      have h2 : M.D (M.up.b r) = Pi.single r 1 := hX.2.1 r
      rw [h2, OpenGroupFoxCalculus.omv_single_eq_column] at h1
      have h3 := hdZ ⟨_, (hP.2.1 ⟨σ, hP.1 hσ⟩ hσ _).mpr (M.up.b r).2⟩
      have h4 : M.D (X.P.ρ ⟨σ, hP.1 hσ⟩ (M.up.b r)) = fun i => U σ i r := h1
      rw [h4, OpenGroupFoxCalculus.binomialMonomial_action_eq_openActionSubst hP ⟨σ, hP.1 hσ⟩ hσ (M.up.b r).2] at h3
      refine h3.trans ?_
      rw [eq_sub_of_add_eq (OpenGroupFoxCalculus.openActionSubst_add act σ (th p (M.δ r) - 1) 1).symm, sub_add_cancel,
        OpenGroupFoxCalculus.openActionSubst_map_one]
      rfl) t u0 hL r
  have hE := ((W71.restrictionToSigmaRingHom_holds p M.d M.e c up z.G.CC z.G.io (Pi.single j 1)).2.2.2 act t u0 hB.1 hL).2.2
  set β := beta p z.G.io (Pi.single j 1) c
  have e1 : ∀ a, β a = z.G.io (form (z.c j) a) := fun a => by simp [β, beta, Pi.single_apply, hcz]
  have hth := (W71.discFunctionProperties_holds₃ p z.G.CC z.G.io M.h β z.G.io_norm fun a => by
    rw [e1, form_eq_sum_form_single, map_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [map_mul, e1]).2.2.2.2.2.2.2.2.1
  have h3 : ∀ l, onS z.G.io β (MvPowerSeries.map (GaussFieldAbelConverse.zc p) (th p (M.δ l) - 1)) = es (β (M.δ l)) - 1 := fun l => by
    rw [← hth, ← restrictionToSigmaHom_apply, map_sub, map_sub, map_one, map_one, restrictionToSigmaHom_apply]
    rfl
  have h2 := congrArg (restrictionToSigmaHom z.G.io β) hH0
  simp only [map_sum, map_mul, restrictionToSigmaHom_apply, hE, h3] at h2
  have h4 := congrArg (fun f => constantCoeff (derivative (R := z.G.CC) f)) h2
  simp only [map_sum, Derivation.leibniz, smul_eq_mul, map_add, map_mul, map_sub, eigensection_derivative_es, eigensection_constantCoeff_es,
    map_one, sub_self, zero_mul, add_zero, zero_add, Derivation.map_one_eq_zero, sub_zero, constantCoeff_C, mul_one,
    onS_const, constantCoeff_X, derivative_X, e1] at h4
  rw [h4]
  exact Finset.sum_congr rfl fun l _ => by rw [Pt.T, Matrix.map_apply, onS_const]

variable (z : Pt M) {L : Subfield z.G.CC} {x0 : z.G.CC} {F : Polynomial z.G.CC} (hL : GaussFieldAbelConverse.GenOver z.G.FF L x0 F)
  (A : GaussFieldAbelConverse.GaussFieldArithmeticForm (z.G.ext hL)) {res : isometricAutFixing A.H →* A.U} {cc : RingAut z.G.CC → X.F} (hio : A.io = z.G.io)
  (hres : GaussFieldAbelConverse.IsRes A res) (hV : ∀ σ : isometricAutFixing A.H, cc σ.1 ∈ M.V)
  (hco : ∀ (σ τ : isometricAutFixing A.H) (u : X.H0), (u : padicInertiaSubgroup p) = res σ → cc (σ * τ).1 = cc σ.1 * X.ρ u (cc τ.1))
  (hfac : ∀ W : Subgroup X.F, IsOpen (W : Set X.F) →
    factorsThroughFiniteQuotient A.H fun σ => (QuotientGroup.mk (cc σ.1) : X.F ⧸ W))

def isometricAutOfFixes (δ : z.G.De) (h0 : δ.1 x0 = x0) : isometricAutFixing A.H :=
  ⟨δ.1, δ.2.1, fun a ha => W71.Pn.ringAut_fixes_of_genOver hL δ.1 δ.2.2 h0 a (A.H_le ha)⟩

include hres in
theorem res_isometricAutOfFixes_eq_one (δ : z.G.De) (h0 : δ.1 x0 = x0) : res (isometricAutOfFixes z hL A δ h0) = 1 :=
  ((((GaussFieldAbelConverse.restrictionToOpenSubgroup_holds₂ p z.G.CC (z.G.ext hL) A).2.2.2.2 res hres).2.1 _).mpr (W71.Pn.ringAut_fixes_of_genOver hL δ.1 δ.2.2 h0))

include hres hco in
theorem cocycle_mul_of_fixes_basePoint (δ : z.G.De) (h0 : δ.1 x0 = x0) (τ : isometricAutFixing A.H) : cc (δ.1 * τ.1) = cc δ.1 * cc τ.1 := by
  simpa [isometricAutOfFixes] using hco (isometricAutOfFixes z hL A δ h0) τ 1 (by rw [res_isometricAutOfFixes_eq_one z hL A hres]; rfl)

include hV in
theorem cocycle_mem_V_of_fixes_basePoint (δ : z.G.De) (h0 : δ.1 x0 = x0) : cc δ.1 ∈ M.V := hV (isometricAutOfFixes z hL A δ h0)

include hio hres in
theorem isometricAutFixing_lies_over_res (σ : isometricAutFixing A.H) : z.G.IsIsometricAutomorphismOver σ.1 (res σ : padicInertiaSubgroup p) :=
  ⟨σ.2.1, fun a => by have := hres σ a; rwa [hio] at this, fun k => σ.2.2 _ (y_mem_arithmeticForm_H A k)⟩

include hL in
theorem basePoint_finsetAlgebraicOver_FF : finsetAlgebraicOver z.G.FF {x0} := fun _ hs => Finset.mem_singleton.mp hs ▸ W71.Pn.isAlgebraicOverSubfield_generator_of_genOver hL

include hP hB hio hres hV hco hfac in
theorem weight_zero_form_eta_eq_zero (l : Fin M.e) (k : Fin (M.d + 1)) :
    z.G.frm (fun i => up l (Pi.single i 1)) (fun i => z.G.hy (fun δ => M.ab (cc δ.1)) i k) = 0 := by
  have hQ := pair_of_pair_cover M act hP
  obtain ⟨u, hu⟩ := exists_form_coboundary_expansion (((W71.etaExistsUnique_holds₂ p _ M.h z.G).2.1 _
    (gHom_ab_comp_of_factorsThroughFiniteQuotient GaussFieldAbelConverse.restrictionToOpenSubgroup_holds₂ X M z L x0 F hL A res cc hres hV hco hfac)).1) fun i => up l (Pi.single i 1)
  set ν := fun k => z.G.frm (fun i => up l (Pi.single i 1)) (fun i => z.G.hy (fun δ => M.ab (cc δ.1)) i k) * z.G.θ k
  have hf : ∀ a, form (fun i => up l (Pi.single i 1)) a = up l (toV p a) := fun a =>
    (PointsSpecialisationsForms.Tp.continuous_addHom_toV_eq_sum _ (hB.1.2.2.2.1 l) a).symm
  have hS : hasHiggsComponents (R := 1) (fun δ _ => C (z.G.io (up l (toV p (M.ab (cc δ.1)))))) fun k _ => C (ν k) :=
    ⟨fun _ => C u, fun n => gaussField_eventually_mono hu fun δ hδ _ => ⟨fun j => by simp [show δ.1 (ν j) = ν j from hδ.1 j], by
      simp only [map_C, ← map_mul, ← map_sum, ← map_sub, ← hf, RingHom.coe_coe]
      rw [hδ.2, sub_self, map_zero]
      exact dvd_zero _⟩⟩
  refine (mul_eq_zero.1 (show ν k = 0 from ?_)).resolve_right (gaussField_theta_ne_zero₂ k)
  refine ((GaussFieldAbelConverse.axFixedFieldsTwistedInvariants_holds₂ p z.G.CC (z.G.ext hL) A res (W71.Ch.three_le_prime₂ X) hres).2.2 _ act.G_open).1 (-1) _
    (by norm_num) fun σ hσ => ?_
  have h6 := congrFun (HS_eqv (W71.w71_Ex p).1 (W71.etaExistsUnique_holds₂ p) hS (isometricAutFixing_lies_over_res z hL A hio hres σ) 1
    (fun δ i k => by simp [Matrix.one_apply, apply_ite (mapSeriesCoeffs δ)]) 0 ⟨{x0}, basePoint_finsetAlgebraicOver_FF z hL, fun δ hδ δ' e r => by
      have h0 := hδ x0 (Finset.mem_singleton_self _)
      have s0 : σ.1 x0 = x0 := σ.2.2 _ (GaussFieldAbelConverse.GaloisRestriction.re_x_H A)
      have h0' : δ'.1 x0 = x0 := by simpa [s0, h0] using e x0
      have h7 := congrArg M.ab (cocycle_mul_of_fixes_basePoint z hL A hres hco δ' h0' σ)
      have hm := hV (isometricAutOfFixes z hL A δ h0)
      rw [show δ'.1 * σ.1 = (σ * isometricAutOfFixes z hL A δ h0).1 from RingEquiv.ext e, hco σ _ ⟨_, hQ.1 hσ⟩ rfl,
        OpenGroupFoxCalculus.abelianCoords_mul hQ.2.2.1 (hV σ) ((hQ.2.1 ⟨_, hQ.1 hσ⟩ hσ _).2 hm),
        OpenGroupFoxCalculus.abelianCoords_mul hQ.2.2.1 (cocycle_mem_V_of_fixes_basePoint z hL A hV δ' h0') (hV σ), add_comm (M.ab (cc σ.1)), add_left_inj] at h7
      have h8 : toV p (M.ab (cc δ'.1)) = act (res σ) (toV p (M.ab (cc δ.1))) :=
        (congrArg (toV p) h7).symm.trans (funext fun i => hQ.2.2.2.2 ⟨_, hQ.1 hσ⟩ hσ _ hm i)
      simp only [one_mulVec, rescaleMapHom_C, Pi.zero_apply, map_zero, sub_zero, h8, hB.1.2.2.2.2.2.2.1 _ hσ]
      exact congrArg C ((isometricAutFixing_lies_over_res z hL A hio hres σ).2.1 _).symm⟩ k) 0
  simp only [one_mulVec, rescaleMapHom_C, Pi.smul_apply, smul_eq_mul, ← map_mul, C_injective.eq_iff] at h6
  have h0 : z.G.io (chi p ((res σ : padicInertiaSubgroup p) : padicAbsGaloisGroup p)) ≠ 0 := by
    rw [← norm_ne_zero_iff, z.G.io_norm, norm_chi_eq_one]; exact one_ne_zero
  rw [ringHom_padicInt_units_zpow]
  change z.G.io (chi p ((res σ : padicInertiaSubgroup p) : padicAbsGaloisGroup p)) ^ (-1 : ℤ) * σ.1 (ν k) = ν k
  rw [show σ.1 (ν k) = _ from h6, _root_.zpow_neg_one, inv_mul_cancel_left₀ h0]

end
end AbsoluteGrothendieck.CompleteCurveLocalTheorem.Pt
