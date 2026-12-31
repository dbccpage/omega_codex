import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MetabelianQuotients.AbelianCocycle.Solution

namespace ProPGrothendieck.MetabelianQuotients
open AbsoluteGrothendieck AbsoluteGrothendieck.CompleteCurveLocalTheorem AbsoluteGrothendieck.CompleteCurveLocalTheorem.Pt AbsoluteGrothendieck.CompleteCurveLocalTheorem.L0 AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.IwasawaAlgebraModules
  AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.W71.Sn AbsoluteGrothendieck.W71.Ch AbsoluteGrothendieck.W71.Js Filter Topology PowerSeries Matrix
noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : Ctx p} {M : Mod X}
variable {act : OpenInertiaAction p M.h} {U : padicInertiaSubgroup p → Matrix (Fin M.FreeModuleRank) (Fin M.FreeModuleRank) (padicIntMvPowerSeries p M.h)}
  {c : Fin (M.d + 1) → (padicRationalSpace p M.h →+ ℂ_[p])} {up : Fin M.e → (padicRationalSpace p M.h →+ ℂ_[p])}
  (hP : Pair p X.P.ρ M.up.V act M.up.ab)
  (hX : IsFoxDerivationMatrix (R := M.FreeModuleRank) (m := 0) p X.P.ρ M.up.V M.up.V act M.up.ab M.up.b Fin.elim0 M.D U)
  (hB : Bare p M.d M.e M.FreeModuleRank act c up U M.T)
variable (z : Pt M) {L : Subfield z.G.CC} {x0 : z.G.CC} {F : Polynomial z.G.CC} (hL : GaussFieldAbelConverse.GenOver z.G.FF L x0 F)
  (A : GaussFieldAbelConverse.GaussFieldArithmeticForm (z.G.ext hL)) {res : isometricAutFixing A.H →* A.U} {cc : RingAut z.G.CC → X.F} (hio : A.io = z.G.io)
  (hres : GaussFieldAbelConverse.IsRes A res) (hV : ∀ σ : isometricAutFixing A.H, cc σ.1 ∈ M.V)
  (hco : ignoresCocycleFailure res cc M.ab) (hfac : ∀ k : ℕ, pS A.H cc {y | ∀ i, (p : ℤ_[p]) ^ k ∣ M.ab y i})
variable {Q : Matrix (Fin M.FreeModuleRank) (Fin M.FreeModuleRank) (padicIntMvPowerSeries p M.h)} (hq : ignoresCocycleFailure res cc fun y => Q *ᵥ M.D (liftToMarked X y)) {x : z.G.CC} (hx : ∀ σ : isometricAutFixing A.H,
    z.G.io (chi p ((res σ : padicInertiaSubgroup p) : padicAbsGaloisGroup p)) * σ.1 x - x = - z.β (M.ab (cc σ.1)))
  (eβ : beta p z.G.io z.G.θ c = z.β)
  (hQ : ∀ y ∈ ClosedSurfaceGroupGalois.Up.L0.Rad X.P.x, Q *ᵥ M.D y = 0)
include hres in
theorem apply_cocycle_mul_eq_of_fixes {Y : Type} {f : X.F → Y} (h : ignoresCocycleFailure res cc f) (δ : z.G.De) (h0 : δ.1 x0 = x0) (τ : isometricAutFixing A.H) : f (cc (δ.1 * τ.1)) = f (cc δ.1 * cc τ.1) := by
  simpa [isometricAutOfFixes] using h (isometricAutOfFixes z hL A δ h0) τ 1 (by rw [res_isometricAutOfFixes_eq_one z hL A hres]; rfl)
include hP hB hio hres hV hco hfac in
theorem form_basis_abelian_cocycle_eq_zero (l : Fin M.e) (k : Fin (M.d + 1)) :
    z.G.frm (fun i => up l (Pi.single i 1)) (fun i => z.G.hy (fun δ => M.ab (cc δ.1)) i k) = 0 := by
  have hQ := pair_of_pair_cover M act hP
  obtain ⟨u, hu⟩ := exists_form_coboundary_expansion (((W71.etaExistsUnique_holds₂ p _ M.h z.G).2.1 _
    (GHom_ab_cocycle GaussFieldAbelConverse.restrictionToOpenSubgroup_holds₂ X M z L x0 F hL A res cc hres hV hco hfac)).1) fun i => up l (Pi.single i 1)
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
      have h7 := apply_cocycle_mul_eq_of_fixes z hL A hres hco δ' h0' σ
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
include hX hres hV hq hQ in
theorem mulVec_cocycle_twisted_mul (δ : z.G.De) (h0 : δ.1 x0 = x0) (τ : isometricAutFixing A.H) (r : Fin M.FreeModuleRank) :
    restrictSeriesHom z ((Q *ᵥ M.D (liftToMarked X (cc (δ.1 * τ.1)))) r) = restrictSeriesHom z ((Q *ᵥ M.D (liftToMarked X (cc δ.1))) r) +
      es (z.β (M.ab (cc δ.1))) * mapSeriesCoeffs δ (restrictSeriesHom z ((Q *ᵥ M.D (liftToMarked X (cc τ.1))) r)) := by
  rw [apply_cocycle_mul_eq_of_fixes z hL A hres hq δ h0 τ, mulVec_D_liftToMarked_mul hX hQ (cocycle_mem_V_of_fixes_basePoint z hL A hV δ h0) (hV τ), Pi.add_apply, Pi.smul_apply,
    smul_eq_mul, map_add, map_mul, restrictSeriesHom_th, de_fixes_restrictSeriesHom]
include hX hres hV hq hx hQ in
theorem mulVec_series_cocycle_apply (δ : z.G.De) (h0 : δ.1 x0 = x0) (τ : isometricAutFixing A.H) (r : Fin M.FreeModuleRank) :
    (Q.map (restrictSeriesHom z) *ᵥ expTwistedCochain z cc x (δ.1 * τ.1)) r = (Q.map (restrictSeriesHom z) *ᵥ expTwistedCochain z cc x δ.1) r +
      mapSeriesCoeffs δ ((Q.map (restrictSeriesHom z) *ᵥ expTwistedCochain z cc x τ.1) r) := by
  simp only [mulVec_expTwistedCochain_apply, mulVec_cocycle_twisted_mul hX z hL A hres hV hq hQ δ h0, map_mul, fieldExtension_map_es, mul_add, ← mul_assoc, ← expSeries_add₅]
  congr 3
  rw [RingHom.coe_coe, map_neg]
  linear_combination sub_eq_neg_beta_ab_of_fixed z hL A hres hx δ h0
include hP hX hB hio hres hV hq hx eβ hQ in
theorem mulVec_series_cocycle_action (σ : isometricAutFixing A.H) (hσ : (res σ : padicInertiaSubgroup p) ∈ act.G) (τ : isometricAutFixing A.H) :
    Q.map (restrictSeriesHom z) *ᵥ expTwistedCochain z cc x (σ.1 * τ.1) = Q.map (restrictSeriesHom z) *ᵥ expTwistedCochain z cc x σ.1 + Q.map (restrictSeriesHom z) *ᵥ
      sectionAction z.G z.β (U (res σ)) σ.1 (res σ : padicInertiaSubgroup p) (expTwistedCochain z cc x τ.1) := by
  have hP' := pair_of_pair_cover M act hP
  have h2 : Q *ᵥ M.D (liftToMarked X (cc (σ.1 * τ.1))) = Q *ᵥ M.D (liftToMarked X _) := hq σ τ ⟨_, hP'.1 hσ⟩ rfl
  have h5 : rescaleMapHom σ.1 (z.G.io (chi p (res σ : padicInertiaSubgroup p))) (es (-x)) = es (-x) * es (z.β (M.ab (cc σ.1))) := by
    rw [semilinearMap_es, ← expSeries_add₅, RingHom.coe_coe, map_neg]
    congr 1
    linear_combination -hx σ
  funext r
  rw [Pi.add_apply, mulVec_expTwistedCochain_apply, mulVec_expTwistedCochain_apply, expTwistedCochain, sectionAction_smul, sectionAction_restrictSeriesHom z hB.1 eβ hσ (isometricAutFixing_lies_over_res z hL A hio hres σ),
    mulVec_smul, map_restrictSeriesHom_mulVec, h5, h2, mulVec_D_liftToMarked_mul hX hQ (hV σ) ((hP'.2.1 ⟨_, hP'.1 hσ⟩ hσ _).mpr (hV τ)),
    mulVec_D_liftToMarked_rho hP hX hQ _ hσ (hV τ)]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, map_add, map_mul, restrictSeriesHom_th]
  ring
include hX hres hV hq hx hQ in
theorem exists_holomorphic_series_of_cocycle (hf : ∀ k : ℕ, pS A.H cc {y | ∀ i, (Q *ᵥ M.D (liftToMarked X y)) i ∈ padicSeriesMaximalIdeal p M.h ^ k}) : ∃ N : Fin (M.d + 1) → Fin M.FreeModuleRank → PowerSeries z.G.CC, (∀ k r, Hol z.β ((es x • N k) r)) ∧
    hasHiggsComponents (fun δ : z.G.De => Q.map (restrictSeriesHom z) *ᵥ expTwistedCochain z cc x δ.1) N := by
  classical
  have hβ := beta_eq_sum_single₂ z
  choose w hw1 hw2 using fun r => W71.higgsComponentsHolomorphic_holds p _ M.h z.G z.β x (fun δ => M.ab (cc δ.1))
    (fun δ => restrictSeriesHom z ((Q *ᵥ M.D (liftToMarked X (cc δ.1))) r)) {x0} hβ (beta_mem_FF₂ z) (basePoint_finsetAlgebraicOver_FF z hL)
    (fun δ h0 => sub_eq_neg_beta_ab_of_fixed z hL A hres hx δ (h0 x0 (Finset.mem_singleton_self _)))
    (fun δ τ h0 h1 => mulVec_cocycle_twisted_mul hX z hL A hres hV hq hQ δ (h0 x0 (Finset.mem_singleton_self _))
      (isometricAutOfFixes z hL A τ (h1 x0 (Finset.mem_singleton_self _))) r)
    fun ρ Ξ ρ0 ρt ρω hΞ ε ε0 => by
      obtain ⟨k, hk⟩ := W71.w71_Cont p z.G.CC z.G.io M.h z.β z.G.io_norm hβ ρ Ξ ρ0 ρt ρω hΞ ε ε0
      obtain ⟨T, hT, e⟩ := hf k
      refine ⟨insert x0 T, fun s hs => (Finset.mem_insert.mp hs).elim (fun e => e ▸ W71.Pn.isAlgebraicOverSubfield_generator_of_genOver hL)
        fun hs => ?_, fun δ hδ => ?_⟩
      · obtain ⟨q, q0, q1, q2⟩ := hT s hs
        exact W71.Pn.isAlgebraicOverSubfield_trans_of_genOver hL ⟨q, q0, fun n => A.H_le (q1 n), q2⟩
      · simp only [restrictSeriesHom_apply]
        exact hk _ (e (isometricAutOfFixes z hL A δ (hδ x0 (Finset.mem_insert_self _ _))) (fun s hs => hδ s (Finset.mem_insert_of_mem hs)) r)
  refine ⟨fun k r => es (-x) * w r k, fun k r => ?_, hasHiggsComponents_of_coeff (by simpa only [mulVec_expTwistedCochain_apply] using hw2)⟩
  rw [Pi.smul_apply, smul_eq_mul, ← mul_assoc, ← expSeries_add₅, add_neg_cancel, expSeries_zero₅, one_mul]
  exact hw1 r k
end
end ProPGrothendieck.MetabelianQuotients
