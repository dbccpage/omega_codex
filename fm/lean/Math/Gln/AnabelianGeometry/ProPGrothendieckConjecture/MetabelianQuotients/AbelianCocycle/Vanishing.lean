import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MetabelianQuotients.AbelianCocycle.PowerSeries
import Gln.ForMathlib.Compatibility.MemLp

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
variable {x : z.G.CC} (hx : ∀ σ : isometricAutFixing A.H,
    z.G.io (chi p ((res σ : padicInertiaSubgroup p) : padicAbsGaloisGroup p)) * σ.1 x - x = - z.β (M.ab (cc σ.1)))
  (eβ : beta p z.G.io z.G.θ c = z.β)
  {n : ℕ} {W : Matrix (Fin M.FreeModuleRank) (Fin n) (padicIntMvPowerSeries p M.h)} {La : Matrix (Fin n) (Fin M.FreeModuleRank) (padicIntMvPowerSeries p M.h)}
  {g : padicIntMvPowerSeries p M.h} (hLa : La * W = g • (1 : Matrix (Fin n) (Fin n) _)) (hg : restrictSeriesHom z g ≠ 0)
  (hR : ∀ y ∈ ClosedSurfaceGroupGalois.Up.L0.Rad X.P.x, ∃ k, M.D y = W *ᵥ k)
include hP hX hB hio hres hV hx eβ hLa hg hR in
theorem series_eigenvector_and_derivative_relation (hq : ignoresCocycleFailure res cc fun y => saturationMatrix W La g *ᵥ M.D (liftToMarked X y)) {H : Subgroup (padicInertiaSubgroup p)} (hH : IsOpen (H : Set (padicInertiaSubgroup p)))
    (hW1 : ∀ σ ∈ act.G ⊓ H, ∀ f, ∃ t : padicIntMvPowerSeries p M.h, auxiliaryActionDatum p act U σ (fun r => W r f) = t • fun r => W r f)
    {y : Fin n → z.G.CC} (hW2 : ∀ f, IsEig z.β z.T (y f) fun r => W.map (restrictSeriesHom z) r f)
    {N : Fin (M.d + 1) → Fin M.FreeModuleRank → PowerSeries z.G.CC}
    (hS : hasHiggsComponents (fun δ : z.G.De => (saturationMatrix W La g).map (restrictSeriesHom z) *ᵥ expTwistedCochain z cc x δ.1) N) (k : Fin (M.d + 1)) :
    (saturationMatrix W La g).map (restrictSeriesHom z) *ᵥ N k = restrictSeriesHom z g • N k ∧
    (saturationMatrix W La g).map (restrictSeriesHom z) *ᵥ (restrictSeriesHom z g • ThetaConnection z.T (es x • N k) -
      (PowerSeries.X * derivative (R := z.G.CC) (restrictSeriesHom z g)) • (es x • N k) -
      ((1 + C x * PowerSeries.X) * restrictSeriesHom z g) • (es x • N k)) = 0 := by
  have hQ := saturationMatrix_mulVec_D_eq_zero_of_mem_rad hLa hR
  have hL' := map_leftInverse_mul_map_eq_smul_one z hLa
  have eQ := saturationMatrix_map W La g (restrictSeriesHom z)
  have hHy := W71.etaExistsUnique_holds₂ p
  have hQN : (saturationMatrix W La g).map (restrictSeriesHom z) *ᵥ N k = restrictSeriesHom z g • N k := by
    have h1 := HS_lin hS ((saturationMatrix W La g).map (restrictSeriesHom z)) fun δ _ _ => de_fixes_restrictSeriesHom z δ _
    have h2 := higgsComponents_smul_of_fixed hS _ fun δ => de_fixes_restrictSeriesHom z δ g
    rw [eQ] at h1 h2 ⊢
    simp only [saturationMatrix_mulVec_saturationMatrix hL'] at h1
    exact congrFun (HS_uniq hHy h1 h2) k
  have hΦW : ∀ σ : isometricAutFixing A.H, (res σ : padicInertiaSubgroup p) ∈ act.G ⊓ H → ∀ k, (saturationMatrix W La g).map (restrictSeriesHom z) *ᵥ
      sectionAction z.G z.β (U (res σ)) σ.1 (res σ : padicInertiaSubgroup p) (W.map (restrictSeriesHom z) *ᵥ k) = 0 := fun σ hσ k => by
    choose t ht using hW1 _ hσ
    have h1 : ∀ f r, ∑ l, onZ z.G.io z.β (U (res σ) r l) * rescaleMapHom σ.1 (z.G.io (chi p (res σ : padicInertiaSubgroup p)))
        (restrictSeriesHom z (W l f)) = restrictSeriesHom z (W r f) * restrictSeriesHom z (t f) := fun f r => by
      have h2 := congrFun (sectionAction_restrictSeriesHom (U := U) z hB.1 eβ hσ.1 (isometricAutFixing_lies_over_res z hL A hio hres σ) fun r => W r f) r
      rw [ht, Pi.smul_apply, smul_eq_mul, map_mul, mul_comm] at h2
      exact h2
    rw [show sectionAction z.G z.β (U (res σ)) σ.1 (res σ : padicInertiaSubgroup p) (W.map (restrictSeriesHom z) *ᵥ k) = W.map (restrictSeriesHom z) *ᵥ
      fun f => restrictSeriesHom z (t f) * rescaleMapHom σ.1 (z.G.io (chi p (res σ : padicInertiaSubgroup p))) (k f) from funext fun r => by
        simp only [sectionAction, semilinearMatrixAction₃, Matrix.mulVec, dotProduct, map_sum, map_mul, Matrix.map_apply, Finset.mul_sum,
          ← mul_assoc, ← h1, Finset.sum_mul]
        exact Finset.sum_comm, eQ, saturationMatrix_mulVec_mulVec_eq_zero hL']
  refine ⟨hQN, ?_⟩
  have hO : IsOpen ((act.G ⊓ H : Subgroup (padicInertiaSubgroup p)) : Set (padicInertiaSubgroup p)) := act.G_open.inter hH
  have h9 := eigen_equation_mod_of_action_mod (W71.Ch.three_le_prime₂ X) hB z.G hL A res hio hres _ hO eβ _ (fun _ => rfl) hW2 hL' hg
    (eQ ▸ hΦW) (N k) (eQ ▸ hQN) (fun σ hσ => ?_) x
  · rw [eQ]
    exact h9
  have hov := isometricAutFixing_lies_over_res z hL A hio hres σ
  set γ := rescaleMapHom σ.1 (z.G.io (chi p (res σ : padicInertiaSubgroup p))) (restrictSeriesHom z g) with hγ
  have γf : ∀ δ : z.G.De, mapSeriesCoeffs δ γ = γ := fun δ => by rw [hγ, act_restrictSeriesHom z hB.1 eβ hσ.1 hov, de_fixes_restrictSeriesHom]
  have hU : ∀ v, ((saturationMatrix W La g * U (res σ)).map (restrictSeriesHom z) *ᵥ fun l =>
      rescaleMapHom σ.1 (z.G.io (chi p (res σ : padicInertiaSubgroup p))) (v l)) = (saturationMatrix W La g).map (restrictSeriesHom z) *ᵥ
        sectionAction z.G z.β (U (res σ)) σ.1 (res σ : padicInertiaSubgroup p) v := fun v => by
    rw [Matrix.map_mul, ← mulVec_mulVec]
    congr 1
    funext r
    simp only [sectionAction, semilinearMatrixAction₃, Matrix.mulVec, dotProduct, Matrix.map_apply, restrictSeriesHom_apply]
  have h6 := mulVec_higgs_eq_chi_smul (W71.w71_Ex p).1 hHy hS (higgsComponents_smul_of_fixed hS γ γf) hov ((saturationMatrix W La g * U (res σ)).map (restrictSeriesHom z))
    (fun δ _ _ => de_fixes_restrictSeriesHom z δ _) (γ • (saturationMatrix W La g).map (restrictSeriesHom z) *ᵥ expTwistedCochain z cc x σ.1)
    ⟨{x0}, basePoint_finsetAlgebraicOver_FF z hL, fun δ hδ δ' e r => by
      have h0 := hδ x0 (Finset.mem_singleton_self _)
      have s0 : σ.1 x0 = x0 := σ.2.2 _ (GaussFieldAbelConverse.GaloisRestriction.re_x_H A)
      have h0' : δ'.1 x0 = x0 := by simpa [s0, h0] using e x0
      have h7 := mulVec_series_cocycle_apply hX z hL A hres hV hq hx hQ δ' h0' σ r
      rw [show δ'.1 * σ.1 = σ.1 * (isometricAutOfFixes z hL A δ h0).1 from RingEquiv.ext e,
        mulVec_series_cocycle_action hP hX hB z hL A hio hres hV hq hx eβ hQ σ hσ.1] at h7
      have h8 : (saturationMatrix W La g).map (restrictSeriesHom z) *ᵥ expTwistedCochain z cc x δ.1 = restrictSeriesHom z g • expTwistedCochain z cc x δ.1 -
          W.map (restrictSeriesHom z) *ᵥ (La.map (restrictSeriesHom z) *ᵥ expTwistedCochain z cc x δ.1) := by rw [eQ, saturationMatrix_mulVec]
      rw [hU, h8, sectionAction_sub, sectionAction_smul, mulVec_sub, hΦW σ hσ, sub_zero, mulVec_smul]
      simp only [Pi.smul_apply, smul_eq_mul, map_mul, γf, Pi.add_apply, isometricAutOfFixes] at h7 ⊢
      linear_combination -γ * h7⟩ k
  rw [hU, eQ] at h6
  exact h6
include hP hX hB hio hres hV hco hfac hx hg in
theorem abelian_cocycle_invariant_eq_zero (hcz : ∀ j a, c j (toV p a) = form (z.c j) a)
    (hab : ∀ m : Fin M.FreeModuleRank → padicIntMvPowerSeries p M.h, ∀ a, dd z.β M.δ (fun r => onZ z.G.io z.β (m r)) = es (z.β a) - 1 →
      a = ∑ r, MvPowerSeries.constantCoeff (m r) • M.δ r)
    (hdd : ∀ v ∈ M.up.V, dd z.β M.δ (fun r => onZ z.G.io z.β (M.D v r)) = es (z.β (M.ab (X.pr v))) - 1)
    {y : Fin n → z.G.CC} (hW2 : ∀ f, IsEig z.β z.T (y f) fun r => W.map (restrictSeriesHom z) r f)
    (hW : ∀ f, dd z.β M.δ (fun r => W.map (restrictSeriesHom z) r f) = 0)
    (hS : hasHiggsComponents (fun δ : z.G.De => (saturationMatrix W La g).map (restrictSeriesHom z) *ᵥ expTwistedCochain z cc x δ.1) fun _ => 0) :
    z.G.hy (fun δ => M.ab (cc δ.1)) = 0 := by
  have hψ : ∀ j (m : Fin M.FreeModuleRank → padicIntMvPowerSeries p M.h), constantCoeffForm (fun r => z.G.io (form (z.c j) (M.δ r)))
      (fun r => restrictSeriesHom z (m r)) = z.G.io (form (z.c j) (∑ r, MvPowerSeries.constantCoeff (m r) • M.δ r)) :=
    fun j m => by
    simp only [constantCoeffForm_apply, restrictSeriesHom_apply, onZ_const, form, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, map_sum,
      map_mul, Finset.mul_sum, Finset.sum_mul, mul_assoc]
    exact Finset.sum_comm
  obtain ⟨m, u, hu⟩ := exists_eq_X_pow_mul_unit hg
  have h1 : ∀ j k, z.G.frm (z.c j) (fun i => z.G.hy (fun δ => M.ab (cc δ.1)) i k) = 0 := fun j k => by
    obtain ⟨v, hv⟩ := exists_constantCoeffForm_eq_coboundary ((saturationMatrix W La g).map (restrictSeriesHom z)) (fun r => z.G.io (form (z.c j) (M.δ r))) m (fun δ _ _ => de_fixes_restrictSeriesHom z δ _)
      (fun δ r => δ.2.2 _ (pointMap_io_mem_FF z.G _)) (fun v hv => functional_eq_zero_of_jet_mulVec_vanish hW2 (sum_constantCoeff_T_mul_form_delta hP hX hB z hcz j) (fun f => by
        refine (hψ j fun r => W r f).trans ?_
        rw [← hab _ 0 (by
          rw [show z.β 0 = 0 from (pointMap_padicInt_linear (beta_eq_sum_single₂ z)).1, expSeries_zero₅, sub_self, ← hW f]
          simp only [Matrix.map_apply, restrictSeriesHom_apply])]
        simp [form]) hu v (saturationMatrix_map W La g (restrictSeriesHom z) ▸ hv)) hS
    obtain ⟨v', hv'⟩ := exists_form_coboundary_expansion (((W71.etaExistsUnique_holds₂ p _ M.h z.G).2.1 _
      (GHom_ab_cocycle GaussFieldAbelConverse.restrictionToOpenSubgroup_holds₂ X M z L x0 F hL A res cc hres hV hco hfac)).1) (z.c j)
    have h2 := kummer_coefficients_unique (W71.etaExistsUnique_holds₂ p) hv' (ζ' := 0) (u' := v) (gaussField_eventually_mono (gaussField_eventually_and hv
      ⟨{x0}, basePoint_finsetAlgebraicOver_FF z hL, fun δ hδ => hδ x0 (Finset.mem_singleton_self _)⟩) fun δ hδ => ⟨by simp, by
        have h3 := hδ.1
        rw [expTwistedCochain, constantCoeffForm_smul, eigensection_constantCoeff_es, one_mul, hψ,
          ← hab _ _ (hdd _ (liftToMarked_mem (cocycle_mem_V_of_fixes_basePoint z hL A hV δ hδ.2))), pr_liftToMarked] at h3
        simpa [isometricAutOfFixes] using h3⟩)
    exact (mul_eq_zero.1 (congrFun h2 k)).resolve_right (gaussField_theta_ne_zero₂ k)
  funext i k
  have h2 : (fun i => z.G.hy (fun δ => M.ab (cc δ.1)) i k) ᵥ* (AbsoluteGrothendieck.GaussPointSenTheory.SenOperator.linearFormMatrix c up).map z.G.io = 0 := by
    funext l
    refine Fin.addCases (fun j => ?_) (fun l => ?_) l
    · refine Eq.trans ?_ (h1 j k)
      rw [Matrix.vecMul, dotProduct, GF.frm]
      refine Finset.sum_congr rfl fun i _ => ?_
      have e : (Pi.single i 1 : padicRationalSpace p M.h) = toV p (Pi.single i 1) := funext fun k => by
        by_cases hk : k = i
        · subst hk
          simp [toV]
        · simp [toV, hk]
      simp only [Matrix.map_apply, AbsoluteGrothendieck.GaussPointSenTheory.SenOperator.linearFormMatrix, AbsoluteGrothendieck.GaussPointSenTheory.SenOperator.appendedLinearForms, Fin.append_left, e, hcz]
      simp [form, Pi.single_apply, apply_ite, mul_comm]
    · refine Eq.trans ?_ (form_basis_abelian_cocycle_eq_zero hP hB z hL A hio hres hV hco hfac l k)
      rw [Matrix.vecMul, dotProduct, GF.frm]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [Matrix.map_apply, AbsoluteGrothendieck.GaussPointSenTheory.SenOperator.linearFormMatrix, AbsoluteGrothendieck.GaussPointSenTheory.SenOperator.appendedLinearForms, Fin.append_right, mul_comm]
  have h3 := congrArg (· ᵥ* (AbsoluteGrothendieck.GaussPointSenTheory.SenOperator.linearFormMatrixInv c up).map z.G.io) h2
  simp only [vecMul_vecMul, ← Matrix.map_mul, O.linearFormMatrix_mul_linearFormMatrixInv hB.1, zero_vecMul] at h3
  simpa using congrFun h3 i
end
end ProPGrothendieck.MetabelianQuotients
