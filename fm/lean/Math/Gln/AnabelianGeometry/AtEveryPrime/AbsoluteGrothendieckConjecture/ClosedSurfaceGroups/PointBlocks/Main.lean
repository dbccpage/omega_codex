import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.PointBlocks.Main
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.PointBlocks.SolutionAndEigensection
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.PointBlocks.HiggsEquation
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.SurfaceGroupStatements

namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem.Pt
open AbsoluteGrothendieck.CompleteCurveLocalTheorem.L0 AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.IwasawaAlgebraModules
  AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.W71.Sn AbsoluteGrothendieck.W71.Ch AbsoluteGrothendieck.W71.Js Filter Topology PowerSeries Matrix

noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : CtxAtEveryPrime p} {M : ModAtEveryPrime X}
variable {act : OpenInertiaAction p M.h} {U : padicInertiaSubgroup p → Matrix (Fin M.FreeModuleRank) (Fin M.FreeModuleRank) (padicIntMvPowerSeries p M.h)}
  {c : Fin (M.d + 1) → (padicRationalSpace p M.h →+ ℂ_[p])} {up : Fin M.e → (padicRationalSpace p M.h →+ ℂ_[p])}
  (hP : Pair p X.P.ρ M.up.V act M.up.ab)
  (hX : IsFoxDerivationMatrix (R := M.FreeModuleRank) (m := 0) p X.P.ρ M.up.V M.up.V act M.up.ab M.up.b Fin.elim0 M.D U)
  (hB : Bare p M.d M.e M.FreeModuleRank act c up U M.T)
variable (z : PtAtEveryPrime M) {L : Subfield z.G.CC} {x0 : z.G.CC} {F : Polynomial z.G.CC} (hL : GaussFieldAbelConverse.GenOver z.G.FF L x0 F)
  (A : GaussFieldAbelConverse.GaussFieldArithmeticForm (z.G.ext hL)) {res : isometricAutFixing A.H →* A.U} {cc : RingAut z.G.CC → X.F} (hio : A.io = z.G.io)
  (hres : GaussFieldAbelConverse.IsRes A res) (hV : ∀ σ : isometricAutFixing A.H, cc σ.1 ∈ M.V)
  (hco : ∀ (σ τ : isometricAutFixing A.H) (u : X.H0), (u : padicInertiaSubgroup p) = res σ → cc (σ * τ).1 = cc σ.1 * X.ρ u (cc τ.1))
  (hfac : ∀ W : Subgroup X.F, IsOpen (W : Set X.F) →
    factorsThroughFiniteQuotient A.H fun σ => (QuotientGroup.mk (cc σ.1) : X.F ⧸ W))
variable {x : z.G.CC} (hx : ∀ σ : isometricAutFixing A.H,
    z.G.io (chi p ((res σ : padicInertiaSubgroup p) : padicAbsGaloisGroup p)) * σ.1 x - x = - z.β (M.ab (cc σ.1)))
  (eβ : beta p z.G.io z.G.θ c = z.β)
  {n : ℕ} {W : Matrix (Fin M.FreeModuleRank) (Fin n) (padicIntMvPowerSeries p M.h)} {La : Matrix (Fin n) (Fin M.FreeModuleRank) (padicIntMvPowerSeries p M.h)}
  {g : padicIntMvPowerSeries p M.h} (hLa : La * W = g • (1 : Matrix (Fin n) (Fin n) _)) (hg : restrictSeriesHomAtEveryPrime z g ≠ 0)
  (hR : ∀ y ∈ ClosedSurfaceGroupGalois.Up.L0.Rad X.P.x, ∃ k, M.D y = W *ᵥ k)

include hP hX hB hio hres hV hco hfac hx hg in
theorem hy_ab_eq_zero_of_higgs_solution_zero_atEveryPrime (hcz : ∀ j a, c j (toV p a) = form (z.c j) a)
    (hab : ∀ m : Fin M.FreeModuleRank → padicIntMvPowerSeries p M.h, ∀ a, dd z.β M.δ (fun r => onZ z.G.io z.β (m r)) = es (z.β a) - 1 →
      a = ∑ r, MvPowerSeries.constantCoeff (m r) • M.δ r)
    (hdd : ∀ v ∈ M.up.V, dd z.β M.δ (fun r => onZ z.G.io z.β (M.D v r)) = es (z.β (M.ab (X.pr v))) - 1)
    {y : Fin n → z.G.CC} (hW2 : ∀ f, IsEig z.β z.T (y f) fun r => W.map (restrictSeriesHomAtEveryPrime z) r f)
    (hW : ∀ f, dd z.β M.δ (fun r => W.map (restrictSeriesHomAtEveryPrime z) r f) = 0)
    (hS : hasHiggsComponents (fun δ : z.G.De => (saturationMatrix W La g).map (restrictSeriesHomAtEveryPrime z) *ᵥ expTwistedCochainAtEveryPrime z cc x δ.1) fun _ => 0) :
    z.G.hy (fun δ => M.ab (cc δ.1)) = 0 := by
  have hψ : ∀ j (m : Fin M.FreeModuleRank → padicIntMvPowerSeries p M.h), constantCoeffForm (fun r => z.G.io (form (z.c j) (M.δ r)))
      (fun r => restrictSeriesHomAtEveryPrime z (m r)) = z.G.io (form (z.c j) (∑ r, MvPowerSeries.constantCoeff (m r) • M.δ r)) :=
    fun j m => by
    simp only [constantCoeffForm_apply, restrictSeriesHom_apply_atEveryPrime, onZ_const, form, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, map_sum,
      map_mul, Finset.mul_sum, Finset.sum_mul, mul_assoc]
    exact Finset.sum_comm
  obtain ⟨m, u, hu⟩ := exists_eq_X_pow_mul_unit hg
  have h1 : ∀ j k, z.G.frm (z.c j) (fun i => z.G.hy (fun δ => M.ab (cc δ.1)) i k) = 0 := fun j k => by
    obtain ⟨v, hv⟩ := exists_constantCoeffForm_eq_coboundary ((saturationMatrix W La g).map (restrictSeriesHomAtEveryPrime z)) (fun r => z.G.io (form (z.c j) (M.δ r))) m (fun δ _ _ => de_fixes_restrictSeriesHom_atEveryPrime z δ _)
      (fun δ r => δ.2.2 _ (pointMap_io_mem_FF z.G _)) (fun v hv => functional_eq_zero_of_jet_mulVec_vanish hW2 (sum_constantCoeff_T_mul_form_delta_atEveryPrime hP hX hB z hcz j) (fun f => by
        refine (hψ j fun r => W r f).trans ?_
        rw [← hab _ 0 (by
          rw [show z.β 0 = 0 from (pointMap_padicInt_linear (beta_eq_sum_single₂_atEveryPrime z)).1, expSeries_zero₅, sub_self, ← hW f]
          simp only [Matrix.map_apply, restrictSeriesHom_apply_atEveryPrime])]
        simp [form]) hu v (saturationMatrix_map W La g (restrictSeriesHomAtEveryPrime z) ▸ hv)) hS
    obtain ⟨v', hv'⟩ := exists_form_coboundary_expansion (((W71.etaExistsUnique_holds₂ p _ M.h z.G).2.1 _
      (gHom_ab_comp_of_factorsThroughFiniteQuotient_atEveryPrime GaussFieldAbelConverse.restrictionToOpenSubgroup_holds₂ X M z L x0 F hL A res cc hres hV hco hfac)).1) (z.c j)
    have h2 := kummer_coefficients_unique (W71.etaExistsUnique_holds₂ p) hv' (ζ' := 0) (u' := v) (gaussField_eventually_mono (gaussField_eventually_and hv
      ⟨{x0}, basePoint_finsetAlgebraicOver_FF_atEveryPrime z hL, fun δ hδ => hδ x0 (Finset.mem_singleton_self _)⟩) fun δ hδ => ⟨by simp, by
        have h3 := hδ.1
        rw [expTwistedCochainAtEveryPrime, constantCoeffForm_smul, eigensection_constantCoeff_es, one_mul, hψ,
          ← hab _ _ (hdd _ (liftToMarked_mem_atEveryPrime (cocycle_mem_V_of_fixes_basePoint_atEveryPrime z hL A hV δ hδ.2))), pr_liftToMarked_atEveryPrime] at h3
        simpa [isometricAutOfFixesAtEveryPrime] using h3⟩)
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
    · refine Eq.trans ?_ (weight_zero_form_eta_eq_zero_atEveryPrime hP hB z hL A hio hres hV hco hfac l k)
      rw [Matrix.vecMul, dotProduct, GF.frm]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [Matrix.map_apply, AbsoluteGrothendieck.GaussPointSenTheory.SenOperator.linearFormMatrix, AbsoluteGrothendieck.GaussPointSenTheory.SenOperator.appendedLinearForms, Fin.append_right, mul_comm]
  have h3 := congrArg (· ᵥ* (AbsoluteGrothendieck.GaussPointSenTheory.SenOperator.linearFormMatrixInv c up).map z.G.io) h2
  simp only [vecMul_vecMul, ← Matrix.map_mul, O.linearFormMatrix_mul_linearFormMatrixInv hB.1, zero_vecMul] at h3
  simpa using congrFun h3 i

theorem section_block_of_classHypotheses_atEveryPrime (h : ClassHypothesesAtEveryPrime p) : eigensectionInKernelExistsAtEveryPrime p := by
  intro X M z L x0 F hL A res cc hio hres hU hV hco hfac hne _ x hx
  classical
  obtain ⟨-, act, c, up, U, -, ⟨hP, hX⟩, hB, hcz, -⟩ := ((h.ex.2.2.2 X).2.2 M).2.2.2.2 z
  obtain ⟨⟨xs, ws, i0, hE, -⟩, ⟨c0, c00, hl⟩, hβ, -, -, hdd, hK, -⟩ := h.cl X M z
  have eβ : beta p z.G.io z.G.θ c = z.β := funext fun a => by simp only [beta, ClosedSurfaceGroupGalois.L0.PtAtEveryPrime.β, hcz]
  obtain ⟨⟨g0, n, α, β0, y, m1, m2⟩, hc⟩ := h.cu X M
  obtain ⟨-, -, -, -, -, hC, -, hz⟩ := hc g0 n α β0 y m1 m2
  obtain ⟨a, t, H, xc, w, hH, -, hw, ht, hwK, hwi, hzC, -⟩ := hz z
  let W : Matrix (Fin M.FreeModuleRank) (Fin n) (padicIntMvPowerSeries p M.h) := Matrix.of fun r f => M.D (y f) r
  have ew : ∀ f, w f = fun r => W.map (restrictSeriesHomAtEveryPrime z) r f := fun f => funext fun r => by rw [hw, ← restrictSeriesHom_apply_atEveryPrime]; rfl
  obtain ⟨La, g, hg, hLa⟩ := exists_mul_eq_smul_one_of_linearIndependent₂ (restrictSeriesHomAtEveryPrime z) W (by rw [funext ew] at hwi; exact hwi)
  have hR : ∀ v ∈ ClosedSurfaceGroupGalois.Up.L0.Rad X.P.x, ∃ k, M.D v = W *ᵥ k := fun v hv => by
    have h1 : M.D v ∈ M.C := Submodule.subset_span ⟨v, hv, rfl⟩
    rw [hC, Submodule.mem_span_range_iff_exists_fun] at h1
    obtain ⟨k, hk⟩ := h1
    refine ⟨k, funext fun r => ?_⟩
    simp [← hk, W, Matrix.mulVec, dotProduct, mul_comm]
  have hW2 := fun f => ((hK (xc f)).2.1 _).1 (ew f ▸ (hwK f).1)
  obtain ⟨N, hN, hS⟩ := exists_hol_higgs_expTwistedCochain_atEveryPrime hP hX z hL A hres hV hco hfac hx (saturationMatrix_mulVec_D_eq_zero_of_mem_rad_atEveryPrime hLa hR)
  have hL' := map_leftInverse_mul_map_eq_smul_one_atEveryPrime z hLa
  obtain ⟨l0, l1, l2, l3⟩ := pointMap_padicInt_linear hβ
  by_contra hn
  refine hne (hy_ab_eq_zero_of_higgs_solution_zero_atEveryPrime (La := La) hP hX hB z hL A hio hres hV hco hfac hx hg hcz (fun m b hb => ?_) hdd
    (fun f => (hW2 f).1) (fun f => (hW2 f).2) ((funext fun k => ?_ : N = fun _ => 0) ▸ hS))
  · have h4 := congrArg (fun f => constantCoeff (derivative (R := z.G.CC) f)) hb
    simp only [dd, map_sum, Derivation.leibniz, smul_eq_mul, map_add, map_mul, map_sub, eigensection_derivative_es, eigensection_constantCoeff_es,
      map_one, sub_self, zero_mul, add_zero, Derivation.map_one_eq_zero, sub_zero, constantCoeff_C, mul_one,
      onZ_const] at h4
    have h5 : z.β (b - ∑ r, MvPowerSeries.constantCoeff (m r) • M.δ r) = 0 := by
      rw [sub_eq_add_neg, l1, l2, ← h4, add_neg_eq_zero]
      exact (Finset.sum_congr rfl fun r _ => (l3 _ _).symm).trans (map_sum (AddMonoidHom.mk' z.β l1) _ _).symm
    exact sub_eq_zero.1 (norm_le_zero_iff.mp (nonpos_of_mul_nonpos_right ((hl _).trans (by rw [h5, norm_zero])) c00))
  obtain ⟨h1, h2⟩ := higgs_components_equation_mod_cusps_atEveryPrime hP hX hB z hL A hio hres hV hco hx eβ hLa hg hR hH (fun σ hσ f =>
    ⟨_, (hX.2.2.2.2 ⟨σ, hP.1 hσ.1⟩ hσ.1 _ (y f).2).symm.trans (ht f ⟨σ, hP.1 hσ.1⟩ hσ.2).2.2.1⟩)
    (fun f => (hW2 f).1) hS k
  have h3 := dd_higgs_component_eq_zero_atEveryPrime z hL A hres hV hx hdd (fun f => (hW2 f).2) hS k
  rw [saturationMatrix_map] at h1 h2
  obtain ⟨v, kk, hv, e⟩ := EigensectionsModSubmodule.sc_key (TransportRankOne.EigensectionSubspace.holomorphicClosureProperties_of_disc (W71.discFunctionProperties_holds₃ p) z.G z.β hβ) hE (fun f => (hW2 f).1)
    (fun k hk => by
      have h4 := congrArg (La.map (restrictSeriesHomAtEveryPrime z) *ᵥ ·) hk
      simp only [mulVec_mulVec, hL', smul_mulVec, one_mulVec, mulVec_zero] at h4
      exact (smul_eq_zero.1 h4).resolve_left hg) x _ _ (hN k) (hol_restrictSeriesHom_atEveryPrime z g) hg hg _ (smul_eq_of_saturationMatrix_mulVec_eq_zero h2)
  have h5 : v ∈ z.K x := ((hK x).2.1 _).2 ⟨hv, by
    have h6 := congrArg (dd z.β M.δ) (sub_eq_of_eq_add' e)
    rw [dd_map_sub, dd_series_smul, dd_series_smul, dd_series_smul, h3, EigensectionsModSubmodule.sc_mv, dd_finset_sum] at h6
    simp only [dd_series_smul, fun f => (hW2 f).2] at h6
    simpa [hg, X_ne_zero] using h6⟩
  have := (hK x).1
  have h6 : z.CuspSectionSpace x = z.K x := Submodule.eq_of_le_of_finrank_le inf_le_left
    (Nat.le_of_sub_eq_zero (Nat.eq_zero_of_not_pos hn))
  have h7 : v ∈ z.C := (h6.ge h5).2
  rw [hzC, Submodule.mem_span_range_iff_exists_fun] at h7
  obtain ⟨k', rfl⟩ := h7
  have h8 := congrArg (saturationMatrix (W.map (restrictSeriesHomAtEveryPrime z)) (La.map (restrictSeriesHomAtEveryPrime z)) (restrictSeriesHomAtEveryPrime z g) *ᵥ ·) e
  simp only [ew, ← EigensectionsModSubmodule.sc_mv, mulVec_add, mulVec_smul, saturationMatrix_mulVec_mulVec_eq_zero hL', h1, smul_zero, add_zero, smul_eq_zero, hg,
    X_ne_zero, EigensectionsModSubmodule.es_ne_zero, false_or] at h8
  exact h8

theorem point_statement_of_classHypotheses_atEveryPrime (p : ℕ) [Fact p.Prime] : Pt_Of_atEveryPrime p := fun h => pt4_of_atEveryPrime (W71.etaExistsUnique_holds₂ p) h.cl (section_block_of_classHypotheses_atEveryPrime h)

end

end AbsoluteGrothendieck.CompleteCurveLocalTheorem.Pt
