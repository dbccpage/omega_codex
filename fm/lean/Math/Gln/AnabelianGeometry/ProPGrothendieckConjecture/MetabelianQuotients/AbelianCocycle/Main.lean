import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MetabelianQuotients.AbelianCocycle.Vanishing
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MetabelianQuotients.Lemmas.Part05
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TransportRankOne.TransportsAndPairs.CentralElements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.UnconditionalResults

namespace ProPGrothendieck.MetabelianQuotients
open AbsoluteGrothendieck AbsoluteGrothendieck.CompleteCurveLocalTheorem AbsoluteGrothendieck.CompleteCurveLocalTheorem.Pt AbsoluteGrothendieck.CompleteCurveLocalTheorem.L0 AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.IwasawaAlgebraModules
  AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.W71.Sn AbsoluteGrothendieck.W71.Ch AbsoluteGrothendieck.W71.Js Filter Topology PowerSeries Matrix
noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : Ctx p} {M : Mod X}
variable {act : OpenInertiaAction p M.h} {U : padicInertiaSubgroup p → Matrix (Fin M.FreeModuleRank) (Fin M.FreeModuleRank) (padicIntMvPowerSeries p M.h)}
  (hP : Pair p X.P.ρ M.up.V act M.up.ab) (hX : IsFoxDerivationMatrix (R := M.FreeModuleRank) (m := 0) p X.P.ρ M.up.V M.up.V act M.up.ab M.up.b Fin.elim0 M.D U)
  {Q : Matrix (Fin M.FreeModuleRank) (Fin M.FreeModuleRank) (padicIntMvPowerSeries p M.h)} (hQ : ∀ y ∈ ClosedSurfaceGroupGalois.Up.L0.Rad X.P.x, Q *ᵥ M.D y = 0)
open scoped commutatorElement in
include hP hX hQ in
theorem exists_open_subgroup_mulVec_mem_pow (e : ∀ y, y ∈ M.V) (hA : ∀ n ∈ Z2 X.F, M.ab n = 0) (k : ℕ) : ∃ T : Subgroup X.F, IsOpen (T : Set X.F) ∧ Z2 X.F ⊆ T ∧
    ∀ y, y ∈ T ↔ ∀ i, (Q *ᵥ M.D (liftToMarked X y)) i ∈ padicSeriesMaximalIdeal p M.h ^ k := by
  have a := pair_of_pair_cover M act hP
  have m := fun y y' => mulVec_D_liftToMarked_mul hX hQ (e y) (e y')
  have o := exists_isOpen_mulVec_D_mem_pow hP hX hQ
  obtain ⟨f, hf⟩ : ∃ f : X.F → _, ∀ y, Q *ᵥ M.D (liftToMarked X y) = f y := ⟨_, fun _ => rfl⟩
  simp only [hf] at m o ⊢
  have f1 : f 1 = 0 := by simpa [OpenGroupFoxCalculus.abelianCoords_one a.2.2.1, OpenGroupFoxCalculus.binomialMonomial_zero] using m 1 1
  have T : ∀ k, ∃ T : Subgroup X.F, IsOpen (T : Set X.F) ∧ ∀ y, y ∈ T ↔ ∀ i, f y i ∈ padicSeriesMaximalIdeal p M.h ^ k := fun k => let ⟨W, u, v⟩ := o k
    ⟨⟨⟨⟨{y | ∀ i, f y i ∈ padicSeriesMaximalIdeal p M.h ^ k}, fun u v i => by rw [m]; exact add_mem (u i) (Ideal.mul_mem_left _ _ (v i))⟩, fun i => by rw [f1]; exact zero_mem _⟩, fun {y} u i => by
      rw [eq_neg_of_add_eq_zero_left ((m y⁻¹ y).symm.trans (by rw [inv_mul_cancel, f1]))]; exact neg_mem (Ideal.mul_mem_left _ _ (u i))⟩, Subgroup.isOpen_mono v u, fun _ => .rfl⟩
  let κ : X.F →* Multiplicative M.B := .mk' M.ab fun y y' => OpenGroupFoxCalculus.abelianCoords_mul a.2.2.1 (e y) (e y')
  have c : IsClosed (κ.ker : Set X.F) := isClosed_singleton.preimage (f := M.ab) (continuous_pi fun i => continuousOn_univ.1 ((a.2.2.1 i).1.mono fun y _ => e y))
  have d : ∀ S : Subgroup X.F, ⁅S, S⁆.topologicalClosure ≤ κ.ker := fun S => Subgroup.topologicalClosure_minimal _ (Subgroup.commutator_le.2 fun x _ y _ => (map_commutatorElement κ x y).trans
    (commutatorElement_eq_one_iff_mul_comm.2 (mul_comm ..))) c
  have s : ∀ x ∈ κ.ker, ∀ y, f (x * y) = f x + f y := fun x u y => by rw [m, show M.ab x = 0 from u, OpenGroupFoxCalculus.binomialMonomial_zero, one_smul]
  have r : ∀ x y, f (x * y) = f ⁅x, y⁆ + f (y * x) := fun x y => by
    rw [← s _ (d ⊤ (Subgroup.le_topologicalClosure _ (Subgroup.commutator_mem_commutator trivial trivial))), commutatorElement_def]; group
  obtain ⟨y, -, w⟩ := a.2.2.2.1 1
  refine (T k).imp fun S => .imp_right fun u => ⟨fun n v => (u n).2 fun i => ?_, u⟩
  have := r n y
  rw [s n (hA n v), m, w, show f ⁅n, y⁆ = 0 from funext fun i => FreeProPHodgeTateWeights.ActionMatrices.eq_of_forall_sub_mem_maximalIdeal_pow p fun k => by
    obtain ⟨S, s1, s2⟩ := T k
    simpa using (s2 ⁅n, y⁆).1 (Subgroup.topologicalClosure_minimal _ (Subgroup.commutator_le.2 fun x x1 y y1 => (s2 _).2 fun i => by
      have := r x y
      rw [s x (d _ x1), s y (d _ y1), add_comm, right_eq_add] at this
      rw [this]; exact zero_mem _) (S.isClosed_of_isOpen s1) (v y)) i, zero_add, add_comm, add_right_inj] at this
  rw [(mul_left_eq_self₀.1 (congrFun this i).symm).resolve_left fun o => one_ne_zero (congrFun (TransportRankOne.Pair.eq_zero_of_th_eq_one o) ⟨0, by omega⟩)]
  exact zero_mem _
theorem cocycleModuloGivesClass_holds (p : ℕ) [Fact p.Prime] : CocycleModuloGivesClass p := by
  intro X M z L x0 F hL A res cc hio hres hU e0 h1 h2 hne h0
  classical
  have h := classHypotheses_holds p
  have e : ∀ y, y ∈ M.V := fun _ => e0.ge trivial
  have hV := fun σ : isometricAutFixing A.H => e (cc σ.1)
  obtain ⟨hVo, -, _, -, -, -, ⟨-, -, hI, -⟩, -⟩ := exists_pair_foxDerivationMatrix M
  have hA : ∀ n ∈ Z2 X.F, M.ab n = 0 := fun n m => funext fun i => profiniteGroupLemma_holds p X.F _ _ _ X.hyp.2.1 n m _ (e0 ▸ hI i)
  have hS0 : ∀ W : Subgroup X.F, IsOpen (W : Set X.F) → Z2 X.F ⊆ W → pS A.H cc W := fun W o u => (h2 W o u).imp fun T => .imp_right fun v σ w => by
    obtain ⟨n, m, r⟩ := h1 1 1 1 (by simp)
    simpa [show cc 1 * n = 1 by simpa [mul_assoc] using r, mul_assoc] using mul_mem (QuotientGroup.eq.1 (v σ 1 w)) (u m)
  have hco : ignoresCocycleFailure res cc M.ab := fun σ τ u o => by
    obtain ⟨n, m, o⟩ := h1 σ τ u o
    rw [o, OpenGroupFoxCalculus.abelianCoords_mul hI (e _) (e n), hA n m, add_zero]
  have hfac : ∀ k : ℕ, pS A.H cc {y | ∀ i, (p : ℤ_[p]) ^ k ∣ M.ab y i} := fun k => (hS0 _ (isOpen_abModPowKer M (fun _ a _ b => OpenGroupFoxCalculus.abelianCoords_mul hI a b) hVo (fun i => (hI i).1) k)
    fun n m => ⟨e n, fun i => by rw [hA n m]; exact dvd_zero _⟩).imp fun _ => .imp_right fun o σ u => (o σ u).2
  obtain ⟨x, hx⟩ := exists_twisted_coboundary_solution (W71.etaExistsUnique_holds₂ p) X M z L x0 F hL A res cc hio hU hres hV hco hfac h0
  refine ⟨x, ?_, eta_eq_neg_of_twisted_coboundary GaussFieldAbelConverse.restrictionToOpenSubgroup_holds₂ (W71.etaExistsUnique_holds₂ p) h.cl X M z L x0 F hL A res cc hres hV hco hfac x hx⟩
  obtain ⟨-, act, c, up, U, -, ⟨hP, hX⟩, hB, hcz, -⟩ := ((h.ex.2.2.2 X).2.2 M).2.2.2.2 z
  obtain ⟨⟨xs, ws, i0, hE, -⟩, ⟨c0, c00, hl⟩, hβ, -, -, hdd, hK, -⟩ := h.cl X M z
  have eβ : beta p z.G.io z.G.θ c = z.β := funext fun a => by simp only [beta, ClosedSurfaceGroupGalois.L0.Pt.β, hcz]
  obtain ⟨⟨g0, n, α, β0, y, m1, m2⟩, hc⟩ := h.cu X M
  obtain ⟨-, -, -, -, -, hC, -, hz⟩ := hc g0 n α β0 y m1 m2
  obtain ⟨a, t, H, xc, w, hH, -, hw, ht, hwK, hwi, hzC, -⟩ := hz z
  let W : Matrix (Fin M.FreeModuleRank) (Fin n) (padicIntMvPowerSeries p M.h) := Matrix.of fun r f => M.D (y f) r
  have ew : ∀ f, w f = fun r => W.map (restrictSeriesHom z) r f := fun f => funext fun r => by rw [hw, ← restrictSeriesHom_apply]; rfl
  obtain ⟨La, g, hg, hLa⟩ := exists_mul_eq_smul_one_of_linearIndependent₂ (restrictSeriesHom z) W (by rw [funext ew] at hwi; exact hwi)
  have hR : ∀ v ∈ ClosedSurfaceGroupGalois.Up.L0.Rad X.P.x, ∃ k, M.D v = W *ᵥ k := fun v hv => by
    have h1 : M.D v ∈ M.C := Submodule.subset_span ⟨v, hv, rfl⟩
    rw [hC, Submodule.mem_span_range_iff_exists_fun] at h1
    obtain ⟨k, hk⟩ := h1
    refine ⟨k, funext fun r => ?_⟩
    simp [← hk, W, Matrix.mulVec, dotProduct, mul_comm]
  have hW2 := fun f => ((hK (xc f)).2.1 _).1 (ew f ▸ (hwK f).1)
  choose T t1 t2 t3 using exists_open_subgroup_mulVec_mem_pow hP hX (saturationMatrix_mulVec_D_eq_zero_of_mem_rad hLa hR) e hA
  have hq : ignoresCocycleFailure res cc fun y => saturationMatrix W La g *ᵥ M.D (liftToMarked X y) := fun σ τ u o => by
    obtain ⟨n, m, o⟩ := h1 σ τ u o
    beta_reduce
    rw [o, mulVec_D_liftToMarked_mul hX (saturationMatrix_mulVec_D_eq_zero_of_mem_rad hLa hR) (e _) (e n), show saturationMatrix W La g *ᵥ M.D (liftToMarked X n) = 0 from funext fun i => FreeProPHodgeTateWeights.ActionMatrices.eq_of_forall_sub_mem_maximalIdeal_pow p fun k => by simpa using (t3 k n).1 (t2 k m) i, smul_zero, add_zero]
  obtain ⟨N, hN, hS⟩ := exists_holomorphic_series_of_cocycle hX z hL A hres hV hq hx (saturationMatrix_mulVec_D_eq_zero_of_mem_rad hLa hR) fun k => (hS0 _ (t1 k) (t2 k)).imp fun _ => .imp_right fun o σ u => (t3 k _).1 (o σ u)
  have hL' := map_leftInverse_mul_map_eq_smul_one z hLa
  obtain ⟨l0, l1, l2, l3⟩ := pointMap_padicInt_linear hβ
  by_contra hn
  refine hne (abelian_cocycle_invariant_eq_zero (La := La) hP hX hB z hL A hio hres hV hco hfac hx hg hcz (fun m b hb => ?_) hdd
    (fun f => (hW2 f).1) (fun f => (hW2 f).2) ((funext fun k => ?_ : N = fun _ => 0) ▸ hS))
  · have h4 := congrArg (fun f => constantCoeff (derivative (R := z.G.CC) f)) hb
    simp only [dd, map_sum, Derivation.leibniz, smul_eq_mul, map_add, map_mul, map_sub, eigensection_derivative_es, eigensection_constantCoeff_es,
      map_one, sub_self, zero_mul, add_zero, Derivation.map_one_eq_zero, sub_zero, constantCoeff_C, mul_one,
      onZ_const] at h4
    have h5 : z.β (b - ∑ r, MvPowerSeries.constantCoeff (m r) • M.δ r) = 0 := by
      rw [sub_eq_add_neg, l1, l2, ← h4, add_neg_eq_zero]
      exact (Finset.sum_congr rfl fun r _ => (l3 _ _).symm).trans (map_sum (AddMonoidHom.mk' z.β l1) _ _).symm
    exact sub_eq_zero.1 (norm_le_zero_iff.mp (nonpos_of_mul_nonpos_right ((hl _).trans (by rw [h5, norm_zero])) c00))
  obtain ⟨h1, h2⟩ := series_eigenvector_and_derivative_relation hP hX hB z hL A hio hres hV hx eβ hLa hg hR hq hH (fun σ hσ f =>
    ⟨_, (hX.2.2.2.2 ⟨σ, hP.1 hσ.1⟩ hσ.1 _ (y f).2).symm.trans (ht f ⟨σ, hP.1 hσ.1⟩ hσ.2).2.2.1⟩)
    (fun f => (hW2 f).1) hS k
  have h3 := dd_higgs_component_eq_zero z hL A hres hV hx hdd (fun f => (hW2 f).2) hS k
  rw [saturationMatrix_map] at h1 h2
  obtain ⟨v, kk, hv, e⟩ := EigensectionsModSubmodule.sc_key (TransportRankOne.EigensectionSubspace.holomorphicClosureProperties_of_disc (W71.discFunctionProperties_holds₃ p) z.G z.β hβ) hE (fun f => (hW2 f).1)
    (fun k hk => by
      have h4 := congrArg (La.map (restrictSeriesHom z) *ᵥ ·) hk
      simp only [mulVec_mulVec, hL', smul_mulVec, one_mulVec, mulVec_zero] at h4
      exact (smul_eq_zero.1 h4).resolve_left hg) x _ _ (hN k) (hol_restrictSeriesHom z g) hg hg _ (smul_eq_of_saturationMatrix_mulVec_eq_zero h2)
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
  have h8 := congrArg (saturationMatrix (W.map (restrictSeriesHom z)) (La.map (restrictSeriesHom z)) (restrictSeriesHom z g) *ᵥ ·) e
  simp only [ew, ← EigensectionsModSubmodule.sc_mv, mulVec_add, mulVec_smul, saturationMatrix_mulVec_mulVec_eq_zero hL', h1, smul_zero, add_zero, smul_eq_zero, hg,
    X_ne_zero, EigensectionsModSubmodule.es_ne_zero, false_or] at h8
  exact h8
end
end ProPGrothendieck.MetabelianQuotients
