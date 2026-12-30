import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedGroupsModuloCusps.InductiveStep.SmallerLatticeMap
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ClosedGroupsModuloCusps.InductiveStep.LineCuspVectors
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ClosedGroupsModuloCusps.InductiveStep.FoxDerivatives
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ClosedGroupsModuloCusps.InductiveStep.FoxTheta
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.OpenGroupSplitting.Assembly.DeterminantOperator

namespace AbsoluteGrothendieck.ClosedSurfaceClasses.EigensectionInduction
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights
  AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.GenusZeroAndOpenSubgroups AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.SenSplittingMarkedGroup.OpenGroupFoxCalculus AbsoluteGrothendieck.ClosedSurfaceClasses.Up.L0 Filter Topology Matrix Module AbsoluteGrothendieck.ClosedSurfaceClasses.CuspClasses₃ AbsoluteGrothendieck.W71 AbsoluteGrothendieck.W71.Ch
open AbsoluteGrothendieck.L0 (Eig EigBasis Eqv GaussField₂ Hol IsHolomorphicOverRadius IsEig KK Split ThetaConnection Tors beta chi dZ dd es expSeries_add₅ expSeries_zero₅ form onS onZ
  shift toV val)
open AbsoluteGrothendieck.W72 (Cong Lin IsNearModLattice Tate ev0)
open AbsoluteGrothendieck.ClosedSurfaceGroupGalois.CuspSections (exponentialProperties independentEigensectionFamily y_rad cusp_vectors_linearIndependent powerSeriesSaturation shiftedSectionSpan eigenDefectOperator differentialLinearMap rad_normal₂)
open AbsoluteGrothendieck.TransportRankOne (iA IsPrimePowerTorsionPoint res ConvergesOnOpenPolydisc₂)

noncomputable section
open AbsoluteGrothendieck.W72.Iso
variable {p : ℕ} [Fact p.Prime] {X : CtxAtEveryPrime p} {M M' : ModAtEveryPrime X}

theorem onZ_D_matrix_mulVec_onZ_D_atEveryPrime (z : PtAtEveryPrime M) (π : M'.B →ₗ[ℤ_[p]] M.B) (hle : M'.V ≤ M.V)
    (hπ : ∀ v ∈ M'.V, M.ab v = π (M'.ab v)) {v : X.F} (hv : v ∈ M'.V) :
    (Matrix.of fun r l => onZ z.G.io z.β (M.D (M'.b l) r)).mulVec
      (fun l => onZ z.G.io (fun a => z.β (π a)) (M'.D v l)) = fun r => onZ z.G.io z.β (M.D v r) := by
  obtain ⟨-, -, act, c, up, U, hP, hFx, hB⟩ := M.ex
  obtain ⟨-, -, act', c', up', U', hP', hFx', hB'⟩ := M'.ex
  funext r
  have e := congrArg (AbsoluteGrothendieck.W72.Th.th_J z.G.io z.β) (foxDerivationMatrix_naturality_atEveryPrime M M' π hle hπ hFx hP' hFx' hv r)
  simp only [map_sum, map_mul, AbsoluteGrothendieck.W72.Th.th_J_phi z.G.io z.β (eucl_th_atEveryPrime z) π, AbsoluteGrothendieck.W72.Th.th_J_eq] at e
  exact e.symm

theorem smaller_lattice_map_properties_atEveryPrime (hEx : MarkedGroupDataExist₂AtEveryPrime p) (hCL1 : ClassesOfPointAtEveryPrime p) (z : PtAtEveryPrime M) {k : ℕ} {π : M'.B →ₗ[ℤ_[p]] M.B}
    (hV : M.IsModPowerKernel k M'.V) (hπ : ∀ v ∈ M'.V, M.ab v = π (M'.ab v)) (hne : ∃ a, z.β (π a) ≠ 0)
    {g n n' : ℕ} {α β : Fin g → M.V} {y : Fin n → M.V} (hM : MarkSys p α β y) (hC : CuspsOf X.x M.V y)
    {y' : Fin n' → M'.V} (hC' : CuspsOf X.x M'.V y') :
    ∃ Φ : Matrix (Fin M.R) (Fin M'.R) (PowerSeries z.G.CC),
      holomorphicCycleBijection z.β z.T0 (fun r => M.ab (M.b r)) (fun f r => onZ z.G.io z.β (M.D (y f) r))
        (fun a => z.β (π a)) (M'.T.map (onS z.G.io fun a => z.β (π a))) (fun r => M'.ab (M'.b r))
        (fun f r => onZ z.G.io (fun a => z.β (π a)) (M'.D (y' f) r)) Φ ∧
      (∀ v ∈ M'.V, Φ *ᵥ (fun l => onZ z.G.io (fun a => z.β (π a)) (M'.D v l)) = fun r => onZ z.G.io z.β (M.D v r)) ∧
      ∀ ψ : AddChar M.B z.G.CC, Tors z.β ψ → (∀ a, ψ a ^ p ^ k = 1) → ∃ Λ : Matrix (Fin M.R) (Fin M'.R) z.G.CC,
        ∀ u, (∀ l, Hol (fun a => z.β (π a)) (u l)) → (fun r => val z.β ψ ((Φ *ᵥ u) r)) = Λ *ᵥ (ev0 u) := by
  have hF := discFunctionProperties_holds₃ p
  have hD := dir_main p hF (AbsoluteGrothendieck.W72.Mult.gen_main p hF (functionsDirectSumDecomposition_holds p))
  have hle : M'.V ≤ M.V := fun v hv => ((hV v).1 hv).1
  obtain ⟨-, ⟨c, hc, hcb⟩, hL, -, -, hdv, -⟩ := hCL1 X M z
  have hL0 : Lin z.G.io fun a => z.β (π a) := W72.Fox.lin_comp_linearMap_eq_sum z.G.io hL π
  have hrng := exists_eq_beta_pi_iff_exists_cong_atEveryPrime M M' k π hV hπ z.β
  have hio := z.G.io_norm
  obtain ⟨hIsHolomorphicOverRadius, hPsi, -, -, -, -, -, -, hth, -⟩ := hF z.G.CC z.G.io M.h z.β hio hL
  obtain ⟨hyp180, -⟩ := hF z.G.CC z.G.io M'.h _ hio hL0
  obtain ⟨-, act, c1, up, U, hP, hFx, hB, hc1, -⟩ := (hEx.2.2.2 X).2.2 M |>.2.2.2.2 z
  obtain ⟨-, -, act', c', up', U', hP', hFx', hB'⟩ := M'.ex
  have hpsi := psi_intertwines_theta_atEveryPrime (two_le_prime_cuspClasses_atEveryPrime X) (senCommutesTwistedEquivariantMap_holds_atEveryPrime p) (restrictionToSigmaRingHom_holds p) M M' z π hle hπ hth hP hFx (bare0_of_bareQ hB) hc1 hP'
    hFx' (bare0_of_bareQ hB')
  obtain ⟨m, n1, q, ξ, Ψ2, Θ, Θ', hq1, hq2, hξ1, hξ2, hΨ2, hΘ, hΨΘ, hΘΘ', hdj⟩ :=
    foxThetaOfHypotheses_holds_atEveryPrime p hEx hF hCL1 X M M' z k π hV hπ
  have hdl : ∀ l, dd z.β (fun r => M.ab (M.b r)) (fun r => foxColumnMatrixAtEveryPrime p M M' z Ψ2 r (Sum.inl l)) =
      es (z.β (π (M'.ab (M'.b l)))) - 1 := fun l => by
    have e := hdv _ (hle (M'.b l).2)
    rw [hπ _ (M'.b l).2] at e
    exact e
  have hΨ : ∀ r t, Hol z.β (foxColumnMatrixAtEveryPrime p M M' z Ψ2 r t) := by
    rintro r (l | j)
    · exact eucl_hol_atEveryPrime z _
    · exact hΨ2 r j
  obtain ⟨hDA, hDB⟩ := hD z.G.CC z.G.io M.h M'.h k z.β _ c hio hL hL0 hc hcb hrng
  have hindn := (hDB (Fin n1) ξ hξ2).1
  have hdec := (hDB (Fin n1) ξ hξ2).2 hξ1
  have hindq := (hDB (Option (Fin m)) (fun o => Option.elim o 0 q) (opt_dist hq1 hq2)).1
  have hnat := fun v hv => onZ_D_matrix_mulVec_onZ_D_atEveryPrime z π hle hπ (v := v) hv
  generalize hΦ : (Matrix.of fun r l => onZ z.G.io z.β (M.D (M'.b l) r)) = Φ at hnat hpsi
  have eΦ : ∀ u, Φ *ᵥ u = izΦ (foxColumnMatrixAtEveryPrime p M M' z Ψ2) u := fun u => by rw [← hΦ]; rfl
  have hinj : ∀ u, (∀ l, Hol (fun a => z.β (π a)) (u l)) → Φ *ᵥ u = 0 → u = 0 := fun u hu e => by
    have := eq_zero_of_hol_of_mulVec_eq_zero hyp180 hindn hΘ hΨΘ hΘΘ' (Sum.elim u (0 : Fin m → PowerSeries z.G.CC))
      (by rintro (l | j); exacts [hu l, hol_zero_series]) (by rw [mulVec_sum_elim_zero_eq_comparisonMap, ← eΦ]; exact e)
    exact funext fun l => congrFun this (Sum.inl l)
  have hhol : ∀ u, (∀ l, Hol (fun a => z.β (π a)) (u l)) → ∀ r, Hol z.β ((Φ *ᵥ u) r) := fun u hu r => by
    rw [eΦ]
    exact hol_sum_of_closed hIsHolomorphicOverRadius _ _ fun l _ => hol_mul_of_closed hIsHolomorphicOverRadius (hΨ r _) (hDA _ (hu l)).1
  refine ⟨Φ, ⟨hhol, fun u hu => ?_, W72.Fox.theta_intertwining_of_matrix _ _ _ hpsi, fun f => ?_, hinj, fun v a b => ?_,
    fun u hu hs => ?_⟩, hnat, fun ψ hT hψ => ?_⟩
  · rw [eΦ, ← mulVec_sum_elim_zero_eq_comparisonMap, dd_mulVec_eq_sum, Fintype.sum_sum_type]
    simp only [hdl, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero]
    exact hu
  · rw [hnat _ (y' f).2, ← span_onZ_D_rad_eq_span_range_atEveryPrime hC]
    exact Submodule.subset_span ⟨_, y_rad hC' f, rfl⟩
  · simpa only [eΦ] using cycle_map_surjective_mod_saturation hyp180 hL hL0 hdec hindn hindq hΘ hΨΘ hΘΘ' hdl hdj a b
  · obtain ⟨a0, ha0⟩ := hne
    obtain ⟨v, hv, rfl⟩ := hP'.2.2.2.1 a0
    obtain ⟨Ψ, hΨ1⟩ := eucl_uni_atEveryPrime M hM (y_rad hC) ⟨v, hle hv⟩
    have hΨ3 : ∀ f f', ∑ r, onZ z.G.io z.β (Ψ f r) * onZ z.G.io z.β (M.D (y f') r) =
        if f = f' then es (z.β (π (M'.ab v))) - 1 else 0 := fun f f' => by
      have e := congrArg (W72.Th.th_J z.G.io z.β) (hΨ1 f f')
      simpa only [map_sum, map_mul, W72.Th.th_J_eq, apply_ite (W72.Th.th_J z.G.io z.β), map_zero, map_sub, map_one,
        hth, hπ v hv] using e
    have e1 := smul_eq_sum_of_mem_saturatedSpan hΨ3 hs
    choose G hG1 hG2 using fun f => hdec (∑ r, onZ z.G.io z.β (Ψ f r) * (Φ *ᵥ u) r)
      (hol_sum_of_closed hIsHolomorphicOverRadius _ _ fun r _ => hol_mul_of_closed hIsHolomorphicOverRadius (eucl_hol_atEveryPrime z _) (hhol u hu r))
    choose t ht1 ht2 using fun i => hP.2.2.2.1 (ξ i)
    have hr : ∀ i f, t i * y f * (t i)⁻¹ ∈ Rad X.x := fun i f =>
      (rad_normal₂ X.x).conj_mem _ (y_rad hC f) _
    have e2 : ∀ i f, es (z.β (ξ i)) • (fun r => onZ z.G.io z.β (M.D (y f) r)) =
        Φ *ᵥ fun l => onZ z.G.io (fun a => z.β (π a)) (M'.D (t i * y f * (t i)⁻¹) l) := fun i f => by
      rw [hnat _ (M'.cap.1 (hr i f))]
      funext r
      rw [eucl_D_conj_atEveryPrime M (ht1 i) (y_rad hC f), Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, ht2,
        ← hth, ← W72.Th.th_J_eq, ← W72.Th.th_J_eq, ← W72.Th.th_J_eq, map_mul]
    have e3 := hinj ((es (z.β (π (M'.ab v))) - 1) • u - ∑ f, ∑ i, G f i •
      fun l => onZ z.G.io (fun a => z.β (π a)) (M'.D (t i * y f * (t i)⁻¹) l)) (fun l => ?_) ?_
    · refine ⟨_, sub_ne_zero.2 (es_ne_one_of_ne_zero ha0), ?_⟩
      rw [sub_eq_zero.1 e3, ← span_onZ_D_rad_eq_span_range_atEveryPrime hC']
      exact Submodule.sum_mem _ fun f _ => Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _
        (Submodule.subset_span ⟨_, hr i f, rfl⟩)
    · simp only [Pi.sub_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
      exact hol_sub_of_closed hyp180 hL0 (hol_mul_of_closed hyp180 (hol_sub_of_closed hyp180 hL0 (hol_exp_series _) (hol_one_of_lin hL0)) (hu l))
        (hol_sum_of_closed hyp180 _ _ fun f _ => hol_sum_of_closed hyp180 _ _ fun i _ => hol_mul_of_closed hyp180 (hG1 f i) (hol_onZ_of_lin hio hL0 _))
    · rw [mulVec_sub, mulVec_smul, e1, sub_eq_zero, mulVec_sum]
      refine Finset.sum_congr rfl fun f _ => ?_
      rw [hG2, mulVec_sum, Finset.sum_smul]
      exact Finset.sum_congr rfl fun i _ => by rw [mulVec_smul, ← e2, smul_smul, mul_comm]
  · obtain ⟨-, -, hvm, hvC, -⟩ := hPsi ψ hT
    have hv0 : val z.β ψ 0 = 0 := by simpa using hvC 0
    refine ⟨Matrix.of fun r l => val z.β ψ (foxColumnMatrixAtEveryPrime p M M' z Ψ2 r (Sum.inl l)), fun u hH => funext fun r => ?_⟩
    have := map_sum_and_pred_sum (val z.β ψ) (fun f g hf hg => ⟨(hvm f g hf hg).1, hol_add_of_closed hIsHolomorphicOverRadius hf hg⟩) hol_zero_series hv0
      Finset.univ (fun l => foxColumnMatrixAtEveryPrime p M M' z Ψ2 r (Sum.inl l) * u l)
      fun l _ => hol_mul_of_closed hIsHolomorphicOverRadius (hΨ r _) ((hDA _ (hH l)).1)
    rw [eΦ]
    refine this.1.trans (Finset.sum_congr rfl fun l _ => ?_)
    rw [(hvm _ _ (hΨ r _) ((hDA _ (hH l)).1)).2, (hDA _ (hH l)).2 ψ hψ]
    rfl

end

end AbsoluteGrothendieck.ClosedSurfaceClasses.EigensectionInduction
