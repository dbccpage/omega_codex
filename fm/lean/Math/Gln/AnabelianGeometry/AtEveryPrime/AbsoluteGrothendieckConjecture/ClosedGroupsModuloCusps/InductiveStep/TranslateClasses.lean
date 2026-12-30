import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedGroupsModuloCusps.InductiveStep.TranslateClasses
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ClosedGroupsModuloCusps.InductiveStep.MarkedGroupStep

namespace AbsoluteGrothendieck.ClosedSurfaceClasses.EigensectionInduction
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights
  AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.GenusZeroAndOpenSubgroups AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.SenSplittingMarkedGroup.OpenGroupFoxCalculus AbsoluteGrothendieck.ClosedSurfaceClasses.Up.L0 Filter Topology Matrix Module AbsoluteGrothendieck.ClosedSurfaceClasses.CuspClasses₃ AbsoluteGrothendieck.W71 AbsoluteGrothendieck.W71.Ch
open AbsoluteGrothendieck.L0 (Eig EigBasis Eqv GaussField₂ Hol IsHolomorphicOverRadius IsEig KK Split ThetaConnection Tors beta chi dZ dd es expSeries_add₅ expSeries_zero₅ form onS onZ
  shift toV val)
open AbsoluteGrothendieck.W72 (Cong Lin IsNearModLattice Tate ev0)
open AbsoluteGrothendieck.ClosedSurfaceGroupGalois.CuspSections (exponentialProperties independentEigensectionFamily y_rad cusp_vectors_linearIndependent powerSeriesSaturation shiftedSectionSpan eigenDefectOperator differentialLinearMap rad_normal₂)
open AbsoluteGrothendieck.TransportRankOne (iA IsPrimePowerTorsionPoint ConvergesOnOpenPolydisc₂)

noncomputable section
open AbsoluteGrothendieck.W72.U
variable {p : ℕ} [Fact p.Prime] {X : CtxAtEveryPrime p} {M M' : ModAtEveryPrime X}

open Classical in
theorem exists_common_eigBasis_translate_atEveryPrime (hEx : MarkedGroupDataExist₂AtEveryPrime p) (hGr : GradedOrGrowthStatementAtEveryPrime p) (hMk : Mark_Cut_atEveryPrime p) (hEg : UnconditionalSenOperator.SenEigenvalueOfCoboundaryTwistAtEveryPrime p) (z : PtAtEveryPrime M)
    {ζ : Fin M.h → ℂ_[p]} (hζ : IsPrimePowerTorsionPoint p ζ) :
    ∃ x, (∃ w, EigBasis p z.β z.T x w) ∧ ∃ w, EigBasis p z.β (M.TranslateGradedSenMatrix z.G z.β ζ) x w := by
  have hio := z.G.io_norm
  have hL : Lin z.G.io z.β := eucl_lin_atEveryPrime z
  obtain ⟨m, hm⟩ := id hζ
  have hζ' : IsPrimePowerTorsionPoint p ζ⁻¹ := ⟨m, fun i => by rw [Pi.inv_apply, inv_pow, hm, inv_one]⟩
  have e0 : ζ⁻¹ * ζ = 1 := funext fun i => inv_mul_cancel₀ fun e => by
    have := hm i
    rw [e, zero_pow (pow_ne_zero m (Fact.out : p.Prime).ne_zero)] at this
    exact zero_ne_one this
  obtain ⟨ψ, hψ1, hψn⟩ := exists_addChar_of_pow_eq_one (p := p) (fun i => z.G.io (ζ⁻¹ i)) m
    (fun i => by rw [← map_pow, Pi.inv_apply, inv_pow, hm, inv_one, map_one])
  obtain ⟨τ, hτ, hX, hCc, hsh⟩ := W72.TorsionTranslation.tau_main p (discFunctionProperties_holds₃ p) z.G.CC z.G.io M.h z.β hio hL ψ
    ⟨⟨m, hψn⟩, fun a ha => by rw [eucl_inj_atEveryPrime z hEx a ha, AddChar.map_zero_eq_one]⟩
  obtain ⟨hH, h1, -, -, -, hs⟩ := TransportRankOne.torsionTranslationRingHom_main p M.h
  have tr : ∀ f, ConvergesOnOpenPolydisc₂ p f → τ (TransportRankOne.res p z.G.io z.β ζ f) = onS z.G.io z.β f := fun f hf => by
    rw [TransportRankOne.res, (hsh _ ζ⁻¹ ((hs ζ hζ).1 f hf).1 hψ1).2, TransportRankOne.Res.shift_shift_eq_shift_mul hζ' hζ hf, e0, h1]
  obtain ⟨j, hj⟩ := exists_ringHom_eq_res_iA z.G.io z.β hζ
  have tj : ∀ f, τ (j f) = onZ z.G.io z.β f := fun f => by rw [hj, tr _ (hH f), iA, rankOneBaseCp_iota_eq_zc]; rfl
  have hol : ∀ f, Hol z.β (j f) := fun f => by rw [hj]; exact holomorphic_restrict_torsion hio hL hζ (hH f)
  obtain ⟨g, n, α, β, y, hM, hC⟩ := hMk X M
  obtain ⟨a, ha⟩ := exists_fam_cusp_vectors_on_line_atEveryPrime hEx hEg z hM hC
  have H0 := ha z.G.CC z.G.io z.G.θ z.β hio (fun _ => rfl) (exists_beta_ne_zero_atEveryPrime hEx z)
  have G := eucl_grd_atEveryPrime z hGr
  rw [cuspSections_eq_span_range_atEveryPrime z hC] at G
  have H1 := splitsAgreeingModSaturation_of H0 (fun i j => hol_onS_of_tate hio hL (tate_T_entry_atEveryPrime M i j)) G
  obtain ⟨ρ, ρ0, Ψ, hΨ⟩ := eucl_key_atEveryPrime M hM (y_rad hC) (W72.Th.th_J z.G.io z.β) _
    (by rw [W72.Th.th_J_eq]; exact eucl_th_ne_atEveryPrime z hEx)
  have G2 := (hGr X M M z LinearMap.id z.β le_rfl (fun _ _ => rfl) rfl).2 ζ hζ
  have sp : M.TranslateCuspSpan z.G z.β ζ = Submodule.span (PowerSeries z.G.CC) (Set.range fun f r => j (M.D (y f) r)) := by
    rw [← eucl_map_span_atEveryPrime hC j]
    simp only [hj, ModAtEveryPrime.TranslateCuspSpan]
  rw [sp] at G2
  have eT : (M.T.map (TransportRankOne.res p z.G.io z.β ζ)).map τ = M.T.map (onS z.G.io z.β) :=
    Matrix.ext fun i k => tr _ (tate_T_entry_atEveryPrime M i k)
  have ed : ∀ r, M.dz z.G z.β ζ r = j (th p (M.ab (M.b r)) - 1) := fun r => by rw [map_sub, map_one, hj, ModAtEveryPrime.dz]
  obtain ⟨H2, x2, u2, i2, S2, z2, c2⟩ := exists_split_finrank_KK_map_eq_card hio hL τ hτ hX hCc (T0 := M.T.map (TransportRankOne.res p z.G.io z.β ζ))
    (fun i k => holomorphic_restrict_torsion hio hL hζ (tate_T_entry_atEveryPrime M i k)) (fun r => by rw [ed]; exact hol _) (fun f r => hol _)
    (Ψ := fun f r => j (Ψ f r)) (fun f r => hol _) (hol ρ) (by rw [tj, ← W72.Th.th_J_eq]; exact ρ0)
    (fun f f' => by simpa only [map_sum, map_mul, apply_ite j, map_zero] using congrArg j (hΨ f f')) G2
    (δ := fun r => M.ab (M.b r))
    (fun r => by rw [ed, tj, ← W72.Th.th_J_eq, map_sub, map_one, W72.Th.th_J_eq, eucl_th_atEveryPrime])
    (by simp only [eT, tj]; exact H0)
  simp only [eT, tj] at H2
  obtain ⟨x1, u1, i1, E1, z1, a1, b1⟩ := eucl_basis_atEveryPrime z hGr
  refine ⟨x1, ⟨u1, E1⟩, exists_eigBasis_of_card_eqv_eq hio hL S2 fun t _ => ?_⟩
  have k := finrank_KK_eq_of_cycle_map H1 H2 (holomorphicCycleBijection_one _ _ _) t
  rw [c2, (W72.Step.st_dim E1 a1 b1 t).1] at k
  have sy : ∀ v, Eqv z.β t v ↔ Eqv z.β v t := fun v => ⟨eqv_beta_symm_atEveryPrime z, eqv_beta_symm_atEveryPrime z⟩
  rw [W72.Step.st_card _ i1, W72.Step.st_card _ i2, z1, z2]
  simp only [sy, k]
variable (p)

open Classical in
theorem classes_on_translates_eq_atEveryPrime (hEx : MarkedGroupDataExist₂AtEveryPrime p) (hGr : GradedOrGrowthStatementAtEveryPrime p) (hMk : Mark_Cut_atEveryPrime p) (hD : Dat_Cut_atEveryPrime p) (hCmp : Cmp_Cut_atEveryPrime p)
    (hEg : UnconditionalSenOperator.SenEigenvalueOfCoboundaryTwistAtEveryPrime p) : TranslatesHaveSameClassesAtEveryPrime p := by
  intro X M M' z k π β hV hπ hβ
  obtain ⟨z', s, rfl, rfl⟩ := exists_step_of_isModPowerKernel_atEveryPrime hEx hV hπ z
  subst hβ
  obtain ⟨x1, w1, -, hE1, -⟩ := exists_basis_dd_eq_X_of_step_atEveryPrime hGr s
  refine ⟨x1, ⟨w1, hE1⟩, fun ζ hζ => ?_⟩
  obtain ⟨xz, wz, -, hEz, -⟩ := ((hGr X M M' z s.π _ (fun v hv => ((hV v).1 hv).1) hπ rfl).2 ζ hζ).2.2.2.2.2
  have hL := lin_beta_pi_atEveryPrime s
  have hc0 := continuous_of_lin z'.G.zp_cont (lin_comp_ringHom₂ s.φ s.mapCompEmbedding hL)
  let v : Fin M'.R ⊕ Fin M'.R → z.G.CC := Sum.elim x1 xz
  have hev : ∀ᶠ μ in 𝓝[>] (0 : ℝ), ∀ a b, (IsNearModLattice (fun a => s.φ (z.β (s.π a))) μ (s.φ (v a)) (s.φ (v b)) ↔
      Eqv (fun a => s.φ (z.β (s.π a))) (s.φ (v a)) (s.φ (v b))) :=
    Filter.eventually_all.2 fun a => Filter.eventually_all.2 fun b => eventually_near_iff_eqv hc0 _ _
  obtain ⟨μ, hμ, hμ0⟩ := (hev.and self_mem_nhdsWithin).exists
  have hEq : ∀ a b, IsNearModLattice (fun a => s.φ (z.β (s.π a))) μ (s.φ (v a)) (s.φ (v b)) ↔
      Eqv (fun a => z.β (s.π a)) (v a) (v b) := fun a b =>
    (hμ a b).trans ⟨fun ⟨t, ht⟩ => ⟨t, s.φ.injective (by rw [map_add]; exact ht)⟩,
      fun ⟨t, ht⟩ => ⟨t, by rw [ht, map_add]⟩⟩
  obtain ⟨N, h1, h2⟩ := ((eventually_card_near_eigBasis_pt_eq_atEveryPrime hEx hGr hMk hD hCmp s 0 False (fun _ _ => zero_mulVec _) False.elim hE1 hμ0).and
    (card_near_eq_card_near_map_atEveryPrime hEx hGr hMk hD hCmp s hζ 0 (fun _ _ => zero_mulVec _) hEz hμ0)).exists
  obtain ⟨x, ⟨u, a1⟩, u', a2⟩ := exists_common_eigBasis_translate_atEveryPrime hEx hGr hMk hEg (s.pt N) hζ
  have key : ∀ a, (Finset.univ.filter fun i => Eqv (fun a => z.β (s.π a)) (v a) (x1 i)).card =
      (Finset.univ.filter fun i => Eqv (fun a => z.β (s.π a)) (v a) (xz i)).card := fun a => by
    refine Eq.trans ?_ (((h1 x u a1 (s.φ (v a))).1.symm.trans (h2 x u' a2 (s.φ (v a))).1).trans ?_)
    · exact congrArg _ (Finset.filter_congr fun i _ => (hEq a (Sum.inl i)).symm)
    · exact congrArg _ (Finset.filter_congr fun i _ => hEq a (Sum.inr i))
  refine exists_eigBasis_of_card_eqv_eq z.G.io_norm hL hEz.1 ?_
  rintro _ (⟨j, rfl⟩ | ⟨j, rfl⟩)
  exacts [key (Sum.inl j), key (Sum.inr j)]

end

end AbsoluteGrothendieck.ClosedSurfaceClasses.EigensectionInduction
