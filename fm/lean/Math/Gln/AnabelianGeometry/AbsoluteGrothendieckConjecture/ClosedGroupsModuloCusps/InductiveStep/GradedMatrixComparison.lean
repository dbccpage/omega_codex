import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedGroupsModuloCusps.InductiveStep.BaseChange
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedGroupsModuloCusps.InductiveStep.ClassIsomorphism
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedGroupsModuloCusps.InductiveStep.ClusterSeparation
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TorsionTranslateInvariance.NearPoints.RankBaseChange

namespace AbsoluteGrothendieck.ClosedSurfaceClasses.EigensectionInduction
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights
  AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.GenusZeroAndOpenSubgroups AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.SenSplittingMarkedGroup.OpenGroupFoxCalculus AbsoluteGrothendieck.ClosedSurfaceClasses.Up.L0 Filter Topology Matrix Module AbsoluteGrothendieck.ClosedSurfaceClasses.CuspClasses₃ AbsoluteGrothendieck.W71 AbsoluteGrothendieck.W71.Ch
open AbsoluteGrothendieck.L0 (Eig EigBasis Eqv GaussField₂ Hol IsHolomorphicOverRadius IsEig KK Split ThetaConnection Tors beta chi dZ dd es expSeries_add₅ expSeries_zero₅ form onS onZ
  shift toV val)
open AbsoluteGrothendieck.W72 (Cong Lin IsNearModLattice Tate ev0)
open AbsoluteGrothendieck.ClosedSurfaceGroupGalois.CuspSections (exponentialProperties independentEigensectionFamily y_rad cusp_vectors_linearIndependent powerSeriesSaturation shiftedSectionSpan eigenDefectOperator differentialLinearMap rad_normal₂)
open AbsoluteGrothendieck.TransportRankOne (iA IsPrimePowerTorsionPoint ConvergesOnOpenPolydisc₂)
noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : Ctx p} {M M' : Mod X}

theorem res_one_eq_onS_and_onZ {CC : Type} [NontriviallyNormedField CC] [CharZero CC] {h : ℕ} (io : ℂ_[p] →+* CC)
    (β : (Fin h → ℤ_[p]) → CC) : TransportRankOne.res p io β 1 = onS io β ∧ ∀ F, TransportRankOne.res p io β 1 (iA p F) = onZ io β F := by
  have e1 : TransportRankOne.res p io β 1 = onS io β := funext fun F => congrArg _ ((TransportRankOne.torsionTranslationRingHom_main p _).2.1 F)
  exact ⟨e1, fun F => by rw [e1, iA, rankOneBaseCp_iota_eq_zc]; rfl⟩

theorem gradedMatrix_at_one (M : Mod X) {g : ℕ} (G : GaussField₂ p g) {β : M.B → G.CC} (hL : Lin G.io β) :
    M.TranslateGradedSenMatrix G β 1 = M.LineGradedSenMatrix G β := by
  obtain ⟨e1, e2⟩ := res_one_eq_onS_and_onZ G.io β
  have e3 : M.dz G β 1 = fun r => es (β (M.ab (M.b r))) - 1 := funext fun r => by
    rw [Mod.dz, e2, onZ_th_eq_es G.io_norm hL]
  have e4 : M.TranslateCuspSpan G β 1 = M.CuspSpanOnLine G β := by simp only [Mod.TranslateCuspSpan, Mod.CuspSpanOnLine, e2]
  rw [Mod.TranslateGradedSenMatrix, e1, e3, e4, Mod.LineGradedSenMatrix]

theorem tan1_of_eq_sum_forms {act : OpenInertiaAction p M.h} (hP : Pair p X.ρ M.V act M.ab) {N : Matrix (Fin M.h) (Fin M.h) ℂ_[p]}
    (hN : ∀ c : Fin M.h → ℂ_[p], T0.WtF p act 1 c → N.mulVec c = ((1 : ℤ) : ℂ_[p]) • c) (z : Pt M) {CC : Type}
    [NontriviallyNormedField CC] [CharZero CC] {io : ℂ_[p] →+* CC} (hio : ∀ a, ‖io a‖ = ‖a‖) {b : M.B → CC}
    (hL : Lin io b) (θ : Fin (M.d + 1) → CC) (hb : ∀ v, b v = ∑ j, θ j * io (form (z.c j) v)) (hne : ∃ v, b v ≠ 0) :
    IsNonzeroWeightOneForm io N b := by
  refine ⟨hio, hL, Function.ne_iff.2 hne, fun l => ?_⟩
  simp only [hb, W72.Sex.form_single₂, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  have e := congrFun (hN _ ((OpenSubgroupModule.OpenSubgroupAbelianisation.ab_wt hP 1 _).2 (z.c_wt j))) l
  rw [Int.cast_one, one_smul] at e
  rw [← e, Matrix.mulVec, dotProduct, map_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [map_mul]; ring

theorem holomorphic_restrict_torsion {CC : Type} [NontriviallyNormedField CC] [IsUltrametricDist CC] [CompleteSpace CC] [CharZero CC]
    [IsAlgClosed CC] {h : ℕ} {io : ℂ_[p] →+* CC} {b : (Fin h → ℤ_[p]) → CC} (hio : ∀ c, ‖io c‖ = ‖c‖)
    (hL : Lin io b) {ζ : Fin h → ℂ_[p]} (hζ : IsPrimePowerTorsionPoint p ζ) {f : padicComplexPowerSeries p h} (hf : ConvergesOnOpenPolydisc₂ p f) : Hol b (TransportRankOne.res p io b ζ f) :=
  hol_onS_of_tate hio hL (((TransportRankOne.torsionTranslationRingHom_main p h).2.2.2.2.2 ζ hζ).1 f hf).1

theorem graded_map_Tz_of_step (hGr : GradedOrGrowthStatement p) {z : Pt M} {z' : Pt M'} (s : Step z z') {ζ : Fin M'.h → ℂ_[p]}
    (hζ : IsPrimePowerTorsionPoint p ζ) :
    Grd ⊤ (fun a => s.φ (z.β (s.π a))) (M'.T.map (TransportRankOne.res p z'.G.io (fun a => s.φ (z.β (s.π a))) ζ))
      (dL z'.G.io (fun a => s.φ (z.β (s.π a))) ζ fun r => M'.ab (M'.b r))
      (M'.TranslateCuspSpan z'.G (fun a => s.φ (z.β (s.π a))) ζ)
      ((M'.TranslateGradedSenMatrix z.G (fun a => z.β (s.π a)) ζ).map (PowerSeries.map s.φ)) := by
  have hL0 := lin_beta_pi s
  have mr : ∀ F, PowerSeries.map s.φ (TransportRankOne.res p z.G.io (fun a => z.β (s.π a)) ζ F) =
      TransportRankOne.res p z'.G.io (fun a => s.φ (z.β (s.π a))) ζ F := fun F => W72.Step.map_restriction_eq s.φ _ _ s.mapCompEmbedding _ _
  have G := (hGr X M M' z s.π _ (fun v hv => ((s.hV v).1 hv).1) s.hπ rfl).2 ζ hζ
  unfold Mod.TranslateCuspSpan at G
  have hh : ∀ i j, Hol (fun a => z.β (s.π a)) (M'.T.map (TransportRankOne.res p z.G.io (fun a => z.β (s.π a)) ζ) i j) := fun i j => by
    rw [Matrix.map_apply]
    exact holomorphic_restrict_torsion z.G.io_norm hL0 hζ (tate_T_entry M' i j)
  have G0 := gradedMatrix_baseChange s.φ z.G.io_norm s.φ_norm hL0 (T := M'.T.map (TransportRankOne.res p z.G.io (fun a => z.β (s.π a)) ζ))
    hh G
  have e1 : (M'.T.map (TransportRankOne.res p z.G.io (fun a => z.β (s.π a)) ζ)).map (PowerSeries.map s.φ) =
      M'.T.map (TransportRankOne.res p z'.G.io (fun a => s.φ (z.β (s.π a))) ζ) := Matrix.ext fun i j => by
    simp only [Matrix.map_apply, mr]
  have e2 : (fun r => PowerSeries.map s.φ (M'.dz z.G (fun a => z.β (s.π a)) ζ r)) =
      dL z'.G.io (fun a => s.φ (z.β (s.π a))) ζ fun r => M'.ab (M'.b r) := funext fun r => by
    rw [Mod.dz, map_sub, map_one, mr, dL]
  have e3 : (fun (y : X.F) (r : Fin M'.R) => PowerSeries.map s.φ
      (TransportRankOne.res p z.G.io (fun a => z.β (s.π a)) ζ (iA p (M'.D y r)))) =
      fun y r => TransportRankOne.res p z'.G.io (fun a => s.φ (z.β (s.π a))) ζ (iA p (M'.D y r)) :=
    funext fun y => funext fun r => mr _
  rw [e1, e2, e3] at G0
  unfold Mod.TranslateCuspSpan
  exact G0

open Classical in
theorem card_near_eq_card_near_map (hEx : MarkedGroupDataExist₂ p) (hGr : GradedOrGrowthStatement p) (hMk : Mark_Cut p) (hD : Dat_Cut p) (hCmp : Cmp_Cut p)
    {z : Pt M} {z' : Pt M'} (s : Step z z') {ζ : Fin M'.h → ℂ_[p]} (hζ : IsPrimePowerTorsionPoint p ζ)
    (L : Matrix (Fin M'.R) (Fin M'.R) z'.G.CC)
    (hL : ∀ v ∈ Rad X.x, L *ᵥ (ev0 fun r => TransportRankOne.res p z'.G.io (fun a => s.φ (z.β (s.π a))) ζ (iA p (M'.D v r))) = 0)
    {x0 : Fin M'.R → z.G.CC} {w0 : Fin M'.R → Fin M'.R → PowerSeries z.G.CC}
    (hE0 : EigBasis p (fun a => z.β (s.π a)) (M'.TranslateGradedSenMatrix z.G (fun a => z.β (s.π a)) ζ) x0 w0) {μ : ℝ} (hμ : 0 < μ) :
    ∀ᶠ N in atTop, ∀ (x1 : Fin M'.R → z'.G.CC) (w1 : Fin M'.R → Fin M'.R → PowerSeries z'.G.CC),
      EigBasis p (s.pt N).β (M'.TranslateGradedSenMatrix z'.G (s.pt N).β ζ) x1 w1 → ∀ y : z'.G.CC,
      (Finset.univ.filter fun i => IsNearModLattice (fun a => s.φ (z.β (s.π a))) μ y (x1 i)).card =
        (Finset.univ.filter fun i => IsNearModLattice (fun a => s.φ (z.β (s.π a))) μ y (s.φ (x0 i))).card ∧
      ((ζ = 1 ∧ ∀ v, L *ᵥ v = 0 → v ∈ Submodule.span z'.G.CC ((fun (v : X.F) => ev0 fun r =>
          TransportRankOne.res p z'.G.io (fun a => s.φ (z.β (s.π a))) ζ (iA p (M'.D v r))) '' (Rad X.x : Set X.F))) →
        finrank z'.G.CC (Submodule.span z'.G.CC {v : Fin M'.R → z'.G.CC |
          ∃ i, IsNearModLattice (fun a => s.φ (z.β (s.π a))) μ y (s.φ (x0 i)) ∧
            v = L *ᵥ (ev0 fun r => PowerSeries.map s.φ (w0 i r))}) ≤
        finrank z'.G.CC (Submodule.span z'.G.CC {v : Fin M'.R → z'.G.CC |
          ∃ i, IsNearModLattice (fun a => s.φ (z.β (s.π a))) μ y (x1 i) ∧ v = L *ᵥ (ev0 (w1 i))})) := by
  obtain ⟨g, f, α0, β0, y, h1, h2⟩ := hMk X M'
  obtain ⟨hVo, -, act, c, up, U, hP, hX, hB⟩ := M'.ex
  obtain ⟨n, act', N, a1, a3, -, hI, -⟩ := hD X M' act c up U hP hX hB g f α0 β0 y h1 h2
  have hP' : Pair p X.ρ M'.V act' M'.ab := ⟨a1.trans hP.1, fun σ hσ => hP.2.1 σ (a1 hσ), hP.2.2.1, hP.2.2.2.1,
    fun σ hσ v hv i => by rw [a3 σ hσ]; exact hP.2.2.2.2 σ (a1 hσ) v hv i⟩
  have hL0 := lin_beta_pi s
  have hL' : Lin z'.G.io fun a => s.φ (z.β (s.π a)) := W72.U.lin_comp_ringHom₂ s.φ s.mapCompEmbedding hL0
  have t0 : IsNonzeroWeightOneForm z'.G.io N fun a => s.φ (z.β (s.π a)) :=
    tan1_of_eq_sum_forms hP' (hI.sen 1) z' z'.G.io_norm hL' (fun l => s.φ (Function.extend s.ι z.G.θ 0 l))
      (fun v => by simp only [character_proj_eq_sum_forms s v, map_sum, map_mul, s.mapCompEmbedding])
      ((exists_beta_pi_ne_zero hEx s).imp fun v hv => (map_ne_zero s.φ).2 hv)
  have sp : ∀ b : M'.B → z'.G.CC, M'.TranslateCuspSpan z'.G b ζ = cL z'.G.io b ζ (fun k => M'.D (y k)) := fun b => by
    obtain ⟨j, hj⟩ := exists_ringHom_eq_res_iA z'.G.io b hζ
    have h3 := eucl_map_span h2 j
    simp only [hj] at h3
    exact h3
  have G1 := graded_map_Tz_of_step hGr s hζ
  rw [sp] at G1
  obtain ⟨η, hη, hη'⟩ := hCmp _ _ _ _ _ _ _ _ _ _ _ hI z'.G.CC z'.G.io _ ζ ⊤ _ _ _ L t0 hζ G1
    (eigenbasisBaseChange_holds p _ z'.G.CC z.G.io s.φ _ _ _ _ _ _ z.G.io_norm s.φ_norm hL0 hE0).1
    (fun k => hL _ (y_rad h2 k)) μ hμ
  filter_upwards [eventually_norm_pt_c_le s hη] with m hm x1 w1 hE1 y1
  have G2 := (hGr X M' M' (s.pt m) LinearMap.id (s.pt m).β le_rfl (fun _ _ => rfl) rfl).2 ζ hζ
  have e2 := sp (s.pt m).β
  have G3 : Grd z'.G.FF (s.pt m).β (M'.T.map (TransportRankOne.res p z'.G.io (s.pt m).β ζ))
      (dL z'.G.io (s.pt m).β ζ fun r => M'.ab (M'.b r)) (cL z'.G.io (s.pt m).β ζ fun k => M'.D (y k))
      (M'.TranslateGradedSenMatrix z'.G (s.pt m).β ζ) := by
    rw [← e2]; exact G2
  obtain ⟨b1, b2⟩ := hη' (s.pt m).β (tan1_of_eq_sum_forms hP' (hI.sen 1) (s.pt m) z'.G.io_norm (eucl_lin (s.pt m)) z'.G.θ
    (fun _ => rfl) (exists_beta_ne_zero hEx (s.pt m))) (fun i => norm_beta_sub_phi_beta_le (s.scale m) hη.le hm _) _ _ x1 w1 G3 hE1 y1
  refine ⟨b1, fun ⟨q1, q2⟩ => b2 q1 fun v hv => ?_⟩
  obtain ⟨j, hj⟩ := exists_ringHom_eq_res_iA z'.G.io (fun a => s.φ (z.β (s.π a))) hζ
  have h3 := eucl_map_span h2 (PowerSeries.constantCoeff.comp j)
  simp only [RingHom.comp_apply, hj] at h3
  exact h3 ▸ q2 v hv

end
end AbsoluteGrothendieck.ClosedSurfaceClasses.EigensectionInduction
