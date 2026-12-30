import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedGroupsModuloCusps.InductiveStep.KernelComparison
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ClosedGroupsModuloCusps.InductiveStep.ClassKernel
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ClosedGroupsModuloCusps.InductiveStep.ClassIsomorphism
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ClosedGroupsModuloCusps.SurfaceGroupClasses.ClosedGroupStatements

namespace AbsoluteGrothendieck.ClosedSurfaceClasses.EigensectionInduction
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights
  AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.GenusZeroAndOpenSubgroups AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.ClosedSurfaceClasses.L0 Filter Topology Module AbsoluteGrothendieck.ClosedSurfaceClasses.CuspClasses₃ AbsoluteGrothendieck.W71 AbsoluteGrothendieck.W71.Ch
open AbsoluteGrothendieck.L0 (EigBasis Eqv Hol KK Split Tors dd es form onS onZ val FunAuxiliaryStatement)
open AbsoluteGrothendieck.W72 (Cong Lin IsNearModLattice Tate ev0)
open AbsoluteGrothendieck.ClosedSurfaceGroupGalois.L0 (ClosedEigensectionsKilledAtZero)
open AbsoluteGrothendieck.ClosedSurfaceGroupGalois.CuspSections (y_rad powerSeriesSaturation)

noncomputable section
open Matrix AbsoluteGrothendieck.W72.Iso
variable {p : ℕ} [Fact p.Prime] {X : CtxAtEveryPrime p} {M : ModAtEveryPrime X}

theorem val_mem_Cv_of_mem_Sat_atEveryPrime (hMk : Mark_Cut_atEveryPrime p) (z : PtAtEveryPrime M) {ψ : AddChar M.B z.G.CC} (hT : Tors z.β ψ) (h1 : ψ ≠ 1)
    {c : Fin M.FreeModuleRank₂ → PowerSeries z.G.CC} (hc : ∀ r, Hol z.β (c r)) (hs : c ∈ Sat z.C) :
    (fun r => val z.β ψ (c r)) ∈ z.Cv ψ := by
  obtain ⟨g, n, α, β, y, hM, hC⟩ := hMk X.P M.up
  obtain ⟨a, ha⟩ : ∃ a, ψ a ≠ 1 := by
    by_contra h
    push Not at h
    exact h1 (AddChar.ext _ _ h)
  obtain ⟨-, -, act, -, -, -, hP, -⟩ := M.up.ex
  obtain ⟨v, hv, rfl⟩ := hP.2.2.2.1 a
  obtain ⟨Ψ, hΨ1⟩ := eucl_uni_atEveryPrime M.up hM (y_rad hC) ⟨v, hv⟩
  have hΨ3 : ∀ f f', ∑ r, onZ z.G.io z.β (Ψ f r) * onZ z.G.io z.β (M.D (y f') r) =
      if f = f' then es (z.β (M.up.ab v)) - 1 else 0 := fun f f' => by
    have e := congrArg (W72.Th.th_J z.G.io z.β) (hΨ1 f f')
    have hth : ∀ a, onZ z.G.io z.β (th p a) = es (z.β a) := eucl_th_atEveryPrime z.up
    simpa only [map_sum, map_mul, W72.Th.th_J_eq, apply_ite (W72.Th.th_J z.G.io z.β), map_zero, map_sub, map_one,
      hth] using e
  have e0 : z.C = Submodule.span (PowerSeries z.G.CC) (Set.range fun f r => onZ z.G.io z.β (M.D (y f) r)) :=
    span_onZ_D_rad_eq_span_range_atEveryPrime hC z.G.io z.β
  rw [e0] at hs
  have e1 := smul_eq_sum_of_mem_saturatedSpan hΨ3 hs
  obtain ⟨j, hj, -, hj2⟩ := exists_ringHom_torsion_value_atEveryPrime z.up hT
  have hol := eucl_hol_atEveryPrime z.up
  let O := holomorphicSubring (eucl_exp_atEveryPrime z.up).cl
  let A : Fin n → O := fun f => ∑ r, ⟨_, hol (Ψ f r)⟩ * ⟨c r, hc r⟩
  have e2 : ∀ r, (⟨_, eigensection_hol_es (M.up.ab v)⟩ - 1 : O) * ⟨c r, hc r⟩ = ∑ f, A f * ⟨_, hol (M.D (y f) r)⟩ :=
    fun r => Subtype.ext (by
      have := congrFun e1 r
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at this
      simp only [A, MulMemClass.coe_mul, AddSubgroupClass.coe_sub, OneMemClass.coe_one, AddSubmonoidClass.coe_finsetSum]
      exact this)
  let jA : Fin n → z.G.CC := fun f => j (A f)
  have e3 : (ψ (M.up.ab v) - 1) • (fun r => val z.β ψ (c r)) =
      ∑ f, jA f • fun r => val z.β ψ (onZ z.G.io z.β (M.D (y f) r)) := funext fun r => by
    have := congrArg j (e2 r)
    rw [map_mul, map_sub, map_one, map_sum, hj, hj] at this
    simp only [map_mul] at this
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [hj2] at this
    exact this.trans (Finset.sum_congr rfl fun f _ => congrArg (_ * ·) (hj _))
  rw [← (z.Cv ψ).smul_mem_iff (sub_ne_zero.2 ha), e3]
  exact Submodule.sum_mem _ fun f _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, y_rad hC f, rfl⟩)

theorem exists_constantCoeff_eq_of_mem_Cv_one_atEveryPrime (z : PtAtEveryPrime M) {u : Fin M.FreeModuleRank₂ → z.G.CC} (hu : u ∈ z.Cv 1) :
    ∃ c ∈ z.C, ∀ r, u r = PowerSeries.constantCoeff (c r) := by
  induction hu using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨y, hy, rfl⟩ := hv
    exact ⟨_, Submodule.subset_span ⟨y, hy, rfl⟩, fun r =>
      (discFunctionProperties_holds₃ p z.G.CC z.G.io M.h z.β z.G.io_norm (eucl_lin_atEveryPrime z.up)).2.2.2.2.1 _ (eucl_hol_atEveryPrime z.up _)⟩
  | zero => exact ⟨0, zero_mem _, fun r => by simp⟩
  | add a b _ _ h1 h2 =>
    obtain ⟨c, a1, a2⟩ := h1
    obtain ⟨c', b1, b2⟩ := h2
    exact ⟨c + c', add_mem a1 b1, fun r => by simp [a2, b2]⟩
  | smul t a _ h1 =>
    obtain ⟨c, a1, a2⟩ := h1
    exact ⟨(PowerSeries.C t : PowerSeries z.G.CC) • c, Submodule.smul_mem _ _ a1, fun r => by simp [a2]⟩

theorem constantCoeff_mem_Cv_one_of_mem_KY_atEveryPrime (z : PtAtEveryPrime M) {x : z.G.CC} {v : Fin M.FreeModuleRank₂ → PowerSeries z.G.CC} (hv : v ∈ z.CuspValuedAtZeroSections x) :
    (fun r => PowerSeries.constantCoeff (v r)) ∈ z.Cv 1 := by
  induction hv using Submodule.span_induction with
  | mem v hv => exact hv.2
  | zero => simp only [Pi.zero_apply, map_zero]; exact zero_mem _
  | add a b _ _ h1 h2 => simp only [Pi.add_apply, map_add]; exact add_mem h1 h2
  | smul t a _ h1 =>
    simp only [Pi.smul_apply, PowerSeries.constantCoeff_smul]
    exact Submodule.smul_mem _ t h1

theorem val_mem_Cv_of_val_mem_Cv_atEveryPrime (hMk : Mark_Cut_atEveryPrime p) (hDi : EigensectionDictionaryAtEveryPrime p) (z : PtAtEveryPrime M) {x : z.G.CC}
    {v v0 : Fin M.FreeModuleRank₂ → PowerSeries z.G.CC} (hv : ∀ r, Hol z.β (v r)) (h0 : v0 ∈ z.K x) (hh : ∀ r, Hol z.β (v0 r))
    (hs : v - v0 ∈ powerSeriesSaturation z.C) {ψ : AddChar M.B z.G.CC} (hT : Tors z.β ψ)
    (h1 : (fun r => val z.β ψ (v r)) ∈ z.Cv ψ) : (fun r => val z.β ψ (v0 r)) ∈ z.Cv ψ := by
  have F := discFunctionProperties_holds₃ p z.G.CC z.G.io M.h z.β z.G.io_norm (eucl_lin_atEveryPrime z.up)
  by_cases e : ψ = 1
  · subst e
    obtain ⟨c, c1, c2⟩ := exists_constantCoeff_eq_of_mem_Cv_one_atEveryPrime z h1
    simp only [F.2.2.2.2.1 _ (hh _), F.2.2.2.2.1 _ (hv _)] at c2 ⊢
    refine constantCoeff_mem_Cv_one_of_mem_KY_atEveryPrime z (((hDi X M z x).2.2.2 v0 h0).2 ⟨c - (v - v0),
      (powerSeriesSaturation z.C).sub_mem ⟨1, one_ne_zero, by rwa [one_smul]⟩ hs, fun r => ?_⟩)
    simp [c2]
  · have h2 : ∀ r, Hol z.β ((v - v0) r) := fun r => (holomorphicSubring (eucl_exp_atEveryPrime z.up).cl).sub_mem (hv r) (hh r)
    have h3 := (z.Cv ψ).sub_mem h1 (val_mem_Cv_of_mem_Sat_atEveryPrime hMk z hT e h2 hs)
    convert h3 using 1
    funext r
    have := (((F.2.1 ψ hT).2.2.1 _ _ (h2 r) (hh r)).1)
    rw [Pi.sub_apply, sub_add_cancel] at this
    rw [Pi.sub_apply, this, Pi.sub_apply, add_sub_cancel_left]

theorem kernelAtBasePointBound_of_eigensectionDictionary_atEveryPrime (hEx : Up.L0.MarkedGroupDataExist₂AtEveryPrime p) (hGr : Up.L0.GradedOrGrowthStatementAtEveryPrime p) (hU : Up.L0.ClassesOfPointAtEveryPrime p) (hMk : Mark_Cut_atEveryPrime p)
    (hEg : UnconditionalSenOperator.SenEigenvalueOfCoboundaryTwistAtEveryPrime p) (hCu : CuspStatementAtEveryPrime p) (hDi : EigensectionDictionaryAtEveryPrime p) : kernelAtBasePointBoundAtEveryPrime p := by
  intro X M M' z k π hV hπ L hL x
  obtain ⟨z', s, rfl, rfl⟩ := exists_step_of_isModPowerKernel_atEveryPrime hEx (isModPowerKernel_up₂_atEveryPrime hV) (up_ab_eq_pi_up_ab_atEveryPrime hV hπ) z.up
  obtain ⟨g, n, α, β, y, hM, hC⟩ := hMk X.P M.up
  obtain ⟨g', n', α', β', y', hM', hC'⟩ := hMk X.P M'.up
  obtain ⟨x1, H⟩ := exists_splitsAgreeingModSaturation_atEveryPrime hEx hGr hEg z.up hM hC
  obtain ⟨x0, H'⟩ := exists_splitsAgreeingModSaturation_beta_pi_atEveryPrime hEx hGr hEg s hM' hC'
  obtain ⟨Φ, A, hnat, hval⟩ := smaller_lattice_map_properties_atEveryPrime hEx hU z.up s.hV s.hπ (exists_beta_pi_ne_zero_atEveryPrime hEx s) hM hC hC'
  have e0 : z.C = Submodule.span (PowerSeries z.G.CC) (Set.range fun f r => onZ z.G.io z.β (M.D (y f) r)) :=
    span_onZ_D_rad_eq_span_range_atEveryPrime hC z.G.io z.β
  obtain ⟨a, t, H0, xc, w, -, -, -, -, -, -, -, -, h3⟩ := ((hCu X M).2 g n α β y hM hC).2.2.2.2.2.2.2 z
  refine finrank_le_of_mulVec_sub_mem_saturatedSpan H H' A (x := x) (K1 := z.CuspValuedAtTorsionSections s.k x) (Submodule.span_le.2 fun w hw => hw.1)
    (Submodule.span_le.2 fun w hw => hw.1)
    (fun v hv => ((h3 x).2.2.2.1 s.k).1 ((hDi X M z x).2.2.1 v hv.1 (by rw [e0]; exact hv.2))) (exists_mulVec_sub_mem_saturatedSpan_of_mem_span ?_)
  · rintro u ⟨hu, h0⟩
    obtain ⟨v0, a1, a2⟩ := exists_mem_KK_mulVec_sub_mem_saturatedSpan H H' A hu
    refine ⟨v0, ?_, a2⟩
    change (v0 : Fin M.FreeModuleRank₂ → PowerSeries z.G.CC) ∈ z.CuspValuedAtTorsionSections s.k x
    refine Submodule.subset_span (R := z.G.CC) (M := Fin M.FreeModuleRank₂ → PowerSeries z.G.CC) ⟨a1, fun ψ hψ => ?_⟩
    have hT : Tors z.β ψ := ⟨⟨_, hψ⟩, fun a ha => by rw [eucl_inj_atEveryPrime z.up hEx a ha, AddChar.map_zero_eq_one]⟩
    refine val_mem_Cv_of_val_mem_Cv_atEveryPrime hMk hDi z (A.hol u (H'.mem.1 hu).1) a1 (H.mem.1 a1).1 (by rw [e0]; exact a2) hT ?_
    obtain ⟨Λ, hΛ⟩ := hval ψ hT hψ
    let Λ' : Matrix (Fin M.FreeModuleRank₂) (Fin M'.FreeModuleRank₂) z.G.CC := Λ
    have h2 : Submodule.map Λ'.mulVecLin (Submodule.span z.G.CC ((fun (y : X.P.F) (r : Fin M'.FreeModuleRank₂) =>
        z.G.io (GaussFieldAbelConverse.zc p (MvPowerSeries.constantCoeff (M'.D y r)))) '' (Up.L0.Rad X.P.x : Set X.P.F))) ≤
        z.Cv ψ := by
      rw [Submodule.map_span, Submodule.span_le]
      rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩
      refine Submodule.subset_span ⟨v, hv, ?_⟩
      have e2 := hΛ _ fun l => hol_onZ_of_lin z.up.G.io_norm (lin_beta_pi_atEveryPrime s) (M'.up.D v l)
      rw [hnat v (M'.up.cap.1 hv)] at e2
      exact e2.trans (congrArg Λ.mulVec (funext fun l => onZ_const _))
    have e := hΛ u (H'.mem.1 hu).1
    exact e.symm ▸ h2 (Submodule.mem_map_of_mem ((hL z.G.CC z.G.io _).1 h0))

end

end AbsoluteGrothendieck.ClosedSurfaceClasses.EigensectionInduction
