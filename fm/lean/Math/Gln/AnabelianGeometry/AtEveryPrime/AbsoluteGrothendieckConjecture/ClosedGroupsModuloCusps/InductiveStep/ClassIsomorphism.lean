import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedGroupsModuloCusps.InductiveStep.ClassIsomorphism
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ClosedGroupsModuloCusps.CuspClasses.CuspSectionMultiplicities
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ClosedGroupsModuloCusps.InductiveStep.SmallerLatticeMap
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ClosedGroupsModuloCusps.InductiveStep.LatticeMapStepExistence

namespace AbsoluteGrothendieck.ClosedSurfaceClasses.EigensectionInduction
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights
  AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.GenusZeroAndOpenSubgroups AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.SenSplittingMarkedGroup.OpenGroupFoxCalculus AbsoluteGrothendieck.ClosedSurfaceClasses.Up.L0 Filter Topology Matrix Module AbsoluteGrothendieck.ClosedSurfaceClasses.CuspClasses₃ AbsoluteGrothendieck.W71 AbsoluteGrothendieck.W71.Ch
open AbsoluteGrothendieck.L0 (Eig EigBasis Eqv GaussField₂ Hol IsHolomorphicOverRadius IsEig KK Split ThetaConnection Tors beta chi dZ dd es expSeries_add₅ expSeries_zero₅ form onS onZ
  shift toV val)
open AbsoluteGrothendieck.W72 (Cong Lin IsNearModLattice Tate ev0)
open AbsoluteGrothendieck.ClosedSurfaceGroupGalois.CuspSections (exponentialProperties independentEigensectionFamily y_rad cusp_vectors_linearIndependent powerSeriesSaturation shiftedSectionSpan eigenDefectOperator differentialLinearMap rad_normal₂)
open AbsoluteGrothendieck.TransportRankOne (iA IsPrimePowerTorsionPoint res ConvergesOnOpenPolydisc₂)

noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : CtxAtEveryPrime p} {M M' : ModAtEveryPrime X}

theorem rank_d_add_one_add_e_pos_atEveryPrime (M : ModAtEveryPrime X) : 0 < M.d + 1 + M.e := by omega

theorem exists_beta_ne_zero_atEveryPrime (hEx : MarkedGroupDataExist₂AtEveryPrime p) (z : PtAtEveryPrime M) : ∃ v, z.β v ≠ 0 :=
  ⟨fun _ => 1, fun h => one_ne_zero (congrFun (eucl_inj_atEveryPrime z hEx _ h) ⟨0, rank_d_add_one_add_e_pos_atEveryPrime M⟩)⟩

theorem exists_beta_pi_ne_zero_atEveryPrime (hEx : MarkedGroupDataExist₂AtEveryPrime p) {z : PtAtEveryPrime M} {z' : PtAtEveryPrime M'} (s : StepAtEveryPrime z z') : ∃ v, z.β (s.π v) ≠ 0 := by
  obtain ⟨a, ha⟩ := (exists_eq_beta_pi_iff_exists_cong_atEveryPrime M M' s.k s.π s.hV s.hπ z.β _).2
    ⟨fun _ => (p : ℤ_[p]) ^ s.k, fun i => by simp, rfl⟩
  refine ⟨a, fun h => ?_⟩
  have h2 := congrFun (eucl_inj_atEveryPrime z hEx _ (ha.trans h)) ⟨0, rank_d_add_one_add_e_pos_atEveryPrime M⟩
  exact pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero) h2

theorem character_proj_eq_sum_forms_atEveryPrime {z : PtAtEveryPrime M} {z' : PtAtEveryPrime M'} (s : StepAtEveryPrime z z') (v : M'.B) :
    z.β (s.π v) = ∑ l, Function.extend s.ι z.G.θ 0 l * z.G.io (form (z'.c l) v) := by
  rw [← sum_mul_comp_eq_sum_extend_mul]
  exact Finset.sum_congr rfl fun j _ => congrArg (fun t => z.G.θ j * z.G.io t) (s.hc j v).symm

theorem lin_beta_pi_atEveryPrime {z : PtAtEveryPrime M} {z' : PtAtEveryPrime M'} (s : StepAtEveryPrime z z') : Lin z.G.io fun a => z.β (s.π a) :=
  W72.Fox.lin_comp_linearMap_eq_sum z.G.io (eucl_lin_atEveryPrime z) s.π

theorem graded_Tl_beta_pi_atEveryPrime (hGr : GradedOrGrowthStatementAtEveryPrime p) {z : PtAtEveryPrime M} {z' : PtAtEveryPrime M'} (s : StepAtEveryPrime z z') :
    Grd z.G.FF (fun a => z.β (s.π a)) (M'.T.map (onS z.G.io fun a => z.β (s.π a)))
      (fun r : Fin M'.R => es (z.β (s.π (M'.ab (M'.b r)))) - 1) (M'.CuspSpanOnLine z.G fun a => z.β (s.π a))
      (M'.LineGradedSenMatrix z.G fun a => z.β (s.π a)) :=
  (hGr X M M' z s.π _ (fun v hv => ((s.hV v).1 hv).1) s.hπ rfl).1
variable {g n : ℕ} {α β : Fin g → M.V} {y : Fin n → M.V}

theorem exists_splitsAgreeingModSaturation_atEveryPrime (hEx : MarkedGroupDataExist₂AtEveryPrime p) (hGr : GradedOrGrowthStatementAtEveryPrime p) (hE : UnconditionalSenOperator.SenEigenvalueOfCoboundaryTwistAtEveryPrime p) (z : PtAtEveryPrime M) (hM : MarkSys p α β y)
    (hC : CuspsOf X.x M.V y) : ∃ x : Fin n → z.G.CC, splitsAgreeingModSaturation z.β z.T0 z.T (fun r => M.ab (M.b r)) x
      fun f r => onZ z.G.io z.β (M.D (y f) r) := by
  obtain ⟨a, ha⟩ := exists_fam_cusp_vectors_on_line_atEveryPrime hEx hE z hM hC
  have G := eucl_grd_atEveryPrime z hGr
  rw [cuspSections_eq_span_range_atEveryPrime z hC] at G
  exact ⟨_, splitsAgreeingModSaturation_of (ha z.G.CC z.G.io z.G.θ z.β z.G.io_norm (fun _ => rfl) (exists_beta_ne_zero_atEveryPrime hEx z))
    (fun i j => hol_onS_of_tate z.G.io_norm (eucl_lin_atEveryPrime z) (tate_T_entry_atEveryPrime M i j)) G⟩

theorem exists_splitsAgreeingModSaturation_beta_pi_atEveryPrime (hEx : MarkedGroupDataExist₂AtEveryPrime p) (hGr : GradedOrGrowthStatementAtEveryPrime p) (hE : UnconditionalSenOperator.SenEigenvalueOfCoboundaryTwistAtEveryPrime p) {z : PtAtEveryPrime M} {z' : PtAtEveryPrime M'} (s : StepAtEveryPrime z z')
    {α β : Fin g → M'.V} {y : Fin n → M'.V} (hM : MarkSys p α β y) (hC : CuspsOf X.x M'.V y) :
    ∃ x : Fin n → z.G.CC, splitsAgreeingModSaturation (fun a => z.β (s.π a)) (M'.T.map (onS z.G.io fun a => z.β (s.π a)))
      (M'.LineGradedSenMatrix z.G fun a => z.β (s.π a)) (fun r => M'.ab (M'.b r)) x
      fun f r => onZ z.G.io (fun a => z.β (s.π a)) (M'.D (y f) r) := by
  obtain ⟨a, ha⟩ := exists_fam_cusp_vectors_on_line_atEveryPrime hEx hE z' hM hC
  have G := graded_Tl_beta_pi_atEveryPrime hGr s
  rw [ModAtEveryPrime.CuspSpanOnLine, span_onZ_D_rad_eq_span_range_atEveryPrime hC] at G
  exact ⟨_, splitsAgreeingModSaturation_of (ha z.G.CC z.G.io _ _ z.G.io_norm (character_proj_eq_sum_forms_atEveryPrime s) (exists_beta_pi_ne_zero_atEveryPrime hEx s))
    (fun i j => hol_onS_of_tate z.G.io_norm (lin_beta_pi_atEveryPrime s) (tate_T_entry_atEveryPrime M' i j)) G⟩

theorem finrank_K_inf_Cb_pi_eq_atEveryPrime (hEx : MarkedGroupDataExist₂AtEveryPrime p) (hGr : GradedOrGrowthStatementAtEveryPrime p) (hCL : ClassesOfPointAtEveryPrime p) (hMk : Mark_Cut_atEveryPrime p) (hE : UnconditionalSenOperator.SenEigenvalueOfCoboundaryTwistAtEveryPrime p)
    (z : PtAtEveryPrime M) {k : ℕ} {π : M'.B →ₗ[ℤ_[p]] M.B} (hV : M.IsModPowerKernel k M'.V) (hπ : ∀ v ∈ M'.V, M.ab v = π (M'.ab v))
    (x : z.G.CC) :
    finrank z.G.CC (KK (fun a => z.β (π a)) (M'.LineGradedSenMatrix z.G fun a => z.β (π a)) (fun r => M'.ab (M'.b r)) x) = z.m x ∧
    finrank z.G.CC ↥(KK (fun a => z.β (π a)) (M'.LineGradedSenMatrix z.G fun a => z.β (π a)) (fun r => M'.ab (M'.b r)) x ⊓
      (M'.CuspSpanOnLine z.G fun a => z.β (π a)).restrictScalars z.G.CC) =
      finrank z.G.CC ↥(z.K x ⊓ (M.CuspSpanOnLine z.G z.β).restrictScalars z.G.CC) := by
  obtain ⟨z', s, rfl, rfl⟩ := exists_step_of_isModPowerKernel_atEveryPrime hEx hV hπ z
  obtain ⟨g, n, α, β, y, hM, hC⟩ := hMk X M
  obtain ⟨g', n', α', β', y', hM', hC'⟩ := hMk X M'
  obtain ⟨x1, H⟩ := exists_splitsAgreeingModSaturation_atEveryPrime hEx hGr hE z hM hC
  obtain ⟨x0, H'⟩ := exists_splitsAgreeingModSaturation_beta_pi_atEveryPrime hEx hGr hE s hM' hC'
  obtain ⟨Φ, A, -⟩ := smaller_lattice_map_properties_atEveryPrime hEx hCL z hV hπ (exists_beta_pi_ne_zero_atEveryPrime hEx s) hM hC hC'
  refine ⟨finrank_KK_eq_of_cycle_map H H' A x, ?_⟩
  rw [cuspSections_eq_span_range_atEveryPrime z hC, ModAtEveryPrime.CuspSpanOnLine, span_onZ_D_rad_eq_span_range_atEveryPrime hC', H'.fam.cu, ← eucl_K_sat H'.fam, PtAtEveryPrime.K, H.fam.cu, ← eucl_K_sat H.fam]
  exact finrank_KK_inf_saturatedSpan_eq H H' A x
variable (p)

theorem kernelClassesInvariant_of_gradedSenMatrixExists_atEveryPrime (hEx : MarkedGroupDataExist₂AtEveryPrime p) (hGr : GradedOrGrowthStatementAtEveryPrime p) (hCL : ClassesOfPointAtEveryPrime p) (hMk : Mark_Cut_atEveryPrime p) (hE : UnconditionalSenOperator.SenEigenvalueOfCoboundaryTwistAtEveryPrime p) :
    KernelClassesInvariantAtEveryPrime p := fun _ _ _ z _ _ hV hπ x => (finrank_K_inf_Cb_pi_eq_atEveryPrime hEx hGr hCL hMk hE z hV hπ x).1

end

end AbsoluteGrothendieck.ClosedSurfaceClasses.EigensectionInduction
