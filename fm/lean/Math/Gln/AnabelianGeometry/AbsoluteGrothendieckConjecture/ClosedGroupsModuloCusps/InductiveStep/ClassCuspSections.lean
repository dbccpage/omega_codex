import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedGroupsModuloCusps.InductiveStep.ClassKernel

namespace AbsoluteGrothendieck.ClosedSurfaceClasses.EigensectionInduction
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights
  AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.GenusZeroAndOpenSubgroups AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.ClosedSurfaceClasses.L0 Filter Topology Module AbsoluteGrothendieck.ClosedSurfaceClasses.CuspClasses₃ AbsoluteGrothendieck.W71 AbsoluteGrothendieck.W71.Ch
open AbsoluteGrothendieck.L0 (EigBasis Eqv Hol KK Split Tors dd es form onS onZ val FunAuxiliaryStatement)
open AbsoluteGrothendieck.W72 (Cong Lin IsNearModLattice Tate ev0)
open AbsoluteGrothendieck.ClosedSurfaceGroupGalois.L0 (ClosedEigensectionsKilledAtZero)
open AbsoluteGrothendieck.ClosedSurfaceGroupGalois.CuspSections (y_rad powerSeriesSaturation)
noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : Ctx p} {M M' : Mod X}

open Classical in
theorem up_Cl_of_finrank_Cu_eq_card (h1 : ClassesOfPoint p) (z : Pt M) {n : ℕ} (x : Fin n → z.G.CC) (b : M'.B → z.G.CC) (h0 : b 0 = 0)
    (h : ∀ κ, Module.finrank z.G.CC (z.CuspSections₂ κ) = (Finset.univ.filter fun f => Eqv b (x f) κ).card) (f : Fin n) :
    z.up.RepresentsMarkedClass₂ (x f) := by
  have hf := ((h1 X M z).2.2.2.2.2.2.1 (x f)).1
  have h2 : Module.finrank z.G.CC (z.CuspSections₂ (x f)) ≤ Module.finrank z.G.CC (z.K (x f)) :=
    Submodule.finrank_mono inf_le_left
  have h3 : 0 < Module.finrank z.G.CC (z.CuspSections₂ (x f)) := by
    rw [h]
    exact Finset.card_pos.2 ⟨f, Finset.mem_filter.2 ⟨Finset.mem_univ f, 0, by rw [h0, add_zero]⟩⟩
  exact h3.trans_le h2

theorem form_smul_left_padicInt {h : ℕ} (t : ℂ_[p]) (c : Fin h → ℂ_[p]) (a : Fin h → ℤ_[p]) : form (t • c) a = t * form c a := by
  simp only [form, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

open Classical in
theorem tendsto_norm_sub_extend_sum_zero {z : Pt M} {z' : Pt M'} (s : Step z z') (a : Fin (M'.d + 1) → ℂ_[p]) :
    Tendsto (fun N : ℕ => ‖∑ l, z'.G.θ l * z'.G.io (if l ∈ Set.range s.ι then 1 else (p : ℂ_[p]) ^ N) * z'.G.io (a l) -
      s.φ (∑ l, Function.extend s.ι z.G.θ 0 l * z.G.io (a l))‖) atTop (𝓝 0) := by
  have hp : ‖(p : z'.G.CC)‖ < 1 := by
    rw [← map_natCast z'.G.io, z'.G.io_norm, ← map_natCast (algebraMap ℚ_[p] ℂ_[p]), norm_algebraMap']
    exact Padic.norm_p_lt_one
  have h1 := ((tendsto_pow_atTop_nhds_zero_of_norm_lt_one hp).mul_const
    (∑ l, if l ∈ Set.range s.ι then 0 else z'.G.θ l * z'.G.io (a l))).norm
  rw [zero_mul, norm_zero] at h1
  refine h1.congr fun N => congrArg norm ?_
  rw [map_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  by_cases hl : l ∈ Set.range s.ι
  · rw [if_pos hl, if_pos hl]
    obtain ⟨j, rfl⟩ := hl
    rw [s.ι.injective.extend_apply, map_mul, s.φ_θ, s.mapCompEmbedding, map_one, mul_one, sub_self, mul_zero]
  · rw [if_neg hl, if_neg hl, Function.extend_apply' _ _ _ hl, Pi.zero_apply, zero_mul, map_zero, map_pow,
      map_natCast]
    ring

open Classical in
theorem finrank_cusp_sections_eq_card_eqv {Y : Up.L0.Ctx p} {N : Up.L0.Mod Y} {n : ℕ} {y : Fin n → N.V} (hC : CuspsOf Y.x N.V y) {CC : Type}
    [NontriviallyNormedField CC] [IsUltrametricDist CC] [CompleteSpace CC] [CharZero CC] [IsAlgClosed CC]
    {io : ℂ_[p] →+* CC} {b : N.B → CC} (hio : ∀ c, ‖io c‖ = ‖c‖) (hL : Lin io b) {x : Fin n → CC}
    (H0 : ClosedSurfaceGroupGalois.CuspSections.independentEigensectionFamily b (N.T.map (onS io b)) (fun r => N.ab (N.b r)) x fun f r => onZ io b (N.D (y f) r))
    {F : Subfield CC} {T : Matrix (Fin N.R) (Fin N.R) (PowerSeries CC)}
    (G : Grd F b (N.T.map (onS io b)) (fun r => es (b (N.ab (N.b r))) - 1) (Submodule.span (PowerSeries CC)
      ((fun (v : Y.F) (r : Fin N.R) => onZ io b (N.D v r)) '' (Up.L0.Rad Y.x : Set Y.F))) T) (κ : CC) :
    finrank CC ↥(KK b T (fun r => N.ab (N.b r)) κ ⊓ (Submodule.span (PowerSeries CC)
      ((fun (v : Y.F) (r : Fin N.R) => onZ io b (N.D v r)) '' (Up.L0.Rad Y.x : Set Y.F))).restrictScalars CC) =
      (Finset.univ.filter fun f => Eqv b (x f) κ).card := by
  rw [span_onZ_D_rad_eq_span_range hC] at G ⊢
  have H := splitsAgreeingModSaturation_of H0 (fun i j => hol_onS_of_tate hio hL (tate_T_entry N i j)) G
  rw [H.fam.cu, H.fam.rank]

theorem cuspClassesNear_of_kernelClassesInvariant (hEx : Up.L0.MarkedGroupDataExist₂ p) (hGr : Up.L0.GradedOrGrowthStatement p) (hEg : UnconditionalSenOperator.SenEigenvalueOfCoboundaryTwist p) (hCu : CuspStatement p)
    (hIso : KernelClassesInvariant p) (hCL : ClassesOfPoint p) : cuspClassesNear p := by
  classical
  intro X M M' z z' s
  obtain ⟨g, n, α, β, y, hM, hC⟩ := (hCu X M').1
  obtain ⟨a, ha⟩ := exists_fam_cusp_vectors_on_line hEx hEg z'.up hM hC
  have h0 : ∀ κ, Module.finrank z.G.CC (z.CuspSections₂ κ) = (Finset.univ.filter fun f => Eqv (fun v => z.β (s.π v))
      (∑ l, Function.extend s.ι z.G.θ 0 l * z.G.io (a f l)) κ).card := fun κ => by
    rw [← (hIso X M M' z s.k s.π s.hV s.hπ κ _ _ rfl rfl).2]
    exact finrank_cusp_sections_eq_card_eqv hC z.G.io_norm (lin_beta_pi (freeModuleStep s))
      (ha z.G.CC z.G.io _ _ z.G.io_norm (character_proj_eq_sum_forms (freeModuleStep s)) (exists_beta_pi_ne_zero hEx (freeModuleStep s)))
      (graded_Tl_beta_pi hGr (freeModuleStep s)) κ
  refine ⟨n, _, up_Cl_of_finrank_Cu_eq_card hCL z _ _ (by rw [map_zero]; exact (eucl_exp z.up).cl.zero) h0, h0, fun μ hμ => ?_⟩
  filter_upwards [eventually_all.2 fun f => (tendsto_norm_sub_extend_sum_zero s (a f)).eventually (ge_mem_nhds hμ)] with N hN
  have h1 : ∀ κ, Module.finrank (s.pt N).G.CC ((s.pt N).CuspSections₂ κ) = (Finset.univ.filter fun f => Eqv (s.pt N).β
      (∑ l, z'.G.θ l * z'.G.io (if l ∈ Set.range s.ι then 1 else (p : ℂ_[p]) ^ N) * z'.G.io (a f l)) κ).card :=
    fun κ => by
      have H0 := ha z'.G.CC z'.G.io (fun l => z'.G.θ l * z'.G.io (if l ∈ Set.range s.ι then 1 else (p : ℂ_[p]) ^ N))
        (s.pt N).β z'.G.io_norm (fun v => Finset.sum_congr rfl fun l _ => ?_) (exists_beta_ne_zero hEx (s.pt N).up)
      · exact finrank_cusp_sections_eq_card_eqv hC z'.G.io_norm (eucl_lin (s.pt N).up) H0 (eucl_grd (s.pt N).up hGr) κ
      rw [mul_assoc, ← map_mul]
      exact congrArg (fun t => z'.G.θ l * z'.G.io t) (by
        rw [← form_smul_left_padicInt]
        by_cases hl : l ∈ Set.range s.ι <;> simp only [Pt.scale, Pt.up, hl, if_true, if_false])
  exact ⟨_, hN, up_Cl_of_finrank_Cu_eq_card hCL (s.pt N) _ _ (eucl_exp (s.pt N).up).cl.zero h1, h1⟩

variable (p)
theorem kernelClassesInvariant_of_eig0 (hEx : Up.L0.MarkedGroupDataExist₂ p) (hGr : Up.L0.GradedOrGrowthStatement p) (hU : Up.L0.ClassesOfPoint p) (hMk : Mark_Cut p)
    (hEg : UnconditionalSenOperator.SenEigenvalueOfCoboundaryTwist p) : KernelClassesInvariant p := by
  intro X M M' z k π hV hπ y K C hK hC
  subst hK hC
  exact finrank_K_inf_Cb_pi_eq hEx hGr hU hMk hEg z.up (isModPowerKernel_up₂ hV) (up_ab_eq_pi_up_ab hV hπ) y

end
end AbsoluteGrothendieck.ClosedSurfaceClasses.EigensectionInduction
