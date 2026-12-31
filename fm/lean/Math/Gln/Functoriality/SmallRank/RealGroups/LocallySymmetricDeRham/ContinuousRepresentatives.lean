import Gln.Functoriality.SmallRank.RealGroups.LocallySymmetricDeRham.Statements
import Gln.Functoriality.SmallRank.TraceFormula.UnitaryBaseChange.HarmonicModules
import Gln.Functoriality.SmallRank.TraceFormula.UnitaryBaseChange.KernelConvolution
import Gln.Functoriality.SmallRank.TraceFormula.GeometricComparison.Statement
section
open scoped Matrix Topology Classical ComplexConjugate InnerProductSpace
open MeasureTheory Filter
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocallySymmetricDeRham.ContinuousRepresentative
variable {G A ι κ Gf : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [LG G]
  [NormedRing A] [NormedAlgebra ℝ A] [FiniteDimensional ℝ A] [Fintype ι] [LinearOrder ι] [Fintype κ] [DecidableEq κ]
  [Group Gf] [TopologicalSpace Gf] [MeasurableSpace Gf] [LG Gf] (g : Glob G Gf)
abbrev ContinuousL2Functions := C2S g.Γ g.μ g.D g.𝒩
abbrev ContinuousToL2 : ContinuousL2Functions g →ₗ[ℂ] g.π.E := EisensteinContinuation.N.jH (cuspidalL2Space_closed_invariant g.hD)
theorem J_inj : Function.Injective (ContinuousToL2 g) := EisensteinContinuation.N.hilbertEmbedding_injective _ g.hD
theorem rho_J (h : g.H) (φ : ContinuousL2Functions g) : g.π.ρ h (ContinuousToL2 g φ) = ContinuousToL2 g (EisensteinContinuation.N.rtL (cuspidalL2Space_closed_invariant g.hD) h φ) := EisensteinContinuation.N.π0_j _ g.hD h φ
theorem rightTranslate_continuousL2_apply (h : g.H) (φ : ContinuousL2Functions g) (x) : (EisensteinContinuation.N.rtL (cuspidalL2Space_closed_invariant g.hD) h φ).1 x = φ.1 (x * h) := rfl
theorem op_pt {a : g.H → ℂ} (m : Measurable a) (ha : Integrable a g.μ) (f ψ : ContinuousL2Functions g)
    (e : ContinuousToL2 g ψ = Op g.π g.μ a (ContinuousToL2 g f)) : ∀ᵐ x ∂g.μ.restrict g.D, ψ.1 x = ∫ z, a z * f.1 (x * z) ∂g.μ := by
  have h1 := SimpleTraceFormulaKernel.op_ae g.hD g.vol m ha f
  have h2 := EisensteinContinuation.N.jH_ae_eq_restrict (cuspidalL2Space_closed_invariant g.hD) ψ
  have h3 := Ker.ae_int g.hD g.vol ha f
  filter_upwards [h1, h2, h3] with x a1 a2 a3
  rw [SimpleTraceFormulaKernel.integral_eq_setIntegral_kernel g.hD m f.2.1.measurable f.2.2.1 a3, ← a1, ← a2, e]
theorem conv_cont {a : g.H → ℂ} (ha : Integrable a g.μ) {f : g.H → ℂ} (cf : Continuous f) {C : ℝ} (hC : ∀ x, ‖f x‖ ≤ C) :
    Continuous fun x => ∫ z, a z * f (x * z) ∂g.μ :=
  continuous_of_dominated (bound := fun z => ‖a z‖ * C)
    (fun x => ha.aestronglyMeasurable.mul (cf.comp (continuous_const.mul continuous_id)).aestronglyMeasurable)
    (fun x => .of_forall fun z => by rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hC _) (norm_nonneg _))
    (ha.norm.mul_const C) (.of_forall fun z => continuous_const.mul (cf.comp (continuous_id.mul continuous_const)))
theorem eq_inv {f f' : g.H → ℂ} (c : Continuous f) (c' : Continuous f') (i : ∀ γ ∈ g.Γ, ∀ x, f (γ * x) = f x)
    (i' : ∀ γ ∈ g.Γ, ∀ x, f' (γ * x) = f' x) (h : f =ᵐ[g.μ.restrict g.D] f') : f = f' := SimpleTraceFormulaKernel.eq_of_ae g.hD c c' i i' h
theorem ae_zero_of_seq {F : ℕ → ContinuousL2Functions g} {L : g.H → ℂ} (h0 : Tendsto (fun n => ContinuousToL2 g (F n)) atTop (𝓝 0))
    (hp : ∀ x, Tendsto (fun n => (F n).1 x) atTop (𝓝 (L x))) : L =ᵐ[g.μ.restrict g.D] 0 := by
  have n0 : Tendsto (fun n => (eLpNorm (F n).1 2 (g.μ.restrict g.D)).toReal) atTop (𝓝 0) := by
    have := h0.norm
    simp only [norm_zero] at this
    refine this.congr fun n => EisensteinContinuation.N.norm_hilbertEmbedding _ _
  have fin : ∀ n, eLpNorm (F n).1 2 (g.μ.restrict g.D) ≠ ⊤ := fun n => _root_.MeasureTheory.MemLp.eLpNorm_ne_top (F n).2.2.2.1
  have e0 : Tendsto (fun n => eLpNorm (F n).1 2 (g.μ.restrict g.D)) atTop (𝓝 0) :=
    (ENNReal.tendsto_toReal_iff fin ENNReal.zero_ne_top).1 (by simpa using n0)
  have tm : TendstoInMeasure (g.μ.restrict g.D) (fun n => (F n).1) atTop (0 : g.H → ℂ) :=
    _root_.MeasureTheory.tendstoInMeasure_of_tendsto_eLpNorm (p := 2) two_ne_zero
      (by simpa using e0)
  obtain ⟨ns, mono, hns⟩ := tm.exists_seq_tendsto_ae
  filter_upwards [hns] with x hx
  exact tendsto_nhds_unique ((hp x).comp mono.tendsto_atTop) hx
variable (U : Subgroup Gf)
def fU : Gf → ℂ := ((g.μf.real U : ℂ))⁻¹ • doubleCosetIndicator₄ U 1
theorem fU_apply (x) : fU g U x = ((g.μf.real U : ℂ))⁻¹ * (U : Set Gf).indicator 1 x := by
  simp [fU, SmoothConvolutionOperator.doubleCosetFun_one_eq_indicator]
theorem lcc_fU_of_isOpen_of_isCompact (ho : IsOpen (U : Set Gf)) (hc : IsCompact (U : Set Gf)) : IsLocallyConstantCompactSupport₂ (fU g U) := by
  simpa [fU] using SmoothConvolutionOperator.IsLocallyConstantCompactSupport.lin (SmoothConvolutionOperator.doubleCoset_locConstCompact ho hc) SmoothConvolutionOperator.isLocallyConstantCompactSupport_zero ((g.μf.real U : ℂ))⁻¹
theorem integral_fU_eq_one (ho : IsOpen (U : Set Gf)) (hc : IsCompact (U : Set Gf)) : ∫ x, fU g U x ∂g.μf = 1 := by
  have := g.hf
  have e : (fun x => fU g U x) = (U : Set Gf).indicator fun _ => ((g.μf.real U : ℂ))⁻¹ := funext fun x => by
    by_cases h : x ∈ U <;> simp [fU_apply, h]
  rw [e, integral_indicator_const _ ho.measurableSet]
  simp [Complex.real_smul, SmoothConvolutionOperator.vol_ne (μ := g.μf) ho hc]
theorem fU_eq_zero_of_notMem {x} (h : x ∉ U) : fU g U x = 0 := by simp [fU_apply, h]
variable {U}
theorem Bf_fU_eq_self_of_mem (ho : IsOpen (U : Set Gf)) (hc : IsCompact (U : Set Gf)) {v} (hv : v ∈ HarmonicModuleAction.LevelFixedVectors₄ g U) : HarmonicModuleAction.SecondFactorIntegratedOperator g (fU g U) v = v := by
  have := g.hf
  have hi := HarmonicModuleAction.fint g (lcc_fU_of_isOpen_of_isCompact g U ho hc)
  rw [HarmonicModuleAction.secondFactorIntegratedOperator_apply hi]
  have : (fun y => fU g U y • g.π.ρ (g.j2 y) v) = fun y => fU g U y • v := funext fun y => by
    by_cases hy : y ∈ U
    · rw [hv y hy]
    · simp [fU_eq_zero_of_notMem g U hy]
  rw [this, integral_smul_const, integral_fU_eq_one g U ho hc, one_smul]
theorem op_ten_fU_eq_op_of_mem (ho : IsOpen (U : Set Gf)) (hc : IsCompact (U : Set Gf)) {a : G → ℂ} (ha : Integrable a g.μG) {v}
    (hv : v ∈ HarmonicModuleAction.LevelFixedVectors₄ g U) : Op g.π g.μ (g.tensorTestFunction₂ a (fU g U)) v = Op g.π1 g.μG a v := by
  rw [(HarmonicModuleAction.operator_tensor_factors g a _ ha (HarmonicModuleAction.fint g (lcc_fU_of_isOpen_of_isCompact g U ho hc))).2, ContinuousLinearMap.mul_apply]
  exact congrArg _ (Bf_fU_eq_self_of_mem g ho hc hv)
theorem integral_ten_fU_mul_eq_integral_of_invariant (ho : IsOpen (U : Set Gf)) (hc : IsCompact (U : Set Gf)) {a : G → ℂ} (ha : Integrable a g.μG)
    {ψ : g.H → ℂ} (cψ : Continuous ψ) {C : ℝ} (hC : ∀ x, ‖ψ x‖ ≤ C) (hU : ∀ u ∈ U, ∀ x, ψ (x * g.j2 u) = ψ x) (y) :
    ∫ x, g.tensorTestFunction₂ a (fU g U) x * ψ (y * x) ∂g.μ = ∫ z, a z * ψ (y * g.j1 z) ∂g.μG := by
  have := g.hG; have := g.hf
  let em : g.H ≃ᵐ G × Gf := g.e.toHomeomorph.toMeasurableEquiv
  have hm : g.μ.map em = g.μG.prod g.μf := g.prod
  have hf := HarmonicModuleAction.fint g (lcc_fU_of_isOpen_of_isCompact g U ho hc)
  let F : G × Gf → ℂ := fun p => a p.1 * fU g U p.2 * ψ (y * g.e.symm p)
  have e1 : ∫ x, g.tensorTestFunction₂ a (fU g U) x * ψ (y * x) ∂g.μ = ∫ p, F p ∂(g.μ.map em) := by
    rw [integral_map_equiv]
    refine integral_congr_ae (.of_forall fun x => ?_)
    simp only [F, Glob.tensorTestFunction₂]
    congr 3
    exact (g.e.symm_apply_apply x).symm
  have cF : Continuous fun p : G × Gf => ψ (y * g.e.symm p) := cψ.comp (continuous_const.mul g.e.symm.continuous)
  have iF : Integrable F (g.μG.prod g.μf) := ((ha.mul_prod hf).norm.mul_const C).mono'
    ((ha.mul_prod hf).aestronglyMeasurable.mul cF.aestronglyMeasurable) (.of_forall fun p => by
      simp only [F]; rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hC _) (norm_nonneg _))
  rw [e1, hm, integral_prod _ iF]
  refine integral_congr_ae (.of_forall fun z => ?_)
  have : ∀ u, F (z, u) = (a z * ψ (y * g.j1 z)) * fU g U u := fun u => by
    by_cases hu : u ∈ U
    · simp only [F]
      rw [HarmonicModuleAction.esymm_prod, ← mul_assoc, hU u hu]; ring
    · simp [F, fU_eq_zero_of_notMem g U hu]
  simp only [this]
  rw [integral_const_mul, integral_fU_eq_one g U ho hc, mul_one]
end LocallySymmetricDeRham.ContinuousRepresentative
end
end
section
open scoped Matrix Topology Classical ComplexConjugate InnerProductSpace
open MeasureTheory Filter
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocallySymmetricDeRham.ContinuousRepresentative
variable {G A ι κ Gf : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [LG G]
  [NormedRing A] [NormedAlgebra ℝ A] [FiniteDimensional ℝ A] [Fintype ι] [LinearOrder ι] [Fintype κ] [DecidableEq κ]
  [Group Gf] [TopologicalSpace Gf] [MeasurableSpace Gf] [LG Gf] (g : Glob G Gf) {S : Sym G A ι κ}
theorem apply_mul_eq_of_continuousToL2_fixed {h : g.H} {φ : ContinuousL2Functions g} (e : g.π.ρ h (ContinuousToL2 g φ) = ContinuousToL2 g φ) (x) : φ.1 (x * h) = φ.1 x := by
  rw [rho_J] at e
  exact congrFun (congrArg Subtype.val (J_inj g e)) x
theorem op_all {a : g.H → ℂ} (ca : Continuous a) (sa : HasCompactSupport a) (f ψ : ContinuousL2Functions g) {C : ℝ} (hC : ∀ x, ‖f.1 x‖ ≤ C)
    (e : ContinuousToL2 g ψ = Op g.π g.μ a (ContinuousToL2 g f)) (x) : ψ.1 x = ∫ z, a z * f.1 (x * z) ∂g.μ := by
  have ia : Integrable a g.μ := ca.integrable_of_hasCompactSupport sa
  refine congrFun (eq_inv g ψ.2.1 (conv_cont g ia f.2.1 hC) ψ.2.2.1 (fun γ hγ x => ?_) (op_pt g ca.measurable ia f ψ e)) x
  simp only [mul_assoc, f.2.2.1 γ hγ]
theorem continuous_and_hasCompactSupport_ten {a : G → ℂ} {f : Gf → ℂ} (ca : Continuous a) (sa : HasCompactSupport a) (hf : IsLocallyConstantCompactSupport₂ f) :
    Continuous (g.tensorTestFunction₂ a f) ∧ HasCompactSupport (g.tensorTestFunction₂ a f) := by
  refine ⟨(ca.comp (continuous_fst.comp g.e.continuous)).mul (hf.1.continuous.comp (continuous_snd.comp g.e.continuous)), ?_⟩
  refine HasCompactSupport.intro ((sa.isCompact.prod hf.2.isCompact).image g.e.symm.continuous) fun x hx => ?_
  by_contra h
  refine hx ⟨g.e x, ⟨subset_tsupport _ (left_ne_zero_of_mul h), subset_tsupport _ (right_ne_zero_of_mul h)⟩, g.e.symm_apply_apply x⟩
def kernelEntry (Φ : G → Matrix (Finset ι) (Finset ι) ℝ) (P Q : Finset ι) (z : G) : ℂ := (Φ z P Q : ℂ)
variable {Φ : G → Matrix (Finset ι) (Finset ι) ℝ} (hΦ : EulerPoincareKernel S g.μG Φ)
include hΦ
theorem continuous_kernel_entry (P Q) : Continuous (kernelEntry Φ P Q) := Complex.continuous_ofReal.comp (hΦ.cont P Q)
theorem hasCompactSupport_cP (P Q) : HasCompactSupport (kernelEntry Φ P Q) := (hΦ.cs P Q).comp_left (g := Complex.ofReal) rfl
theorem integrable_kernel_entry (P Q) : Integrable (kernelEntry Φ P Q) g.μG := by
  have := g.hG; exact (continuous_kernel_entry g hΦ P Q).integrable_of_hasCompactSupport (hasCompactSupport_cP g hΦ P Q)
theorem exists_contDiff_eventually_eq_cP (P Q x) : ∃ F : A → ℂ, ContDiff ℝ (⊤ : ℕ∞) F ∧ ∀ᶠ y in 𝓝 x, kernelEntry Φ P Q y = F (S.r y) := by
  obtain ⟨F, a, b⟩ := hΦ.sm P Q x
  exact ⟨fun y => (F y : ℂ), Complex.ofRealCLM.contDiff.comp a, b.mono fun y e => by simp only [kernelEntry, e]⟩
variable {U : Subgroup Gf} (ho : IsOpen (U : Set Gf)) (hc : IsCompact (U : Set Gf))
include ho hc
theorem rep_ex (hSmt : g.SmoothedCuspFormsBounded₃ S) {c : Finset ι → g.π.E} (hfix : ∀ P, c P ∈ HarmonicModuleAction.LevelFixedVectors₄ g U)
    (hT : ∀ P, c P = ∑ Q, Op g.π1 g.μG (kernelEntry Φ P Q) (c Q)) :
    ∃ ψ : Finset ι → ContinuousL2Functions g, (∀ P, ContinuousToL2 g (ψ P) = c P) ∧ (∃ C, ∀ P x, ‖(ψ P).1 x‖ ≤ C) ∧
      ∀ P x, (ψ P).1 x = ∑ Q, ∫ z, g.tensorTestFunction₂ (kernelEntry Φ P Q) (fU g U) z * (ψ Q).1 (x * z) ∂g.μ := by
  obtain ⟨-, hcv, -, -, hcc, -, -⟩ := SimpleTraceFormula.adm g.H g.Γ g.μ g.D g.𝒩 g.hD g.vol g.disc
  have lc := lcc_fU_of_isOpen_of_isCompact g U ho hc
  set a : Finset ι → Finset ι → g.H → ℂ := fun P Q => g.tensorTestFunction₂ (kernelEntry Φ P Q) (fU g U) with ha
  have tc := fun P Q => continuous_and_hasCompactSupport_ten g (continuous_kernel_entry g hΦ P Q) (hasCompactSupport_cP g hΦ P Q) lc
  have ia : ∀ P Q, Integrable (a P Q) g.μ := fun P Q => (tc P Q).1.integrable_of_hasCompactSupport (tc P Q).2
  have smo : ∀ P Q R, IsSmoothingFunction g.𝒩 g.hD (cv g.μ (a P Q) (a Q R)) := fun P Q R =>
    hcc _ _ (tc P Q).1 (tc P Q).2 (tc Q R).1 (tc Q R).2 fun f hf =>
      hSmt _ _ (hasCompactSupport_cP g hΦ P Q) (exists_contDiff_eventually_eq_cP g hΦ P Q) lc f hf
  have t1 : ∀ P, c P = ∑ Q, Op g.π g.μ (a P Q) (c Q) := fun P => by
    rw [hT P]
    exact Finset.sum_congr rfl fun Q _ => (op_ten_fU_eq_op_of_mem g ho hc (integrable_kernel_entry g hΦ P Q) (hfix Q)).symm
  have t2 : ∀ P Q, Op g.π g.μ (a P Q) (c Q) = ∑ R, Op g.π g.μ (cv g.μ (a P Q) (a Q R)) (c R) := fun P Q => by
    conv_lhs => rw [t1 Q]
    rw [map_sum]
    refine Finset.sum_congr rfl fun R _ => ?_
    rw [((hcv _ _ (ia P Q) (ia Q R)).2.2 g.π).1]; rfl
  choose f hf C hC using fun (P Q R : Finset ι) => (smo P Q R).2 (c R)
  let ψ' : Finset ι → Finset ι → ContinuousL2Functions g := fun P Q => ∑ R, f P Q R
  have j' : ∀ P Q, ContinuousToL2 g (ψ' P Q) = Op g.π g.μ (a P Q) (c Q) := fun P Q => by
    rw [map_sum, t2]; exact Finset.sum_congr rfl fun R _ => hf P Q R
  let ψ : Finset ι → ContinuousL2Functions g := fun P => ∑ Q, ψ' P Q
  have j : ∀ P, ContinuousToL2 g (ψ P) = c P := fun P => by
    rw [map_sum, t1 P]; exact Finset.sum_congr rfl fun Q _ => j' P Q
  have v : ∀ P x, (ψ P).1 x = ∑ Q, ∑ R, (f P Q R).1 x := fun P x => by
    simp [ψ, ψ', Submodule.coe_sum, Finset.sum_apply]
  have b : ∃ B, ∀ P x, ‖(ψ P).1 x‖ ≤ B := ⟨∑ P, ∑ Q, ∑ R, ‖C P Q R‖, fun P x => by
    rw [v]
    refine (norm_sum_le _ _).trans ?_
    refine le_trans (Finset.sum_le_sum fun Q _ => (norm_sum_le _ _).trans
      (Finset.sum_le_sum fun R _ => (hC P Q R x).trans (le_abs_self _))) ?_
    exact Finset.single_le_sum (f := fun P => ∑ Q, ∑ R, ‖C P Q R‖) (fun P _ => by positivity) (Finset.mem_univ P)⟩
  refine ⟨ψ, j, b, fun P x => ?_⟩
  obtain ⟨B, hB⟩ := b
  have : (ψ P).1 x = ∑ Q, (ψ' P Q).1 x := by simp [ψ, Submodule.coe_sum, Finset.sum_apply]
  rw [this]
  refine Finset.sum_congr rfl fun Q _ => ?_
  exact op_all g (tc P Q).1 (tc P Q).2 (ψ Q) (ψ' P Q) (hB Q) (by rw [j', j]) x
theorem ptG {ψ : Finset ι → ContinuousL2Functions g} {C : ℝ} (hC : ∀ P x, ‖(ψ P).1 x‖ ≤ C) (hfix : ∀ P, ContinuousToL2 g (ψ P) ∈ HarmonicModuleAction.LevelFixedVectors₄ g U)
    (P Q x) : ∫ z, g.tensorTestFunction₂ (kernelEntry Φ P Q) (fU g U) z * (ψ Q).1 (x * z) ∂g.μ = ∫ z, kernelEntry Φ P Q z * (ψ Q).1 (x * g.j1 z) ∂g.μG :=
  integral_ten_fU_mul_eq_integral_of_invariant g ho hc (integrable_kernel_entry g hΦ P Q) (ψ Q).2.1 (hC Q) (fun u hu y => apply_mul_eq_of_continuousToL2_fixed g (hfix Q u hu) y) x
end LocallySymmetricDeRham.ContinuousRepresentative
end
end
section
open scoped Matrix Topology Classical ComplexConjugate InnerProductSpace
open MeasureTheory Filter
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocallySymmetricDeRham.ContinuousRepresentative
variable {G A ι κ Gf : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [LG G]
  [NormedRing A] [NormedAlgebra ℝ A] [FiniteDimensional ℝ A] [Fintype ι] [LinearOrder ι] [Fintype κ] [DecidableEq κ]
  [Group Gf] [TopologicalSpace Gf] [MeasurableSpace Gf] [LG Gf] (g : Glob G Gf) {S : Sym G A ι κ}
theorem Op_ap {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [MeasurableSpace H] [BorelSpace H]
    [SecondCountableTopology H] (π : UnitaryContinuousRep H) {μ : Measure H}
    {φ : H → ℂ} (h : Integrable φ μ) (v : π.E) : Op π μ φ v = ∫ x, φ x • π.ρ x v ∂μ := by
  rw [SimpleTraceFormula.Op, dif_pos h]; rfl
def rL : G →* g.π.E →L[ℂ] g.π.E where
  toFun x := g.π1.L x
  map_one' := ContinuousLinearMap.ext fun v => g.π1.one v
  map_mul' x y := ContinuousLinearMap.ext fun v => g.π1.mul x y v
theorem rep_isometric : IntertwinerWhittakerLemmas.Iso (rL g) := ⟨fun x v => (g.π1.ρ x).norm_map v, fun v => g.π1.cont v⟩
theorem op_test_d {a : A → ℂ} (ha : S.Test a) (Z : S.g) (v : g.π.E) :
    HasDerivAt (fun t => g.π1.ρ (S.ex Z t) (Op g.π1 g.μG (fun x => a (S.r x)) v))
      (Op g.π1 g.μG (fun x => S.dv (-Z) 0 a (S.r x)) v) 0 := by
  have := g.hG
  have ia : ∀ {b : A → ℂ}, S.Test b → Integrable (fun x => b (S.r x)) g.μG := fun hb =>
    hb.cont.integrable_of_hasCompactSupport hb.2
  have d := IntertwinerWhittakerLemmas.der_int g.μG (ρ := rL g) (rep_isometric g) ha (-Z) 0 v 0
  have e1 : (fun t => g.π1.ρ (S.ex Z t) (Op g.π1 g.μG (fun x => a (S.r x)) v)) =
      fun t => ∫ x, a (S.r (S.ex (-Z) t * x * S.ex 0 t)) • (rL g) x v ∂g.μG := funext fun t => by
    have := congrArg (fun T : g.π.E →L[ℂ] g.π.E => T v) (HarmonicModuleAction.op_trans g (ia ha) (S.ex Z t))
    simp only at this
    refine (Eq.trans (b := Op g.π1 g.μG (fun x => a (S.r ((S.ex Z t)⁻¹ * x))) v) this.symm ?_)
    rw [Op_ap _ ((ia ha).comp_mul_left _)]
    simp only [S.toLG.ex_neg, S.toLG.ex_z, mul_one]
    rfl
  rw [e1]
  refine d.congr_deriv ?_
  rw [Op_ap _ (ia (ha.dv _ _))]
  simp only [S.toLG.ex_zero, S.toLG.ex_z, one_mul, mul_one]
  rfl
def tn (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
theorem slope_seq {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℝ → E} {f' : E} (h : HasDerivAt f f' 0) :
    Tendsto (fun n => (tn n)⁻¹ • (f (tn n) - f 0)) atTop (𝓝 f') := by
  have h1 := hasDerivAt_iff_tendsto_slope.1 h
  have s : Tendsto tn atTop (𝓝[≠] 0) := tendsto_nhdsWithin_iff.2
    ⟨tendsto_one_div_add_atTop_nhds_zero_nat, .of_forall fun n => by
      simp only [tn, Set.mem_compl_iff, Set.mem_singleton_iff]; positivity⟩
  simpa [slope, Function.comp_def] using h1.comp s
theorem der_pt {φ θ : ContinuousL2Functions g} {Z : S.g} (hd : HasDerivAt (fun t => g.π1.ρ (S.ex Z t) (ContinuousToL2 g φ)) (ContinuousToL2 g θ) 0) {d : g.H → ℂ}
    (hp : ∀ x, HasDerivAt (fun t => φ.1 (x * g.j1 (S.ex Z t))) (d x) 0) :
    (fun x => d x - θ.1 x) =ᵐ[g.μ.restrict g.D] 0 := by
  let F : ℕ → ContinuousL2Functions g := fun n => (((tn n)⁻¹ : ℝ) : ℂ) • (EisensteinContinuation.N.rtL (cuspidalL2Space_closed_invariant g.hD) (g.j1 (S.ex Z (tn n))) φ - φ) - θ
  refine ae_zero_of_seq g (F := F) ?_ fun x => ?_
  · have := (slope_seq hd).sub_const (ContinuousToL2 g θ)
    rw [sub_self] at this
    refine this.congr fun n => ?_
    simp only [S.toLG.ex_zero, g.π1.one, F, map_sub, map_smul, Complex.coe_smul]
    rw [← rho_J g]
    rfl
  · have := (slope_seq (hp x)).sub_const (θ.1 x)
    refine this.congr fun n => ?_
    simp only [S.toLG.ex_zero, map_one, mul_one, F, Complex.coe_smul]
    rfl
theorem cont_U {U : Subgroup Gf} (ho : IsOpen (U : Set Gf)) {f : G × Gf → ℂ} (c : ∀ y, Continuous fun x => f (x, y))
    (i : ∀ x y, ∀ u ∈ U, f (x, y * u) = f (x, y)) : Continuous f := continuous_iff_continuousAt.2 fun p => by
  have n : (fun q : G × Gf => q.2) ⁻¹' ((fun y => p.2⁻¹ * y) ⁻¹' (U : Set Gf)) ∈ 𝓝 p :=
    ((ho.preimage (continuous_const.mul continuous_id)).preimage continuous_snd).mem_nhds (by simpa using U.one_mem)
  refine ContinuousAt.congr (f := fun q => f (q.1, p.2)) ((c p.2).comp continuous_fst).continuousAt (mem_of_superset n fun q hq => ?_)
  have := i q.1 p.2 _ hq
  simpa using this.symm
variable {Φ : G → Matrix (Finset ι) (Finset ι) ℝ} (hΦ : EulerPoincareKernel S g.μG Φ)
include hΦ
variable {U : Subgroup Gf} (ho : IsOpen (U : Set Gf)) (hc : IsCompact (U : Set Gf))
include ho hc
theorem rep_test (hSmt : g.SmoothedCuspFormsBounded₃ S) {c : Finset ι → g.π.E} (hfix : ∀ P, c P ∈ HarmonicModuleAction.LevelFixedVectors₄ g U)
    (hT : ∀ P, c P = ∑ Q, Op g.π1 g.μG (kernelEntry Φ P Q) (c Q)) {b : A → ℂ} (hb : S.Test b) (Q) :
    ∃ φ : ContinuousL2Functions g, ContinuousToL2 g φ = Op g.π1 g.μG (fun x => b (S.r x)) (c Q) ∧ ∃ C, ∀ x, ‖φ.1 x‖ ≤ C := by
  have := g.hG
  obtain ⟨-, hcv, -, -, hcc, -, -⟩ := SimpleTraceFormula.adm g.H g.Γ g.μ g.D g.𝒩 g.hD g.vol g.disc
  have lc := lcc_fU_of_isOpen_of_isCompact g U ho hc
  have ib : Integrable (fun x => b (S.r x)) g.μG := hb.cont.integrable_of_hasCompactSupport hb.2
  have tb := continuous_and_hasCompactSupport_ten g hb.cont hb.2 lc
  have tc := fun P Q => continuous_and_hasCompactSupport_ten g (continuous_kernel_entry g hΦ P Q) (hasCompactSupport_cP g hΦ P Q) lc
  have ia : ∀ P Q, Integrable (g.tensorTestFunction₂ (kernelEntry Φ P Q) (fU g U)) g.μ := fun P Q => (tc P Q).1.integrable_of_hasCompactSupport (tc P Q).2
  have iab : Integrable (g.tensorTestFunction₂ (fun x => b (S.r x)) (fU g U)) g.μ := tb.1.integrable_of_hasCompactSupport tb.2
  have smo : ∀ R, IsSmoothingFunction g.𝒩 g.hD (cv g.μ (g.tensorTestFunction₂ (fun x => b (S.r x)) (fU g U)) (g.tensorTestFunction₂ (kernelEntry Φ Q R) (fU g U))) := fun R =>
    hcc _ _ tb.1 tb.2 (tc Q R).1 (tc Q R).2 fun f hf =>
      hSmt _ _ hb.2 (fun x => ⟨b, hb.1, .of_forall fun _ => rfl⟩) lc f hf
  choose f hf C hC using fun R => (smo R).2 (c R)
  refine ⟨∑ R, f R, ?_, ∑ R, ‖C R‖, fun x => ?_⟩
  · rw [map_sum, ← op_ten_fU_eq_op_of_mem g ho hc ib (hfix Q)]
    conv_rhs => rw [hT Q, map_sum]
    refine Finset.sum_congr rfl fun R _ => ?_
    rw [hf R, ((hcv _ _ iab (ia Q R)).2.2 g.π).1, ← op_ten_fU_eq_op_of_mem g ho hc (integrable_kernel_entry g hΦ Q R) (hfix R)]; rfl
  · have : (∑ R, f R).1 x = ∑ R, (f R).1 x := by simp [Finset.sum_apply]
    rw [this]
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun R _ => (hC R x).trans (le_abs_self _))
theorem rep_der (hSmt : g.SmoothedCuspFormsBounded₃ S) {c : Finset ι → g.π.E} (hfix : ∀ P, c P ∈ HarmonicModuleAction.LevelFixedVectors₄ g U)
    (hT : ∀ P, c P = ∑ Q, Op g.π1 g.μG (kernelEntry Φ P Q) (c Q)) (Z : S.g) :
    ∃ θ : Finset ι → ContinuousL2Functions g, (∀ P, HasDerivAt (fun t => g.π1.ρ (S.ex Z t) (c P)) (ContinuousToL2 g (θ P)) 0) ∧ ∃ C, ∀ P x, ‖(θ P).1 x‖ ≤ C := by
  have hLS : ∀ P Q, SmoothVectorEstimates.IsLocallySmooth S.toLG (kernelEntry Φ P Q) := fun P Q x => exists_contDiff_eventually_eq_cP g hΦ P Q x
  choose a ha ea using fun P Q => SmoothVectorEstimates.IsLocallySmooth.test (hLS P Q) (hasCompactSupport_cP g hΦ P Q)
  have key : ∀ P Q, ∃ φ : ContinuousL2Functions g, ContinuousToL2 g φ = Op g.π1 g.μG (fun x => S.dv (-Z) 0 (a P Q) (S.r x)) (c Q) ∧ ∃ C, ∀ x, ‖φ.1 x‖ ≤ C :=
    fun P Q => rep_test g hΦ ho hc hSmt hfix hT ((ha P Q).dv _ _) Q
  choose f hf C hC using key
  refine ⟨fun P => ∑ Q, f P Q, fun P => ?_, ∑ P, ∑ Q, ‖C P Q‖, fun P x => ?_⟩
  · have e : (fun t => g.π1.ρ (S.ex Z t) (c P)) = fun t => ∑ Q, g.π1.ρ (S.ex Z t) (Op g.π1 g.μG (kernelEntry Φ P Q) (c Q)) :=
      funext fun t => by conv_lhs => rw [hT P, map_sum]
    rw [e, map_sum]
    refine (HasDerivAt.fun_sum fun Q _ => ?_)
    rw [hf, ea P Q]
    exact op_test_d g (ha P Q) Z (c Q)
  · have : (∑ Q, f P Q).1 x = ∑ Q, (f P Q).1 x := by simp [Finset.sum_apply]
    rw [this]
    refine (norm_sum_le _ _).trans (le_trans (Finset.sum_le_sum fun Q _ => (hC P Q x).trans (le_abs_self _)) ?_)
    exact Finset.single_le_sum (f := fun P => ∑ Q, ‖C P Q‖) (fun P _ => by positivity) (Finset.mem_univ P)
end LocallySymmetricDeRham.ContinuousRepresentative
end
end
section
open scoped Matrix Topology Classical ComplexConjugate InnerProductSpace Kronecker
open MeasureTheory Filter
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange UnitaryBaseChange.SmoothVectorEstimates
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
noncomputable section
namespace LocallySymmetricDeRham.ContinuousRepresentative
variable {G A ι κ Gf : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [LG G]
  [NormedRing A] [NormedAlgebra ℝ A] [FiniteDimensional ℝ A] [Fintype ι] [LinearOrder ι] [Fintype κ] [DecidableEq κ]
  [Group Gf] [TopologicalSpace Gf] [MeasurableSpace Gf] [LG Gf] (g : Glob G Gf) {S : Sym G A ι κ}
  {δ : Type} [Fintype δ] [DecidableEq δ] (w : S.CoefficientSystem δ)
section one
variable {w} (hW : ∀ x, w.W x = 1)
include hW
theorem dW0 (Z : S.g) : w.dW Z = 0 := Matrix.ext fun a b => by
  have := w.hasDerivAtCoefficient Z a b
  simp only [hW] at this
  exact this.unique (hasDerivAt_const _ _)
theorem casimir_eq_zero [Nonempty δ] : w.cas = 0 := by
  have := w.casimirEq
  simp only [dW0 hW, mul_zero, Finset.sum_const_zero, sub_zero] at this
  have h1 := congrFun (congrFun this (Classical.arbitrary δ)) (Classical.arbitrary δ)
  simpa using h1.symm
end one
section gen
variable {π : UnitaryContinuousRep G} (μ : Measure G) [μ.IsHaarMeasure] [μ.IsMulRightInvariant]
include μ
theorem z0 (hc : S.CasimirActsByScalar π w.cas) {x} (hx : x ∈ SmoothVectorEstimates.SmoothInvariantCochains π w) : dd π w x = 0 ∧ ds π w x = 0 := by
  have en : ∑ p, ‖ds π w x p‖ ^ 2 + ∑ p, ‖dd π w x p‖ ^ 2 = (w.cas - w.cas) * ∑ p, ‖x p‖ ^ 2 := by
    have := congrArg (ip x) (kuga w hc hx)
    rw [map_add, ip_dd_eq_ip_ds, ip_conj_symm₂ (ds π w (dd π w x)) x, ← ip_dd_eq_ip_ds w (dd π w x), ← ip_conj_symm₂] at this
    simp only [map_smul, ip_self_eq_sum_norm_sq, smul_eq_mul] at this
    exact_mod_cast this
  rw [sub_self, zero_mul, add_eq_zero_iff_of_nonneg (by positivity) (by positivity)] at en
  exact ⟨eq_zero_of_ip_self_eq_zero (by rw [ip_self_eq_sum_norm_sq, en.2]; rfl), eq_zero_of_ip_self_eq_zero (by rw [ip_self_eq_sum_norm_sq, en.1]; rfl)⟩
theorem TT_id {Φ : G → Matrix (Finset ι) (Finset ι) ℝ} (hΦ : EulerPoincareKernel S μ Φ) (V3 : ∀ b : G → Matrix (Finset ι) (Finset ι) ℂ,
    (∀ P Q x, ∃ F : A → ℂ, ContDiff ℝ (⊤ : ℕ∞) F ∧ ∀ᶠ y in 𝓝 x, b y P Q = F (S.r y)) →
    (∀ k ∈ S.K, ∀ x, b (k * x) = b x * (Lam (S.adp k⁻¹)).map Complex.ofReal ∧ b (x * k) = (Lam (S.adp k⁻¹)).map Complex.ofReal * b x) →
    (∀ x, ∑ i, eps ℂ i * (Matrix.of fun P Q => deriv (fun t => b (x * S.ex (S.Y i) t) P Q) 0) = 0) →
    (∀ x, ∑ i, (Matrix.of fun P Q => deriv (fun t => b (S.ex (S.Y i) t * x) P Q) 0) * eps ℂ i = 0) →
    ∫ x, ((Φ x).map Complex.ofReal * b x).trace ∂μ = (b 1).trace) (hc : S.CasimirActsByScalar π w.cas)
    [hF : FiniteDimensional ℂ (w.RelativeLieCochains π)] {X} (hX : X ∈ w.RelativeLieCochains π) : TT π w hΦ X = X := by
  have : FiniteDimensional ℂ ((SmoothVectorEstimates.SmoothInvariantCochains π w).map val) := Submodule.finiteDimensional_of_le (Submodule.map_comap_le _ _)
  have lift : ∀ X ∈ w.RelativeLieCochains π, ∃ x ∈ SmoothVectorEstimates.SmoothInvariantCochains π w, val x = X := fun X hX => by rwa [← Co_eq w μ] at hX
  obtain ⟨x, hx, rfl⟩ := lift X hX
  obtain ⟨x', hx', ex'⟩ := lift _ (TT_mem w hΦ (val x))
  rw [← ex']
  refine (congrArg val (eq_of_ip_sub_eq ?_)).symm
  rw [ip_conj_symm₂ (x - x') x, ip_conj_symm₂ (x - x') x', ← integral_ta_eq_ip w V3 hx (sub_mem hx hx') (z0 w μ hc hx).1
      (z0 w μ hc (sub_mem hx hx')).2, ← ip_TT_eq_integral_ta w hΦ, ← ex']
  rfl
end gen
section coord
variable {π : UnitaryContinuousRep G} {w} [Unique δ] (hW : ∀ x, w.W x = 1)
include hW
theorem dd_apply_eq_sum (x : Finset ι × δ → SmoothVectorEstimates.SmoothVectors₄ S π) (P) : (dd π w x (P, default)).1 =
    ∑ j, ∑ Q, eps ℂ j P Q • S.DL π (S.Y j) (x (Q, default)).1 := by
  simp only [dd, aa, dW0 hW, map_zero, add_zero, LinearMap.sum_apply, Finset.sum_apply, Module.End.mul_apply, leftKroneckerOperator_eq, matrixTensorOperator_apply,
    PP_apply₂, Module.End.one_apply, Matrix.kroneckerMap_apply, Fintype.sum_prod_type, Fintype.sum_unique, Matrix.one_apply_eq,
    mul_one, Submodule.coe_sum, Submodule.coe_smul, D_coe]
theorem ds_apply_eq_neg_sum (x : Finset ι × δ → SmoothVectorEstimates.SmoothVectors₄ S π) (P) : (ds π w x (P, default)).1 =
    -∑ j, ∑ Q, (eps ℂ j)ᵀ P Q • S.DL π (S.Y j) (x (Q, default)).1 := by
  simp only [ds, bb, dW0 hW, map_zero, zero_sub, LinearMap.sum_apply, Finset.sum_apply, Module.End.mul_apply, leftKroneckerOperator_eq, matrixTensorOperator_apply,
    LinearMap.neg_apply, map_neg, Pi.neg_apply, PP_apply₂, Module.End.one_apply, Matrix.kroneckerMap_apply, Fintype.sum_prod_type,
    Fintype.sum_unique, Matrix.one_apply_eq, mul_one, Submodule.coe_sum, Submodule.coe_smul, D_coe, smul_neg,
    Finset.sum_neg_distrib, Submodule.coe_neg, NegMemClass.coe_neg]
end coord
section harm
variable {w} [Unique δ]
theorem op_eq {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [MeasurableSpace H] [BorelSpace H]
    [SecondCountableTopology H] (π : UnitaryContinuousRep H) {μ : Measure H} {φ : H → ℂ} (h : Integrable φ μ) (v : π.E) :
    π.op μ h v = Op π μ φ v := by rw [SimpleTraceFormula.Op, dif_pos h]
theorem harmonic_eq_sum_kernel_operator (hEx : EulerPoincareExists) (hSp : EulerPoincareCasimirEigenvalue) (hId : EulerPoincareHomotopicToIdentity) (hW : ∀ x, w.W x = 1) :
    ∃ V, IsOpen V ∧ (S.K : Set G) ⊆ V ∧ ∀ Φ, EulerPoincareKernel S g.μG Φ → (∀ x ∉ V, Φ x = 0) → ∀ (U : Subgroup Gf), IsOpen (U : Set Gf) →
      ∀ c ∈ w.RelativeLieCochains g.π1, (∀ p, c p ∈ HarmonicModuleAction.FixedWeakEigenspace g w U) → ∀ P, c (P, default) = ∑ Q, Op g.π1 g.μG (kernelEntry Φ P Q) (c (Q, default)) := by
  have := g.hG
  obtain ⟨V, V1, V2, V3⟩ := hId G A ι κ S g.μG inferInstance inferInstance
  refine ⟨V, V1, V2, fun Φ hΦ hV U hUo c hc hv P => ?_⟩
  obtain ⟨fd, -, -⟩ := HarmonicModuleAction.spec g w hEx hSp hId U hUo
  have cs := HarmonicModuleAction.casSc g w (HarmonicModuleAction.CI_WU g w U) inf_le_left
  have hX := HarmonicModuleAction.lift_mem g w (HarmonicModuleAction.CI_WU g w U) hc hv
  have e := congrArg Subtype.val (congrFun (TT_id w g.μG hΦ (V3 Φ hΦ hV) cs hX) (P, default))
  refine e.symm.trans ?_
  simp only [TT, LinearMap.pi_apply, LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.proj_apply, Submodule.coe_sum,
    ContinuousLinearMap.coe_coe, HarmonicModuleAction.opW, Fintype.sum_prod_type, Fintype.sum_unique]
  refine Finset.sum_congr rfl fun Q _ => ?_
  rw [HarmonicModuleAction.opW g (HarmonicModuleAction.CI_WU g w U), op_eq]
  have : (fun z => ((Φ z).map Complex.ofReal ⊗ₖ w.W z) (P, default) (Q, default)) = kernelEntry Φ P Q := funext fun z => by
    simp [hW, kernelEntry]
  rw [this]
theorem harmonic_closed_and_coclosed (hEx : EulerPoincareExists) (hSp : EulerPoincareCasimirEigenvalue) (hId : EulerPoincareHomotopicToIdentity) (hW : ∀ x, w.W x = 1) {U : Subgroup Gf} (hUo : IsOpen (U : Set Gf))
    {c} (hc : c ∈ w.RelativeLieCochains g.π1) (hv : ∀ p, c p ∈ HarmonicModuleAction.FixedWeakEigenspace g w U) (P) :
    ∑ j, ∑ Q, eps ℂ j P Q • S.DL g.π1 (S.Y j) (c (Q, default)) = 0 ∧
    ∑ j, ∑ Q, (eps ℂ j)ᵀ P Q • S.DL g.π1 (S.Y j) (c (Q, default)) = 0 := by
  have := g.hG
  obtain ⟨fd, sm, -⟩ := HarmonicModuleAction.spec g w hEx hSp hId U hUo
  have cs := HarmonicModuleAction.casSc g w (HarmonicModuleAction.CI_WU g w U) inf_le_left
  have hX := HarmonicModuleAction.lift_mem g w (HarmonicModuleAction.CI_WU g w U) hc hv
  let x : Finset ι × δ → SmoothVectorEstimates.SmoothVectors₄ S (g.π1.sub (HarmonicModuleAction.CI_WU g w U)) := fun p => ⟨⟨c p, hv p⟩, sm _ hX p⟩
  have hx : x ∈ SmoothVectorEstimates.SmoothInvariantCochains (g.π1.sub (HarmonicModuleAction.CI_WU g w U)) w := hX
  obtain ⟨d0, s0⟩ := z0 w g.μG cs hx
  have tr : ∀ (B : Matrix (Finset ι) (Finset ι) ℂ) j Q, (B P Q • S.DL (g.π1.sub (HarmonicModuleAction.CI_WU g w U)) (S.Y j) (x (Q, default)).1 : HarmonicModuleAction.FixedWeakEigenspace g w U).1 =
      B P Q • S.DL g.π1 (S.Y j) (c (Q, default)) := fun B j Q => by
    rw [Submodule.coe_smul, HarmonicModuleAction.coe_DL_pi1_subrep g _ _ (x (Q, default)).2]
  constructor
  · have := congrArg Subtype.val (dd_apply_eq_sum hW x P)
    rw [d0] at this
    simp only [Pi.zero_apply, ZeroMemClass.coe_zero, Submodule.coe_sum, tr] at this
    exact this.symm
  · have := congrArg Subtype.val (ds_apply_eq_neg_sum hW x P)
    rw [s0] at this
    simp only [Pi.zero_apply, ZeroMemClass.coe_zero, Submodule.coe_sum, tr, NegMemClass.coe_neg] at this
    exact neg_eq_zero.1 this.symm
end harm
end LocallySymmetricDeRham.ContinuousRepresentative
end
end
section
open scoped Matrix Topology Classical ComplexConjugate InnerProductSpace
open MeasureTheory Filter
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
noncomputable section
namespace LocallySymmetricDeRham.ContinuousRepresentative
variable {G A ι κ Gf : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [LG G]
  [NormedRing A] [NormedAlgebra ℝ A] [FiniteDimensional ℝ A] [Fintype ι] [LinearOrder ι] [Fintype κ] [DecidableEq κ]
  [Group Gf] [TopologicalSpace Gf] [MeasurableSpace Gf] [LG Gf] (g : Glob G Gf) {S : Sym G A ι κ}
def fm (ψ : Finset ι → ContinuousL2Functions g) : Frm G Gf ι := fun x P => (ψ P).1 (g.e.symm x)
theorem e_symm_mul_fst (x : G × Gf) (z : G) : g.e.symm (x.1 * z, x.2) = g.e.symm x * g.j1 z :=
  g.e.injective (by simp [map_mul, HarmonicModuleAction.e_j1, Prod.ext_iff])
theorem e_symm_mul_snd (x : G × Gf) (u : Gf) : g.e.symm (x.1, x.2 * u) = g.e.symm x * g.j2 u :=
  g.e.injective (by simp [map_mul, HarmonicModuleAction.e_j2, Prod.ext_iff])
theorem continuous_formOfFunctions_slice (ψ : Finset ι → ContinuousL2Functions g) (y) : Continuous fun x => fm g ψ (x, y) :=
  continuous_pi fun P => (ψ P).2.1.comp (g.e.symm.continuous.comp (continuous_id.prodMk continuous_const))
theorem formOfFunctions_latticeImage_invariant (ψ : Finset ι → ContinuousL2Functions g) : ∀ γ ∈ latticeImage g, ∀ x, fm g ψ (γ * x) = fm g ψ x := by
  rintro _ ⟨γ', hγ, rfl⟩ x
  funext P
  show (ψ P).1 (g.e.symm (g.e γ' * x)) = _
  rw [map_mul, g.e.symm_apply_apply]
  exact (ψ P).2.2.1 γ' hγ _
theorem fm_mul_right_eq_of_invariant {ψ : Finset ι → ContinuousL2Functions g} {u : Gf} (h : ∀ P, g.π.ρ (g.j2 u) (ContinuousToL2 g (ψ P)) = ContinuousToL2 g (ψ P)) (x) :
    fm g ψ (x.1, x.2 * u) = fm g ψ x := funext fun P => by
  show (ψ P).1 _ = _
  rw [e_symm_mul_snd, apply_mul_eq_of_continuousToL2_fixed g (h P)]; rfl
variable {Φ : G → Matrix (Finset ι) (Finset ι) ℝ} (hΦ : EulerPoincareKernel S g.μG Φ) {U : Subgroup Gf} (ho : IsOpen (U : Set Gf))
  (hc : IsCompact (U : Set Gf))
include hΦ ho hc in
theorem smoo_fm_eq_self {ψ : Finset ι → ContinuousL2Functions g} {C : ℝ} (hC : ∀ P x, ‖(ψ P).1 x‖ ≤ C) (hfix : ∀ P, ContinuousToL2 g (ψ P) ∈ HarmonicModuleAction.LevelFixedVectors₄ g U)
    (pt : ∀ P x, (ψ P).1 x = ∑ Q, ∫ z, g.tensorTestFunction₂ (kernelEntry Φ P Q) (fU g U) z * (ψ Q).1 (x * z) ∂g.μ) :
    smoothingOperator g.μG Φ (fm g ψ) = fm g ψ := by
  have := g.hG
  funext x; funext P
  have ci : ∀ Q R, Integrable (fun z => kernelEntry Φ Q R z * (ψ R).1 (g.e.symm x * g.j1 z)) g.μG := fun Q R =>
    ((continuous_kernel_entry g hΦ Q R).mul ((ψ R).2.1.comp (continuous_const.mul (HarmonicModuleAction.cont_j1 g)))).integrable_of_hasCompactSupport
      (hasCompactSupport_cP g hΦ Q R).mul_right
  have ev : ∀ z Q, (complexify₂ (Φ z) *ᵥ fm g ψ (x.1 * z, x.2)) Q = ∑ R, kernelEntry Φ Q R z * (ψ R).1 (g.e.symm x * g.j1 z) := fun z Q => by
    simp only [Matrix.mulVec, dotProduct, complexify₂, Matrix.map_apply, fm, e_symm_mul_fst, kernelEntry]
  have e : smoothingOperator g.μG Φ (fm g ψ) x P = ∫ z, (complexify₂ (Φ z) *ᵥ fm g ψ (x.1 * z, x.2)) P ∂g.μG :=
    eval_integral (fun Q => by simp only [ev]; exact integrable_finset_sum _ fun R _ => ci Q R) P
  rw [e]
  simp only [ev]
  rw [integral_finset_sum _ fun R _ => ci P R]
  show _ = (ψ P).1 (g.e.symm x)
  rw [pt P]
  exact Finset.sum_congr rfl fun Q _ => (ptG g hΦ ho hc hC hfix P Q _).symm
include hΦ ho hc in
theorem formOfFunctions_decays_of_reproducing {Kf : Subgroup Gf} {m : ℕ} (C : Cusps S (latticeImage g) Kf m) (hDA : SmoothedCuspFormDecay g C) {ψ : Finset ι → ContinuousL2Functions g}
    (pt : ∀ P x, (ψ P).1 x = ∑ Q, ∫ z, g.tensorTestFunction₂ (kernelEntry Φ P Q) (fU g U) z * (ψ Q).1 (x * z) ∂g.μ) : C.Dec (fm g ψ) := by
  choose B ε ε0 hb using fun P Q => hDA (kernelEntry Φ P Q) (fU g U) (hasCompactSupport_cP g hΦ P Q) (exists_contDiff_eventually_eq_cP g hΦ P Q) (lcc_fU_of_isOpen_of_isCompact g U ho hc)
  obtain ⟨p0, -, hp0⟩ := Finset.exists_min_image (Finset.univ : Finset (Finset ι × Finset ι))
    (fun p => ε p.1 p.2) Finset.univ_nonempty
  set e' := ε p0.1 p0.2 with he'
  let T : Finset ι → Finset ι → ℝ := fun P Q => |B P Q| * ‖ContinuousToL2 g (ψ Q)‖
  have T0 : ∀ P Q, 0 ≤ T P Q := fun P Q => by positivity
  let I : G × Gf → Finset ι → Finset ι → ℂ := fun x P Q => ∫ z, g.tensorTestFunction₂ (kernelEntry Φ P Q) (fU g U) z * (ψ Q).1 (g.e.symm x * z) ∂g.μ
  have hv : ∀ x P, fm g ψ x P = ∑ Q, I x P Q := fun x P => pt P _
  have b1 : ∀ x P Q, ‖I x P Q‖ ≤ T P Q := fun x P Q =>
    ((hb P Q (ψ Q) (g.e.symm x)).1).trans (mul_le_mul_of_nonneg_right (le_abs_self _) (norm_nonneg _))
  have b2 : ∀ x P Q j, ‖I x P Q‖ ≤ T P Q * Real.exp (-e' * C.b j x) := fun x P Q j => by
    have h2 := (hb P Q (ψ Q) (g.e.symm x)).2 j
    rw [g.e.apply_symm_apply] at h2
    have le : e' ≤ ε P Q := hp0 (P, Q) (Finset.mem_univ _)
    have ep : 0 < e' := ε0 _ _
    rcases le_or_gt 0 (C.b j x) with hbj | hbj
    · refine h2.trans (mul_le_mul (mul_le_mul_of_nonneg_right (le_abs_self _) (norm_nonneg _)) ?_ (Real.exp_pos _).le (T0 P Q))
      exact Real.exp_le_exp.2 (by nlinarith)
    · refine (b1 x P Q).trans (le_mul_of_one_le_right (T0 P Q) (Real.one_le_exp (by nlinarith)))
  have S0 : ∀ P, ∑ Q, T P Q ≤ ∑ P, ∑ Q, T P Q := fun P =>
    Finset.single_le_sum (f := fun P => ∑ Q, T P Q) (fun P _ => Finset.sum_nonneg fun Q _ => T0 P Q) (Finset.mem_univ P)
  have B0 : 0 ≤ ∑ P, ∑ Q, T P Q := Finset.sum_nonneg fun P _ => Finset.sum_nonneg fun Q _ => T0 P Q
  refine ⟨∑ P, ∑ Q, T P Q, e', ε0 _ _, fun x => ⟨(pi_norm_le_iff_of_nonneg B0).2 fun P => ?_, fun j =>
    (pi_norm_le_iff_of_nonneg (by positivity)).2 fun P => ?_⟩⟩
  · rw [hv]
    exact (norm_sum_le _ _).trans ((Finset.sum_le_sum fun Q _ => b1 x P Q).trans (S0 P))
  · rw [hv]
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun Q _ => b2 x P Q j).trans ?_)
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (S0 P) (Real.exp_pos _).le
include ho in
theorem dRight_fm_eq_of_hasDerivAt {ψ θ : Finset ι → ContinuousL2Functions g} (hfix : ∀ P, ContinuousToL2 g (ψ P) ∈ HarmonicModuleAction.LevelFixedVectors₄ g U) (hsm : IsSmoothForm₂ S (fm g ψ)) {Z : S.g}
    (hd : ∀ P, HasDerivAt (fun t => g.π1.ρ (S.ex Z t) (ContinuousToL2 g (ψ P))) (ContinuousToL2 g (θ P)) 0) (x P) :
    dRight S Z (fm g ψ) x P = (θ P).1 (g.e.symm x) := by
  have hr : ∀ y, SmoothVectorEstimates.IsLocallySmooth S.toLG fun x => fm g ψ (x, y) := hsm
  have hder : ∀ x : G × Gf, HasDerivAt (fun t => fm g ψ (x.1 * S.ex Z t, x.2)) (dRight S Z (fm g ψ) x) 0 :=
    fun x => (hr x.2).hR Z x.1
  let d : g.H → ℂ := fun xH => dRight S Z (fm g ψ) (g.e xH) P
  have hp : ∀ xH, HasDerivAt (fun t => (ψ P).1 (xH * g.j1 (S.ex Z t))) (d xH) 0 := fun xH => by
    have := hasDerivAt_pi.1 (hder (g.e xH)) P
    simpa only [fm, e_symm_mul_fst, g.e.symm_apply_apply] using this
  have a := der_pt g (hd P) hp
  have c2 : Continuous fun p : G × Gf => dRight S Z (fm g ψ) p P := by
    refine cont_U ho (fun y => (continuous_apply P).comp ((hr y).rd Z).cont) fun x y u hu => ?_
    have : (fun t => fm g ψ ((x, y * u).1 * S.ex Z t, (x, y * u).2)) = fun t => fm g ψ ((x, y).1 * S.ex Z t, (x, y).2) :=
      funext fun t => fm_mul_right_eq_of_invariant g (fun P => hfix P u hu) (x * S.ex Z t, y)
    show (deriv (fun t => fm g ψ ((x, y * u).1 * S.ex Z t, (x, y * u).2)) 0) P = (deriv (fun t => fm g ψ ((x, y).1 * S.ex Z t, (x, y).2)) 0) P
    rw [this]
  have di : ∀ γ ∈ g.Γ, ∀ xH, d (γ * xH) = d xH := fun γ hγ xH => by
    have : (fun t => fm g ψ ((g.e (γ * xH)).1 * S.ex Z t, (g.e (γ * xH)).2)) = fun t => fm g ψ ((g.e xH).1 * S.ex Z t, (g.e xH).2) :=
      funext fun t => by
        have := formOfFunctions_latticeImage_invariant g ψ (g.e γ) ⟨γ, hγ, rfl⟩ ((g.e xH).1 * S.ex Z t, (g.e xH).2)
        exact Eq.trans (congrArg (fm g ψ) (Prod.ext (by simp [map_mul, mul_assoc]) (by simp [map_mul]))) this
    show (deriv (fun t => fm g ψ ((g.e (γ * xH)).1 * S.ex Z t, (g.e (γ * xH)).2)) 0) P = (deriv (fun t => fm g ψ ((g.e xH).1 * S.ex Z t, (g.e xH).2)) 0) P
    rw [this]
  have e := eq_inv g (c2.comp g.e.continuous) (θ P).2.1 di (θ P).2.2.1 (a.mono fun x hx => sub_eq_zero.1 hx)
  have h2 : dRight S Z (fm g ψ) (g.e (g.e.symm x)) P = (θ P).1 (g.e.symm x) := congrFun e _
  rwa [g.e.apply_symm_apply] at h2
theorem comb {F : Frm G Gf ι} {θ : ι → Finset ι → ContinuousL2Functions g} (hF : ∀ i x P, dRight S (S.Y i) F x P = (θ i P).1 (g.e.symm x))
    (B : ι → Matrix (Finset ι) (Finset ι) ℂ) (P) (h0 : ∑ i, ∑ Q, B i P Q • ContinuousToL2 g (θ i Q) = 0) (x) :
    ∑ i, (B i *ᵥ dRight S (S.Y i) F x) P = 0 := by
  have e : (∑ i, ∑ Q, B i P Q • θ i Q) = 0 := J_inj g (by simpa [map_sum] using h0)
  have := congrFun (congrArg Subtype.val e) (g.e.symm x)
  simp only [Matrix.mulVec, dotProduct, hF]
  simpa [Finset.sum_apply] using this
end LocallySymmetricDeRham.ContinuousRepresentative
end
end
section
open scoped Matrix Topology Classical ComplexConjugate InnerProductSpace Kronecker
open MeasureTheory Filter
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange UnitaryBaseChange.SmoothVectorEstimates
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
noncomputable section
namespace LocallySymmetricDeRham.ContinuousRepresentative
variable {G A ι κ Gf : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
  [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  [NormedRing A] [NormedAlgebra ℝ A] [FiniteDimensional ℝ A] [Fintype ι] [LinearOrder ι] [Fintype κ] [DecidableEq κ]
  {S : Sym G A ι κ} {δ : Type} [Fintype δ] [DecidableEq δ] (w : S.CoefficientSystem δ) {π : UnitaryContinuousRep G}
theorem kuga_identity_casimir_operator {x} (hx : x ∈ SmoothVectorEstimates.SmoothInvariantCochains π w) :
    dd π w (ds π w x) + ds π w (dd π w x) = (w.cas : ℂ) • x - PP _ _ (CasimirOnSmoothVectors S π) x := by
  have ba : ∀ Z Z', bb π w Z * aa π w Z' = WW _ _ (w.dW Z * w.dW Z') - PP _ _ (D S π Z * D S π Z') +
      (WW _ _ (w.dW Z) * PP _ _ (D S π Z') - WW _ _ (w.dW Z') * PP _ _ (D S π Z)) := fun Z Z' => by
    simp only [aa, bb, mul_add, sub_mul, diagonalOperator_comm_rightKronecker, rightKroneckerOperator_mul, diagonalOperator_mul]; abel
  have := kuga_ring (fun i => LeftKroneckerOperator δ (SmoothVectorEstimates.SmoothVectors₄ S π) (eps ℂ i)) (fun i => LeftKroneckerOperator δ _ (eps ℂ i)ᵀ) (fun i => aa π w (S.Y i))
    (fun i => bb π w (S.Y i)) (fun a => bb π w (S.X a)) (fun a i j => S.c a i j) (fun _ _ => aE w _ _) (fun _ _ => bE w _ _)
    (fun i j => by rw [leftKroneckerOperator_mul, leftKroneckerOperator_mul, ← map_add, eps_iota]; split_ifs <;> simp [leftKroneckerOperator_one]) (fun i j => by
      simp only [bb, smul_sub, Finset.sum_sub_distrib, ← map_smul, ← map_sum, ← dW_Y_commutator, ← D_Y_commutator]
      simp only [aa, mul_add, sub_mul, add_mul, mul_sub, diagonalOperator_comm_rightKronecker, rightKroneckerOperator_mul, diagonalOperator_mul, map_sub]; abel)
    fun _ _ _ => by rw [leftKroneckerOperator_mul, bE]
  have e : ∀ a, ∑ i, ∑ j, (S.c a i j : ℂ) • (LeftKroneckerOperator δ (SmoothVectorEstimates.SmoothVectors₄ S π) (eps ℂ i) * LeftKroneckerOperator δ _ (eps ℂ j)ᵀ) =
      LeftKroneckerOperator _ _ (dLam ((S.c a).map Complex.ofReal)) := fun a => by simp only [dLam, leftKroneckerOperator_mul, map_sum, map_smul, Matrix.map_apply]
  have h := congrArg (fun T => T x) (show dd π w * ds π w + ds π w * dd π w = _ from this)
  simp only [e, LinearMap.add_apply, LinearMap.sum_apply _ _ x, Module.End.mul_apply _ _ x, X_id w hx, map_neg] at h
  refine h.trans ?_
  have : ∑ i, bb π w (S.Y i) * aa π w (S.Y i) - ∑ a, bb π w (S.X a) * aa π w (S.X a) = (w.cas : ℂ) • 1 - PP _ _ (CasimirOnSmoothVectors S π) := by
    simp only [ba, sub_self, add_zero, Finset.sum_sub_distrib, ← map_sum]
    rw [sub_sub_sub_comm, ← map_sub, ← map_sub, w.casimirEq, ← CasimirOnSmoothVectors]
    simp only [map_smul, WW_map_one₂]
  simpa [sub_eq_add_neg] using congrArg (fun T => T x) this
theorem avg_ex (μ : Measure G) [μ.IsHaarMeasure] [μ.IsMulRightInvariant] (u : SmoothVectorEstimates.SmoothVectors₄ S π) (p0 : Finset ι × δ) {c} (hc : c ∈ w.RelativeLieCochains π) :
    ∃ x ∈ SmoothVectorEstimates.SmoothInvariantCochains π w, ip c (val (PP _ _ (CasimirOnSmoothVectors S π) x)) = ⟪c p0, (CasimirOnSmoothVectors S π u).1⟫_ℂ := by
  have : CompactSpace S.K := isCompact_iff_compactSpace.1 S.cpt
  let ν : Measure S.K := Measure.haarMeasure ⊤
  have : IsProbabilityMeasure ν := ⟨Measure.haarMeasure_self (K₀ := ⊤)⟩
  let R : S.K → Module.End ℂ (Finset ι × δ → π.E) := fun k => matrixTensorOperator (LC S k ⊗ₖ w.W k) (rE π k)
  have i0 : ∀ {f : S.K → π.E}, Continuous f → Integrable f ν := fun h =>
    h.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have c1 : ∀ v p q, Continuous fun k : S.K => (LC S k ⊗ₖ w.W k) p q • π.ρ k v := fun v p q =>
    (tau_cont w p q).smul ((π.cont v).comp continuous_subtype_val)
  have c2 : ∀ y p, Continuous fun k => R k y p := fun y p => continuous_finsetSum _ fun q _ => c1 _ p q
  have hR : ∀ (k : S.K) t p, R k (Pi.single p0 t) p = (LC S k ⊗ₖ w.W k) p p0 • π.ρ k t := fun k t p => by
    simp only [R, matrixTensorOperator_apply]
    rw [Finset.sum_eq_single p0 (fun q _ hq => by simp [hq]) (by simp)]
    simp [rE_apply₂]
  have sm : ∀ t ∈ SmoothVectorEstimates.SmoothVectors₄ S π, ∀ p, ∫ k, R k (Pi.single p0 t) p ∂ν ∈ SmoothVectorEstimates.SmoothVectors₄ S π := fun t ht p => by
    simp only [hR]
    have := IsLocallySmooth.avg (show IsLocallySmooth S.toLG fun y => π.ρ y t from ht) ν continuous_subtype_val (tau_cont w p p0)
    show IsLocallySmooth _ _
    convert this using 2 with z
    refine ((π.L z).integral_comp_comm (i0 (c1 t p p0))).symm.trans ?_
    simp only [map_smul, π.L_apply, π.mul]
  have co : ∀ y, (fun p => ∫ k, R k y p ∂ν) ∈ w.RelativeLieCochains π := fun y => (mem_Co w).2 fun k hk => funext fun p => by
    refine Eq.trans ?_ (integral_mul_left_eq_self (fun k => R k y p) (⟨k, hk⟩ : S.K))
    have : ∀ k', R (⟨k, hk⟩ * k') y p = ∑ q, (LC S k ⊗ₖ w.W k) p q • π.L k (R k' y q) := fun k' => by
      simp only [R, Subgroup.coe_mul, LC_mul hk k'.2, map_mul, Matrix.mul_kronecker_mul, rE_mul, ← matrixTensorOperator_mul_apply]; rfl
    simp only [this]
    refine Eq.trans ?_ (integral_finsetSum _ fun q _ => i0 (((π.L k).continuous.comp (c2 y q)).fun_const_smul _)).symm
    simp only [integral_smul, Function.comp, (π.L k).integral_comp_comm (i0 (c2 y _))]; rfl
  set z := (CasimirOnSmoothVectors S π u).1 with hz
  let x : Finset ι × δ → SmoothVectorEstimates.SmoothVectors₄ S π := fun p => ⟨_, sm u.1 u.2 p⟩
  have rl : ∀ p, CasimirAdjointGraph S π (x p) (∫ k, R k (Pi.single p0 z) p ∂ν) := fun p u' => by
    show ⟪_, ∫ k, R k (Pi.single p0 u.1) p ∂ν⟫_ℂ = ⟪_, ∫ k, R k (Pi.single p0 z) p ∂ν⟫_ℂ
    simp only [hR]
    rw [← integral_inner (i0 (c1 _ p p0)), ← integral_inner (i0 (c1 _ p p0))]
    simp only [inner_smul_right]
    refine integral_congr_ae (.of_forall fun k => ?_)
    have := ((CasimirAdjointGraph.sm u).rho k.1) u'
    show _ * ⟪_, π.ρ k.1 u.1⟫_ℂ = _ * ⟪_, π.ρ k.1 z⟫_ℂ
    rw [this]
  have cas : ∀ p, (CasimirOnSmoothVectors S π (x p)).1 = ∫ k, R k (Pi.single p0 z) p ∂ν := fun p => (CasimirAdjointGraph.sm (x p)).uniq μ (rl p)
  refine ⟨x, co _, ?_⟩
  have ad : ∀ (k : S.K), ip c (R k (Pi.single p0 z)) = ip c (Pi.single p0 z) := fun k => by
    have a1 : ip c (R k (Pi.single p0 z)) = ip (matrixTensorOperator (LC S k ⊗ₖ w.W k)ᴴ (rE π k.1⁻¹) c) (Pi.single p0 z) :=
      ip_tenC_adjoint (M' := rE π k.1⁻¹) _ (fun u v => by
        have := π.adj k.1⁻¹ u v
        rw [inv_inv] at this; exact this.symm) _ _
    rw [a1, Matrix.conjTranspose_kronecker, LC_conjTranspose k.2, W_inv w k.2, (mem_Co w).1 hc _ (inv_mem k.2)]
  have i1 : ∀ p, Integrable (fun k => R k (Pi.single p0 z) p) ν := fun p => i0 (c2 _ p)
  have e1 : ip c (val (PP _ _ (CasimirOnSmoothVectors S π) x)) = ∫ k, ip c (R k (Pi.single p0 z)) ∂ν := by
    simp only [ip_eq_sum_inner, val_ap, PP_apply₂, cas]
    rw [integral_finset_sum _ fun p _ => (i1 p).const_inner (c p)]
    exact Finset.sum_congr rfl fun p _ => (integral_inner (i1 p) (c p)).symm
  rw [e1]
  simp only [ad]
  rw [integral_const, ip_eq_sum_inner, Finset.sum_eq_single p0 (fun q _ hq => by simp [hq]) (by simp)]
  simp
end LocallySymmetricDeRham.ContinuousRepresentative
end
end
section
open scoped Matrix Topology Classical ComplexConjugate InnerProductSpace Kronecker
open MeasureTheory Filter
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange UnitaryBaseChange.SmoothVectorEstimates
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
noncomputable section
namespace LocallySymmetricDeRham.ContinuousRepresentative
variable {G A ι κ Gf : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [SimpleTraceFormula.LG G]
  [NormedRing A] [NormedAlgebra ℝ A] [FiniteDimensional ℝ A] [Fintype ι] [LinearOrder ι] [Fintype κ] [DecidableEq κ]
  [Group Gf] [TopologicalSpace Gf] [MeasurableSpace Gf] [SimpleTraceFormula.LG Gf] (g : Glob G Gf) {S : Sym G A ι κ}
  {δ : Type} [Fintype δ] [DecidableEq δ] [Unique δ] {w : S.CoefficientSystem δ}
abbrev TrivialCharacterLevel (U : Subgroup Gf) : ArithmeticGroupCohomology.Level ℂ Gf := ArithmeticGroupCohomology.Level.triv ℂ U
section pair
variable {E : Type} [AddCommGroup E] [Module ℂ E]
theorem tensor_kronecker_trivial_apply (hW : ∀ x, w.W x = 1) (k : G) (M' : E →ₗ[ℂ] E) (f : Finset ι → E) (P) :
    matrixTensorOperator (LC S k ⊗ₖ w.W k) M' (fun p => f p.1) (P, default) = matrixTensorOperator (LC S k) M' f P := by
  simp [matrixTensorOperator_apply, hW, Fintype.sum_prod_type, Fintype.sum_unique, Matrix.one_apply_eq]
theorem sum_tensor_one_apply (B : ι → Matrix (Finset ι) (Finset ι) ℂ) (f : ι → Finset ι → E) (P) :
    (∑ j, matrixTensorOperator (B j) (1 : E →ₗ[ℂ] E) (f j)) P = ∑ j, ∑ Q, B j P Q • f j Q := by
  simp [Finset.sum_apply, matrixTensorOperator_apply]
theorem pair_eta (c : Finset ι × δ → E) : c = fun p => c (p.1, default) := funext fun p => by
  obtain ⟨P, d⟩ := p
  rw [Subsingleton.elim d default]
end pair
theorem last_clause (hEx : EulerPoincareExists) (hSp : EulerPoincareCasimirEigenvalue) (hId : EulerPoincareHomotopicToIdentity) (lg : HasCompactOpenSubgroupBasis Gf) (hW : ∀ x, w.W x = 1) {s₀ : G} {M : AutomorphicComparison.Rp Gf}
    {i : M.Y →ₗ[ℂ] (Finset ι × δ → g.π.E)} {I : Module.End ℂ M.Y} (H : IsHarm g w s₀ M i I)
    (v : Finset ι → g.π.E) (hv : ∀ P, v P ∈ LocalHarmonicAnalysis.OpenFixedVectors g.π g.j2)
    (hK : ∀ k ∈ S.K, matrixTensorOperator (complexify₂ (Lam (S.adp k))) (g.π1.ρ k).toLinearEquiv.toLinearMap v = v)
    (ho : ∀ u : Finset ι → g.π.E, (∀ P, S.SmV g.π1 (u P)) → (∀ k ∈ S.K, matrixTensorOperator (complexify₂ (Lam (S.adp k))) (g.π1.ρ k).toLinearEquiv.toLinearMap u = u) →
      ∑ P, inner ℂ (v P) ((∑ j, matrixTensorOperator (eps ℂ j) 1 fun Q => S.DL g.π1 (S.Y j) (u Q)) P) = 0 ∧
      ∑ P, inner ℂ (v P) ((∑ j, matrixTensorOperator (eps ℂ j)ᵀ 1 fun Q => S.DL g.π1 (S.Y j) (u Q)) P) = 0) :
    ∃ y, ∀ P, i y (P, default) = v P := by
  have := g.hG
  have c0 : w.cas = 0 := casimir_eq_zero hW
  let c : Finset ι × δ → g.π1.E := fun p => v p.1
  have hCo : c ∈ w.RelativeLieCochains g.π1 := (mem_Co w).2 fun k hk => funext fun p => by
    obtain ⟨P, d⟩ := p
    obtain rfl : d = default := Subsingleton.elim _ _
    exact (tensor_kronecker_trivial_apply hW k _ v P).trans (congrFun (hK k hk) P)
  obtain ⟨U, hUo, hUc, hU⟩ := HarmonicModuleAction.exists_level_fixing_of_smooth g lg c fun p => hv p.1
  have oo : ∀ x' ∈ SmoothVectorEstimates.SmoothInvariantCochains g.π1 w, ip c (val (S := S) (π := g.π1) (dd g.π1 w x')) = 0 ∧ ip c (val (S := S) (π := g.π1) (ds g.π1 w x')) = 0 := fun x' hx' => by
    have hKi : ∀ k ∈ S.K, matrixTensorOperator (complexify₂ (Lam (S.adp k))) (g.π1.ρ k).toLinearEquiv.toLinearMap (fun Q => (x' (Q, default)).1) =
        fun Q => (x' (Q, default)).1 := fun k hk => funext fun P => by
      have e := congrFun ((mem_Co w).1 hx' k hk) (P, default)
      rw [pair_eta (val x')] at e
      exact (tensor_kronecker_trivial_apply hW k _ _ P).symm.trans e
    obtain ⟨o1, o2⟩ := ho (fun Q => (x' (Q, default)).1) (fun P => (x' _).2) hKi
    simp only [sum_tensor_one_apply] at o1 o2
    constructor
    · simp only [ip_eq_sum_inner, Fintype.sum_prod_type, Fintype.sum_unique, val_ap, dd_apply_eq_sum hW]
      exact o1
    · simp only [ip_eq_sum_inner, Fintype.sum_prod_type, Fintype.sum_unique, val_ap, ds_apply_eq_neg_sum hW, inner_neg_right, Finset.sum_neg_distrib]
      rw [o2, neg_zero]
  have cz : ∀ x ∈ SmoothVectorEstimates.SmoothInvariantCochains g.π1 w, ip c (val (S := S) (π := g.π1) (PP _ _ (CasimirOnSmoothVectors S g.π1) x)) = 0 := fun x hx => by
    have e := congrArg (fun y => ip c (val (S := S) (π := g.π1) y)) (kuga_identity_casimir_operator w hx)
    simp only [map_add, map_sub, c0, Complex.ofReal_zero, zero_smul, zero_sub, map_neg, (oo _ (ds_mem_smoothInvariantCochains w hx)).1, (oo _ (dd_mem_smoothInvariantCochains w hx)).2,
      add_zero, map_zero] at e
    exact neg_eq_zero.1 e.symm
  have hY : ∀ P, v P ∈ HarmonicModuleAction.Y g w := fun P u => by
    obtain ⟨x, hx, e⟩ := avg_ex w g.μG u (P, default) hCo
    have : ⟪v P, (CasimirOnSmoothVectors S g.π1 u).1⟫_ℂ = 0 := e.symm.trans (cz x hx)
    rw [c0, ← inner_conj_symm, this]
    simp
  have hc := (HarmonicModuleAction.char g w hEx hSp hId U hUo hCo fun p => ⟨hY p.1, hU p⟩).1
  obtain ⟨y, hy⟩ := (H.range c).2 ⟨hCo, fun p => ⟨(hc.2 p).1, (hc.2 p).2.1, (hc.2 p).2.2⟩⟩
  exact ⟨y, fun P => congrFun hy (P, default)⟩
structure Gd (V : Set G) (U : Subgroup Gf) (c : Finset ι → g.π.E) : Prop where
  ho : IsOpen (U : Set Gf)
  hc : IsCompact (U : Set Gf)
  fix : ∀ P, c P ∈ HarmonicModuleAction.LevelFixedVectors₄ g U
  T : ∀ Φ, EulerPoincareKernel S g.μG Φ → (∀ x ∉ V, Φ x = 0) → ∀ P, c P = ∑ Q, Op g.π1 g.μG (kernelEntry Φ P Q) (c Q)
  K : ∀ k ∈ S.K, matrixTensorOperator (complexify₂ (Lam (S.adp k))) (g.π1.ρ k).toLinearEquiv.toLinearMap c = c
  cl : ∀ P, ∑ j, ∑ Q, eps ℂ j P Q • S.DL g.π1 (S.Y j) (c Q) = 0 ∧ ∑ j, ∑ Q, (eps ℂ j)ᵀ P Q • S.DL g.π1 (S.Y j) (c Q) = 0
theorem harmonicCochainProperties_of_isHarm (hEx : EulerPoincareExists) (hSp : EulerPoincareCasimirEigenvalue) (hId : EulerPoincareHomotopicToIdentity) (lg : HasCompactOpenSubgroupBasis Gf) (hW : ∀ x, w.W x = 1) {s₀ : G} {M : AutomorphicComparison.Rp Gf}
    {i : M.Y →ₗ[ℂ] (Finset ι × δ → g.π.E)} {I : Module.End ℂ M.Y} (H : IsHarm g w s₀ M i I) :
    ∃ V, IsOpen V ∧ (S.K : Set G) ⊆ V ∧ ∀ y, ∃ U : Subgroup Gf, Gd g (S := S) V U fun P => i y (P, default) := by
  obtain ⟨V, V1, V2, V3⟩ := harmonic_eq_sum_kernel_operator (S := S) (w := w) g hEx hSp hId hW
  refine ⟨V, V1, V2, fun y => ?_⟩
  obtain ⟨hCo, hp⟩ := (H.range (i y)).1 ⟨y, rfl⟩
  have hHm : i y ∈ HarmonicModuleAction.HarmonicCochains g w := ⟨hCo, fun p => ⟨(hp p).1, (hp p).2.1, (hp p).2.2⟩⟩
  have hm := (HarmonicModuleAction.mem_harmonicCochains g w).1 hHm
  obtain ⟨U, hUo, hUc, hU⟩ := HarmonicModuleAction.exists_level_fixing_of_smooth g lg (i y) fun p => (hp p).1
  have hWU : ∀ p, i y p ∈ HarmonicModuleAction.FixedWeakEigenspace g w U := fun p => ⟨(hm.2 p).2.2, hU p⟩
  refine ⟨U, hUo, hUc, fun P => hU _, fun Φ hΦ hV P => V3 Φ hΦ hV U hUo _ hCo hWU P, fun k hk => funext fun P => ?_,
    fun P => harmonic_closed_and_coclosed g hEx hSp hId hW hUo hCo hWU P⟩
  have e := congrFun ((mem_Co w).1 hCo k hk) (P, default)
  rw [pair_eta (i y)] at e
  exact (tensor_kronecker_trivial_apply hW k _ _ P).symm.trans e
structure Nice (V : Set G) (U : Subgroup Gf) (ψ : Finset ι → ContinuousL2Functions g) : Prop where
  bd : ∃ C, ∀ P x, ‖(ψ P).1 x‖ ≤ C
  form : Form S (latticeImage g) (TrivialCharacterLevel U) (fm g ψ)
  fix : ∀ Φ, EulerPoincareKernel S g.μG Φ → (∀ x ∉ V, Φ x = 0) → smoothingOperator g.μG Φ (fm g ψ) = fm g ψ
  dec : ∀ Kf m (C : Cusps S (latticeImage g) Kf m), SmoothedCuspFormDecay g C → C.Dec (fm g ψ)
  der : ∀ Z, IsBoundedForm₂ (dRight S Z (fm g ψ))
  ext : dExt S (fm g ψ) = 0
  cod : dCod S (fm g ψ) = 0
theorem nice (hSm : LocallySymmetricDeRham.SmoothingOperatorProperties) (hId : EulerPoincareHomotopicToIdentity) (lg : HasCompactOpenSubgroupBasis Gf) (hSmt : g.SmoothedCuspFormsBounded₃ S) {V : Set G} {Φ₀ : G → Matrix (Finset ι) (Finset ι) ℝ}
    (h₀ : EulerPoincareKernel S g.μG Φ₀) (s₀ : ∀ x ∉ V, Φ₀ x = 0) {U : Subgroup Gf} {c : Finset ι → g.π.E} (d : Gd g (S := S) V U c) :
    ∃ ψ, (∀ P, ContinuousToL2 g (ψ P) = c P) ∧ Nice g (S := S) V U ψ := by
  have := g.hG
  obtain ⟨ho, hc, hfix, hT, hK, hcl⟩ := d
  obtain ⟨ψ, j, ⟨C, hC⟩, pt⟩ := rep_ex g h₀ ho hc hSmt hfix (hT Φ₀ h₀ s₀)
  have hJ : ∀ P, ContinuousToL2 g (ψ P) ∈ HarmonicModuleAction.LevelFixedVectors₄ g U := fun P => by rw [j]; exact hfix P
  have ptΦ : ∀ Φ, EulerPoincareKernel S g.μG Φ → (∀ x ∉ V, Φ x = 0) →
      ∀ P x, (ψ P).1 x = ∑ Q, ∫ z, g.tensorTestFunction₂ (kernelEntry Φ P Q) (fU g U) z * (ψ Q).1 (x * z) ∂g.μ := fun Φ hΦ hs => by
    obtain ⟨ψ', j', ⟨C', hC'⟩, pt'⟩ := rep_ex g hΦ ho hc hSmt hfix (hT Φ hΦ hs)
    have : ψ' = ψ := funext fun P => J_inj g ((j' P).trans (j P).symm)
    rwa [this] at pt'
  have eqK : ∀ k ∈ S.K, ∀ x : G × Gf, complexify₂ (Lam (S.adp k)) *ᵥ fm g ψ (x.1 * k, x.2) = fm g ψ x := fun k hk x => funext fun P => by
    have e : (∑ Q, complexify₂ (Lam (S.adp k)) P Q • EisensteinContinuation.N.rtL (cuspidalL2Space_closed_invariant g.hD) (g.j1 k) (ψ Q)) = ψ P := J_inj g (by
      rw [map_sum, j]
      refine Eq.trans (Finset.sum_congr rfl fun Q _ => ?_) (congrFun (hK k hk) P)
      rw [map_smul, ← rho_J, j]; rfl)
    have := congrFun (congrArg Subtype.val e) (g.e.symm x)
    simp only [Matrix.mulVec, dotProduct, fm, e_symm_mul_fst]
    simpa [Finset.sum_apply, rightTranslate_continuousL2_apply] using this
  have lev : ∀ (u : (TrivialCharacterLevel U).K) (x : G × Gf), fm g ψ (x.1, x.2 * u) = ((TrivialCharacterLevel U).χ u : ℂ) • fm g ψ x := fun u x => by
    have : ((TrivialCharacterLevel U).χ u : ℂ) = 1 := by
      show ((1 : ℂˣ) : ℂ) = 1
      simp
    rw [this, one_smul]
    exact fm_mul_right_eq_of_invariant g (fun P => hJ P u u.2) x
  have f0 : IsContinuousForm S (latticeImage g) (TrivialCharacterLevel U) (fm g ψ) := ⟨⟨eqK, formOfFunctions_latticeImage_invariant g ψ, lev⟩, continuous_formOfFunctions_slice g ψ⟩
  have hS := hSm hId G A ι κ Gf S lg g.μG
  have sf := smoo_fm_eq_self g h₀ ho hc hC hJ (ptΦ _ h₀ s₀)
  have sm : Form S (latticeImage g) (TrivialCharacterLevel U) (fm g ψ) := by
    have := (((hS.1 Φ₀ h₀ (latticeImage g) (TrivialCharacterLevel U)).1 _ f0).1)
    rwa [sf] at this
  have rd : ∀ Z, ∃ θ : Finset ι → ContinuousL2Functions g, (∀ P, S.DL g.π1 Z (c P) = ContinuousToL2 g (θ P)) ∧ (∀ x P, dRight S Z (fm g ψ) x P = (θ P).1 (g.e.symm x)) ∧
      ∃ C, ∀ P x, ‖(θ P).1 x‖ ≤ C := fun Z => by
    obtain ⟨θ, hd, b⟩ := rep_der g h₀ ho hc hSmt hfix (hT Φ₀ h₀ s₀) Z
    exact ⟨θ, fun P => (hd P).deriv, dRight_fm_eq_of_hasDerivAt g ho hJ sm.2 (fun P => by rw [j]; exact hd P), b⟩
  choose θ t1 t2 t3 using rd
  have cb : ∀ i x P, dRight S (S.Y i) (fm g ψ) x P = (θ (S.Y i) P).1 (g.e.symm x) := fun i => t2 _
  refine ⟨ψ, j, ⟨C, hC⟩, sm, fun Φ hΦ hs => smoo_fm_eq_self g hΦ ho hc hC hJ (ptΦ Φ hΦ hs), fun Kf m Cu hD => formOfFunctions_decays_of_reproducing g h₀ ho hc Cu hD (ptΦ _ h₀ s₀), fun Z => ?_, ?_, ?_⟩
  · obtain ⟨B, hB⟩ := t3 Z
    exact ⟨|B|, fun x => (pi_norm_le_iff_of_nonneg (abs_nonneg _)).2 fun P => by
      rw [t2]; exact (hB P _).trans (le_abs_self _)⟩
  · funext x; funext P
    have h0 : ∑ i, ∑ Q, eps ℂ i P Q • ContinuousToL2 g (θ (S.Y i) Q) = 0 := by
      simpa only [t1] using (hcl P).1
    have := comb g cb (fun i => eps ℂ i) P h0 x
    simpa [dExt, Finset.sum_apply] using this
  · funext x; funext P
    have h0 : ∑ i, ∑ Q, (eps ℂ i)ᵀ P Q • ContinuousToL2 g (θ (S.Y i) Q) = 0 := by
      simpa only [t1] using (hcl P).2
    have := comb g cb (fun i => (eps ℂ i)ᵀ) P h0 x
    simpa [dCod, Finset.sum_apply] using this
end LocallySymmetricDeRham.ContinuousRepresentative
end
end
section
open scoped Matrix Topology Classical ComplexConjugate InnerProductSpace Kronecker
open MeasureTheory Filter
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange UnitaryBaseChange.SmoothVectorEstimates
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
noncomputable section
namespace LocallySymmetricDeRham.ContinuousRepresentative
variable {G A ι κ Gf : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [SimpleTraceFormula.LG G]
  [NormedRing A] [NormedAlgebra ℝ A] [FiniteDimensional ℝ A] [Fintype ι] [LinearOrder ι] [Fintype κ] [DecidableEq κ]
  [Group Gf] [TopologicalSpace Gf] [MeasurableSpace Gf] [SimpleTraceFormula.LG Gf] (g : Glob G Gf) {S : Sym G A ι κ}
  {δ : Type} [Fintype δ] [DecidableEq δ] [Unique δ] {w : S.CoefficientSystem δ}
def cr (v : g.π.E) : ContinuousL2Functions g := if h : ∃ φ : ContinuousL2Functions g, ContinuousToL2 g φ = v then h.choose else 0
theorem Jm_cr_eq_self {v : g.π.E} (h : ∃ φ : ContinuousL2Functions g, ContinuousToL2 g φ = v) : ContinuousToL2 g (cr g v) = v := by
  rw [cr, dif_pos h]; exact h.choose_spec
theorem continuousRep_continuousToL2 (φ : ContinuousL2Functions g) : cr g (ContinuousToL2 g φ) = φ := J_inj g (Jm_cr_eq_self g ⟨φ, rfl⟩)
theorem continuousRep_zero : cr g 0 = 0 := by
  have := continuousRep_continuousToL2 g 0
  rwa [map_zero] at this
variable {M : AutomorphicComparison.Rp Gf} {i : M.Y →ₗ[ℂ] (Finset ι × δ → g.π.E)}
def hL (R : ∀ y P, ∃ φ : ContinuousL2Functions g, ContinuousToL2 g φ = i y (P, default)) : M.Y →ₗ[ℂ] Frm G Gf ι where
  toFun y := fm g fun P => cr g (i y (P, default))
  map_add' a b := by
    funext x P
    have e : cr g (i (a + b) (P, default)) = cr g (i a (P, default)) + cr g (i b (P, default)) := J_inj g (by
      rw [Jm_cr_eq_self g (R _ P), map_add (ContinuousToL2 g), Jm_cr_eq_self g (R _ P), Jm_cr_eq_self g (R _ P), map_add]; rfl)
    show (cr g _).1 _ = _
    rw [e]; rfl
  map_smul' s a := by
    funext x P
    have e : cr g (i (s • a) (P, default)) = s • cr g (i a (P, default)) := J_inj g (by
      rw [Jm_cr_eq_self g (R _ P), map_smul (ContinuousToL2 g), Jm_cr_eq_self g (R _ P), map_smul]; rfl)
    show (cr g _).1 _ = _
    rw [e]; rfl
theorem exteriorAction_entry_eq_zero_of_card_ne {k : G} {P Q : Finset ι} (h : P.card ≠ Q.card) : LC S k P Q = 0 := by
  simp [SmoothVectorEstimates.LC, Lam, Matrix.map_apply, Ne.symm h]
theorem trunc {s₀ : G} {I : Module.End ℂ M.Y} (H : IsHarm g w s₀ M i I) (y : M.Y) (k : ℕ) :
    ∃ y', ∀ p, i y' p = if p.1.card = k then i y p else 0 := by
  have := g.hG
  obtain ⟨hCo, hp⟩ := (H.range (i y)).1 ⟨y, rfl⟩
  let c : Finset ι × δ → g.π1.E := fun p => if p.1.card = k then i y p else 0
  have cs : ∀ p, p.1.card = k → c p = i y p := fun p h => if_pos h
  have cn : ∀ p, p.1.card ≠ k → c p = 0 := fun p h => if_neg h
  have hc : c ∈ w.RelativeLieCochains g.π1 := (mem_Co w).2 fun kk hk => funext fun p => by
    have e := congrFun ((mem_Co w).1 hCo kk hk) p
    rw [matrixTensorOperator_apply] at e ⊢
    have B0 : ∀ q : Finset ι × δ, p.1.card ≠ q.1.card → (LC S kk ⊗ₖ w.W kk) p q = 0 := fun q h => by
      simp [Matrix.kroneckerMap_apply, exteriorAction_entry_eq_zero_of_card_ne h]
    by_cases h : p.1.card = k
    · rw [cs p h]
      refine Eq.trans (Finset.sum_congr rfl fun q _ => ?_) e
      by_cases hq : q.1.card = k
      · rw [cs q hq]
      · rw [B0 q (by omega), zero_smul, zero_smul]
    · rw [cn p h]
      refine Finset.sum_eq_zero fun q _ => ?_
      by_cases hq : q.1.card = k
      · rw [B0 q (by omega), zero_smul]
      · rw [cn q hq, map_zero, smul_zero]
  obtain ⟨y', hy'⟩ := (H.range c).2 ⟨hc, fun p => by
    by_cases h : p.1.card = k
    · rw [cs p h]; exact hp p
    · rw [cn p h]
      have z := ((HarmonicModuleAction.HarmonicCochains g w).zero_mem).2 p
      exact ⟨z.1, z.2.1, z.2.2⟩⟩
  exact ⟨y', fun p => congrFun hy' p⟩
end LocallySymmetricDeRham.ContinuousRepresentative
namespace LocallySymmetricDeRham
open ContinuousRepresentative
theorem ContinuousRepresentative.heckeAction_add {G Gf ι : Type} [Group Gf] (a b : MonoidAlgebra ℂ Gf) (c : Frm G Gf ι) : heckeAction₂ (a + b) c = heckeAction₂ a c + heckeAction₂ b c := by
  funext x
  simp only [heckeAction₂, map_add]; rfl
theorem ContinuousRepresentative.heckeAction_smul {G Gf ι : Type} [Group Gf] (s : ℂ) (a : MonoidAlgebra ℂ Gf) (c : Frm G Gf ι) : heckeAction₂ (s • a) c = s • heckeAction₂ a c := by
  funext x
  simp only [heckeAction₂, map_smul]; rfl
theorem hRepC_holds : HarmonicCochainsSmoothDecaying₂ := by
  rintro ⟨hEx, hId, hSp, hDec⟩ hCalc hSm G A ι κ Gf _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ S lg δ _ _ _ w g s₀ M i I hW hSmt H
  have := g.hG
  obtain ⟨V, V1, V2, F⟩ := harmonicCochainProperties_of_isHarm g hEx hSp hId lg hW H
  obtain ⟨Φ₀, h₀, z₀⟩ := (hEx G A ι κ S g.μG inferInstance inferInstance).1 V V1 V2
  have N : ∀ y, ∃ U, ∃ ψ, (∀ P, ContinuousToL2 g (ψ P) = i y (P, default)) ∧ Nice g (S := S) V U ψ := fun y =>
    let ⟨U, d⟩ := F y; ⟨U, nice g hSm hId lg hSmt h₀ z₀ d⟩
  have R : ∀ y P, ∃ φ : ContinuousL2Functions g, ContinuousToL2 g φ = i y (P, default) := fun y P => let ⟨U, ψ, j, _⟩ := N y; ⟨ψ P, j P⟩
  have N' : ∀ y, ∃ U, Nice g (S := S) V U (fun P => cr g (i y (P, default))) := fun y => by
    obtain ⟨U, ψ, j, n⟩ := N y
    have : (fun P => cr g (i y (P, default))) = ψ := funext fun P => by rw [← j P, continuousRep_continuousToL2]
    exact ⟨U, this ▸ n⟩
  let h := hL g R
  have eqv : ∀ u y (x : G × Gf), h (M.π u y) x = h y (x.1, x.2 * u) := fun u y x => funext fun P => by
    have e : cr g (i (M.π u y) (P, default)) = EisensteinContinuation.N.rtL (cuspidalL2Space_closed_invariant g.hD) (g.j2 u) (cr g (i y (P, default))) := J_inj g (by
      rw [Jm_cr_eq_self g (R _ P), ← rho_J, Jm_cr_eq_self g (R _ P)]; exact H.eqv u y _)
    show (cr g _).1 (g.e.symm x) = (cr g _).1 (g.e.symm (x.1, x.2 * u))
    rw [e, rightTranslate_continuousL2_apply, e_symm_mul_snd]
  have inj : Function.Injective h := fun a b e => H.inj (by
    rw [pair_eta (i a), pair_eta (i b)]
    funext p
    have : cr g (i a (p.1, default)) = cr g (i b (p.1, default)) := Subtype.ext (funext fun xH => by
      have := congrFun (congrFun e (g.e xH)) p.1
      simpa [h, hL, fm] using this)
    rw [← Jm_cr_eq_self g (R a p.1), this, Jm_cr_eq_self g (R b p.1)])
  have sm : ∀ y, IsSmoothForm₂ S (h y) := fun y => let ⟨U, n⟩ := N' y; n.form.2
  have eqK : ∀ y, ∀ k ∈ S.K, ∀ x : G × Gf, complexify₂ (Lam (S.adp k)) *ᵥ h y (x.1 * k, x.2) = h y x := fun y =>
    let ⟨U, n⟩ := N' y; n.form.1.eqK
  refine ⟨h, ⟨fun y P => ⟨cr g _, Jm_cr_eq_self g (R y P), fun x => ?_⟩, sm, eqK, eqv, inj, fun y => let ⟨U, n⟩ := N' y; ⟨n.ext, n.cod⟩⟩,
    fun y => ?_, fun y Z => let ⟨U, n⟩ := N' y; n.der Z, ⟨V, V1, V2, fun Φ hΦ hs y => let ⟨U, n⟩ := N' y; n.fix Φ hΦ hs⟩,
    fun y k => ?_, fun L y => ⟨fun hI => ?_, fun f u => inj ?_⟩, fun t y => ?_, fun v hv hK ho => last_clause g hEx hSp hId lg hW H v hv hK ho⟩
  · show _ = (cr g _).1 (g.e.symm (g.e x))
    rw [g.e.symm_apply_apply]
  · obtain ⟨U, n⟩ := N' y
    obtain ⟨C, hC⟩ := n.bd
    exact ⟨⟨|C|, fun x => (pi_norm_le_iff_of_nonneg (abs_nonneg _)).2 fun P => (hC P _).trans (le_abs_self _)⟩, fun Kf m Cu hD => n.dec Kf m Cu hD⟩
  · obtain ⟨y', hy'⟩ := trunc g H y k
    refine ⟨y', funext fun x => funext fun P => ?_⟩
    show (cr g (i y' (P, default))).1 (g.e.symm x) = if P.card = k then (cr g (i y (P, default))).1 (g.e.symm x) else 0
    rw [hy']
    by_cases hk : P.card = k
    · simp [hk]
    · simp [hk, continuousRep_zero]
  · refine ⟨⟨eqK y, formOfFunctions_latticeImage_invariant g _, fun u x => ?_⟩, sm y⟩
    rw [← eqv u.1 y x, hI u, map_smul]; rfl
  · funext x
    rw [eqv, f.1.lev u x, map_smul]; rfl
  · refine MonoidAlgebra.induction_on (motive := fun t => h (M.π.asAlgebraHom t y) = heckeAction₂ t (h y)) t (fun u => ?_) (fun a b ea eb => ?_) (fun s a ea => ?_)
    · funext x
      simp only [MonoidAlgebra.of_apply, Representation.asAlgebraHom_single, one_smul, heckeAction₂]
      rw [ArithmeticGroupCohomology.transl_single, one_smul, eqv]
    · rw [map_add, LinearMap.add_apply, map_add, ea, eb, heckeAction_add]
    · rw [map_smul, LinearMap.smul_apply, map_smul, ea, heckeAction_smul]
end LocallySymmetricDeRham
end
end
