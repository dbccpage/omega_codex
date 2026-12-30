import Gln.Functoriality.SmallRank.TraceFormula.UnitaryBaseChange.HarmonicModules
import Gln.Functoriality.SmallRank.PadicGroups.Characters.ConvolutionOperators
section
open MeasureTheory Matrix Filter Topology
open LocalHarmonicAnalysis
open scoped InnerProductSpace
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryBaseChange.HarmonicModuleAction
variable {G A ι κ Gf : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [SimpleTraceFormula.LG G]
  [NormedRing A] [NormedAlgebra ℝ A] [FiniteDimensional ℝ A] [Fintype ι] [LinearOrder ι] [Fintype κ] [DecidableEq κ]
  [Group Gf] [TopologicalSpace Gf] [MeasurableSpace Gf] [SimpleTraceFormula.LG Gf] (g : Glob G Gf) (S : Sym G A ι κ)
  {δ : Type} [Fintype δ] [DecidableEq δ] (w : S.CoefficientSystem δ)
theorem harmonicActionIsCoordinatewise_holds : HarmonicActionIsCoordinatewise g S w := by
  intro _ f hf c p
  haveI := g.hf
  have hfi : Integrable f g.μf := SimpleTraceFormula.SmoothConvolutionOperator.IsLocallyConstantCompactSupport.int hf
  refine ext_inner_left ℂ fun u => ?_
  let l : HarmonicCochains g w →ₗ[ℂ] ℂ := (innerSL ℂ u).toLinearMap ∘ₗ (LinearMap.proj p) ∘ₗ (HarmonicCochains g w).subtype
  have h1 := SimpleTraceFormula.SmoothConvolutionOperator.isOp (μ := g.μf) (ρ := MM g w) (smooth g w) hf l c
  have e1 : l (SimpleTraceFormula.opR g.μf (MM g w) f c) = ⟪u, (SimpleTraceFormula.opR g.μf (MM g w) f c).1 p⟫_ℂ := rfl
  refine e1.symm.trans (h1.trans ?_)
  simp only [SimpleTraceFormula.Op, dif_pos hfi, UnitaryContinuousRep.op, LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk]
  rw [← integral_inner ((π2 g).op_int hfi (c.1 p))]
  refine integral_congr_ae (.of_forall fun x => ?_)
  simp only [inner_smul_right]
  rfl
end UnitaryBaseChange.HarmonicModuleAction
end
end
section
open MeasureTheory Filter Topology
open LocalHarmonicAnalysis SimpleTraceFormula
open scoped InnerProductSpace
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
noncomputable section
namespace UnitaryBaseChange.HarmonicModuleAction
section nuc
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E] (N : TraceCalculus)
  {W : Submodule ℂ E} [CompleteSpace W]
include N
theorem tr_up {T : W →L[ℂ] W} {a : ℂ} (h : HasTr T a) :
    HasTr (W.subtypeL ∘L T ∘L W.orthogonalProjectionOnto) a := by
  obtain ⟨huniq, -, -, -, -, -, -, hlast⟩ := N W
  obtain ⟨c', h1, h2⟩ := hlast E W.orthogonalProjectionOnto W.subtypeL T a h
  have : W.orthogonalProjectionOnto ∘L W.subtypeL ∘L T = T := by
    ext v; simp [Submodule.orthogonalProjectionOnto_mem_subspace_eq_self]
  rw [this] at h2; rwa [huniq _ _ _ h2 h] at h1
theorem tr_down {T : E →L[ℂ] E} {c : ℂ} (h : HasTr T c) (hr : ∀ v, T v ∈ W) :
    HasTr (W.orthogonalProjectionOnto ∘L T ∘L W.subtypeL) c := by
  obtain ⟨huniq, -, -, -, -, -, -, hlast⟩ := N E
  obtain ⟨c', h1, h2⟩ := hlast W W.subtypeL W.orthogonalProjectionOnto T c h
  have : W.subtypeL ∘L W.orthogonalProjectionOnto ∘L T = T := by
    ext v; simp [← Submodule.starProjection_apply, Submodule.starProjection_eq_self_iff.2 (hr v)]
  rw [this] at h2; rwa [huniq _ _ _ h2 h] at h1
theorem tr_fin {T : E →L[ℂ] E} {F : Submodule ℂ E} [FiniteDimensional ℂ F] (hF : ∀ x, T x ∈ F) :
    HasTr T (LinearMap.trace ℂ F ((T : E →ₗ[ℂ] E).restrict fun x _ => hF x)) := by
  obtain ⟨-, -, -, -, hfin, -, -, -⟩ := N E
  have : FiniteDimensional ℂ (LinearMap.range (T : E →ₗ[ℂ] E)) :=
    Submodule.finiteDimensional_of_le (by rintro _ ⟨x, rfl⟩; exact hF x)
  have := hfin T this
  rwa [SimpleTraceFormula.SmoothConvolutionOperator.finiteRankTrace_eq_trace_restrict₂ (T : E →ₗ[ℂ] E) F hF] at this
theorem hasTr_of_fTr {T : E →L[ℂ] E} {c : ℂ} (h : FTr (T : E →ₗ[ℂ] E) c) : HasTr T c := by
  obtain ⟨F, hF, fd, e⟩ := h
  rw [← e]; exact tr_fin N hF
end nuc

variable {G A ι κ Gf : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [SimpleTraceFormula.LG G]
  [NormedRing A] [NormedAlgebra ℝ A] [FiniteDimensional ℝ A] [Fintype ι] [LinearOrder ι] [Fintype κ] [DecidableEq κ]
  [Group Gf] [TopologicalSpace Gf] [MeasurableSpace Gf] [SimpleTraceFormula.LG Gf] (g : Glob G Gf) {S : Sym G A ι κ}
  {δ : Type} [Fintype δ] [DecidableEq δ] (w : S.CoefficientSystem δ)
section op
def SecondFactorIntegratedOperator (f : Gf → ℂ) : g.π.E →L[ℂ] g.π.E := SimpleTraceFormula.Op (g.π.comp g.j2 (cont_j2 g)) g.μf f
variable {g} {f : Gf → ℂ} (hf : Integrable f g.μf)
include hf
theorem secondFactorIntegratedOperator_apply (v) : SecondFactorIntegratedOperator g f v = ∫ y, f y • g.π.ρ (g.j2 y) v ∂g.μf := by
  rw [SecondFactorIntegratedOperator, SimpleTraceFormula.Op, dif_pos hf]; rfl
theorem integrable_smul_rho_j2 (v) : Integrable (fun y => f y • g.π.ρ (g.j2 y) v) g.μf := by
  have := g.hf; exact (g.π.comp g.j2 (cont_j2 g)).op_int hf v
theorem Bf_rho_j1_comm (x : G) (v) : SecondFactorIntegratedOperator g f (g.π.ρ (g.j1 x) v) = g.π.ρ (g.j1 x) (SecondFactorIntegratedOperator g f v) := by
  rw [secondFactorIntegratedOperator_apply hf, secondFactorIntegratedOperator_apply hf]
  show _ = g.π.L (g.j1 x) _
  rw [← (g.π.L (g.j1 x)).integral_comp_comm (integrable_smul_rho_j2 hf v)]
  congr 1; ext y
  show f y • g.π.ρ (g.j2 y) (g.π.ρ (g.j1 x) v) = g.π.ρ (g.j1 x) (f y • g.π.ρ (g.j2 y) v)
  rw [map_smul, rcomm]
theorem rho_j2_Bf_of_left_invariant {U : Subgroup Gf} (hL : ∀ u ∈ U, ∀ y, f (u * y) = f y) {u} (hu : u ∈ U) (v) :
    g.π.ρ (g.j2 u) (SecondFactorIntegratedOperator g f v) = SecondFactorIntegratedOperator g f v := by
  have := g.hf
  rw [secondFactorIntegratedOperator_apply hf]
  show g.π.L (g.j2 u) _ = _
  rw [← (g.π.L (g.j2 u)).integral_comp_comm (integrable_smul_rho_j2 hf v),
    ← integral_mul_left_eq_self (μ := g.μf) (fun z => f z • g.π.ρ (g.j2 z) v) u]
  congr 1; ext y
  show g.π.ρ (g.j2 u) (f y • g.π.ρ (g.j2 y) v) = f (u * y) • g.π.ρ (g.j2 (u * y)) v
  rw [map_smul, hL u hu, map_mul, g.π.mul]
theorem Bf_mem_of_isClosed_invariant {W : Submodule ℂ g.π.E} (hWc : IsClosed (W : Set g.π.E)) (hW : ∀ y, ∀ v ∈ W, g.π.ρ (g.j2 y) v ∈ W)
    {v} (hv : v ∈ W) : SecondFactorIntegratedOperator g f v ∈ W := by
  rw [secondFactorIntegratedOperator_apply hf]; exact SmoothVectorEstimates.int_mem hWc (integrable_smul_rho_j2 hf v) fun y => W.smul_mem _ (hW y v hv)
end op
theorem j2_mem_orthogonal_Y (y : Gf) {v} (hv : v ∈ (Y g w)ᗮ) : g.π.ρ (g.j2 y) v ∈ (Y g w)ᗮ :=
  g.π.orth_inv (fun x hx => by rw [← map_inv]; exact Y_j2 g w _ hx) v hv
theorem j1_mem_orthogonal_Y (x : G) {v} (hv : v ∈ (Y g w)ᗮ) : g.π.ρ (g.j1 x) v ∈ (Y g w)ᗮ :=
  g.π.orth_inv (fun u hu => by rw [← map_inv]; exact (Y_ci g w).2 _ _ hu) v hv
section M0
variable {g} {s₀ : G} {θf : Gf → Gf} (hT : g.Th S s₀ θf) {I₀ : g.π.E ≃ₗᵢ[ℂ] g.π.E}
  (hI : SimpleTraceFormula.IsCompositionOperator g.𝒩 g.hD g.θ I₀)
include hT hI
theorem M0_mem_levelFixedVectors {U : Subgroup Gf} (hθU : ∀ u ∈ U, θf u ∈ U) {v} (hv : v ∈ LevelFixedVectors₄ g U) : M0 s₀ I₀ v ∈ LevelFixedVectors₄ g U :=
  fun u hu => by rw [M0_j2 hT hI, hv _ (hθU u hu)]
theorem M0_inner (a b : g.π.E) : ⟪M0 s₀ I₀ a, M0 s₀ I₀ b⟫_ℂ = ⟪a, b⟫_ℂ := by
  rw [M0_ap, M0_ap, LinearIsometryEquiv.inner_map_map, LinearIsometryEquiv.inner_map_map]
theorem M0_mem_orthogonal_Y {v} (hv : v ∈ (Y g w)ᗮ) : M0 s₀ I₀ v ∈ (Y g w)ᗮ :=
  (Submodule.mem_orthogonal _ _).2 fun y hy => by
    rw [← M0_inner hT hI, M0_sq hT hI]
    exact (Submodule.mem_orthogonal _ _).1 hv _ (M0_Y w hT hI hy)
end M0
end UnitaryBaseChange.HarmonicModuleAction
end
end
section
open MeasureTheory Filter Topology
open LocalHarmonicAnalysis SimpleTraceFormula
open scoped InnerProductSpace
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
noncomputable section
namespace UnitaryBaseChange.HarmonicModuleAction
variable {G A ι κ : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [SimpleTraceFormula.LG G]
  [NormedRing A] [NormedAlgebra ℝ A] [FiniteDimensional ℝ A] [Fintype ι] [LinearOrder ι] [Fintype κ] [DecidableEq κ]
  {S : Sym G A ι κ} {π : UnitaryContinuousRep G} {W : Submodule ℂ π.E} (hW : π.IsClosedInvariant W)
theorem smooth_coe_of_smooth_sub {v : (π.sub hW).E} (h : v ∈ SmoothVectorEstimates.SmoothVectors₄ S (π.sub hW)) : (v : π.E) ∈ SmoothVectorEstimates.SmoothVectors₄ S π :=
  SmoothVectorEstimates.IsLocallySmooth.comp (L := S.toLG) h (W.subtypeL.restrictScalars ℝ).contDiff
theorem coe_DL_subrep (Z) {v : (π.sub hW).E} (h : v ∈ SmoothVectorEstimates.SmoothVectors₄ S (π.sub hW)) :
    (S.DL (π.sub hW) Z v : π.E) = S.DL π Z v :=
  (SmoothVectorEstimates.cL W.subtypeL (SmoothVectorEstimates.hD0 h Z)).unique (SmoothVectorEstimates.hD0 (smooth_coe_of_smooth_sub hW h) Z)
theorem coe_casE_subrep {v : (π.sub hW).E} (h : v ∈ SmoothVectorEstimates.SmoothVectors₄ S (π.sub hW)) :
    (casimirApply S (π.sub hW) v : π.E) = casimirApply S π v := by
  simp only [casimirApply, Submodule.coe_sub, Submodule.coe_sum, coe_DL_subrep hW _ (SmoothVectorEstimates.DL_mem_smooth h _), coe_DL_subrep hW _ h]
theorem P_comm (x : G) (u : π.E) : (haveI := hW.hop; W.starProjection (π.ρ x u)) =
    (haveI := hW.hop; π.ρ x (W.starProjection u)) := by
  haveI := hW.hop
  exact proj_comm W (π.ρ x) (hW.2 x) (fun v hv => by rw [symm_eq]; exact hW.2 _ v hv) u
theorem smooth_projection {u : π.E} (hu : u ∈ SmoothVectorEstimates.SmoothVectors₄ S π) :
    (haveI := hW.hop; W.orthogonalProjectionOnto u) ∈ SmoothVectorEstimates.SmoothVectors₄ S (π.sub hW) := by
  haveI := hW.hop
  have hu' : SmoothVectorEstimates.IsLocallySmooth S.toLG (fun y => π.ρ y u) := hu
  show SmoothVectorEstimates.IsLocallySmooth S.toLG (fun y => (π.sub hW).ρ y (W.orthogonalProjectionOnto u))
  intro x
  obtain ⟨F, hF, e⟩ := hu' x
  refine ⟨fun a => W.orthogonalProjectionOnto (F a), (W.orthogonalProjectionOnto.restrictScalars ℝ).contDiff.comp hF,
    e.mono fun y hy => Subtype.ext ?_⟩
  simp only at hy ⊢
  rw [← hy, ← Submodule.starProjection_apply, P_comm hW, Submodule.starProjection_apply]; rfl
theorem mem_Zc_of_casimirActsByScalar {σ : UnitaryContinuousRep G} {c : ℝ} (hc : S.CasimirActsByScalar σ c) (v : σ.E) : v ∈ SmoothVectorEstimates.WeakCasimirEigenspace S σ c := fun u => by
  have := hc u.1 u.2
  rw [show (SmoothVectorEstimates.CasimirOnSmoothVectors S σ u).1 = (c : ℂ) • u.1 by rw [SmoothVectorEstimates.Cas_coe]; exact this, inner_smul_left, inner_smul_right,
    Complex.conj_ofReal]
theorem coe_mem_Zc_of_subrep {c : ℝ} {v : W} (hv : v ∈ SmoothVectorEstimates.WeakCasimirEigenspace S (π.sub hW) c) : (v : π.E) ∈ SmoothVectorEstimates.WeakCasimirEigenspace S π c := fun u => by
  haveI := hW.hop
  have hPu := smooth_projection hW u.2
  have e1 := hv ⟨_, hPu⟩
  have e2 : ((SmoothVectorEstimates.CasimirOnSmoothVectors S (π.sub hW) ⟨_, hPu⟩).1 : π.E) = W.starProjection (SmoothVectorEstimates.CasimirOnSmoothVectors S π u).1 := by
    rw [← casE_eq_casimir hPu, coe_casE_subrep hW hPu, ← casE_eq_casimir u.2]
    exact casimirApply_map_of_equivariant W.starProjection (fun x v => P_comm hW x v) u.2
  rw [Submodule.coe_inner, e2, Submodule.coe_inner] at e1
  have hvv : W.starProjection (v : π.E) = v := W.starProjection_eq_self_iff.2 v.2
  calc ⟪(SmoothVectorEstimates.CasimirOnSmoothVectors S π u).1, (v : π.E)⟫_ℂ = ⟪W.starProjection (SmoothVectorEstimates.CasimirOnSmoothVectors S π u).1, (v : π.E)⟫_ℂ := by
        rw [Submodule.inner_starProjection_left_eq_right, hvv]
    _ = ⟪(W.orthogonalProjectionOnto u.1 : π.E), ((c : ℂ) • v : W)⟫_ℂ := e1
    _ = ⟪u.1, (c : ℂ) • (v : π.E)⟫_ℂ := by
        rw [← Submodule.starProjection_apply, Submodule.inner_starProjection_left_eq_right, Submodule.coe_smul,
          map_smul, hvv]

section twist
variable {π : UnitaryContinuousRep G} {V : Submodule ℂ π.E} (hV : π.IsClosedInvariant V) (M : π.E →L[ℂ] π.E) (hMV : ∀ v ∈ V, M v ∈ V)
def RestrictToInvariantSubspace : (π.sub hV).E →L[ℂ] (π.sub hV).E := (M ∘L V.subtypeL).codRestrict V fun v => hMV v.1 v.2
theorem coe_restrictToInvariantSubspace (v : V) : (RestrictToInvariantSubspace hV M hMV v : π.E) = M v := rfl
theorem restrictToInvariantSubspace_twisted_equivariant (htw : ∀ x v, M (π.ρ x v) = π.ρ (S.θ x) (M v)) (x : G) (v : (π.sub hV).E) :
    RestrictToInvariantSubspace hV M hMV ((π.sub hV).ρ x v) = (π.sub hV).ρ (S.θ x) (RestrictToInvariantSubspace hV M hMV v) := Subtype.ext (htw x v.1)
variable (μ : Measure G) {φ : G → ℂ} (hφ : Integrable φ μ)
theorem opV (v : V) : ((π.sub hV).op μ hφ v : π.E) = π.op μ hφ v := by
  haveI := hV.1.completeSpace_coe
  exact (V.subtypeL.integral_comp_comm ((π.sub hV).op_int hφ v)).symm
include hV in
theorem op_mem_invariantSubspace {v} (hv : v ∈ V) : π.op μ hφ v ∈ V := by
  rw [← opV hV μ hφ ⟨v, hv⟩]; exact Subtype.property _
theorem restrict_eq : (haveI := hV.hop; V.orthogonalProjectionOnto ∘L (M ∘L π.op μ hφ) ∘L V.subtypeL) =
    RestrictToInvariantSubspace hV M hMV ∘L (π.sub hV).op μ hφ := by
  haveI := hV.hop
  ext v
  simp only [ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply]
  rw [coe_restrictToInvariantSubspace, opV hV μ hφ]
  have hm : M (π.op μ hφ v) ∈ V := hMV _ (op_mem_invariantSubspace hV μ hφ v.2)
  rw [show M (π.op μ hφ v) = ((⟨_, hm⟩ : V) : π.E) from rfl, Submodule.orthogonalProjectionOnto_mem_subspace_eq_self]
end twist
end UnitaryBaseChange.HarmonicModuleAction
end
end
section
open MeasureTheory Filter Topology
open LocalHarmonicAnalysis SimpleTraceFormula
open scoped InnerProductSpace
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
noncomputable section
namespace UnitaryBaseChange.HarmonicModuleAction
variable {G A ι κ Gf : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [SimpleTraceFormula.LG G]
  [NormedRing A] [NormedAlgebra ℝ A] [FiniteDimensional ℝ A] [Fintype ι] [LinearOrder ι] [Fintype κ] [DecidableEq κ]
  [Group Gf] [TopologicalSpace Gf] [MeasurableSpace Gf] [SimpleTraceFormula.LG Gf] (g : Glob G Gf) {S : Sym G A ι κ}
  {δ : Type} [Fintype δ] [DecidableEq δ] (w : S.CoefficientSystem δ)
def FixedVectorsOrthogonalToEigenspace (U : Subgroup Gf) : Submodule ℂ g.π.E := (Y g w)ᗮ ⊓ LevelFixedVectors₄ g U
theorem CI_RU (U : Subgroup Gf) : g.π1.IsClosedInvariant (FixedVectorsOrthogonalToEigenspace g w U) :=
  ⟨by rw [FixedVectorsOrthogonalToEigenspace, Submodule.coe_inf]; exact (Submodule.isClosed_orthogonal _).inter (CI_FU g U).1,
   fun x v hv => ⟨j1_mem_orthogonal_Y g w x hv.1, (CI_FU g U).2 x v hv.2⟩⟩
theorem projection_Y_mem_FU (U : Subgroup Gf) {v} (hv : v ∈ LevelFixedVectors₄ g U) : (haveI := (Y_ci g w).hop; (Y g w).starProjection v) ∈ LevelFixedVectors₄ g U :=
  fun u hu => by
  haveI := (Y_ci g w).hop
  rw [← proj_comm (Y g w) (g.π.ρ (g.j2 u)) (fun v hv => Y_j2 g w u hv)
    (fun v hv => by rw [symm_eq, ← map_inv]; exact Y_j2 g w _ hv), hv u hu]
theorem decomp (U : Subgroup Gf) (v : g.π.E) :
    (LevelFixedVectors₄ g U).starProjection v = (haveI := (CI_WU g w U).hop; (FixedWeakEigenspace g w U).starProjection v) +
      (haveI := (CI_RU g w U).hop; (FixedVectorsOrthogonalToEigenspace g w U).starProjection v) := by
  haveI := (Y_ci g w).hop; haveI := (CI_WU g w U).hop; haveI := (CI_RU g w U).hop
  set u := (LevelFixedVectors₄ g U).starProjection v
  have hu : u ∈ LevelFixedVectors₄ g U := (LevelFixedVectors₄ g U).starProjection_apply_mem v
  have hvu : ∀ z ∈ LevelFixedVectors₄ g U, ⟪v - u, z⟫_ℂ = 0 := fun z hz => (LevelFixedVectors₄ g U).starProjection_inner_eq_zero v z hz
  have e1 : (FixedWeakEigenspace g w U).starProjection v = (Y g w).starProjection u := by
    refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero ⟨(Y g w).starProjection_apply_mem u, projection_Y_mem_FU g w U hu⟩
      fun z hz => ?_
    rw [show v - (Y g w).starProjection u = (v - u) + (u - (Y g w).starProjection u) by abel, inner_add_left,
      hvu z hz.2, (Y g w).starProjection_inner_eq_zero u z hz.1, add_zero]
  have e2 : (FixedVectorsOrthogonalToEigenspace g w U).starProjection v = u - (Y g w).starProjection u := by
    refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero ⟨(Y g w).sub_starProjection_mem_orthogonal u,
      sub_mem hu (projection_Y_mem_FU g w U hu)⟩ fun z hz => ?_
    rw [show v - (u - (Y g w).starProjection u) = (v - u) + (Y g w).starProjection u by abel, inner_add_left,
      hvu z hz.2, zero_add]
    exact Submodule.inner_right_of_mem_orthogonal ((Y g w).starProjection_apply_mem u) hz.1
  rw [e1, e2]; abel

section spec
variable (N : TraceCalculus) (hdec : EulerPoincareDecomposition) {U : Subgroup Gf} (hUo : IsOpen (U : Set Gf)) {Φ : G → Matrix (Finset ι) (Finset ι) ℝ}
  (hsp : ∀ (π : UnitaryContinuousRep G) (c : ℝ), S.CasimirActsByScalar π c → FiniteDimensional ℂ (w.RelativeLieCochains π) →
    (∀ x ∈ w.RelativeLieCochains π, ∀ p, S.SmV π (x p)) ∧ (c = w.cas → ∀ x ∈ w.RelativeLieCochains π, w.d π x = 0) ∧ (w.RelativeLieCochains π ≠ ⊥ → c ≤ w.cas) ∧
    ∀ (h : Integrable (w.φ Φ) g.μG) (M : π.E →L[ℂ] π.E), (∀ x v, M (π.ρ x v) = π.ρ (S.θ x) (M v)) →
      ∃ hM : ∀ x ∈ w.RelativeLieCochains π, w.sθ M.toLinearMap x ∈ w.RelativeLieCochains π, FTr (M ∘L π.op g.μG h).toLinearMap
        (if c = w.cas then LinearMap.trace ℂ _ ((w.sθ M.toLinearMap).restrict hM) else 0))
  (hφi : Integrable (w.φ Φ) g.μG) (Mf : g.π.E →L[ℂ] g.π.E)
  (htw : ∀ x v, Mf (g.π1.ρ x v) = g.π1.ρ (S.θ x) (Mf v))
  (hMY : ∀ v ∈ Y g w, Mf v ∈ Y g w) (hMYo : ∀ v ∈ (Y g w)ᗮ, Mf v ∈ (Y g w)ᗮ) (hMU : ∀ v ∈ LevelFixedVectors₄ g U, Mf v ∈ LevelFixedVectors₄ g U)
include N hdec hUo hsp htw hMYo
theorem trR (hφc : Continuous (w.φ Φ)) (hφs : HasCompactSupport (w.φ Φ)) {cR : ℂ}
    (hcR : HasTr (RestrictToInvariantSubspace (CI_RU g w U) Mf (fun v hv => ⟨hMYo v hv.1, hMU v hv.2⟩) ∘L
      (g.π1.sub (CI_RU g w U)).op g.μG hφi) cR) : cR = 0 := by
  have := g.hG
  set hR := CI_RU g w U
  set σ := g.π1.sub hR
  haveI : CompleteSpace σ.E := σ.cpl
  set MR := RestrictToInvariantSubspace hR Mf (fun v hv => ⟨hMYo v hv.1, hMU v hv.2⟩)
  have twR := restrictToInvariantSubspace_twisted_equivariant hR Mf (fun v hv => ⟨hMYo v hv.1, hMU v hv.2⟩) htw
  have hc : ∀ (a : G → ℂ) (h : Integrable a g.μG), Continuous a → HasCompactSupport a →
      IsCompactOperator (σ.op g.μG h) := fun a h hc hs => isCompactOperator_sub_op g U hUo hR inf_le_right h hc hs
  obtain ⟨Z, hZ, cm, -, horth, hdense, hcas, hfd, hinv, -⟩ :=
    (hdec G A ι κ S g.μG inferInstance inferInstance).1 σ hc
  haveI inst : ∀ m, (Z m).HasOrthogonalProjection := fun m => (hZ m).hop
  haveI : ∀ m, CompleteSpace (Z m) := fun m => (hZ m).1.completeSpace_coe
  obtain ⟨huniq, -, hcyc, -, -, -, -, -⟩ := N σ.E
  have ht : ∀ m, HasTr ((Z m).starProjection * (MR ∘L σ.op g.μG hφi)) 0 := fun m => by
    have hMZ := hinv m MR (Or.inl twR)
    obtain ⟨-, -, -, h4⟩ := hsp (σ.sub (hZ m)) (cm m) (hcas m) (hfd m δ w)
    obtain ⟨hM, hF⟩ := h4 hφi (RestrictToInvariantSubspace (hZ m) MR hMZ) (restrictToInvariantSubspace_twisted_equivariant (hZ m) MR hMZ twR)
    have v0 : (if cm m = w.cas then LinearMap.trace ℂ _ ((w.sθ (RestrictToInvariantSubspace (hZ m) MR hMZ).toLinearMap).restrict hM) else 0)
        = 0 := by
      split_ifs with h
      · have hbot : ∀ v : Z m, v = 0 := fun v => by
          have h1 := coe_mem_Zc_of_subrep hR (coe_mem_Zc_of_subrep (hZ m) (mem_Zc_of_casimirActsByScalar (h ▸ hcas m) v))
          have h2 : ((v : σ.E) : g.π.E) ∈ (Y g w)ᗮ := (v : σ.E).2.1
          exact Subtype.ext (Subtype.ext (by
            simpa using (Submodule.mem_orthogonal _ _).1 h2 _ h1 |> fun e => inner_self_eq_zero.1 e))
        haveI : Subsingleton (Finset ι × δ → (σ.sub (hZ m)).E) := ⟨fun a b => funext fun p => by
          rw [hbot (a p), hbot (b p)]⟩
        haveI : Subsingleton (w.RelativeLieCochains (σ.sub (hZ m))) := ⟨fun a b => Subtype.ext (Subsingleton.elim _ _)⟩
        rw [Subsingleton.elim ((w.sθ (RestrictToInvariantSubspace (hZ m) MR hMZ).toLinearMap).restrict hM) 0, map_zero]
      · rfl
    rw [v0] at hF
    have h0 := tr_up N (hasTr_of_fTr N hF)
    rw [← restrict_eq (hZ m) MR hMZ g.μG hφi] at h0
    have e : (Z m).subtypeL ∘L ((Z m).orthogonalProjectionOnto ∘L (MR ∘L σ.op g.μG hφi) ∘L (Z m).subtypeL) ∘L
        (Z m).orthogonalProjectionOnto = (MR ∘L σ.op g.μG hφi) * (Z m).starProjection := by
      ext v
      have hm : MR (σ.op g.μG hφi ((Z m).orthogonalProjectionOnto v)) ∈ Z m :=
        hMZ _ (op_mem_invariantSubspace (hZ m) g.μG hφi ((Z m).orthogonalProjectionOnto v).2)
      simp only [ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply, ContinuousLinearMap.mul_apply,
        Submodule.starProjection_apply]
      rw [show MR (σ.op g.μG hφi ((Z m).orthogonalProjectionOnto v)) = ((⟨_, hm⟩ : Z m) : σ.E) from rfl,
        Submodule.orthogonalProjectionOnto_mem_subspace_eq_self]
    rw [e] at h0
    obtain ⟨c', h1, h2⟩ := hcyc _ (Z m).starProjection cR hcR
    rwa [huniq _ _ _ h2 h0] at h1
  have := lim_tr horth N hdense _ hcR (fun _ => 0) ht
  simp only [Finset.sum_const_zero] at this
  exact (tendsto_nhds_unique tendsto_const_nhds this).symm
end spec
end UnitaryBaseChange.HarmonicModuleAction
end
end
section
open MeasureTheory Filter Topology
open LocalHarmonicAnalysis SimpleTraceFormula
open scoped InnerProductSpace
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
noncomputable section
namespace UnitaryBaseChange.HarmonicModuleAction
variable {G A ι κ Gf : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [SimpleTraceFormula.LG G]
  [NormedRing A] [NormedAlgebra ℝ A] [FiniteDimensional ℝ A] [Fintype ι] [LinearOrder ι] [Fintype κ] [DecidableEq κ]
  [Group Gf] [TopologicalSpace Gf] [MeasurableSpace Gf] [SimpleTraceFormula.LG Gf] (g : Glob G Gf) {S : Sym G A ι κ}
  {δ : Type} [Fintype δ] [DecidableEq δ] (w : S.CoefficientSystem δ)
variable (N : TraceCalculus) (hdec : EulerPoincareDecomposition) {U : Subgroup Gf} (hUo : IsOpen (U : Set Gf)) {Φ : G → Matrix (Finset ι) (Finset ι) ℝ}
  (hsp : ∀ (π : UnitaryContinuousRep G) (c : ℝ), S.CasimirActsByScalar π c → FiniteDimensional ℂ (w.RelativeLieCochains π) →
    (∀ x ∈ w.RelativeLieCochains π, ∀ p, S.SmV π (x p)) ∧ (c = w.cas → ∀ x ∈ w.RelativeLieCochains π, w.d π x = 0) ∧ (w.RelativeLieCochains π ≠ ⊥ → c ≤ w.cas) ∧
    ∀ (h : Integrable (w.φ Φ) g.μG) (M : π.E →L[ℂ] π.E), (∀ x v, M (π.ρ x v) = π.ρ (S.θ x) (M v)) →
      ∃ hM : ∀ x ∈ w.RelativeLieCochains π, w.sθ M.toLinearMap x ∈ w.RelativeLieCochains π, FTr (M ∘L π.op g.μG h).toLinearMap
        (if c = w.cas then LinearMap.trace ℂ _ ((w.sθ M.toLinearMap).restrict hM) else 0))
  (hφi : Integrable (w.φ Φ) g.μG) (Mf : g.π.E →L[ℂ] g.π.E)
  (htw : ∀ x v, Mf (g.π1.ρ x v) = g.π1.ρ (S.θ x) (Mf v))
  (hMY : ∀ v ∈ Y g w, Mf v ∈ Y g w) (hMYo : ∀ v ∈ (Y g w)ᗮ, Mf v ∈ (Y g w)ᗮ) (hMU : ∀ v ∈ LevelFixedVectors₄ g U, Mf v ∈ LevelFixedVectors₄ g U)
include N hdec hUo hsp htw hMYo
theorem trace_restrict_levelFixed (hφc : Continuous (w.φ Φ)) (hφs : HasCompactSupport (w.φ Φ)) {c : ℂ}
    (hT : HasTr (Mf ∘L g.π1.op g.μG hφi ∘L (LevelFixedVectors₄ g U).starProjection) c) :
    c = LinearMap.trace ℂ (w.RelativeLieCochains (g.π1.sub (CI_WU g w U)))
      ((w.sθ (RestrictToInvariantSubspace (CI_WU g w U) Mf fun v hv => ⟨hMY v hv.1, hMU v hv.2⟩).toLinearMap).restrict
        (SmoothVectorEstimates.sθ_mem w (restrictToInvariantSubspace_twisted_equivariant (CI_WU g w U) Mf (fun v hv => ⟨hMY v hv.1, hMU v hv.2⟩) htw))) := by
  have := g.hG
  obtain ⟨huniq, hlin, -, -, -, -, -, hlast⟩ := N g.π.E
  set hW := CI_WU g w U
  set hR := CI_RU g w U
  haveI := hW.hop; haveI := hR.hop
  haveI : CompleteSpace (FixedWeakEigenspace g w U) := hW.1.completeSpace_coe
  haveI : CompleteSpace (FixedVectorsOrthogonalToEigenspace g w U) := hR.1.completeSpace_coe
  have hMW : ∀ v ∈ FixedWeakEigenspace g w U, Mf v ∈ FixedWeakEigenspace g w U := fun v hv => ⟨hMY v hv.1, hMU v hv.2⟩
  have hMR : ∀ v ∈ FixedVectorsOrthogonalToEigenspace g w U, Mf v ∈ FixedVectorsOrthogonalToEigenspace g w U := fun v hv => ⟨hMYo v hv.1, hMU v hv.2⟩
  set A1 := g.π1.op g.μG hφi
  have back : ∀ {K : Submodule ℂ g.π.E} [K.HasOrthogonalProjection] {x}, x ∈ K → ((K.orthogonalProjectionOnto x : K) : g.π.E) = x :=
    fun {K} _ {x} hx => by rw [← Submodule.starProjection_apply]; exact K.starProjection_eq_self_iff.2 hx
  have split : Mf ∘L A1 ∘L (LevelFixedVectors₄ g U).starProjection =
      (FixedWeakEigenspace g w U).subtypeL ∘L ((FixedWeakEigenspace g w U).orthogonalProjectionOnto ∘L (Mf ∘L A1) ∘L (FixedWeakEigenspace g w U).subtypeL) ∘L
        (FixedWeakEigenspace g w U).orthogonalProjectionOnto +
      (FixedVectorsOrthogonalToEigenspace g w U).subtypeL ∘L ((FixedVectorsOrthogonalToEigenspace g w U).orthogonalProjectionOnto ∘L (Mf ∘L A1) ∘L (FixedVectorsOrthogonalToEigenspace g w U).subtypeL) ∘L
        (FixedVectorsOrthogonalToEigenspace g w U).orthogonalProjectionOnto := by
    ext v
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply]
    rw [decomp g w U v, map_add, map_add, Submodule.starProjection_apply, Submodule.starProjection_apply]
    congr 1
    · exact (back (hMW _ (op_mem_invariantSubspace hW g.μG hφi ((FixedWeakEigenspace g w U).orthogonalProjectionOnto v).2))).symm
    · exact (back (hMR _ (op_mem_invariantSubspace hR g.μG hφi ((FixedVectorsOrthogonalToEigenspace g w U).orthogonalProjectionOnto v).2))).symm
  have fdW := SmoothVectorEstimates.Co_fd w g.μG (casSc g w hW inf_le_left) (compact_approxIdentity_subrep g hW S U hUo inf_le_right)
  obtain ⟨-, -, -, h4⟩ := hsp _ w.cas (casSc g w hW inf_le_left) fdW
  obtain ⟨hM', hF⟩ := h4 hφi (RestrictToInvariantSubspace hW Mf hMW) (restrictToInvariantSubspace_twisted_equivariant hW Mf hMW htw)
  rw [if_pos rfl] at hF
  have tW := hasTr_of_fTr N hF
  rw [← restrict_eq hW Mf hMW g.μG hφi] at tW
  have tW' := tr_up N tW
  obtain ⟨cR, hcR, -⟩ := hlast (FixedVectorsOrthogonalToEigenspace g w U) (FixedVectorsOrthogonalToEigenspace g w U).subtypeL (FixedVectorsOrthogonalToEigenspace g w U).orthogonalProjectionOnto _ c hT
  have eR : (FixedVectorsOrthogonalToEigenspace g w U).orthogonalProjectionOnto ∘L (Mf ∘L A1 ∘L (LevelFixedVectors₄ g U).starProjection) ∘L (FixedVectorsOrthogonalToEigenspace g w U).subtypeL =
      (FixedVectorsOrthogonalToEigenspace g w U).orthogonalProjectionOnto ∘L (Mf ∘L A1) ∘L (FixedVectorsOrthogonalToEigenspace g w U).subtypeL := by
    ext v
    simp only [ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply]
    rw [(LevelFixedVectors₄ g U).starProjection_eq_self_iff.2 v.2.2]
  rw [eR] at hcR
  have tR := hcR
  rw [restrict_eq hR Mf hMR g.μG hφi] at tR
  have c0 := trR g w N hdec hUo hsp hφi Mf htw hMYo hMU hφc hφs tR
  rw [c0] at hcR
  have tR' := tr_up N hcR
  have := hlin _ _ _ _ 1 tW' tR'
  rw [one_smul, one_mul, add_zero, ← split] at this
  exact huniq _ _ _ hT this
end UnitaryBaseChange.HarmonicModuleAction
end
end
section
open MeasureTheory Filter Topology
open LocalHarmonicAnalysis SimpleTraceFormula
open scoped InnerProductSpace Kronecker
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
noncomputable section
namespace UnitaryBaseChange.HarmonicModuleAction
variable {G A ι κ Gf : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [SimpleTraceFormula.LG G]
  [NormedRing A] [NormedAlgebra ℝ A] [FiniteDimensional ℝ A] [Fintype ι] [LinearOrder ι] [Fintype κ] [DecidableEq κ]
  [Group Gf] [TopologicalSpace Gf] [MeasurableSpace Gf] [SimpleTraceFormula.LG Gf] (g : Glob G Gf) {S : Sym G A ι κ}
  {δ : Type} [Fintype δ] [DecidableEq δ] (w : S.CoefficientSystem δ)
theorem unlift_mem {W : Submodule ℂ g.π.E} (hW : g.π1.IsClosedInvariant W) {x : Finset ι × δ → (g.π1.sub hW).E}
    (hx : x ∈ w.RelativeLieCochains (g.π1.sub hW)) : (fun p => (x p : g.π.E)) ∈ w.RelativeLieCochains g.π1 := (SmoothVectorEstimates.mem_Co w).2 fun k hk => funext fun p => by
  have := congrArg Subtype.val (congrFun ((SmoothVectorEstimates.mem_Co w).1 hx k hk) p)
  refine Eq.trans ?_ this
  show ∑ q, _ • _ = ((∑ q, _ • _ : W) : g.π.E)
  push_cast; rfl
variable (hEx : EulerPoincareExists) (hSp : EulerPoincareCasimirEigenvalue) (hId : EulerPoincareHomotopicToIdentity) (U : Subgroup Gf) (hUo : IsOpen (U : Set Gf))
def toCo : levelFixedHarmonicCochains g w U ≃ₗ[ℂ] w.RelativeLieCochains (g.π1.sub (CI_WU g w U)) where
  toFun c := ⟨fun p => ⟨c.1.1 p, (((mem_harmonicCochains g w).1 c.1.2).2 p).2.2, c.2 p⟩,
    lift_mem g w (CI_WU g w U) ((mem_harmonicCochains g w).1 c.1.2).1 _⟩
  invFun x := ⟨⟨fun p => (x.1 p).1, (char g w hEx hSp hId U hUo (unlift_mem g w (CI_WU g w U) x.2)
    fun p => (x.1 p).2).1⟩, fun p => (x.1 p).2.2⟩
  map_add' a b := rfl
  map_smul' z a := rfl
  left_inv c := rfl
  right_inv x := rfl

theorem fint {f : Gf → ℂ} (hf : IsLocallyConstantCompactSupport₂ f) : Integrable f g.μf := by have := g.hf; exact SimpleTraceFormula.SmoothConvolutionOperator.IsLocallyConstantCompactSupport.int hf
section trid
variable {g} {s₀ : G} {θf : Gf → Gf} {I₀ : g.π.E ≃ₗᵢ[ℂ] g.π.E} {f : Gf → ℂ} {U}
theorem M0_comp_Bf_mem_Y (hT : g.Th S s₀ θf) (hI : SimpleTraceFormula.IsCompositionOperator g.𝒩 g.hD g.θ I₀) (hf : IsLocallyConstantCompactSupport₂ f) {v} (hv : v ∈ Y g w) :
    (M0 s₀ I₀ ∘L SecondFactorIntegratedOperator g f) v ∈ Y g w :=
  M0_Y w hT hI (Bf_mem_of_isClosed_invariant (fint g hf) (Y_ci g w).1 (fun y v hv => Y_j2 g w y hv) hv)
theorem M0_Bf_mem_orthogonal (hT : g.Th S s₀ θf) (hI : SimpleTraceFormula.IsCompositionOperator g.𝒩 g.hD g.θ I₀) (hf : IsLocallyConstantCompactSupport₂ f) {v} (hv : v ∈ (Y g w)ᗮ) :
    (M0 s₀ I₀ ∘L SecondFactorIntegratedOperator g f) v ∈ (Y g w)ᗮ :=
  M0_mem_orthogonal_Y w hT hI (Bf_mem_of_isClosed_invariant (fint g hf) (Submodule.isClosed_orthogonal _) (fun y v hv => j2_mem_orthogonal_Y g w y hv) hv)
theorem M0_Bf_mem_FU (hT : g.Th S s₀ θf) (hI : SimpleTraceFormula.IsCompositionOperator g.𝒩 g.hD g.θ I₀) (hf : IsLocallyConstantCompactSupport₂ f) (hθU : ∀ u ∈ U, θf u ∈ U)
    (hL : ∀ u ∈ U, ∀ y, f (u * y) = f y) (v) : (M0 s₀ I₀ ∘L SecondFactorIntegratedOperator g f) v ∈ LevelFixedVectors₄ g U :=
  M0_mem_levelFixedVectors hT hI hθU fun u hu => rho_j2_Bf_of_left_invariant (fint g hf) hL hu v
theorem M0_comp_Bf_twisted_equivariant (hT : g.Th S s₀ θf) (hI : SimpleTraceFormula.IsCompositionOperator g.𝒩 g.hD g.θ I₀) (hf : IsLocallyConstantCompactSupport₂ f) (x : G) (v : g.π.E) :
    (M0 s₀ I₀ ∘L SecondFactorIntegratedOperator g f) (g.π1.ρ x v) = g.π1.ρ (S.θ x) ((M0 s₀ I₀ ∘L SecondFactorIntegratedOperator g f) v) := by
  show M0 s₀ I₀ (SecondFactorIntegratedOperator g f (g.π.ρ (g.j1 x) v)) = g.π.ρ (g.j1 (S.θ x)) (M0 s₀ I₀ (SecondFactorIntegratedOperator g f v))
  rw [Bf_rho_j1_comm (fint g hf)]; exact M0_tw hT hI x _
variable (hT : g.Th S s₀ θf) (hI : SimpleTraceFormula.IsCompositionOperator g.𝒩 g.hD g.θ I₀) (lg : HasCompactOpenSubgroupBasis Gf)
def HarmonicModuleOperator : Module.End ℂ (MM g w).Y := InvolutionOnHarmonicCochains w hT hI hEx hSp hId lg
include hUo in
theorem tr_id (hf : IsLocallyConstantCompactSupport₂ f) (hθU : ∀ u ∈ U, θf u ∈ U) (hL : ∀ u ∈ U, ∀ y, f (u * y) = f y) :
    finiteRankTrace₃ (HarmonicModuleOperator w hEx hSp hId hT hI lg * SimpleTraceFormula.opR g.μf (MM g w) f) =
    LinearMap.trace ℂ (w.RelativeLieCochains (g.π1.sub (CI_WU g w U)))
      ((w.sθ (RestrictToInvariantSubspace (CI_WU g w U) (M0 s₀ I₀ ∘L SecondFactorIntegratedOperator g f) fun v hv =>
        ⟨M0_comp_Bf_mem_Y w hT hI hf hv.1, M0_Bf_mem_FU hT hI hf hθU hL v⟩).toLinearMap).restrict
        (SmoothVectorEstimates.sθ_mem w (restrictToInvariantSubspace_twisted_equivariant (CI_WU g w U) _ (fun v hv => ⟨M0_comp_Bf_mem_Y w hT hI hf hv.1, M0_Bf_mem_FU hT hI hf hθU hL v⟩)
          (M0_comp_Bf_twisted_equivariant hT hI hf)))) := by
  set X := HarmonicModuleOperator w hEx hSp hId hT hI lg * SimpleTraceFormula.opR g.μf (MM g w) f
  have hX : ∀ c : HarmonicCochains g w, (X c).1 = w.sθ (M0 s₀ I₀ ∘L SecondFactorIntegratedOperator g f).toLinearMap c.1 := fun c => by
    have e : (SimpleTraceFormula.opR g.μf (MM g w) f c).1 = fun p => SecondFactorIntegratedOperator g f (c.1 p) :=
      funext fun p => harmonicActionIsCoordinatewise_holds g S w lg f hf c p
    show w.sθ (M0 s₀ I₀).toLinearMap (SimpleTraceFormula.opR g.μf (MM g w) f c).1 = _
    rw [e]; rfl
  have hXfix : ∀ c, X c ∈ levelFixedHarmonicCochains g w U := fun c p => by
    change ((show HarmonicCochains g w from X c) : Finset ι × δ → g.π.E) p ∈ LevelFixedVectors₄ g U
    rw [hX c]
    exact Submodule.sum_mem _ fun q _ => Submodule.smul_mem _ _ (M0_Bf_mem_FU hT hI hf hθU hL _)
  haveI := fd_fix g w hEx hSp hId U hUo
  rw [@SimpleTraceFormula.SmoothConvolutionOperator.finiteRankTrace_eq_trace_restrict₂ (MM g w).Y _ _ X (levelFixedHarmonicCochains g w U) this hXfix]
  refine (LinearMap.trace_conj' (R := ℂ) (M := levelFixedHarmonicCochains g w U) (N := w.RelativeLieCochains (g.π1.sub (CI_WU g w U))) _
    (toCo g w hEx hSp hId U hUo)).symm.trans ?_
  congr 1
  ext x p
  show ((show HarmonicCochains g w from X ((toCo g w hEx hSp hId U hUo).symm x).1) : Finset ι × δ → g.π.E) p = _
  rw [hX]
  show ∑ q, _ • (M0 s₀ I₀ ∘L SecondFactorIntegratedOperator g f) ((x.1 q).1) = ((∑ q, _ • _ : FixedWeakEigenspace g w U) : g.π.E)
  push_cast; rfl
end trid
end UnitaryBaseChange.HarmonicModuleAction
end
end
