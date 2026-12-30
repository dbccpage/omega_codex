import Gln.Functoriality.SmallRank.TraceFormula.UnitaryBaseChange.HarmonicModuleAction
import Gln.Functoriality.SmallRank.TraceFormula.UnitaryBaseChange.KernelConvolution
section
open MeasureTheory Filter Topology
open LocalHarmonicAnalysis SimpleTraceFormula
open scoped InnerProductSpace
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
noncomputable section
namespace TwistedTraceFormula.S
open UnitaryBaseChange UnitaryBaseChange.HarmonicModuleAction
variable {G A ι κ Gf : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [SimpleTraceFormula.LG G]
  [NormedRing A] [NormedAlgebra ℝ A] [FiniteDimensional ℝ A] [Fintype ι] [LinearOrder ι] [Fintype κ] [DecidableEq κ]
  [Group Gf] [TopologicalSpace Gf] [MeasurableSpace Gf] [SimpleTraceFormula.LG Gf] (g : Glob G Gf) {S : Sym G A ι κ}
  {δ : Type} [Fintype δ] [DecidableEq δ] (w : S.CoefficientSystem δ)
section spec
variable (N : TraceCalculus) (hdec : EulerPoincareDecomposition) {U : Subgroup Gf} (hUo : IsOpen (U : Set Gf)) {a : G → ℂ}
  (hsp : ∀ (π : UnitaryContinuousRep G) (c : ℝ), S.CasimirActsByScalar π c → FiniteDimensional ℂ (w.RelativeLieCochains π) →
    (∀ x ∈ w.RelativeLieCochains π, ∀ p, S.SmV π (x p)) ∧ (c = w.cas → ∀ x ∈ w.RelativeLieCochains π, w.d π x = 0) ∧ (w.RelativeLieCochains π ≠ ⊥ → c ≤ w.cas) ∧
    ∀ (h : Integrable (a) g.μG) (M : π.E →L[ℂ] π.E), (∀ x v, M (π.ρ x v) = π.ρ (S.θ x) (M v)) →
      ∃ hM : ∀ x ∈ w.RelativeLieCochains π, w.sθ M.toLinearMap x ∈ w.RelativeLieCochains π, FTr (M ∘L π.op g.μG h).toLinearMap
        (if c = w.cas then LinearMap.trace ℂ _ ((w.sθ M.toLinearMap).restrict hM) else 0))
  (hφi : Integrable (a) g.μG) (Mf : g.π.E →L[ℂ] g.π.E)
  (htw : ∀ x v, Mf (g.π1.ρ x v) = g.π1.ρ (S.θ x) (Mf v))
  (hMY : ∀ v ∈ Y g w, Mf v ∈ Y g w) (hMYo : ∀ v ∈ (Y g w)ᗮ, Mf v ∈ (Y g w)ᗮ) (hMU : ∀ v ∈ LevelFixedVectors₄ g U, Mf v ∈ LevelFixedVectors₄ g U)
include N hdec hUo hsp htw hMYo
theorem trace_orthogonal_eigenspace_eq_zero (hφc : Continuous (a)) (hφs : HasCompactSupport (a)) {cR : ℂ}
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
end TwistedTraceFormula.S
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
namespace TwistedTraceFormula.S
open UnitaryBaseChange UnitaryBaseChange.HarmonicModuleAction
variable {G A ι κ Gf : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [SimpleTraceFormula.LG G]
  [NormedRing A] [NormedAlgebra ℝ A] [FiniteDimensional ℝ A] [Fintype ι] [LinearOrder ι] [Fintype κ] [DecidableEq κ]
  [Group Gf] [TopologicalSpace Gf] [MeasurableSpace Gf] [SimpleTraceFormula.LG Gf] (g : Glob G Gf) {S : Sym G A ι κ}
  {δ : Type} [Fintype δ] [DecidableEq δ] (w : S.CoefficientSystem δ)
variable (N : TraceCalculus) (hdec : EulerPoincareDecomposition) {U : Subgroup Gf} (hUo : IsOpen (U : Set Gf)) {a : G → ℂ}
  (hsp : ∀ (π : UnitaryContinuousRep G) (c : ℝ), S.CasimirActsByScalar π c → FiniteDimensional ℂ (w.RelativeLieCochains π) →
    (∀ x ∈ w.RelativeLieCochains π, ∀ p, S.SmV π (x p)) ∧ (c = w.cas → ∀ x ∈ w.RelativeLieCochains π, w.d π x = 0) ∧ (w.RelativeLieCochains π ≠ ⊥ → c ≤ w.cas) ∧
    ∀ (h : Integrable (a) g.μG) (M : π.E →L[ℂ] π.E), (∀ x v, M (π.ρ x v) = π.ρ (S.θ x) (M v)) →
      ∃ hM : ∀ x ∈ w.RelativeLieCochains π, w.sθ M.toLinearMap x ∈ w.RelativeLieCochains π, FTr (M ∘L π.op g.μG h).toLinearMap
        (if c = w.cas then LinearMap.trace ℂ _ ((w.sθ M.toLinearMap).restrict hM) else 0))
  (hφi : Integrable (a) g.μG) (Mf : g.π.E →L[ℂ] g.π.E)
  (htw : ∀ x v, Mf (g.π1.ρ x v) = g.π1.ρ (S.θ x) (Mf v))
  (hMY : ∀ v ∈ Y g w, Mf v ∈ Y g w) (hMYo : ∀ v ∈ (Y g w)ᗮ, Mf v ∈ (Y g w)ᗮ) (hMU : ∀ v ∈ LevelFixedVectors₄ g U, Mf v ∈ LevelFixedVectors₄ g U)
include N hdec hUo hsp htw hMYo
theorem trace_scalar_test_eq_trace_restrict (hφc : Continuous (a)) (hφs : HasCompactSupport (a)) {c : ℂ}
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
  have c0 := trace_orthogonal_eigenspace_eq_zero g w N hdec hUo hsp hφi Mf htw hMYo hMU hφc hφs tR
  rw [c0] at hcR
  have tR' := tr_up N hcR
  have := hlin _ _ _ _ 1 tW' tR'
  rw [one_smul, one_mul, add_zero, ← split] at this
  exact huniq _ _ _ hT this
end TwistedTraceFormula.S
end
end
section
open MeasureTheory Filter Topology
open LocalHarmonicAnalysis SimpleTraceFormula
open scoped InnerProductSpace
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula.S
open UnitaryBaseChange UnitaryBaseChange.HarmonicModuleAction
variable {G A ι κ Gf : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [SimpleTraceFormula.LG G]
  [NormedRing A] [NormedAlgebra ℝ A] [FiniteDimensional ℝ A] [Fintype ι] [LinearOrder ι] [Fintype κ] [DecidableEq κ]
  [Group Gf] [TopologicalSpace Gf] [MeasurableSpace Gf] [SimpleTraceFormula.LG Gf] (g : Glob G Gf) {S : Sym G A ι κ}
  {δ : Type} [Fintype δ] [DecidableEq δ] (w : S.CoefficientSystem δ)
def TrA (μ : Measure G) (a : G → ℂ) : Prop := ∀ (π : UnitaryContinuousRep G) (c : ℝ), S.CasimirActsByScalar π c → FiniteDimensional ℂ (w.RelativeLieCochains π) →
  ∀ (h : Integrable a μ) (M : π.E →L[ℂ] π.E), (∀ x v, M (π.ρ x v) = π.ρ (S.θ x) (M v)) →
    ∃ hM : ∀ x ∈ w.RelativeLieCochains π, w.sθ M.toLinearMap x ∈ w.RelativeLieCochains π, FTr (M ∘L π.op μ h).toLinearMap
      (if c = w.cas then LinearMap.trace ℂ _ ((w.sθ M.toLinearMap).restrict hM) else 0)
theorem trM (hEx : EulerPoincareExists) (hSp : EulerPoincareCasimirEigenvalue) (hId : EulerPoincareHomotopicToIdentity) (hDec : EulerPoincareDecomposition) (lg : HasCompactOpenSubgroupBasis Gf) {s₀ : G} {θf : Gf → Gf}
    {I₀ : g.π.E ≃ₗᵢ[ℂ] g.π.E} (hT : g.Th S s₀ θf) (hI : SimpleTraceFormula.IsCompositionOperator g.𝒩 g.hD g.θ I₀) {a : G → ℂ}
    (hac : Continuous a) (has : HasCompactSupport a) (hφi : Integrable a g.μG) (hA : TrA w g.μG a) {f : Gf → ℂ} (hf : IsLocallyConstantCompactSupport₂ f) {t : ℂ}
    (ht : HasTr ((M0 s₀ I₀ ∘L SecondFactorIntegratedOperator g f) ∘L g.π1.op g.μG hφi) t) :
    t = finiteRankTrace₃ (HarmonicModuleOperator w hEx hSp hId hT hI lg * SimpleTraceFormula.opR g.μf (MM g w) f) := by
  have := g.hG; have := g.hf
  obtain ⟨Vsp, hVso, hKVs, hVsp⟩ := hSp hId G A ι κ S g.μG inferInstance inferInstance
  obtain ⟨Φ, hΦ, hsupp⟩ := (hEx G A ι κ S g.μG inferInstance inferInstance).1 Vsp hVso hKVs
  have hsp : ∀ (π : UnitaryContinuousRep G) (c : ℝ), S.CasimirActsByScalar π c → FiniteDimensional ℂ (w.RelativeLieCochains π) →
      (∀ x ∈ w.RelativeLieCochains π, ∀ p, S.SmV π (x p)) ∧ (c = w.cas → ∀ x ∈ w.RelativeLieCochains π, w.d π x = 0) ∧ (w.RelativeLieCochains π ≠ ⊥ → c ≤ w.cas) ∧
      ∀ (h : Integrable a g.μG) (M : π.E →L[ℂ] π.E), (∀ x v, M (π.ρ x v) = π.ρ (S.θ x) (M v)) →
        ∃ hM : ∀ x ∈ w.RelativeLieCochains π, w.sθ M.toLinearMap x ∈ w.RelativeLieCochains π, FTr (M ∘L π.op g.μG h).toLinearMap
          (if c = w.cas then LinearMap.trace ℂ _ ((w.sθ M.toLinearMap).restrict hM) else 0) :=
    fun π c hc hfd => ⟨(hVsp Φ hΦ hsupp δ w π c hc hfd).1, (hVsp Φ hΦ hsupp δ w π c hc hfd).2.1,
      (hVsp Φ hΦ hsupp δ w π c hc hfd).2.2.1, hA π c hc hfd⟩
  obtain ⟨U, hUo, hθU, hL⟩ := exU hT lg hf
  have hr : ∀ v, ((M0 s₀ I₀ ∘L SecondFactorIntegratedOperator g f) ∘L g.π1.op g.μG hφi) v ∈ LevelFixedVectors₄ g U := fun v => M0_Bf_mem_FU hT hI hf hθU hL _
  haveI : CompleteSpace (LevelFixedVectors₄ g U) := (isClosed_FU g U).completeSpace_coe
  have h2 := tr_up SimpleTraceFormula.traceCalculus_holds (tr_down SimpleTraceFormula.traceCalculus_holds ht hr)
  have e : (LevelFixedVectors₄ g U).subtypeL ∘L ((LevelFixedVectors₄ g U).orthogonalProjectionOnto ∘L ((M0 s₀ I₀ ∘L SecondFactorIntegratedOperator g f) ∘L g.π1.op g.μG hφi) ∘L
      (LevelFixedVectors₄ g U).subtypeL) ∘L (LevelFixedVectors₄ g U).orthogonalProjectionOnto =
      (M0 s₀ I₀ ∘L SecondFactorIntegratedOperator g f) ∘L g.π1.op g.μG hφi ∘L (LevelFixedVectors₄ g U).starProjection := by
    ext v
    simp only [ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply]
    exact (LevelFixedVectors₄ g U).starProjection_eq_self_iff.2 (M0_Bf_mem_FU hT hI hf hθU hL _)
  rw [e] at h2
  have c1 := trace_scalar_test_eq_trace_restrict g w SimpleTraceFormula.traceCalculus_holds hDec hUo hsp hφi (M0 s₀ I₀ ∘L SecondFactorIntegratedOperator g f) (M0_comp_Bf_twisted_equivariant hT hI hf)
    (fun v hv => M0_comp_Bf_mem_Y w hT hI hf hv) (fun v hv => M0_Bf_mem_orthogonal w hT hI hf hv) (fun v _ => M0_Bf_mem_FU hT hI hf hθU hL v)
    hac has h2
  rw [c1, tr_id w hEx hSp hId hUo hT hI lg hf hθU hL]
end TwistedTraceFormula.S
end
end
section
open MeasureTheory Filter Topology
open LocalHarmonicAnalysis SimpleTraceFormula
open scoped InnerProductSpace
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula.S
open UnitaryBaseChange UnitaryBaseChange.HarmonicModuleAction
variable {G A ι κ Gf : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [SimpleTraceFormula.LG G]
  [NormedRing A] [NormedAlgebra ℝ A] [FiniteDimensional ℝ A] [Fintype ι] [LinearOrder ι] [Fintype κ] [DecidableEq κ]
  [Group Gf] [TopologicalSpace Gf] [MeasurableSpace Gf] [SimpleTraceFormula.LG Gf] (g : Glob G Gf) {S : Sym G A ι κ}
  {δ : Type} [Fintype δ] [DecidableEq δ] (w : S.CoefficientSystem δ)
theorem opR_apply_eq_op_of_isHarm {s₀ : G} {M : AutomorphicComparison.Rp Gf} {i : M.Y →ₗ[ℂ] (Finset ι × δ → g.π.E)} {I : Module.End ℂ M.Y}
    (hH : IsHarm g w s₀ M i I) {f : Gf → ℂ} (hf : IsLocallyConstantCompactSupport₂ f) (y : M.Y) (p : Finset ι × δ) :
    i (SimpleTraceFormula.opR g.μf M f y) p = SimpleTraceFormula.Op (π2 g) g.μf f (i y p) := by
  haveI := g.hf
  have hfi : Integrable f g.μf := SimpleTraceFormula.SmoothConvolutionOperator.IsLocallyConstantCompactSupport.int hf
  refine ext_inner_left ℂ fun u => ?_
  let l : M.Y →ₗ[ℂ] ℂ := (innerSL ℂ u).toLinearMap ∘ₗ (LinearMap.proj p) ∘ₗ i
  have h1 := SimpleTraceFormula.SmoothConvolutionOperator.isOp (μ := g.μf) (ρ := M) hH.hm.1 hf l y
  have e1 : l (SimpleTraceFormula.opR g.μf M f y) = ⟪u, i (SimpleTraceFormula.opR g.μf M f y) p⟫_ℂ := rfl
  refine e1.symm.trans (h1.trans ?_)
  simp only [SimpleTraceFormula.Op, dif_pos hfi, UnitaryContinuousRep.op, LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk]
  rw [← integral_inner ((π2 g).op_int hfi (i y p))]
  refine integral_congr_ae (.of_forall fun x => ?_)
  simp only [inner_smul_right]
  show f x * ⟪u, i (M.π x y) p⟫_ℂ = f x * ⟪u, g.π.ρ (g.j2 x) (i y p)⟫_ℂ
  rw [hH.eqv]
set_option maxHeartbeats 1000000 in
theorem finiteRankTrace_eq_of_intertwiner (hEx : EulerPoincareExists) (hSp : EulerPoincareCasimirEigenvalue) (hId : EulerPoincareHomotopicToIdentity) (lg : HasCompactOpenSubgroupBasis Gf) {s₀ : G} {θf : Gf → Gf}
    {I₀ : g.π.E ≃ₗᵢ[ℂ] g.π.E} (hT : g.Th S s₀ θf) (hI : SimpleTraceFormula.IsCompositionOperator g.𝒩 g.hD g.θ I₀) {M : AutomorphicComparison.Rp Gf}
    {i : M.Y →ₗ[ℂ] (Finset ι × δ → g.π.E)} {I : Module.End ℂ M.Y} (hH : IsHarm g w s₀ M i I)
    (hact : ∀ y, i (I y) = w.sθ (I₀.toLinearEquiv.toLinearMap ∘ₗ (g.π.ρ (g.j1 s₀)).toLinearEquiv.toLinearMap) (i y))
    {f : Gf → ℂ} (hf : IsLocallyConstantCompactSupport₂ f) :
    finiteRankTrace₃ (I * SimpleTraceFormula.opR g.μf M f) = finiteRankTrace₃ (HarmonicModuleOperator w hEx hSp hId hT hI lg * SimpleTraceFormula.opR g.μf (MM g w) f) := by
  have hmem : ∀ y, i y ∈ HarmonicCochains g w := fun y => (hH.range (i y)).1 ⟨y, rfl⟩
  let e : M.Y ≃ₗ[ℂ] HarmonicCochains g w := LinearEquiv.ofBijective (LinearMap.codRestrict (HarmonicCochains g w) i hmem)
    ⟨fun a b h => hH.inj (congrArg Subtype.val h), fun c => by
      obtain ⟨y, hy⟩ := (hH.range c.1).2 c.2
      exact ⟨y, Subtype.ext hy⟩⟩
  refine SimpleTraceFormula.SmoothConvolutionOperator.finiteRankTrace_conj e fun y => Subtype.ext ?_
  have hc : i (SimpleTraceFormula.opR g.μf M f y) = (SimpleTraceFormula.opR g.μf (MM g w) f (e y)).1 := funext fun p => by
    rw [opR_apply_eq_op_of_isHarm g w hH hf y p]
    exact (harmonicActionIsCoordinatewise_holds g S w lg f hf (e y) p).symm
  have hN : (M0 s₀ I₀).toLinearMap = I₀.toLinearEquiv.toLinearMap ∘ₗ (g.π.ρ (g.j1 s₀)).toLinearEquiv.toLinearMap := rfl
  refine (hact _).trans ?_
  rw [hc, ← hN]
  exact (IM_ap w hT hI hEx hSp hId lg _).symm
end TwistedTraceFormula.S
end
end
