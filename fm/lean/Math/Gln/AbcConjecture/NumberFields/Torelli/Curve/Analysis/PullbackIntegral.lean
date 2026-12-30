import Gln.AbcConjecture.NumberFields.Torelli.Curve.Corollaries

noncomputable section
namespace AbcNumberFields.Torelli
open Complex MeasureTheory Set Filter Function
open scoped Topology ComplexConjugate

namespace SurfaceIsoIntegrals

private theorem integrableAtFilter_congr_of_eqOn {f g : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U)
    (e : EqOn f g U) {z : ℂ} (hz : z ∈ U) :
    IntegrableAtFilter f (𝓝 z) ↔ IntegrableAtFilter g (𝓝 z) := by
  have key : ∀ {f g : ℂ → ℂ}, EqOn f g U → IntegrableAtFilter f (𝓝 z) →
      IntegrableAtFilter g (𝓝 z) := by
    rintro f g e ⟨s, hs, hi⟩
    refine ⟨interior s ∩ U, inter_mem (interior_mem_nhds.2 hs) (hU.mem_nhds hz), ?_⟩
    exact (hi.mono_set (inter_subset_left.trans interior_subset)).congr_fun
      (e.mono inter_subset_right) (isOpen_interior.inter hU).measurableSet
  exact ⟨key e, key e.symm⟩

private theorem integrableAtFilter_pull_iff {S : Surf} {ψ : ℂ → S.C} {U : Set ℂ}
    (hψ : S.Param ψ U) {z : ℂ} (hz : z ∈ U) (h : S.C → ℂ) :
    IntegrableAtFilter (S.pull 1 1 h ψ) (𝓝 z) ↔
      IntegrableAtFilter (S.dens h) (𝓝 (ψ z)) S.area := by
  constructor
  · rintro ⟨s, hs, hi⟩
    have hV : IsOpen (interior s ∩ U) := isOpen_interior.inter hψ.isOpen
    refine ⟨ψ '' (interior s ∩ U), ?_, ?_⟩
    · exact (hψ.mono hV inter_subset_right).isOpen_image.mem_nhds
        ⟨z, ⟨mem_interior_iff_mem_nhds.2 hs, hz⟩, rfl⟩
    · exact (hψ.integrableOn_iff hV.measurableSet inter_subset_right h).2
        (hi.mono_set (inter_subset_left.trans interior_subset))
  · rintro ⟨t, ht, hi⟩
    have hV : IsOpen (U ∩ ψ ⁻¹' interior t) :=
      hψ.cont.isOpen_inter_preimage hψ.isOpen isOpen_interior
    refine ⟨U ∩ ψ ⁻¹' interior t, hV.mem_nhds ⟨hz, mem_interior_iff_mem_nhds.2 ht⟩, ?_⟩
    refine (hψ.integrableOn_iff hV.measurableSet inter_subset_left h).1 (hi.mono_set ?_)
    rintro _ ⟨w, hw, rfl⟩
    exact interior_subset hw.2

private theorem intble_iff_integrableAtFilter_dens {S : Surf} (h : S.C → ℂ) :
    S.AreaIntegrable h ↔ ∀ P, IntegrableAtFilter (S.dens h) (𝓝 P) S.area := by
  rw [Surf.intble_iff_local]
  refine forall_congr' fun P => ?_
  have e := integrableAtFilter_pull_iff (Surf.param_loc P) (Surf.pt_mem P) h
  rw [Surf.loc_pt] at e
  exact e

private theorem exists_measurableSet_image_loc_eq_piece {S : Surf} (Q : S.C) :
    ∃ V : Set ℂ, MeasurableSet V ∧ V ⊆ (chartAt ℂ Q).target ∧
      S.loc Q '' V = S.base ⁻¹' {Q} := by
  classical
  have hB := (Surf.base_spec (S := S)).2 Q
  have hsub : S.base ⁻¹' {Q} ⊆ (chartAt ℂ Q).source := subset_closure.trans hB.2
  refine ⟨chartAt ℂ Q '' (S.base ⁻¹' {Q}), ?_,
    (image_mono hsub).trans (chartAt ℂ Q).mapsTo.image_subset,
    (chartAt ℂ Q).symm_image_image_of_subset_source hsub⟩
  rw [(chartAt ℂ Q).image_eq_target_inter_inv_preimage hsub]
  have hm : Measurable ((chartAt ℂ Q).target.piecewise (chartAt ℂ Q).symm fun _ => Q) :=
    ContinuousOn.measurable_piecewise (chartAt ℂ Q).continuousOn_symm continuousOn_const
      (chartAt ℂ Q).open_target.measurableSet
  convert (chartAt ℂ Q).open_target.measurableSet.inter (hm hB.1) using 1
  ext z
  by_cases hz : z ∈ (chartAt ℂ Q).target <;> simp [hz]

variable [UptoIso]

private theorem intble_back_iff {S S' : Surf} {σ : S.C ≃ₜ S'.C} (i : S.IsIso S' σ)
    {a' : S'.C → ℂ} : S.AreaIntegrable (S.back S' σ 1 1 a') ↔ S'.AreaIntegrable a' := by
  rw [Surf.intble_iff_local, intble_iff_integrableAtFilter_dens, σ.surjective.forall]
  refine forall_congr' fun P => ?_
  have hψ := Surf.param_loc P
  have hφ := i.fwd _ _ hψ
  have e := (integrableAtFilter_congr_of_eqOn (chartAt ℂ P).open_target
    (fun z hz => i.pull_back (p := 1) (q := 1) (a' := a') hψ hz) (Surf.pt_mem P)).trans
    (integrableAtFilter_pull_iff hφ (Surf.pt_mem P) a')
  rw [Function.comp_apply, Surf.loc_pt] at e
  exact e

private theorem setIntegral_piece_back {S S' : Surf} {σ : S.C ≃ₜ S'.C} (i : S.IsIso S' σ)
    (a' : S'.C → ℂ) (Q : S.C) :
    ∫ P in S.base ⁻¹' {Q}, S.dens (S.back S' σ 1 1 a') P ∂S.area =
      ∫ P in σ '' (S.base ⁻¹' {Q}), S'.dens a' P ∂S'.area := by
  obtain ⟨V, hV, hVt, hBV⟩ := exists_measurableSet_image_loc_eq_piece (S := S) Q
  have hψ := Surf.param_loc Q
  have hφ := i.fwd _ _ hψ
  rw [← hBV, hψ.setIntegral hV hVt, ← image_comp, hφ.setIntegral hV hVt]
  exact setIntegral_congr_fun hV fun z hz => i.pull_back hψ (hVt hz)

private theorem int_back {S S' : Surf} {σ : S.C ≃ₜ S'.C} (i : S.IsIso S' σ)
    {a' : S'.C → ℂ} : S.int (S.back S' σ 1 1 a') = S'.int a' := by
  by_cases ha : S'.AreaIntegrable a'
  swap
  · have hb : ¬ S.AreaIntegrable (S.back S' σ 1 1 a') := mt (intble_back_iff i).1 ha
    exact (integral_undef hb).trans (integral_undef ha).symm
  have hb := (intble_back_iff i).2 ha
  have hfin := (Surf.base_spec (S := S)).1
  have hmeas : ∀ Q ∈ hfin.toFinset, MeasurableSet (S.base ⁻¹' {Q}) :=
    fun Q _ => ((Surf.base_spec (S := S)).2 Q).1
  have hdisj : Set.Pairwise (↑hfin.toFinset) (Disjoint on fun Q => S.base ⁻¹' {Q}) :=
    fun Q _ R _ hQR => (disjoint_singleton.2 hQR).preimage _
  have hcov : ⋃ Q ∈ hfin.toFinset, S.base ⁻¹' {Q} = univ :=
    eq_univ_of_forall fun P => mem_iUnion₂.2 ⟨S.base P, hfin.mem_toFinset.2 (mem_range_self P), rfl⟩
  have hmeas' : ∀ Q ∈ hfin.toFinset, MeasurableSet (σ '' (S.base ⁻¹' {Q})) := fun Q hQ => by
    rw [σ.image_eq_preimage_symm]
    exact σ.symm.continuous.measurable (hmeas Q hQ)
  have hdisj' : Set.Pairwise (↑hfin.toFinset) (Disjoint on fun Q => σ '' (S.base ⁻¹' {Q})) :=
    fun Q hQ R hR hQR => (disjoint_image_iff σ.injective).2 (hdisj hQ hR hQR)
  have hcov' : ⋃ Q ∈ hfin.toFinset, σ '' (S.base ⁻¹' {Q}) = univ := by
    rw [← image_iUnion₂, hcov, image_univ, σ.surjective.range_eq]
  have e1 : S.int (S.back S' σ 1 1 a') = ∑ Q ∈ hfin.toFinset,
      ∫ P in S.base ⁻¹' {Q}, S.dens (S.back S' σ 1 1 a') P ∂S.area := by
    rw [← integral_biUnion_finset _ hmeas hdisj fun Q _ => Integrable.integrableOn hb, hcov,
      setIntegral_univ]
    rfl
  have e2 : S'.int a' = ∑ Q ∈ hfin.toFinset,
      ∫ P in σ '' (S.base ⁻¹' {Q}), S'.dens a' P ∂S'.area := by
    rw [← integral_biUnion_finset _ hmeas' hdisj' fun Q _ => Integrable.integrableOn ha, hcov',
      setIntegral_univ]
    rfl
  rw [e1, e2]
  exact Finset.sum_congr rfl fun Q _ => setIntegral_piece_back i a' Q

private theorem formNormSq_pullback {S S' : Surf} {σ : S.C ≃ₜ S'.C} (i : S.IsIso S' σ)
    {a' : S'.C → ℂ} : S.nsq (S.back S' σ 1 0 a') = S'.nsq a' := by
  have e : (fun P => S.back S' σ 1 0 a' P * conj (S.back S' σ 1 0 a' P)) =
      S.back S' σ 1 1 fun Q => a' Q * conj (a' Q) := by
    funext P
    simp only [Surf.back, Surf.pull, zpow_one, zpow_zero, mul_one, map_mul]
    ring
  unfold Surf.nsq
  rw [e, int_back i]

private theorem energy_back {S S' : Surf} {σ : S.C ≃ₜ S'.C} (i : S.IsIso S' σ)
    {a' : S'.C → ℂ} : S.energy (S.back S' σ 1 1 a') = S'.energy a' := by
  unfold Surf.energy
  congr 1
  ext r
  constructor
  · rintro ⟨a, ⟨ha, hd⟩, rfl⟩
    have i' := i.symm
    refine ⟨S'.back S σ.symm 1 0 a, ⟨fun P => i'.smoothAt_iff.2 (ha _), ?_⟩, ?_⟩
    · rw [i'.delBar_pullback, hd, i.back_back]
    · have e := i'.back_back (p := 1) (q := 0) (a' := a)
      rw [Homeomorph.symm_symm] at e
      rw [← formNormSq_pullback i, e]
  · rintro ⟨b, ⟨hb, hd⟩, rfl⟩
    refine ⟨S.back S' σ 1 0 b, ⟨fun P => i.smoothAt_iff.2 (hb _), ?_⟩, formNormSq_pullback i⟩
    rw [i.delBar_pullback, hd]

end SurfaceIsoIntegrals

theorem surfaceIsoIntegralLemmas_holds : SurfaceIsoIntegralLemmasOf := by
  intro _
  exact ⟨SurfaceIsoIntegrals.intble_back_iff, SurfaceIsoIntegrals.int_back, SurfaceIsoIntegrals.formNormSq_pullback,
    SurfaceIsoIntegrals.energy_back⟩

end AbcNumberFields.Torelli
