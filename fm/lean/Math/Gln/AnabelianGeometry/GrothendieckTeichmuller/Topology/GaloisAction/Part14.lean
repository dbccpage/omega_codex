import Gln.AnabelianGeometry.GrothendieckTeichmuller.Statements.GaloisAction.Topology

noncomputable section
namespace PadicSections.GrothendieckTeichmullerTheory.GaloisActionOnCovers

private theorem exists_nhds_joined_of_isCoveringMap {X' Y' : Type} [TopologicalSpace X'] [TopologicalSpace Y']
    (hN : Nice X') {p' : Y' → X'} (hp : IsCoveringMap p') (y : Y') :
    ∃ W ∈ nhds y, ∀ z ∈ W, Joined y z := by
  obtain ⟨e, hy, he⟩ := hp.isLocalHomeomorph y
  have hU : e.target ∈ nhds (p' y) := by
    rw [he]; exact e.open_target.mem_nhds (e.map_source hy)
  obtain ⟨V, hVU, hVo, hyV, hVs⟩ := hN (p' y) e.target hU
  have hVp : IsPathConnected V := (show IsSimplyConnected V from hVs).isPathConnected
  refine ⟨e.source ∩ e ⁻¹' V, ?_, ?_⟩
  · refine Filter.inter_mem (e.open_source.mem_nhds hy) ?_
    exact (e.continuousAt hy).preimage_mem_nhds (hVo.mem_nhds (by rw [← he]; exact hyV))
  · rintro z ⟨hzs, hzV⟩
    have hI : IsPathConnected (e.symm '' V) := hVp.image' (e.continuousOn_symm.mono hVU)
    have h1 : y ∈ e.symm '' V := ⟨e y, by rw [← he]; exact hyV, e.left_inv hy⟩
    have h2 : z ∈ e.symm '' V := ⟨e z, hzV, e.left_inv hzs⟩
    exact (hI.joinedIn y h1 z h2).joined

theorem pR4 : R4 := by
  intro X Y X' Y' _ _ _ _ τ t O O' p p' ψ hC hCC r s hrs
  classical
  let F : Y' → ℂ := fun y => if Joined (ψ r) y then 1 else 0
  have hF : Continuous F := by
    refine continuous_iff_continuousAt.2 fun y => ?_
    obtain ⟨W, hW, hJ⟩ := exists_nhds_joined_of_isCoveringMap hC.r.nice hCC.r.1 y
    have h : F =ᶠ[nhds y] fun _ => F y := by
      filter_upwards [hW] with z hz
      have hiff : Joined (ψ r) z ↔ Joined (ψ r) y :=
        ⟨fun h => h.trans (hJ z hz).symm, fun h => h.trans (hJ z hz)⟩
      simp only [F, hiff]
    exact continuousAt_const.congr h.symm
  let f' : C(Y', ℂ) := ⟨F, hF⟩
  have hf' : f' ∈ IntegralFunctions O' p' := by
    refine ⟨2, ![0, -1], ?_, ?_⟩
    · intro i
      fin_cases i
      · exact O'.zero_mem
      · exact O'.neg_mem O'.one_mem
    · intro y
      simp only [Fin.sum_univ_two, f', F, ContinuousMap.coe_mk]
      split_ifs <;> simp
  obtain ⟨f, -, hf⟩ := hCC.tw.2 f' hf'
  have hv : ∀ y, f y ∈ ({0, 1} : Set ℂ) := by
    intro y
    have h := hf y
    simp only [f', F, ContinuousMap.coe_mk] at h
    split_ifs at h with hj
    · right
      apply τ.injective
      rw [map_one]; exact h.symm
    · left
      apply τ.injective
      rw [map_zero]; exact h.symm
  let γ := hrs.somePath
  have hc : f (γ 1) = f (γ 0) :=
    isPreconnected_univ.constant_of_mapsTo (Set.toFinite _).isDiscrete
      (f.continuous.comp γ.continuous).continuousOn (fun u _ => hv (γ u)) (Set.mem_univ _)
      (Set.mem_univ _)
  simp only [γ, Path.source, Path.target] at hc
  have h1 : F (ψ r) = 1 := by simp [F, Joined.refl]
  have h2 : F (ψ s) = 1 := by
    have := hf s
    have h3 := hf r
    simp only [f', ContinuousMap.coe_mk] at this h3
    rw [this, hc, ← h3, h1]
  by_contra hn
  simp [F, hn] at h2

end PadicSections.GrothendieckTeichmullerTheory.GaloisActionOnCovers
