import Gln.AnabelianGeometry.GrothendieckTeichmuller.ProfiniteGroups.CompletionExactness.Defs

noncomputable section
namespace PadicSections.GrothendieckTeichmullerTheory
namespace P1

open scoped Pointwise

section
variable {P Q : Type} [Group P] [TopologicalSpace P] [IsProfiniteGroup P]
  [Group Q] [TopologicalSpace Q] [IsProfiniteGroup Q]

private theorem integralSubringIsClosed_img (f : P →ₜ* Q) (K : Subgroup P) :
    f '' (K.topologicalClosure : Set P) = ((K.map f.toMonoidHom).topologicalClosure : Set Q) := by
  rw [Subgroup.topologicalClosure_coe, Subgroup.topologicalClosure_coe, Subgroup.coe_map]
  exact image_closure_of_isCompact isClosed_closure.isCompact f.continuous.continuousOn

private theorem integralSubringIsClosed_le (K E : Subgroup P) (hE : IsClosed (E : Set P)) (h : K ≤ E) :
    K.topologicalClosure ≤ E :=
  Subgroup.topologicalClosure_minimal K h hE

private theorem integralSubringIsClosed_mem (S : Set P) (p : P) : p ∈ closure S ↔
    ∀ N : OpenNormalSubgroup P, ∃ s ∈ S, s⁻¹ * p ∈ N := by
  constructor
  · intro h N
    have ho : IsOpen {x : P | x⁻¹ * p ∈ (N : Set P)} :=
      N.isOpen'.preimage (continuous_inv.mul continuous_const)
    obtain ⟨s, hs1, hs2⟩ := mem_closure_iff.mp h _ ho (by simp)
    exact ⟨s, hs2, hs1⟩
  · intro h
    refine mem_closure_iff.mpr fun o ho hp => ?_
    have hW : IsOpen {x : P | p * x ∈ o} := ho.preimage (continuous_const.mul continuous_id)
    obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one hW (by simpa using hp)
    obtain ⟨s, hs, hsN⟩ := h N
    have h2 : p⁻¹ * s ∈ (N : Set P) := by
      have h4 := N.toSubgroup.inv_mem hsN
      rw [mul_inv_rev, inv_inv] at h4
      exact h4
    have h3 := hN h2
    simp only [Set.mem_ofPred_eq, mul_inv_cancel_left] at h3
    exact ⟨s, h3, hs⟩

private theorem integralSubringIsClosed_open (U H : Subgroup P) (hH : IsClosed (H : Set P)) (hUH : OpenIn U H) :
    IsClosed (U : Set P) ∧ U.relIndex H ≠ 0 := by
  obtain ⟨hle, N, hN⟩ := hUH
  constructor
  · have heq : (U : Set P) = (H : Set P) ∩ ((U ⊔ N.toSubgroup : Subgroup P) : Set P) := by
      ext x
      constructor
      · intro hx
        exact ⟨hle hx, (le_sup_left : U ≤ U ⊔ N.toSubgroup) hx⟩
      · rintro ⟨hxH, hx⟩
        rw [Subgroup.mul_normal] at hx
        obtain ⟨y, hy, z, hz, rfl⟩ := hx
        have hzH : z ∈ H := by
          have := H.mul_mem (H.inv_mem (hle hy)) hxH
          simpa using this
        exact U.mul_mem hy (hN ⟨hzH, hz⟩)
    rw [heq]
    refine hH.inter (Subgroup.isClosed_of_isOpen _ ?_)
    exact Subgroup.isOpen_mono le_sup_right N.isOpen'
  · intro h0
    have h1 := Subgroup.relIndex_eq_zero_of_le_left (L := H)
      (show N.toSubgroup ⊓ H ≤ U from fun x hx => hN ⟨hx.2, hx.1⟩) h0
    rw [Subgroup.inf_relIndex_right] at h1
    have : Finite (P ⧸ N.toSubgroup) := Subgroup.quotient_finite_of_isOpen _ N.isOpen'
    have h2 : N.toSubgroup.index ≠ 0 := Subgroup.index_ne_zero_of_finite
    exact h2 (eq_zero_of_zero_dvd (h1 ▸ Subgroup.relIndex_dvd_index_of_normal N.toSubgroup H))

private theorem integralSubringIsClosed_rel (U H : Subgroup P) (hU : IsClosed (U : Set P)) (hUH : U ≤ H)
    (hi : U.relIndex H ≠ 0) : OpenIn U H := by
  refine ⟨hUH, ?_⟩
  have : (U.subgroupOf H).FiniteIndex := ⟨hi⟩
  let F : Set P := ⋃ q ∈ {q : H ⧸ U.subgroupOf H | ((q.out : H) : P) ∉ U},
    {x : P | ((q.out : H) : P)⁻¹ * x ∈ U}
  have hF : IsClosed F := by
    refine Set.Finite.isClosed_biUnion (Set.toFinite _) fun q _ => ?_
    exact hU.preimage (continuous_const.mul continuous_id)
  have h1 : (1 : P) ∈ Fᶜ := by
    simp only [F, Set.mem_compl_iff, Set.mem_iUnion, Set.mem_ofPred_eq, mul_one, not_exists]
    intro q hq hq'
    exact hq (by simpa using U.inv_mem hq')
  obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one hF.isOpen_compl h1
  refine ⟨N, fun x hx => ?_⟩
  by_contra hxU
  apply hN hx.2
  obtain ⟨k, hk⟩ := QuotientGroup.mk_out_eq_mul (U.subgroupOf H) (⟨x, hx.1⟩ : H)
  have hk' : (((k : H) : P)) ∈ U := k.2
  have hq : ((((QuotientGroup.mk (⟨x, hx.1⟩ : H) : H ⧸ U.subgroupOf H).out : H) : P)) = x * (k : H) := by
    rw [hk]; rfl
  simp only [F, Set.mem_iUnion, Set.mem_ofPred_eq]
  refine ⟨QuotientGroup.mk (⟨x, hx.1⟩ : H), ?_, ?_⟩
  · rw [hq]
    intro hm
    exact hxU (by simpa using U.mul_mem hm (U.inv_mem hk'))
  · rw [hq]
    simpa using U.inv_mem hk'

end

theorem p1_cl : ProfiniteClosureFacts := by
  intro P Q _ _ _ _ _ _
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro f S
    unfold cl
    rw [integralSubringIsClosed_img, MonoidHom.map_closure]
    rfl
  · intro f H _
    unfold dr
    rw [integralSubringIsClosed_img, Subgroup.map_commutator]
  · intro f g S c h s hs
    let E : Subgroup P := MonoidHom.eqLocus f.toMonoidHom
      ((MulAut.conj c).toMonoidHom.comp g.toMonoidHom)
    have hE : IsClosed (E : Set P) :=
      isClosed_eq f.continuous ((continuous_const.mul g.continuous).mul continuous_const)
    have hSE : Subgroup.closure S ≤ E := (Subgroup.closure_le E).mpr fun s hs => (h s hs : f s = c * g s * c⁻¹)
    have h5 := integralSubringIsClosed_le _ E hE hSE hs
    exact (h5 : f s = c * g s * c⁻¹)
  · exact integralSubringIsClosed_mem
  · intro S c h s hs
    let E : Subgroup P := Subgroup.centralizer {c}
    have hEs : (E : Set P) = {s | c * s = s * c} := by
      ext s
      simp [E, Subgroup.mem_centralizer_singleton_iff, eq_comm]
    have hE : IsClosed (E : Set P) := by
      rw [hEs]
      exact isClosed_eq (continuous_const.mul continuous_id) (continuous_id.mul continuous_const)
    have hSE : Subgroup.closure S ≤ E := (Subgroup.closure_le E).mpr fun s hs => by
      rw [hEs]; exact h s hs
    have h2 : s ∈ (E : Set P) := integralSubringIsClosed_le _ E hE hSE hs
    rw [hEs] at h2
    exact h2
  · exact integralSubringIsClosed_open
  · exact integralSubringIsClosed_rel

end P1
end PadicSections.GrothendieckTeichmullerTheory
