import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusZeroAndOpenSubgroups.EquivariantQuotient.FillingCusps
import Mathlib.Topology.Algebra.ClopenNhdofOne

namespace AbsoluteGrothendieck.UniformWeights.CapQ
open AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.EquivariantQuotient
noncomputable section

section
variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F]
  [T2Space F] [TotallyDisconnectedSpace F] {n : ℕ}

theorem open_avoid (K : Subgroup F) [K.Normal] (hK : IsClosed (K : Set F)) (z : F)
    (hz : z ∉ K) : ∃ W : Subgroup F, IsOpen (W : Set F) ∧ W.Normal ∧ K ≤ W ∧ z ∉ W := by
  let C : Set F := (fun k => k⁻¹ * z) '' (K : Set F)
  have hC : IsClosed C :=
    (hK.isCompact.image (continuous_inv.mul continuous_const)).isClosed
  have h1 : (1 : F) ∉ C := by
    rintro ⟨k, hk, hk1⟩
    apply hz
    have : z = k := by
      have := congrArg (fun w => k * w) hk1
      simpa using this
    rw [this]; exact hk
  obtain ⟨U, hU⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one
    hC.isOpen_compl h1
  refine ⟨K ⊔ U.toSubgroup, ?_, ?_, le_sup_left, ?_⟩
  · exact Subgroup.isOpen_mono le_sup_right U.isOpen'
  · haveI : U.toSubgroup.Normal := U.isNormal'
    infer_instance
  · intro hzW
    haveI : U.toSubgroup.Normal := U.isNormal'
    have hzW' : z ∈ ((K ⊔ U.toSubgroup : Subgroup F) : Set F) := hzW
    rw [Subgroup.mul_normal] at hzW'
    obtain ⟨k, hk, u, hu, hku⟩ := hzW'
    apply hU hu
    refine ⟨k, hk, ?_⟩
    show k⁻¹ * z = u
    rw [← hku]; group

theorem quo_N_eq (x : Fin n → F) :
    quo_N x Set.univ = (Subgroup.normalClosure (Set.range x)).topologicalClosure := by
  apply le_antisymm
  · intro z hz
    haveI := Subgroup.is_normal_topologicalClosure (Subgroup.normalClosure (Set.range x))
    by_contra hzK
    obtain ⟨W, hWo, hWn, hKW, hzW⟩ := open_avoid _
      (Subgroup.isClosed_topologicalClosure _) z hzK
    exact hzW ((quo_N_mem x Set.univ z).1 hz W hWo hWn fun b _ =>
      hKW (Subgroup.le_topologicalClosure _ (Subgroup.subset_normalClosure ⟨b, rfl⟩)))
  · refine Subgroup.topologicalClosure_minimal _ ?_ (quo_N_closed x Set.univ)
    refine Subgroup.normalClosure_le_normal ?_
    rintro _ ⟨b, rfl⟩
    exact (quo_N_mem x Set.univ _).2 fun W _ _ hW => hW b (Set.mem_univ b)

end

end
end AbsoluteGrothendieck.UniformWeights.CapQ
