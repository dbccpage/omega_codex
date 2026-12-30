import Mathlib
import Gln.AnabelianGeometry.Foundations.ProfiniteGroups.AutomorphismFiltration.Statements

noncomputable section

namespace PadicSections
namespace G
namespace AutFiltrationInduction

open NrLE GenusZeroNumberField

theorem totallyDisconnected_of_openNormalSubgroup_separate {D : Type} [Group D] [TopologicalSpace D] [IsTopologicalGroup D]
    (hs : ∀ y : D, y ≠ 1 → ∃ V : OpenNormalSubgroup D, y ∉ (V : Subgroup D)) :
    TotallyDisconnectedSpace D := by
  rw [totallyDisconnectedSpace_iff_connectedComponent_singleton]
  intro a
  apply Set.eq_singleton_iff_unique_mem.mpr
  refine ⟨mem_connectedComponent, fun y hy => ?_⟩
  by_contra hne
  obtain ⟨V, hV⟩ := hs (a⁻¹ * y) (by
    intro h; apply hne; rw [inv_mul_eq_one] at h; exact h.symm)
  have hcl : IsClopen {v : D | a⁻¹ * v ∈ (V : Subgroup D)} :=
    (OpenSubgroup.isClopen V.toOpenSubgroup).preimage (continuous_const.mul continuous_id)
  have ha : a ∈ {v : D | a⁻¹ * v ∈ (V : Subgroup D)} := by
    simp only [Set.mem_setOf_eq, inv_mul_cancel]; exact one_mem _
  exact hV (hcl.connectedComponent_subset ha hy)

theorem mem_closed_subgroup_of_forall_mem_sup {D : Type} [Group D] [TopologicalSpace D] [IsTopologicalGroup D]
    [CompactSpace D]
    (hs : ∀ y : D, y ≠ 1 → ∃ V : OpenNormalSubgroup D, y ∉ (V : Subgroup D))
    (K : Subgroup D) (hK : IsClosed (K : Set D)) (y : D)
    (hy : ∀ V : OpenNormalSubgroup D, y ∈ K ⊔ (V : Subgroup D)) : y ∈ K := by
  haveI := totallyDisconnected_of_openNormalSubgroup_separate hs
  have e := ProfiniteGrp.closedSubgroup_eq_sInf_open (⟨K, hK⟩ : ClosedSubgroup D)
  have : y ∈ (⟨K, hK⟩ : ClosedSubgroup D).toSubgroup := by
    rw [e]
    refine Subgroup.mem_sInf.mpr fun N hN => ?_
    obtain ⟨W, hW⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one hN.1 N.one_mem
    have hle : K ⊔ (W : Subgroup D) ≤ N := sup_le hN.2 (fun z hz => hW hz)
    exact hle (hy W)
  exact this

theorem comparisonAut_apply {H D : Type} [Group D] [TopologicalSpace D] (r r' : H → D ≃ₜ* D) (h : H)
    (y : D) : zA r r' h y = r' h ((r h).symm y) := rfl

theorem action_symm_apply_eq_inv {H D : Type} [Group H] [TopologicalSpace H] [Group D] [TopologicalSpace D]
    [IsTopologicalGroup D] {I : Type} {x : I → D} {r : H → D ≃ₜ* D} (hr : IsMarkedContinuousAction x r) (h : H)
    (y : D) : (r h).symm y = r h⁻¹ y := by
  rw [ContinuousMulEquiv.symm_apply_eq, ← hr.1, mul_inv_cancel, hr.2.1]

theorem continuous_comparisonAut {H D : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [Group D]
    [TopologicalSpace D] [IsTopologicalGroup D] {I : Type} {x : I → D} {r r' : H → D ≃ₜ* D}
    (hr : IsMarkedContinuousAction x r) (hr' : IsMarkedContinuousAction x r') : Continuous (fun p : H × D => zA r r' p.1 p.2) := by
  have e : (fun p : H × D => zA r r' p.1 p.2) = fun p => r' p.1 (r p.1⁻¹ p.2) := by
    funext p; rw [comparisonAut_apply, action_symm_apply_eq_inv hr]
  rw [e]
  exact hr'.2.2.1.comp (continuous_fst.prodMk
    (hr.2.2.1.comp ((continuous_fst.inv).prodMk continuous_snd)))

theorem pow_card_quotient_mem {D : Type} [Group D] (V : Subgroup D) [V.Normal] (n : ℕ)
    (hc : Nat.card (D ⧸ V) = n) (w : D) : w ^ n ∈ V := by
  have := pow_card_eq_one' (x := (w : D ⧸ V))
  rw [hc, ← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff] at this
  exact this

theorem isClosed_setOf_exists_of_compactSpace {H X : Type} [TopologicalSpace H] [TopologicalSpace X] [CompactSpace X]
    (P : H → X → Prop) (hP : IsClosed {p : H × X | P p.1 p.2}) : IsClosed {h | ∃ f, P h f} := by
  have := isClosedMap_fst_of_compactSpace (X := H) (Y := X) _ hP
  convert this using 1
  ext h; simp

theorem isClosed_conjugator_pairs {H D : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [Group D]
    [TopologicalSpace D] [IsTopologicalGroup D] [T2Space D] {I : Type} {x : I → D}
    {r r' : H → D ≃ₜ* D} (hr : IsMarkedContinuousAction x r) (hr' : IsMarkedContinuousAction x r') (C : Set (I → D)) (hC : IsClosed C) :
    IsClosed {p : H × (I → D) |
      (∀ i, zA r r' p.1 (x i) = p.2 i * x i * (p.2 i)⁻¹) ∧ p.2 ∈ C} := by
  rw [Set.setOf_and]
  apply IsClosed.inter
  · simp only [Set.setOf_forall]
    refine isClosed_iInter fun i => isClosed_eq ?_ ?_
    · exact (continuous_comparisonAut hr hr').comp (continuous_fst.prodMk continuous_const)
    · exact (((continuous_apply i).comp continuous_snd).mul continuous_const).mul
        ((continuous_apply i).comp continuous_snd).inv
  · exact hC.preimage continuous_snd

end AutFiltrationInduction
end G
end PadicSections
