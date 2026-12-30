import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPCurveGroup.IntermediateStatements

namespace AbsoluteGrothendieck.CurveSurfaceGroup
noncomputable section

section
variable {G : Type} [Group G] {F : Type} [Group F]

theorem mulAut_hom_mul_apply (ρ : G →* MulAut F) (σ τ : G) (y : F) : ρ (σ * τ) y = ρ σ (ρ τ y) := by
  rw [map_mul, MulAut.mul_apply]

theorem mulAut_hom_one_apply (ρ : G →* MulAut F) (y : F) : ρ 1 y = y := by
  rw [map_one, MulAut.one_apply]

theorem mulAut_hom_inv_apply_apply (ρ : G →* MulAut F) (σ : G) (y : F) : ρ σ⁻¹ (ρ σ y) = y := by
  rw [← mulAut_hom_mul_apply, inv_mul_cancel, mulAut_hom_one_apply]

theorem mulAut_hom_apply_inv_apply (ρ : G →* MulAut F) (σ : G) (y : F) : ρ σ (ρ σ⁻¹ y) = y := by
  rw [← mulAut_hom_mul_apply, mul_inv_cancel, mulAut_hom_one_apply]

theorem mulAut_hom_inv_apply_of_conj (ρ ρ' : G →* MulAut F) (σ : G) (u : F) (hu : ∀ y, ρ' σ y = u * ρ σ y * u⁻¹) (z : F) :
    ρ' σ⁻¹ z = ρ σ⁻¹ (u⁻¹ * z * u) := by
  have h0 := hu (ρ' σ⁻¹ z)
  rw [mulAut_hom_apply_inv_apply] at h0
  have h1 : ρ σ (ρ' σ⁻¹ z) = u⁻¹ * z * u := by
    calc ρ σ (ρ' σ⁻¹ z) = u⁻¹ * (u * ρ σ (ρ' σ⁻¹ z) * u⁻¹) * u := by group
      _ = u⁻¹ * z * u := by rw [← h0]
  rw [← h1, mulAut_hom_inv_apply_apply]

def subgroupPreserving (ρ : G →* MulAut F) (U : Subgroup F) : Subgroup G where
  carrier := {σ | ∀ y, y ∈ U ↔ ρ σ y ∈ U}
  mul_mem' := fun {a b} ha hb y => by rw [mulAut_hom_mul_apply]; exact (hb y).trans (ha _)
  one_mem' := fun y => by rw [mulAut_hom_one_apply]
  inv_mem' := fun {a} ha y => by
    have := ha (ρ a⁻¹ y)
    rw [mulAut_hom_apply_inv_apply] at this
    exact this.symm

theorem mem_subgroupPreserving_iff (ρ : G →* MulAut F) (U : Subgroup F) (σ : G) :
    σ ∈ subgroupPreserving ρ U ↔ ∀ y, y ∈ U ↔ ρ σ y ∈ U := Iff.rfl

variable [TopologicalSpace G] [IsTopologicalGroup G] [TopologicalSpace F]

theorem isOpen_setOf_mapsTo_compact_open (ρ : G →* MulAut F) (hρ : Continuous (fun q : G × F => ρ q.1 q.2)) (U : Set F)
    (hc : IsCompact U) (ho : IsOpen U) : IsOpen {σ : G | ∀ y ∈ U, ρ σ y ∈ U} := by
  let c : C(G × F, F) := ⟨fun q => ρ q.1 q.2, hρ⟩
  have := (ContinuousMap.isOpen_setOfPred_mapsTo hc ho).preimage c.curry.continuous
  exact this

theorem subgroupPreserving_open [IsTopologicalGroup F] [CompactSpace F] (ρ : G →* MulAut F)
    (hρ : Continuous (fun q : G × F => ρ q.1 q.2)) (U : Subgroup F) (hU : IsOpen (U : Set F)) :
    IsOpen (subgroupPreserving ρ U : Set G) := by
  have hc : IsCompact (U : Set F) := (U.isClosed_of_isOpen hU).isCompact
  have hS := isOpen_setOf_mapsTo_compact_open ρ hρ _ hc hU
  have hS' := hS.inter (hS.preimage continuous_inv)
  apply (subgroupPreserving ρ U).isOpen_of_mem_nhds (g := 1)
  refine Filter.mem_of_superset (hS'.mem_nhds ⟨fun y h => ?_, fun y h => ?_⟩) ?_
  · show ρ 1 y ∈ U
    rwa [mulAut_hom_one_apply]
  · show ρ 1⁻¹ y ∈ U
    rwa [inv_one, mulAut_hom_one_apply]
  · rintro σ ⟨h1, h2⟩ y
    refine ⟨h1 y, fun h => ?_⟩
    have := h2 _ h
    rwa [mulAut_hom_inv_apply_apply] at this

end

end
end AbsoluteGrothendieck.CurveSurfaceGroup
