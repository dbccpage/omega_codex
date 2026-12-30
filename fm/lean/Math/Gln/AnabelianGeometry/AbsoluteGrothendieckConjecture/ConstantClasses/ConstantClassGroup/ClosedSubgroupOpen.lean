import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ConstantClasses.ConstantClassGroup.IsometryDescent

namespace AbsoluteGrothendieck.ConstantClassPlane.Grp
noncomputable section

theorem gr_open {Γ : Type} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ] [CompactSpace Γ]
    (H G' : Subgroup Γ) (hG : IsOpen (G' : Set Γ)) (hH : IsClosed (H : Set Γ)) (hle : H ≤ G')
    {ι : Type} [Finite ι] (g : Γ → ι) (hg : ∀ σ ∈ G', ∀ τ ∈ G', g σ = g τ ↔ σ⁻¹ * τ ∈ H) :
    IsOpen (H : Set Γ) := by
  have hfin : Finite (G' ⧸ H.subgroupOf G') := by
    refine Finite.of_injective
      (Quotient.lift (fun σ : G' => g σ) (fun a b hab => (hg a a.2 b b.2).mpr ?_)) ?_
    · have h1 : a⁻¹ * b ∈ H.subgroupOf G' := QuotientGroup.leftRel_apply.mp hab
      rw [Subgroup.mem_subgroupOf] at h1
      simpa using h1
    · intro q1 q2 h
      induction q1 using QuotientGroup.induction_on with
      | H a =>
      induction q2 using QuotientGroup.induction_on with
      | H b =>
      rw [QuotientGroup.eq, Subgroup.mem_subgroupOf]
      have h2 := (hg a a.2 b b.2).mp h
      simpa using h2
  have h1 : H.relIndex G' ≠ 0 := Subgroup.index_ne_zero_of_finite
  have h2 : G'.index ≠ 0 := by
    have := Subgroup.quotient_finite_of_isOpen G' hG
    exact Subgroup.index_ne_zero_of_finite
  have h3 : H.index ≠ 0 := by
    rw [← Subgroup.relIndex_mul_index hle]
    exact mul_ne_zero h1 h2
  have : H.FiniteIndex := ⟨h3⟩
  exact H.isOpen_of_isClosed_of_finiteIndex hH

end
end AbsoluteGrothendieck.ConstantClassPlane.Grp
