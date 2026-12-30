import Gln.AnabelianGeometry.GrothendieckTeichmuller.ProfiniteGroups.CompletionExactness.Defs

noncomputable section
namespace PadicSections.GrothendieckTeichmullerTheory
namespace P1

private theorem cl_le_of_isClosed {P : Type} [Group P] [TopologicalSpace P] [IsProfiniteGroup P] (S : Set P)
    (U : Subgroup P) (hU : IsClosed (U : Set P)) (h : S ⊆ U) : cl S ≤ U :=
  Subgroup.topologicalClosure_minimal _ ((Subgroup.closure_le _).2 h) hU

private theorem mem_cl_of_mem {P : Type} [Group P] [TopologicalSpace P] [IsProfiniteGroup P] (S : Set P)
    {s : P} (h : s ∈ S) : s ∈ cl S :=
  Subgroup.le_topologicalClosure _ (Subgroup.subset_closure h)

private theorem isClosed_cl_profinite {P : Type} [Group P] [TopologicalSpace P] [IsProfiniteGroup P] (S : Set P) :
    IsClosed (cl S : Set P) := Subgroup.isClosed_topologicalClosure _

private theorem normal_cl_image_hat_of {G : Type} [Group G] (N : Subgroup G) [hN : N.Normal] :
    (cl (Hat.of '' (N : Set G)) : Subgroup (Hat G)).Normal := by
  constructor
  intro n hn g
  refine Hat.dense.induction_on (p := fun g => g * n * g⁻¹ ∈ cl (Hat.of '' (N : Set G))) g ?_ ?_
  · exact (isClosed_cl_profinite _).preimage (f := fun g : Hat G => g * n * g⁻¹) (by fun_prop)
  · intro x
    have := cl_le_of_isClosed (Hat.of '' (N : Set G))
      ((cl (Hat.of '' (N : Set G))).comap (MulAut.conj (Hat.of x : Hat G)).toMonoidHom)
      ((isClosed_cl_profinite _).preimage (f := fun n : Hat G => Hat.of x * n * (Hat.of x)⁻¹) (by fun_prop))
      (by
        rintro _ ⟨k, hk, rfl⟩
        exact mem_cl_of_mem _ ⟨x * k * x⁻¹, hN.conj_mem k hk x, by simp⟩)
    exact this hn

private theorem hat_map_hat_of {G H : Type} [Group G] [Group H] (f : G →* H) (x : G) :
    Hat.map f (Hat.of x) = Hat.of (f x) := Hat.lift_of _ x

theorem rightExactCompletion_of_extension_quotient (he : ProfiniteExtensionStatement) (hc : ProfiniteClosureFacts) (hq : ProfiniteQuotientStatement) (ho : FiniteIndexOpenSubgroups) : RightExactCompletion := by
  intro G H _ _ f hf
  constructor
  · intro y
    refine Hat.dense.induction_on (p := fun y => y ∈ Set.range (Hat.map f)) y ?_ ?_
    · exact (isCompact_range (Hat.map f).continuous).isClosed
    · intro h
      obtain ⟨x, rfl⟩ := hf h
      exact ⟨Hat.of x, hat_map_hat_of f x⟩
  · apply le_antisymm
    · haveI := normal_cl_image_hat_of f.ker
      set K : Subgroup (Hat G) := cl (Hat.of '' (f.ker : Set G)) with hK
      haveI : IsProfiniteGroup (Hat G ⧸ K) := hq (Hat G) K (isClosed_cl_profinite _)
      let π : Hat G →ₜ* Hat G ⧸ K := ⟨QuotientGroup.mk' K, QuotientGroup.continuous_mk⟩
      have hle : f.ker ≤ ((QuotientGroup.mk' K).comp Hat.of).ker := by
        intro k hk
        exact (QuotientGroup.eq_one_iff _).2 (mem_cl_of_mem _ ⟨k, hk, rfl⟩)
      let s : H →* Hat G ⧸ K :=
        f.liftOfRightInverse (Function.surjInv hf) (Function.rightInverse_surjInv hf) ⟨_, hle⟩
      have hs : ∀ x, s (f x) = π (Hat.of x) := fun x =>
        f.liftOfRightInverse_comp_apply _ _ ⟨_, hle⟩ x
      have e : (Hat.lift s).comp (Hat.map f) = π := by
        apply (he G _).1
        intro x
        change Hat.lift s (Hat.map f (Hat.of x)) = _
        rw [hat_map_hat_of, Hat.lift_of, hs]
      intro y hy
      have hy' : Hat.map f y = 1 := hy
      have : π y = 1 := by
        rw [← e]
        change Hat.lift s (Hat.map f y) = 1
        rw [hy', map_one]
      exact (QuotientGroup.eq_one_iff _).1 this
    · apply cl_le_of_isClosed
      · exact isClosed_singleton.preimage (Hat.map f).continuous
      · rintro _ ⟨k, hk, rfl⟩
        change Hat.map f (Hat.of k) = 1
        rw [hat_map_hat_of, show f k = 1 from hk, map_one]

end P1
end PadicSections.GrothendieckTeichmullerTheory
