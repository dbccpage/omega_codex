import Gln.AnabelianGeometry.ReciprocityLaw.Layers.Places

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.HyperbolicCurveLGroup.Curves
open Function

variable {E G H : Type} [Group E] [TopologicalSpace E] [Group G] [TopologicalSpace G] [Group H]
  [TopologicalSpace H]

theorem exists_factor [CompactSpace E] [T2Space G] (q : E →* G) (hc : Continuous q) (hq : Surjective q)
    (f : E →* H) (hf : Continuous f) (h : ∀ x, q x = 1 → f x = 1) : ∃ ρ : G →ₜ* H, ∀ x, ρ (q x) = f x := by
  have key (x) : q.liftOfSurjective hq ⟨f, h⟩ (q x) = f x := q.liftOfRightInverse_comp_apply ..
  exact ⟨⟨_, (hc.isClosedMap.isQuotientMap hc hq).continuous_iff.2 (hf.congr fun x => (key x).symm)⟩, key⟩

variable {F Ω : Type} [Field F] [Field Ω] [Algebra F Ω]

theorem apply_eq_of_mem_adjoin (γ : Ω ≃ₐ[F] Ω) {T : Set Ω} (h : ∀ x ∈ T, γ x = x) :
    ∀ x ∈ IntermediateField.adjoin F T, γ x = x :=
  (IntermediateField.forall_mem_adjoin_smul_eq_self_iff F γ).2 h

theorem continuous_of_isLocallyConstant {Z : Type} [TopologicalSpace Z] (f : Z → Ω ≃ₐ[F] Ω)
    (h : ∀ x, IsLocallyConstant (f · x)) : Continuous f := by
  refine continuous_iff_continuousAt.2 fun z => ?_
  suffices h : Filter.Tendsto ((f z)⁻¹ * f ·) (nhds z) (nhds 1) by simpa [ContinuousAt] using h.const_mul (f z)
  intro U hU
  obtain ⟨L, _, hL⟩ := (krullTopology_mem_nhds_one_iff F Ω U).1 hU
  obtain ⟨T, rfl⟩ := IntermediateField.essFiniteType_iff.1 (inferInstance : Algebra.EssFiniteType F L)
  refine (T.eventually_all.2 fun x _ => (h x).eventually_eq z).mono fun e he => hL ?_
  exact (IntermediateField.mem_fixingSubgroup_iff ..).2 (apply_eq_of_mem_adjoin _ fun x hx => by simp [he x hx])

end MainClauses.AnabelianReciprocity.Forms.HyperbolicCurveLGroup.Curves
