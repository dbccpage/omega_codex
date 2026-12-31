import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedLine.Restriction.Places

namespace AbsoluteGrothendieck.PuncturedLineGroup.IsRestrictionAlongEmbedding
open AbsoluteGrothendieck.LocalLinesDensityOne AbsoluteGrothendieck.LocalLinesDensityOne.LineInertia AbsoluteGrothendieck.LocalLinesDensityOne.In AbsoluteGrothendieck.GenusZeroProLGluing Polynomial
noncomputable section
set_option synthInstance.maxHeartbeats 200000


theorem exists_ringHom_lift_of_range_subset {R S L : Type} [Field R] [Field S] [Field L] (j : S →+* L) (f : R →+* L)
    (h : ∀ x : R, ∃ z : S, j z = f x) : ∃ g : R →+* S, ∀ x : R, j (g x) = f x := by
  choose g hg using h
  exact ⟨⟨⟨⟨g, j.injective (by rw [hg, map_one, map_one])⟩,
    fun a b => j.injective (by rw [map_mul, hg, hg, hg, map_mul])⟩, j.injective (by
      show j (g 0) = j 0
      rw [hg, map_zero, map_zero]), fun a b => j.injective (by
      show j (g (a + b)) = j (g a + g b)
      rw [map_add, hg, hg, hg, map_add])⟩, hg⟩

variable {K : Type} [Field K] [CharZero K] {Ω : Type} [Field Ω] [Algebra K Ω] [Algebra (RatFunc K) Ω]
  [IsScalarTower K (RatFunc K) Ω] [IsAlgClosure (RatFunc K) Ω]
  {E : Type} [Group E] [TopologicalSpace E] [T2Space E] {φ : (Ω ≃ₐ[RatFunc K] Ω) →* E}

theorem map_eq_one_of_fixes_kernel_fixedField (hc : Continuous φ) {δ : Ω ≃ₐ[RatFunc K] Ω}
    (h : ∀ z : Ω, (∀ γ : Ω ≃ₐ[RatFunc K] Ω, φ γ = 1 → γ z = z) → δ z = z) : φ δ = 1 :=
  mem_closed_subgroup_of_fixes_fixedField φ.ker (isClosed_singleton.preimage hc) h

omit [CharZero K] [TopologicalSpace E] [T2Space E] [Algebra K Ω] [IsScalarTower K (RatFunc K) Ω]
  [IsAlgClosure (RatFunc K) Ω] in
theorem exists_action_on_fixedField_ker (hs : Function.Surjective φ) : ∃ ac : E →* RingAut (IntermediateField.fixedField φ.ker),
    ∀ (γ : Ω ≃ₐ[RatFunc K] Ω) (z : IntermediateField.fixedField φ.ker), (ac (φ γ) z : Ω) = γ z := by
  have hm : ∀ (γ : Ω ≃ₐ[RatFunc K] Ω) (z : IntermediateField.fixedField φ.ker),
      γ z ∈ IntermediateField.fixedField φ.ker := fun γ z => by
    rw [IntermediateField.mem_fixedField_iff]
    intro δ hδ
    have h1 := (IntermediateField.mem_fixedField_iff _ _).1 z.2 (γ⁻¹ * δ * γ⁻¹⁻¹)
      ((MonoidHom.normal_ker φ).conj_mem δ hδ γ⁻¹)
    have h2 := congrArg γ h1
    rwa [← AlgEquiv.mul_apply, inv_inv, ← mul_assoc, mul_inv_cancel_left, AlgEquiv.mul_apply] at h2
  let ρ : (Ω ≃ₐ[RatFunc K] Ω) →* RingAut (IntermediateField.fixedField φ.ker) :=
    { toFun := fun γ =>
        { toFun := fun z => ⟨γ z, hm γ z⟩
          invFun := fun z => ⟨γ⁻¹ z, hm γ⁻¹ z⟩
          left_inv := fun z => Subtype.ext (γ.symm_apply_apply z)
          right_inv := fun z => Subtype.ext (γ.apply_symm_apply z)
          map_mul' := fun a b => Subtype.ext (map_mul γ (a : Ω) b)
          map_add' := fun a b => Subtype.ext (map_add γ (a : Ω) b) }
      map_one' := RingEquiv.ext fun z => Subtype.ext rfl
      map_mul' := fun a b => RingEquiv.ext fun z => Subtype.ext rfl }
  have hk : φ.ker ≤ ρ.ker := fun γ hγ =>
    RingEquiv.ext fun z => Subtype.ext ((IntermediateField.mem_fixedField_iff _ _).1 z.2 γ hγ)
  refine ⟨φ.liftOfSurjective hs ⟨ρ, hk⟩, fun γ z => ?_⟩
  rw [MonoidHom.liftOfRightInverse_comp_apply]
  rfl

variable (φ) in
structure IsOntoKernelFixedField {KK : Type} [Field KK] (ac : E →* RingAut KK) (j : KK →+* Ω) : Prop where
  eqv : ∀ (γ : Ω ≃ₐ[RatFunc K] Ω) (z : KK), j (ac (φ γ) z) = γ (j z)
  onto : ∀ w : Ω, (∀ γ : Ω ≃ₐ[RatFunc K] Ω, φ γ = 1 → γ w = w) → ∃ z : KK, j z = w
  cj : ∀ O O' : ValuationSubring Ω, (∀ z : KK, j z ∈ O ↔ j z ∈ O') →
    ∃ δ : Ω ≃ₐ[RatFunc K] Ω, φ δ = 1 ∧ ∀ z : Ω, z ∈ O ↔ δ z ∈ O'
  ext : ∀ V : ValuationSubring KK, ∃ O : ValuationSubring Ω, O.comap j = V
  ne : ∀ O : ValuationSubring Ω, O.comap j = ⊤ → O = ⊤

theorem exists_isOntoKernelFixedField (hc : Continuous φ) (hs : Function.Surjective φ) :
    ∃ (KK : Type) (_ : Field KK) (ac : E →* RingAut KK) (j : KK →+* Ω), IsOntoKernelFixedField φ ac j := by
  have := isGalois_ratFunc_closure (K := K) (Ω := Ω)
  obtain ⟨ac, h⟩ := exists_action_on_fixedField_ker hs
  refine ⟨IntermediateField.fixedField φ.ker, inferInstance, ac, algebraMap _ Ω, h,
    fun w hw => ⟨⟨w, (IntermediateField.mem_fixedField_iff _ _).2 hw⟩, rfl⟩, fun O O' e => ?_,
    fun V => AbsoluteGrothendieck.ClassGroupPTorsion.exists_valuationSubring_comap_eq₂ V, fun O e => top_unique fun z _ => ?_⟩
  · obtain ⟨δ, hδ⟩ := FunctionFieldAdelesRiemannRoch.valuationSubring_conj_of_isGalois (L := IntermediateField.fixedField φ.ker) O O' e
    exact ⟨δ.restrictScalars (RatFunc K), map_eq_one_of_fixes_kernel_fixedField hc fun w hw =>
      δ.commutes ⟨w, (IntermediateField.mem_fixedField_iff _ _).2 hw⟩, hδ⟩
  · exact ge_int_mem (K := IntermediateField.fixedField φ.ker)
      (fun f => by rw [← ValuationSubring.mem_comap, e]; trivial) (Algebra.IsIntegral.isIntegral z)

end
end AbsoluteGrothendieck.PuncturedLineGroup.IsRestrictionAlongEmbedding
