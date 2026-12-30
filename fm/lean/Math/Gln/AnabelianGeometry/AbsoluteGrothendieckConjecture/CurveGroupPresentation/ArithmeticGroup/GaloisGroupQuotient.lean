import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CurveGroupPresentation.ArithmeticGroup.FunctionFieldRestriction

namespace AbsoluteGrothendieck.CurveGroupType.ArithmeticGroup
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.ClassGroupPTorsion
noncomputable section

theorem exists_profinite_extension_galoisQuotient {M0 M Ω : Type} [Field M0] [Field M] [Field Ω] [Algebra M0 M] [Algebra M Ω] [Algebra M0 Ω]
    [IsScalarTower M0 M Ω] [IsGalois M0 Ω] [IsGalois M Ω] [IsAlgClosed Ω]
    {Γ : Type} [Group Γ] [TopologicalSpace Γ] (a : Γ →* RingAut M) (hi : Function.Injective a)
    (hF : ∀ (m : M0) (σ : Γ), a σ (algebraMap M0 M m) = algebraMap M0 M m)
    (r : (Ω ≃ₐ[M0] Ω) →* Γ) (r1 : Continuous r) (r2 : Function.Surjective r)
    (r3 : ∀ (T : Ω ≃ₐ[M0] Ω) (z : M), T (algebraMap M Ω z) = algebraMap M Ω (a (r T) z))
    (I : Subgroup (Ω ≃ₐ[M] Ω)) (hI : IsClosed (I : Set (Ω ≃ₐ[M] Ω)))
    (hs : ∀ (T : Ω ≃ₐ[M0] Ω) (γ γ' : Ω ≃ₐ[M] Ω), (∀ z : Ω, γ' (T z) = T (γ z)) → γ ∈ I → γ' ∈ I) :
    ∃ (E : Type) (_ : Group E) (_ : TopologicalSpace E) (_ : IsTopologicalGroup E) (_ : CompactSpace E)
      (_ : T2Space E) (_ : TotallyDisconnectedSpace E) (π : E →* Γ) (ρ : (Ω ≃ₐ[M] Ω) →* π.ker)
      (Φ : E →* RingAut (IntermediateField.fixedField ρ.ker)),
      Continuous π ∧ Function.Surjective π ∧ Continuous ρ ∧ Function.Surjective ρ ∧
      (∀ γ : Ω ≃ₐ[M] Ω, ρ γ = 1 ↔ γ ∈ I) ∧ Function.Injective Φ ∧
      (∀ z : IntermediateField.fixedField ρ.ker, IsOpen {e : E | Φ e z = z}) ∧
      (∀ (γ : Ω ≃ₐ[M] Ω) (z : IntermediateField.fixedField ρ.ker),
        ((Φ (π.ker.subtype (ρ γ)) z : IntermediateField.fixedField ρ.ker) : Ω) = γ z) ∧
      (∀ (e : E) (z : M), Φ e (algebraMap M (IntermediateField.fixedField ρ.ker) z) =
        algebraMap M (IntermediateField.fixedField ρ.ker) (a (π e) z)) ∧
      ∀ T : RingAut (IntermediateField.fixedField ρ.ker), (∀ z : M, (∀ σ : Γ, a σ z = z) →
        T (algebraMap M (IntermediateField.fixedField ρ.ker) z) =
          algebraMap M (IntermediateField.fixedField ρ.ker) z) → ∃ e : E, Φ e = T := by
  let j : (Ω ≃ₐ[M] Ω) →* (Ω ≃ₐ[M0] Ω) := AlgEquiv.restrictScalarsHom M0
  have j1 : Continuous j := CurveSurfaceGroup.as_res_cont
  have j2 : Function.Injective j := fun γ γ' h => AlgEquiv.ext fun z => congrArg (fun e : Ω ≃ₐ[M0] Ω => e z) h
  have j3 : ∀ γ : Ω ≃ₐ[M] Ω, r (j γ) = 1 := fun γ => hi (RingEquiv.ext fun z => (algebraMap M Ω).injective (by
    rw [← r3, map_one]
    exact γ.commutes z))
  have j4 : ∀ T : Ω ≃ₐ[M0] Ω, (∀ z : M, T (algebraMap M Ω z) = algebraMap M Ω z) → ∃ γ : Ω ≃ₐ[M] Ω, j γ = T :=
    fun T h => ⟨AlgEquiv.ofRingEquiv (f := T.toRingEquiv) h, AlgEquiv.ext fun _ => rfl⟩
  have cj : ∀ (T : Ω ≃ₐ[M0] Ω) (γ : Ω ≃ₐ[M] Ω), ∃ γ' : Ω ≃ₐ[M] Ω, ∀ z : Ω, γ' (T z) = T (γ z) := fun T γ =>
    CurveSurfaceGroup.as_conj T.toRingEquiv (fun z => ⟨a (r T⁻¹) z, by
      rw [← r3]
      exact T.apply_symm_apply _⟩) γ
  let J : Subgroup (Ω ≃ₐ[M0] Ω) := I.map j
  have hJ : J.Normal := ⟨by
    rintro _ ⟨γ, h, rfl⟩ T
    obtain ⟨γ', h'⟩ := cj T γ
    refine ⟨γ', hs T γ γ' h' h, ?_⟩
    rw [eq_mul_inv_iff_mul_eq]
    exact AlgEquiv.ext h'⟩
  have hC : IsClosed (J : Set (Ω ≃ₐ[M0] Ω)) := by
    rw [Subgroup.coe_map]
    exact j1.isClosedMap _ hI
  have hT : TotallyDisconnectedSpace ((Ω ≃ₐ[M0] Ω) ⧸ J) := CurveSurfaceGroup.totallyDisconnectedSpace_quotient_of_isClosed₄ J hC
  let π : ((Ω ≃ₐ[M0] Ω) ⧸ J) →* Γ := QuotientGroup.lift J r (by
    rintro _ ⟨γ, -, rfl⟩
    exact j3 γ)
  let ρ : (Ω ≃ₐ[M] Ω) →* π.ker := ((QuotientGroup.mk' J).comp j).codRestrict π.ker j3
  have hρ : ∀ γ : Ω ≃ₐ[M] Ω, ρ γ = 1 ↔ γ ∈ I := fun γ =>
    Subtype.ext_iff.trans ((QuotientGroup.eq_one_iff (j γ)).trans (Subgroup.mem_map_iff_mem j2))
  have hk : ρ.ker = I := Subgroup.ext hρ
  let K : IntermediateField M Ω := IntermediateField.fixedField ρ.ker
  have hK : ∀ z : Ω, z ∈ K ↔ ∀ γ ∈ I, γ z = z := fun z => by
    rw [← hk]
    exact IntermediateField.mem_fixedField_iff _ _
  obtain ⟨Ψ, hΨ⟩ := CurveSurfaceGroup.as_restr (M := K) (MulSemiringAction.toRingAut (Ω ≃ₐ[M0] Ω) Ω) fun T z =>
    ⟨⟨T z, (hK _).2 fun γ h => by
      obtain ⟨γ', h'⟩ := cj T⁻¹ γ
      have h1 := h' (T z)
      have h2 : T⁻¹ (T z) = z := T.symm_apply_apply _
      rw [h2, (hK _).1 z.2 γ' (hs _ _ _ h' h)] at h1
      conv_rhs => rw [h1]
      exact (T.apply_symm_apply _).symm⟩, rfl⟩
  have hΨ' : ∀ (T : Ω ≃ₐ[M0] Ω) (z : K), (Ψ T z : Ω) = T z := fun T z => (hΨ T z).symm
  let Φ : ((Ω ≃ₐ[M0] Ω) ⧸ J) →* RingAut K := QuotientGroup.lift J Ψ (by
    rintro _ ⟨γ, h, rfl⟩
    exact RingEquiv.ext fun z => Subtype.ext ((hΨ' _ z).trans ((hK _).1 z.2 γ h)))
  refine ⟨(Ω ≃ₐ[M0] Ω) ⧸ J, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, hT,
    π, ρ, Φ, (QuotientGroup.isQuotientMap_mk J).continuous_iff.2 r1, fun σ => ?_,
    (QuotientGroup.continuous_mk.comp j1).subtype_mk _, ?_, hρ, ?_, fun z => ?_, fun γ z => hΨ' (j γ) z,
    fun e z => ?_, fun T h => ?_⟩
  · obtain ⟨T, rfl⟩ := r2 σ
    exact ⟨(T : (Ω ≃ₐ[M0] Ω) ⧸ J), rfl⟩
  · rintro ⟨e, he⟩
    obtain ⟨T, rfl⟩ := QuotientGroup.mk_surjective e
    obtain ⟨γ, rfl⟩ := j4 T fun z => by
      rw [r3, show r T = 1 from he, map_one]
      rfl
    exact ⟨γ, rfl⟩
  · refine (injective_iff_map_eq_one Φ).2 fun e he => ?_
    obtain ⟨T, rfl⟩ := QuotientGroup.mk_surjective e
    have h1 : ∀ z : K, T z = z := fun z => by
      rw [← hΨ', show Ψ T = 1 from he]
      rfl
    obtain ⟨γ, rfl⟩ := j4 T fun z => h1 (algebraMap M K z)
    have h2 : K.fixingSubgroup = ρ.ker :=
      InfiniteGalois.fixingSubgroup_fixedField ⟨ρ.ker, by rw [hk]; exact hI⟩
    refine (QuotientGroup.eq_one_iff _).2 ⟨γ, ?_, rfl⟩
    rw [← hk, ← h2]
    exact (IntermediateField.mem_fixingSubgroup_iff _ _).2 fun z hz => h1 ⟨z, hz⟩
  · refine (QuotientGroup.isQuotientMap_mk J).isOpen_preimage.1 ?_
    convert CurveSurfaceGroup.isOpen_setOf_algEquiv_apply_eq (M := M0) (z : Ω) (z : Ω) using 1
    ext T
    exact Subtype.ext_iff.trans (Eq.congr_left (hΨ' T z))
  · obtain ⟨T, rfl⟩ := QuotientGroup.mk_surjective e
    exact Subtype.ext ((hΨ' T _).trans (r3 T z))
  · have : IsAlgClosure K Ω := ⟨inferInstance, inferInstance⟩
    have h1 : ∀ z : K, IsAlgClosure.equivOfEquiv Ω Ω T (z : Ω) = (T z : Ω) :=
      IsAlgClosure.equivOfEquiv_algebraMap Ω Ω T
    let T' : Ω ≃ₐ[M0] Ω := AlgEquiv.ofRingEquiv (f := IsAlgClosure.equivOfEquiv Ω Ω T) fun m => by
      rw [IsScalarTower.algebraMap_apply M0 M Ω]
      exact (h1 (algebraMap M K _)).trans (congrArg Subtype.val (h _ (hF m)))
    exact ⟨(T' : (Ω ≃ₐ[M0] Ω) ⧸ J), RingEquiv.ext fun z => Subtype.ext ((hΨ' T' z).trans (h1 z))⟩

end
end AbsoluteGrothendieck.CurveGroupType.ArithmeticGroup
