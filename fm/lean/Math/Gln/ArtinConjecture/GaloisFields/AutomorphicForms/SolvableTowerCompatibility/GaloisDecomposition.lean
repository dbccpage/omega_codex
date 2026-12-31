import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.SolvableTowerCompatibility.AbelianRestriction
set_option autoImplicit false
open NumberField IsDedekindDomain Filter
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.AbelianParameterLocalExtension
open ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par ArtinGalois.LocalGlobalCompatibilityInputs ArtinGalois.E ArtinGalois.BaseChangeIntermediate ArtinGalois.EL

theorem ext_top {F E L : Type} [Field F] [Field E] [Field L] [Algebra F E] [Algebra F L] {s : Set E}
    (hs : IntermediateField.adjoin F s = ⊤) {φ₁ φ₂ : E →ₐ[F] L} (h : ∀ x ∈ s, φ₁ x = φ₂ x) : φ₁ = φ₂ := by
  have := IntermediateField.algHom_ext_of_eq_adjoin F (S := ⊤) hs.symm
    (φ₁ := φ₁.comp (IntermediateField.topEquiv : (⊤ : IntermediateField F E) ≃ₐ[F] E).toAlgHom)
    (φ₂ := φ₂.comp (IntermediateField.topEquiv : (⊤ : IntermediateField F E) ≃ₐ[F] E).toAlgHom) (fun x hx => h x hx)
  ext x
  exact congrArg (fun φ => φ ⟨x, IntermediateField.mem_top⟩) this

theorem top_of_uniq {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
    (E : IntermediateField K M)
    (hu : ∀ τ₁ τ₂ : M →+* AlgebraicClosure M, (∀ x : E, τ₁ x = τ₂ x) → τ₁ = τ₂) : E = ⊤ := by
  by_contra hE
  have hcard := AlgHom.card E M (AlgebraicClosure M)
  have h1 : Module.finrank E M ≠ 1 := fun h => hE (IntermediateField.finrank_eq_one_iff_eq_top.1 h)
  have h2 : 1 < Fintype.card (M →ₐ[E] AlgebraicClosure M) := by
    rw [hcard]; have := Module.finrank_pos (R := E) (M := M); omega
  obtain ⟨τ₁, τ₂, hne⟩ := Fintype.exists_pair_of_one_lt_card h2
  apply hne
  apply AlgHom.coe_ringHom_injective
  apply hu
  intro x
  show τ₁ (algebraMap E M x) = τ₂ (algebraMap E M x)
  rw [τ₁.commutes, τ₂.commutes]

section dec
variable {K C : Type} [Field K] [NumberField K] [Field C] [NumberField C]

theorem dec_uniq (d : Dec ℚ K C) (i : Fin d.r) {N : Type} [Field N] (τ₁ τ₂ : d.M i →+* N)
    (h1 : τ₁.comp (@algebraMap K (d.M i) _ _ (d.a₁ i)) = τ₂.comp (@algebraMap K (d.M i) _ _ (d.a₁ i)))
    (h2 : τ₁.comp (@algebraMap C (d.M i) _ _ (d.a₂ i)) = τ₂.comp (@algebraMap C (d.M i) _ _ (d.a₂ i))) : τ₁ = τ₂ := by
  have hc : (τ₁.comp (@algebraMap K (d.M i) _ _ (d.a₁ i))).comp (algebraMap ℚ K) =
      (τ₁.comp (@algebraMap C (d.M i) _ _ (d.a₂ i))).comp (algebraMap ℚ C) := Subsingleton.elim _ _
  obtain ⟨p, -, hu⟩ := d.univ N _ _ hc
  have e1 := hu ⟨i, τ₁⟩ ⟨rfl, rfl⟩
  have e2 := hu ⟨i, τ₂⟩ ⟨h1.symm, h2.symm⟩
  have := e2.trans e1.symm
  exact (eq_of_heq (Sigma.mk.inj_iff.1 this).2).symm

theorem dec_gal (d : Dec ℚ K C) [IsGalois ℚ C] (hab : ∀ s t : Gal(C/ℚ), s * t = t * s) (i : Fin d.r) :
    letI := d.nf i; letI := d.a₁ i; IsGalois K (d.M i) ∧ Group.IsNilpotent Gal(d.M i/K) := by
  letI := d.nf i; letI := d.a₁ i; letI := d.a₂ i
  obtain ⟨α, hα⟩ := Field.exists_primitive_element ℚ C
  set αM := algebraMap C (d.M i) α with hαM
  have gen : IntermediateField.adjoin K {αM} = ⊤ := by
    refine top_of_uniq _ fun τ₁ τ₂ h => dec_uniq d i τ₁ τ₂ ?_ ?_
    · ext x
      exact h ⟨algebraMap K (d.M i) x, IntermediateField.algebraMap_mem _ x⟩
    · have := ext_top hα (φ₁ := (τ₁.comp (algebraMap C (d.M i))).toRatAlgHom)
        (φ₂ := (τ₂.comp (algebraMap C (d.M i))).toRatAlgHom) (fun x hx => by
          rw [Set.mem_singleton_iff.1 hx]
          exact h ⟨αM, IntermediateField.mem_adjoin_simple_self K αM⟩)
      ext x
      exact congrArg (fun φ : C →ₐ[ℚ] _ => φ x) this
  have hint : IsIntegral ℚ α := Algebra.IsIntegral.isIntegral α
  set P := (minpoly ℚ α).map (algebraMap ℚ K) with hP
  have hroot : αM ∈ P.rootSet (d.M i) := by
    rw [Polynomial.mem_rootSet]
    refine ⟨Polynomial.map_ne_zero (minpoly.ne_zero hint), ?_⟩
    rw [hP, Polynomial.aeval_map_algebraMap, hαM, Polynomial.aeval_algebraMap_apply, minpoly.aeval, map_zero]
  haveI : P.IsSplittingField K (d.M i) := by
    refine isSplittingField_iff_intermediateField.2 ⟨?_, ?_⟩
    · rw [hP, Polynomial.map_map, show (algebraMap K (d.M i)).comp (algebraMap ℚ K) =
        (algebraMap C (d.M i)).comp (algebraMap ℚ C) from Subsingleton.elim _ _, ← Polynomial.map_map]
      exact (Normal.splits inferInstance α).map _
    · rw [eq_top_iff, ← gen]
      exact IntermediateField.adjoin.mono _ _ _ (Set.singleton_subset_iff.2 hroot)
  have hsep : P.Separable := ((minpoly.irreducible hint).separable).map
  haveI hG : IsGalois K (d.M i) := IsGalois.of_separable_splitting_field hsep
  refine ⟨hG, ?_⟩
  have hcomm : ∀ s t : Gal(d.M i/K), s * t = t * s := by
    intro s t
    have key : ∀ u : Gal(d.M i/K), u αM = algebraMap C (d.M i) ((u.restrictScalars ℚ).restrictNormal C α) := fun u => by
      rw [AlgEquiv.restrictNormal_commutes]; rfl
    have e : ∀ u v : Gal(d.M i/K), (u * v) αM =
        algebraMap C (d.M i) ((u.restrictScalars ℚ).restrictNormal C ((v.restrictScalars ℚ).restrictNormal C α)) := by
      intro u v
      have h1 : v αM = algebraMap C (d.M i) ((v.restrictScalars ℚ).restrictNormal C α) := key v
      rw [AlgEquiv.mul_apply, h1]
      exact (AlgEquiv.restrictNormal_commutes (u.restrictScalars ℚ) C _).symm
    have := ext_top gen (φ₁ := (s * t).toAlgHom) (φ₂ := (t * s).toAlgHom) (fun x hx => by
      rw [Set.mem_singleton_iff.1 hx]
      show (s * t) αM = (t * s) αM
      rw [e, e]
      congr 1
      exact congrArg (fun g : Gal(C/ℚ) => g α) (hab ((s.restrictScalars ℚ).restrictNormal C) ((t.restrictScalars ℚ).restrictNormal C)))
    exact AlgEquiv.coe_algHom_injective this
  letI : CommGroup Gal(d.M i/K) := { (inferInstance : Group Gal(d.M i/K)) with mul_comm := hcomm }
  infer_instance
end dec
end ArtinGaloisProofs.AbelianParameterLocalExtension
