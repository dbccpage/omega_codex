import Gln.Functoriality.SmallRank.EtaleCohomology.Foundations.EtaleSheaves
open CategoryTheory Limits AlgebraicGeometry Opposite
noncomputable section
namespace EtaleCohomologyTheory
section gal
variable {E L : Type} [Field E] [Field L] [Algebra E L]
theorem galois_spm_algEquiv_comp_spm_algebraMap (σ : L ≃ₐ[E] L) :
    specMapOfRingHom₂ (σ : L →+* L) ≫ specMapOfRingHom₂ (algebraMap E L) = specMapOfRingHom₂ (algebraMap E L) := by
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
  congr 2; ext x; simp
theorem spm_comp_eq_comp_spm {A B C : Type} [CommRing A] [CommRing B] [CommRing C] (f : A →+* B) (g : B →+* C) :
    specMapOfRingHom₂ (g.comp f) = specMapOfRingHom₂ g ≫ specMapOfRingHom₂ f := by
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
theorem exists_algEquiv_eq_comp_of_normal [Normal E L] {K : Type} [Field K] [Algebra E K] (a b : L →ₐ[E] K) :
    ∃ σ : L ≃ₐ[E] L, b = a.comp σ.toAlgHom := by
  let e := AlgEquiv.ofInjectiveField a
  have : Normal E a.fieldRange := Normal.of_algEquiv e
  let f : a.fieldRange →ₐ[E] K := b.comp e.symm.toAlgHom
  have hf : f.fieldRange = a.fieldRange := AlgHom.fieldRange_of_normal f
  have hb : ∀ x, b x ∈ a.fieldRange := fun x => by
    rw [← hf]; exact ⟨e x, show b (e.symm (e x)) = b x by rw [e.symm_apply_apply]⟩
  let τ : L →ₐ[E] L := e.symm.toAlgHom.comp (b.codRestrict a.fieldRange.toSubalgebra hb)
  refine ⟨AlgEquiv.ofBijective τ (AlgHom.normal_bijective E L L τ), ?_⟩
  ext x
  show b x = a (e.symm ⟨b x, hb x⟩)
  have := AlgEquiv.apply_symm_apply e ⟨b x, hb x⟩
  exact (congrArg Subtype.val this).symm
end gal
section eq
variable {Y S T : SmallScheme₂} (p : T ⟶ S) [FormallyUnramified p] [LocallyOfFiniteType p]
theorem exists_opens_comp_eq_of_residueField_eq (u v : Y ⟶ T) (huv : u ≫ p = v ≫ p) (y : Y)
    (hy : Y.fromSpecResidueField y ≫ u = Y.fromSpecResidueField y ≫ v) :
    ∃ W : Y.Opens, y ∈ W ∧ W.ι ≫ u = W.ι ≫ v := by
  let e := pullback.lift u v huv
  let D := pullback.diagonal p
  let W := e ⁻¹ᵁ D.opensRange
  have hj : Y.fromSpecResidueField y ≫ e = Y.fromSpecResidueField y ≫ u ≫ D := by
    apply pullback.hom_ext
    · simp only [Category.assoc, e, D, pullback.lift_fst, pullback.diagonal_fst, Category.comp_id]
    · simp only [Category.assoc, e, D, pullback.lift_snd, pullback.diagonal_snd, Category.comp_id, hy]
  have hyW : y ∈ W := by
    show e y ∈ D.opensRange
    let pt : Spec (Y.residueField y) := IsLocalRing.closedPoint (Y.residueField y)
    have h1 : (Y.fromSpecResidueField y) pt = y := Y.fromSpecResidueField_apply y pt
    rw [← h1, ← Scheme.Hom.comp_apply, hj]
    exact ⟨_, rfl⟩
  have hr : Set.range (W.ι ≫ e) ⊆ Set.range D := by
    rintro _ ⟨w, rfl⟩
    exact w.2
  let k := IsOpenImmersion.lift D (W.ι ≫ e) hr
  have hk : k ≫ D = W.ι ≫ e := IsOpenImmersion.lift_fac _ _ _
  refine ⟨W, hyW, ?_⟩
  have h1 : W.ι ≫ u = k := by
    rw [show u = e ≫ pullback.fst p p from (pullback.lift_fst _ _ _).symm, ← Category.assoc, ← hk, Category.assoc,
      pullback.diagonal_fst, Category.comp_id]
  have h2 : W.ι ≫ v = k := by
    rw [show v = e ≫ pullback.snd p p from (pullback.lift_snd _ _ _).symm, ← Category.assoc, ← hk, Category.assoc,
      pullback.diagonal_snd, Category.comp_id]
  rw [h1, h2]
end eq
end EtaleCohomologyTheory
