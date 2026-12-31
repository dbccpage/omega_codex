import Gln.ArtinConjecture.AllFieldsProofs.Analysis.EigenvalueSupport.Defs
set_option autoImplicit false

namespace ArtinAllFieldsProofs.InducedTowerSupport.Cone
open CategoryTheory CategoryTheory.Limits

universe v u

theorem quasiIso_iff_cone_acyclic {C : Type u} [Category.{v} C] [Abelian C] {X Y : CochainComplex C ℤ} (f : X ⟶ Y) :
    QuasiIso f ↔ (CochainComplex.mappingCone f).Acyclic := by
  rw [← HomotopyCategory.quotient_obj_mem_subcategoryAcyclic_iff_acyclic, ← HomologicalComplex.mem_quasiIso_iff,
    ← HomotopyCategory.quotient_map_mem_quasiIso_iff, HomotopyCategory.quasiIso_eq_trW_subcategoryAcyclic]
  have hT := HomotopyCategory.mappingCone_triangleh_distinguished f
  constructor
  · intro h
    rw [ObjectProperty.trW_iff] at h
    obtain ⟨Z, g, k, hT', hZ⟩ := h
    exact (HomotopyCategory.subcategoryAcyclic C).prop_of_iso
      (Pretriangulated.Triangle.π₃.mapIso
        (Pretriangulated.isoTriangleOfIso₁₂ _ _ hT' hT (Iso.refl _) (Iso.refl _)
          ((Category.comp_id _).trans (Category.id_comp _).symm))) hZ
  · exact fun h => ObjectProperty.trW.mk (HomotopyCategory.subcategoryAcyclic C) hT h

theorem nontrivial_homology_iff {K : Type} [CommRing K] {X Y : ArtinAllFields.OperatorCalculus.Cx K} (f : X ⟶ Y) :
    (∃ n : ℤ, ¬ Function.Bijective (HomologicalComplex.homologyMap f n).hom) ↔
      ∃ n : ℤ, Nontrivial ((CochainComplex.mappingCone f).homology n) := by
  rw [← not_iff_not]
  push Not
  have h1 : (∀ n : ℤ, Function.Bijective (HomologicalComplex.homologyMap f n).hom) ↔ QuasiIso f := by
    simp only [quasiIso_iff, quasiIsoAt_iff_isIso_homologyMap, ConcreteCategory.isIso_iff_bijective]
  have h2 : (∀ n : ℤ, Subsingleton ((CochainComplex.mappingCone f).homology n)) ↔
      (CochainComplex.mappingCone f).Acyclic := by
    simp only [HomologicalComplex.Acyclic, HomologicalComplex.exactAt_iff_isZero_homology, ModuleCat.isZero_iff_subsingleton]
  exact h1.trans ((quasiIso_iff_cone_acyclic f).trans h2.symm)

variable {R : Type} [CommRing R]

noncomputable def coneXEquiv {Q : ArtinAllFields.OperatorCalculus.Cx R} (φ : Q ⟶ Q) (i : ℤ) :
    (CochainComplex.mappingCone φ).X i ≃ₗ[R] (Q.X (i + 1) × Q.X i) :=
  ((HomologicalComplex.homotopyCofiber.XIsoBiprod φ i (i + 1) rfl) ≪≫ ModuleCat.biprodIsoProd _ _).toLinearEquiv

theorem finFree_cone {Q : ArtinAllFields.OperatorCalculus.Cx R} (hQ : FinFree Q) (φ : Q ⟶ Q) : FinFree (CochainComplex.mappingCone φ) where
  proj i :=
    have := hQ.proj i
    have := hQ.proj (i + 1)
    Module.Projective.of_equiv (coneXEquiv φ i).symm
  fin i :=
    have := hQ.fin i
    have := hQ.fin (i + 1)
    Module.Finite.equiv (coneXEquiv φ i).symm
  bdd := by
    obtain ⟨a, b, h⟩ := hQ.bdd
    refine ⟨a - 1, b, fun i hi => ?_⟩
    have := h i (by omega)
    have := h (i + 1) (by omega)
    exact (coneXEquiv φ i).toEquiv.subsingleton

theorem homology_coeff_cone {S : Type} [CommRing S] {g : R →+* S} (C : ArtinAllFields.OperatorCalculus.Coeff g) {Q Q' : ArtinAllFields.OperatorCalculus.Cx R} (φ : Q ⟶ Q') (n : ℤ) :
    Nontrivial ((C.cx.obj (CochainComplex.mappingCone φ)).homology n) ↔
      Nontrivial ((CochainComplex.mappingCone (C.cx.map φ)).homology n) :=
  ((HomologicalComplex.homologyFunctor _ _ n).mapIso
    (CochainComplex.mappingCone.mapHomologicalComplexIso φ C.F)).toLinearEquiv.toEquiv.nontrivial_congr

end ArtinAllFieldsProofs.InducedTowerSupport.Cone
