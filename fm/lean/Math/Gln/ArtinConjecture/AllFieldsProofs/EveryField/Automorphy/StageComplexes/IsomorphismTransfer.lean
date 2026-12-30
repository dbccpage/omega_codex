import Gln.ArtinConjecture.AllFieldsProofs.EveryField.Automorphy.StageComplexes.Statements
set_option autoImplicit false
set_option maxSynthPendingDepth 3
open ArtinAllFields.EF ArtinAllFields.EF.EveryFieldAutomorphy ArtinAllFields.EF.An CategoryTheory ArtinAllFieldsProofs.EfAuto ArtinAllFieldsProofs.EfAuto.AlgebraicModule ThetaMeasures.EfAuto.CharacteristicZeroChains
namespace ArtinAllFieldsProofs.EfAuto.StageDecomposition

theorem s2IsoNull_liftConj {R : Type} [CommRing R] {Y Z : ArtinAllFields.OperatorCalculus.Cx R} (e : Y ≅ Z) {I : Type} (f : I → End Y) (g : I → End Z)
    (hfg : ∀ i, e.inv ≫ f i ≫ e.hom = g i) (u : FreeAlgebra R I) :
    e.inv ≫ FreeAlgebra.lift R f u ≫ e.hom = FreeAlgebra.lift R g u := by
  induction u using FreeAlgebra.induction with
  | grade0 r =>
    rw [AlgHom.commutes, AlgHom.commutes, Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, End.one_def, End.one_def]
    erw [CategoryTheory.Linear.smul_comp, CategoryTheory.Linear.comp_smul, Category.id_comp, e.inv_hom_id]
  | grade1 i => simpa using hfg i
  | mul a b ha hb =>
    rw [map_mul, map_mul, ← ha, ← hb, End.mul_def, End.mul_def]
    simp
  | add a b ha hb =>
    rw [map_add, map_add, ← ha, ← hb]
    erw [Preadditive.add_comp, Preadditive.comp_add]

theorem s2IsoNull_holds : S2IsoNull := by
  intro R _ Y Z e I f g hfg u k hn
  rw [← s2IsoNull_liftConj e f g hfg u]
  obtain ⟨h₁, h₂, h⟩ := hn
  refine ⟨e.inv.f k ≫ h₁ ≫ e.hom.f (k - 1), e.inv.f (k + 1) ≫ h₂ ≫ e.hom.f k, ?_⟩
  rw [HomologicalComplex.comp_f, HomologicalComplex.comp_f, h]
  simp only [Preadditive.add_comp, Preadditive.comp_add, Category.assoc]
  congr 1
  · rw [e.inv.comm_assoc]
  · rw [e.hom.comm]

end ArtinAllFieldsProofs.EfAuto.StageDecomposition
