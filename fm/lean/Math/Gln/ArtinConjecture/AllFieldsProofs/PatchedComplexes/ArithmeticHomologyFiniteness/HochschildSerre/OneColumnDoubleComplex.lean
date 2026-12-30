import Mathlib
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Classical
open CategoryTheory Limits MonoidalCategory

namespace ArtinAllFieldsProofs.NeatLevelResolution.HochschildSerreOneColumnComplex

theorem dbl_fin_homology_of_X {R : Type} [CommRing R] [IsNoetherianRing R] {ι : Type} {c : ComplexShape ι}
    (K : HomologicalComplex (ModuleCat.{0} R) c) (i : ι) (h : Module.Finite R (K.X i)) :
    Module.Finite R (K.homology i) := by
  have h1 : Module.Finite R (K.cycles i) :=
    Module.Finite.of_injective (K.iCycles i).hom ((ModuleCat.mono_iff_injective _).1 inferInstance)
  exact Module.Finite.of_surjective (K.homologyπ i).hom ((ModuleCat.epi_iff_surjective _).1 inferInstance)

universe u v

theorem dbl_comm_aux {C : Type u} [Category.{v} C] [MonoidalCategory C] {E : C} (u : E ≅ 𝟙_ C) {X Y : C}
    (d : X ⟶ Y) : ((whiskerRightIso u X) ≪≫ λ_ X).hom ≫ d = (E ◁ d) ≫ ((whiskerRightIso u Y) ≪≫ λ_ Y).hom := by
  simp only [Iso.trans_hom, whiskerRightIso_hom, Category.assoc]
  rw [← leftUnitor_naturality, ← whisker_exchange_assoc]

theorem exists_double_of_fin {R G : Type} [CommRing R] [IsNoetherianRing R] [Group G]
    (A : Rep.{0} R G) (h : ∀ n : ℕ, Module.Finite R (groupHomology A n)) :
    ∃ D : HomologicalComplex₂ (ModuleCat.{0} R) (ComplexShape.down ℕ) (ComplexShape.down ℕ),
      (∀ a b : ℕ, Module.Finite R ((((HomologicalComplex.homologyFunctor (ModuleCat.{0} R)
        (ComplexShape.down ℕ) b).mapHomologicalComplex (ComplexShape.down ℕ)).obj D).homology a)) ∧
        ∀ n : ℕ, Nonempty ((D.total (ComplexShape.down ℕ)).homology n ≅ groupHomology A n) := by
  let C := groupHomology.inhomogeneousChains A
  let U : ChainComplex (ModuleCat.{0} R) ℕ :=
    HomologicalComplex.tensorUnit (ModuleCat.{0} R) (ComplexShape.down ℕ)
  let D := (((curriedTensor (ModuleCat.{0} R)).mapBifunctorHomologicalComplex
    (ComplexShape.down ℕ) (ComplexShape.down ℕ)).obj U).obj C
  have hX : ∀ a b : ℕ, Module.Finite R ((D.X a).homology b) := by
    intro a b
    rcases Nat.eq_zero_or_pos a with rfl | ha
    · let e : D.X 0 ≅ C := HomologicalComplex.Hom.isoOfComponents
        (fun b => whiskerRightIso (HomologicalComplex.singleObjXSelf (ComplexShape.down ℕ) 0
          (𝟙_ (ModuleCat.{0} R))) (C.X b) ≪≫ λ_ (C.X b))
        (by
          intro b b' _
          exact dbl_comm_aux (HomologicalComplex.singleObjXSelf (ComplexShape.down ℕ) 0
            (𝟙_ (ModuleCat.{0} R))) (C.d b b'))
      have : Module.Finite R (C.homology b) := h b
      exact Module.Finite.of_surjective (HomologicalComplex.homologyMapIso e b).inv.hom
        ((ModuleCat.epi_iff_surjective _).1 inferInstance)
    · apply dbl_fin_homology_of_X
      have hz : IsZero (U.X a) := HomologicalComplex.isZero_single_obj_X _ _ _ _ (by omega)
      have hz' : IsZero ((D.X a).X b) := ((curriedTensor (ModuleCat.{0} R)).flip.obj (C.X b)).map_isZero hz
      have := ModuleCat.subsingleton_of_isZero hz'
      infer_instance
  refine ⟨D, fun a b => dbl_fin_homology_of_X _ a (hX a b),
    fun n => ⟨HomologicalComplex.homologyMapIso (HomologicalComplex.leftUnitor C) n⟩⟩

end ArtinAllFieldsProofs.NeatLevelResolution.HochschildSerreOneColumnComplex
