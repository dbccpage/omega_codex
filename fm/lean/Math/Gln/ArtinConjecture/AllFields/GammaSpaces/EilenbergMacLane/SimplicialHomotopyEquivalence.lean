import Gln.ArtinConjecture.AllFields.GammaSpaces.Simplicial.DiagonalLemma
open CategoryTheory Limits Simplicial Opposite AlgebraicTopology HomologicalComplex
noncomputable section
namespace ArtinAllFields.GammaSpaceModel.DerivedAdjunctionRoofs

variable {A : Type*} [Category* A] [Abelian A]

variable (A) in
lemma doldKan : ∃ (N : SimplicialObject A ⥤ ChainComplex A ℕ) (j : N ⟶ alternatingFaceMapComplex A), N.IsEquivalence ∧ (∀ X, QuasiIso (j.app X)) ∧
    ∀ V i, IsZero ((N.obj ((Functor.const _).obj V)).X (i + 1)) := by
  refine ⟨normalizedMooreComplex A, inclusionOfMooreComplex A, (Abelian.DoldKan.equivalence (A := A)).isEquivalence_functor, fun X =>
    (DoldKan.homotopyEquivNormalizedMooreComplexAlternatingFaceMapComplex (Y := X)).quasiIso_hom, fun V i => ?_⟩
  have := IsZero.of_mono_eq_zero (NormalizedMooreComplex.objX ((Functor.const _).obj V) (i + 1)).arrow ((Category.comp_id _).symm.trans
    (DoldKan.HigherFacesVanish.inclusionOfMooreComplexMap (X := (Functor.const _).obj V) i 0 (by omega)))
  exact this

theorem exists_sHtpy [∀ V : A, Projective V] {X Y : SimplicialObject A} (f : X ⟶ Y) (hf : QuasiIso ((alternatingFaceMapComplex A).map f)) :
    ∃ g : Y ⟶ X, Nonempty (SimplicialObjectHomotopy (𝟙 _) (f ≫ g)) ∧ Nonempty (SimplicialObjectHomotopy (𝟙 _) (g ≫ f)) := by
  obtain ⟨N, j, _, _, h₀⟩ := doldKan A
  have : N.Additive := Functor.additive_of_preserves_binary_products N
  have key {X Y : SimplicialObject A} (u v : X ⟶ Y) (h : Homotopy (N.map u) (N.map v)) : Nonempty (SimplicialObjectHomotopy v u) := by
    have : Epi (DiagonalLemma.pr Y) := (DiagonalLemma.shortExact Y).epi_g
    obtain ⟨w, hw⟩ := N.map_surjective (Homotopy.nullHomotopicMap fun a b => Projective.factorThru (h.hom a b) ((N.map (DiagonalLemma.pr Y)).f b))
    have h₁ : w ≫ DiagonalLemma.pr Y = u - v := N.map_injective (by
      rw [N.map_comp, hw, Homotopy.nullHomotopicMap_comp, N.map_sub]
      simp only [Projective.factorThru_comp]
      ext i; exact eq_sub_of_add_eq (h.comm i).symm)
    have h₂ : w ≫ DiagonalLemma.aug Y = 0 := N.map_injective (by
      rw [N.map_comp, hw, Homotopy.nullHomotopicMap_comp, N.map_zero]
      ext (_ | i)
      · rw [Homotopy.nullHomotopicMap_f_of_not_rel_left (k₁ := 1) (by simp) (by simp), (h₀ _ 0).eq_of_src (HomologicalComplex.d _ 1 0) 0]; simp
      · exact (h₀ _ i).eq_of_tgt _ _)
    have T := (DiagonalLemma.htpy Y).conj w (DiagonalLemma.pr Y)
    rw [Category.id_comp, h₁, Category.assoc, reassoc_of% h₂, zero_comp] at T
    exact ⟨fun n α => T.h n α + v.app n, by simp [T.nat], by simp [T.h₀], by simp [T.h₁]⟩
  have : QuasiIso (N.map f) := by rw [← quasiIso_iff_comp_right _ (j.app Y), j.naturality]; infer_instance
  obtain ⟨e, he⟩ := (ChainComplex.quasiIso_iff_of_projective _).1 this
  exact ⟨N.preimage e.inv, key _ _ (by simpa [← he] using e.homotopyHomInvId), key _ _ (by simpa [← he] using e.homotopyInvHomId)⟩

end ArtinAllFields.GammaSpaceModel.DerivedAdjunctionRoofs
