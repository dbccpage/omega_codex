import Gln.AlgebraicGeometry.Flattening.BlowupStatements

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace
open scoped nonZeroDivisors

universe u

namespace FlatteningTheory

namespace Comap

lemma bij {Y Z : Scheme.{u}} (j : Z ⟶ Y) [IsOpenImmersion j] (V : Y.Opens) (W : Z.Opens)
    (h : j ''ᵁ W = V) (e : W ≤ j ⁻¹ᵁ V) : Function.Bijective (j.appLE V W e).hom := by
  subst h
  rw [← Scheme.Hom.appIso_hom']
  exact ConcreteCategory.bijective_of_isIso (j.appIso W).hom

lemma of_open {Y Z : Scheme.{u}} (I : Y.IdealSheafData) (j : Z ⟶ Y) [IsOpenImmersion j]
    (V : Y.affineOpens) (W : Z.affineOpens) (e : W.1 ≤ j ⁻¹ᵁ V.1) :
    (I.comap j).ideal W = (I.ideal V).map (j.appLE V.1 W.1 e).hom := by
  have hle : j ''ᵁ W.1 ≤ V.1 := by
    rintro _ ⟨x, hx, rfl⟩; exact e hx
  rw [Scheme.IdealSheafData.ideal_comap_of_isOpenImmersion,
    ← I.map_ideal' (U := ⟨j ''ᵁ W.1, W.2.image_of_isOpenImmersion j⟩) (V := V) (homOfLE hle).op,
    ← Scheme.Hom.appLE_appIso_inv j e, CommRingCat.hom_comp, ← Ideal.map_map]
  exact Ideal.comap_map_of_bijective _ (ConcreteCategory.bijective_of_isIso (j.appIso W.1).inv)

lemma of_affine {S Y : Scheme.{u}} [IsAffine S] [IsAffine Y] (I : S.IdealSheafData) (g : Y ⟶ S) :
    (I.comap g).ideal ⟨⊤, isAffineOpen_top Y⟩ =
      (I.ideal ⟨⊤, isAffineOpen_top S⟩).map (g.appLE ⊤ ⊤ le_rfl).hom := by
  have key : ∀ J : Y.IdealSheafData, (J.map g).ideal ⟨⊤, isAffineOpen_top S⟩ =
      (J.ideal ⟨⊤, isAffineOpen_top Y⟩).comap (g.appLE ⊤ ⊤ le_rfl).hom := fun J => by
    rw [Scheme.IdealSheafData.ideal_map_of_isAffineHom, Scheme.Hom.app_eq_appLE]
    rfl
  refine le_antisymm ?_ ?_
  · obtain ⟨J, hJ⟩ := (Scheme.IdealSheafData.equivOfIsAffine (X := Y)).surjective
      ((I.ideal ⟨⊤, isAffineOpen_top S⟩).map (g.appLE ⊤ ⊤ le_rfl).hom)
    replace hJ := (Scheme.IdealSheafData.equivOfIsAffine_apply J).symm.trans hJ
    have : I.comap g ≤ J := Scheme.IdealSheafData.le_map_iff_comap_le.1
      (Scheme.IdealSheafData.le_of_isAffine (by rw [key, hJ]; exact Ideal.le_comap_map))
    exact (this _).trans hJ.le
  · rw [Ideal.map_le_iff_le_comap, ← key]
    exact Scheme.IdealSheafData.le_map_iff_comap_le.2 le_rfl _

end Comap

open Comap in
theorem rowComap : RowComap.{u} := by
  intro S Y I g V W e
  have : IsAffine V.1 := V.2
  have : IsAffine W.1 := W.2
  have eW : (⊤ : W.1.toScheme.Opens) ≤ W.1.ι ⁻¹ᵁ W.1 := by simp
  have eV : (⊤ : V.1.toScheme.Opens) ≤ V.1.ι ⁻¹ᵁ V.1 := by simp
  have hb := bij W.1.ι W.1 ⊤ W.1.ι_image_top eW
  have h1 := of_open (I.comap g) W.1.ι W ⟨⊤, isAffineOpen_top _⟩ eW
  have h2 := of_open I V.1.ι V ⟨⊤, isAffineOpen_top _⟩ eV
  have h3 := of_affine (I.comap V.1.ι) (g.resLE V.1 W.1 e)
  have h4 : ∀ (a b : W.1.toScheme ⟶ S) (_ : a = b) e e', a.appLE V.1 ⊤ e = b.appLE V.1 ⊤ e' := by
    rintro a _ rfl _ _; rfl
  have h5 : V.1.ι.appLE V.1 ⊤ eV ≫ (g.resLE V.1 W.1 e).appLE ⊤ ⊤ le_rfl =
      g.appLE V.1 W.1 e ≫ W.1.ι.appLE W.1 ⊤ eW :=
    (Scheme.Hom.appLE_comp_appLE _ _ _ _ _ _ _).trans
      ((h4 _ _ (g.resLE_comp_ι e) _ _).trans (Scheme.Hom.appLE_comp_appLE _ _ _ _ _ _ _).symm)
  rw [h2, ← Scheme.IdealSheafData.comap_comp, g.resLE_comp_ι e, Scheme.IdealSheafData.comap_comp,
    h1, Ideal.map_map, ← CommRingCat.hom_comp, h5, CommRingCat.hom_comp, ← Ideal.map_map] at h3
  rw [← Ideal.comap_map_of_bijective _ hb (I := (I.comap g).ideal W), h3,
    Ideal.comap_map_of_bijective _ hb]

end FlatteningTheory
