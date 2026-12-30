import Gln.Functoriality.SmallRank.EtaleCohomology.Foundations.Frobenius
import Gln.Functoriality.SmallRank.EtaleCohomology.Foundations.ExtAsArrows
open CategoryTheory Limits AlgebraicGeometry Opposite Abelian
noncomputable section
namespace EtaleCohomologyTheory
variable {Λ : Type} [CommRing Λ] {W X Y Z : SmallScheme₂}
theorem h0Equiv_map {F G : Sh Λ X} (a : F ⟶ G) (c) :
    h0Equiv G ((DerivedArrowOver.ofD₀ ((singleTerm₂ Λ X).map a)).act c 0) = (Γ' Λ X).map a (h0Equiv F c) := by
  obtain ⟨s, rfl⟩ := exists_eq_ofD_single_map₂ F c
  rw [DerivedArrowOver.act_id_map _ _ (by omega : (0:ℤ) + 0 = 0)]
  have := extEquiv_comp (Abelian.Ext.mk₀ s) (Abelian.Ext.mk₀ a) (rfl : 0 + 0 = 0)
  rw [extEquiv_mk₀, extEquiv_mk₀, Abelian.Ext.mk₀_comp_mk₀, extEquiv_mk₀] at this
  erw [← this]
  rw [h0Equiv_ofD₀, h0Equiv_ofD₀, Adjunction.homEquiv_naturality_right]
  rfl
lemma cstAdj_homEquiv_constantSheafPullbackIso (f : X ⟶ Y) (M : ModuleCat.{0} Λ) (F : Sh Λ X)
    (g : (pb Λ f).obj ((cst Λ Y).obj M) ⟶ F) :
    (cstAdj Λ X).homEquiv _ _ ((constantSheafPullbackIso Λ f).inv.app M ≫ g) =
      ((cstAdj Λ Y).comp (etalePullbackPushAdj Λ f)).homEquiv _ _ g ≫ (pushΓ Λ f).hom.app F := by
  rw [← cancel_mono ((pushΓ Λ f).inv.app F), Category.assoc, Iso.hom_inv_id_app, Category.comp_id,
    Adjunction.homEquiv_unit, Adjunction.homEquiv_unit, Category.assoc, (pushΓ Λ f).inv.naturality,
    ← conj_constantSheafPullbackIso, ← Category.assoc, unit_conjugateEquiv, Category.assoc, ← Functor.map_comp,
    Iso.hom_inv_id_app_assoc]
lemma pbComp_id_left_inv_app (f : X ⟶ Y) (h : 𝟙 X ≫ f = f) (G : Sh Λ Y) :
    (pbComp Λ (𝟙 X) f f h).inv.app G = (etalePullbackIdIso Λ X).inv.app ((pb Λ f).obj G) := by
  have := congr_app (pbComp_id_left Λ f h) G
  simp only [NatTrans.comp_app, Functor.whiskerLeft_app, Functor.rightUnitor_hom_app] at this
  rw [← cancel_epi ((pbComp Λ (𝟙 X) f f h).hom.app G), Iso.hom_inv_id_app, this]
  simp
lemma pbComp_id_right_inv_app (f : X ⟶ Y) (h : f ≫ 𝟙 Y = f) (G : Sh Λ Y) :
    (pbComp Λ f (𝟙 Y) f h).inv.app G = (pb Λ f).map ((etalePullbackIdIso Λ Y).inv.app G) := by
  have := congr_app (pbComp_id_right Λ f h) G
  simp only [NatTrans.comp_app, Functor.whiskerRight_app, Functor.leftUnitor_hom_app] at this
  rw [← cancel_epi ((pbComp Λ f (𝟙 Y) f h).hom.app G), Iso.hom_inv_id_app, this]
  simp [← Functor.map_comp]
theorem h0Equiv_act {f : X ⟶ Y} {F : Sh Λ X} {G : Sh Λ Y} (a : (pb Λ f).obj G ⟶ F) (c) :
    h0Equiv F ((DerivedArrowOver.ofSh a).act c 0) =
      (pushΓ Λ f).hom.app F ((Γ' Λ Y).map ((etalePullbackPushAdj Λ f).homEquiv _ _ a) (h0Equiv G c)) := by
  obtain ⟨s, rfl⟩ := exists_eq_ofD_single_map₂ G c
  obtain ⟨t, ht⟩ := exists_eq_ofD_single_map₂ F ((DerivedArrowOver.ofSh a).act (DerivedArrowOver.ofD₀ ((singleTerm₂ Λ Y).map s)) 0)
  have key := DerivedArrowOver.act_comp_u (DerivedArrowOver.ofSh a) (DerivedArrowOver.ofD₀ ((singleTerm₂ Λ Y).map s)) (by omega : (0:ℤ) + 0 = 0)
  rw [ht, DerivedArrowOver.ofD_degreeZero_single_map, DerivedArrowOver.ofD_degreeZero_single_map, DerivedArrowOver.u, DerivedArrowOver.cst, DerivedArrowOver.ofSh_comp _ _ (Category.id_comp f),
    DerivedArrowOver.ofSh_comp _ _ (Category.comp_id f)] at key
  have e := DerivedArrowOver.ofSh_bij.1 key
  rw [pbComp_id_left_inv_app, pbComp_id_right_inv_app, ← Category.assoc ((pb Λ (𝟙 X)).map _),
    (etalePullbackIdIso Λ X).hom.naturality, Category.assoc, Iso.inv_hom_id_app_assoc, ← Functor.map_comp_assoc,
    Iso.inv_hom_id_app_assoc] at e
  have et : t = (constantSheafPullbackIso Λ f).inv.app _ ≫ (pb Λ f).map s ≫ a := (Iso.eq_inv_comp ((constantSheafPullbackIso Λ f).app _)).2 e
  rw [ht, h0Equiv_ofD₀, h0Equiv_ofD₀, et, cstAdj_homEquiv_constantSheafPullbackIso, Adjunction.comp_homEquiv, Equiv.trans_apply,
    Adjunction.homEquiv_naturality_left, Adjunction.homEquiv_naturality_right]
  rfl
end EtaleCohomologyTheory
