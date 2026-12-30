import Gln.Functoriality.SmallRank.EtaleCohomology.Foundations.Frobenius
open CategoryTheory Limits AlgebraicGeometry Opposite
noncomputable section
namespace EtaleCohomologyTheory
variable {Λ : Type} [CommRing Λ] {W X Y Z C : SmallScheme₂}

theorem exists_isBC_pullback_cart {c : C ⟶ X} {P : D Λ X} (φ : DerivedArrowOver c 0 (done Λ C) P) {T : SmallScheme₂} (x : T ⟶ X) :
    ∃ (φ1 : DerivedArrowOver (pullback.snd c x) 0 (done Λ (pullback c x)) ((derivedEtalePullback Λ x).obj P)),
      IsBC φ1 φ (DerivedArrowOver.u (pullback.fst c x)) (DerivedArrowOver.cartesianArrow x P) :=
  exists_isBC (IsPullback.of_hasPullback c x) φ _ _ (DerivedArrowOver.cst_isCartesianOfDegree _) (DerivedArrowOver.cart_isCartesianOfDegree x P)

theorem IsBC.wtTau {c : C ⟶ X} {P : D Λ X} {φ : DerivedArrowOver c 0 (done Λ C) P} {T X1 : SmallScheme₂} {x : T ⟶ X}
    {g1 : X1 ⟶ C} {c1 : X1 ⟶ T} {P1 : D Λ T} {φ1 : DerivedArrowOver c1 0 (done Λ X1) P1} {χ1 : DerivedArrowOver x 0 P1 P}
    (hb : IsBC φ1 φ (DerivedArrowOver.u g1) χ1) (τ : DerivedArrowOver (𝟙 X) 0 (done Λ X) P) :
    ∃ τ1 : DerivedArrowOver (𝟙 T) 0 (done Λ T) P1, τ1.comp χ1 x 0 = (DerivedArrowOver.u x).comp τ x 0 :=
  (hb.c₂.bij (𝟙 T) x (Category.id_comp x) 0 0 (add_zero 0) (done Λ T)).2 _

theorem IsBC.wtTrans {c : C ⟶ X} {P : D Λ X} {φ : DerivedArrowOver c 0 (done Λ C) P} {X' C' : SmallScheme₂} {g : X' ⟶ X}
    {g' : C' ⟶ C} {c' : C' ⟶ X'} {P' : D Λ X'} {φ' : DerivedArrowOver c' 0 (done Λ C') P'} {χ : DerivedArrowOver g 0 P' P}
    (hb : IsBC φ' φ (DerivedArrowOver.u g') χ) {T X1 : SmallScheme₂} {x : T ⟶ X'} {g1 : X1 ⟶ C'} {c1 : X1 ⟶ T} {P1 : D Λ T}
    {φ1 : DerivedArrowOver c1 0 (done Λ X1) P1} {χ1 : DerivedArrowOver x 0 P1 P'} (hb1 : IsBC φ1 φ' (DerivedArrowOver.u g1) χ1) :
    IsBC φ1 φ (DerivedArrowOver.u (g1 ≫ g')) (χ1.comp χ (x ≫ g) 0) where
  sq := hb1.sq.paste_horiz hb.sq
  c₁ := DerivedArrowOver.cst_isCartesianOfDegree _
  c₂ := hb1.c₂.comp hb.c₂ rfl (by omega)
  w := by
    rw [← DerivedArrowOver.comp_assoc (ef := g1 ≫ c') (a := 0) φ1 χ1 χ hb1.sq.w.symm rfl
      (by rw [Category.assoc, Category.assoc, hb.sq.w]) (by omega) (by omega) (by omega), hb1.w,
      DerivedArrowOver.comp_assoc (fg := g' ≫ c) (b := 0) _ φ' χ rfl hb.sq.w.symm (by rw [Category.assoc, Category.assoc, hb.sq.w])
        (by omega) (by omega) (by omega), hb.w,
      ← DerivedArrowOver.comp_assoc (ef := g1 ≫ g') (a := 0) _ _ φ rfl rfl rfl (by omega) (by omega)
        (by omega), DerivedArrowOver.cst_comp]

theorem IsBC.wtTransTau {X' T : SmallScheme₂} {g : X' ⟶ X} {x : T ⟶ X'} {P : D Λ X} {P' : D Λ X'} {P1 : D Λ T}
    {χ : DerivedArrowOver g 0 P' P} {χ1 : DerivedArrowOver x 0 P1 P'} {τ : DerivedArrowOver (𝟙 X) 0 (done Λ X) P} {τ' : DerivedArrowOver (𝟙 X') 0 (done Λ X') P'}
    {τ1 : DerivedArrowOver (𝟙 T) 0 (done Λ T) P1} (hτ : τ'.comp χ g 0 = (DerivedArrowOver.u g).comp τ g 0)
    (hτ1 : τ1.comp χ1 x 0 = (DerivedArrowOver.u x).comp τ' x 0) :
    τ1.comp (χ1.comp χ (x ≫ g) 0) (x ≫ g) 0 = (DerivedArrowOver.u (x ≫ g)).comp τ (x ≫ g) 0 := by
  rw [← DerivedArrowOver.comp_assoc (ef := x) (a := 0) τ1 χ1 χ (Category.id_comp x) rfl rfl (by omega) (by omega) (by omega),
    hτ1, DerivedArrowOver.comp_assoc (fg := g) (b := 0) _ τ' χ (Category.comp_id x) (Category.id_comp g) rfl (by omega)
      (by omega) (by omega), hτ,
    ← DerivedArrowOver.comp_assoc (ef := x ≫ g) (a := 0) _ _ τ rfl (Category.comp_id g) (Category.comp_id _) (by omega)
      (by omega) (by omega), DerivedArrowOver.cst_comp]

end EtaleCohomologyTheory
