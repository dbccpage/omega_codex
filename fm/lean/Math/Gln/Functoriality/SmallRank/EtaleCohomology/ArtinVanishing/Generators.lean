import Gln.Functoriality.SmallRank.EtaleCohomology.Foundations.Frobenius
open CategoryTheory Limits AlgebraicGeometry Opposite Pretriangulated
noncomputable section
namespace EtaleCohomologyTheory
variable {Λ : Type} [CommRing Λ] {X Y : SmallScheme₂}

abbrev hpMap {K R : D Λ X} (q : K ⟶ R) {T : SmallScheme₂} (a : T ⟶ X) : DerivedArrowOver (𝟙 T) 0 ((derivedEtalePullback Λ a).obj R) ((derivedEtalePullback Λ a).obj K) :=
  DerivedArrowOver.ofD₀ ((derivedEtalePullback Λ a).map q)

theorem hpMap_comp_cart {K R : D Λ X} (q : K ⟶ R) {T : SmallScheme₂} (a : T ⟶ X) :
    (hpMap q a).comp (DerivedArrowOver.cartesianArrow a K) a 0 = (DerivedArrowOver.cartesianArrow a R).comp (DerivedArrowOver.ofD₀ q) a 0 := by
  have h1 := DerivedArrowOver.ofD_comp_hom (ShiftedHom.mk₀ (0 : ℤ) rfl ((derivedEtalePullback Λ a).map q)) (DerivedArrowOver.cartesianArrow a K) (k := 0) (by simp)
  have h2 := DerivedArrowOver.comp_ofD_hom (DerivedArrowOver.cartesianArrow a R) (ShiftedHom.mk₀ (0 : ℤ) rfl q) (k := 0) (by simp)
  refine h1.trans (Eq.trans ?_ h2.symm)
  rw [ShiftedHom.map_mk₀]
  show (ShiftedHom.mk₀ (0 : ℤ) rfl (𝟙 _)).comp _ _ = ShiftedHom.comp _ (ShiftedHom.mk₀ (0 : ℤ) rfl (𝟙 _)) _
  rw [ShiftedHom.mk₀_id_comp, ShiftedHom.comp_mk₀_id]

theorem hpMap_res {K R : D Λ X} (q : K ⟶ R) {T T' : SmallScheme₂} (a : T ⟶ X) (b : T' ⟶ T) (a' : T' ⟶ X) (h : b ≫ a = a')
    (y : PullbackHypercohomologyAlong K a 0) (hy : (hpMap q a).act y 0 = 0) : (hpMap q a').act (y.res b a' h) 0 = 0 := by
  have e : (hpMap q a').comp (DerivedArrowOver.tr K b a a' h) b 0 = (DerivedArrowOver.tr R b a a' h).comp (hpMap q a) b 0 := by
    refine ((DerivedArrowOver.cart_isCartesianOfDegree a K).bij b a' h 0 0 (by simp) _).1 ?_
    show DerivedArrowOver.comp _ _ _ _ _ _ = DerivedArrowOver.comp _ _ _ _ _ _
    rw [DerivedArrowOver.comp_assoc (ef := b) (fg := a') (efg := a') (a := 0) (b := 0) (c := 0) _ _ _ (by simp) h h
        (by simp) (by simp) (by simp), DerivedArrowOver.tr_comp_cart_eq_cart, hpMap_comp_cart,
      DerivedArrowOver.comp_assoc (ef := b) (fg := a) (efg := a') (a := 0) (b := 0) (c := 0) _ _ _ (by simp) (by simp) h
        (by simp) (by simp) (by simp), hpMap_comp_cart,
      ← DerivedArrowOver.comp_assoc (ef := a') (fg := a) (efg := a') (a := 0) (b := 0) (c := 0) _ _ _ h (by simp) (by simp)
        (by simp) (by simp) (by simp), DerivedArrowOver.tr_comp_cart_eq_cart]
  unfold PullbackHypercohomologyAlong.res
  rw [DerivedArrowOver.act_act (ef := b) (d := 0) _ _ _ (by simp) (by simp) (by simp) (by simp), e,
    ← DerivedArrowOver.act_act (ef := b) (a := 0) _ _ _ (by simp) (by simp) (by simp) (by simp), hy]
  exact (DerivedArrowOver.actLinearMap _ 0 0 (by simp)).map_zero

theorem gen_one {U : SmallScheme₂} {h : U ⟶ X} {L : D Λ X} {η : done Λ U ⟶ (derivedEtalePullback Λ h).obj L} (hη : IsEtaleShriek η) [L.IsGE 0]
    [L.IsLE 0] (n : ℤ) (hL : Subsingleton (EtaleHypercohomology L n)) (F : Sh Λ X) (y : PullbackHypercohomologyAlong ((singleTerm₂ Λ X).obj F) h 0) :
    ∃ (S : Sh Λ X) (m : S ⟶ F), Subsingleton (EtaleHypercohomology ((singleTerm₂ Λ X).obj S) n) ∧
      ∀ (R : D Λ X) (q : (singleTerm₂ Λ X).obj F ⟶ R), (singleTerm₂ Λ X).map m ≫ q = 0 → (hpMap q h).act y 0 = 0 := by
  obtain ⟨S, ⟨e⟩⟩ := DerivedCategory.exists_iso_singleFunctor_obj_of_isGE_of_isLE L 0
  obtain ⟨y', rfl⟩ := (DerivedArrowOver.ofDEquiv _ _ 0).surjective y
  obtain ⟨a, ha⟩ := (hη 0 ((singleTerm₂ Λ X).obj F)).2 y'
  obtain ⟨a, rfl⟩ := (ShiftedHom.homEquiv (0 : ℤ) rfl).surjective a
  obtain ⟨m, hm⟩ := (singleTerm₂ Λ X).map_surjective (e.inv ≫ a)
  refine ⟨S, m, ?_, fun R q hq => ?_⟩
  · have : (DerivedArrowOver.ofD₀ e.hom).IsPush := (DerivedArrowOver.isPush_iff_isCartesianOfDegree _).2 ((DerivedArrowOver.ofD₀_isCartesianOfDegree _).2 inferInstance)
    exact (this.acyc n n (by simp)).2.subsingleton
  · have h0 : a ≫ q = 0 := by
      rw [hm, Category.assoc] at hq
      exact (cancel_epi e.inv).1 (hq.trans comp_zero.symm)
    rw [DerivedArrowOver.act_id_map _ _ (by simp)]
    refine (DerivedArrowOver.ofD_comp (ShiftedHom.mk₀ (0 : ℤ) rfl ((derivedEtalePullback Λ h).map q)) y' (k := 0) (by simp)).trans ?_
    have ha' : (ShiftedHom.mk₀ (0 : ℤ) rfl η).comp ((ShiftedHom.mk₀ (0 : ℤ) rfl a).map (derivedEtalePullback Λ h)) (add_zero 0) = y' := ha
    rw [← ha', ShiftedHom.map_mk₀, ShiftedHom.mk₀_comp_mk₀ _ _ _ rfl rfl, ShiftedHom.mk₀_comp_mk₀ _ _ _ rfl rfl,
      Category.assoc, ← Functor.map_comp, h0, Functor.map_zero, comp_zero, ShiftedHom.mk₀_zero]
    exact (DerivedArrowOver.ofDEquiv _ _ 0).map_zero

end EtaleCohomologyTheory
