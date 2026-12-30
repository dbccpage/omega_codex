import Gln.Functoriality.SmallRank.EtaleCohomology.Foundations.EtaleSheaves
section
open CategoryTheory Limits AlgebraicGeometry Opposite Pretriangulated Abelian
noncomputable section
namespace EtaleCohomologyTheory
variable {Λ : Type} [CommRing Λ] {W X Y Z : SmallScheme₂}
lemma ofD_eq_mk {K L : D Λ X} {n : ℤ} (a : ShiftedHom L K n) :
    DerivedArrowOver.ofD a = DerivedArrowOver.mk ((derivedPullbackIdIso Λ X).hom.app L ≫ a) := by
  unfold DerivedArrowOver.ofD
  rw [ShiftedHom.mk₀_comp]
lemma ofD_bijective₂ (K L : D Λ X) (n : ℤ) : Function.Bijective (DerivedArrowOver.ofD : ShiftedHom L K n → _) := by
  have e : (DerivedArrowOver.ofD : ShiftedHom L K n → _) = fun a => DerivedArrowOver.mk ((derivedPullbackIdIso Λ X).hom.app L ≫ a) :=
    funext ofD_eq_mk
  rw [e]
  constructor
  · intro a b h
    exact (cancel_epi ((derivedPullbackIdIso Λ X).hom.app L)).1 h
  · intro b
    refine ⟨(derivedPullbackIdIso Λ X).inv.app L ≫ (show _ ⟶ _ from b), ?_⟩
    show (derivedPullbackIdIso Λ X).hom.app L ≫ (derivedPullbackIdIso Λ X).inv.app L ≫ _ = _
    rw [Iso.hom_inv_id_app_assoc]
def extEquiv (F G : Sh Λ X) (n : ℕ) : Ext F G n ≃ₗ[Λ] DerivedArrowOver (𝟙 X) n ((singleTerm₂ Λ X).obj G) ((singleTerm₂ Λ X).obj F) :=
  LinearEquiv.ofBijective { toFun := fun x => DerivedArrowOver.ofD x.hom
                            map_add' := fun x y => by
                              rw [Ext.add_hom, ofD_eq_mk, ofD_eq_mk, ofD_eq_mk]
                              exact Preadditive.comp_add _ _ _ _ _ _
                            map_smul' := fun r x => by
                              rw [Ext.smul_hom, ofD_eq_mk, ofD_eq_mk]
                              exact Linear.comp_smul _ _ _ _ _ _ } (by
    show Function.Bijective ((DerivedArrowOver.ofD : ShiftedHom _ _ _ → _) ∘ fun x : Ext F G n => x.hom)
    exact (ofD_bijective₂ _ _ _).comp Ext.homEquiv.bijective)
lemma extEquiv_apply {F G : Sh Λ X} {n : ℕ} (x : Ext F G n) : extEquiv F G n x = DerivedArrowOver.ofD x.hom := rfl
theorem extEquiv_comp {F G H : Sh Λ X} {a b c : ℕ} (x : Ext F G a) (y : Ext G H b) (h : a + b = c) :
    extEquiv F H c (x.comp y h) = (extEquiv G H b y).comp (extEquiv F G a x) (𝟙 X) c := by
  rw [extEquiv_apply, extEquiv_apply, extEquiv_apply, Ext.comp_hom,
    DerivedArrowOver.ofD_comp _ _ (by omega : (b : ℤ) + a = c)]
theorem extEquiv_map (f : X ⟶ Y) {F G : Sh Λ Y} {a : ℕ} (x : Ext F G a) :
    (extEquiv _ _ a (x.mapExactFunctor (pb Λ f))).comp (DerivedArrowOver.ofSh (𝟙 _)) f a =
      (DerivedArrowOver.ofSh (𝟙 _)).comp (extEquiv F G a x) f a := by
  rw [extEquiv_apply, extEquiv_apply]
  refine (DerivedArrowOver.ofD_comp_hom _ _ (by omega)).trans (Eq.trans ?_ (DerivedArrowOver.comp_ofD_hom _ _ (by omega)).symm)
  unfold DerivedArrowOver.ofSh DerivedArrowOver.hom DerivedArrowOver.mk
  rw [ShiftedHom.mk₀_comp, ShiftedHom.comp_mk₀, Ext.mapExactFunctor_hom]
  simp
theorem extEquiv_mk₀ {F G : Sh Λ X} (a : F ⟶ G) : extEquiv F G 0 (Ext.mk₀ a) = DerivedArrowOver.ofD₀ ((singleTerm₂ Λ X).map a) := by
  rw [extEquiv_apply, Ext.mk₀_hom]
  rfl
theorem extEquiv_extClass {S : ShortComplex (Sh Λ X)} (hS : S.ShortExact) :
    extEquiv _ _ 1 hS.extClass = (Tri.ofSES hS).c := by
  rw [extEquiv_apply, hS.extClass_hom]
  rfl
end EtaleCohomologyTheory
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite Pretriangulated Abelian
noncomputable section
namespace EtaleCohomologyTheory
section abstract
variable {A B : Type*} [Category* A] [Category* B] [Abelian A] [Abelian B]
  [HasDerivedCategory A] [HasDerivedCategory B]
  (F : A ⥤ B) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
theorem map_isGE2b (L : DerivedCategory A) (a : ℤ) [L.IsGE a] : (F.mapDerivedCategory.obj L).IsGE a := by
  obtain ⟨K, hK, ⟨e⟩⟩ := L.exists_iso_Q_obj_of_isGE a
  have h1 : CochainComplex.IsGE ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj K) a := by
    rw [CochainComplex.isGE_iff]
    intro i hi
    exact ShortComplex.exact_of_isZero_X₂ _ (F.map_isZero (K.isZero_of_isStrictlyGE a i hi))
  have h2 : (DerivedCategory.Q.obj ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj K)).IsGE a :=
    (DerivedCategory.isGE_Q_obj_iff _ _).2 h1
  let e' : DerivedCategory.Q.obj ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj K) ≅
      F.mapDerivedCategory.obj L :=
    (F.mapDerivedCategory.mapIso e ≪≫ F.mapDerivedCategoryFactors.app K).symm
  exact DerivedCategory.TStructure.t.isGE_of_iso e' a
theorem map_isLE2b (L : DerivedCategory A) (a : ℤ) [L.IsLE a] : (F.mapDerivedCategory.obj L).IsLE a := by
  obtain ⟨K, hK, ⟨e⟩⟩ := L.exists_iso_Q_obj_of_isLE a
  have h1 : CochainComplex.IsLE ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj K) a := by
    rw [CochainComplex.isLE_iff]
    intro i hi
    exact ShortComplex.exact_of_isZero_X₂ _ (F.map_isZero (K.isZero_of_isStrictlyLE a i hi))
  have h2 : (DerivedCategory.Q.obj ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj K)).IsLE a :=
    (DerivedCategory.isLE_Q_obj_iff _ _).2 h1
  let e' : DerivedCategory.Q.obj ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj K) ≅
      F.mapDerivedCategory.obj L :=
    (F.mapDerivedCategory.mapIso e ≪≫ F.mapDerivedCategoryFactors.app K).symm
  exact DerivedCategory.TStructure.t.isLE_of_iso e' a
end abstract
variable {Λ : Type} [CommRing Λ] {W X Y Z : SmallScheme₂}
def Tri.ofDist {K₁ K₂ K₃ : D Λ X} (a : K₁ ⟶ K₂) (b : K₂ ⟶ K₃) (c : K₃ ⟶ K₁⟦(1 : ℤ)⟧)
    (h : Triangle.mk a b c ∈ distTriang (D Λ X)) : Tri K₁ K₂ K₃ :=
  ⟨DerivedArrowOver.ofD₀ a, DerivedArrowOver.ofD₀ b, DerivedArrowOver.ofD c, a, b, c, h, rfl, rfl, rfl⟩
theorem exists_trunc (K : D Λ X) (n : ℤ) : ∃ (K₁ K₃ : D Λ X) (_ : Tri K₁ K K₃), K₁.IsLE n ∧ K₃.IsGE (n + 1) ∧
    (∀ a, K.IsGE a → K₁.IsGE a) ∧ ∀ b, K.IsLE b → K₃.IsLE b := by
  let t := DerivedCategory.TStructure.t (C := Sh Λ X)
  refine ⟨(t.truncLE n).obj K, (t.truncGT n).obj K,
    Tri.ofDist _ _ _ (t.triangleLEGT_distinguished n K), inferInstance, inferInstance, ?_, ?_⟩
  · intro a h; infer_instance
  · intro b h; infer_instance
theorem ofD_isCartesianOfDegree {K L : D Λ X} {n : ℤ} (a : ShiftedHom L K n) (h : IsIso (show L ⟶ K⟦n⟧ from a)) :
    (DerivedArrowOver.ofD a).IsCartesianOfDegree := by
  unfold DerivedArrowOver.IsCartesianOfDegree DerivedArrowOver.hom
  rw [ofD_eq_mk]
  exact IsIso.comp_isIso' inferInstance h
theorem exists_single_isCartesianOfDegree (K : D Λ X) (n : ℤ) [K.IsGE n] [K.IsLE n] :
    ∃ (F : Sh Λ X) (a : DerivedArrowOver (𝟙 X) n K ((singleTerm₂ Λ X).obj F)), a.IsCartesianOfDegree := by
  obtain ⟨F, ⟨e⟩⟩ := K.exists_iso_singleFunctor_obj_of_isGE_of_isLE n
  let i : (singleTerm₂ Λ X).obj F ≅ K⟦n⟧ :=
    (((DerivedCategory.singleFunctors (Sh Λ X)).shiftIso n 0 n (by simp)).app F).symm ≪≫
      (shiftFunctor _ n).mapIso e.symm
  exact ⟨F, DerivedArrowOver.ofD i.hom, ofD_isCartesianOfDegree _ (inferInstanceAs (IsIso i.hom))⟩
instance derivedEtalePullback_isGE (f : X ⟶ Y) (L : D Λ Y) (a : ℤ) [L.IsGE a] : ((derivedEtalePullback Λ f).obj L).IsGE a := map_isGE2b _ L a
instance derivedEtalePullback_isLE (f : X ⟶ Y) (L : D Λ Y) (a : ℤ) [L.IsLE a] : ((derivedEtalePullback Λ f).obj L).IsLE a := map_isLE2b _ L a
theorem IsCartesianOfDegree.isGE {f : X ⟶ Y} {n : ℤ} {K : D Λ X} {L : D Λ Y} {φ : DerivedArrowOver f n K L} (h : φ.IsCartesianOfDegree) (a b : ℤ)
    (hab : a + n = b) [L.IsGE a] : K.IsGE b := by
  have : IsIso (φ.hom : (derivedEtalePullback Λ f).obj L ⟶ K⟦n⟧) := h
  have h1 : DerivedCategory.TStructure.t.IsGE (K⟦n⟧) a :=
    DerivedCategory.TStructure.t.isGE_of_iso (asIso (φ.hom : (derivedEtalePullback Λ f).obj L ⟶ K⟦n⟧)) a
  exact DerivedCategory.TStructure.t.isGE_of_shift K b n a (by omega)
theorem IsCartesianOfDegree.isLE {f : X ⟶ Y} {n : ℤ} {K : D Λ X} {L : D Λ Y} {φ : DerivedArrowOver f n K L} (h : φ.IsCartesianOfDegree) (a b : ℤ)
    (hab : a + n = b) [L.IsLE a] : K.IsLE b := by
  have : IsIso (φ.hom : (derivedEtalePullback Λ f).obj L ⟶ K⟦n⟧) := h
  have h1 : DerivedCategory.TStructure.t.IsLE (K⟦n⟧) a :=
    DerivedCategory.TStructure.t.isLE_of_iso (asIso (φ.hom : (derivedEtalePullback Λ f).obj L ⟶ K⟦n⟧)) a
  exact DerivedCategory.TStructure.t.isLE_of_shift K b n a (by omega)
end EtaleCohomologyTheory
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite Abelian
noncomputable section
namespace EtaleCohomologyTheory
variable {Λ : Type} [CommRing Λ] {W X Y Z : SmallScheme₂}
def ptEquiv3b (M : ModuleCat.{0} Λ) : (ModuleCat.of Λ Λ ⟶ M) ≃ₗ[Λ] M :=
  ModuleCat.homLinearEquiv (S := Λ) ≪≫ₗ LinearMap.ringLmapEquivSelf Λ Λ M
lemma ptEquiv_apply3b (M : ModuleCat.{0} Λ) (f : ModuleCat.of Λ Λ ⟶ M) : ptEquiv3b M f = f.hom (1 : Λ) := rfl
lemma globalSections_map_add {F G : Sh Λ X} (a b : F ⟶ G) : (Γ' Λ X).map (a + b) = (Γ' Λ X).map a + (Γ' Λ X).map b := rfl
lemma Γ'_smul3b {F G : Sh Λ X} (r : Λ) (a : F ⟶ G) : (Γ' Λ X).map (r • a) = r • (Γ' Λ X).map a := rfl
def adjEquiv3b (F : Sh Λ X) : (one Λ X ⟶ F) ≃ₗ[Λ] (ModuleCat.of Λ Λ ⟶ (Γ' Λ X).obj F) where
  toEquiv := (cstAdj Λ X).homEquiv _ _
  map_add' a b := by
    simp only [Equiv.toFun_as_coe, Adjunction.homEquiv_unit, globalSections_map_add, Preadditive.comp_add]
  map_smul' r a := by
    simp only [Equiv.toFun_as_coe, Adjunction.homEquiv_unit, Γ'_smul3b, Linear.comp_smul, RingHom.id_apply]
def h0Equiv (F : Sh Λ X) : EtaleHypercohomology ((singleTerm₂ Λ X).obj F) 0 ≃ₗ[Λ] (Γ' Λ X).obj F :=
  (extEquiv (one Λ X) F 0).symm ≪≫ₗ Abelian.Ext.linearEquiv₀ (R := Λ) ≪≫ₗ adjEquiv3b F ≪≫ₗ ptEquiv3b _
lemma h0Equiv_extEquiv_mk (F : Sh Λ X) (s : one Λ X ⟶ F) :
    h0Equiv F (extEquiv (one Λ X) F 0 (Abelian.Ext.mk₀ s)) = ((cstAdj Λ X).homEquiv _ _ s).hom (1 : Λ) := by
  simp only [h0Equiv, LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply]
  rw [ptEquiv_apply3b]
  congr 2
  show (cstAdj Λ X).homEquiv _ _ (Abelian.Ext.addEquiv₀ (Abelian.Ext.mk₀ s)) = _
  rw [← Abelian.Ext.addEquiv₀_symm_apply, AddEquiv.apply_symm_apply]
lemma h0Equiv_ofD₀ (F : Sh Λ X) (s : one Λ X ⟶ F) :
    h0Equiv F (DerivedArrowOver.ofD₀ ((singleTerm₂ Λ X).map s)) = ((cstAdj Λ X).homEquiv _ _ s).hom (1 : Λ) := by
  rw [← h0Equiv_extEquiv_mk, extEquiv_mk₀]
lemma exists_eq_ofD_single_map₂ (F : Sh Λ X) (c : EtaleHypercohomology ((singleTerm₂ Λ X).obj F) 0) : ∃ s : one Λ X ⟶ F, c = DerivedArrowOver.ofD₀ ((singleTerm₂ Λ X).map s) := by
  obtain ⟨e, rfl⟩ := (extEquiv (one Λ X) F 0).surjective c
  obtain ⟨s, rfl⟩ := (Abelian.Ext.linearEquiv₀ (R := Λ)).symm.surjective e
  exact ⟨s, extEquiv_mk₀ s⟩
end EtaleCohomologyTheory
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite Abelian
noncomputable section
namespace EtaleCohomologyTheory
section abs
variable {A : Type*} [Category* A] [Abelian A] [IsGrothendieckAbelian.{0} A] {J : Type} [SmallCategory J] [IsFiltered J]
set_option backward.isDefEq.respectTransparency false in
theorem exists_shortExact_colimit {F G : J ⥤ A} (f : F ⟶ G) [∀ j, Mono (f.app j)] (c : Cocone F) (hc : IsColimit c) :
    ∃ (Q : J ⥤ A) (g : G ⟶ Q) (w : ∀ j, f.app j ≫ g.app j = 0) (c₂ : Cocone G) (_ : IsColimit c₂) (c₃ : Cocone Q)
      (_ : IsColimit c₃) (f' : c.pt ⟶ c₂.pt) (g' : c₂.pt ⟶ c₃.pt) (w' : f' ≫ g' = 0),
      (∀ j, c.ι.app j ≫ f' = f.app j ≫ c₂.ι.app j) ∧ (∀ j, c₂.ι.app j ≫ g' = g.app j ≫ c₃.ι.app j) ∧
      (∀ j, (ShortComplex.mk _ _ (w j)).ShortExact) ∧ (ShortComplex.mk _ _ w').ShortExact := by
  have := NatTrans.mono_of_mono_app f
  let S := ShortComplex.mk _ _ (cokernel.condition f)
  have hS : S.ShortExact := { exact := ShortComplex.exact_of_g_is_cokernel _ (cokernelIsCokernel S.f) }
  have h j := hS.map_of_exact ((evaluation J A).obj j)
  have e j : Epi (S.g.app j) := (h j).epi_g
  let f' : c.pt ⟶ (colimit.cocone G).pt := hc.map _ f
  let g' : (colimit.cocone G).pt ⟶ (colimit.cocone S.X₃).pt := (colimit.isColimit G).map _ S.g
  have hf j : c.ι.app j ≫ f' = f.app j ≫ (colimit.cocone G).ι.app j := hc.ι_map _ _ _
  have hg j : (colimit.cocone G).ι.app j ≫ g' = S.g.app j ≫ (colimit.cocone S.X₃).ι.app j :=
    (colimit.isColimit G).ι_map _ _ _
  have hx := colim.exact_mapShortComplex (S := S) hS.exact hc (colimit.isColimit G) (colimit.isColimit S.X₃) f' g' hf hg
  exact ⟨S.X₃, S.g, fun j => (S.map ((evaluation J A).obj j)).zero, _, colimit.isColimit G, _, colimit.isColimit _,
    f', g', _, hf, hg, h, { exact := hx
                            mono_f := colim.map_mono' f hc (colimit.isColimit G) f' hf
                            epi_g := colim.map_epi' S.g _ (colimit.isColimit _) g' hg }⟩
end abs
variable {Λ : Type} [CommRing Λ] {X : SmallScheme₂}
abbrev ar {F G : Sh Λ X} (a : F ⟶ G) : DerivedArrowOver (𝟙 X) 0 ((singleTerm₂ Λ X).obj G) ((singleTerm₂ Λ X).obj F) := DerivedArrowOver.ofD₀ ((singleTerm₂ Λ X).map a)
theorem arrowOfSheafHom_comp {F G H : Sh Λ X} (a : F ⟶ G) (b : G ⟶ H) : (ar b).comp (ar a) (𝟙 X) 0 = ar (a ≫ b) := by
  unfold ar DerivedArrowOver.ofD₀
  rw [DerivedArrowOver.ofD_comp, ShiftedHom.mk₀_comp_mk₀, Functor.map_comp]
def IsDistinguishedExtTriangle {A B C : Sh Λ X} (f : A ⟶ B) (g : B ⟶ C) (e : Ext C A 1) : Prop :=
  IsDist (ar f) (ar g) (extEquiv C A 1 e)
theorem isDistinguishedExtTriangle_extClass {S : ShortComplex (Sh Λ X)} (h : S.ShortExact) : IsDistinguishedExtTriangle S.f S.g h.extClass := by
  unfold IsDistinguishedExtTriangle
  rw [extEquiv_extClass]
  exact (Tri.ofSES h).dist
section
variable {A B C A' B' C' : Sh Λ X} {f : A ⟶ B} {g : B ⟶ C} {w : f ≫ g = 0} {f' : A' ⟶ B'} {g' : B' ⟶ C'} {w' : f' ≫ g' = 0}
def shortExactExtClass (h : (ShortComplex.mk f g w).ShortExact) : Ext C A 1 := h.extClass
theorem isDistinguishedExtTriangle_shortExactExtClass (h : (ShortComplex.mk f g w).ShortExact) : IsDistinguishedExtTriangle f g (shortExactExtClass h) := isDistinguishedExtTriangle_extClass h
def shortExactTriangle (h : (ShortComplex.mk f g w).ShortExact) : Tri ((singleTerm₂ Λ X).obj A) ((singleTerm₂ Λ X).obj B) ((singleTerm₂ Λ X).obj C) where
  a := ar f
  b := ar g
  c := extEquiv C A 1 (shortExactExtClass h)
  dist := isDistinguishedExtTriangle_shortExactExtClass h
theorem sesE_naturality (h : (ShortComplex.mk f g w).ShortExact) (h' : (ShortComplex.mk f' g' w').ShortExact) (a : A ⟶ A')
    (b : B ⟶ B') (c : C ⟶ C') (h₁ : a ≫ f' = f ≫ b) (h₂ : b ≫ g' = g ≫ c) :
    (shortExactExtClass h).comp (Ext.mk₀ a) (add_zero 1) = (Ext.mk₀ c).comp (shortExactExtClass h') (zero_add 1) :=
  ShortComplex.ShortExact.extClass_naturality h h' ⟨a, b, c, h₁, h₂⟩
theorem shortExactTriangle_nat (h : (ShortComplex.mk f g w).ShortExact) (h' : (ShortComplex.mk f' g' w').ShortExact) (a : A ⟶ A')
    (b : B ⟶ B') (c : C ⟶ C') (h₁ : a ≫ f' = f ≫ b) (h₂ : b ≫ g' = g ≫ c) :
    (ar a).comp (shortExactTriangle h).c (𝟙 X) 1 = (shortExactTriangle h').c.comp (ar c) (𝟙 X) 1 := by
  have := congrArg (extEquiv _ _ 1) (sesE_naturality h h' a b c h₁ h₂)
  rw [extEquiv_comp, extEquiv_comp, extEquiv_mk₀, extEquiv_mk₀] at this
  exact this
end
theorem subsingleton_HH_single_of_neg (F : Sh Λ X) (n : ℤ) (hn : n < 0) : Subsingleton (EtaleHypercohomology ((singleTerm₂ Λ X).obj F) n) :=
  subsingleton_of_forall_eq 0 fun c => DerivedArrowOver.eq_zero_of_le c 0 0 (by omega)
theorem subsingleton_HH_single_of_injective (F : Sh Λ X) [Injective F] (n : ℤ) (hn : 0 < n) : Subsingleton (EtaleHypercohomology ((singleTerm₂ Λ X).obj F) n) := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = ((m + 1 : ℕ) : ℤ) := ⟨(n - 1).toNat, by push_cast; omega⟩
  have := Ext.subsingleton_of_injective (one Λ X) F m
  exact (extEquiv (one Λ X) F (m + 1)).symm.toEquiv.subsingleton
end EtaleCohomologyTheory
end
end
