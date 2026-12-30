import Mathlib
import Gln.Functoriality.SmallRank.EtaleCohomology.Foundations.LongExactSequence
import Gln.Functoriality.SmallRank.EtaleCohomology.Sections.GlobalSections
import Gln.Functoriality.SmallRank.EtaleCohomology.Foundations.DerivedAdjunction
import Gln.Functoriality.SmallRank.EtaleCohomology.Sections.EtaleSections
import Gln.Functoriality.SmallRank.EtaleCohomology.Sections.LocallyConstantFunctions
import Gln.Functoriality.SmallRank.EtaleCohomology.Foundations.ExtAsArrows
import Gln.Functoriality.SmallRank.EtaleCohomology.Foundations.Devissage
import Gln.Functoriality.SmallRank.EtaleCohomology.StrictHenselization.PointsOfSites
section
open CategoryTheory
namespace EtaleCohomologyTheory
structure AbelianSystemCocone (I : Type) [SmallCategory I] where
  obj : I → Type 1
  pt : Type 1
  [g₁ : ∀ i, AddCommGroup (obj i)]
  [g₂ : AddCommGroup pt]
  map : ∀ {l k : I}, (l ⟶ k) → obj k →+ obj l
  ι : ∀ k, obj k →+ pt
  map_map : ∀ {m l k : I} (b : m ⟶ l) (a : l ⟶ k) (y), map b (map a y) = map (b ≫ a) y
  ι_map : ∀ {l k : I} (a : l ⟶ k) (y), ι l (map a y) = ι k y
attribute [instance] AbelianSystemCocone.g₁ AbelianSystemCocone.g₂
namespace AbelianSystemCocone
variable {I : Type} [SmallCategory I]
structure Hom (A B : AbelianSystemCocone I) where
  f : ∀ i, A.obj i →+ B.obj i
  p : A.pt →+ B.pt
  nat : ∀ {l k : I} (a : l ⟶ k) (y), B.map a (f k y) = f l (A.map a y)
  natι : ∀ k y, B.ι k (f k y) = p (A.ι k y)
def Surj (A : AbelianSystemCocone I) : Prop := ∀ x, ∃ i y, A.ι i y = x
def Inj (A : AbelianSystemCocone I) : Prop := ∀ i y, A.ι i y = 0 → ∃ (l : I) (a : l ⟶ i), A.map a y = 0
variable {A B C D E : AbelianSystemCocone I}
structure SystemExact (u : Hom A B) (v : Hom B C) : Prop where
  f : ∀ i y, v.f i y = 0 ↔ ∃ x, u.f i x = y
  p : ∀ y, v.p y = 0 ↔ ∃ x, u.p x = y
theorem Hom.iff (u : Hom A B) (h₁ : ∀ i, Function.Bijective (u.f i)) (h₂ : Function.Bijective u.p) :
    (A.Surj ↔ B.Surj) ∧ (A.Inj ↔ B.Inj) := by
  refine ⟨⟨fun h x => ?_, fun h x => ?_⟩, ⟨fun h i y hy => ?_, fun h i y hy => ?_⟩⟩
  · obtain ⟨x, rfl⟩ := h₂.2 x
    obtain ⟨i, y, rfl⟩ := h x
    exact ⟨i, _, u.natι i y⟩
  · obtain ⟨i, y, hy⟩ := h (u.p x)
    obtain ⟨y, rfl⟩ := (h₁ i).2 y
    exact ⟨i, y, h₂.1 (by rw [← hy, u.natι])⟩
  · obtain ⟨y, rfl⟩ := (h₁ i).2 y
    obtain ⟨l, a, h⟩ := h i y (h₂.1 (by rw [← u.natι, hy, map_zero]))
    exact ⟨l, a, by rw [u.nat, h, map_zero]⟩
  · obtain ⟨l, a, h⟩ := h i (u.f i y) (by rw [u.natι, hy, map_zero])
    exact ⟨l, a, (h₁ l).1 (by rw [← u.nat, h, map_zero])⟩
variable [IsCofiltered I]
theorem inj_core {u : Hom A B} {v : Hom B C} (h : SystemExact u v) (sA : A.Surj) (iB : B.Inj) (i : I) (b : B.obj i)
    (hb : C.ι i (v.f i b) = 0) : ∃ (l : I) (a : l ⟶ i), C.map a (v.f i b) = 0 := by
  rw [v.natι] at hb
  obtain ⟨x, hx⟩ := (h.p _).1 hb
  obtain ⟨j, t, rfl⟩ := sA x
  obtain ⟨l, a, hl⟩ := iB (IsCofiltered.min i j)
    (B.map (IsCofiltered.minToLeft i j) b - u.f _ (A.map (IsCofiltered.minToRight i j) t)) (by
      rw [map_sub, B.ι_map, u.natι, A.ι_map, hx, sub_self])
  refine ⟨l, a ≫ IsCofiltered.minToLeft i j, ?_⟩
  rw [map_sub, sub_eq_zero, B.map_map, u.nat] at hl
  rw [v.nat, hl]
  exact (h.f _ _).2 ⟨_, rfl⟩
theorem surj_core {u : Hom B C} {v : Hom C D} {w : Hom D E} (h : SystemExact u v) (h' : SystemExact v w) (sB : B.Surj) (iE : E.Inj)
    (x : C.pt) (i : I) (y : D.obj i) (hy : D.ι i y = v.p x) : ∃ i y, C.ι i y = x := by
  obtain ⟨l, a, hl⟩ := iE i (w.f i y) (by rw [w.natι, hy]; exact (h'.p _).2 ⟨_, rfl⟩)
  rw [w.nat] at hl
  obtain ⟨z, hz⟩ := (h'.f _ _).1 hl
  obtain ⟨b, hb⟩ := (h.p (x - C.ι l z)).1 (by rw [map_sub, ← v.natι, hz, D.ι_map, hy, sub_self])
  obtain ⟨j, t, rfl⟩ := sB b
  refine ⟨IsCofiltered.min l j, C.map (IsCofiltered.minToLeft l j) z + C.map (IsCofiltered.minToRight l j) (u.f _ t), ?_⟩
  rw [map_add, C.ι_map, C.ι_map, u.natι, hb, add_sub_cancel]
theorem four_inj {u : Hom A B} {v : Hom B C} {w : Hom C D} (h : SystemExact u v) (h' : SystemExact v w) (sA : A.Surj) (iB : B.Inj)
    (iD : D.Inj) : C.Inj := by
  intro i y hy
  obtain ⟨l, a, hl⟩ := iD i (w.f i y) (by rw [w.natι, hy, map_zero])
  rw [w.nat] at hl
  obtain ⟨z, hz⟩ := (h'.f _ _).1 hl
  obtain ⟨m, b, hm⟩ := inj_core h sA iB l z (by rw [hz, C.ι_map, hy])
  exact ⟨m, b ≫ a, by rw [← C.map_map, ← hz, hm]⟩
theorem four_surj {u : Hom B C} {v : Hom C D} {w : Hom D E} (h : SystemExact u v) (h' : SystemExact v w) (sB : B.Surj) (sD : D.Surj)
    (iE : E.Inj) : C.Surj := by
  intro x
  obtain ⟨i, y, hy⟩ := sD (v.p x)
  exact surj_core h h' sB iE x i y hy
theorem surj_of_subsingleton [Subsingleton A.pt] : A.Surj := fun x =>
  ⟨(IsCofiltered.nonempty (C := I)).some, 0, Subsingleton.elim _ _⟩
omit [IsCofiltered I] in
theorem inj_of_subsingleton [∀ i, Subsingleton (A.obj i)] : A.Inj := fun i _ _ => ⟨i, 𝟙 i, Subsingleton.elim _ _⟩
end AbelianSystemCocone
end EtaleCohomologyTheory
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite
noncomputable section
namespace EtaleCohomologyTheory
variable {Λ : Type} [CommRing Λ] {X : SmallScheme₂}
set_option backward.isDefEq.respectTransparency false in
lemma triangle_comp_alpha_naturality {F I Q : Sh Λ X} (π : I ⟶ Q) (T : Tri ((singleTerm₂ Λ X).obj F) ((singleTerm₂ Λ X).obj I) ((singleTerm₂ Λ X).obj Q))
    (hb : T.b = DerivedArrowOver.ofD₀ ((singleTerm₂ Λ X).map π)) (V : X.Etale)
    (T₀ : Tri ((derivedEtalePullback Λ (eh V)).obj ((singleTerm₂ Λ X).obj F)) ((derivedEtalePullback Λ (eh V)).obj ((singleTerm₂ Λ X).obj I))
      ((derivedEtalePullback Λ (eh V)).obj ((singleTerm₂ Λ X).obj Q)))
    (A : Tri.Arr T₀ T (eh V) (DerivedArrowOver.cartesianArrow (eh V) _) (DerivedArrowOver.cartesianArrow (eh V) _) (DerivedArrowOver.cartesianArrow (eh V) _)) :
    T₀.b.comp (alpha3b Λ (eh V) I) (𝟙 V.left) 0 =
      (alpha3b Λ (eh V) Q).comp (DerivedArrowOver.ofD₀ ((singleTerm₂ Λ V.left).map ((pb Λ (eh V)).map π))) (𝟙 V.left) 0 := by
  apply (((DerivedArrowOver.ofSh_isCartesianOfDegree (𝟙 ((pb Λ (eh V)).obj I))).2 inferInstance).bij (𝟙 V.left) (eh V)
    (Category.id_comp _) 0 0 rfl _).1
  simp only
  rw [DerivedArrowOver.comp_assoc (a := 0) (b := 0) (c := 0) T₀.b (alpha3b Λ (eh V) I) (DerivedArrowOver.ofSh _) (Category.id_comp _)
      (Category.id_comp _) (Category.id_comp _) (by omega) (by omega) (by omega),
    alpha3b_spec, A.b, ← alpha3b_spec (eh V) Q,
    DerivedArrowOver.comp_assoc (a := 0) (b := 0) (c := 0) (alpha3b Λ (eh V) Q) (DerivedArrowOver.ofSh _) T.b (Category.id_comp _)
      (Category.comp_id _) (Category.comp_id _) (by omega) (by omega) (by omega),
    DerivedArrowOver.comp_assoc (a := 0) (b := 0) (c := 0) (alpha3b Λ (eh V) Q) (DerivedArrowOver.ofD₀ _) (DerivedArrowOver.ofSh _) (Category.id_comp _)
      (Category.id_comp _) (Category.id_comp _) (by omega) (by omega) (by omega),
    hb, DerivedArrowOver.ofD_degreeZero_single_map, DerivedArrowOver.ofD_degreeZero_single_map, DerivedArrowOver.ofSh_comp _ _ (Category.comp_id (eh V)),
    DerivedArrowOver.ofSh_comp _ _ (Category.id_comp (eh V)), pbComp_id_right_inv_app, pbComp_id_left_inv_app]
  congr 2
  simp [← CategoryTheory.Functor.map_comp]
set_option backward.isDefEq.respectTransparency false in
lemma key3b (Q : Sh Λ X) (V : X.Etale) :
    Q.obj.map ((topTerm X).from V).op ≫ sectionsToPullbackGlobal Λ Q V =
      (Γ' Λ X).map ((etalePullbackPushAdj Λ (eh V)).homEquiv _ _ (𝟙 _)) ≫ (pushΓ Λ (eh V)).hom.app _ := by
  have n : Q.obj.map ((topTerm X).from V).op ≫ ((etalePullbackPushAdj Λ (eh V)).unit.app Q).hom.app (op V) =
      ((etalePullbackPushAdj Λ (eh V)).unit.app Q).hom.app (op (top X)) ≫
        ((pb Λ (eh V)).obj Q).obj.map ((bcE (eh V)).map ((topTerm X).from V)).op :=
    ((etalePullbackPushAdj Λ (eh V)).unit.app Q).hom.naturality _
  have hδ : δ3b V ≫ (bcE (eh V)).map ((topTerm X).from V) = (etaleBaseChangeTopIso (eh V)).inv :=
    ((topTerm V.left).ofIso (etaleBaseChangeTopIso (eh V)).symm).hom_ext _ _
  rw [Adjunction.homEquiv_unit, pushGlobalSections_hom_app, sectionsToPullbackGlobal, reassoc_of% n, ← CategoryTheory.Functor.map_comp,
    ← op_comp, hδ]
  simp [Γ'_map]
end EtaleCohomologyTheory
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite
noncomputable section
namespace EtaleCohomologyTheory
variable {Λ : Type} [CommRing Λ] {X : SmallScheme₂}
set_option backward.isDefEq.respectTransparency false in
lemma base3b {F I Q : Sh Λ X} (π : I ⟶ Q) [Epi π] (T : Tri ((singleTerm₂ Λ X).obj F) ((singleTerm₂ Λ X).obj I) ((singleTerm₂ Λ X).obj Q))
    (hb : T.b = DerivedArrowOver.ofD₀ ((singleTerm₂ Λ X).map π)) (y : EtaleHypercohomology ((singleTerm₂ Λ X).obj Q) 0) (x : X) :
    ∃ V : X.Etale, IsAffine V.left ∧ x ∈ Set.range (eh V) ∧
      ∀ (T₀ : Tri ((derivedEtalePullback Λ (eh V)).obj ((singleTerm₂ Λ X).obj F)) ((derivedEtalePullback Λ (eh V)).obj ((singleTerm₂ Λ X).obj I))
        ((derivedEtalePullback Λ (eh V)).obj ((singleTerm₂ Λ X).obj Q)))
        (_ : Tri.Arr T₀ T (eh V) (DerivedArrowOver.cartesianArrow (eh V) _) (DerivedArrowOver.cartesianArrow (eh V) _) (DerivedArrowOver.cartesianArrow (eh V) _)),
        ∃ z : EtaleHypercohomology ((derivedEtalePullback Λ (eh V)).obj ((singleTerm₂ Λ X).obj I)) 0, T₀.b.act z 0 = (DerivedArrowOver.cartesianArrow (eh V) _).act y 0 := by
  obtain ⟨V, hV, hx, t, ht⟩ := lift3b π (h0Equiv Q y) x
  refine ⟨V, hV, hx, fun T₀ A => ⟨(alpha3b Λ (eh V) I).act ((h0Equiv _).symm ((sectionsToPullbackGlobal Λ I V).hom t)) 0, ?_⟩⟩
  rw [DerivedArrowOver.act_act (a := 0) (b := 0) (d := 0) T₀.b (alpha3b Λ (eh V) I) _ (Category.id_comp _) (by omega)
      (by omega) (by omega), triangle_comp_alpha_naturality π T hb V T₀ A,
    ← DerivedArrowOver.act_act (a := 0) (b := 0) (d := 0) (alpha3b Λ (eh V) Q) (DerivedArrowOver.ofD₀ _) _ (Category.id_comp _) (by omega)
      (by omega) (by omega),
    ← alpha3b_spec (eh V) Q,
    ← DerivedArrowOver.act_act (a := 0) (b := 0) (d := 0) (alpha3b Λ (eh V) Q) (DerivedArrowOver.ofSh _) _ (Category.id_comp _) (by omega)
      (by omega) (by omega)]
  refine congrArg (fun w => (alpha3b Λ (eh V) Q).act w 0) ?_
  apply (h0Equiv _).injective
  rw [h0Equiv_map, h0Equiv_act, LinearEquiv.apply_symm_apply]
  exact (congrArg (fun φ => φ.hom t) (sectionsToPullbackGlobal_naturality π V)).symm.trans ((congrArg (sectionsToPullbackGlobal Λ Q V).hom ht).trans
    (congrArg (fun φ => φ.hom (h0Equiv Q y)) (key3b Q V)))
lemma pull3b {F I Q : Sh Λ X} (T : Tri ((singleTerm₂ Λ X).obj F) ((singleTerm₂ Λ X).obj I) ((singleTerm₂ Λ X).obj Q)) (V : X.Etale)
    (T₀ : Tri ((derivedEtalePullback Λ (eh V)).obj ((singleTerm₂ Λ X).obj F)) ((derivedEtalePullback Λ (eh V)).obj ((singleTerm₂ Λ X).obj I))
      ((derivedEtalePullback Λ (eh V)).obj ((singleTerm₂ Λ X).obj Q)))
    (A : Tri.Arr T₀ T (eh V) (DerivedArrowOver.cartesianArrow (eh V) _) (DerivedArrowOver.cartesianArrow (eh V) _) (DerivedArrowOver.cartesianArrow (eh V) _)) {n m : ℤ} (hm : 1 + n = m)
    (y : EtaleHypercohomology ((singleTerm₂ Λ X).obj Q) n) :
    (DerivedArrowOver.cartesianArrow (eh V) ((singleTerm₂ Λ X).obj F)).act (T.c.comp y (𝟙 X) m) m = T₀.c.act ((DerivedArrowOver.cartesianArrow (eh V) _).act y n) m := by
  rw [← DerivedArrowOver.act_id_map T.c y hm, DerivedArrowOver.act_act (a := m) (b := m) (d := 1) _ T.c y (Category.comp_id _) hm (by omega)
    (by omega), ← A.c, ← DerivedArrowOver.act_act (a := n) (b := m) (d := 1) T₀.c _ y (Category.id_comp _) (by omega) hm (by omega)]
lemma zero_act₂ {T : SmallScheme₂} {m n k : ℤ} {K L : D Λ T} (c : EtaleHypercohomology L n) (hk : m + n = k) :
    (0 : DerivedArrowOver (𝟙 T) m K L).act c k = 0 := by
  have h := DerivedArrowOver.add_act (0 : DerivedArrowOver (𝟙 T) m K L) 0 c hk
  rw [add_zero] at h
  simpa using h
lemma cohomology_injective_eq_zero {I : Sh Λ X} [Injective I] (m : ℕ) (z : DerivedArrowOver (𝟙 X) ((m : ℤ) + 1) ((singleTerm₂ Λ X).obj I) (done Λ X)) :
    z = 0 := by
  obtain ⟨e, rfl⟩ := (extEquiv (one Λ X) I (m + 1)).surjective z
  rw [Abelian.Ext.eq_zero_of_injective e, map_zero]
lemma injective_cokernel_shortExact (F : Sh Λ X) :
    (ShortComplex.mk (Injective.ι F) (cokernel.π (Injective.ι F)) (cokernel.condition _)).ShortExact :=
  { exact := ShortComplex.exact_of_g_is_cokernel _ (cokernelIsCokernel _) }
end EtaleCohomologyTheory
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite
noncomputable section
namespace EtaleCohomologyTheory
variable {Λ : Type} [CommRing Λ] {X : SmallScheme₂}
lemma exists_affine_cart_act_eq_zero (k : ℕ) : ∀ (F : Sh Λ X) (c : EtaleHypercohomology ((singleTerm₂ Λ X).obj F) ((k : ℤ) + 1)) (x : X),
    ∃ V : X.Etale, IsAffine V.left ∧ x ∈ Set.range (eh V) ∧ (DerivedArrowOver.cartesianArrow (eh V) _).act c ((k : ℤ) + 1) = 0 := by
  induction k with
  | zero =>
    intro F c x
    let T := Tri.ofSES (injective_cokernel_shortExact F)
    obtain ⟨y, hy⟩ := T.ex₁ (f := 𝟙 X) 0 (((0 : ℕ) : ℤ) + 1) (by norm_num) (done Λ X) c (cohomology_injective_eq_zero 0 _)
    obtain ⟨V, hV, hx, hz⟩ := base3b (cokernel.π (Injective.ι F)) T rfl y x
    obtain ⟨T₀, A⟩ := Tri.exists_pull (T' := T) (f := eh V) (φ₁ := DerivedArrowOver.cartesianArrow (eh V) _) (φ₂ := DerivedArrowOver.cartesianArrow (eh V) _)
      (φ₃ := DerivedArrowOver.cartesianArrow (eh V) _) (DerivedArrowOver.cart_isCartesianOfDegree _ _) (DerivedArrowOver.cart_isCartesianOfDegree _ _) (DerivedArrowOver.cart_isCartesianOfDegree _ _)
    obtain ⟨z, hz'⟩ := hz T₀ A
    refine ⟨V, hV, hx, ?_⟩
    rw [← hy, pull3b T V T₀ A (by norm_num) y, ← hz',
      DerivedArrowOver.act_act (a := 0) (b := ((0 : ℕ) : ℤ) + 1) (d := 1) T₀.c T₀.b z (Category.id_comp _) (by omega)
        (by omega) (by omega), T₀.c_b]
    exact zero_act₂ z _
  | succ k ih =>
    intro F c x
    let T := Tri.ofSES (injective_cokernel_shortExact F)
    obtain ⟨y, hy⟩ := T.ex₁ (f := 𝟙 X) ((k : ℤ) + 1) (((k + 1 : ℕ) : ℤ) + 1) (by push_cast; ring) (done Λ X) c
      (cohomology_injective_eq_zero (k + 1) _)
    obtain ⟨V, hV, hx, hy0⟩ := ih _ y x
    obtain ⟨T₀, A⟩ := Tri.exists_pull (T' := T) (f := eh V) (φ₁ := DerivedArrowOver.cartesianArrow (eh V) _) (φ₂ := DerivedArrowOver.cartesianArrow (eh V) _)
      (φ₃ := DerivedArrowOver.cartesianArrow (eh V) _) (DerivedArrowOver.cart_isCartesianOfDegree _ _) (DerivedArrowOver.cart_isCartesianOfDegree _ _) (DerivedArrowOver.cart_isCartesianOfDegree _ _)
    refine ⟨V, hV, hx, ?_⟩
    rw [← hy, pull3b T V T₀ A (by push_cast; ring) y, hy0]
    exact (DerivedArrowOver.actLinearMap T₀.c _ _).map_zero
theorem exists_cover_zero (F : Sh Λ X) (n : ℤ) (hn : 0 < n) (c : EtaleHypercohomology ((singleTerm₂ Λ X).obj F) n) (x : X) :
    ∃ (U : SmallScheme₂) (u : U ⟶ X) (_ : Etale u) (_ : IsAffine U), x ∈ Set.range u ∧ (DerivedArrowOver.cartesianArrow u _).act c n = 0 := by
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = (k : ℤ) + 1 := ⟨(n - 1).toNat, by omega⟩
  obtain ⟨V, hV, hx, h⟩ := exists_affine_cart_act_eq_zero k F c x
  exact ⟨V.left, eh V, inferInstance, hV, hx, h⟩
end EtaleCohomologyTheory
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite Abelian
noncomputable section
namespace EtaleCohomologyTheory
variable {Λ : Type} [CommRing Λ] {I : Type} [SmallCategory I]
theorem act_zero' {X Y : SmallScheme₂} {f : X ⟶ Y} {m n k : ℤ} {K : D Λ X} {L : D Λ Y} (c : EtaleHypercohomology L n) (h : m + n = k) :
    (0 : DerivedArrowOver f m K L).act c k = 0 := by
  have := DerivedArrowOver.smul_act (0 : Λ) (0 : DerivedArrowOver f m K L) c h
  simpa using this
theorem act_zero {X Y : SmallScheme₂} {f : X ⟶ Y} {m n k : ℤ} {K : D Λ X} {L : D Λ Y} (φ : DerivedArrowOver f m K L) (h : m + n = k) :
    φ.act (0 : EtaleHypercohomology L n) k = 0 := (φ.actLinearMap n k h).map_zero
namespace Tri
variable {X : SmallScheme₂} {K₁ K₂ K₃ : D Λ X} (T : Tri K₁ K₂ K₃)
theorem hypercohomology_exact_second (n : ℤ) (x : EtaleHypercohomology K₂ n) : T.b.act x n = 0 ↔ ∃ y : EtaleHypercohomology K₁ n, T.a.act y n = x := by
  constructor
  · intro h
    rw [DerivedArrowOver.act_id_map] at h
    obtain ⟨y, hy⟩ := T.ex₂ n _ x h
    exact ⟨y, by rw [DerivedArrowOver.act_id_map, hy]⟩
  · rintro ⟨y, rfl⟩
    rw [DerivedArrowOver.act_act _ _ _ (Category.id_comp _) _ _ (add_zero 0), T.b_a, act_zero']
theorem hypercohomology_exact_three (n k : ℤ) (hk : 1 + n = k) (x : EtaleHypercohomology K₃ n) : T.c.act x k = 0 ↔ ∃ y : EtaleHypercohomology K₂ n, T.b.act y n = x := by
  constructor
  · intro h
    rw [DerivedArrowOver.act_id_map] at h
    obtain ⟨y, hy⟩ := T.ex₃ n k hk _ x h
    exact ⟨y, by rw [DerivedArrowOver.act_id_map, hy]⟩
  · rintro ⟨y, rfl⟩
    rw [DerivedArrowOver.act_act _ _ _ (Category.id_comp _) _ _ (add_zero 1), T.c_b, act_zero']
theorem hypercohomology_exact_first (n k : ℤ) (hk : 1 + n = k) (x : EtaleHypercohomology K₁ k) : T.a.act x k = 0 ↔ ∃ y : EtaleHypercohomology K₃ n, T.c.act y k = x := by
  constructor
  · intro h
    rw [DerivedArrowOver.act_id_map] at h
    obtain ⟨y, hy⟩ := T.ex₁ n k hk _ x h
    exact ⟨y, by rw [DerivedArrowOver.act_id_map, hy]⟩
  · rintro ⟨y, rfl⟩
    rw [DerivedArrowOver.act_act _ _ _ (Category.id_comp _) _ _ (zero_add 1), T.a_c, act_zero']
end Tri
def HypercohomologySynonym {X : SmallScheme₂} (K : D Λ X) (n : ℤ) : Type 1 := EtaleHypercohomology K n
instance {X : SmallScheme₂} (K : D Λ X) (n : ℤ) : AddCommGroup (HypercohomologySynonym K n) := inferInstanceAs (AddCommGroup (EtaleHypercohomology K n))
def DerivedArrowOver.aw {X Y : SmallScheme₂} {f : X ⟶ Y} {m : ℤ} {K : D Λ X} {L : D Λ Y} (φ : DerivedArrowOver f m K L) (n k : ℤ)
    (h : m + n = k := by omega) : HypercohomologySynonym L n →+ HypercohomologySynonym K k := (φ.actLinearMap n k h).toAddMonoidHom
theorem DerivedArrowOver.aw_aw_eq_comp_aw {W X Y : SmallScheme₂} {e : W ⟶ X} {f : X ⟶ Y} {m n k : ℤ} {J : D Λ W} {K : D Λ X} {L : D Λ Y}
    (α : DerivedArrowOver e k J K) (φ : DerivedArrowOver f m K L) (c : HypercohomologySynonym L n) {ef} {a b d : ℤ} (h : e ≫ f = ef)
    (k₁ : m + n = a) (k₂ : k + a = b) (k₃ : k + m = d) :
    α.aw a b k₂ (φ.aw n a k₁ c) = (α.comp φ ef d).aw n b (by omega) c := DerivedArrowOver.act_act α φ c h k₁ k₂ k₃
structure Base (I : Type) [SmallCategory I] where
  X : I → SmallScheme₂
  P : SmallScheme₂
  f : ∀ {l k : I}, (l ⟶ k) → (X l ⟶ X k)
  π : ∀ k, P ⟶ X k
  ff : ∀ {m l k : I} (b : m ⟶ l) (a : l ⟶ k), f b ≫ f a = f (b ≫ a)
  πf : ∀ {l k : I} (a : l ⟶ k), π l ≫ f a = π k
structure DerivedObjectSystem (Λ : Type) [CommRing Λ] (B : Base I) where
  K : ∀ i, D Λ (B.X i)
  P : D Λ B.P
  φ : ∀ {l k : I} (a : l ⟶ k), DerivedArrowOver (B.f a) 0 (K l) (K k)
  ψ : ∀ k, DerivedArrowOver (B.π k) 0 P (K k)
  φφ : ∀ {m l k : I} (b : m ⟶ l) (a : l ⟶ k), (φ b).comp (φ a) _ 0 (B.ff b a) = φ (b ≫ a)
  ψφ : ∀ {l k : I} (a : l ⟶ k), (ψ l).comp (φ a) _ 0 (B.πf a) = ψ k
variable {B : Base I}
namespace DerivedObjectSystem
def H (S : DerivedObjectSystem Λ B) (n : ℤ) : AbelianSystemCocone I where
  obj i := HypercohomologySynonym (S.K i) n
  pt := HypercohomologySynonym S.P n
  map a := (S.φ a).aw n n
  ι k := (S.ψ k).aw n n
  map_map b a y := (DerivedArrowOver.aw_aw_eq_comp_aw _ _ y (B.ff b a) _ _ (add_zero 0)).trans (by rw [S.φφ])
  ι_map a y := (DerivedArrowOver.aw_aw_eq_comp_aw _ _ y (B.πf a) _ _ (add_zero 0)).trans (by rw [S.ψφ])
structure Hom (m : ℤ) (S S' : DerivedObjectSystem Λ B) where
  f : ∀ i, DerivedArrowOver (𝟙 _) m (S'.K i) (S.K i)
  p : DerivedArrowOver (𝟙 _) m S'.P S.P
  nat : ∀ {l k : I} (a : l ⟶ k), (S'.φ a).comp (f k) (B.f a) m = (f l).comp (S.φ a) (B.f a) m
  natι : ∀ k, (S'.ψ k).comp (f k) (B.π k) m = p.comp (S.ψ k) (B.π k) m
variable {S S' S₁ S₂ S₃ : DerivedObjectSystem Λ B}
def Hom.H {m : ℤ} (u : Hom m S S') (n k : ℤ) (h : m + n = k := by omega) : AbelianSystemCocone.Hom (S.H n) (S'.H k) where
  f i := (u.f i).aw n k
  p := u.p.aw n k
  nat a y := (DerivedArrowOver.aw_aw_eq_comp_aw _ _ y (Category.comp_id _) _ _ (zero_add m)).trans (by
    rw [u.nat]; exact (DerivedArrowOver.aw_aw_eq_comp_aw _ _ y (Category.id_comp _) _ _ (add_zero m)).symm)
  natι a y := (DerivedArrowOver.aw_aw_eq_comp_aw _ _ y (Category.comp_id _) _ _ (zero_add m)).trans (by
    rw [u.natι]; exact (DerivedArrowOver.aw_aw_eq_comp_aw _ _ y (Category.id_comp _) _ _ (add_zero m)).symm)
structure Tr (S₁ S₂ S₃ : DerivedObjectSystem Λ B) where
  a : Hom 0 S₁ S₂
  b : Hom 0 S₂ S₃
  c : Hom 1 S₃ S₁
  df : ∀ i, IsDist (a.f i) (b.f i) (c.f i)
  dp : IsDist a.p b.p c.p
variable (T : Tr S₁ S₂ S₃)
theorem Tr.ex₂ (n : ℤ) : AbelianSystemCocone.SystemExact (T.a.H n n) (T.b.H n n) :=
  ⟨fun i => (Tri.mk _ _ _ (T.df i)).hypercohomology_exact_second n, (Tri.mk _ _ _ T.dp).hypercohomology_exact_second n⟩
theorem Tr.ex₃ (n k : ℤ) (h : 1 + n = k) : AbelianSystemCocone.SystemExact (T.b.H n n) (T.c.H n k) :=
  ⟨fun i => (Tri.mk _ _ _ (T.df i)).hypercohomology_exact_three n k h, (Tri.mk _ _ _ T.dp).hypercohomology_exact_three n k h⟩
theorem Tr.ex₁ (n k : ℤ) (h : 1 + n = k) : AbelianSystemCocone.SystemExact (T.c.H n k) (T.a.H k k) :=
  ⟨fun i => (Tri.mk _ _ _ (T.df i)).hypercohomology_exact_first n k h, (Tri.mk _ _ _ T.dp).hypercohomology_exact_first n k h⟩
end DerivedObjectSystem
section lift
variable {X Y T T' : SmallScheme₂} {m n k : ℤ}
theorem acyc_of_isCartesianOfDegree {K L : D Λ X} {φ : DerivedArrowOver (𝟙 X) m K L} (h : φ.IsCartesianOfDegree) : φ.Acyc :=
  ((DerivedArrowOver.isPush_iff_isCartesianOfDegree φ).2 h).acyc
def lft {s : T ⟶ Y} {K' : D Λ T} {K : D Λ Y} (φ : DerivedArrowOver s m K' K) : DerivedArrowOver (𝟙 T) m K' ((derivedEtalePullback Λ s).obj K) :=
  (((DerivedArrowOver.cart_isCartesianOfDegree s K).bij (𝟙 T) s (Category.id_comp _) m m (add_zero m) K').2 φ).choose
theorem lft_comp_cart {s : T ⟶ Y} {K' : D Λ T} {K : D Λ Y} (φ : DerivedArrowOver s m K' K) : (lft φ).comp (DerivedArrowOver.cartesianArrow s K) s m = φ :=
  (((DerivedArrowOver.cart_isCartesianOfDegree s K).bij (𝟙 T) s (Category.id_comp _) m m (add_zero m) K').2 φ).choose_spec
theorem comp_cartesian_cancel₂ {s : T ⟶ Y} {e : T' ⟶ T} {es : T' ⟶ Y} (h : e ≫ s = es) {K' : D Λ T'} {K : D Λ Y}
    {a b : DerivedArrowOver e m K' ((derivedEtalePullback Λ s).obj K)} (H : a.comp (DerivedArrowOver.cartesianArrow s K) es m = b.comp (DerivedArrowOver.cartesianArrow s K) es m) : a = b :=
  ((DerivedArrowOver.cart_isCartesianOfDegree s K).bij e es h m m (add_zero m) K').1 H
theorem lft_isCartesianOfDegree {s : T ⟶ Y} {K' : D Λ T} {K : D Λ Y} {φ : DerivedArrowOver s m K' K} (h : φ.IsCartesianOfDegree) : (lft φ).IsCartesianOfDegree :=
  DerivedArrowOver.IsCartesianOfDegree.of_comp (Category.id_comp _) (add_zero m) (by rw [lft_comp_cart]; exact h) (DerivedArrowOver.cart_isCartesianOfDegree s K)
def pl {f : X ⟶ Y} {K' : D Λ X} {K : D Λ Y} (φ : DerivedArrowOver f m K' K) (t : T ⟶ X) (s : T ⟶ Y) (h : t ≫ f = s) :
    DerivedArrowOver (𝟙 T) m ((derivedEtalePullback Λ t).obj K') ((derivedEtalePullback Λ s).obj K) := lft ((DerivedArrowOver.cartesianArrow t K').comp φ s m)
theorem pl_comp_cart {f : X ⟶ Y} {K' : D Λ X} {K : D Λ Y} (φ : DerivedArrowOver f m K' K) (t : T ⟶ X) (s : T ⟶ Y) (h : t ≫ f = s) :
    (pl φ t s h).comp (DerivedArrowOver.cartesianArrow s K) s m = (DerivedArrowOver.cartesianArrow t K').comp φ s m := lft_comp_cart _
theorem pl_isCartesianOfDegree {f : X ⟶ Y} {K' : D Λ X} {K : D Λ Y} {φ : DerivedArrowOver f m K' K} (hφ : φ.IsCartesianOfDegree) (t : T ⟶ X) (s : T ⟶ Y)
    (h : t ≫ f = s) : (pl φ t s h).IsCartesianOfDegree := lft_isCartesianOfDegree ((DerivedArrowOver.cart_isCartesianOfDegree t K').comp hφ _ _)
theorem tr_comp_pl {f : X ⟶ Y} {K' : D Λ X} {K : D Λ Y} (φ : DerivedArrowOver f m K' K) (t : T ⟶ X) (s : T ⟶ Y) (h : t ≫ f = s)
    (b : T' ⟶ T) (t' : T' ⟶ X) (s' : T' ⟶ Y) (h' : t' ≫ f = s') (ht : b ≫ t = t') (hs : b ≫ s = s') :
    (DerivedArrowOver.tr K' b t t' ht).comp (pl φ t s h) b m = (pl φ t' s' h').comp (DerivedArrowOver.tr K b s s' hs) b m := by
  apply comp_cartesian_cancel₂ hs
  rw [DerivedArrowOver.comp_assoc _ _ _ _ (Category.id_comp _) _ _ (add_zero m) (add_zero m), pl_comp_cart,
    ← DerivedArrowOver.comp_assoc _ _ _ ht _ h' (add_zero 0) _ (zero_add m), DerivedArrowOver.tr_comp_cart_eq_cart,
    DerivedArrowOver.comp_assoc _ _ _ _ hs _ _ (add_zero 0) (add_zero m), DerivedArrowOver.tr_comp_cart_eq_cart, pl_comp_cart]
theorem tr_tr (K : D Λ Y) {T'' : SmallScheme₂} (b' : T'' ⟶ T') (b : T' ⟶ T) (s : T ⟶ Y) (s' s'') (hs : b ≫ s = s')
    (hs' : b' ≫ s' = s'') (bb) (hb : b' ≫ b = bb) :
    (DerivedArrowOver.tr K b' s' s'' hs').comp (DerivedArrowOver.tr K b s s' hs) bb 0 =
      DerivedArrowOver.tr K bb s s'' (by rw [← hb, Category.assoc, hs, hs']) := by
  apply comp_cartesian_cancel₂ (es := s'') (by rw [← hb, Category.assoc, hs, hs'])
  rw [DerivedArrowOver.comp_assoc _ _ _ _ hs _ _ (add_zero 0) (add_zero 0), DerivedArrowOver.tr_comp_cart_eq_cart, DerivedArrowOver.tr_comp_cart_eq_cart, DerivedArrowOver.tr_comp_cart_eq_cart]
end lift
structure Base.To (B : Base I) (Y : SmallScheme₂) where
  g : ∀ i, B.X i ⟶ Y
  gP : B.P ⟶ Y
  fg : ∀ {l k : I} (a : l ⟶ k), B.f a ≫ g k = g l
  πg : ∀ k, B.π k ≫ g k = gP
namespace Base.To
variable {Y : SmallScheme₂} (G : B.To Y)
def pull (K : D Λ Y) : DerivedObjectSystem Λ B where
  K i := (derivedEtalePullback Λ (G.g i)).obj K
  P := (derivedEtalePullback Λ G.gP).obj K
  φ a := DerivedArrowOver.tr K _ _ _ (G.fg a)
  ψ k := DerivedArrowOver.tr K _ _ _ (G.πg k)
  φφ b a := tr_tr K _ _ _ _ _ _ _ _ (B.ff b a)
  ψφ a := tr_tr K _ _ _ _ _ _ _ _ (B.πf a)
def pullHom₂ {m : ℤ} {K K' : D Λ Y} (φ : DerivedArrowOver (𝟙 Y) m K' K) : DerivedObjectSystem.Hom m (G.pull K) (G.pull K') where
  f i := pl φ _ _ (Category.comp_id _)
  p := pl φ _ _ (Category.comp_id _)
  nat a := tr_comp_pl φ _ _ _ _ _ _ _ (G.fg a) (G.fg a)
  natι k := tr_comp_pl φ _ _ _ _ _ _ _ (G.πg k) (G.πg k)
theorem isDist_pl_triangle {T : SmallScheme₂} {K₁ K₂ K₃ : D Λ Y} (R : Tri K₁ K₂ K₃) (t : T ⟶ Y) :
    IsDist (pl R.a t t (Category.comp_id _)) (pl R.b t t (Category.comp_id _)) (pl R.c t t (Category.comp_id _)) := by
  obtain ⟨R', A⟩ := R.exists_pull t _ _ _ (DerivedArrowOver.cart_isCartesianOfDegree t K₁) (DerivedArrowOver.cart_isCartesianOfDegree t K₂) (DerivedArrowOver.cart_isCartesianOfDegree t K₃)
  have h1 : pl R.a t t (Category.comp_id _) = R'.a := comp_cartesian_cancel₂ (Category.id_comp _) ((pl_comp_cart ..).trans A.a.symm)
  have h2 : pl R.b t t (Category.comp_id _) = R'.b := comp_cartesian_cancel₂ (Category.id_comp _) ((pl_comp_cart ..).trans A.b.symm)
  have h3 : pl R.c t t (Category.comp_id _) = R'.c := comp_cartesian_cancel₂ (Category.id_comp _) ((pl_comp_cart ..).trans A.c.symm)
  rw [h1, h2, h3]; exact R'.dist
def pullTriangle {K₁ K₂ K₃ : D Λ Y} (R : Tri K₁ K₂ K₃) : DerivedObjectSystem.Tr (G.pull K₁) (G.pull K₂) (G.pull K₃) where
  a := G.pullHom₂ R.a
  b := G.pullHom₂ R.b
  c := G.pullHom₂ R.c
  df _ := isDist_pl_triangle R _
  dp := isDist_pl_triangle R _
end Base.To
end EtaleCohomologyTheory
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite Abelian
noncomputable section
namespace EtaleCohomologyTheory
variable {Λ : Type} [CommRing Λ] {X : SmallScheme₂}
variable {J : Type} [SmallCategory J]
@[reducible] def cBase (J : Type) [SmallCategory J] (X : SmallScheme₂) : Base Jᵒᵖ where
  X _ := X
  P := X
  f _ := 𝟙 X
  π _ := 𝟙 X
  ff _ _ := Category.id_comp _
  πf _ := Category.id_comp _
def cι {F : J ⥤ Sh Λ X} (c : Cocone F) (j : J) : F.obj j ⟶ c.pt := c.ι.app j
theorem cι_w {F : J ⥤ Sh Λ X} (c : Cocone F) {j k : J} (a : j ⟶ k) : F.map a ≫ cι c k = cι c j := c.w a
def cSys {F : J ⥤ Sh Λ X} (c : Cocone F) : DerivedObjectSystem Λ (cBase J X) where
  K j := ((singleTerm₂ Λ X).obj (F.obj j.unop) : D Λ X)
  P := ((singleTerm₂ Λ X).obj c.pt : D Λ X)
  φ a := ar (X := X) (F.map a.unop)
  ψ j := ar (X := X) (cι c j.unop)
  φφ b a := (arrowOfSheafHom_comp (X := X) _ _).trans (by rw [← F.map_comp]; rfl)
  ψφ a := (arrowOfSheafHom_comp (X := X) _ _).trans (congrArg (ar (X := X)) (cι_w c _))
def cHom {F G : J ⥤ Sh Λ X} (c : Cocone F) (c₂ : Cocone G) (f : F ⟶ G) (f' : c.pt ⟶ c₂.pt)
    (h : ∀ j, cι c j ≫ f' = f.app j ≫ cι c₂ j) : DerivedObjectSystem.Hom 0 (cSys c) (cSys c₂) where
  f j := ar (X := X) (f.app j.unop)
  p := ar (X := X) f'
  nat a := (arrowOfSheafHom_comp (X := X) _ _).trans ((congrArg (ar (X := X)) (f.naturality a.unop).symm).trans (arrowOfSheafHom_comp (X := X) _ _).symm)
  natι j := (arrowOfSheafHom_comp (X := X) _ _).trans ((congrArg (ar (X := X)) (h _).symm).trans (arrowOfSheafHom_comp (X := X) _ _).symm)
def cTri {F G Q : J ⥤ Sh Λ X} (f : F ⟶ G) (g : G ⟶ Q) (w : ∀ j, f.app j ≫ g.app j = 0) (c : Cocone F)
    (c₂ : Cocone G) (c₃ : Cocone Q) (f' : c.pt ⟶ c₂.pt) (g' : c₂.pt ⟶ c₃.pt) (w' : f' ≫ g' = 0)
    (hf : ∀ j, cι c j ≫ f' = f.app j ≫ cι c₂ j) (hg : ∀ j, cι c₂ j ≫ g' = g.app j ≫ cι c₃ j)
    (h : ∀ j, (ShortComplex.mk _ _ (w j)).ShortExact) (h' : (ShortComplex.mk _ _ w').ShortExact) :
    DerivedObjectSystem.Tr (cSys c) (cSys c₂) (cSys c₃) where
  a := cHom c c₂ f f' hf
  b := cHom c₂ c₃ g g' hg
  c := { f j := (shortExactTriangle (X := X) (h j.unop)).c
         p := (shortExactTriangle (X := X) h').c
         nat {l k} a := shortExactTriangle_nat (X := X) (h k.unop) (h l.unop)
          (F.map a.unop) (G.map a.unop) (Q.map a.unop) (f.naturality _) (g.naturality _)
         natι j := shortExactTriangle_nat (X := X) (h j.unop) h' (cι c _) (cι c₂ _) (cι c₃ _) (hf _) (hg _) }
  df j := (shortExactTriangle (X := X) (h j.unop)).dist
  dp := (shortExactTriangle (X := X) h').dist
theorem cSys_surj {F : J ⥤ Sh Λ X} (c : Cocone F) (n : ℤ) : ((cSys c).H n).Surj ↔
    ∀ x : HypercohomologySynonym ((singleTerm₂ Λ X).obj c.pt) n, ∃ (j : J) (y : HypercohomologySynonym ((singleTerm₂ Λ X).obj (F.obj j)) n), (ar (cι c j)).aw n n (zero_add n) y = x :=
  ⟨fun h x => let ⟨j, y, e⟩ := h x; ⟨j.unop, y, e⟩, fun h x => let ⟨j, y, e⟩ := h x; ⟨op j, y, e⟩⟩
theorem cSys_inj {F : J ⥤ Sh Λ X} (c : Cocone F) (n : ℤ) : ((cSys c).H n).Inj ↔
    ∀ (j : J) (y : HypercohomologySynonym ((singleTerm₂ Λ X).obj (F.obj j)) n), (ar (cι c j)).aw n n (zero_add n) y = 0 →
      ∃ (k : J) (a : j ⟶ k), (ar (F.map a)).aw n n (zero_add n) y = 0 :=
  ⟨fun h j y e => let ⟨k, a, e⟩ := h (op j) y e; ⟨k.unop, a.unop, e⟩,
    fun h j y e => let ⟨k, a, e⟩ := h j.unop y e; ⟨op k, a.op, e⟩⟩
theorem cSys_sub {F : J ⥤ Sh Λ X} (c : Cocone F) (n : ℤ) (h : Subsingleton (HypercohomologySynonym ((singleTerm₂ Λ X).obj c.pt) n)) :
    Subsingleton ((cSys c).H n).pt := h
theorem cSys_sub' {F : J ⥤ Sh Λ X} (c : Cocone F) (n : ℤ) (j) (h : Subsingleton (HypercohomologySynonym ((singleTerm₂ Λ X).obj (F.obj j.unop)) n)) :
    Subsingleton (((cSys c).H n).obj j) := h
end EtaleCohomologyTheory
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite Abelian
noncomputable section
namespace EtaleCohomologyTheory
variable {Λ : Type} [CommRing Λ] {I : Type} [SmallCategory I] {X Y Z T T' : SmallScheme₂} {m n k : ℤ}
def PullbackHypercohomology (K : D Λ Y) (g : T ⟶ Y) (n : ℤ) : Type 1 := HypercohomologySynonym ((derivedEtalePullback Λ g).obj K) n
instance (K : D Λ Y) (g : T ⟶ Y) (n : ℤ) : AddCommGroup (PullbackHypercohomology K g n) := inferInstanceAs (AddCommGroup (HypercohomologySynonym _ n))
def trw (K : D Λ Y) (b : T' ⟶ T) (g : T ⟶ Y) (g' : T' ⟶ Y) (h : b ≫ g = g') (n : ℤ) : PullbackHypercohomology K g n →+ PullbackHypercohomology K g' n :=
  (DerivedArrowOver.tr K b g g' h).aw n n
def hypercohomologyMapOfArrow {f : X ⟶ Y} {K' : D Λ X} {K : D Λ Y} (φ : DerivedArrowOver f m K' K) (t : T ⟶ X) (s : T ⟶ Y) (h : t ≫ f = s) (n k : ℤ)
    (e : m + n = k := by omega) : PullbackHypercohomology K s n →+ PullbackHypercohomology K' t k := (pl φ t s h).aw n k
def toPullbackHypercohomology (K : D Λ Y) (g : T ⟶ Y) (n : ℤ) : HypercohomologySynonym K n →+ PullbackHypercohomology K g n := (DerivedArrowOver.cartesianArrow g K).aw n n
def ofPullbackHypercohomology {s : T ⟶ Y} {K' : D Λ T} {K : D Λ Y} (φ : DerivedArrowOver s 0 K' K) (n : ℤ) : PullbackHypercohomology K s n →+ HypercohomologySynonym K' n := (lft φ).aw n n
theorem plw_bijective {f : X ⟶ Y} {K' : D Λ X} {K : D Λ Y} {φ : DerivedArrowOver f m K' K} (hφ : φ.IsCartesianOfDegree) (t : T ⟶ X) (s : T ⟶ Y)
    (h : t ≫ f = s) (e : m + n = k) : Function.Bijective (hypercohomologyMapOfArrow φ t s h n k) := acyc_of_isCartesianOfDegree (pl_isCartesianOfDegree hφ t s h) n k e
theorem ofPullbackHypercohomology_bijective {s : T ⟶ Y} {K' : D Λ T} {K : D Λ Y} {φ : DerivedArrowOver s 0 K' K} (hφ : φ.IsCartesianOfDegree) :
    Function.Bijective (ofPullbackHypercohomology φ n) := acyc_of_isCartesianOfDegree (lft_isCartesianOfDegree hφ) n n (zero_add n)
theorem transition_pullAlong {f : X ⟶ Y} {K' : D Λ X} {K : D Λ Y} (φ : DerivedArrowOver f m K' K) (t : T ⟶ X) (s : T ⟶ Y) (h : t ≫ f = s)
    (b : T' ⟶ T) (t' : T' ⟶ X) (s' : T' ⟶ Y) (h' : t' ≫ f = s') (ht : b ≫ t = t') (hs : b ≫ s = s') (e : m + n = k) (y) :
    trw K' b t t' ht k (hypercohomologyMapOfArrow φ t s h n k e y) = hypercohomologyMapOfArrow φ t' s' h' n k e (trw K b s s' hs n y) :=
  (DerivedArrowOver.aw_aw_eq_comp_aw _ _ y (Category.comp_id _) _ _ (zero_add m)).trans (by
    rw [tr_comp_pl φ t s h b t' s' h' ht hs]; exact (DerivedArrowOver.aw_aw_eq_comp_aw _ _ y (Category.id_comp _) _ _ (add_zero m)).symm)
theorem transition_transition (K : D Λ Y) {T'' : SmallScheme₂} (b' : T'' ⟶ T') (b : T' ⟶ T) (s : T ⟶ Y) (s' s'') (hs : b ≫ s = s')
    (hs' : b' ≫ s' = s'') (bb) (hb : b' ≫ b = bb) (h) (y) :
    trw K b' s' s'' hs' n (trw K b s s' hs n y) = trw K bb s s'' h n y :=
  (DerivedArrowOver.aw_aw_eq_comp_aw _ _ y hb _ _ (add_zero 0)).trans (by rw [tr_tr]; rfl)
theorem transition_canonical (K : D Λ Y) (b : T' ⟶ T) (s : T ⟶ Y) (s') (hs : b ≫ s = s') (y) :
    trw K b s s' hs n (toPullbackHypercohomology K s n y) = toPullbackHypercohomology K s' n y :=
  (DerivedArrowOver.aw_aw_eq_comp_aw _ _ y hs _ _ (add_zero 0)).trans (by rw [DerivedArrowOver.tr_comp_cart_eq_cart]; rfl)
theorem liftAlong_canonical {s : T ⟶ Y} {K' : D Λ T} {K : D Λ Y} (φ : DerivedArrowOver s 0 K' K) (y) : ofPullbackHypercohomology φ n (toPullbackHypercohomology K s n y) = φ.aw n n (zero_add n) y :=
  (DerivedArrowOver.aw_aw_eq_comp_aw _ _ y (Category.id_comp _) _ _ (add_zero 0)).trans (by rw [lft_comp_cart])
theorem pullAlong_canonical {f : X ⟶ Y} {K' : D Λ X} {K : D Λ Y} (φ : DerivedArrowOver f m K' K) (t : T ⟶ X) (s : T ⟶ Y) (h : t ≫ f = s)
    (e : m + n = k) (y) : hypercohomologyMapOfArrow φ t s h n k e (toPullbackHypercohomology K s n y) = toPullbackHypercohomology K' t k (φ.aw n k e y) :=
  (DerivedArrowOver.aw_aw_eq_comp_aw _ _ y (Category.id_comp _) _ _ (add_zero m)).trans (by
    rw [pl_comp_cart]; exact (DerivedArrowOver.aw_aw_eq_comp_aw _ _ y h _ _ (zero_add m)).symm)
theorem canonical_liftAlong {g : X ⟶ Y} {K' : D Λ X} {K : D Λ Y} (α : DerivedArrowOver g 0 K' K) (t : T ⟶ X) (s : T ⟶ Y) (h : t ≫ g = s) (y) :
    toPullbackHypercohomology K' t n (ofPullbackHypercohomology α n y) = hypercohomologyMapOfArrow α t s h n n (zero_add n) (trw K t g s h n y) := by
  have : (DerivedArrowOver.cartesianArrow t K').comp (lft α) t 0 = (pl α t s h).comp (DerivedArrowOver.tr K t g s h) t 0 := by
    apply comp_cartesian_cancel₂ h
    rw [DerivedArrowOver.comp_assoc _ _ _ _ (Category.id_comp _) _ _ (add_zero 0) (add_zero 0), lft_comp_cart,
      DerivedArrowOver.comp_assoc _ _ _ _ h _ _ (add_zero 0) (add_zero 0), DerivedArrowOver.tr_comp_cart_eq_cart, pl_comp_cart]
  exact (DerivedArrowOver.aw_aw_eq_comp_aw _ _ y (Category.comp_id _) _ _ (add_zero 0)).trans (by
    rw [this]; exact (DerivedArrowOver.aw_aw_eq_comp_aw _ _ y (Category.id_comp _) _ _ (add_zero 0)).symm)
theorem pullAlong_pullAlong {f : X ⟶ Y} {g : Y ⟶ Z} {K' : D Λ X} {K : D Λ Y} {L : D Λ Z} (φ : DerivedArrowOver f 0 K' K) (ψ : DerivedArrowOver g 0 K L)
    (t : T ⟶ X) (s : T ⟶ Y) (r : T ⟶ Z) (h : t ≫ f = s) (h' : s ≫ g = r) (fg) (e : f ≫ g = fg) (h'') (y) :
    hypercohomologyMapOfArrow φ t s h n n (zero_add n) (hypercohomologyMapOfArrow ψ s r h' n n (zero_add n) y) = hypercohomologyMapOfArrow (φ.comp ψ fg 0) t r h'' n n (zero_add n) y := by
  have : (pl φ t s h).comp (pl ψ s r h') (𝟙 T) 0 = pl (φ.comp ψ fg 0) t r h'' := by
    apply comp_cartesian_cancel₂ (Category.id_comp _)
    rw [DerivedArrowOver.comp_assoc _ _ _ _ (Category.id_comp _) _ _ (add_zero 0) (add_zero 0), pl_comp_cart, pl_comp_cart,
      ← DerivedArrowOver.comp_assoc _ _ _ (Category.id_comp _) _ h' (add_zero 0) _ (add_zero 0), pl_comp_cart,
      DerivedArrowOver.comp_assoc _ _ _ _ e _ _ (add_zero 0) (add_zero 0)]
  exact (DerivedArrowOver.aw_aw_eq_comp_aw _ _ y (Category.id_comp _) _ _ (add_zero 0)).trans (by rw [this]; rfl)
theorem liftAlong_pullAlong {f : X ⟶ Y} {K' : D Λ X} {K : D Λ Y} {L : D Λ T} (φ : DerivedArrowOver f 0 K' K)
    (t : T ⟶ X) (s : T ⟶ Y) (h : t ≫ f = s) (γ : DerivedArrowOver t 0 L K') (y) :
    ofPullbackHypercohomology γ n (hypercohomologyMapOfArrow φ t s h n n (zero_add n) y) = ofPullbackHypercohomology (γ.comp φ s 0) n y := by
  have : (lft γ).comp (pl φ t s h) (𝟙 T) 0 = lft (γ.comp φ s 0) := by
    apply comp_cartesian_cancel₂ (Category.id_comp _)
    rw [DerivedArrowOver.comp_assoc _ _ _ _ (Category.id_comp _) _ _ (add_zero 0) (add_zero 0), pl_comp_cart, lft_comp_cart,
      ← DerivedArrowOver.comp_assoc _ _ _ (Category.id_comp _) _ h (add_zero 0) _ (add_zero 0), lft_comp_cart]
  exact (DerivedArrowOver.aw_aw_eq_comp_aw _ _ y (Category.id_comp _) _ _ (add_zero 0)).trans (by rw [this]; rfl)
theorem aw_ofPullbackHypercohomology {s : T ⟶ Y} {K : D Λ Y} {L L' : D Λ T} (γ : DerivedArrowOver s 0 L K) (β : DerivedArrowOver (𝟙 T) 0 L' L) (y) :
    β.aw n n (zero_add n) (ofPullbackHypercohomology γ n y) = ofPullbackHypercohomology (β.comp γ s 0) n y := by
  have : β.comp (lft γ) (𝟙 T) 0 = lft (β.comp γ s 0) := by
    apply comp_cartesian_cancel₂ (Category.id_comp _)
    rw [DerivedArrowOver.comp_assoc _ _ _ _ (Category.id_comp _) _ _ (add_zero 0) (add_zero 0), lft_comp_cart, lft_comp_cart]
  exact (DerivedArrowOver.aw_aw_eq_comp_aw _ _ y (Category.id_comp _) _ _ (add_zero 0)).trans (by rw [this]; rfl)
namespace Base.To
variable {B : Base I} (G : B.To Y)
def pS (K : D Λ Y) (n : ℤ) : AbelianSystemCocone I where
  obj i := PullbackHypercohomology K (G.g i) n
  pt := PullbackHypercohomology K G.gP n
  map a := trw K _ _ _ (G.fg a) n
  ι k := trw K _ _ _ (G.πg k) n
  map_map := ((G.pull K).H n).map_map
  ι_map := ((G.pull K).H n).ι_map
def pullbackSystemHom {K K' : D Λ Y} (φ : DerivedArrowOver (𝟙 Y) m K' K) (n k : ℤ) (e : m + n = k := by omega) : AbelianSystemCocone.Hom (G.pS K n) (G.pS K' k) where
  f i := hypercohomologyMapOfArrow φ (G.g i) (G.g i) (Category.comp_id _) n k
  p := hypercohomologyMapOfArrow φ G.gP G.gP (Category.comp_id _) n k
  nat := ((G.pullHom₂ φ).H n k).nat
  natι := ((G.pullHom₂ φ).H n k).natι
variable {K₁ K₂ K₃ : D Λ Y} (R : Tri K₁ K₂ K₃)
theorem ex₂ (n : ℤ) : AbelianSystemCocone.SystemExact (G.pullbackSystemHom R.a n n) (G.pullbackSystemHom R.b n n) := ⟨((G.pullTriangle R).ex₂ n).f, ((G.pullTriangle R).ex₂ n).p⟩
theorem ex₃ (n k : ℤ) (h : 1 + n = k) : AbelianSystemCocone.SystemExact (G.pullbackSystemHom R.b n n) (G.pullbackSystemHom R.c n k) :=
  ⟨((G.pullTriangle R).ex₃ n k h).f, ((G.pullTriangle R).ex₃ n k h).p⟩
theorem ex₁ (n k : ℤ) (h : 1 + n = k) : AbelianSystemCocone.SystemExact (G.pullbackSystemHom R.c n k) (G.pullbackSystemHom R.a k k) :=
  ⟨((G.pullTriangle R).ex₁ n k h).f, ((G.pullTriangle R).ex₁ n k h).p⟩
theorem dev [IsCofiltered I] (h : ∀ (F : Sh Λ Y) n, (G.pS ((singleTerm₂ Λ Y).obj F) n).Surj ∧ (G.pS ((singleTerm₂ Λ Y).obj F) n).Inj)
    (K : D Λ Y) (hK : Bdd K) (n : ℤ) : (G.pS K n).Surj ∧ (G.pS K n).Inj := by
  have ext : ∀ {K₁ K₂ K₃ : D Λ Y} (_ : Tri K₁ K₂ K₃) (n : ℤ), (G.pS K₁ n).Surj ∧ (G.pS K₁ n).Inj →
      (G.pS K₃ n).Surj ∧ (G.pS K₃ n).Inj → (G.pS K₁ (n + 1)).Inj → (G.pS K₃ (n - 1)).Surj →
      (G.pS K₂ n).Surj ∧ (G.pS K₂ n).Inj := fun R n h₁ h₃ h₁' h₃' =>
    ⟨AbelianSystemCocone.four_surj (G.ex₂ R n) (G.ex₃ R n (n + 1) (by omega)) h₁.1 h₃.1 h₁',
      AbelianSystemCocone.four_inj (G.ex₁ R (n - 1) n (by omega)) (G.ex₂ R n) h₃' h₁.2 h₃.2⟩
  obtain ⟨a, ha⟩ := hK
  obtain ⟨K₁, K₃, R, h₁, h₃, h₁', -⟩ := exists_trunc K (n + 1)
  have := h₁' a ha
  have H₁ := devissage_bounded (fun K : D Λ Y => ∀ n, (G.pS K n).Surj ∧ (G.pS K n).Inj) (fun {K L} m φ hφ => by
      have e (n k : ℤ) (e : m + n = k) := (G.pullbackSystemHom φ n k).iff (fun i => plw_bijective hφ _ _ _ e) (plw_bijective hφ _ _ _ e)
      exact ⟨fun H n => ⟨(e n _ rfl).1.2 (H _).1, (e n _ rfl).2.2 (H _).2⟩,
        fun H n => ⟨(e (n - m) n (by omega)).1.1 (H _).1, (e (n - m) n (by omega)).2.1 (H _).2⟩⟩)
    (fun R H₁ H₃ n => ext R n (H₁ n) (H₃ n) (H₁ _).2 (H₃ _).1) h K₁ a (n + 1)
  have z {T : SmallScheme₂} (g : T ⟶ Y) (k : ℤ) (hk : k ≤ n) : Subsingleton (PullbackHypercohomology K₃ g k) := by
    have := IsCartesianOfDegree.isGE (DerivedArrowOver.cart_isCartesianOfDegree g K₃) (n + 1 + 1) _ (add_zero _)
    exact subsingleton_of_forall_eq 0 fun c => DerivedArrowOver.eq_zero_of_le (K := (derivedEtalePullback Λ g).obj K₃) c (n + 1 + 1) 0 (by omega)
  have H₃ (k : ℤ) (hk : k ≤ n) : (G.pS K₃ k).Surj ∧ (G.pS K₃ k).Inj := by
    have : Subsingleton (G.pS K₃ k).pt := z _ k hk
    have : ∀ i, Subsingleton ((G.pS K₃ k).obj i) := fun i => z _ k hk
    exact ⟨AbelianSystemCocone.surj_of_subsingleton, AbelianSystemCocone.inj_of_subsingleton⟩
  exact ext R n (H₁ n) (H₃ n le_rfl) (H₁ _).2 (H₃ _ (by omega)).1
end Base.To
section sh
variable {f : X ⟶ Y} {F F' : Sh Λ X} {G G' : Sh Λ Y}
set_option backward.isDefEq.respectTransparency false in
theorem ar_comp_ofSh (φ : (pb Λ f).obj G ⟶ F) (g : F ⟶ F') : (ar g).comp (DerivedArrowOver.ofSh φ) f 0 = DerivedArrowOver.ofSh (φ ≫ g) := by
  have h := congr_app (pbComp_id_left Λ f (Category.id_comp f)) G
  have h2 := (etalePullbackIdIso Λ X).hom.naturality φ
  unfold ar
  rw [DerivedArrowOver.ofD_degreeZero_single_map, DerivedArrowOver.ofSh_comp]
  congr 1
  rw [← cancel_epi ((pbComp Λ (𝟙 X) f f (Category.id_comp f)).hom.app G), Iso.hom_inv_id_app_assoc, h,
    reassoc_of% h2]
  simp
set_option backward.isDefEq.respectTransparency false in
theorem ofSh_comp_ar (φ : (pb Λ f).obj G ⟶ F) (g : G' ⟶ G) :
    (DerivedArrowOver.ofSh φ).comp (ar g) f 0 = DerivedArrowOver.ofSh ((pb Λ f).map g ≫ φ) := by
  have h := congr_app (pbComp_id_right Λ f (Category.comp_id f)) G'
  unfold ar
  rw [DerivedArrowOver.ofD_degreeZero_single_map, DerivedArrowOver.ofSh_comp]
  congr 1
  rw [← cancel_epi ((pbComp Λ f (𝟙 Y) f (Category.comp_id f)).hom.app G'), Iso.hom_inv_id_app_assoc, h]
  simp
theorem ofSh_id_isCartesianOfDegree (f : X ⟶ Y) (G : Sh Λ Y) : (DerivedArrowOver.ofSh (𝟙 ((pb Λ f).obj G))).IsCartesianOfDegree :=
  (DerivedArrowOver.ofSh_isCartesianOfDegree _).2 inferInstance
theorem ofSh_zero4l : DerivedArrowOver.ofSh (0 : (pb Λ f).obj G ⟶ F) = 0 := by
  simpa using DerivedArrowOver.ofSh_smul (0 : Λ) (0 : (pb Λ f).obj G ⟶ F)
end sh
end EtaleCohomologyTheory
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite Abelian
noncomputable section
namespace EtaleCohomologyTheory
variable {Λ : Type} [CommRing Λ]

theorem sheaf_cohomology_pos_eq_zero_strictlyHenselian {B : Type} [CommRing B] [SH B] (F : Sh Λ (Sp B)) (n : ℤ) (hn : 0 < n)
    (c : EtaleHypercohomology ((singleTerm₂ Λ (Sp B)).obj F) n) : c = 0 := by
  obtain ⟨U, u, hu, -, ⟨y, hy⟩, hc⟩ := exists_cover_zero F n hn c (IsLocalRing.closedPoint B)
  obtain ⟨σ, hσ⟩ := exists_sec_pt u y hy
  have key := DerivedArrowOver.act_act (DerivedArrowOver.tr ((singleTerm₂ Λ (Sp B)).obj F) σ u (𝟙 _) hσ) (DerivedArrowOver.cartesianArrow u _) c hσ
    (by omega : 0 + n = n) (by omega : 0 + n = n) (by omega : (0 : ℤ) + 0 = 0)
  rw [DerivedArrowOver.tr_comp_cart_eq_cart, hc] at key
  have h0 : (DerivedArrowOver.tr ((singleTerm₂ Λ (Sp B)).obj F) σ u (𝟙 _) hσ).act (0 : EtaleHypercohomology _ n) n = 0 :=
    (DerivedArrowOver.actLinearMap (DerivedArrowOver.tr ((singleTerm₂ Λ (Sp B)).obj F) σ u (𝟙 _) hσ) n n).map_zero
  have h1 : (DerivedArrowOver.cartesianArrow (𝟙 (Sp B)) ((singleTerm₂ Λ (Sp B)).obj F)).act (0 : EtaleHypercohomology _ n) n = 0 :=
    (DerivedArrowOver.actLinearMap (DerivedArrowOver.cartesianArrow (𝟙 (Sp B)) ((singleTerm₂ Λ (Sp B)).obj F)) n n).map_zero
  have hA : (DerivedArrowOver.cartesianArrow (𝟙 (Sp B)) ((singleTerm₂ Λ (Sp B)).obj F)).Acyc :=
    ((DerivedArrowOver.isPush_iff_isCartesianOfDegree _).2 (DerivedArrowOver.cart_isCartesianOfDegree _ _)).acyc
  exact (hA n n (by omega)).1 (by dsimp only; rw [h1, ← key, h0])

theorem sheaf_cohomology_neg_eq_zero {X : SmallScheme₂} (F : Sh Λ X) (n : ℤ) (hn : n < 0) (c : EtaleHypercohomology ((singleTerm₂ Λ X).obj F) n) : c = 0 :=
  DerivedArrowOver.eq_zero_of_le c 0 0 (by omega)
end EtaleCohomologyTheory
end
end
