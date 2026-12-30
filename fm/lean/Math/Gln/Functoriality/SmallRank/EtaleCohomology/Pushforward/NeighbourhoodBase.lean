import Gln.Functoriality.SmallRank.EtaleCohomology.Foundations.Frobenius
import Gln.Functoriality.SmallRank.EtaleCohomology.Foundations.LongExactSequence
import Gln.Functoriality.SmallRank.EtaleCohomology.Foundations.ExtAsArrows
import Gln.Functoriality.SmallRank.EtaleCohomology.Sections.EtaleSections
open CategoryTheory Limits AlgebraicGeometry Opposite Abelian
noncomputable section
namespace EtaleCohomologyTheory
variable {Λ : Type} [CommRing Λ] {W X Y Z : SmallScheme₂}

theorem done_isLE3d (X : SmallScheme₂) : (done Λ X).IsLE 0 :=
  inferInstanceAs (((DerivedCategory.singleFunctor (Sh Λ X) 0).obj (one Λ X)).IsLE 0)

theorem sub_of_isGE3d {f : X ⟶ Y} (K : D Λ X) (n a : ℤ) (ha : n < a) [K.IsGE a] {L : D Λ Y} [L.IsLE 0] :
    Subsingleton (DerivedArrowOver f n K L) :=
  ⟨fun x y => (DerivedArrowOver.eq_zero_of_le x a 0 (by omega)).trans (DerivedArrowOver.eq_zero_of_le y a 0 (by omega)).symm⟩

theorem isZero_of_forall_isGE (C : D Λ X) (h : ∀ m : ℤ, C.IsGE m) : IsZero C := by
  have : C.IsLE 0 := (DerivedCategory.isLE_iff C 0).2 fun i _ =>
    DerivedCategory.isZero_of_isGE C (i + 1) i (by omega) (hX := h _)
  have := h 1
  exact DerivedCategory.TStructure.t.isZero C 0 1

theorem DerivedArrowOver.cancel3d {e : W ⟶ X} {f : X ⟶ Y} {m n : ℤ} {J : D Λ W} {K : D Λ X} {L : D Λ Y}
    {φ₁ φ₂ : DerivedArrowOver e m J K} {χ : DerivedArrowOver f n K L} (hχ : χ.IsCartesianOfDegree) {ef : W ⟶ Y} {k : ℤ} (h : e ≫ f = ef)
    (hk : m + n = k) (H : φ₁.comp χ ef k h hk = φ₂.comp χ ef k h hk) : φ₁ = φ₂ :=
  (hχ.bij e ef h m k hk J).1 H

theorem Tri.subsingleton_HH_of_bijective {K₁ K₂ K₃ : D Λ X} (T : Tri K₁ K₂ K₃)
    (hb : ∀ m : ℤ, Function.Bijective fun c : EtaleHypercohomology K₁ m => T.a.comp c (𝟙 X) m) (m : ℤ) :
    Subsingleton (EtaleHypercohomology K₃ m) := by
  suffices h : ∀ x : EtaleHypercohomology K₃ m, x = 0 from ⟨fun x y => by rw [h x, h y]⟩
  intro x
  have h1 : T.c.comp x (𝟙 X) (1 + m) = 0 := by
    apply (hb (1 + m)).1
    show T.a.comp (T.c.comp x (𝟙 X) (1 + m)) (𝟙 X) (1 + m) = T.a.comp 0 (𝟙 X) (1 + m)
    rw [← DerivedArrowOver.comp_assoc T.a T.c x (ef := 𝟙 X) (fg := 𝟙 X) (efg := 𝟙 X) (a := 1) (b := 1 + m) (c := 1 + m)
      (by simp) (by simp) (by simp) (by omega) (by omega) (by omega), T.a_c, DerivedArrowOver.zero_comp, DerivedArrowOver.comp_zero]
  obtain ⟨y, hy⟩ := T.ex₃ m (1 + m) rfl _ x h1
  obtain ⟨z, rfl⟩ := (hb m).2 y
  rw [← hy]
  rw [← DerivedArrowOver.comp_assoc T.b T.a z (ef := 𝟙 X) (fg := 𝟙 X) (efg := 𝟙 X) (a := 0) (b := m) (c := m)
    (by simp) (by simp) (by simp) (by omega) (by omega) (by omega), T.b_a, DerivedArrowOver.zero_comp]

theorem exists_isPush_bdd (p : X ⟶ Y) (K : D Λ X) (hK : Bdd K) (n : ℤ) :
    ∃ (L₀ : D Λ Y) (φ₀ : DerivedArrowOver p n K L₀), φ₀.IsPush ∧ Bdd L₀ := by
  obtain ⟨a, ha⟩ := hK
  have : (K⟦n⟧).IsGE (a - n) := DerivedCategory.TStructure.t.isGE_shift K a n (a - n) (by omega)
  obtain ⟨L₀, φ₁, hL, hφ⟩ := DerivedArrowOver.exists_push p (K⟦n⟧) (a - n)
  let β : DerivedArrowOver (𝟙 X) n K (K⟦n⟧) := DerivedArrowOver.ofD (show ShiftedHom (K⟦n⟧) K n from 𝟙 (K⟦n⟧))
  have hβ : β.IsCartesianOfDegree := by
    show IsIso ((ShiftedHom.mk₀ 0 rfl ((derivedPullbackIdIso Λ X).hom.app (K⟦n⟧))).comp _ (add_zero n))
    rw [ShiftedHom.mk₀_comp]
    exact IsIso.comp_isIso' inferInstance (inferInstanceAs (IsIso (𝟙 (K⟦n⟧))))
  exact ⟨L₀, β.comp φ₁ p n, DerivedArrowOver.IsPush.comp ((DerivedArrowOver.isPush_iff_isCartesianOfDegree β).2 hβ) hφ (fg := p) (k := n) (by simp) (by omega),
    ⟨_, hL⟩⟩

theorem sh_zero_of_nbhd3d {T : SmallScheme₂} (F : Sh Λ T) (P : ∀ {U : SmallScheme₂}, (U ⟶ T) → Prop)
    (base : ∀ (V : SmallScheme₂) (v : V ⟶ T) [Etale v] (x : V), ∃ (U : SmallScheme₂) (u : U ⟶ T) (_ : Etale u) (b : U ⟶ V),
      P u ∧ b ≫ v = u ∧ x ∈ Set.range b)
    (van : ∀ (U : SmallScheme₂) (u : U ⟶ T) [Etale u], P u → Subsingleton (F.obj.obj (op (Scheme.Etale.mk u)))) :
    IsZero F := by
  have hs : ∀ (V : T.Etaleᵒᵖ) (s : F.obj.obj V), s = 0 := by
    rintro ⟨W⟩ s
    choose U u hu b hP hb hx using fun x : W.left => base W.left (eh W) x
    let Z : W.left → T.Etale := fun x => haveI := hu x; Scheme.Etale.mk (u x)
    let π : ∀ x, Z x ⟶ W := fun x => etaleHomMk (V := W) (U := Z x) (b x) (hb x)
    have hS : Sieve.ofArrows Z π ∈ T.smallEtaleTopology W :=
      (Scheme.ofArrows_mem_smallEtaleTopology_iff π).2
        (Set.eq_univ_of_forall fun y => Set.mem_iUnion.2 ⟨y, hx y⟩)
    refine Sheaf.isSeparated F W _ hS s 0 fun Y f hf => ?_
    obtain ⟨Z', g, h, ⟨i⟩, rfl⟩ := hf
    have hz := @van (U i) (u i) (hu i) (hP i)
    simp only [op_comp, Functor.map_comp, ConcreteCategory.comp_apply, map_zero]
    rw [Subsingleton.elim ((F.obj.map (π i).op) s) 0, map_zero]
  refine (IsZero.iff_id_eq_zero F).2 (Sheaf.hom_ext (NatTrans.ext (funext fun V =>
    ModuleCat.hom_ext (LinearMap.ext fun s => ?_))))
  rw [hs V s, map_zero, map_zero]

theorem ge_step3d {T : SmallScheme₂} (C : D Λ T) (P : ∀ {U : SmallScheme₂}, (U ⟶ T) → Prop)
    (base : ∀ (V : SmallScheme₂) (v : V ⟶ T) [Etale v] (x : V), ∃ (U : SmallScheme₂) (u : U ⟶ T) (_ : Etale u) (b : U ⟶ V),
      P u ∧ b ≫ v = u ∧ x ∈ Set.range b)
    (van : ∀ (U : SmallScheme₂) (u : U ⟶ T) [Etale u], P u → ∀ m, Subsingleton (PullbackHypercohomologyAlong C u m)) (b : ℤ) (hb : C.IsGE b) :
    C.IsGE (b + 1) := by
  obtain ⟨C₁, C₃, Tr, h1, h3, h1', -⟩ := exists_trunc C b
  have : C₁.IsGE b := h1' b hb
  obtain ⟨F, α, hα⟩ := exists_single_isCartesianOfDegree C₁ b
  have hF : IsZero F := by
    refine sh_zero_of_nbhd3d F P base fun U u _ hu => ?_
    haveI := van U u hu b
    have sq : IsPullback u (𝟙 U) (𝟙 T) u := IsPullback.of_vert_isIso ⟨by simp⟩
    obtain ⟨αU, hαU⟩ := exists_isBC sq α (DerivedArrowOver.cartesianArrow u C₁) (DerivedArrowOver.cartesianArrow u ((singleTerm₂ Λ T).obj F))
      (DerivedArrowOver.cart_isCartesianOfDegree _ _) (DerivedArrowOver.cart_isCartesianOfDegree _ _)
    have cU : αU.IsCartesianOfDegree := by
      refine DerivedArrowOver.IsCartesianOfDegree.of_comp (fg := u ≫ 𝟙 T) (k := b) sq.w.symm (by omega) ?_ (DerivedArrowOver.cart_isCartesianOfDegree u ((singleTerm₂ Λ T).obj F))
      rw [hαU.w]
      exact DerivedArrowOver.IsCartesianOfDegree.comp (DerivedArrowOver.cart_isCartesianOfDegree _ _) hα _ _
    have pU : αU.IsPush := (DerivedArrowOver.isPush_iff_isCartesianOfDegree αU).2 cU
    obtain ⟨TU, -⟩ := Tri.exists_pull (T' := Tr) u (DerivedArrowOver.cartesianArrow u C₁) (DerivedArrowOver.cartesianArrow u C) (DerivedArrowOver.cartesianArrow u C₃)
      (DerivedArrowOver.cart_isCartesianOfDegree _ _) (DerivedArrowOver.cart_isCartesianOfDegree _ _) (DerivedArrowOver.cart_isCartesianOfDegree _ _)
    have : ((derivedEtalePullback Λ u).obj C₃).IsGE (b + 1) := IsCartesianOfDegree.isGE (DerivedArrowOver.cart_isCartesianOfDegree u C₃) (b + 1) (b + 1) (by omega)
    haveI : (done Λ U).IsLE 0 := done_isLE3d U
    haveI := sub_of_isGE3d (f := 𝟙 U) ((derivedEtalePullback Λ u).obj C₃) (b - 1) (b + 1) (by omega) (L := done Λ U)
    have h0 : Subsingleton (PullbackHypercohomologyAlong ((singleTerm₂ Λ T).obj F) u 0) := by
      refine ⟨fun x y => (pU 0 b (by omega) (done Λ U)).1 ?_⟩
      have key : ∀ c' : EtaleHypercohomology ((derivedEtalePullback Λ u).obj C₁) b, c' = 0 := by
        intro c'
        have e1 : TU.a.comp c' (𝟙 U) b = 0 := Subsingleton.elim (α := PullbackHypercohomologyAlong C u b) _ _
        obtain ⟨z, hz⟩ := TU.ex₁ (b - 1) b (by omega) _ c' e1
        rw [← hz, Subsingleton.elim z 0, DerivedArrowOver.comp_zero]
      show αU.comp x (𝟙 U) b = αU.comp y (𝟙 U) b
      rw [key (αU.comp x (𝟙 U) b), key (αU.comp y (𝟙 U) b)]
    haveI : Subsingleton (PullbackHypercohomologyAlong ((singleTerm₂ Λ T).obj F) (eh (Scheme.Etale.mk u)) 0) := h0
    exact (etSec F (Scheme.Etale.mk u)).symm.injective.subsingleton
  have hC₁ : IsZero C₁ := by
    have h2 : IsZero ((derivedEtalePullback Λ (𝟙 T)).obj ((singleTerm₂ Λ T).obj F)) :=
      IsZero.of_iso (Functor.map_isZero (singleTerm₂ Λ T) hF) ((derivedPullbackIdIso Λ T).app _)
    haveI : IsIso (α.hom : _ ⟶ C₁⟦b⟧) := hα
    have h3 : IsZero (C₁⟦b⟧) := IsZero.of_iso h2 (asIso (α.hom : _ ⟶ C₁⟦b⟧)).symm
    exact IsZero.of_iso ((shiftFunctor _ (-b)).map_isZero h3)
      ((shiftFunctorCompIsoId (D Λ T) b (-b) (by omega)).symm.app C₁)
  have hb' : Tr.b.IsCartesianOfDegree := Tr.isCartesianOfDegree_b_iff.2 hC₁
  haveI : IsIso (Tr.b.hom : _ ⟶ C₃⟦(0 : ℤ)⟧) := hb'
  haveI : DerivedCategory.TStructure.t.IsGE ((𝟭 (D Λ T)).obj C₃) (b + 1) := h3
  exact DerivedCategory.TStructure.t.isGE_of_iso (((shiftFunctorZero (D Λ T) ℤ).app C₃).symm ≪≫
    (asIso (Tr.b.hom : _ ⟶ C₃⟦(0 : ℤ)⟧)).symm ≪≫ (derivedPullbackIdIso Λ T).app C) (b + 1)

theorem zero_of_nbhd3d {T : SmallScheme₂} (C : D Λ T) (hC : Bdd C) (P : ∀ {U : SmallScheme₂}, (U ⟶ T) → Prop)
    (base : ∀ (V : SmallScheme₂) (v : V ⟶ T) [Etale v] (x : V), ∃ (U : SmallScheme₂) (u : U ⟶ T) (_ : Etale u) (b : U ⟶ V),
      P u ∧ b ≫ v = u ∧ x ∈ Set.range b)
    (van : ∀ (U : SmallScheme₂) (u : U ⟶ T) [Etale u], P u → ∀ m, Subsingleton (PullbackHypercohomologyAlong C u m)) : IsZero C := by
  obtain ⟨a, ha⟩ := hC
  have all : ∀ m, a ≤ m → C.IsGE m := fun m hm =>
    Int.le_induction ha (fun k _ hk => ge_step3d C P base van k hk) m hm
  refine isZero_of_forall_isGE C fun m => ?_
  rcases le_or_gt a m with h | h
  · exact all m h
  · exact DerivedCategory.TStructure.t.isGE_of_ge C m a h.le
end EtaleCohomologyTheory
