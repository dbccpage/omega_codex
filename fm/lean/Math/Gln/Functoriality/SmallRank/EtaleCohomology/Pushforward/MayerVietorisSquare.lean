import Gln.Functoriality.SmallRank.EtaleCohomology.Foundations.LongExactSequence
import Gln.Functoriality.SmallRank.EtaleCohomology.Pushforward.ExtensionByZero
section
open CategoryTheory Limits AlgebraicGeometry Opposite Abelian
noncomputable section
namespace EtaleCohomologyTheory
variable {Λ : Type} [CommRing Λ] {W X Y Z : SmallScheme₂}
structure MayerVietorisSquare₂ {T U V W : SmallScheme₂} (u : U ⟶ T) (v : V ⟶ T) (a : W ⟶ U) (b : W ⟶ V) : Prop where
  ou : IsOpenImmersion u
  ov : IsOpenImmersion v
  sq : IsPullback a b u v
  cov : ∀ x, x ∈ Set.range u ∨ x ∈ Set.range v
def DerivedArrowOver.AcycOn {T T' A A' : SmallScheme₂} {f : T' ⟶ T} {n : ℤ} {K' : D Λ T'} {K : D Λ T} (φ : DerivedArrowOver f n K' K) (i : A ⟶ T)
    (i' : A' ⟶ T') (fa : A' ⟶ A) (h : i' ≫ f = fa ≫ i) : Prop :=
  ∀ φ' : DerivedArrowOver fa n ((derivedEtalePullback Λ i').obj K') ((derivedEtalePullback Λ i).obj K),
    φ'.comp (DerivedArrowOver.cartesianArrow i K) (i' ≫ f) n h.symm = (DerivedArrowOver.cartesianArrow i' K').comp φ (i' ≫ f) n → φ'.Acyc

namespace DerivedArrowOver
theorem comp_eq_comp_iff_of_eq {Y₁ Y₂ : SmallScheme₂} {f₁ : X ⟶ Y₁} {g₁ : Y₁ ⟶ Z} {f₂ : X ⟶ Y₂} {g₂ : Y₂ ⟶ Z}
    {n₁ m₁ n₂ m₂ k : ℤ} {K : D Λ X} {L₁ : D Λ Y₁} {L₂ : D Λ Y₂} {M : D Λ Z} (φ₁ : DerivedArrowOver f₁ n₁ K L₁)
    (ψ₁ : DerivedArrowOver g₁ m₁ L₁ M) (φ₂ : DerivedArrowOver f₂ n₂ K L₂) (ψ₂ : DerivedArrowOver g₂ m₂ L₂ M) {fg fg' : X ⟶ Z} (e : fg = fg')
    (h₁ : f₁ ≫ g₁ = fg) (h₂ : f₂ ≫ g₂ = fg) (hk₁ : n₁ + m₁ = k) (hk₂ : n₂ + m₂ = k) :
    φ₁.comp ψ₁ fg k h₁ hk₁ = φ₂.comp ψ₂ fg k h₂ hk₂ ↔
      φ₁.comp ψ₁ fg' k (h₁.trans e) hk₁ = φ₂.comp ψ₂ fg' k (h₂.trans e) hk₂ := by
  subst e; rfl

theorem isCartesianOfDegree_of_comp_left3e {f : X ⟶ Y} {m : ℤ} {A B : D Λ X} {C : D Λ Y} {α : DerivedArrowOver (𝟙 X) 0 A B}
    (hα : α.IsCartesianOfDegree) {ψ : DerivedArrowOver f m B C} {f' : X ⟶ Y} (h : 𝟙 X ≫ f = f')
    (H : (α.comp ψ f' m h (zero_add m)).IsCartesianOfDegree) : ψ.IsCartesianOfDegree := by
  obtain ⟨β, hβ⟩ := (hα.bij (𝟙 X) (𝟙 X) (by simp) 0 0 (by simp) B).2 (DerivedArrowOver.id B)
  beta_reduce at hβ
  have hβc : β.IsCartesianOfDegree := DerivedArrowOver.IsCartesianOfDegree.of_comp (fg := 𝟙 X) (k := 0) (by simp) (by simp) (by rw [hβ]; exact DerivedArrowOver.id_isCartesianOfDegree B) hα
  have e : ψ = β.comp (α.comp ψ f' m h (zero_add m)) f m (by simp [← h]) (zero_add m) := by
    rw [← DerivedArrowOver.comp_assoc β α ψ (ef := 𝟙 X) (by simp) h (by simp) (add_zero 0) (zero_add m) (zero_add m), hβ, DerivedArrowOver.id_comp]
  rw [e]; exact DerivedArrowOver.IsCartesianOfDegree.comp hβc H _ _

theorem isCartesianOfDegree_of_isZero3e {f : X ⟶ Y} {K : D Λ X} {L : D Λ Y} (ψ : DerivedArrowOver f 0 K L) (h1 : IsZero K)
    (h2 : IsZero ((derivedEtalePullback Λ f).obj L)) : ψ.IsCartesianOfDegree := by
  have h3 : IsZero (K⟦(0 : ℤ)⟧) := (shiftFunctor _ (0 : ℤ)).map_isZero h1
  show IsIso (ψ.hom : _ ⟶ K⟦(0 : ℤ)⟧)
  exact ⟨h3.to_ _, h2.eq_of_src _ _, h3.eq_of_src _ _⟩
end DerivedArrowOver

theorem Tri.Arr.trans3e {f : X ⟶ Y} {g : Y ⟶ Z} {K₁ K₂ K₃ : D Λ X} {L₁ L₂ L₃ : D Λ Y} {M₁ M₂ M₃ : D Λ Z}
    {T : Tri K₁ K₂ K₃} {T' : Tri L₁ L₂ L₃} {T'' : Tri M₁ M₂ M₃} {φ₁ : DerivedArrowOver f 0 K₁ L₁} {φ₂ : DerivedArrowOver f 0 K₂ L₂}
    {φ₃ : DerivedArrowOver f 0 K₃ L₃} {ψ₁ : DerivedArrowOver g 0 L₁ M₁} {ψ₂ : DerivedArrowOver g 0 L₂ M₂} {ψ₃ : DerivedArrowOver g 0 L₃ M₃}
    (A : Tri.Arr T T' f φ₁ φ₂ φ₃) (B : Tri.Arr T' T'' g ψ₁ ψ₂ ψ₃) (fg : X ⟶ Z) (h : f ≫ g = fg) :
    Tri.Arr T T'' fg (φ₁.comp ψ₁ fg 0) (φ₂.comp ψ₂ fg 0) (φ₃.comp ψ₃ fg 0) where
  a := by
    rw [← DerivedArrowOver.comp_assoc T.a φ₁ ψ₁ (ef := f) (by simp) h h (add_zero 0) (add_zero 0) (add_zero 0), A.a,
      DerivedArrowOver.comp_assoc φ₂ T'.a ψ₁ (fg := g) (by simp) (by simp) h (add_zero 0) (add_zero 0) (add_zero 0), B.a,
      ← DerivedArrowOver.comp_assoc φ₂ ψ₂ T''.a (ef := fg) h (by simp) (by simp) (add_zero 0) (add_zero 0) (add_zero 0)]
  b := by
    rw [← DerivedArrowOver.comp_assoc T.b φ₂ ψ₂ (ef := f) (by simp) h h (add_zero 0) (add_zero 0) (add_zero 0), A.b,
      DerivedArrowOver.comp_assoc φ₃ T'.b ψ₂ (fg := g) (by simp) (by simp) h (add_zero 0) (add_zero 0) (add_zero 0), B.b,
      ← DerivedArrowOver.comp_assoc φ₃ ψ₃ T''.b (ef := fg) h (by simp) (by simp) (add_zero 0) (add_zero 0) (add_zero 0)]
  c := by
    rw [← DerivedArrowOver.comp_assoc T.c φ₃ ψ₃ (ef := f) (by simp) h h (add_zero 1) (add_zero 0) (add_zero 1), A.c,
      DerivedArrowOver.comp_assoc φ₁ T'.c ψ₃ (fg := g) (by simp) (by simp) h (zero_add (1:ℤ)) (add_zero (1:ℤ)) (add_zero (1:ℤ)), B.c,
      ← DerivedArrowOver.comp_assoc φ₁ ψ₁ T''.c (ef := fg) h (by simp) (by simp) (add_zero (0:ℤ)) (zero_add (1:ℤ)) (zero_add (1:ℤ))]

theorem DerivedArrowOver.IsExt0.bijective_cartesian_comp_of_ext0 {j : X ⟶ Y} [IsOpenImmersion j] {K : D Λ X} {L : D Λ Y} {φ : DerivedArrowOver j 0 K L} (h : φ.IsExt0)
    {V : SmallScheme₂} {e : W ⟶ Y} {j' : V ⟶ W} {e' : V ⟶ X} (sq : IsPullback j' e' e j) {M : D Λ W} {M' : D Λ V}
    (χ : DerivedArrowOver j' 0 M' M) (hχ : χ.IsCartesianOfDegree) (n : ℤ) (fg : V ⟶ Y) (hfg : j' ≫ e = fg) :
    Function.Bijective fun a : DerivedArrowOver e n M L => χ.comp a fg n hfg (zero_add n) := by
  subst hfg
  have hb := h.1.bij e' (j' ≫ e) sq.w.symm n n (add_zero n) M'
  constructor
  · intro a₁ a₂ H
    obtain ⟨b, hb'⟩ := hb.2 (χ.comp a₁ (j' ≫ e) n)
    obtain ⟨a, -, ha⟩ := DerivedArrowOver.IsExt0.bij h sq χ hχ n b
    exact (ha a₁ hb'.symm).trans (ha a₂ (H.symm.trans hb'.symm)).symm
  · intro z
    obtain ⟨b, hb'⟩ := hb.2 z
    obtain ⟨a, ha, -⟩ := DerivedArrowOver.IsExt0.bij h sq χ hχ n b
    exact ⟨a, ha.trans hb'⟩

theorem lift3e {Ω : Type} [Field Ω] {T A : SmallScheme₂} (j : A ⟶ T) [IsOpenImmersion j] (x : Sp Ω ⟶ T)
    (hx : x (IsLocalRing.closedPoint Ω) ∈ Set.range j) : ∃ y : Sp Ω ⟶ A, y ≫ j = x := by
  have : Subsingleton (Sp Ω) := inferInstanceAs (Subsingleton (PrimeSpectrum Ω))
  refine ⟨IsOpenImmersion.lift j x ?_, IsOpenImmersion.lift_fac _ _ _⟩
  rintro _ ⟨p, rfl⟩
  rwa [Subsingleton.elim p (IsLocalRing.closedPoint Ω)]

theorem cart_comp_isCartesianOfDegree_of_factorisation {T A : SmallScheme₂} {j : A ⟶ T} {B₀ : D Λ A} {B J : D Λ T} {χ : DerivedArrowOver j 0 B₀ B} (hχ : χ.IsCartesianOfDegree)
    {ι : DerivedArrowOver (𝟙 T) 0 B J} {ψ : DerivedArrowOver j 0 B₀ J} (hψ : ψ.IsCartesianOfDegree) (H : χ.comp ι j 0 = ψ) {S : SmallScheme₂} (x : S ⟶ T)
    (y : S ⟶ A) (hy : y ≫ j = x) (fg : S ⟶ T) (hfg : x ≫ 𝟙 T = fg) :
    ((DerivedArrowOver.cartesianArrow x B).comp ι fg 0 hfg).IsCartesianOfDegree := by
  have c1 : ((DerivedArrowOver.cartesianArrow y B₀).comp ψ x 0 hy).IsCartesianOfDegree := DerivedArrowOver.IsCartesianOfDegree.comp (DerivedArrowOver.cart_isCartesianOfDegree _ _) hψ _ _
  obtain ⟨α, hα⟩ := ((DerivedArrowOver.cart_isCartesianOfDegree x B).bij (𝟙 S) x (by simp) 0 0 (by simp) _).2
    ((DerivedArrowOver.cartesianArrow y B₀).comp χ x 0 hy)
  beta_reduce at hα
  have cα : α.IsCartesianOfDegree := DerivedArrowOver.IsCartesianOfDegree.of_comp (fg := x) (k := 0) (by simp) (by simp)
    (by rw [hα]; exact DerivedArrowOver.IsCartesianOfDegree.comp (DerivedArrowOver.cart_isCartesianOfDegree _ _) hχ _ _) (DerivedArrowOver.cart_isCartesianOfDegree x B)
  refine DerivedArrowOver.isCartesianOfDegree_of_comp_left3e cα (f' := x) (by simp [← hfg]) ?_
  rw [← DerivedArrowOver.comp_assoc α (DerivedArrowOver.cartesianArrow x B) ι (ef := x) (by simp) hfg (by simp) (add_zero 0) (add_zero 0) (add_zero 0), hα,
    DerivedArrowOver.comp_assoc (DerivedArrowOver.cartesianArrow y B₀) χ ι (fg := j) hy (by simp) (by simp) (add_zero 0) (add_zero 0) (add_zero 0), H]
  exact c1
end EtaleCohomologyTheory
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite Abelian
noncomputable section
namespace EtaleCohomologyTheory
variable {T U V W : SmallScheme₂} {u : U ⟶ T} {v : V ⟶ T} {a : W ⟶ U} {b : W ⟶ V}

structure MayerVietorisConeData (Λ : Type) [CommRing Λ] (h : MayerVietorisSquare₂ u v a b) : Type 1 where
  Ju : D Λ T
  Jv : D Λ T
  Jw : D Λ T
  C₁ : D Λ T
  C₂ : D Λ T
  φu : DerivedArrowOver u 0 (done Λ U) Ju
  φv : DerivedArrowOver v 0 (done Λ V) Jv
  φw : DerivedArrowOver (a ≫ u) 0 (done Λ W) Jw
  eu : φu.IsExt0
  ev : φv.IsExt0
  ew : φw.IsExt0
  ιu : DerivedArrowOver (𝟙 T) 0 (done Λ T) Ju
  ιv : DerivedArrowOver (𝟙 T) 0 (done Λ T) Jv
  κu : DerivedArrowOver (𝟙 T) 0 Ju Jw
  κv : DerivedArrowOver (𝟙 T) 0 Jv Jw
  hιu : (DerivedArrowOver.u u).comp ιu u 0 = φu
  hιv : (DerivedArrowOver.u v).comp ιv v 0 = φv
  hκu : ((DerivedArrowOver.u a).comp φu (a ≫ u) 0).comp κu (a ≫ u) 0 = φw
  hκv : ((DerivedArrowOver.u b).comp φv (a ≫ u) 0 h.sq.w.symm).comp κv (a ≫ u) 0 = φw
  T₁ : Tri Jw Ju C₁
  T₂ : Tri Jv (done Λ T) C₂
  hT₁ : T₁.a = κu
  hT₂ : T₂.a = ιv
  φ₃ : DerivedArrowOver (𝟙 T) 0 C₂ C₁
  A : Tri.Arr T₂ T₁ (𝟙 T) κv ιu φ₃
  c₃ : φ₃.IsCartesianOfDegree

theorem mayerVietorisSquare_isOpenImmersion (h : MayerVietorisSquare₂ u v a b) : IsOpenImmersion a := by
  haveI := h.ou; haveI := h.ov
  rw [← h.sq.isoPullback_hom_fst]; infer_instance

theorem nonempty_mayerVietorisConeData (Λ : Type) [CommRing Λ] (h : MayerVietorisSquare₂ u v a b) : Nonempty (MayerVietorisConeData Λ h) := by
  haveI := h.ou; haveI := h.ov; haveI := mayerVietorisSquare_isOpenImmersion h
  obtain ⟨Ju, φu, eu, -, -⟩ := exists_isExt0 u (done Λ U)
  obtain ⟨Jv, φv, ev, -, -⟩ := exists_isExt0 v (done Λ V)
  obtain ⟨Jw, φw, ew, -, -⟩ := exists_isExt0 (a ≫ u) (done Λ W)
  have sqU : IsPullback u (𝟙 U) (𝟙 T) u := IsPullback.of_vert_isIso ⟨by simp⟩
  have sqV : IsPullback v (𝟙 V) (𝟙 T) v := IsPullback.of_vert_isIso ⟨by simp⟩
  have sqW : IsPullback (a ≫ u) (𝟙 W) (𝟙 T) (a ≫ u) := IsPullback.of_vert_isIso ⟨by simp⟩
  obtain ⟨ιu, hιu⟩ := (DerivedArrowOver.IsExt0.bijective_cartesian_comp_of_ext0 eu sqU (DerivedArrowOver.u u) (DerivedArrowOver.cst_isCartesianOfDegree _) 0 u (by simp)).2 φu
  obtain ⟨ιv, hιv⟩ := (DerivedArrowOver.IsExt0.bijective_cartesian_comp_of_ext0 ev sqV (DerivedArrowOver.u v) (DerivedArrowOver.cst_isCartesianOfDegree _) 0 v (by simp)).2 φv
  beta_reduce at hιu hιv
  obtain ⟨κu, hκu⟩ := (DerivedArrowOver.IsExt0.bijective_cartesian_comp_of_ext0 ew sqW ((DerivedArrowOver.u a).comp φu (a ≫ u) 0)
    (DerivedArrowOver.IsCartesianOfDegree.comp (DerivedArrowOver.cst_isCartesianOfDegree _) eu.1 _ _) 0 (a ≫ u) (by simp)).2 φw
  obtain ⟨κv, hκv⟩ := (DerivedArrowOver.IsExt0.bijective_cartesian_comp_of_ext0 ew sqW ((DerivedArrowOver.u b).comp φv (a ≫ u) 0 h.sq.w.symm)
    (DerivedArrowOver.IsCartesianOfDegree.comp (DerivedArrowOver.cst_isCartesianOfDegree _) ev.1 _ _) 0 (a ≫ u) (by simp)).2 φw
  beta_reduce at hκu hκv
  obtain ⟨C₁, T₁, hT₁⟩ := Tri.exists_cone κu
  obtain ⟨C₂, T₂, hT₂⟩ := Tri.exists_cone ιv
  have eu1 : (DerivedArrowOver.u a).comp (DerivedArrowOver.u u) (a ≫ u) 0 = DerivedArrowOver.u (Λ := Λ) (a ≫ u) := DerivedArrowOver.cst_comp _ rfl
  have ev1 : (DerivedArrowOver.u b).comp (DerivedArrowOver.u v) (a ≫ u) 0 h.sq.w.symm = DerivedArrowOver.u (Λ := Λ) (a ≫ u) := DerivedArrowOver.cst_comp _ _
  have wu : (DerivedArrowOver.u (a ≫ u)).comp (ιu.comp κu (𝟙 T) 0) (a ≫ u) 0 = φw := by
    rw [← DerivedArrowOver.comp_assoc (DerivedArrowOver.u (a ≫ u)) ιu κu (ef := a ≫ u) (by simp) (by simp) (by simp) (add_zero 0)
      (add_zero 0) (add_zero 0), ← eu1, DerivedArrowOver.comp_assoc (DerivedArrowOver.u a) (DerivedArrowOver.u u) ιu (fg := u) rfl (by simp) (by simp)
      (add_zero 0) (add_zero 0) (add_zero 0), hιu]
    exact hκu
  have wv : (DerivedArrowOver.u (a ≫ u)).comp (ιv.comp κv (𝟙 T) 0) (a ≫ u) 0 = φw := by
    rw [← DerivedArrowOver.comp_assoc (DerivedArrowOver.u (a ≫ u)) ιv κv (ef := a ≫ u) (by simp) (by simp) (by simp) (add_zero 0)
      (add_zero 0) (add_zero 0), ← ev1, DerivedArrowOver.comp_assoc (DerivedArrowOver.u b) (DerivedArrowOver.u v) ιv (fg := v) h.sq.w.symm (by simp)
      (by simp) (add_zero 0) (add_zero 0) (add_zero 0), hιv]
    exact hκv
  have comm : T₂.a.comp κv (𝟙 T) 0 = ιu.comp T₁.a (𝟙 T) 0 := by
    rw [hT₁, hT₂]
    exact (DerivedArrowOver.IsExt0.bijective_cartesian_comp_of_ext0 ew sqW (DerivedArrowOver.u (a ≫ u)) (DerivedArrowOver.cst_isCartesianOfDegree _) 0 (a ≫ u) (by simp)).1 (wv.trans wu.symm)
  obtain ⟨φ₃, A⟩ := Tri.complete₃ T₂ T₁ κv ιu comm
  refine ⟨⟨Ju, Jv, Jw, C₁, C₂, φu, φv, φw, eu, ev, ew, ιu, ιv, κu, κv, hιu, hιv, hκu, hκv, T₁, T₂, hT₁, hT₂,
    φ₃, A, ?_⟩⟩
  refine DerivedArrowOver.isCartesianOfDegree_of_small φ₃ fun x _ => ?_
  letI := x.fld
  obtain ⟨P₂, AP₂⟩ := Tri.exists_pull T₂ x.x (DerivedArrowOver.cartesianArrow x.x Jv) (DerivedArrowOver.cartesianArrow x.x (done Λ T)) (DerivedArrowOver.cartesianArrow x.x C₂)
    (DerivedArrowOver.cart_isCartesianOfDegree _ _) (DerivedArrowOver.cart_isCartesianOfDegree _ _) (DerivedArrowOver.cart_isCartesianOfDegree _ _)
  have AA := AP₂.trans3e A (x.x ≫ 𝟙 T) rfl
  have W_of : x.pt ∈ Set.range (a ≫ u) → x.pt ∈ Set.range u ∧ x.pt ∈ Set.range v := by
    rintro ⟨p, hp⟩
    refine ⟨⟨a p, by rw [← hp, Scheme.Hom.comp_apply]⟩, ⟨b p, by rw [← hp, ← Scheme.Hom.comp_apply, h.sq.w]⟩⟩
  by_cases hu : x.pt ∈ Set.range u
  · obtain ⟨y, hy⟩ := lift3e u x.x hu
    have c2 := cart_comp_isCartesianOfDegree_of_factorisation (DerivedArrowOver.cst_isCartesianOfDegree _) eu.1 hιu x.x y hy (x.x ≫ 𝟙 T) rfl
    by_cases hv : x.pt ∈ Set.range v
    · obtain ⟨y₂, hy₂⟩ := lift3e v x.x hv
      have hz : h.sq.lift y y₂ (hy.trans hy₂.symm) ≫ a ≫ u = x.x := by
        rw [← Category.assoc, h.sq.lift_fst, hy]
      have c1 := cart_comp_isCartesianOfDegree_of_factorisation (DerivedArrowOver.IsCartesianOfDegree.comp (DerivedArrowOver.cst_isCartesianOfDegree _) ev.1 _ _) ew.1 hκv x.x _ hz (x.x ≫ 𝟙 T) rfl
      exact AA.isCartesian_three_of_one_two c1 c2
    · have z2 : IsZero ((derivedEtalePullback Λ (x.x ≫ 𝟙 T)).obj Jw) := by
        rw [Category.comp_id]; exact ew.2 x fun hw => hv (W_of hw).2
      exact AA.isCartesian_three_of_one_two (DerivedArrowOver.isCartesianOfDegree_of_isZero3e _ (ev.2 x hv) z2) c2
  · have hv : x.pt ∈ Set.range v := (h.cov x.pt).resolve_left hu
    obtain ⟨y, hy⟩ := lift3e v x.x hv
    obtain ⟨P₁, -⟩ := Tri.exists_pull T₁ (x.x ≫ 𝟙 T) (DerivedArrowOver.cartesianArrow _ Jw) (DerivedArrowOver.cartesianArrow _ Ju) (DerivedArrowOver.cartesianArrow _ C₁)
      (DerivedArrowOver.cart_isCartesianOfDegree _ _) (DerivedArrowOver.cart_isCartesianOfDegree _ _) (DerivedArrowOver.cart_isCartesianOfDegree _ _)
    have zu : IsZero ((derivedEtalePullback Λ (x.x ≫ 𝟙 T)).obj Ju) := by rw [Category.comp_id]; exact eu.2 x hu
    have zw : IsZero ((derivedEtalePullback Λ (x.x ≫ 𝟙 T)).obj Jw) := by
      rw [Category.comp_id]; exact ew.2 x fun hw => hu (W_of hw).1
    have zC₁ : IsZero ((derivedEtalePullback Λ (x.x ≫ 𝟙 T)).obj C₁) :=
      P₁.isCartesianOfDegree_a_iff.1 (DerivedArrowOver.isCartesianOfDegree_of_isZero3e _ zu (IsZero.of_iso zw ((derivedPullbackIdIso Λ _).app _)))
    have c2 := cart_comp_isCartesianOfDegree_of_factorisation (DerivedArrowOver.cst_isCartesianOfDegree _) ev.1 hιv x.x y hy x.x (by simp)
    have zC₂ : IsZero ((derivedEtalePullback Λ x.x).obj C₂) := by
      refine P₂.isCartesianOfDegree_a_iff.1 (DerivedArrowOver.IsCartesianOfDegree.of_comp (fg := x.x) (k := 0) (by simp) (by simp) ?_ (DerivedArrowOver.cart_isCartesianOfDegree _ _))
      rw [AP₂.a, hT₂]; exact c2
    exact DerivedArrowOver.isCartesianOfDegree_of_isZero3e _ zC₂ zC₁
end EtaleCohomologyTheory
end
end
