import Gln.Functoriality.SmallRank.EtaleCohomology.Foundations.Frobenius
import Gln.Functoriality.SmallRank.EtaleCohomology.Pushforward.ExtensionByZero
import Gln.Functoriality.SmallRank.EtaleCohomology.PoincareDuality.AffineLineShriek
section
open CategoryTheory Limits AlgebraicGeometry Opposite
noncomputable section
namespace EtaleCohomologyTheory
variable {Λ : Type} [CommRing Λ] {X Y Z S S' : SmallScheme₂}

theorem isCartesianOfDegree_of_isZero₃ {f : X ⟶ Y} {n : ℤ} {K : D Λ X} {L : D Λ Y} (φ : DerivedArrowOver f n K L) (hK : IsZero K)
    (hL : IsZero ((derivedEtalePullback Λ f).obj L)) : φ.IsCartesianOfDegree := by
  have h2 : IsZero ((shiftFunctor (D Λ X) n).obj K) := Functor.map_isZero _ hK
  exact isIso_of_source_target_iso_zero _ hL.isoZero h2.isoZero

theorem exists_lift_geomPoint_of_isOpenImmersion {j : X ⟶ Y} [IsOpenImmersion j] (z : GPt Y) (hz : z.pt ∈ Set.range j) :
    ∃ y : Sp z.Ω ⟶ X, y ≫ j = z.x := by
  refine ⟨IsOpenImmersion.lift j z.x ?_, IsOpenImmersion.lift_fac _ _ _⟩
  rintro _ ⟨p, rfl⟩
  have : p = IsLocalRing.closedPoint z.Ω := Subsingleton.elim _ _
  subst this; exact hz

theorem ext0_bij {j : X ⟶ Y} [IsOpenImmersion j] {K : D Λ X} {L : D Λ Y} {φ : DerivedArrowOver j 0 K L} (h : φ.IsExt0)
    {V W : SmallScheme₂} {e : W ⟶ Y} {j' : V ⟶ W} {e' : V ⟶ X} (sq : IsPullback j' e' e j) {M : D Λ W} {M' : D Λ V}
    (χ : DerivedArrowOver j' 0 M' M) (hχ : χ.IsCartesianOfDegree) (n : ℤ) (b : DerivedArrowOver e' n M' K) (je : V ⟶ Y) (h₁ : j' ≫ e = je)
    (h₂ : e' ≫ j = je) : ∃! a : DerivedArrowOver e n M L, χ.comp a je n h₁ = b.comp φ je n h₂ := by
  subst h₁; exact h.bij sq χ hχ n b

structure ProjLineCartesianSquare (Q' : P1 S') (Q : P1 S) (g : S' ⟶ S) where
  G : Q'.P ⟶ Q.P
  a : Q'.A ⟶ Q.A
  ja : Q'.A ⟶ Q.P
  pg : Q'.P ⟶ S
  h₁ : Q'.j ≫ G = ja
  h₂ : a ≫ Q.j = ja
  h₃ : G ≫ Q.p = pg
  h₄ : Q'.p ≫ g = pg
  sq : IsPullback Q'.j a G Q.j
  sqP : IsPullback G Q'.p Q.p g

def ProjLineCartesianSquare.id (Q : P1 S) : ProjLineCartesianSquare Q Q (𝟙 S) :=
  ⟨𝟙 _, 𝟙 _, Q.j, Q.p, Category.comp_id _, Category.id_comp _, Category.id_comp _, Category.comp_id _,
    IsPullback.of_id_snd, IsPullback.of_id_fst⟩

variable {Q' : P1 S'} {Q : P1 S} {g : S' ⟶ S}

def ProjLineCartesianSquare.Map (d : ProjLineCartesianSquare Q' Q g) {C : D Λ Q'.A} {B : D Λ Q.A} (x : ShriekPushforward Q' C) (y : ShriekPushforward Q B) {m : ℤ} (v : DerivedArrowOver d.a m C B)
    (w : DerivedArrowOver g m x.L y.L) : Prop :=
  ∃ v' : DerivedArrowOver d.G m x.B' y.B', x.e.comp v' d.ja m d.h₁ = v.comp y.e d.ja m d.h₂ ∧
    x.φ.comp w d.pg m d.h₄ = v'.comp y.φ d.pg m d.h₃

theorem ProjLineCartesianSquare.map_id {B C : D Λ Q.A} (x : ShriekPushforward Q C) (y : ShriekPushforward Q B) {m : ℤ} (v : DerivedArrowOver (𝟙 Q.A) m C B)
    (w : DerivedArrowOver (𝟙 S) m x.L y.L) : (ProjLineCartesianSquare.id Q).Map x y v w ↔ x.Map y v w := Iff.rfl

theorem ProjLineCartesianSquare.ext_unique (d : ProjLineCartesianSquare Q' Q g) {C : D Λ Q'.A} {B : D Λ Q.A} (x : ShriekPushforward Q' C) (y : ShriekPushforward Q B) {m : ℤ}
    (v : DerivedArrowOver d.a m C B) : ∃! v' : DerivedArrowOver d.G m x.B' y.B', x.e.comp v' d.ja m d.h₁ = v.comp y.e d.ja m d.h₂ :=
  ext0_bij y.he d.sq x.e x.he.1 m v d.ja d.h₁ d.h₂

theorem ProjLineCartesianSquare.exists_map (d : ProjLineCartesianSquare Q' Q g) {C : D Λ Q'.A} {B : D Λ Q.A} (x : ShriekPushforward Q' C) (y : ShriekPushforward Q B) {m : ℤ}
    (v : DerivedArrowOver d.a m C B) : ∃! w, d.Map x y v w := by
  obtain ⟨v', hv', hu⟩ := d.ext_unique x y v
  obtain ⟨w, hw⟩ := (x.hφ.bij g d.pg d.h₄ m m (zero_add m) y.L).2 (v'.comp y.φ d.pg m d.h₃)
  refine ⟨w, ⟨v', hv', hw⟩, fun w' ⟨v'', h1, h2⟩ => ?_⟩
  obtain rfl := hu v'' h1
  exact (x.hφ.bij g d.pg d.h₄ m m (zero_add m) y.L).1 (h2.trans hw.symm)

theorem nonempty_shriekPushforward_of_bdd (Q : P1 S) {B : D Λ Q.A} (hB : Bdd B) : Nonempty (ShriekPushforward Q B) := by
  obtain ⟨a, ha⟩ := hB
  obtain ⟨B', e, he, hge, -⟩ := exists_isExt0 Q.j B
  have := hge a ha
  obtain ⟨L, φ, -, hφ⟩ := DerivedArrowOver.exists_push Q.p B' a
  exact ⟨⟨B', e, he, L, φ, hφ⟩⟩

theorem comp_eq_comp_of_base_congr {W' : SmallScheme₂} {f : X ⟶ Y} {g : Y ⟶ Z} {f₁ : X ⟶ W'} {g₁ : W' ⟶ Z} {fg fg' : X ⟶ Z} (e : fg = fg')
    {n m n₁ m₁ k : ℤ} {K : D Λ X} {L : D Λ Y} {L₁ : D Λ W'} {M : D Λ Z} {φ : DerivedArrowOver f n K L} {ψ : DerivedArrowOver g m L M}
    {φ₁ : DerivedArrowOver f₁ n₁ K L₁} {ψ₁ : DerivedArrowOver g₁ m₁ L₁ M} (h : f ≫ g = fg) (h' : f ≫ g = fg') (h₁ : f₁ ≫ g₁ = fg)
    (h₁' : f₁ ≫ g₁ = fg') (hk : n + m = k) (hk' : n₁ + m₁ = k)
    (H : φ.comp ψ fg k h hk = φ₁.comp ψ₁ fg k h₁ hk') : φ.comp ψ fg' k h' hk = φ₁.comp ψ₁ fg' k h₁' hk' := by
  subst e; exact H

theorem isCartesianOfDegree_of_isExt0_comp_eq {V W : SmallScheme₂} {j' : V ⟶ W} {j : X ⟶ Y} [IsOpenImmersion j'] [IsOpenImmersion j] {G : W ⟶ Y}
    {a : V ⟶ X} (sq : IsPullback j' a G j) {ja : V ⟶ Y} (h₁ : j' ≫ G = ja) (h₂ : a ≫ j = ja) {C : D Λ V}
    {B : D Λ X} {C' : D Λ W} {B' : D Λ Y} {e' : DerivedArrowOver j' 0 C C'} {e : DerivedArrowOver j 0 B B'} (he' : e'.IsExt0) (he : e.IsExt0)
    {m : ℤ} {v : DerivedArrowOver a m C B} (hv : v.IsCartesianOfDegree) {v' : DerivedArrowOver G m C' B'} (h : e'.comp v' ja m h₁ = v.comp e ja m h₂) :
    v'.IsCartesianOfDegree := by
  refine DerivedArrowOver.isCartesianOfDegree_of_small v' fun z _ => ?_
  by_cases hz : z.pt ∈ Set.range j'
  · obtain ⟨y₀, hy₀⟩ := exists_lift_geomPoint_of_isOpenImmersion z hz
    have hc : ((DerivedArrowOver.cartesianArrow y₀ C).comp e' z.x 0 hy₀).IsCartesianOfDegree := (DerivedArrowOver.cart_isCartesianOfDegree _ _).comp he'.1 _ _
    obtain ⟨ι, hι⟩ := (hc.bij (𝟙 _) z.x (Category.id_comp _) 0 0 rfl _).2 (DerivedArrowOver.cartesianArrow z.x C')
    have hιc : ι.IsCartesianOfDegree := by
      have := DerivedArrowOver.cart_isCartesianOfDegree z.x C'; rw [← hι] at this; exact DerivedArrowOver.IsCartesianOfDegree.of_comp _ _ this hc
    have e1 : (DerivedArrowOver.cartesianArrow z.x C').comp v' (z.x ≫ G) m = ι.comp ((DerivedArrowOver.cartesianArrow y₀ C).comp (v.comp e ja m h₂) (z.x ≫ G) m
        (by rw [← hy₀, Category.assoc, h₁])) (z.x ≫ G) m := by
      rw [← hι, DerivedArrowOver.comp_assoc ι _ v' (Category.id_comp _) rfl rfl (zero_add 0) (zero_add m) (zero_add m),
        DerivedArrowOver.comp_assoc _ e' v' hy₀ h₁ rfl (zero_add 0) (zero_add m) (zero_add m), h]
    rw [e1]
    exact hιc.comp ((DerivedArrowOver.cart_isCartesianOfDegree _ _).comp (hv.comp he.1 _ _) _ _) _ _
  · have h0 : IsZero ((derivedEtalePullback Λ z.x).obj C') := he'.2 z hz
    have h1 : IsZero ((derivedEtalePullback Λ (z.map G).x).obj B') := by
      refine he.2 (z.map G) fun ⟨y₁, hy₁⟩ => hz ?_
      obtain ⟨y₀, hy₀⟩ := exists_lift_geomPoint_of_isOpenImmersion (z.map G) ⟨y₁, hy₁⟩
      have hy₀' : z.x ≫ G = (y₀ : Sp z.Ω ⟶ X) ≫ j := hy₀.symm
      refine ⟨sq.lift z.x y₀ hy₀' (IsLocalRing.closedPoint _), ?_⟩
      exact congrArg (fun φ => φ.base (IsLocalRing.closedPoint z.Ω)) (sq.lift_fst z.x y₀ hy₀')
    exact isCartesianOfDegree_of_isZero₃ _ h0 h1

theorem ext0_bdd {j : X ⟶ Y} [IsOpenImmersion j] {B : D Λ X} {B' : D Λ Y} {e : DerivedArrowOver j 0 B B'} (he : e.IsExt0)
    (hB : Bdd B) : Bdd B' := by
  obtain ⟨a, ha⟩ := hB
  obtain ⟨B₀, e₀, he₀, hge, -⟩ := exists_isExt0 j B
  obtain ⟨u, hu, -⟩ := ext0_bij he₀ IsPullback.of_id_snd e he.1 0 (DerivedArrowOver.id B) j (Category.comp_id _)
    (Category.id_comp _)
  have hc := isCartesianOfDegree_of_isExt0_comp_eq IsPullback.of_id_snd (Category.comp_id _) (Category.id_comp _) he he₀ (DerivedArrowOver.id_isCartesianOfDegree B) hu
  exact hc.bdd ⟨a, hge a ha⟩

theorem bdd_shriekPushforward {B : D Λ Q.A} (x : ShriekPushforward Q B) (hB : Bdd B) : Bdd x.L := x.hφ.bdd (ext0_bdd x.he hB)

theorem isCartesianOfDegree_of_push_comm {p : X ⟶ Y} {K₁ K₂ : D Λ X} {L₁ L₂ : D Λ Y} {φ₁ : DerivedArrowOver p 0 K₁ L₁} {φ₂ : DerivedArrowOver p 0 K₂ L₂}
    (h₁ : φ₁.IsPush) (h₂ : φ₂.IsPush) {m : ℤ} {v : DerivedArrowOver (𝟙 X) m K₁ K₂} (hv : v.IsCartesianOfDegree) {w : DerivedArrowOver (𝟙 Y) m L₁ L₂}
    (h : φ₁.comp w p m = v.comp φ₂ p m) : w.IsCartesianOfDegree := by
  have hv' : v.IsPush := (DerivedArrowOver.isPush_iff_isCartesianOfDegree v).2 hv
  have : (φ₁.comp w p m).IsPush := by rw [h]; exact hv'.comp h₂ _ _
  exact (DerivedArrowOver.isPush_iff_isCartesianOfDegree w).1 (DerivedArrowOver.IsPush.of_comp _ _ this h₁)

theorem ProjLineCartesianSquare.isCartesianOfDegree_extension_of_comp_eq (d : ProjLineCartesianSquare Q' Q g) {C : D Λ Q'.A} {B : D Λ Q.A} (x : ShriekPushforward Q' C) (y : ShriekPushforward Q B) {m : ℤ}
    {v : DerivedArrowOver d.a m C B} (hv : v.IsCartesianOfDegree) {v' : DerivedArrowOver d.G m x.B' y.B'}
    (h : x.e.comp v' d.ja m d.h₁ = v.comp y.e d.ja m d.h₂) : v'.IsCartesianOfDegree :=
  isCartesianOfDegree_of_isExt0_comp_eq d.sq d.h₁ d.h₂ x.he y.he hv h

theorem ProjLineCartesianSquare.isCartesianOfDegree_of_map_baseChange (d : ProjLineCartesianSquare Q' Q g) (hbc : BCAlong Λ Q.p g) {C : D Λ Q'.A} {B : D Λ Q.A} (x : ShriekPushforward Q' C)
    (y : ShriekPushforward Q B) (hB : Bdd B) {m : ℤ} {v : DerivedArrowOver d.a m C B} (hv : v.IsCartesianOfDegree) {w : DerivedArrowOver g m x.L y.L}
    (hw : d.Map x y v w) : w.IsCartesianOfDegree := by
  obtain ⟨v', h1, h2⟩ := hw
  have hv' := d.isCartesianOfDegree_extension_of_comp_eq x y hv h1
  obtain ⟨φ', hφ'⟩ := exists_isBC d.sqP y.φ (DerivedArrowOver.cartesianArrow d.G y.B') (DerivedArrowOver.cartesianArrow g y.L) (DerivedArrowOver.cart_isCartesianOfDegree _ _)
    (DerivedArrowOver.cart_isCartesianOfDegree _ _)
  have hp : φ'.IsPush := hbc φ' y.φ _ _ hφ' (ext0_bdd y.he hB) y.hφ
  obtain ⟨v'', rfl⟩ := ((DerivedArrowOver.cart_isCartesianOfDegree d.G y.B').bij (𝟙 _) d.G (Category.id_comp _) m m (add_zero m) _).2 v'
  obtain ⟨w'', rfl⟩ := ((DerivedArrowOver.cart_isCartesianOfDegree g y.L).bij (𝟙 _) g (Category.id_comp _) m m (add_zero m) _).2 w
  have hv'' : v''.IsCartesianOfDegree := DerivedArrowOver.IsCartesianOfDegree.of_comp _ _ hv' (DerivedArrowOver.cart_isCartesianOfDegree _ _)
  refine DerivedArrowOver.IsCartesianOfDegree.comp (isCartesianOfDegree_of_push_comm x.hφ hp hv'' ?_) (DerivedArrowOver.cart_isCartesianOfDegree _ _) _ _
  apply ((DerivedArrowOver.cart_isCartesianOfDegree g y.L).bij Q'.p d.pg d.h₄ m m (add_zero m) _).1
  have w' : φ'.comp (DerivedArrowOver.cartesianArrow g y.L) d.pg 0 d.h₄ = (DerivedArrowOver.cartesianArrow d.G y.B').comp y.φ d.pg 0 d.h₃ :=
    comp_eq_comp_of_base_congr d.h₃ d.sqP.w.symm d.h₄ rfl d.h₃ (zero_add 0) (zero_add 0) hφ'.w
  have A1 := DerivedArrowOver.comp_assoc x.φ w'' (DerivedArrowOver.cartesianArrow g y.L) (Category.comp_id Q'.p) (Category.id_comp g) d.h₄
    (zero_add m) (add_zero m) (add_zero m)
  have A2 := DerivedArrowOver.comp_assoc v'' (DerivedArrowOver.cartesianArrow d.G y.B') y.φ (Category.id_comp d.G) d.h₃ d.h₃
    (add_zero m) (zero_add 0) (add_zero m)
  have A3 := DerivedArrowOver.comp_assoc v'' φ' (DerivedArrowOver.cartesianArrow g y.L) (Category.id_comp Q'.p) d.h₄ d.h₄
    (add_zero m) (zero_add 0) (add_zero m)
  beta_reduce
  rw [A1, h2, A2, ← w', ← A3]

end EtaleCohomologyTheory
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite
noncomputable section
namespace EtaleCohomologyTheory
variable {Λ : Type} [CommRing Λ] {W X Y Z S S' S'' : SmallScheme₂}

structure SchemeWithComplex (Λ : Type) [CommRing Λ] where
  X : SmallScheme₂
  K : D Λ X
structure SchemeWithComplexHom (A B : SchemeWithComplex Λ) where
  f : A.X ⟶ B.X
  n : ℤ
  φ : DerivedArrowOver f n A.K B.K
theorem SchemeWithComplexHom.mk_comp {A B C : SchemeWithComplex Λ} {f : A.X ⟶ B.X} {g : B.X ⟶ C.X} {n m : ℤ} (φ : DerivedArrowOver f n A.K B.K)
    (ψ : DerivedArrowOver g m B.K C.K) {fg k} (h : f ≫ g = fg) (hk : n + m = k) :
    (⟨fg, k, φ.comp ψ fg k h hk⟩ : SchemeWithComplexHom A C) = ⟨f ≫ g, n + m, φ.comp ψ _ _ rfl rfl⟩ := by
  subst h hk; rfl
instance : Category (SchemeWithComplex Λ) where
  Hom := SchemeWithComplexHom
  id A := ⟨𝟙 _, 0, DerivedArrowOver.id A.K⟩
  comp a b := ⟨a.f ≫ b.f, a.n + b.n, a.φ.comp b.φ _ _ rfl rfl⟩
  id_comp a := by
    rw [← SchemeWithComplexHom.mk_comp _ _ (Category.id_comp _) (zero_add _), DerivedArrowOver.id_comp]
  comp_id a := by
    rw [← SchemeWithComplexHom.mk_comp _ _ (Category.comp_id _) (add_zero _), DerivedArrowOver.comp_id]
  assoc a b c := by
    rw [DerivedArrowOver.comp_assoc a.φ b.φ c.φ rfl rfl rfl rfl rfl rfl]
    exact SchemeWithComplexHom.mk_comp _ _ _ _
def toSchemeWithComplexHom {f : X ⟶ Y} {n : ℤ} {K : D Λ X} {L : D Λ Y} (φ : DerivedArrowOver f n K L) : (⟨X, K⟩ : SchemeWithComplex Λ) ⟶ ⟨Y, L⟩ := SchemeWithComplexHom.mk f n φ

section toSchemeWithComplexHom
variable {e : W ⟶ X} {f f' : X ⟶ Y} {g : Y ⟶ Z} {n n' m k : ℤ} {J : D Λ W} {K : D Λ X} {L : D Λ Y} {M : D Λ Z}
theorem toSchemeWithComplexHom_comp (φ : DerivedArrowOver f n K L) (ψ : DerivedArrowOver g m L M) {fg k} (h : f ≫ g = fg) (hk : n + m = k) :
    toSchemeWithComplexHom (φ.comp ψ fg k h hk) = toSchemeWithComplexHom φ ≫ toSchemeWithComplexHom ψ := SchemeWithComplexHom.mk_comp (A := ⟨X, K⟩) (B := ⟨Y, L⟩) (C := ⟨Z, M⟩) φ ψ h hk
theorem toSchemeWithComplexHom_id (K : D Λ X) : toSchemeWithComplexHom (DerivedArrowOver.id K) = 𝟙 _ := rfl
theorem toSchemeWithComplexHom_inj {φ φ' : DerivedArrowOver f n K L} (h : toSchemeWithComplexHom φ = toSchemeWithComplexHom φ') : φ = φ' := by
  have := SchemeWithComplexHom.mk.inj (A := ⟨X, K⟩) (B := ⟨Y, L⟩) h; exact eq_of_heq this.2.2
theorem toSchemeWithComplexHom_eq {φ φ' : DerivedArrowOver f n K L} : φ = φ' ↔ toSchemeWithComplexHom φ = toSchemeWithComplexHom φ' := ⟨congrArg _, toSchemeWithComplexHom_inj⟩
theorem isCartesianOfDegree_of_toSchemeWithComplexHom_eq {φ : DerivedArrowOver f n K L} {φ' : DerivedArrowOver f' n' K L} (h : toSchemeWithComplexHom φ = toSchemeWithComplexHom φ') (hφ : φ.IsCartesianOfDegree) : φ'.IsCartesianOfDegree := by
  obtain ⟨rfl, rfl, h⟩ := SchemeWithComplexHom.mk.inj (A := ⟨X, K⟩) (B := ⟨Y, L⟩) h; exact eq_of_heq h ▸ hφ
theorem toSchemeWithComplexHom_push {φ : DerivedArrowOver f n K L} {φ' : DerivedArrowOver f' n' K L} (h : toSchemeWithComplexHom φ = toSchemeWithComplexHom φ') (hφ : φ.IsPush) : φ'.IsPush := by
  obtain ⟨rfl, rfl, h⟩ := SchemeWithComplexHom.mk.inj (A := ⟨X, K⟩) (B := ⟨Y, L⟩) h; exact eq_of_heq h ▸ hφ
theorem DerivedArrowOver.IsCartesianOfDegree.shiftedHom_cancel {φ : DerivedArrowOver f n K L} (hφ : φ.IsCartesianOfDegree) {α β : DerivedArrowOver e m J K} (h : toSchemeWithComplexHom α ≫ toSchemeWithComplexHom φ = toSchemeWithComplexHom β ≫ toSchemeWithComplexHom φ) :
    α = β := (hφ.bij e _ rfl m _ rfl J).1 (toSchemeWithComplexHom_inj (by simp only [toSchemeWithComplexHom_comp, h]))
theorem DerivedArrowOver.IsPush.shiftedHom_cancel {φ : DerivedArrowOver f n K L} (hφ : φ.IsPush) {α β : DerivedArrowOver g m L M} (h : toSchemeWithComplexHom φ ≫ toSchemeWithComplexHom α = toSchemeWithComplexHom φ ≫ toSchemeWithComplexHom β) :
    α = β := (hφ.bij g _ rfl m _ rfl M).1 (toSchemeWithComplexHom_inj (by simp only [toSchemeWithComplexHom_comp, h]))
theorem DerivedArrowOver.IsCartesianOfDegree.exists_comp_toSchemeWithComplexHom_eq {φ : DerivedArrowOver f n K L} (hφ : φ.IsCartesianOfDegree) (e : W ⟶ X) (m : ℤ) {ef : W ⟶ Y} (β : DerivedArrowOver ef k J L)
    (h : e ≫ f = ef) (hk : m + n = k) : ∃ α : DerivedArrowOver e m J K, toSchemeWithComplexHom α ≫ toSchemeWithComplexHom φ = toSchemeWithComplexHom β := by
  obtain ⟨α, hα⟩ := (hφ.bij e ef h m k hk J).2 β; exact ⟨α, by rw [← hα, toSchemeWithComplexHom_comp]⟩
theorem DerivedArrowOver.IsPush.exists_toSchemeWithComplexHom_comp_eq {φ : DerivedArrowOver f n K L} (hφ : φ.IsPush) (g : Y ⟶ Z) (m : ℤ) {fg : X ⟶ Z} (β : DerivedArrowOver fg k K M)
    (h : f ≫ g = fg) (hk : n + m = k) : ∃ α : DerivedArrowOver g m L M, toSchemeWithComplexHom φ ≫ toSchemeWithComplexHom α = toSchemeWithComplexHom β := by
  obtain ⟨α, hα⟩ := (hφ.bij g fg h m k hk M).2 β; exact ⟨α, by rw [← hα, toSchemeWithComplexHom_comp]⟩
variable {fg : X ⟶ Z} {φ : DerivedArrowOver f n K L} {ψ : DerivedArrowOver g m L M} {χ : DerivedArrowOver fg k K M} (h : toSchemeWithComplexHom φ ≫ toSchemeWithComplexHom ψ = toSchemeWithComplexHom χ)
include h
theorem isCartesianOfDegree_composite_of_factors (h₁ : φ.IsCartesianOfDegree) (h₂ : ψ.IsCartesianOfDegree) : χ.IsCartesianOfDegree :=
  isCartesianOfDegree_of_toSchemeWithComplexHom_eq ((toSchemeWithComplexHom_comp φ ψ rfl rfl).trans h) (h₁.comp h₂ rfl rfl)
theorem toSchemeWithComplexHom_push_comp (h₁ : φ.IsPush) (h₂ : ψ.IsPush) : χ.IsPush :=
  toSchemeWithComplexHom_push ((toSchemeWithComplexHom_comp φ ψ rfl rfl).trans h) (h₁.comp h₂ rfl rfl)
theorem isCartesianOfDegree_left_of_composite (h₁ : χ.IsCartesianOfDegree) (h₂ : ψ.IsCartesianOfDegree) : φ.IsCartesianOfDegree :=
  DerivedArrowOver.IsCartesianOfDegree.of_comp rfl rfl (isCartesianOfDegree_of_toSchemeWithComplexHom_eq ((toSchemeWithComplexHom_comp φ ψ rfl rfl).trans h).symm h₁) h₂
theorem toSchemeWithComplexHom_push_right (h₁ : χ.IsPush) (h₂ : φ.IsPush) : ψ.IsPush :=
  DerivedArrowOver.IsPush.of_comp rfl rfl (toSchemeWithComplexHom_push ((toSchemeWithComplexHom_comp φ ψ rfl rfl).trans h).symm h₁) h₂
end toSchemeWithComplexHom
theorem DerivedArrowOver.IsCartesianOfDegree.isPush_of_isIso_of_isCartesianOfDegree {f : X ⟶ Y} [IsIso f] {n : ℤ} {K : D Λ X} {L : D Λ Y} {φ : DerivedArrowOver f n K L} (h : φ.IsCartesianOfDegree) :
    φ.IsPush := (DerivedArrowOver.isPush_iff_isCartesianOfDegree φ).2 h
theorem DerivedArrowOver.IsPush.isCartesianOfDegree_of_isPush_of_isIso {f : X ⟶ Y} [IsIso f] {n : ℤ} {K : D Λ X} {L : D Λ Y} {φ : DerivedArrowOver f n K L} (h : φ.IsPush) :
    φ.IsCartesianOfDegree := (DerivedArrowOver.isPush_iff_isCartesianOfDegree φ).1 h

theorem toSchemeWithComplexHom_ext0 {j : X ⟶ Y} [IsOpenImmersion j] {K : D Λ X} {L : D Λ Y} {φ : DerivedArrowOver j 0 K L} (h : φ.IsExt0)
    {V W : SmallScheme₂} {e : W ⟶ Y} {j' : V ⟶ W} {e' : V ⟶ X} (sq : IsPullback j' e' e j) {M : D Λ W} {M' : D Λ V}
    {χ : DerivedArrowOver j' 0 M' M} (hχ : χ.IsCartesianOfDegree) {n : ℤ} (b : DerivedArrowOver e' n M' K) :
    ∃! a : DerivedArrowOver e n M L, toSchemeWithComplexHom χ ≫ toSchemeWithComplexHom a = toSchemeWithComplexHom b ≫ toSchemeWithComplexHom φ := by
  simpa only [toSchemeWithComplexHom_eq, toSchemeWithComplexHom_comp] using h.bij sq χ hχ n b
theorem toSchemeWithComplexHom_ext0_cancel {j : X ⟶ Y} [IsOpenImmersion j] {K : D Λ X} {L : D Λ Y} {φ : DerivedArrowOver j 0 K L} (h : φ.IsExt0)
    {V W : SmallScheme₂} {e : W ⟶ Y} {j' : V ⟶ W} {e' : V ⟶ X} (sq : IsPullback j' e' e j) {M : D Λ W} {M' : D Λ V}
    {χ : DerivedArrowOver j' 0 M' M} (hχ : χ.IsCartesianOfDegree) {n : ℤ} {a a' : DerivedArrowOver e n M L} (H : toSchemeWithComplexHom χ ≫ toSchemeWithComplexHom a = toSchemeWithComplexHom χ ≫ toSchemeWithComplexHom a') : a = a' := by
  obtain ⟨b, hb⟩ := h.1.exists_comp_toSchemeWithComplexHom_eq e' n (χ.comp a _ n rfl) sq.w.symm (add_zero n)
  rw [toSchemeWithComplexHom_comp] at hb
  exact (toSchemeWithComplexHom_ext0 h sq hχ b).unique hb.symm (H.symm.trans hb.symm)

variable {Q'' : P1 S''} {Q' : P1 S'} {Q : P1 S} {g : S' ⟶ S}
theorem ProjLineCartesianSquare.map_iff (d : ProjLineCartesianSquare Q' Q g) {C : D Λ Q'.A} {B : D Λ Q.A} (x : ShriekPushforward Q' C) (y : ShriekPushforward Q B) {m : ℤ}
    (v : DerivedArrowOver d.a m C B) (w : DerivedArrowOver g m x.L y.L) : d.Map x y v w ↔ ∃ v' : DerivedArrowOver d.G m x.B' y.B',
      toSchemeWithComplexHom x.e ≫ toSchemeWithComplexHom v' = toSchemeWithComplexHom v ≫ toSchemeWithComplexHom y.e ∧ toSchemeWithComplexHom x.φ ≫ toSchemeWithComplexHom w = toSchemeWithComplexHom v' ≫ toSchemeWithComplexHom y.φ := by
  simp only [ProjLineCartesianSquare.Map, toSchemeWithComplexHom_eq, toSchemeWithComplexHom_comp]
theorem ProjLineCartesianSquare.wA (d : ProjLineCartesianSquare Q' Q g) : d.a ≫ Q.j ≫ Q.p = (Q'.j ≫ Q'.p) ≫ g := by
  rw [← Category.assoc, d.h₂, ← d.h₁, Category.assoc, d.h₃, Category.assoc, d.h₄]
theorem ProjLineCartesianSquare.sqA (d : ProjLineCartesianSquare Q' Q g) : IsPullback d.a (Q'.j ≫ Q'.p) (Q.j ≫ Q.p) g :=
  d.sq.flip.paste_vert d.sqP
def ProjLineCartesianSquare.comp {g₁ : S'' ⟶ S'} (d₁ : ProjLineCartesianSquare Q'' Q' g₁) (d₂ : ProjLineCartesianSquare Q' Q g) : ProjLineCartesianSquare Q'' Q (g₁ ≫ g) :=
  ⟨d₁.G ≫ d₂.G, d₁.a ≫ d₂.a, _, _, rfl, (d₁.sq.paste_vert d₂.sq).w.symm, (d₁.sqP.paste_horiz d₂.sqP).w, rfl,
    d₁.sq.paste_vert d₂.sq, d₁.sqP.paste_horiz d₂.sqP⟩
theorem ProjLineCartesianSquare.map_sq {S₁ S₂ S₃ S₄ : SmallScheme₂} {Q₁ : P1 S₁} {Q₂ : P1 S₂} {Q₃ : P1 S₃} {Q₄ : P1 S₄} {g₁ g₂ g₃ g₄}
    (d₁ : ProjLineCartesianSquare Q₁ Q₂ g₁) (d₂ : ProjLineCartesianSquare Q₂ Q₄ g₂) (d₃ : ProjLineCartesianSquare Q₁ Q₃ g₃) (d₄ : ProjLineCartesianSquare Q₃ Q₄ g₄)
    (hG : d₁.G ≫ d₂.G = d₃.G ≫ d₄.G) (hg : g₁ ≫ g₂ = g₃ ≫ g₄) {C₁ C₂ C₃ C₄}
    {x₁ : ShriekPushforward (Λ := Λ) Q₁ C₁} {x₂ : ShriekPushforward Q₂ C₂} {x₃ : ShriekPushforward Q₃ C₃} {x₄ : ShriekPushforward Q₄ C₄} {m₁ m₂ m₃ m₄ : ℤ}
    (hm : m₁ + m₂ = m₃ + m₄) {v₁ : DerivedArrowOver _ m₁ _ _} {v₂ : DerivedArrowOver _ m₂ _ _} {v₃ : DerivedArrowOver _ m₃ _ _} {v₄ : DerivedArrowOver _ m₄ _ _}
    {w₁ w₂ w₃ w₄} (h₁ : d₁.Map x₁ x₂ v₁ w₁) (h₂ : d₂.Map x₂ x₄ v₂ w₂) (h₃ : d₃.Map x₁ x₃ v₃ w₃)
    (h₄ : d₄.Map x₃ x₄ v₄ w₄) (h : toSchemeWithComplexHom v₁ ≫ toSchemeWithComplexHom v₂ = toSchemeWithComplexHom v₃ ≫ toSchemeWithComplexHom v₄) : toSchemeWithComplexHom w₁ ≫ toSchemeWithComplexHom w₂ = toSchemeWithComplexHom w₃ ≫ toSchemeWithComplexHom w₄ := by
  rw [ProjLineCartesianSquare.map_iff] at h₁ h₂ h₃ h₄
  obtain ⟨V₁, a₁, b₁⟩ := h₁; obtain ⟨V₂, a₂, b₂⟩ := h₂; obtain ⟨V₃, a₃, b₃⟩ := h₃; obtain ⟨V₄, a₄, b₄⟩ := h₄
  have hV : V₁.comp V₂ _ _ rfl rfl = V₃.comp V₄ _ _ hG.symm hm.symm :=
    toSchemeWithComplexHom_ext0_cancel x₄.he (d₁.sq.paste_vert d₂.sq) x₁.he.1
      (by rw [toSchemeWithComplexHom_comp, toSchemeWithComplexHom_comp, reassoc_of% a₁, a₂, reassoc_of% a₃, a₄, reassoc_of% h])
  rw [toSchemeWithComplexHom_eq, toSchemeWithComplexHom_comp, toSchemeWithComplexHom_comp] at hV
  have : w₁.comp w₂ _ _ rfl rfl = w₃.comp w₄ _ _ hg.symm hm.symm := x₁.hφ.shiftedHom_cancel
    (by rw [toSchemeWithComplexHom_comp, toSchemeWithComplexHom_comp, reassoc_of% b₁, b₂, reassoc_of% b₃, b₄, reassoc_of% hV])
  rwa [toSchemeWithComplexHom_eq, toSchemeWithComplexHom_comp, toSchemeWithComplexHom_comp] at this
end EtaleCohomologyTheory
end
end
