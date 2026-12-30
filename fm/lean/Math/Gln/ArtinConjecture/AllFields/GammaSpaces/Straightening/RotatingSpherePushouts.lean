import Mathlib
open CategoryTheory Limits
noncomputable section
namespace ArtinAllFields.GammaSpaceModel.SphereStraightening

variable {𝒞 𝒞' 𝒟 𝒟' : Type*} [Category* 𝒞] [Category* 𝒞'] [Category* 𝒟] [Category* 𝒟'] {G : Type} [Group G]

structure Geo (Y : 𝒟) where
  {V C E₁ P C' E : 𝒟}
  {ε : V ⟶ Y} {t : V ⟶ V} {c : V ⟶ C} {u₁ : C ⟶ E₁} {v₁ : Y ⟶ E₁} {l r : C ⟶ P} {m : P ⟶ E₁} {c' : P ⟶ C'} {u : C' ⟶ E} {v : E₁ ⟶ E}
  s₁ : IsPushout c ε u₁ v₁
  s₂ : IsPushout c (t ≫ c) l r
  s₃ : IsPushout c' m u v
  lm : l ≫ m = u₁
  rm : r ≫ m = u₁
  mono : Mono c
  mono' : Mono c'

attribute [instance] Geo.mono Geo.mono'

def Geo.map {Y : 𝒟} (S : Geo Y) (F : 𝒟 ⥤ 𝒟') [PreservesColimitsOfShape WalkingSpan F] [F.PreservesMonomorphisms] : Geo (F.obj Y) :=
  .mk (t := F.map S.t) (l := F.map S.l) (r := F.map S.r) (S.s₁.map F) (by rw [← F.map_comp]; exact S.s₂.map F) (S.s₃.map F)
    (by rw [← F.map_comp, S.lm]) (by rw [← F.map_comp, S.rm]) inferInstance inferInstance

structure Cop (g : G) {Y V : 𝒟} (ε : V ⟶ Y) (t : V ⟶ V) (ι : G → (Y ⟶ V)) : Prop where
  colim : Nonempty (IsColimit (Cofan.mk V ι))
  ιε (a) : ι a ≫ ε = 𝟙 _
  ιt (a) : ι a ≫ t = ι (a * g)

variable {g : G}

lemma Cop.map {Y V : 𝒟} {ε : V ⟶ Y} {t ι} (h : Cop g ε t ι) (F : 𝒟 ⥤ 𝒟') [PreservesColimitsOfShape (Discrete G) F] :
    Cop g (F.map ε) (F.map t) fun a => F.map (ι a) :=
  ⟨h.colim.map (isColimitCofanMkObjOfIsColimit F _ _), fun a => by rw [← F.map_comp, h.ιε, F.map_id], fun a => by rw [← F.map_comp, h.ιt]⟩

lemma Cop.ext {Y V Z : 𝒟} {ε : V ⟶ Y} {t ι} (h : Cop g ε t ι) {f f' : V ⟶ Z} (e : ∀ a, ι a ≫ f = ι a ≫ f') : f = f' :=
  Cofan.IsColimit.hom_ext h.colim.some _ _ e

lemma Cop.desc {Y V Z : 𝒟} {ε : V ⟶ Y} {t ι} (h : Cop g ε t ι) (f : G → (Y ⟶ Z)) : ∃ d : V ⟶ Z, ∀ a, ι a ≫ d = f a :=
  ⟨_, Cofan.IsColimit.fac h.colim.some f⟩

lemma Cop.proj [Preadditive 𝒟] [Fintype G] [DecidableEq G] {Y V : 𝒟} {ε : V ⟶ Y} {t ι} (h : Cop g ε t ι) :
    ∃ π : G → (V ⟶ Y), (∀ b a, ι a ≫ π b = if a = b then 𝟙 _ else 0) ∧ ∑ a, π a ≫ ι a = 𝟙 _ := by
  choose π hπ using fun b => h.desc fun a => if a = b then 𝟙 Y else 0
  exact ⟨π, hπ, h.ext fun a => by simp [Preadditive.comp_sum, reassoc_of% hπ, ite_comp]⟩

def el (q : 𝒞 ⥤ SingleObj G) {c c' : 𝒞} (f : c ⟶ c') : G := q.map f
@[simp] lemma groupElement_id (q : 𝒞 ⥤ SingleObj G) (c : 𝒞) : el q (𝟙 c) = 1 := q.map_id c
@[simp] lemma groupElement_comp (q : 𝒞 ⥤ SingleObj G) {a b c : 𝒞} (f : a ⟶ b) (f' : b ⟶ c) : el q (f ≫ f') = el q f' * el q f := q.map_comp f f'

def Ind (g : G) (q : 𝒞 ⥤ SingleObj G) {Y V : 𝒞 ⥤ 𝒟} (ε : V ⟶ Y) (t : V ⟶ V) : Prop :=
  ∃ ι : ∀ c, G → (Y.obj c ⟶ V.obj c), (∀ c, Cop g (ε.app c) (t.app c) (ι c)) ∧
    ∀ {c c'} (f : c ⟶ c') a, ι c a ≫ V.map f = Y.map f ≫ ι c' (el q f * a)

section
variable {q : 𝒞 ⥤ SingleObj G} {Y V : 𝒞 ⥤ 𝒟} {ε : V ⟶ Y} {t : V ⟶ V}

lemma Ind.comap (h : Ind g q ε t) (u : 𝒞' ⥤ 𝒞) : Ind g (u ⋙ q) (u.whiskerLeft ε) (u.whiskerLeft t) :=
  h.elim fun ι h => ⟨fun c => ι (u.obj c), fun _ => h.1 _, fun f => h.2 (u.map f)⟩

lemma Ind.map (h : Ind g q ε t) (F : 𝒟 ⥤ 𝒟') [PreservesColimitsOfShape (Discrete G) F] :
    Ind g q (Functor.whiskerRight ε F) (Functor.whiskerRight t F) :=
  h.elim fun ι h => ⟨fun c a => F.map (ι c a), fun c => (h.1 c).map F,
    fun f a => (F.map_comp _ _).symm.trans ((congrArg F.map (h.2 f a)).trans (F.map_comp _ _))⟩

lemma Ind.curry {Y V : 𝒞 × 𝒞' ⥤ 𝒟} {ε : V ⟶ Y} {t : V ⟶ V} (h : Ind g (CategoryTheory.Prod.fst _ _ ⋙ q) ε t) :
    Ind g q (Functor.curry.map ε) (Functor.curry.map t) := by
  obtain ⟨ι, h, n⟩ := h
  refine ⟨fun c a => ⟨fun d => ι (c, d) a, fun d d' f => ?_⟩, fun c => ⟨⟨?_⟩, fun a => NatTrans.ext (funext fun d => (h (c, d)).ιε a),
    fun a => NatTrans.ext (funext fun d => (h (c, d)).ιt a)⟩, fun f a => NatTrans.ext (funext fun d => n ((Prod.sectL _ d).map f) a)⟩
  · have := n ((Prod.sectR c _).map f) a
    rw [show el (CategoryTheory.Prod.fst _ _ ⋙ q) ((Prod.sectR c _).map f) = 1 from groupElement_id q c, one_mul] at this
    exact this.symm
  · exact evaluationJointlyReflectsColimits _ fun d => (isColimitMapCoconeCofanMkEquiv _ _ _).symm (h (c, d)).colim.some

variable (g q Y) [HasColimitsOfShape (Discrete G) 𝒟]

lemma exists_ind : ∃ (V : _) (ε : V ⟶ Y) (t : V ⟶ V), Ind g q ε t ∧ t ≫ ε = ε := by
  have this (c) : ∃ (V : _) (ε : V ⟶ Y.obj c) (t : V ⟶ V) (ι : _), Cop g ε t ι :=
    ⟨∐ fun _ : G => Y.obj c, Sigma.desc fun _ => 𝟙 _, Sigma.desc fun a => Sigma.ι (fun _ : G => Y.obj c) (a * g),
      Sigma.ι fun _ : G => Y.obj c, ⟨coproductIsCoproduct _⟩, fun _ => Sigma.ι_desc _ _, fun _ => Sigma.ι_desc _ _⟩
  choose V ε t ι h using this
  choose m hm using fun c c' (f : c ⟶ c') => (h c).desc fun a => Y.map f ≫ ι c' (el q f * a)
  have h1 (c) := (h c).ιε
  have h2 (c) := (h c).ιt
  refine ⟨{ obj := V, map := m _ _, map_id c := (h c).ext ?_, map_comp _ _ := (h _).ext ?_ }, ⟨ε, fun c _ _ => (h c).ext ?_⟩,
    ⟨t, fun c _ _ => (h c).ext ?_⟩, ⟨ι, h, hm _ _⟩, NatTrans.ext (funext fun c => (h c).ext ?_)⟩ <;>
  simp [hm, h1, h2, reassoc_of% hm, reassoc_of% h1, reassoc_of% h2, mul_assoc]

lemma exists_geo [HasPushouts 𝒟] (Z : (𝒞 ⥤ 𝒟) → Prop) (cone : ∀ X, ∃ (C : _) (c : X ⟶ C), Mono c ∧ Z C) :
    ∃ S : Geo Y, Ind g q S.ε S.t ∧ Z S.C ∧ Z S.C' := by
  obtain ⟨V, ε, t, h, e⟩ := exists_ind g q Y
  obtain ⟨C, c, hc, z⟩ := cone V
  obtain ⟨C', c', hc', z'⟩ := cone (pushout c (t ≫ c))
  obtain ⟨m, lm, rm⟩ := (IsPushout.of_hasPushout c (t ≫ c)).exists_desc (pushout.inl c ε) (pushout.inl c ε)
    (by rw [Category.assoc, pushout.condition, reassoc_of% e])
  exact ⟨⟨.of_hasPushout c ε, .of_hasPushout c (t ≫ c), .of_hasPushout c' m, lm, rm, hc, hc'⟩, h, z, z'⟩
end

variable {R : Type} [CommRing R]

lemma ap {A B C : ModuleCat.{0} R} {f : A ⟶ B} {f' : B ⟶ C} {k} (h : f ≫ f' = k) (x : A) : f' (f x) = k x := by subst h; rfl

lemma pushout_elementwise {A B C E : ModuleCat.{0} R} {f : A ⟶ B} {f' : A ⟶ C} {u : B ⟶ E} {v : C ⟶ E} (s : IsPushout f f' u v) :
    (∀ a, u (f a) = v (f' a)) ∧ (∀ b c, u b = v c → ∃ a, f a = b ∧ f' a = c) ∧ ∀ e, ∃ b c, u b + v c = e := by
  refine ⟨ap s.w, fun b c e => ?_, fun e => ?_⟩
  · have : ∀ x, biprod.desc u v x = 0 → ∃ a, biprod.lift f (-f') a = x := (ShortComplex.moduleCat_exact_iff _).1 s.exact_shortComplex
    obtain ⟨a, ha⟩ := this ((biprod.inl : B ⟶ B ⊞ C) b - (biprod.inr : C ⟶ B ⊞ C) c)
      (by rw [map_sub, ap (biprod.inl_desc _ _), ap (biprod.inr_desc _ _), e, sub_self])
    have h1 := congrArg (biprod.fst : B ⊞ C ⟶ B) ha
    have h2 := congrArg (biprod.snd : B ⊞ C ⟶ C) ha
    rw [map_sub, ap (biprod.lift_fst _ _), ap biprod.inl_fst, ap biprod.inr_fst] at h1
    rw [map_sub, ap (biprod.lift_snd _ _), ap biprod.inl_snd, ap biprod.inr_snd] at h2
    exact ⟨a, by simpa using h1, by simpa using h2⟩
  · obtain ⟨x, rfl⟩ := (ModuleCat.epi_iff_surjective (biprod.desc u v)).1 s.epi_shortComplex_g e
    exact ⟨(biprod.fst : B ⊞ C ⟶ B) x, (biprod.snd : B ⊞ C ⟶ C) x, by rw [biprod.desc_eq]; rfl⟩

variable [Fintype G] (hg : ∀ a : G, ∃ n : ℕ, g ^ n = a)
include hg

lemma Cop.exact {Y V : ModuleCat.{0} R} {ε : V ⟶ Y} {t ι} (h : Cop g ε t ι) {N : Y ⟶ V} (hN : N = ∑ a, ι a) :
    Function.Injective N ∧ (∀ x, t x = x ↔ ∃ y, N y = x) ∧ ∀ w, ε w = 0 → ∃ x, x - t x = w := by
  classical
  obtain ⟨π, hπ, tot⟩ := h.proj
  have h1 : N ≫ π 1 = 𝟙 _ := by simp [hN, Preadditive.sum_comp, hπ]
  have h2 : N ≫ t = N := by
    simp only [hN, Preadditive.sum_comp, h.ιt]; exact Equiv.sum_comp (.mulRight g) ι
  have h3 (a) : t ≫ π (a * g) = π a := h.ext fun b => by simp [reassoc_of% h.ιt, hπ]
  refine ⟨Function.LeftInverse.injective (g := π 1) (ap h1), fun x => ⟨fun e => ⟨π 1 x, ?_⟩, fun ⟨y, e⟩ => e ▸ ap h2 y⟩, fun w e => ?_⟩
  · have this (a) : π 1 x = π a x := by
      obtain ⟨n, rfl⟩ := hg a
      induction n with
      | zero => rw [pow_zero]
      | succ n ih => rw [ih, ← ap (h3 (g ^ n)), e, pow_succ]
    have k : ∑ a, ι a (π a x) = x := by simpa using ConcreteCategory.congr_hom tot x
    refine Eq.trans ?_ ((Finset.sum_congr rfl fun a _ => congrArg (ι a) (this a)).trans k)
    simp [hN]
  · have this (a) : ∃ s : Y ⟶ V, s - s ≫ t = ι a - ι 1 := by
      obtain ⟨n, rfl⟩ := hg a
      induction n with
      | zero => exact ⟨0, by simp⟩
      | succ n ih =>
        obtain ⟨s, hs⟩ := ih
        exact ⟨s - ι (g ^ n), by rw [Preadditive.sub_comp, h.ιt, sub_sub_sub_comm, hs, pow_succ]; abel⟩
    choose s hs using this
    obtain ⟨d, hd⟩ := h.desc s
    have : d - d ≫ t = 𝟙 _ - ε ≫ ι 1 := h.ext fun a => by simp [hd, reassoc_of% hd, hs, reassoc_of% h.ιε]
    exact ⟨d w, by simpa [e] using ConcreteCategory.congr_hom this w⟩

theorem Geo.exact {Y : ModuleCat.{0} R} (S : Geo Y) {ι} (h : Cop g S.ε S.t ι) {N : Y ⟶ S.V} (hN : N = ∑ a, ι a) :
    Function.Injective (fun y => S.c (N y)) ∧ Function.Exact (fun y => S.c (N y)) (fun b => S.c' (S.l b - S.r b)) ∧
      Function.Exact (fun b => S.c' (S.l b - S.r b)) S.u ∧ Function.Surjective S.u := by
  obtain ⟨n1, n2, n3⟩ := h.exact hg hN
  obtain ⟨a1, a2, a3⟩ := pushout_elementwise S.s₁
  obtain ⟨b1, b2, b3⟩ := pushout_elementwise S.s₂
  obtain ⟨c1, c2, c3⟩ := pushout_elementwise S.s₃
  have i := (ModuleCat.mono_iff_injective _).1 S.mono
  have i' := (ModuleCat.mono_iff_injective _).1 S.mono'
  refine ⟨i.comp n1, fun b => ⟨fun e => ?_, ?_⟩, fun z => ⟨fun e => ?_, ?_⟩, fun e => ?_⟩
  · obtain ⟨x, rfl, e⟩ := b2 b b (sub_eq_zero.1 (i' (e.trans (map_zero _).symm)))
    obtain ⟨y, rfl⟩ := (n2 x).1 (i e)
    exact ⟨y, rfl⟩
  · rintro ⟨y, rfl⟩
    simp [b1, (n2 _).2 ⟨y, rfl⟩]
  · obtain ⟨z, rfl, e'⟩ := c2 z 0 (by simpa using e)
    obtain ⟨a, b, rfl⟩ := b3 z
    obtain ⟨w, hw, e⟩ := a2 (a + b) 0 (by simpa [ap S.lm, ap S.rm] using e')
    obtain ⟨x, rfl⟩ := n3 w e
    refine ⟨a - S.c x, congrArg S.c' ?_⟩
    rw [← sub_eq_of_eq_add' hw]
    simp only [map_sub, b1, ConcreteCategory.comp_apply]; abel
  · rintro ⟨b, rfl⟩
    simp [c1, ap S.lm, ap S.rm]
  · obtain ⟨z, e, rfl⟩ := c3 e
    obtain ⟨b, y, rfl⟩ := a3 e
    exact ⟨z + S.c' (S.l (b + S.c (ι 1 y))), by simp [c1, ap S.lm, a1, ap (h.ιε 1)]⟩

end ArtinAllFields.GammaSpaceModel.SphereStraightening
