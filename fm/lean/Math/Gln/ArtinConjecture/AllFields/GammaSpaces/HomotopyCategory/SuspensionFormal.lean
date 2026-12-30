import Mathlib
open CategoryTheory Limits Function
noncomputable section
namespace ArtinAllFields.GammaSpaceModel.HoSusp
set_option backward.isDefEq.respectTransparency false

section
variable {𝒟 ℋ : Type*} [Category* 𝒟] [Category* ℋ] {L : 𝒟 ⥤ ℋ} [L.EssSurj] {S Ω : 𝒟 ⥤ 𝒟} {F : ℋ ⥤ ℋ} (e : L ⋙ F ≅ S ⋙ L)
  (roof : ∀ {X Y} (φ : L.obj X ⟶ L.obj Y), ∃ (Z : _) (f : X ⟶ Z) (s : Y ⟶ Z), IsIso (L.map s) ∧ φ ≫ L.map s = L.map f)
  (adj : ∀ {X Z}, (S.obj X ⟶ Z) → (X ⟶ Ω.obj Z)) (iso : ∀ {X Z} (s : S.obj X ⟶ Z), IsIso (L.map s) → IsIso (L.map (adj s)))
include e roof iso

theorem full (tri : ∀ Z, ∃ c, ∀ X (f : S.obj X ⟶ Z), L.map (S.map (adj f)) ≫ c = L.map f) : F.Full := by
  refine F.full_of_comp_essSurj L fun X Y φ => ?_
  obtain ⟨Z, f, s, hs, w⟩ := roof (e.inv.app X ≫ φ ≫ e.hom.app Y)
  obtain ⟨c, hc⟩ := tri Z
  have := iso s hs
  have k (X) (f : S.obj X ⟶ Z) : F.map (L.map (adj f)) ≫ e.hom.app _ ≫ c = e.hom.app X ≫ L.map f :=
    hc X f ▸ e.hom.naturality_assoc (adj f) c
  refine ⟨L.map (adj f) ≫ inv (L.map (adj s)), (cancel_mono (e.hom.app Y ≫ L.map s)).1 ?_⟩
  conv_lhs => rw [← k, ← F.map_comp_assoc, Category.assoc, IsIso.inv_hom_id, Category.comp_id, k, ← w]
  simp

theorem faithful (left : ∀ {X Y Z} (f : X ⟶ Y) (g : S.obj Y ⟶ Z), adj (S.map f ≫ g) = f ≫ adj g)
    (right : ∀ {X Y Z} (f : S.obj X ⟶ Y) (g : Y ⟶ Z), adj (f ≫ g) = adj f ≫ Ω.map g)
    (brown : ∀ {X Y} (f g : X ⟶ Y), L.map f = L.map g → ∃ (C Z : _) (i j : X ⟶ C) (r : C ⟶ X) (s : Y ⟶ Z) (h : C ⟶ Z),
      i ≫ r = 𝟙 X ∧ j ≫ r = 𝟙 X ∧ IsIso (L.map r) ∧ IsIso (L.map s) ∧ i ≫ h = f ≫ s ∧ j ≫ h = g ≫ s) : F.Faithful := by
  have key {X Y} (f g : X ⟶ Y) (w : (L ⋙ F).map f = (L ⋙ F).map g) : L.map f = L.map g := by
    obtain ⟨C, Z, i, j, r, s, h, ir, jr, hr, hs, ih, jh⟩ := brown (S.map f) (S.map g)
      ((NatIso.naturality_1 e f).symm.trans (w ▸ NatIso.naturality_1 e g))
    have := iso s hs
    have := iso (𝟙 (S.obj X)) inferInstance
    have := iso i (IsIso.of_isIso_fac_right ((L.map_comp _ _).symm.trans (L.congr_map ir)))
    have k (i : S.obj X ⟶ C) (w : i ≫ r = 𝟙 _) : L.map (adj i) ≫ L.map (Ω.map r) = L.map (adj (𝟙 _)) := by rw [← L.map_comp, ← right, w]
    have := IsIso.of_isIso_fac_left (k i ir)
    rw [← cancel_mono (L.map (adj s)), ← L.map_comp, ← L.map_comp, ← left, ← left, ← ih, ← jh, right, right, L.map_comp, L.map_comp,
      (cancel_mono _).1 ((k i ir).trans (k j jr).symm)]
  refine F.faithful_of_comp_essSurj L fun X Y φ ψ w => ?_
  obtain ⟨Z, f, s, hs, a⟩ := roof φ
  obtain ⟨Z', g, t, ht, b⟩ := roof (ψ ≫ L.map s)
  rw [← cancel_mono (L.map s), ← cancel_mono (L.map t), b, a, ← L.map_comp]
  exact key _ _ (by simp [← a, ← b, w])
end

variable {𝒞 : Type*} [Category* 𝒞] {R I : Type} [CommRing R] [SmallCategory I] {h : ℕ → 𝒞 ⥤ ModuleCat.{0} R} {A B B' C C' : I ⥤ 𝒞}

theorem bij {M N : ModuleCat.{0} R} (f : M ⟶ N) [IsIso f] : Bijective f := ConcreteCategory.bijective_of_isIso f

variable (h) in
abbrev Eqv (f : A ⟶ B) : Prop := ∀ i n, IsIso ((h n).map (f.app i))

variable (h) in
def HasNaturalLongExactSequence (f : A ⟶ B) (g : B ⟶ C) : Prop := ∃ δ : ∀ n i, (h (n + 1)).obj (C.obj i) ⟶ (h n).obj (A.obj i),
  (∀ n i j (a : i ⟶ j), (h (n + 1)).map (C.map a) ≫ δ n j = δ n i ≫ (h n).map (A.map a)) ∧
  ∀ n i, Function.Exact (δ n i) ((h n).map (f.app i)) ∧ Function.Exact ((h n).map (f.app i)) ((h n).map (g.app i)) ∧
    Function.Exact ((h (n + 1)).map (g.app i)) (δ n i) ∧ Surjective ((h 0).map (g.app i))

theorem HasNaturalLongExactSequence.middle {f : A ⟶ B} {g : B ⟶ C} (l : HasNaturalLongExactSequence h f g) {r : B ⟶ B'} {j : B' ⟶ B} (w : j ≫ r = 𝟙 _) (hr : Eqv h r) :
    HasNaturalLongExactSequence h (f ≫ r) (j ≫ g) := by
  obtain ⟨δ, nat, ex⟩ := l
  refine ⟨δ, nat, fun n i => ?_⟩
  have b (n) := bij ((h n).map (r.app i))
  have k (n x) : (h n).map (j.app i) ((h n).map (r.app i) x) = x := (b n).1 (by
    rw [← ConcreteCategory.comp_apply, ← Functor.map_comp, ← NatTrans.comp_app, w]; simp)
  obtain ⟨e1, e2, e3, e4⟩ := ex n i
  refine ⟨fun x => ?_, (b n).2.forall.2 fun x => ?_, fun x => ?_, fun x => ?_⟩
  · simpa [map_eq_zero_iff _ (b n).1] using e1 x
  · simpa [k, (b n).1.eq_iff] using e2 x
  · simpa [k, (b _).2.exists] using e3 x
  · simpa [k, (b _).2.exists] using e4 x

theorem HasNaturalLongExactSequence.right {f : A ⟶ B} {g : B ⟶ C} (l : HasNaturalLongExactSequence h f g) {t : C ⟶ C'} (ht : Eqv h t) : HasNaturalLongExactSequence h f (g ≫ t) := by
  obtain ⟨δ, nat, ex⟩ := l
  refine ⟨fun n i => inv ((h _).map (t.app i)) ≫ δ n i, fun n i j a => ?_, fun n i => ?_⟩
  · rw [Category.assoc, IsIso.eq_inv_comp, ← Functor.map_comp_assoc, ← t.naturality, Functor.map_comp_assoc, IsIso.hom_inv_id_assoc, nat]
  have b (n) := bij ((h n).map (t.app i))
  obtain ⟨e1, e2, e3, e4⟩ := ex n i
  refine ⟨fun x => ?_, fun x => ?_, (b _).2.forall.2 fun x => ?_, ?_⟩
  · simpa [(b _).2.exists] using e1 x
  · simpa [map_eq_zero_iff _ (b n).1] using e2 x
  · simpa [(b _).1.eq_iff] using e3 x
  · simpa using (b 0).2.comp e4

theorem inj_of_exact {M N P : ModuleCat.{0} R} {f : M ⟶ N} {g : N ⟶ P} (e : Function.Exact f g) (z : IsZero M) : Injective g :=
  (injective_iff_map_eq_zero _).2 fun x hx => by obtain ⟨y, rfl⟩ := (e x).1 hx; rw [z.eq_of_src f 0]; rfl

theorem HasNaturalLongExactSequence.isIso {f : A ⟶ B} {g : B ⟶ C} (l : HasNaturalLongExactSequence h f g) (i) (z : IsZero ((h 0).obj (A.obj i))) : IsIso ((h 0).map (g.app i)) :=
  l.elim fun _ e => (ConcreteCategory.isIso_iff_bijective _).2 ⟨inj_of_exact (e.2 0 i).2.1 z, (e.2 0 i).2.2.2⟩

def Gen (k : 𝒞 ⥤ ModuleCat.{0} R) {s : 𝒞} (u : k.obj s) : Prop := ∀ Z (M : Submodule R (k.obj Z)), (∀ z, k.map z u ∈ M) → ∀ v, v ∈ M

theorem HasNaturalLongExactSequence.isZero {f : A ⟶ B} {g : B ⟶ C} (l : HasNaturalLongExactSequence h f g) {s} {u : (h 0).obj s} (gen : Gen _ u) (i)
    (onto : ∀ z : s ⟶ _, ∃ y, y ≫ f.app i = z) : IsZero ((h 0).obj (C.obj i)) := by
  obtain ⟨_, -, e⟩ := l
  refine ModuleCat.isZero_iff_subsingleton.2 (subsingleton_of_forall_eq 0 ((e 0 i).2.2.2.forall.2
    (gen _ (LinearMap.ker ((h 0).map (g.app i)).hom) fun z => ?_)))
  obtain ⟨y, rfl⟩ := onto z
  simpa using (e 0 i).2.1.apply_apply_eq_zero ((h 0).map y u)

variable [HasCoproducts.{0} 𝒞] {T : Type}

abbrev freeOn (s : 𝒞) (o : T → I) : I ⥤ 𝒞 where
  obj j := ∐ fun _ : Σ t, o t ⟶ j => s
  map {_ j} a := Sigma.desc fun x => Sigma.ι (fun _ : Σ t, o t ⟶ j => s) ⟨x.1, x.2 ≫ a⟩
  map_id _ := Sigma.hom_ext _ _ fun x => by rw [Sigma.ι_desc, Category.comp_id, Category.comp_id]
  map_comp _ _ := Sigma.hom_ext _ _ fun x => by rw [Sigma.ι_desc, Sigma.ι_desc_assoc, Sigma.ι_desc, Category.assoc]

def freeDesc {s : 𝒞} {o : T → I} (z : ∀ t, s ⟶ A.obj (o t)) : freeOn s o ⟶ A where
  app _ := Sigma.desc fun x => z x.1 ≫ A.map x.2
  naturality _ _ _ := Sigma.hom_ext _ _ fun x => by simp

theorem freeDesc_onto {s : 𝒞} {o : T → I} (z : ∀ t, s ⟶ A.obj (o t)) (t) : ∃ y, y ≫ (freeDesc z).app (o t) = z t :=
  ⟨Sigma.ι (fun _ : Σ t', o t' ⟶ o t => s) ⟨t, 𝟙 _⟩, by simp [freeDesc]⟩

theorem exists_circles [∀ n (J : Type), PreservesColimitsOfShape (Discrete J) (h n)] {s : 𝒞} {o : T → I} {u : (h 0).obj s}
    (span : ∀ v, v ∈ R ∙ u) (hs : ∀ n, IsZero ((h (n + 1)).obj s)) {S : 𝒞 ⥤ 𝒞} (σ : ∀ n, S ⋙ h (n + 1) ≅ h n)
    (σ0 : ∀ X, IsZero ((h 0).obj (S.obj X))) {w : freeOn s o ⟶ B} {g : B ⟶ C} (l : HasNaturalLongExactSequence h w g) (hB : ∀ i, IsZero ((h 0).obj (B.obj i)))
    {Y : I ⥤ 𝒞} (rep : ∀ i v, ∃ z : s ⟶ Y.obj i, (h 0).map z u = v) {f : Y ⋙ S ⟶ C} (hf : Eqv h f) :
    ∃ b : freeOn s o ⋙ S ⟶ C, ∀ C' (c : C ⟶ C'), HasNaturalLongExactSequence h b c → Eqv h (g ≫ c) := by
  obtain ⟨δ, nat, ex⟩ := l
  have ext (n) {J : Type} {M} (a b : (h n).obj (∐ fun _ : J => s) ⟶ M)
      (e : ∀ j, (h n).map (Sigma.ι (fun _ : J => s) j) ≫ a = (h n).map (Sigma.ι (fun _ : J => s) j) ≫ b) : a = b :=
    (isColimitOfPreserves (h n) (colimit.isColimit _)).hom_ext fun j => e j.as
  have zW (n i) : IsZero ((h (n + 1)).obj ((freeOn s o).obj i)) := (IsZero.iff_id_eq_zero _).2 (ext _ _ _ fun _ => (hs n).eq_of_src _ _)
  obtain ⟨d, hd⟩ : ∃ d : Y ⋙ h 0 ⟶ freeOn s o ⋙ h 0, ∀ i, d.app i = (σ 0).inv.app _ ≫ (h 1).map (f.app i) ≫ δ 0 i :=
    ⟨Functor.whiskerLeft Y (σ 0).inv ≫ Functor.whiskerRight f (h 1) ≫ ⟨δ 0, nat 0⟩, fun _ => rfl⟩
  have onto (i) : Surjective (d.app i) := hd i ▸
    (Surjective.comp (g := δ 0 i) (fun x => ((ex 0 i).1 x).1 ((ModuleCat.subsingleton_of_isZero (hB i)).elim _ _))
      (bij ((h 1).map (f.app i))).2).comp (bij ((σ 0).inv.app (Y.obj i))).2
  choose z hz using fun t => (onto (o t)).comp (rep (o t)) ((h 0).map (Sigma.ι (fun _ : Σ t', o t' ⟶ o t => s) ⟨t, 𝟙 _⟩) u)
  have hz (t) : (h 0).map (z t) ≫ d.app (o t) = (h 0).map (Sigma.ι (fun _ : Σ t', o t' ⟶ o t => s) ⟨t, 𝟙 _⟩) :=
    ModuleCat.hom_ext (LinearMap.ext_on (Submodule.eq_top_iff'.2 span) (Set.eqOn_singleton.2 (hz t)))
  have sec (i) : (h 0).map ((freeDesc z).app i) ≫ d.app i = 𝟙 _ := ext _ _ _ fun x => by
    have := d.naturality x.2
    dsimp at this
    rw [← Functor.map_comp_assoc, freeDesc, Sigma.ι_desc, Functor.map_comp_assoc, this, ← Category.assoc, hz, ← Functor.map_comp, Sigma.ι_desc,
      Category.id_comp, Category.comp_id]
  obtain ⟨b, hb⟩ : ∃ b : freeOn s o ⋙ S ⟶ C, ∀ n i, IsIso ((h (n + 1)).map (b.app i) ≫ δ n i) := by
    refine ⟨Functor.whiskerRight (freeDesc z) S ≫ f, ?_⟩
    rintro (_ | n) i
    · have := sec i
      rw [hd, (σ 0).inv.naturality_assoc] at this
      rw [NatTrans.comp_app, Functor.map_comp_assoc]
      exact IsIso.of_isIso_fac_left this
    · exact ((zW n i).of_iso ((σ _).app _)).isIso (zW n i) _
  replace hb (n i) : Bijective (δ n i ∘ (h (n + 1)).map (b.app i)) := bij ((h (n + 1)).map (b.app i) ≫ δ n i)
  refine ⟨b, fun C' c ⟨δ', _, ex'⟩ i n => ?_⟩
  have inj : ∀ n, Injective ((h n).map (b.app i))
    | 0 => fun _ _ _ => (ModuleCat.subsingleton_of_isZero (σ0 _)).elim _ _
    | n + 1 => (hb n i).1.of_comp
  rw [NatTrans.comp_app, Functor.map_comp, ConcreteCategory.isIso_iff_bijective]
  obtain _ | n := n
  · exact ⟨fun _ _ _ => (ModuleCat.subsingleton_of_isZero (hB i)).elim _ _, (ex' 0 i).2.2.2.comp (ex 0 i).2.2.2⟩
  have e1 := (ex n i).2.2.1
  have e2 := (ex' (n + 1) i).2.1
  refine ⟨(injective_iff_map_eq_zero _).2 fun x hx => ?_, fun x => ?_⟩
  · obtain ⟨y, hy⟩ := (e2 ((h _).map (g.app i) x)).1 hx
    obtain rfl : y = 0 := (hb n i).1 (by simp only [Function.comp_apply, hy, e1.apply_apply_eq_zero, map_zero])
    exact inj_of_exact (ex _ i).2.1 (zW n i) (by rw [← hy, map_zero, map_zero])
  · obtain ⟨m, rfl⟩ := ((ex' n i).2.2.1 x).1 (inj n (by rw [(ex' n i).1.apply_apply_eq_zero, map_zero]))
    obtain ⟨y, hy⟩ := (hb n i).2 (δ n i m)
    obtain ⟨x, hx⟩ := (e1 (m - (h _).map (b.app i) y)).1 (by rw [map_sub, ← hy]; exact sub_self _)
    exact ⟨x, by rw [ConcreteCategory.comp_apply, hx, map_sub, e2.apply_apply_eq_zero, sub_zero]⟩

open MonoidalCategory CartesianMonoidalCategory in
theorem exists_rep [CartesianMonoidalCategory 𝒞] {k : 𝒞 ⥤ ModuleCat.{0} R} [PreservesColimitsOfShape (Discrete WalkingPair) k] {s G : 𝒞}
    {u : k.obj s} (gen : Gen k u) (nat : Surjective (Nat.cast : ℕ → R)) (z : IsZero (k.obj (𝟙_ _))) (e : 𝟙_ _ ⟶ G) (μ : G ⊗ G ⟶ G)
    (l : lift (𝟙 G) (toUnit G ≫ e) ≫ μ = 𝟙 _) (r : lift (toUnit G ≫ e) (𝟙 G) ≫ μ = 𝟙 _)
    (iso : IsIso (k.map (coprod.desc (lift (𝟙 G) (toUnit G ≫ e)) (lift (toUnit G ≫ e) (𝟙 G))))) (v) : ∃ x : s ⟶ G, k.map x u = v := by
  have e0 := z.eq_of_src (k.map e) 0
  have add : k.map μ = k.map (fst _ _) + k.map (snd _ _) := by
    refine (@cancel_epi _ _ _ _ _ _ (@IsIso.epi_of_iso _ _ _ _ _ iso) _ _).1
      (BinaryCofan.IsColimit.hom_ext (isColimitOfHasBinaryCoproductOfPreservesColimit k G G) ?_ ?_)
    all_goals
      simp only [BinaryCofan.mk_inl, BinaryCofan.mk_inr, Preadditive.comp_add, ← k.map_comp, coprod.inl_desc_assoc, coprod.inr_desc_assoc, l, r]
      simp [e0]
  let M : AddSubmonoid (k.obj G) :=
    { carrier := {v | ∃ x : s ⟶ G, k.map x u = v}
      zero_mem' := ⟨toUnit _ ≫ e, by simp [e0]⟩
      add_mem' := by
        rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩
        exact ⟨lift x y ≫ μ, by rw [k.map_comp, add, Preadditive.comp_add, ← k.map_comp, ← k.map_comp, lift_fst, lift_snd]; rfl⟩ }
  exact gen G ⟨M, nat.forall.2 fun n x hx => (Nat.cast_smul_eq_nsmul R n x).symm ▸ M.nsmul_mem hx n⟩ (fun x => ⟨x, rfl⟩) v

omit [HasCoproducts.{0} 𝒞] in
theorem Gen.span {k : 𝒞 ⥤ ModuleCat.{0} R} {s t : 𝒞} {u : k.obj s} (gen : Gen k u) (z : IsZero (k.obj t)) (a : s ⟶ t) (b : t ⟶ s)
    (two : ∀ x : s ⟶ s, x = a ≫ b ∨ x = 𝟙 _) : ∀ v, v ∈ R ∙ u :=
  gen _ _ fun x => by rcases two x with rfl | rfl <;> simp [z.eq_of_src (k.map b) 0]

def Div (p : ℕ) (M : ModuleCat.{0} R) : Prop := Bijective fun x : M => p • x

theorem Div.of_iso {p : ℕ} {M N : ModuleCat.{0} R} (d : Div p M) {f : M ⟶ N} (_ : IsIso f) : Div p N :=
  (Bijective.of_comp_iff _ (bij f)).1 (by simpa [comp_def] using (bij f).comp d)

end ArtinAllFields.GammaSpaceModel.HoSusp
