import Mathlib
set_option autoImplicit false
set_option maxSynthPendingDepth 3

open CategoryTheory Limits

namespace ArtinAllFieldsProofs.BrownLocalizationEquality

universe v u

variable {C : Type u} [Category.{v} C] (W : MorphismProperty C)

def IsTrivialCofibration {X Y : C} (f : X ⟶ Y) : Prop := Mono f ∧ W f

structure CylinderObject (X : C) where
  obj : C
  i : X ⟶ obj
  j : X ⟶ obj
  r : obj ⟶ X
  hi : i ≫ r = 𝟙 X
  hj : j ≫ r = 𝟙 X
  hr : W r

def Rel : HomRel C := fun X Y f g =>
  ∃ (Z : C) (s : Y ⟶ Z) (c : CylinderObject W X) (h : c.obj ⟶ Z), IsTrivialCofibration W s ∧ c.i ≫ h = f ≫ s ∧ c.j ≫ h = g ≫ s

variable [HasPushouts C] [HasBinaryCoproducts C] [Adhesive C] [MonoCoprod C]
  [W.HasTwoOutOfThreeProperty] [W.ContainsIdentities]

structure Hyp : Prop where
  pushout : ∀ {A B X E : C} {f : A ⟶ B} {g : A ⟶ X} {u : B ⟶ E} {v : X ⟶ E},
    IsPushout f g u v → Mono f → W f → W v
  factor : ∀ {X Y : C} (f : X ⟶ Y), ∃ (Z : C) (i : X ⟶ Z) (j : Y ⟶ Z) (r : Z ⟶ Y),
    Mono (coprod.desc i j) ∧ i ≫ r = f ∧ j ≫ r = 𝟙 Y ∧ W r

variable {W}

lemma IsTrivialCofibration.comp {X Y Z : C} {f : X ⟶ Y} {g : Y ⟶ Z} (hf : IsTrivialCofibration W f) (hg : IsTrivialCofibration W g) : IsTrivialCofibration W (f ≫ g) := by
  have := hf.1; have := hg.1
  exact ⟨inferInstance, W.comp_mem _ _ hf.2 hg.2⟩

lemma IsTrivialCofibration.id (X : C) : IsTrivialCofibration W (𝟙 X) := ⟨inferInstance, W.id_mem X⟩

lemma IsTrivialCofibration.pushout (H : Hyp W) {A B X E : C} {f : A ⟶ B} {g : A ⟶ X} {u : B ⟶ E} {v : X ⟶ E}
    (sq : IsPushout f g u v) (hf : IsTrivialCofibration W f) : IsTrivialCofibration W v := by
  have := hf.1
  exact ⟨Adhesive.mono_of_isPushout_of_mono_left sq, H.pushout sq hf.1 hf.2⟩

lemma IsTrivialCofibration.of_retract {X Y : C} {i : X ⟶ Y} {r : Y ⟶ X} (h : i ≫ r = 𝟙 X) (hr : W r) : IsTrivialCofibration W i := by
  refine ⟨mono_of_mono_fac h, W.of_postcomp i r hr ?_⟩
  rw [h]; exact W.id_mem X

omit [HasPushouts C] [Adhesive C] in
lemma mono_of_desc {A B Z : C} {i : A ⟶ Z} {j : B ⟶ Z} (h : Mono (coprod.desc i j)) : Mono i := by
  rw [← coprod.inl_desc i j]; infer_instance

lemma exists_good (H : Hyp W) (X : C) : ∃ c : CylinderObject W X, Mono (coprod.desc c.i c.j) := by
  obtain ⟨Z, i, j, r, hm, hi, hj, hr⟩ := H.factor (coprod.desc (𝟙 X) (𝟙 X))
  have : Mono i := mono_of_desc hm
  refine ⟨⟨Z, coprod.inl ≫ i, coprod.inr ≫ i, r, ?_, ?_, hr⟩, ?_⟩
  · rw [Category.assoc, hi, coprod.inl_desc]
  · rw [Category.assoc, hi, coprod.inr_desc]
  · have e : coprod.desc (coprod.inl ≫ i) (coprod.inr ≫ i) = i := by
      apply coprod.hom_ext
      · rw [coprod.inl_desc]
      · rw [coprod.inr_desc]
    dsimp only
    rw [e]; infer_instance

lemma transport (H : Hyp W) {X Z : C} (c c' : CylinderObject W X) (hc' : Mono (coprod.desc c'.i c'.j))
    (h : c.obj ⟶ Z) : ∃ (Z' : C) (t : Z ⟶ Z') (h' : c'.obj ⟶ Z'), IsTrivialCofibration W t ∧
      c'.i ≫ h' = c.i ≫ h ≫ t ∧ c'.j ≫ h' = c.j ≫ h ≫ t := by
  have sq := IsPushout.of_hasPushout (coprod.desc c.i c.j) (coprod.desc c'.i c'.j)
  have ha : Mono (pushout.inl (coprod.desc c.i c.j) (coprod.desc c'.i c'.j)) :=
    Adhesive.mono_of_isPushout_of_mono_left sq.flip
  have hq : coprod.desc c.i c.j ≫ c.r = coprod.desc c'.i c'.j ≫ c'.r := by
    apply coprod.hom_ext
    · rw [coprod.inl_desc_assoc, coprod.inl_desc_assoc, c.hi, c'.hi]
    · rw [coprod.inr_desc_assoc, coprod.inr_desc_assoc, c.hj, c'.hj]
  obtain ⟨C'', i'', _j'', r'', hm, hi'', _, hr''⟩ := H.factor (pushout.desc c.r c'.r hq)
  have : Mono i'' := mono_of_desc hm
  have he : IsTrivialCofibration W (pushout.inl (coprod.desc c.i c.j) (coprod.desc c'.i c'.j) ≫ i'') := by
    refine ⟨inferInstance, W.of_postcomp _ r'' hr'' ?_⟩
    rw [Category.assoc, hi'', pushout.inl_desc]; exact c.hr
  have sq2 := IsPushout.of_hasPushout (pushout.inl (coprod.desc c.i c.j) (coprod.desc c'.i c'.j) ≫ i'') h
  have e0 := pushout.condition (f := coprod.desc c.i c.j) (g := coprod.desc c'.i c'.j)
  have e1 : c'.i ≫ pushout.inr (coprod.desc c.i c.j) (coprod.desc c'.i c'.j) =
      c.i ≫ pushout.inl (coprod.desc c.i c.j) (coprod.desc c'.i c'.j) := by
    have := coprod.inl ≫= e0
    rw [coprod.inl_desc_assoc, coprod.inl_desc_assoc] at this; exact this.symm
  have e2 : c'.j ≫ pushout.inr (coprod.desc c.i c.j) (coprod.desc c'.i c'.j) =
      c.j ≫ pushout.inl (coprod.desc c.i c.j) (coprod.desc c'.i c'.j) := by
    have := coprod.inr ≫= e0
    rw [coprod.inr_desc_assoc, coprod.inr_desc_assoc] at this; exact this.symm
  have hc := pushout.condition (f := pushout.inl (coprod.desc c.i c.j) (coprod.desc c'.i c'.j) ≫ i'') (g := h)
  refine ⟨_, pushout.inr _ _, pushout.inr (coprod.desc c.i c.j) (coprod.desc c'.i c'.j) ≫ i'' ≫ pushout.inl _ _,
    IsTrivialCofibration.pushout H sq2 he, ?_, ?_⟩
  · rw [reassoc_of% e1, ← hc, Category.assoc]
  · rw [reassoc_of% e2, ← hc, Category.assoc]

lemma Rel.refl {X Y : C} (f : X ⟶ Y) : Rel W f f :=
  ⟨Y, 𝟙 Y, ⟨X, 𝟙 X, 𝟙 X, 𝟙 X, Category.id_comp _, Category.id_comp _, W.id_mem X⟩, f, IsTrivialCofibration.id Y,
    by simp, by simp⟩

lemma Rel.rel_of_eq_of_eq {X Y : C} {f g f' g' : X ⟶ Y} (hf : f = f') (hg : g = g') (h : Rel W f g) :
    Rel W f' g' := by
  subst hf hg; exact h

lemma Rel.symm {X Y : C} {f g : X ⟶ Y} : Rel W f g → Rel W g f := by
  rintro ⟨Z, s, c, h, hs, h1, h2⟩
  exact ⟨Z, s, ⟨c.obj, c.j, c.i, c.r, c.hj, c.hi, c.hr⟩, h, hs, h2, h1⟩

lemma Rel.comp_right (H : Hyp W) {X Y Y' : C} {f g : X ⟶ Y} (v : Y ⟶ Y') :
    Rel W f g → Rel W (f ≫ v) (g ≫ v) := by
  rintro ⟨Z, s, c, h, hs, h1, h2⟩
  have sq := IsPushout.of_hasPushout s v
  refine ⟨pushout s v, pushout.inr s v, c, h ≫ pushout.inl s v, IsTrivialCofibration.pushout H sq hs, ?_, ?_⟩
  · rw [reassoc_of% h1, pushout.condition, Category.assoc]
  · rw [reassoc_of% h2, pushout.condition, Category.assoc]

lemma Rel.trans (H : Hyp W) {X Y : C} {f g k : X ⟶ Y} : Rel W f g → Rel W g k → Rel W f k := by
  rintro ⟨Z₁, s₁, c₁, h₁, hs₁, h11, h12⟩ ⟨Z₂, s₂, c₂, h₂, hs₂, h21, h22⟩
  have sqZ := IsPushout.of_hasPushout s₁ s₂
  have ht₂ : IsTrivialCofibration W (pushout.inr s₁ s₂) := IsTrivialCofibration.pushout H sqZ hs₁
  have hi₂ : IsTrivialCofibration W c₂.i := IsTrivialCofibration.of_retract c₂.hi c₂.hr
  have sqC := IsPushout.of_hasPushout c₂.i c₁.j
  have hu₁ : IsTrivialCofibration W (pushout.inr c₂.i c₁.j) := IsTrivialCofibration.pushout H sqC hi₂
  have hr : c₂.i ≫ c₂.r = c₁.j ≫ c₁.r := by rw [c₂.hi, c₁.hj]
  have hrW : W (pushout.desc c₂.r c₁.r hr) :=
    W.of_precomp (pushout.inr c₂.i c₁.j) _ hu₁.2 (by rw [pushout.inr_desc]; exact c₁.hr)
  have hh : c₂.i ≫ h₂ ≫ pushout.inr s₁ s₂ = c₁.j ≫ h₁ ≫ pushout.inl s₁ s₂ := by
    rw [reassoc_of% h21, reassoc_of% h12, pushout.condition]
  refine ⟨pushout s₁ s₂, s₂ ≫ pushout.inr s₁ s₂,
    ⟨pushout c₂.i c₁.j, c₁.i ≫ pushout.inr c₂.i c₁.j, c₂.j ≫ pushout.inl c₂.i c₁.j,
      pushout.desc c₂.r c₁.r hr, ?_, ?_, hrW⟩,
    pushout.desc (h₂ ≫ pushout.inr s₁ s₂) (h₁ ≫ pushout.inl s₁ s₂) hh, IsTrivialCofibration.comp hs₂ ht₂, ?_, ?_⟩
  · rw [Category.assoc, pushout.inr_desc, c₁.hi]
  · rw [Category.assoc, pushout.inl_desc, c₂.hj]
  · rw [Category.assoc, pushout.inr_desc, reassoc_of% h11, pushout.condition]
  · rw [Category.assoc, pushout.inl_desc, reassoc_of% h22]

lemma Rel.comp_left (H : Hyp W) {X₀ X Y : C} (u : X₀ ⟶ X) {f g : X ⟶ Y} :
    Rel W f g → Rel W (u ≫ f) (u ≫ g) := by
  rintro ⟨Z, s, c, h, hs, h1, h2⟩
  obtain ⟨c₀, hc₀⟩ := exists_good H X₀
  have sq := IsPushout.of_hasPushout (coprod.map u u) (coprod.desc c₀.i c₀.j)
  have hα : Mono (pushout.inl (coprod.map u u) (coprod.desc c₀.i c₀.j)) :=
    Adhesive.mono_of_isPushout_of_mono_left sq.flip
  have hq : coprod.map u u ≫ coprod.desc (𝟙 X) (𝟙 X) = coprod.desc c₀.i c₀.j ≫ (c₀.r ≫ u) := by
    apply coprod.hom_ext <;> simp [reassoc_of% c₀.hi, reassoc_of% c₀.hj]
  obtain ⟨Ct, iP, _jP, rt, hm, hiP, _, hrt⟩ :=
    H.factor (pushout.desc (coprod.desc (𝟙 X) (𝟙 X)) (c₀.r ≫ u) hq)
  have : Mono iP := mono_of_desc hm
  let ct : CylinderObject W X := ⟨Ct, coprod.inl ≫ pushout.inl (coprod.map u u) (coprod.desc c₀.i c₀.j) ≫ iP,
    coprod.inr ≫ pushout.inl (coprod.map u u) (coprod.desc c₀.i c₀.j) ≫ iP, rt,
    by rw [Category.assoc, Category.assoc, hiP, pushout.inl_desc, coprod.inl_desc],
    by rw [Category.assoc, Category.assoc, hiP, pushout.inl_desc, coprod.inr_desc], hrt⟩
  have hct : Mono (coprod.desc ct.i ct.j) := by
    have e : coprod.desc ct.i ct.j = pushout.inl (coprod.map u u) (coprod.desc c₀.i c₀.j) ≫ iP := by
      apply coprod.hom_ext
      · rw [coprod.inl_desc]
      · rw [coprod.inr_desc]
    rw [e]; infer_instance
  obtain ⟨Z', t, h', ht, e1, e2⟩ := transport H c ct hct h
  have k0 := pushout.condition (f := coprod.map u u) (g := coprod.desc c₀.i c₀.j)
  have k1 : c₀.i ≫ pushout.inr (coprod.map u u) (coprod.desc c₀.i c₀.j) =
      u ≫ coprod.inl ≫ pushout.inl (coprod.map u u) (coprod.desc c₀.i c₀.j) := by
    have := coprod.inl ≫= k0
    rw [coprod.inl_map_assoc, coprod.inl_desc_assoc] at this; exact this.symm
  have k2 : c₀.j ≫ pushout.inr (coprod.map u u) (coprod.desc c₀.i c₀.j) =
      u ≫ coprod.inr ≫ pushout.inl (coprod.map u u) (coprod.desc c₀.i c₀.j) := by
    have := coprod.inr ≫= k0
    rw [coprod.inr_map_assoc, coprod.inr_desc_assoc] at this; exact this.symm
  have e1' : coprod.inl ≫ pushout.inl (coprod.map u u) (coprod.desc c₀.i c₀.j) ≫ iP ≫ h' =
      c.i ≫ h ≫ t := by simpa only [ct, Category.assoc] using e1
  have e2' : coprod.inr ≫ pushout.inl (coprod.map u u) (coprod.desc c₀.i c₀.j) ≫ iP ≫ h' =
      c.j ≫ h ≫ t := by simpa only [ct, Category.assoc] using e2
  refine ⟨Z', s ≫ t, c₀, pushout.inr (coprod.map u u) (coprod.desc c₀.i c₀.j) ≫ iP ≫ h',
    IsTrivialCofibration.comp hs ht, ?_, ?_⟩
  · rw [reassoc_of% k1, e1', reassoc_of% h1, Category.assoc]
  · rw [reassoc_of% k2, e2', reassoc_of% h2, Category.assoc]

omit [HasPushouts C] [Adhesive C] [MonoCoprod C] [W.HasTwoOutOfThreeProperty] [W.ContainsIdentities] in
lemma isPushout_map_left {X M : C} (j : X ⟶ M) (B : C) :
    IsPushout j (coprod.inl : X ⟶ X ⨿ B) (coprod.inl : M ⟶ M ⨿ B) (coprod.map j (𝟙 B)) where
  w := (coprod.inl_map j (𝟙 B)).symm
  isColimit' := ⟨PushoutCocone.IsColimit.mk _
    (fun s => coprod.desc s.inl (coprod.inr ≫ s.inr))
    (fun s => coprod.inl_desc _ _)
    (fun s => by
      apply coprod.hom_ext
      · rw [coprod.inl_map_assoc, coprod.inl_desc]; exact s.condition
      · rw [coprod.inr_map_assoc, Category.id_comp, coprod.inr_desc])
    (fun s m h1 h2 => by
      apply coprod.hom_ext
      · rw [coprod.inl_desc]; exact h1
      · rw [coprod.inr_desc, ← h2, coprod.inr_map_assoc, Category.id_comp])⟩

omit [HasPushouts C] [Adhesive C] [MonoCoprod C] [W.HasTwoOutOfThreeProperty] [W.ContainsIdentities] in
lemma isPushout_map_right {X M : C} (A : C) (j : X ⟶ M) :
    IsPushout j (coprod.inr : X ⟶ A ⨿ X) (coprod.inr : M ⟶ A ⨿ M) (coprod.map (𝟙 A) j) where
  w := (coprod.inr_map (𝟙 A) j).symm
  isColimit' := ⟨PushoutCocone.IsColimit.mk _
    (fun s => coprod.desc (coprod.inl ≫ s.inr) s.inl)
    (fun s => coprod.inr_desc _ _)
    (fun s => by
      apply coprod.hom_ext
      · rw [coprod.inl_map_assoc, Category.id_comp, coprod.inl_desc]
      · rw [coprod.inr_map_assoc, coprod.inr_desc]; exact s.condition)
    (fun s m h1 h2 => by
      apply coprod.hom_ext
      · rw [coprod.inl_desc, ← h2, coprod.inl_map_assoc, Category.id_comp]
      · rw [coprod.inr_desc]; exact h1)⟩

lemma Rel.rel_of_trivialCofibration_comp (H : Hyp W) {X M Y : C} {j : X ⟶ M} (hj : IsTrivialCofibration W j) {a b : M ⟶ Y}
    (hr : Rel W (j ≫ a) (j ≫ b)) : Rel W a b := by
  obtain ⟨Z, s, c, h, hs, h1, h2⟩ := hr
  obtain ⟨c', hc'⟩ := exists_good H X
  obtain ⟨Z', t, h', ht, e1, e2⟩ := transport H c c' hc' h
  have f1 : c'.i ≫ h' = j ≫ a ≫ s ≫ t := by rw [e1, reassoc_of% h1]
  have f2 : c'.j ≫ h' = j ≫ b ≫ s ≫ t := by rw [e2, reassoc_of% h2]
  have hjj : IsTrivialCofibration W (coprod.map j j) := by
    have e : coprod.map j j = coprod.map j (𝟙 X) ≫ coprod.map (𝟙 M) j := by
      rw [coprod.map_map]; simp
    rw [e]
    exact IsTrivialCofibration.comp (IsTrivialCofibration.pushout H (isPushout_map_left j X) hj) (IsTrivialCofibration.pushout H (isPushout_map_right M j) hj)
  have sq := IsPushout.of_hasPushout (coprod.map j j) (coprod.desc c'.i c'.j)
  have hβ : IsTrivialCofibration W (pushout.inr (coprod.map j j) (coprod.desc c'.i c'.j)) := IsTrivialCofibration.pushout H sq hjj
  have hq : coprod.map j j ≫ coprod.desc (𝟙 M) (𝟙 M) = coprod.desc c'.i c'.j ≫ (c'.r ≫ j) := by
    apply coprod.hom_ext <;> simp [reassoc_of% c'.hi, reassoc_of% c'.hj]
  have hφ : coprod.map j j ≫ coprod.desc (a ≫ s ≫ t) (b ≫ s ≫ t) = coprod.desc c'.i c'.j ≫ h' := by
    apply coprod.hom_ext <;> simp [f1, f2]
  obtain ⟨Cr, iP, _jP, rP, hm, hiP, _, hrP⟩ :=
    H.factor (pushout.desc (coprod.desc (𝟙 M) (𝟙 M)) (c'.r ≫ j) hq)
  have hmP : Mono iP := mono_of_desc hm
  have hqW : W (pushout.desc (coprod.desc (𝟙 M) (𝟙 M)) (c'.r ≫ j) hq) :=
    W.of_precomp _ _ hβ.2 (by rw [pushout.inr_desc]; exact W.comp_mem _ _ c'.hr hj.2)
  have hiPW : IsTrivialCofibration W iP := ⟨hmP, W.of_postcomp _ _ hrP (by rw [hiP]; exact hqW)⟩
  have sq2 := IsPushout.of_hasPushout iP
    (pushout.desc (coprod.desc (a ≫ s ≫ t) (b ≫ s ≫ t)) h' hφ)
  refine ⟨_, (s ≫ t) ≫ pushout.inr _ _,
    ⟨Cr, coprod.inl ≫ pushout.inl (coprod.map j j) (coprod.desc c'.i c'.j) ≫ iP,
      coprod.inr ≫ pushout.inl (coprod.map j j) (coprod.desc c'.i c'.j) ≫ iP, rP, ?_, ?_, hrP⟩,
    pushout.inl _ _, IsTrivialCofibration.comp (IsTrivialCofibration.comp hs ht) (IsTrivialCofibration.pushout H sq2 hiPW), ?_, ?_⟩
  · rw [Category.assoc, Category.assoc, hiP, pushout.inl_desc, coprod.inl_desc]
  · rw [Category.assoc, Category.assoc, hiP, pushout.inl_desc, coprod.inr_desc]
  · simp only [Category.assoc, pushout.condition]
    rw [pushout.inl_desc_assoc, coprod.inl_desc_assoc]; simp only [Category.assoc]
  · simp only [Category.assoc, pushout.condition]
    rw [pushout.inl_desc_assoc, coprod.inr_desc_assoc]; simp only [Category.assoc]

lemma congruence (H : Hyp W) : Congruence (Rel W) := by
  have : HomRel.IsStableUnderPrecomp (Rel W) := ⟨by intro _ _ _ f _ _ h; exact Rel.comp_left H f h⟩
  have : HomRel.IsStableUnderPostcomp (Rel W) := ⟨by intro _ _ _ _ _ g h; exact Rel.comp_right H g h⟩
  exact ⟨fun {_ _} => ⟨Rel.refl, Rel.symm, Rel.trans H⟩⟩

lemma Rel.retract (H : Hyp W) {M Y : C} {j : Y ⟶ M} {r : M ⟶ Y} (hjr : j ≫ r = 𝟙 Y) (hr : W r) :
    Rel W (r ≫ j) (𝟙 M) :=
  Rel.rel_of_trivialCofibration_comp H (IsTrivialCofibration.of_retract hjr hr) (Rel.rel_of_eq_of_eq (f := j) (g := j) (by simp [reassoc_of% hjr]) (by simp) (Rel.refl j))

lemma Rel.rel_of_comp_weakEquiv (H : Hyp W) {X Y Y' : C} {f g : X ⟶ Y} {u : Y ⟶ Y'} (hu : W u)
    (h : Rel W (f ≫ u) (g ≫ u)) : Rel W f g := by
  obtain ⟨M, i', j', r', hm, hi', hj', hr'⟩ := H.factor u
  have hmi : Mono i' := mono_of_desc hm
  have hti : IsTrivialCofibration W i' := ⟨hmi, W.of_postcomp _ _ hr' (by rw [hi']; exact hu)⟩
  have k := Rel.retract H hj' hr'
  have a1 : Rel W (f ≫ i') (f ≫ u ≫ j') :=
    Rel.rel_of_eq_of_eq (by simp) (by rw [← hi']; simp) (Rel.comp_left H (f ≫ i') (Rel.symm k))
  have a3 : Rel W (g ≫ u ≫ j') (g ≫ i') :=
    Rel.rel_of_eq_of_eq (by rw [← hi']; simp) (by simp) (Rel.comp_left H (g ≫ i') k)
  have a2 : Rel W (f ≫ u ≫ j') (g ≫ u ≫ j') :=
    Rel.rel_of_eq_of_eq (by simp) (by simp) (Rel.comp_right H j' h)
  obtain ⟨Z, s, c, hh, hs, h1, h2⟩ := Rel.trans H (Rel.trans H a1 a2) a3
  exact ⟨Z, i' ≫ s, c, hh, IsTrivialCofibration.comp hti hs, by rw [h1, Category.assoc], by rw [h2, Category.assoc]⟩

variable (W) in
def QuotientWeakEquivalences : MorphismProperty (Quotient (Rel W)) := fun X Y φ =>
  ∃ f : X.as ⟶ Y.as, W f ∧ (Quotient.functor (Rel W)).map f = φ

omit [HasPushouts C] [HasBinaryCoproducts C] [Adhesive C] [MonoCoprod C] in
instance quotientWeakEquiv_isMultiplicative : (QuotientWeakEquivalences W).IsMultiplicative where
  id_mem X := ⟨𝟙 _, W.id_mem _, (Quotient.functor _).map_id _⟩
  comp_mem := by
    rintro _ _ _ _ _ ⟨f, hf, rfl⟩ ⟨g, hg, rfl⟩
    exact ⟨f ≫ g, W.comp_mem _ _ hf hg, (Quotient.functor _).map_comp _ _⟩

omit [HasPushouts C] [HasBinaryCoproducts C] [Adhesive C] [MonoCoprod C]
  [W.HasTwoOutOfThreeProperty] [W.ContainsIdentities] in
lemma exists_rep {X Y : Quotient (Rel W)} (φ : X ⟶ Y) :
    ∃ f : X.as ⟶ Y.as, (Quotient.functor (Rel W)).map f = φ :=
  Quot.exists_rep φ

lemma lcf (H : Hyp W) : (QuotientWeakEquivalences W).HasLeftCalculusOfFractions := by
  have := congruence H
  refine ⟨?_, ?_⟩
  · intro X Y φ
    obtain ⟨s₀, hs₀, hs⟩ := φ.hs
    obtain ⟨f₀, hf⟩ := exists_rep φ.f
    rw [← hs, ← hf]
    obtain ⟨M, i', j', r', hm, hi', hj', hr'⟩ := H.factor s₀
    have hmi : Mono i' := mono_of_desc hm
    have hti : IsTrivialCofibration W i' := ⟨hmi, W.of_postcomp _ _ hr' (by rw [hi']; exact hs₀)⟩
    have sq := IsPushout.of_hasPushout i' f₀
    have ht := IsTrivialCofibration.pushout H sq hti
    refine ⟨MorphismProperty.LeftFraction.mk (W := QuotientWeakEquivalences W) (Y' := (⟨pushout i' f₀⟩ : Quotient (Rel W)))
      ((Quotient.functor (Rel W)).map (j' ≫ pushout.inl i' f₀))
      ((Quotient.functor (Rel W)).map (pushout.inr i' f₀)) ⟨_, ht.2, rfl⟩, ?_⟩
    dsimp only
    rw [← Functor.map_comp, ← Functor.map_comp, Quotient.functor_map_eq_iff]
    have k := Rel.retract H hj' hr'
    refine Rel.rel_of_eq_of_eq ?_ ?_ (Rel.symm (Rel.comp_right H (pushout.inl i' f₀) (Rel.comp_left H i' k)))
    · rw [Category.comp_id, pushout.condition]
    · rw [← hi']; simp only [Category.assoc]
  · rintro X' X Y φ₁ φ₂ s ⟨s₀, hs₀, rfl⟩ e
    obtain ⟨f₁, rfl⟩ := exists_rep φ₁
    obtain ⟨f₂, rfl⟩ := exists_rep φ₂
    rw [← Functor.map_comp, ← Functor.map_comp, Quotient.functor_map_eq_iff] at e
    obtain ⟨M, i', j', r', hm, hi', hj', hr'⟩ := H.factor s₀
    have hmi : Mono i' := mono_of_desc hm
    have hti : IsTrivialCofibration W i' := ⟨hmi, W.of_postcomp _ _ hr' (by rw [hi']; exact hs₀)⟩
    have e' : Rel W (i' ≫ r' ≫ f₁) (i' ≫ r' ≫ f₂) := by
      rw [reassoc_of% hi', reassoc_of% hi']; exact e
    have e3 := Rel.comp_left H j' (Rel.rel_of_trivialCofibration_comp H hti e')
    rw [reassoc_of% hj', reassoc_of% hj'] at e3
    refine ⟨Y, 𝟙 _, (QuotientWeakEquivalences W).id_mem _, ?_⟩
    rw [Category.comp_id, Category.comp_id, Quotient.functor_map_eq_iff]
    simpa using e3

theorem brown (H : Hyp W) {X Y : C} (f g : X ⟶ Y) : W.Q.map f = W.Q.map g ↔
    ∃ (C' Z : C) (i j : X ⟶ C') (r : C' ⟶ X) (s : Y ⟶ Z) (h : C' ⟶ Z), Mono (coprod.desc i j) ∧
      i ≫ r = 𝟙 X ∧ j ≫ r = 𝟙 X ∧ W r ∧ W s ∧ Mono s ∧ i ≫ h = f ≫ s ∧ j ≫ h = g ≫ s := by
  constructor
  · intro e
    have := congruence H
    have := lcf H
    have hG : W.IsInvertedBy (Quotient.functor (Rel W) ⋙ (QuotientWeakEquivalences W).Q) := fun X Y w hw =>
      MorphismProperty.Q_inverts (QuotientWeakEquivalences W) _ ⟨w, hw, rfl⟩
    have e2 : (Quotient.functor (Rel W) ⋙ (QuotientWeakEquivalences W).Q).map f = (Quotient.functor (Rel W) ⋙ (QuotientWeakEquivalences W).Q).map g := by
      have h1 := Functor.congr_hom (Localization.Construction.fac _ hG) f
      have h2 := Functor.congr_hom (Localization.Construction.fac _ hG) g
      rw [Functor.comp_map, e] at h1
      rw [Functor.comp_map, h1, cancel_epi, cancel_mono] at h2
      exact h2
    rw [Functor.comp_map, Functor.comp_map, MorphismProperty.map_eq_iff_postcomp (QuotientWeakEquivalences W).Q (QuotientWeakEquivalences W)] at e2
    obtain ⟨Z, t, ⟨u, hu, rfl⟩, e4⟩ := e2
    rw [← Functor.map_comp, ← Functor.map_comp, Quotient.functor_map_eq_iff] at e4
    obtain ⟨Z, s, c, h, hs, h1, h2⟩ := Rel.rel_of_comp_weakEquiv H hu e4
    obtain ⟨c', hc'⟩ := exists_good H X
    obtain ⟨Z', t, h', ht, e1, e2⟩ := transport H c c' hc' h
    exact ⟨c'.obj, Z', c'.i, c'.j, c'.r, s ≫ t, h', hc', c'.hi, c'.hj, c'.hr, (IsTrivialCofibration.comp hs ht).2,
      (IsTrivialCofibration.comp hs ht).1, by rw [e1, reassoc_of% h1], by rw [e2, reassoc_of% h2]⟩
  · rintro ⟨C', Z, i, j, r, s, h, -, hi, hj, hr, hs, -, h1, h2⟩
    have := MorphismProperty.Q_inverts W r hr
    have := MorphismProperty.Q_inverts W s hs
    have ei : W.Q.map i = W.Q.map j := by
      rw [← cancel_mono (W.Q.map r), ← Functor.map_comp, ← Functor.map_comp, hi, hj]
    rw [← cancel_mono (W.Q.map s), ← Functor.map_comp, ← Functor.map_comp, ← h1, ← h2,
      Functor.map_comp, Functor.map_comp, ei]

end ArtinAllFieldsProofs.BrownLocalizationEquality
