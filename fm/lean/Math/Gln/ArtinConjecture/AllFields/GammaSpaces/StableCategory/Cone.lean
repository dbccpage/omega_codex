import Gln.ArtinConjecture.AllFields.GammaSpaces.StableCategory.Triangles
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory Limits Pretriangulated
noncomputable section
namespace ArtinAllFields.GammaSpaceModel.StableCategory
variable {C T : Type*} [Category* C] [HasTerminal C] [Category* T]

variable (C) in
structure Cones where
  K : C ⥤ C
  S : C ⥤ C
  k (X) : X ⟶ K.obj X
  q : K ⟶ S
  b (X) : ⊤_ C ⟶ S.obj X
  k_nat {X Y} (f : X ⟶ Y) : k X ≫ K.map f = f ≫ k Y
  b_nat {X Y} (f : X ⟶ Y) : b X ≫ S.map f = b Y
  mono (X) : Mono (k X)
  po (X) : IsPushout (k X) (terminal.from X) (q.app X) (b X)

attribute [instance] Cones.mono
attribute [reassoc (attr := simp)] Cones.k_nat Cones.b_nat
attribute [local simp] pushout.inl_desc pushout.inr_desc pushout.inl_desc_assoc pushout.inr_desc_assoc
  coprod.inl_desc coprod.inr_desc coprod.inl_desc_assoc coprod.inr_desc_assoc

namespace Cones
variable (c : Cones C) {A B A' B' : C} (f : A ⟶ B) (f' : A' ⟶ B')

@[reassoc (attr := simp)] lemma k_q (X : C) : c.k X ≫ c.q.app X = terminal.from X ≫ c.b X := (c.po X).w

variable [HasFiniteColimits C]

abbrev cone : C := pushout (c.k A) f
abbrev inc : B ⟶ c.cone f := pushout.inr _ _
abbrev top : c.cone f ⟶ c.S.obj A := pushout.desc (c.q.app A) (terminal.from B ≫ c.b A) (by simp)

lemma isPushout_cone_suspension : IsPushout (c.inc f) (terminal.from B) (c.top f) (c.b A) :=
  IsPushout.of_top (by simpa using c.po A) (by simp) (IsPushout.of_hasPushout (c.k A) f)

abbrev coneMap (a : A ⟶ A') (b : B ⟶ B') (w : f ≫ b = a ≫ f') : c.cone f ⟶ c.cone f' :=
  pushout.map _ _ _ _ (c.K.map a) b a (by simp) w

structure Loc (L : C ⥤ T) : Prop where
  pt : IsZero (L.obj (⊤_ C))
  zero (X) : IsZero (L.obj (c.K.obj X))
  po {A B E F : C} {f : A ⟶ B} {g : A ⟶ E} {u : B ⟶ F} {v : E ⟶ F} [Mono f] : IsPushout f g u v →
    (IsIso (L.map f) → IsIso (L.map v)) ∧ (IsIso (L.map g) → IsIso (L.map u))
  roof {X Y} (φ : L.obj X ⟶ L.obj Y) : ∃ (Z : C) (f : X ⟶ Z) (s : Y ⟶ Z), Mono s ∧ IsIso (L.map s) ∧ φ ≫ L.map s = L.map f
  htpy {X Y} (f g : X ⟶ Y) : L.map f = L.map g → ∃ (E Z : C) (i j : X ⟶ E) (r : E ⟶ X) (s : Y ⟶ Z) (h : E ⟶ Z), Mono i ∧
    i ≫ r = 𝟙 X ∧ j ≫ r = 𝟙 X ∧ IsIso (L.map r) ∧ IsIso (L.map s) ∧ i ≫ h = f ≫ s ∧ j ≫ h = g ≫ s

abbrev side : c.cone (c.inc f) ⟶ c.S.obj A := pushout.desc (terminal.from _ ≫ c.b A) (c.top f) (by simp)

variable {c} {L : C ⥤ T}

lemma Loc.isIso_side [Adhesive C] (h : c.Loc L) : IsIso (L.map (c.side f)) := by
  have : Mono (c.inc f) := Adhesive.mono_of_isPushout_of_mono_left (IsPushout.of_hasPushout _ _)
  have : Mono (pushout.inl (c.k B) (c.inc f)) := Adhesive.mono_of_isPushout_of_mono_right (IsPushout.of_hasPushout _ _)
  have s : IsPushout (pushout.inl (c.k B) (c.inc f)) (terminal.from _) (c.side f) (c.b A) :=
    IsPushout.of_top (by simpa using c.isPushout_cone_suspension f) (by simp) (IsPushout.of_hasPushout (c.k B) (c.inc f)).flip
  exact (h.po s).2 ((h.zero _).isIso h.pt _)

lemma Loc.sign [Preadditive T] [PreservesColimitsOfShape (Discrete WalkingPair) L] (h : c.Loc L) :
    L.map (c.top (c.inc f)) + L.map (c.side f ≫ c.S.map f) = 0 := by
  have ext {X Y : C} {Z : T} (u v : L.obj (X ⨿ Y) ⟶ Z) (h1 : L.map coprod.inl ≫ u = L.map coprod.inl ≫ v)
      (h2 : L.map coprod.inr ≫ u = L.map coprod.inr ≫ v) : u = v :=
    BinaryCofan.IsColimit.hom_ext (isColimitOfHasBinaryCoproductOfPreservesColimit L X Y) h1 h2
  have t1 : terminal.from (⊤_ C) = 𝟙 _ := terminal.hom_ext _ _
  let m := coprod.map (c.b B) (c.b B)
  have : Mono m := mono_of_mono_fac (h := 𝟙 _) (show m ≫ coprod.map (terminal.from _) (terminal.from _) = _ by simp [m, t1])
  obtain ⟨V, u, v, s⟩ : ∃ (V : C) (u : _ ⟶ V) (v : _), IsPushout m (terminal.from _) u v := ⟨_, _, _, .of_hasPushout _ _⟩
  have := (h.po s).2 (((IsZero.iff_id_eq_zero _).2 (ext _ _ (h.pt.eq_of_src _ _) (h.pt.eq_of_src _ _))).isIso h.pt _)
  have d (x y : c.S.obj B ⟶ c.S.obj B) (hx : c.b B ≫ x = c.b B) (hy : c.b B ≫ y = c.b B) : ∃ z, u ≫ z = coprod.desc x y :=
    ⟨s.desc (coprod.desc x y) (c.b B) (by apply coprod.hom_ext <;> simp [m, hx, hy, t1]), by simp⟩
  obtain ⟨x, hx⟩ := d (𝟙 _) (terminal.from _ ≫ c.b B) (by simp) (by simp [t1])
  obtain ⟨y, hy⟩ := d (terminal.from _ ≫ c.b B) (𝟙 _) (by simp [t1]) (by simp)
  obtain ⟨z, hz⟩ := d (𝟙 _) (𝟙 _) (by simp) (by simp)
  have sum : L.map x + L.map y = L.map z := by
    rw [← cancel_epi (L.map u)]
    apply ext <;> simp only [Preadditive.comp_add, ← L.map_comp, hx, hy, hz] <;> simp [h.pt.eq_zero_of_src (L.map (c.b B))]
  have e1 : c.b B ≫ coprod.inl ≫ u = v := by simpa [m, t1] using coprod.inl ≫= s.w
  have e2 : c.b B ≫ coprod.inr ≫ u = v := by simpa [m, t1] using coprod.inr ≫= s.w
  let w : c.cone (c.inc f) ⟶ V := pushout.desc (c.q.app B ≫ coprod.inl ≫ u) (c.top f ≫ c.S.map f ≫ coprod.inr ≫ u) (by simp [e1, e2])
  have wx : w ≫ x = c.top (c.inc f) := by apply pushout.hom_ext <;> simp [w, hx]
  have wy : w ≫ y = c.side f ≫ c.S.map f := by apply pushout.hom_ext <;> simp [w, hy]
  have wz : w ≫ z = pushout.desc (𝟙 _) (pushout.desc (c.K.map f) (c.k B) (by simp)) (by simp) ≫ c.q.app B := by
    apply pushout.hom_ext
    · simp [w, hz]
    · apply pushout.hom_ext <;> simp [w, hz]
  rw [← wx, ← wy, L.map_comp, L.map_comp, ← Preadditive.comp_add, sum, ← L.map_comp, wz, L.map_comp,
    (h.zero B).eq_zero_of_src (L.map (c.q.app B)), comp_zero]

variable [HasShift T ℤ] (σ : c.S ⋙ L ≅ L ⋙ shiftFunctor T (1 : ℤ))

abbrev std : Triangle T := Triangle.mk (L.map f) (L.map (c.inc f)) (L.map (c.top f) ≫ σ.hom.app A)

@[simps] def stdMap (a : A ⟶ A') (b : B ⟶ B') (w : f ≫ b = a ≫ f') : std f σ ⟶ std f' σ where
  hom₁ := L.map a
  hom₂ := L.map b
  hom₃ := L.map (c.coneMap f f' a b w)
  comm₁ := ((CommSq.mk w).map L).w
  comm₂ := ((CommSq.mk (pushout.inr_desc _ _ _ : c.inc f ≫ c.coneMap f f' a b w = b ≫ c.inc f')).map L).w
  comm₃ := by
    have h1 : c.coneMap f f' a b w ≫ c.top f' = c.top f ≫ c.S.map a := by apply pushout.hom_ext <;> simp
    have h2 : L.map (c.S.map a) ≫ σ.hom.app A' = σ.hom.app A ≫ (L.map a)⟦(1 : ℤ)⟧' := σ.hom.naturality a
    show (L.map (c.top f) ≫ σ.hom.app A) ≫ _ = _ ≫ L.map (c.top f') ≫ σ.hom.app A'
    rw [← L.map_comp_assoc, h1, L.map_comp_assoc, h2, Category.assoc]

def Std (X : Triangle T) : Prop := ∃ (A B : C) (f : A ⟶ B), Nonempty (std f σ ≅ X)

variable [Preadditive T]

lemma Loc.fills (h : c.Loc L)
    (five : ∀ {A B A' B' : C} {f : A ⟶ B} {f' : A' ⟶ B'} (φ : std f σ ⟶ std f' σ), IsIso φ.hom₁ → IsIso φ.hom₂ → IsIso φ) :
    Fills (std f σ) (std f' σ) := by
  rintro (α : L.obj A ⟶ L.obj A') (β : L.obj B ⟶ L.obj B') (w : L.map f ≫ β = α ≫ L.map f')
  obtain ⟨A₁, a, s, _, hs, ha⟩ := h.roof α
  have := (h.po (IsPushout.of_hasPushout s f')).1 hs
  obtain ⟨B₁, b, t, -, ht, hb⟩ := h.roof (β ≫ L.map (pushout.inr s f'))
  obtain ⟨E, Z, i, j, r, t', k, _, hi, hj, hr, ht', ki, kj⟩ := h.htpy (f ≫ b) (a ≫ pushout.inl s f' ≫ t) (by
    rw [L.map_comp, L.map_comp a, ← ha, ← hb]
    simp only [Category.assoc, reassoc_of% w, ← L.map_comp, pushout.condition_assoc])
  have : IsIso (L.map i) := IsIso.of_isIso_fac_right (show L.map i ≫ L.map r = 𝟙 _ by rw [← L.map_comp, hi, L.map_id])
  have := (h.po (IsPushout.of_hasPushout i f)).1 this
  let ρ : pushout i f ⟶ B := pushout.desc (r ≫ f) (𝟙 B) (by simp [reassoc_of% hi])
  have hρ : L.map (pushout.inr i f) ≫ L.map ρ = 𝟙 _ := by simp [← L.map_comp, ρ]
  let x := stdMap (j ≫ pushout.inl i f) f σ (𝟙 A) ρ (by simp [ρ, reassoc_of% hj])
  let y := stdMap (j ≫ pushout.inl i f) (pushout.inl s f' ≫ t ≫ t') σ a (pushout.desc k (b ≫ t') (by simp [ki])) (by simp [kj])
  let z := stdMap f' (pushout.inl s f' ≫ t ≫ t') σ s (pushout.inr s f' ≫ t ≫ t') (pushout.condition_assoc _).symm
  have hz : IsIso (L.map (pushout.inr s f' ≫ t ≫ t')) := by simp only [L.map_comp]; infer_instance
  have := five x (L.map_isIso (𝟙 A)) (IsIso.of_isIso_fac_left hρ)
  have := five z hs hz
  obtain ⟨φ, e⟩ : ∃ φ, x ≫ φ ≫ z = y := ⟨inv x ≫ y ≫ inv z, by
    simp only [Category.assoc, IsIso.inv_hom_id, IsIso.hom_inv_id_assoc, Category.comp_id]⟩
  refine ⟨φ, (cancel_mono (L.map s)).1 ?_, (cancel_mono (L.map (pushout.inr s f' ≫ t ≫ t'))).1 ?_⟩
  · simpa [x, y, z, ha] using congrArg TriangleMorphism.hom₁ e
  · have e : L.map ρ ≫ φ.hom₂ ≫ L.map (pushout.inr s f' ≫ t ≫ t') = L.map (pushout.desc k (b ≫ t') _) :=
      congrArg TriangleMorphism.hom₂ e
    have e := L.map (pushout.inr i f) ≫= e
    rw [reassoc_of% hρ, ← L.map_comp, pushout.inr_desc] at e
    exact e.trans (by simp [← hb])

theorem Loc.seed [Adhesive C] [PreservesColimitsOfShape (Discrete WalkingPair) L] (h : c.Loc L)
    (five : ∀ {A B A' B' : C} {f : A ⟶ B} {f' : A' ⟶ B'} (φ : std f σ ⟶ std f' σ), IsIso φ.hom₁ → IsIso φ.hom₂ → IsIso φ)
    (ess : ∀ X : T, ∃ n : ℕ, L.essImage (X⟦(n : ℤ)⟧)) : Seed (Std σ) := by
  have iso {X Y : Triangle T} (e : X ≅ Y) : Std σ X → Std σ Y := fun ⟨A, B, f, ⟨u⟩⟩ => ⟨A, B, f, ⟨u ≪≫ e⟩⟩
  refine ⟨iso, ?_, ?_, fun X Y => ?_⟩
  · rintro X ⟨A, B, f, ⟨e⟩⟩
    have := h.isIso_side f
    refine ⟨_, _, c.inc f, ⟨Triangle.isoMk (std (c.inc f) σ) (std f σ).rotate (Iso.refl _) (Iso.refl _) (asIso (L.map (c.side f)) ≪≫ σ.app A)
      (by simp) (by simp [← L.map_comp_assoc]) ?_ ≪≫ (rotate T).mapIso e⟩⟩
    have h2 : L.map (c.S.map f) ≫ σ.hom.app B = σ.hom.app A ≫ (L.map f)⟦(1 : ℤ)⟧' := σ.hom.naturality f
    simp [eq_neg_of_add_eq_zero_left (h.sign f), h2]
  · rintro X Y ⟨A, B, f, ⟨e⟩⟩ ⟨A', B', f', ⟨e'⟩⟩
    exact (h.fills f f' σ five).of_iso e e'
  · have up {X : T} {n m : ℕ} (h : L.essImage (X⟦(n : ℤ)⟧)) (le : n ≤ m) : L.essImage (X⟦(m : ℤ)⟧) := by
      induction le with
      | refl => exact h
      | @step m _ ih =>
        obtain ⟨A, ⟨e⟩⟩ := ih
        exact ⟨c.S.obj A, ⟨σ.app A ≪≫ (shiftFunctor T (1 : ℤ)).mapIso e ≪≫ (shiftFunctorAdd T (m : ℤ) 1).symm.app X⟩⟩
    obtain ⟨n, hn⟩ := ess X
    obtain ⟨m, hm⟩ := ess Y
    obtain ⟨A, ⟨e⟩⟩ := up hn (n.le_add_right m)
    obtain ⟨B, ⟨e'⟩⟩ := up hm (m.le_add_left n)
    refine ⟨n + m, AllMapsHaveCones.of_iso iso (fun φ => ?_) e e'⟩
    obtain ⟨Z, f, s, -, _, w⟩ := h.roof φ
    exact ⟨_, L.map s ≫ L.map (c.inc f), L.map (c.top f) ≫ σ.hom.app A, _, _, f,
      ⟨Iso.symm <| triIso (Iso.refl _) (asIso (L.map s)) (Iso.refl _) (by simp [w]) (by simp) (by simp)⟩⟩

end Cones
end ArtinAllFields.GammaSpaceModel.StableCategory
