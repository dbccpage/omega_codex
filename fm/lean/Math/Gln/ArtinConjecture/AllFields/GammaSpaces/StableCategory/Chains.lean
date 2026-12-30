import Gln.ArtinConjecture.AllFields.GammaSpaces.StableCategory.Cone
import Gln.ArtinConjecture.AllFields.GammaSpaces.StableCategory.InvertEndofunctorDefs
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory Limits Pretriangulated
noncomputable section
namespace ArtinAllFields.GammaSpaceModel.StableCategory.Cones
attribute [local simp] pushout.inl_desc pushout.inr_desc pushout.inl_desc_assoc pushout.inr_desc_assoc
variable {C : Type*} [Category* C] [HasTerminal C] [HasFiniteColimits C]

def ofMono {K : C ⥤ C} (k : 𝟭 C ⟶ K) (h : ∀ X, Mono (k.app X)) : Cones C where
  K := K
  S :=
    { obj X := pushout (k.app X) (terminal.from X)
      map f := pushout.map _ _ _ _ (K.map f) (𝟙 _) f (k.naturality f).symm (terminal.hom_ext _ _)
      map_id _ := by apply pushout.hom_ext <;> simp
      map_comp _ _ := by apply pushout.hom_ext <;> simp }
  k := k.app
  q := { app _ := pushout.inl _ _ }
  b _ := pushout.inr _ _
  k_nat f := (k.naturality f).symm
  b_nat f := by simp
  mono := h
  po _ := .of_hasPushout _ _

open DerivedCategory in
theorem exists_theta (c : Cones C) {𝒜 : Type*} [Category* 𝒜] [Abelian 𝒜] [HasDerivedCategory 𝒜] (E : C ⥤ CochainComplex 𝒜 ℤ)
    [E.PreservesMonomorphisms] [PreservesColimitsOfShape WalkingSpan E] (G : C ⥤ DerivedCategory 𝒜) (hG : G = E ⋙ Q)
    (pt : IsZero (G.obj (⊤_ C))) (zero : ∀ X, IsZero (G.obj (c.K.obj X))) :
    ∃ θ : c.S ⋙ G ≅ G ⋙ shiftFunctor _ (1 : ℤ), ∀ {A B : C} (f : A ⟶ B), std f θ ∈ distTriang _ := by
  subst hG
  have se {A B P : C} {f : A ⟶ B} {u : _ ⟶ P} {v} (s : IsPushout (c.k A) f u v) : (s.flip.map E).shortComplex.ShortExact :=
    .mk' (s.flip.map E).exact_shortComplex (inferInstanceAs (Mono (biprod.lift (E.map f) (-E.map (c.k A))))) (s.flip.map E).epi_shortComplex_g
  have tri {A B P : C} {f : A ⟶ B} {u : _ ⟶ P} {v} (s : IsPushout (c.k A) f u v) :
      Triangle.mk (Q.map (E.map f)) (Q.map (E.map v)) (triangleOfSESδ (se s)) ∈ distTriang _ := by
    refine isomorphic_distinguished _ (triangleOfSES_distinguished (se s)) _
      (triIso (Iso.refl _) ⟨Q.map biprod.inl, Q.map biprod.fst, by simp [← Q.map_comp], ?_⟩ (Iso.refl _) ?_ ?_ (by simp))
    · have := Q.congr_map (biprod.total (X := E.obj B) (Y := E.obj (c.K.obj A)))
      rwa [Q.map_add, Q.map_comp, Q.map_comp, (zero A).eq_zero_of_src (Q.map biprod.inr), comp_zero, add_zero, Q.map_id] at this
    · rw [← Iso.eq_comp_inv]; simp [← Q.map_comp]
    · simp [← Q.map_comp]
  have nat {A B P A' B' P' : C} {f : A ⟶ B} {u : _ ⟶ P} {v} {f' : A' ⟶ B'} {u' : _ ⟶ P'} {v'} (s : IsPushout (c.k A) f u v)
      (s' : IsPushout (c.k A') f' u' v') (a : A ⟶ A') (b : B ⟶ B') (x : P ⟶ P') (h1 : a ≫ f' = f ≫ b) (h2 : b ≫ v' = v ≫ x)
      (h3 : c.K.map a ≫ u' = u ≫ x) : triangleOfSESδ (se s) ≫ (Q.map (E.map a))⟦(1 : ℤ)⟧' = Q.map (E.map x) ≫ triangleOfSESδ (se s') :=
    triangleOfSESδ_naturality (se s) (se s') ⟨E.map a, biprod.map (E.map b) (E.map (c.K.map a)), E.map x,
      by apply biprod.hom_ext <;> simp [((CommSq.mk h1).map E).w, ((CommSq.mk (c.k_nat a)).map E).w],
      by apply biprod.hom_ext' <;> simp [((CommSq.mk h2).map E).w, ((CommSq.mk h3).map E).w]⟩
  have (X : C) : IsIso (triangleOfSESδ (se (c.po X))) := (Triangle.isZero₂_iff_isIso₃ _ (tri (c.po X))).1 pt
  refine ⟨NatIso.ofComponents (fun X => asIso (triangleOfSESδ (se (c.po X)))) fun {X Y} f =>
    (nat (c.po X) (c.po Y) f (𝟙 _) (c.S.map f) (by simp) (by simp) (by simp)).symm, fun {A B} f => ?_⟩
  have h := nat (.of_hasPushout (c.k A) f) (c.po A) (𝟙 A) (terminal.from B) (c.top f) (by simp) (by simp) (by simp)
  simp only [CategoryTheory.Functor.map_id] at h
  have t := tri (.of_hasPushout (c.k A) f)
  have h : triangleOfSESδ (se (.of_hasPushout (c.k A) f)) = Q.map (E.map (c.top f)) ≫ triangleOfSESδ (se (c.po A)) := by simpa using h
  rw [h] at t
  exact t

variable [Adhesive C] {c : Cones C}

section
variable {T T' : Type*} [Category* T] [Category* T'] {L : C ⥤ T} (h : c.Loc L)
include h

lemma Loc.exists_quot {A B P E : C} {f : A ⟶ B} {t : A ⟶ P} {u : B ⟶ E} {v} [Mono f] (s : IsPushout f t u v) (hP : IsTerminal P) :
    ∃ x : c.cone f ⟶ E, IsIso (L.map x) ∧ pushout.inl _ _ ≫ x = hP.from _ ≫ v ∧ pushout.inr _ _ ≫ x = u := by
  obtain rfl : c.k A ≫ hP.from _ = t := hP.hom_ext _ _
  have : Mono (pushout.inl (c.k A) f) := Adhesive.mono_of_isPushout_of_mono_right (IsPushout.of_hasPushout _ _)
  have s' := s.of_top' (IsPushout.of_hasPushout (c.k A) f).flip
  exact ⟨_, (h.po s').2 ((h.zero _).isIso (h.pt.of_iso (L.mapIso (terminalIsoIsTerminal hP).symm)) _), by simp, by simp⟩

lemma Loc.nonempty_iso {A K P B : C ⥤ C} {k : A ⟶ K} {t : A ⟶ P} {q : K ⟶ B} {b} (s : IsPushout k t q b) (m : ∀ X, Mono (k.app X))
    (hP : ∀ X, IsTerminal (P.obj X)) (z : ∀ X, IsZero (L.obj (K.obj X))) : Nonempty (B ⋙ L ≅ A ⋙ c.S ⋙ L) := by
  choose x hx h1 h2 using fun X => h.exists_quot (s.app X) (hP X)
  have (X : C) : Mono (c.inc (k.app X)) := Adhesive.mono_of_isPushout_of_mono_left (IsPushout.of_hasPushout _ _)
  have (X : C) : IsIso (L.map (c.top (k.app X))) := (h.po (c.isPushout_cone_suspension _)).2 ((z X).isIso h.pt _)
  refine ⟨NatIso.ofComponents (fun X => (asIso (L.map (x X))).symm ≪≫ asIso (L.map (c.top (k.app X)))) fun {X Y} f => ?_⟩
  let g := c.coneMap (k.app X) (k.app Y) (A.map f) (K.map f) (k.naturality f).symm
  have e1 : x X ≫ B.map f = g ≫ x Y := by
    apply pushout.hom_ext
    · rw [reassoc_of% h1, ← b.naturality, pushout.inl_desc_assoc, Category.assoc, h1, ← Category.assoc, ← Category.assoc]
      exact (hP Y).hom_ext _ _ =≫ _
    · simp [g, reassoc_of% h2, h2]
  have e2 : g ≫ c.top _ = c.top _ ≫ c.S.map (A.map f) := by apply pushout.hom_ext <;> simp [g]
  dsimp
  rw [Category.assoc, IsIso.eq_inv_comp, ← L.map_comp_assoc, e1, ← L.map_comp, ← e2]
  simp only [L.map_comp, Category.assoc, IsIso.hom_inv_id_assoc]

lemma Loc.std_of_isPushout [HasShift T ℤ] (σ : c.S ⋙ L ≅ L ⋙ shiftFunctor T (1 : ℤ)) {A B P E : C} {f : A ⟶ B} {t : A ⟶ P} {u : B ⟶ E} {v}
    [Mono f] (s : IsPushout f t u v) (z : IsZero (L.obj P)) : ∃ δ, Std σ (Triangle.mk (L.map f) (L.map u) δ) := by
  have := Adhesive.mono_of_isPushout_of_mono_left s
  have s' := IsPushout.of_hasPushout v (terminal.from P)
  have := (h.po s').2 (z.isIso h.pt _)
  obtain ⟨x, _, -, hx⟩ := h.exists_quot (s.paste_vert s') terminalIsTerminal
  let e := asIso (L.map x) ≪≫ (asIso (L.map (pushout.inl v (terminal.from P)))).symm
  refine ⟨e.inv ≫ L.map (c.top f) ≫ σ.hom.app A, _, _, f, ⟨triIso (Iso.refl _) (Iso.refl _) e (by simp) ?_ (by simp)⟩⟩
  dsimp [e]
  rw [← L.map_comp_assoc, hx]; simp

omit [Adhesive C] [HasFiniteColimits C] in
lemma Loc.comp [Preadditive T] [Preadditive T'] (ι : T ⥤ T') [ι.Full] [ι.Faithful] : c.Loc (L ⋙ ι) where
  pt := ι.map_isZero h.pt
  zero X := ι.map_isZero (h.zero X)
  po s := by simpa only [Functor.comp_map, isIso_iff_of_reflects_iso] using h.po s
  roof φ := by
    obtain ⟨Z, f, s, m, _, w⟩ := h.roof (ι.preimage φ)
    exact ⟨Z, f, s, m, ι.map_isIso (L.map s), by simpa using ι.congr_map w⟩
  htpy f g e := by simpa only [Functor.comp_map, isIso_iff_of_reflects_iso] using h.htpy f g (ι.map_injective e)
end

variable {H D : Type 1} [Category.{1} H] [Preadditive H] [Category.{1} D] [Preadditive D] [HasShift D ℤ] [HasZeroObject D]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D] {L : C ⥤ H} {F : H ⥤ H} {G : H ⥤ D}

theorem Loc.exists_pretriangulated [PreservesColimitsOfShape (Discrete WalkingPair) L] (h : c.Loc L) (W : MorphismProperty C)
    [L.IsLocalization W] (e : c.S ⋙ L ≅ L ⋙ F) (θ : c.S ⋙ L ⋙ G ≅ (L ⋙ G) ⋙ shiftFunctor D (1 : ℤ))
    (hθ : ∀ {A B : C} (f : A ⟶ B), std f θ ∈ distTriang D) :
    ∃ θ' : F ⋙ G ≅ G ⋙ shiftFunctor D (1 : ℤ), ∀ U : Hull θ', ∃ _ : Pretriangulated U.T, U.ch.IsTriangulated ∧
      ∀ {A B P E : C} {f : A ⟶ B} {t : A ⟶ P} {u : B ⟶ E} {v} [Mono f], IsPushout f t u v → IsZero (L.obj P) →
        ∃ δ, Triangle.mk ((L ⋙ U.ι).map f) ((L ⋙ U.ι).map u) δ ∈ distTriang U.T := by
  obtain ⟨θ', hθ'⟩ : ∃ θ' : F ⋙ G ≅ G ⋙ shiftFunctor D (1 : ℤ), ∀ X, G.map (e.hom.app X) ≫ θ'.hom.app (L.obj X) = θ.hom.app X :=
    ⟨Localization.liftNatIso L W (L ⋙ F ⋙ G) (L ⋙ G ⋙ shiftFunctor D (1 : ℤ)) _ _ (Functor.isoWhiskerRight e.symm G ≪≫ θ), fun X => by
      simp [← G.map_comp_assoc]⟩
  refine ⟨θ', fun U => ?_⟩
  let σ : c.S ⋙ L ⋙ U.ι ≅ (L ⋙ U.ι) ⋙ shiftFunctor U.T (1 : ℤ) := Functor.isoWhiskerRight e U.ι ≪≫ Functor.isoWhiskerLeft L U.σ
  have n {X Y : H} (f : X ⟶ Y) : U.ch.map (U.ι.map f) ≫ U.e.hom.app Y = U.e.hom.app X ≫ G.map f := U.e.hom.naturality f
  have d {A B : C} (f : A ⟶ B) : U.ch.mapTriangle.obj (std f σ) ∈ distTriang D := by
    refine isomorphic_distinguished _ (hθ f) _ (triIso (U.e.app _) (U.e.app _) (U.e.app _) (n _) (n _) ?_)
    have := U.compat (L.obj A)
    dsimp [σ] at this ⊢
    simp only [Functor.map_comp, Category.assoc]
    rw [this, reassoc_of% n, reassoc_of% n, ← hθ']
  have := Localization.essSurj L W
  have s := (h.comp U.ι).seed σ (fun φ h1 h2 => Triangle.isIso_of_isIsos φ h1 h2 <| (isIso_iff_of_reflects_iso _ U.ch).1 <|
    isIso₃_of_isIso₁₂ (U.ch.mapTriangle.map φ) (d _) (d _) (U.ch.map_isIso φ.hom₁) (U.ch.map_isIso φ.hom₂)) fun X =>
      (U.ess X).imp fun n ⟨Y, ⟨u⟩⟩ => ⟨_, ⟨U.ι.mapIso (L.objObjPreimageIso Y) ≪≫ u⟩⟩
  obtain ⟨P, ex, hP⟩ := s.exists_pretriangulated U.ch fun X ⟨_, _, f, ⟨u⟩⟩ =>
    isomorphic_distinguished _ (d f) _ (U.ch.mapTriangle.mapIso u.symm)
  exact ⟨P, ex, fun s z => ((h.comp U.ι).std_of_isPushout σ s (U.ι.map_isZero z)).imp fun _ => hP _⟩

end ArtinAllFields.GammaSpaceModel.StableCategory.Cones
