import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.TotalComplexCone
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.BaseChange.Koszul
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.FixedFieldDefs
noncomputable section
namespace ArtinAllFields.EF.An.RieszTheory
open CategoryTheory Limits CochainComplex Sh

section
variable {𝒞 : Type*} [Category 𝒞] [Preadditive 𝒞] [HasBinaryBiproducts 𝒞] {ι B : Type} [CommRing B] [Linear B 𝒞] {V K : CochainComplex 𝒞 ℤ}

open mappingCone in
theorem cone_cone {f u : V ⟶ V} {v : K ⟶ K} (c : AsCone f K) (h : c.Hom c u u v) (e) {j} (hj : c.inr = j) (e') : ∃ c' : AsCone (map u u f f e) (mappingCone v), c'.inr = map u v j j e' ∧
    ∀ a g x y, c.Hom c a a g → c'.Hom c' (map u u a a x) (map u u a a x) (map v v g g y) := by
  subst hj
  refine ⟨⟨map u v _ _ e', fun j i => (snd u).v j j (add_zero j) ≫ c.inl j i ≫ (inr v).f i - (fst u).1.v j (j + 1) rfl ≫ c.inl _ (i + 1) ≫ (inl v).v (i + 1) i (by omega), ?_, ?_⟩, rfl,
    fun a g x y k => ⟨by simp only [← mappingCone.map_comp, k.1], ?_⟩⟩
  · rintro i _ _ rfl rfl
    simp [PatchedBaseChange.ext_to', PatchedBaseChange.map_fst, PatchedBaseChange.map_snd, PatchedBaseChange.map_fst_assoc, PatchedBaseChange.map_snd_assoc, PatchedBaseChange.d_fst, PatchedBaseChange.d_snd, PatchedBaseChange.d_fst_assoc, PatchedBaseChange.d_snd_assoc, c.d _ _ _ rfl rfl, h.2]
    abel
  · rintro i _ rfl
    choose p q h₁ h₂ h₃ h₄ h₅ using fun i => c.split i _ rfl
    refine ⟨(snd v).v i i (add_zero i) ≫ p i ≫ (inr u).f _ - (fst v).1.v i (i + 1) rfl ≫ p _ ≫ (inl u).v (i + 1 + 1) (i + 1) (by omega),
      (snd v).v i i (add_zero i) ≫ q i ≫ (inr u).f _ + (fst v).1.v i (i + 1) rfl ≫ q _ ≫ (inl u).v (i + 1) i (by omega), ?_⟩
    simp only [PatchedBaseChange.ext_to']
    simp [PatchedBaseChange.map_fst, PatchedBaseChange.map_snd, PatchedBaseChange.map_fst_assoc, PatchedBaseChange.map_snd_assoc, h₁, h₂, h₃, h₄]
    simp only [← Preadditive.comp_add, h₅, Category.comp_id, and_self]
  · rintro i _ rfl
    simp [PatchedBaseChange.ext_to', PatchedBaseChange.map_fst, PatchedBaseChange.map_snd, PatchedBaseChange.map_fst_assoc, PatchedBaseChange.map_snd_assoc, k.2]

theorem cones_cone {X Y : Kos ι 𝒞} (f : X ⟶ X) (j : X ⟶ Y) (c : AsCone f.1 Y.C) (e : c.inr = j.1) (h : ∀ k, c.Hom c (X.U k) (X.U k) (Y.U k)) (l) :
    ∃ c' : AsCone ((Kos.cones l).map f).1 ((Kos.cones l).obj Y).C, c'.inr = ((Kos.cones l).map j).1 ∧
      ∀ (a : X ⟶ X) (g : Y ⟶ Y), c.Hom c a.1 a.1 g.1 → c'.Hom c' ((Kos.cones l).map a).1 ((Kos.cones l).map a).1 ((Kos.cones l).map g).1 := by
  induction l with
  | nil => exact ⟨c, e, fun _ _ => id⟩
  | cons k l ih =>
    obtain ⟨c', e, n⟩ := ih
    have := n (PatchedBaseChange.opU _ k) (PatchedBaseChange.opU _ k) (h k)
    rw [PatchedBaseChange.cones_opU, PatchedBaseChange.cones_opU] at this
    obtain ⟨d, e, m⟩ := cone_cone c' this (((Kos.cones l).map f).2 k) e (((Kos.cones l).map j).2 k)
    exact ⟨d, e, fun a g h => m _ _ (((Kos.cones l).map a).2 k) (((Kos.cones l).map g).2 k) (n a g h)⟩

theorem cones_aff {Z : Kos ι 𝒞} (f h : Z ⟶ Z) {a : B} (e : h.1 = f.1 + a • 𝟙 _) : ∀ l, ((Kos.cones l).map h).1 = ((Kos.cones l).map f).1 + a • 𝟙 _
  | [] => e
  | k :: l =>
    have key {C : CochainComplex 𝒞 ℤ} {u f h : C ⟶ C} (e : h = f + a • 𝟙 _) (x y) : mappingCone.map u u h h x = mappingCone.map u u f f y + a • 𝟙 _ := by
      subst e; ext i; simp [PatchedBaseChange.ext_to', PatchedBaseChange.map_fst, PatchedBaseChange.map_snd]
    key (cones_aff f h e l) (((Kos.cones l).map h).2 k) (((Kos.cones l).map f).2 k)

variable (B) in
structure Keeps (Ψ : CochainComplex 𝒞 ℤ ⥤ CochainComplex 𝒞 ℤ) : Prop where
  aff : ∀ {V} (f : V ⟶ V) (a : B), Ψ.map (f + a • 𝟙 _) = Ψ.map f + a • 𝟙 _
  cone : ∀ {V K} {f : V ⟶ V} (c : AsCone f K), ∃ c' : AsCone (Ψ.map f) (Ψ.obj K), c'.inr = Ψ.map c.inr ∧ ∀ a g, c.Hom c a a g → c'.Hom c' (Ψ.map a) (Ψ.map a) (Ψ.map g)

variable (F : 𝒞 ⥤ 𝒞) [F.Additive] [F.Linear B]

omit [HasBinaryBiproducts 𝒞] in
theorem keeps_cones_onCx : Keeps B (onComplexes F) := ⟨by simp, fun c => ⟨c.map F, rfl, fun _ _ h => h.map F⟩⟩

theorem keeps_kos [Fintype ι] (T : ι → (F ⟶ F)) (cm) (s : ι → B) : Keeps B (Kos.ofNat (fun a => (T a).mapHomologicalComplex (.up ℤ)) cm s ⋙ kos) := by
  let G := Kos.ofNat (fun a => (T a).mapHomologicalComplex (.up ℤ)) cm s
  refine ⟨fun f a => cones_aff (G.map f) (G.map _) ((keeps_cones_onCx F).aff f a) _, fun {V K f} c => ?_⟩
  obtain ⟨d, e, n⟩ := cones_cone (G.map f) (G.map c.inr) (c.map F) rfl (fun k => ⟨((G.map c.inr).2 k).symm, fun i j _ => (T k - s k • 𝟙 F).naturality (c.inl j i)⟩) Finset.univ.toList
  exact ⟨d, e, fun a g h => n (G.map a) (G.map g) (h.map F)⟩
end

variable {Q G : Type} [CommRing Q] [Group G] {R : ℕ → Type} [∀ j, CommRing (R j)] {κ : Type 1} (x : StageRingProduct R →+* Q)

structure Tri (P : (∀ i : StageIndex₂, RepCochainComplex (R i.1) G) ⥤ ArtinAllFields.OperatorCalculus.Cx Q) (τ : κ → (P ⟶ P)) : Prop where
  aff : ∀ {V : ∀ i : StageIndex₂, RepCochainComplex (R i.1) G} (f h : V ⟶ V) (a : StageRingProduct R), (∀ i, h i = f i + a i • 𝟙 _) → P.map h = P.map f + x a • 𝟙 _
  cone : ∀ {V K : ∀ i : StageIndex₂, RepCochainComplex (R i.1) G} (f : V ⟶ V) (j : V ⟶ K) (c : ∀ i, AsCone (f i) (K i)), (∀ i, (c i).inr = j i) → ∃ c' : AsCone (P.map f) (P.obj K), c'.inr = P.map j ∧
    (∀ T, c'.Hom c' ((τ T).app V) ((τ T).app V) ((τ T).app K)) ∧ ∀ (a : V ⟶ V) (g : K ⟶ K), (∀ i, (c i).Hom (c i) (a i) (a i) (g i)) → c'.Hom c' (P.map a) (P.map a) (P.map g)

theorem tri_patch (Φ : ∀ i : StageIndex₂, Rep.{0} (R i.1) G ⥤ ArtinAllFields.OperatorCalculus.Cx (R i.1)) [∀ i, (Φ i).Additive] [∀ i : StageIndex₂, (Φ i).Linear (R i.1)] (τ : κ → ∀ i, Φ i ⟶ Φ i) :
    Tri x (Functor.pi (fun i => tot (Φ i)) ⋙ patchingFunctor x) fun T => Functor.whiskerRight (NatTrans.pi fun i => totMap (τ T i)) _ := by
  refine ⟨fun {V} f h a e => ?_, fun f j c e => ?_⟩
  · have k {Y : ∀ i : StageIndex₂, ArtinAllFields.OperatorCalculus.Cx (R i.1)} (f h : Y ⟶ Y) (e : ∀ i, h i = f i + a i • 𝟙 _) : (patchingFunctor x).map h = (patchingFunctor x).map f + x a • 𝟙 _ := by
      rw [← patF_map_scalar, ← patF_map_add]; exact congrArg _ (funext e)
    exact k ((Functor.pi fun i => tot (Φ i)).map f) ((Functor.pi fun i => tot (Φ i)).map h) fun i => show (tot (Φ i)).map (h i) = (tot (Φ i)).map (f i) + a i • 𝟙 ((tot (Φ i)).obj (V i)) by
      rw [e, Functor.map_add, Functor.map_smul, CategoryTheory.Functor.map_id]
  obtain rfl := funext e
  exact ⟨(AsCone.pi fun i => (c i).tot (Φ i)).map (ArtinAllFields.OperatorCalculus.tens x).F, rfl, fun T => (AsCone.hom_pi fun i => (c i).hom_totMap (τ T i)).map (ArtinAllFields.OperatorCalculus.tens x).F,
    fun _ _ h => (AsCone.hom_pi fun i => (h i).tot (Φ i)).map (ArtinAllFields.OperatorCalculus.tens x).F⟩

variable {x} {P : (∀ i : StageIndex₂, RepCochainComplex (R i.1) G) ⥤ ArtinAllFields.OperatorCalculus.Cx Q} {τ : κ → (P ⟶ P)} {Ψ Ψ' : ∀ i : StageIndex₂, RepCochainComplex (R i.1) G ⥤ RepCochainComplex (R i.1) G}

theorem Tri.comp (t : Tri x P τ) (k : ∀ i : StageIndex₂, Keeps (R i.1) (Ψ i)) : Tri x (Functor.pi Ψ ⋙ P) fun T => Functor.whiskerLeft _ (τ T) := by
  refine ⟨fun f h a e => t.aff ((Functor.pi Ψ).map f) _ a fun i => (congrArg (Ψ i).map (e i)).trans ((k i).aff _ _), fun f j c e => ?_⟩
  choose d e' n using fun i => (k i).cone (c i)
  obtain ⟨c', e, o, m⟩ := t.cone ((Functor.pi Ψ).map f) ((Functor.pi Ψ).map j) d fun i => (e' i).trans (congrArg _ (e i))
  exact ⟨c', e, o, fun a g h => m ((Functor.pi Ψ).map a) ((Functor.pi Ψ).map g) fun i => n i _ _ (h i)⟩

theorem Tri.comp₂ (t : Tri x P τ) (k : ∀ i : StageIndex₂, Keeps (R i.1) (Ψ i)) (k' : ∀ i : StageIndex₂, Keeps (R i.1) (Ψ' i)) {F F'} (e : Functor.pi Ψ = F) (e' : Functor.pi Ψ' = F') :
    Tri x (F ⋙ F' ⋙ P) fun T => Functor.whiskerLeft (F ⋙ F') (τ T) := by
  subst e e'; exact (t.comp k').comp k

end ArtinAllFields.EF.An.RieszTheory
