import Gln.ArtinConjecture.AllFields.EveryField.Analysis.TestComplex.KoszulBaseChange
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.FixedFieldDefs
noncomputable section
namespace ArtinAllFields.EF.RankInduction₂.InductionComplexes
open CategoryTheory CochainComplex Sh An.KosBC
section
variable {R G ι : Type} [CommRing R] [Group G] {A B A' B' : RepCochainComplex R G}

theorem E_ind {f : A ⟶ B} {f' : A' ⟶ B'} (g : mappingCone f ⟶ mappingCone f') (n v) : ∃ x y z w, v = E g n (E _ _ (x, y), E _ _ (z, w)) := by
  obtain ⟨⟨x, y⟩, rfl⟩ := (E g n).surjective v
  obtain ⟨x, rfl⟩ := (E _ _).surjective x
  obtain ⟨y, rfl⟩ := (E _ _).surjective y
  exact ⟨_, _, _, _, rfl⟩

theorem rep_ext {U V : Rep.{0} R G} {f g : U ⟶ V} (h : ∀ x, f.hom x = g.hom x) : f = g := by ext; exact h _
theorem comp_ap {U V W : Rep.{0} R G} (f : U ⟶ V) (g : V ⟶ W) (x) : (f ≫ g).hom x = g.hom (f.hom x) := rfl

theorem exists_swap {f : A ⟶ B} {f' : A' ⟶ B'} {a b} (h : f ≫ b = a ≫ f') :
    ∃ s : mappingCone (mappingCone.map _ _ _ _ h) ⟶ mappingCone (mappingCone.map _ _ _ _ h.symm),
      ∀ n x y z w, (s.f n).hom (E _ _ (E _ _ (x, y), E _ _ (z, w))) = E _ _ (E _ _ (-x, z), E _ _ (y, w)) := by
  have ex (n) : ∃ s : (mappingCone (mappingCone.map _ _ _ _ h)).X n ≃ₗ[R] (mappingCone (mappingCone.map _ _ _ _ h.symm)).X n,
      ∀ x y z w, s (E _ _ (E _ _ (x, y), E _ _ (z, w))) = E _ _ (E _ _ (-x, z), E _ _ (y, w)) :=
    ⟨(E _ _).symm ≪≫ₗ (E _ _).symm.prodCongr (E _ _).symm ≪≫ₗ .prodProdProdComm .. ≪≫ₗ
      ((LinearEquiv.neg R).prodCongr (.refl ..) ≪≫ₗ E a _).prodCongr (E b _) ≪≫ₗ E _ _, by simp⟩
  choose s e using ex
  have mk {U V : Rep.{0} R G} (s : U ≃ₗ[R] V) (h : ∀ g v, s (U.ρ g v) = V.ρ g (s v)) : ∃ t : U ⟶ V, ∀ v, t.hom v = s v :=
    ⟨Rep.ofHom ⟨s.toLinearMap, fun g => LinearMap.ext (h g)⟩, fun _ => rfl⟩
  choose t ht using fun n => mk (s n) fun g v => by obtain ⟨x, y, z, w, rfl⟩ := E_ind _ n v; simp only [ρ_E, e, map_neg]
  refine ⟨⟨t, ?_⟩, fun n _ _ _ _ => (ht ..).trans (e ..)⟩
  rintro n _ rfl
  refine rep_ext fun v => ?_
  obtain ⟨x, y, z, w, rfl⟩ := E_ind _ n v
  simp only [comp_ap, ht, e, d_E, map_E, ← map_neg (E _ _), ← map_add (E _ _), Prod.neg_mk, Prod.mk_add_mk]
  simp [add_comm, add_left_comm, add_assoc]

variable {X Y : Kos ι (Rep.{0} R G)}

def coneOf (f : X ⟶ Y) : Kos ι (Rep.{0} R G) :=
  ⟨mappingCone f.1, fun i => mappingCone.map _ _ _ _ (f.2 i).symm, fun i j => by simp only [← mappingCone.map_comp, X.comm i j, Y.comm i j]⟩

def kosIso (e : X.C ≅ Y.C) (h : ∀ i, X.U i ≫ e.hom = e.hom ≫ Y.U i) : X ≅ Y :=
  ⟨⟨e.hom, h⟩, ⟨e.inv, fun i => (CommSq.mk (h i)).vert_inv.w⟩, Subtype.ext e.hom_inv_id, Subtype.ext e.inv_hom_id⟩

theorem swap_iso {f : A ⟶ B} {f' : A' ⟶ B'} {a b} (h : f ≫ b = a ≫ f') :
    ∃ s : mappingCone (mappingCone.map _ _ _ _ h) ≅ mappingCone (mappingCone.map _ _ _ _ h.symm), ∀ x y z w h₁ h₂ h₃ h₄ h₅ h₆,
      mappingCone.map _ _ (mappingCone.map _ _ x y h₁) (mappingCone.map _ _ z w h₂) h₃ ≫ s.hom =
        s.hom ≫ mappingCone.map _ _ (mappingCone.map _ _ x z h₄) (mappingCone.map _ _ y w h₅) h₆ := by
  obtain ⟨s, hs⟩ := exists_swap h
  obtain ⟨t, ht⟩ := exists_swap h.symm
  refine ⟨⟨s, t, ?_, ?_⟩, ?_⟩ <;> intros <;> refine HomologicalComplex.hom_ext _ _ fun n => rep_ext fun v => ?_ <;>
    obtain ⟨x, y, z, w, rfl⟩ := E_ind _ n v <;> simp only [HomologicalComplex.comp_f, comp_ap, hs, ht, map_E, neg_neg, map_neg] <;> rfl

theorem cones_coneOf (f : X ⟶ Y) : ∀ l, Nonempty ((Kos.cones l).obj (coneOf f) ≅ coneOf ((Kos.cones l).map f))
  | [] => ⟨.refl _⟩
  | k :: l => by
    have one {X Y : Kos ι (Rep.{0} R G)} (f : X ⟶ Y) : (Kos.cone k).obj (coneOf f) ≅ coneOf ((Kos.cone k).map f) :=
      kosIso (swap_iso (f.2 k).symm).choose fun i => (swap_iso (f.2 k).symm).choose_spec _ _ _ _ (f.2 i).symm (f.2 i).symm ((coneOf f).comm k i)
        (X.comm k i) (Y.comm k i) (((Kos.cone k).map f).2 i).symm
    exact ⟨(Kos.cone k).mapIso (cones_coneOf f l).some ≪≫ one _⟩

theorem nat_cone {𝒞 : Type*} [Category 𝒞] [Preadditive 𝒞] [Linear R 𝒞] [Limits.HasBinaryBiproducts 𝒞] (Φ : 𝒞 ⥤ 𝒞) [Φ.Additive] (T : Φ ⟶ Φ) (s : R)
    {A B : CochainComplex 𝒞 ℤ} (f : A ⟶ B) (h) :
    ((T.mapHomologicalComplex _).app _ - s • 𝟙 _) ≫ (mappingCone.mapHomologicalComplexIso f Φ).hom = (mappingCone.mapHomologicalComplexIso f Φ).hom ≫
      mappingCone.map _ _ ((T.mapHomologicalComplex _).app _ - s • 𝟙 _) ((T.mapHomologicalComplex _).app _ - s • 𝟙 _) h := by
  ext n
  obtain ⟨x, y, e, hx, hy⟩ : ∃ x y, (mappingCone.mapHomologicalComplexIso f Φ).hom.f n = x ≫ (mappingCone.inl _).v (n + 1) n (by omega) + y ≫ (mappingCone.inr _).f n ∧
      x ≫ ((T.mapHomologicalComplex _).app _).f _ = ((T.mapHomologicalComplex _).app _).f _ ≫ x ∧
      y ≫ ((T.mapHomologicalComplex _).app _).f _ = ((T.mapHomologicalComplex _).app _).f _ ≫ y := ⟨_, _, rfl, T.naturality _, T.naturality _⟩
  generalize T.mapHomologicalComplex _ = T' at *
  simp [-Functor.mapHomologicalComplex_obj_X, e, mappingCone.map, reassoc_of% hx, reassoc_of% hy]; abel

theorem kos_cone [Fintype ι] (Φ : Rep.{0} R G ⥤ Rep.{0} R G) [Φ.Additive] (T : ι → (Φ ⟶ Φ)) (c) (s : ι → R) (f : A ⟶ B) :
    letI Ψ := Kos.ofNat (fun a => (T a).mapHomologicalComplex (.up ℤ)) c s ⋙ kos
    Nonempty (Ψ.obj (mappingCone f) ≅ mappingCone (Ψ.map f)) :=
  let Ψ := Kos.ofNat (fun a => (T a).mapHomologicalComplex (.up ℤ)) c s
  have e : Ψ.obj (mappingCone f) ≅ coneOf (Ψ.map f) := kosIso (mappingCone.mapHomologicalComplexIso f Φ) fun i => nat_cone Φ (T i) (s i) f ((Ψ.map f).2 i).symm
  have k := (Kos.cones Finset.univ.toList).mapIso e ≪≫ (cones_coneOf _ _).some
  ⟨k.hom.1, k.inv.1, congrArg Subtype.val k.hom_inv_id, congrArg Subtype.val k.inv_hom_id⟩

end
variable {p N : ℕ} [Fact p.Prime] {R : ℕ → Type} [∀ j, CommRing (R j)]

theorem sharp_cone {Q : ArtinSoluble.ImagQuad p} {F : Fld Q} (D : Sh.Num F) {S : F.Lev} (y : Datum N (StageRingProduct R) S) {A B : Tower N D.K R} (f : A ⟶ B) :
    Nonempty ((D.sharp y).obj (fun i => mappingCone (f i)) ≅ fun i => mappingCone ((D.sharp y).map f i)) :=
  ⟨Pi.isoMk fun i => (kos_cone (MonoidalCategory.tensorRight (D.chartMod y i)) (fun a => (MonoidalCategory.tensoringRight _).map (D.symMod y i a))
    (D.symAt_comm y i) (fun a => y.s a.1 a.2 i) (f i)).some⟩

theorem isTower_cone {K : Type} [Field K] [NumberField K] {T} {A B : Tower N K R} (a : IsTower T A) (b : IsTower T B) (f : ∀ i, A i ⟶ B i) :
    IsTower T fun i => mappingCone (f i) := by
  obtain ⟨⟨m, hm⟩, a⟩ := a
  obtain ⟨⟨n, hn⟩, b⟩ := b
  refine ⟨⟨m + n + 1, fun i k l => (mappingCone.isZero_X_iff _ _).2 ⟨hm i _ (by omega), hn i _ (by omega)⟩⟩, fun i k => ?_⟩
  obtain ⟨s, _, t⟩ := a i (k + 1)
  obtain ⟨s', _, t'⟩ := b i k
  exact ⟨(E (f i) k).surjective.forall.2 fun v => ((s v.1).and (s' v.2)).mono fun g h => by rw [ρ_E, h.1, h.2], .of_equiv (E (f i) k),
    fun g => LinearMap.ext ((E (f i) k).surjective.forall.2 fun v => by rw [ρ_E, ρ_E, t, t'])⟩

end ArtinAllFields.EF.RankInduction₂.InductionComplexes
