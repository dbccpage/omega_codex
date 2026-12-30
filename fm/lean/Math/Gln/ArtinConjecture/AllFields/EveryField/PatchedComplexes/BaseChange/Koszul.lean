import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.SmoothModuleDefs
noncomputable section
namespace ArtinAllFields.EF.Sh.PatchedBaseChange
open CategoryTheory Limits CochainComplex
variable {𝒞 : Type*} [Category 𝒞] [Preadditive 𝒞] [HasBinaryBiproducts 𝒞] {ι ι' κ : Type} {C D C' D' : CochainComplex 𝒞 ℤ}

section
open mappingCone

@[reassoc] theorem map_fst {u : C ⟶ D} {u' : C' ⟶ D'} {a b} (h : u ≫ b = a ≫ u') (i j) (e : i + 1 = j) :
    (map u u' a b h).f i ≫ (fst u').1.v i j e = (fst u).1.v i j e ≫ a.f j := by simp [mappingCone.map, ext_from_iff u j i e]

@[reassoc] theorem map_snd {u : C ⟶ D} {u' : C' ⟶ D'} {a b} (h : u ≫ b = a ≫ u') (i) :
    (map u u' a b h).f i ≫ (snd u').v i i (add_zero i) = (snd u).v i i (add_zero i) ≫ b.f i := by simp [mappingCone.map, ext_from_iff u _ i rfl]

theorem ext_to' {u : C ⟶ D} {X i} (f g : X ⟶ (mappingCone u).X i) : f = g ↔ f ≫ (fst u).1.v i (i + 1) rfl = g ≫ (fst u).1.v i (i + 1) rfl ∧
    f ≫ (snd u).v i i (add_zero i) = g ≫ (snd u).v i i (add_zero i) := ext_to_iff u i _ rfl f g

@[reassoc] theorem d_fst (u : C ⟶ D) (i : ℤ) :
    (mappingCone u).d i (i + 1) ≫ (fst u).1.v (i + 1) (i + 1 + 1) rfl = -(fst u).1.v i (i + 1) rfl ≫ C.d _ _ := d_fst_v u i _ _ rfl rfl

@[reassoc] theorem d_snd (u : C ⟶ D) (i : ℤ) : (mappingCone u).d i (i + 1) ≫ (snd u).v (i + 1) (i + 1) (add_zero _) =
    (fst u).1.v i (i + 1) rfl ≫ u.f _ + (snd u).v i i (add_zero i) ≫ D.d _ _ := d_snd_v u i _ rfl

attribute [local simp] map_fst map_fst_assoc map_snd map_snd_assoc d_fst d_fst_assoc d_snd d_snd_assoc

variable {u v : C ⟶ C} (h : u ≫ v = v ≫ u)

def swap : mappingCone (map u u v v h) ⟶ mappingCone (map v v u u h.symm) where
  f i := (snd _).v i i (add_zero i) ≫ ((snd u).v i i (add_zero i) ≫ (inr v).f i ≫ (inr _).f i +
      (fst u).1.v i (i + 1) rfl ≫ (inr v).f _ ≫ (inl _).v (i + 1) i (by omega)) +
    (fst _).1.v i (i + 1) rfl ≫ ((snd u).v _ _ (add_zero _) ≫ (inl v).v (i + 1) i (by omega) ≫ (inr _).f i -
      (fst u).1.v _ (i + 1 + 1) rfl ≫ (inl v).v (i + 1 + 1) (i + 1) (by omega) ≫ (inl _).v (i + 1) i (by omega))
  comm' := by
    rintro i _ rfl
    simp only [ext_to']
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> simp <;> abel

theorem swap_swap : swap h ≫ swap h.symm = 𝟙 _ := by
  ext i; simp only [ext_to']; simp [swap]

theorem swap_nat {u' v' : D ⟶ D} (h' : u' ≫ v' = v' ≫ u') (f : C ⟶ D) (a : u ≫ f = f ≫ u') (b : v ≫ f = f ≫ v') (c d) :
    map _ _ (map u u' f f a) (map u u' f f a) c ≫ swap h' = swap h ≫ map _ _ (map v v' f f b) (map v v' f f b) d := by
  ext i; simp only [ext_to']; simp [swap]

theorem cone_congr {u' : D ⟶ D} (e : C ≅ D) (h : u ≫ e.hom = e.hom ≫ u') : ∃ E : mappingCone u ≅ mappingCone u',
    ∀ t t' a a', t ≫ e.hom = e.hom ≫ t' → map u u t t a ≫ E.hom = E.hom ≫ map u' u' t' t' a' :=
  ⟨⟨map _ _ _ _ h, map _ _ _ _ (CommSq.vert_inv ⟨h⟩).w, by simp [← mappingCone.map_comp, mappingCone.map_id], by simp [← mappingCone.map_comp, mappingCone.map_id]⟩,
    fun t t' _ _ k => by simp only [← mappingCone.map_comp, k]⟩
end

def swapNat (a b : ι) : Kos.cone (𝒞 := 𝒞) a ⋙ Kos.cone b ⟶ Kos.cone b ⋙ Kos.cone a where
  app Z := ⟨swap (Z.comm a b), fun i => swap_nat _ _ _ (Z.comm a i) (Z.comm b i) (((Kos.cone a).obj Z).comm b i) (((Kos.cone b).obj Z).comm a i)⟩
  naturality Z Z' f := Subtype.ext (swap_nat (Z.comm a b) (Z'.comm a b) _ (f.2 a) (f.2 b) (((Kos.cone a).map f).2 b) (((Kos.cone b).map f).2 a))

theorem cones_perm {l l' : List ι} (h : l.Perm l') : Nonempty (Kos.cones (𝒞 := 𝒞) l ≅ Kos.cones l') := by
  induction h with
  | nil => exact ⟨.refl _⟩
  | cons a _ e => exact ⟨Functor.isoWhiskerRight e.some _⟩
  | trans _ _ e e' => exact ⟨e.some ≪≫ e'.some⟩
  | swap a b l =>
    have k (a b : ι) : swapNat (𝒞 := 𝒞) a b ≫ swapNat b a = 𝟙 _ := NatTrans.ext (funext fun Z => Subtype.ext (swap_swap (Z.comm a b)))
    exact ⟨Functor.isoWhiskerLeft (Kos.cones l) ⟨_, _, k a b, k b a⟩⟩

theorem cones_append (l m : List ι) : Kos.cones (𝒞 := 𝒞) (l ++ m) = Kos.cones m ⋙ Kos.cones l := by
  induction l with
  | nil => rfl
  | cons a l e => exact congrArg (· ⋙ Kos.cone a) e

def opU (Z : Kos ι 𝒞) (a : ι) : Z ⟶ Z := ⟨Z.U a, (Z.comm · a)⟩

theorem cones_opU (Z : Kos ι 𝒞) (a l) : (Kos.cones l).map (opU Z a) = opU _ a := by
  induction l with
  | nil => rfl
  | cons b l e => exact congrArg (Kos.cone b).map e

theorem cones_congr {Z : Kos ι 𝒞} {Z' : Kos ι' 𝒞} (e : Z.C ≅ Z'.C) (σ : ι' → ι) (h : ∀ a, Z.U (σ a) ≫ e.hom = e.hom ≫ Z'.U a) (l : List ι') :
    ∃ E : ((Kos.cones (l.map σ)).obj Z).C ≅ ((Kos.cones l).obj Z').C, ∀ (t : Z ⟶ Z) (t' : Z' ⟶ Z'), t.1 ≫ e.hom = e.hom ≫ t'.1 →
      ((Kos.cones (l.map σ)).map t).1 ≫ E.hom = E.hom ≫ ((Kos.cones l).map t').1 := by
  induction l with
  | nil => exact ⟨e, fun _ _ => id⟩
  | cons a l ih =>
    obtain ⟨E, k⟩ := ih
    have := k (opU Z (σ a)) (opU Z' a) (h a)
    rw [cones_opU, cones_opU] at this
    obtain ⟨E', k'⟩ := cone_congr E this
    exact ⟨E', fun t t' c => k' _ _ (((Kos.cones (l.map σ)).map t).2 (σ a)) (((Kos.cones l).map t').2 a) (k t t' c)⟩

theorem comm_of_iso (e : C ≅ D) {a b a' b'} (ha : a ≫ e.hom = e.hom ≫ a') (hb : b ≫ e.hom = e.hom ≫ b') (c : a ≫ b = b ≫ a) : a' ≫ b' = b' ≫ a' := by
  rw [← cancel_epi e.hom, ← reassoc_of% ha, ← hb, ← reassoc_of% hb, ← ha, reassoc_of% c]

theorem sq_comp {𝒟 : Type*} [Category 𝒟] {X Y Z X' Y' Z' : 𝒟} {f : X ⟶ Y} {g : Y ⟶ Z} {f' : X' ⟶ Y'} {g' : Y' ⟶ Z'} {a b c} (h : a ≫ f' = f ≫ b)
    (k : b ≫ g' = g ≫ c) : a ≫ f' ≫ g' = (f ≫ g) ≫ c := by rw [reassoc_of% h, k, Category.assoc]

theorem kos_steps [Fintype ι] [Fintype ι'] [Fintype κ] (Z' : Kos ι' 𝒞) (Z : Kos ι 𝒞) (σ : κ ⊕ ι ≃ ι') (e : Z'.C ≅ Z.C) (E : C ≅ kos.obj Z) (H : κ → (C ⟶ C))
    (old : ∀ a, Z'.U (σ (.inr a)) ≫ e.hom = e.hom ≫ Z.U a)
    (new : ∀ a, ∃ t : Z ⟶ Z, Z'.U (σ (.inl a)) ≫ e.hom = e.hom ≫ t.1 ∧ H a ≫ E.hom = E.hom ≫ kos.map t) :
    ∃ (comm : _) (G : kos.obj Z' ≅ kos.obj ⟨C, H, comm⟩), ∀ (t' : Z' ⟶ Z') (t : Z ⟶ Z) τ, t'.1 ≫ e.hom = e.hom ≫ t.1 → τ ≫ E.hom = E.hom ≫ kos.map t →
      ∃ s : (⟨C, H, comm⟩ : Kos κ 𝒞) ⟶ ⟨C, H, comm⟩, s.1 = τ ∧ kos.map t' ≫ G.hom = G.hom ≫ kos.map s := by
  obtain ⟨P⟩ := cones_perm (𝒞 := 𝒞) (l := Finset.univ.toList) (l' := Finset.univ.toList.map (σ ∘ .inl) ++ Finset.univ.toList.map (σ ∘ .inr)) (by
    rw [← Multiset.coe_eq_coe, ← Multiset.coe_add, ← Multiset.map_coe, ← Multiset.map_coe, Finset.coe_toList, Finset.coe_toList, Finset.coe_toList,
      ← Multiset.map_map, ← Multiset.map_map σ, ← Multiset.map_add]
    exact (Multiset.map_univ_val_equiv σ).symm)
  rw [cones_append] at P
  obtain ⟨e₁, h₁⟩ := cones_congr e (σ ∘ .inr) old Finset.univ.toList
  have key (t' : Z' ⟶ Z') (t : Z ⟶ Z) (τ) (a) (b : τ ≫ E.hom = E.hom ≫ kos.map t) := sq_comp (h₁ t' t a) (CommSq.vert_inv ⟨b⟩).w
  choose n a b using new
  have new (k) := key (opU Z' (σ (.inl k))) _ _ (a k) (b k)
  simp only [cones_opU] at new
  have comm (a b) := comm_of_iso (e₁ ≪≫ E.symm) (new a) (new b) (Kos.comm _ _ _)
  obtain ⟨e₂, h₂⟩ := cones_congr (Z' := ⟨C, H, comm⟩) (e₁ ≪≫ E.symm) (σ ∘ .inl) new Finset.univ.toList
  refine ⟨comm, Functor.mapIso { obj := Kos.C, map := Subtype.val } (P.app Z') ≪≫ e₂, fun t' t τ a b => ?_⟩
  have k := key t' t τ a b
  let s : (⟨C, H, comm⟩ : Kos κ 𝒞) ⟶ ⟨C, H, comm⟩ := ⟨τ, fun a => comm_of_iso (e₁ ≪≫ E.symm) (new a) k (((Kos.cones _).map t').2 _)⟩
  exact ⟨s, rfl, sq_comp (congrArg Subtype.val (P.hom.naturality t')) (h₂ _ s k)⟩

end ArtinAllFields.EF.Sh.PatchedBaseChange
