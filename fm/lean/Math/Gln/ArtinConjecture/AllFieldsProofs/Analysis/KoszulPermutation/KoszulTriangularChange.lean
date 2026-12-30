import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.BaseChange.Koszul
import Gln.ArtinConjecture.AllFieldsProofs.Analysis.KoszulPermutation.KoszulRescaling
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.KoszulPermutation.KosTriK
open CategoryTheory Limits CochainComplex mappingCone ArtinAllFields.EF.Sh.PatchedBaseChange
variable {𝒞 : Type*} [Category 𝒞] [Preadditive 𝒞] [HasBinaryBiproducts 𝒞] {W : CochainComplex 𝒞 ℤ}

attribute [local simp] map_fst map_fst_assoc map_snd map_snd_assoc d_fst d_fst_assoc d_snd d_snd_assoc

variable (b a t : W ⟶ W) (hab : b ≫ a = a ≫ b) (hbt : b ≫ t = t ≫ b) (ha' : b ≫ (a + t ≫ b) = (a + t ≫ b) ≫ b)

def shear (s : ℤ) (u v : mappingCone b ⟶ mappingCone b) [HomologicalComplex.HasHomotopyCofiber u] [HomologicalComplex.HasHomotopyCofiber v]
    (n : ℤ) : (mappingCone u).X n ⟶ (mappingCone v).X n :=
  (fst u).1.v n (n + 1) rfl ≫ (inl v).v (n + 1) n (by omega) + (snd u).v n n (add_zero n) ≫ (inr v).f n +
    s • ((fst u).1.v n (n + 1) rfl ≫ (snd b).v (n + 1) (n + 1) (add_zero _) ≫ t.f (n + 1) ≫ (inl b).v (n + 1) n (by omega) ≫ (inr v).f n)

def fwd : mappingCone (map b b (a + t ≫ b) (a + t ≫ b) ha') ⟶ mappingCone (map b b a a hab) where
  f n := shear b t 1 _ _ n
  comm' := by
    rintro i _ rfl
    have hbt' (n : ℤ) : b.f n ≫ t.f n = t.f n ≫ b.f n := by rw [← HomologicalComplex.comp_f, hbt, HomologicalComplex.comp_f]
    simp only [ext_to']
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> simp [shear, hbt'] <;> abel


def bwd : mappingCone (map b b a a hab) ⟶ mappingCone (map b b (a + t ≫ b) (a + t ≫ b) ha') where
  f n := shear b t (-1) _ _ n
  comm' := by
    rintro i _ rfl
    have hbt' (n : ℤ) : b.f n ≫ t.f n = t.f n ≫ b.f n := by rw [← HomologicalComplex.comp_f, hbt, HomologicalComplex.comp_f]
    simp only [ext_to']
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> simp [shear, hbt'] <;> abel

theorem forward_comp_backward : fwd b a t hab hbt ha' ≫ bwd b a t hab hbt ha' = 𝟙 _ := by
  ext n; simp only [ext_to']; simp [fwd, bwd, shear]

theorem backward_comp_forward : bwd b a t hab hbt ha' ≫ fwd b a t hab hbt ha' = 𝟙 _ := by
  ext n; simp only [ext_to']; simp [fwd, bwd, shear]

def shearIso : mappingCone (map b b (a + t ≫ b) (a + t ≫ b) ha') ≅ mappingCone (map b b a a hab) :=
  ⟨fwd b a t hab hbt ha', bwd b a t hab hbt ha', forward_comp_backward b a t hab hbt ha', backward_comp_forward b a t hab hbt ha'⟩



theorem map_congr' {K L : CochainComplex 𝒞 ℤ} (u : K ⟶ K) (v : L ⟶ L) {F G : K ⟶ L} (h : u ≫ F = F ≫ v) (h' : u ≫ G = G ≫ v) (e : F = G) :
    mappingCone.map u v F F h = mappingCone.map u v G G h' := by subst e; rfl

theorem map_add' {K L : CochainComplex 𝒞 ℤ} (u : K ⟶ K) (v : L ⟶ L) (F G : K ⟶ L) (h : u ≫ F = F ≫ v) (h' : u ≫ G = G ≫ v)
    (h'' : u ≫ (F + G) = (F + G) ≫ v) :
    mappingCone.map u v (F + G) (F + G) h'' = mappingCone.map u v F F h + mappingCone.map u v G G h' := by
  ext n; simp only [ext_to']; simp

omit [HasBinaryBiproducts 𝒞] in
theorem comm_comp {A B D : CochainComplex 𝒞 ℤ} {u : A ⟶ A} {v : B ⟶ B} {w : D ⟶ D} {F : A ⟶ B} {G : B ⟶ D}
    (h1 : u ≫ F = F ≫ v) (h2 : v ≫ G = G ≫ w) : u ≫ (F ≫ G) = (F ≫ G) ≫ w := by
  rw [← Category.assoc, h1, Category.assoc, h2, Category.assoc]

open ArtinAllFields.EF.Sh

variable {ι : Type}

def plift (T : ι → Prop) {X Y : Kos ι 𝒞} (f : X.C ⟶ Y.C) (hf : ∀ m, T m → X.U m ≫ f = f ≫ Y.U m) : ∀ (l : List ι), (∀ m ∈ l, T m) →
    {F : ((Kos.cones l).obj X).C ⟶ ((Kos.cones l).obj Y).C // ∀ m, T m → ((Kos.cones l).obj X).U m ≫ F = F ≫ ((Kos.cones l).obj Y).U m}
  | [], _ => ⟨f, hf⟩
  | k :: l, hl =>
    let F := plift T f hf l (fun m hm => hl m (List.mem_cons_of_mem _ hm))
    ⟨mappingCone.map _ _ F.1 F.1 (F.2 k (hl k List.mem_cons_self)), fun m hm => by
      simp only [Kos.cones, Functor.comp_obj, Kos.cone, ← mappingCone.map_comp, F.2 m hm]⟩

theorem plift_congr (T : ι → Prop) {X Y : Kos ι 𝒞} (f g : X.C ⟶ Y.C) (hf : ∀ m, T m → X.U m ≫ f = f ≫ Y.U m)
    (hg : ∀ m, T m → X.U m ≫ g = g ≫ Y.U m) (e : f = g) (l : List ι) (hl : ∀ m ∈ l, T m) :
    (plift T f hf l hl).1 = (plift T g hg l hl).1 := by subst e; rfl

theorem plift_id (T : ι → Prop) (X : Kos ι 𝒞) (hf : ∀ m, T m → X.U m ≫ 𝟙 X.C = 𝟙 X.C ≫ X.U m) : ∀ (l : List ι) (hl : ∀ m ∈ l, T m),
    (plift T (𝟙 X.C) hf l hl).1 = 𝟙 _
  | [], _ => rfl
  | k :: l, hl => by
    have hl' : ∀ m ∈ l, T m := fun m hm => hl m (List.mem_cons_of_mem _ hm)
    exact (map_congr' _ _ ((plift T (𝟙 X.C) hf l hl').2 k (hl k List.mem_cons_self)) (by simp) (plift_id T X hf l hl')).trans
      (mappingCone.map_id _)

theorem plift_comp (T : ι → Prop) {X Y Z : Kos ι 𝒞} (f : X.C ⟶ Y.C) (g : Y.C ⟶ Z.C) (hf : ∀ m, T m → X.U m ≫ f = f ≫ Y.U m)
    (hg : ∀ m, T m → Y.U m ≫ g = g ≫ Z.U m) (hfg : ∀ m, T m → X.U m ≫ (f ≫ g) = (f ≫ g) ≫ Z.U m) : ∀ (l : List ι) (hl : ∀ m ∈ l, T m),
    (plift T (f ≫ g) hfg l hl).1 = (plift T f hf l hl).1 ≫ (plift T g hg l hl).1
  | [], _ => rfl
  | k :: l, hl => by
    have hk := hl k List.mem_cons_self
    have hl' : ∀ m ∈ l, T m := fun m hm => hl m (List.mem_cons_of_mem _ hm)
    have h1 := (plift T f hf l hl').2 k hk
    have h2 := (plift T g hg l hl').2 k hk
    have h0 := (plift T (f ≫ g) hfg l hl').2 k hk
    exact (map_congr' _ _ h0 (comm_comp h1 h2) (plift_comp T f g hf hg hfg l hl')).trans (mappingCone.map_comp _ _ _ _ _ h1 _ _ h2)

theorem plift_add (T : ι → Prop) {X Y : Kos ι 𝒞} (f g : X.C ⟶ Y.C) (hf : ∀ m, T m → X.U m ≫ f = f ≫ Y.U m)
    (hg : ∀ m, T m → X.U m ≫ g = g ≫ Y.U m) (hfg : ∀ m, T m → X.U m ≫ (f + g) = (f + g) ≫ Y.U m) : ∀ (l : List ι) (hl : ∀ m ∈ l, T m),
    (plift T (f + g) hfg l hl).1 = (plift T f hf l hl).1 + (plift T g hg l hl).1
  | [], _ => rfl
  | k :: l, hl => by
    have hk := hl k List.mem_cons_self
    have hl' : ∀ m ∈ l, T m := fun m hm => hl m (List.mem_cons_of_mem _ hm)
    have h1 := (plift T f hf l hl').2 k hk
    have h2 := (plift T g hg l hl').2 k hk
    have h0 := (plift T (f + g) hfg l hl').2 k hk
    have h3 : ((Kos.cones l).obj X).U k ≫ ((plift T f hf l hl').1 + (plift T g hg l hl').1) =
        ((plift T f hf l hl').1 + (plift T g hg l hl').1) ≫ ((Kos.cones l).obj Y).U k := by
      rw [Preadditive.comp_add, Preadditive.add_comp, h1, h2]
    exact (map_congr' _ _ h0 h3 (plift_add T f g hf hg hfg l hl')).trans (map_add' _ _ _ _ h1 h2 h3)

theorem plift_U (T : ι → Prop) (X : Kos ι 𝒞) (i : ι) (hf : ∀ m, T m → X.U m ≫ X.U i = X.U i ≫ X.U m) : ∀ (l : List ι) (hl : ∀ m ∈ l, T m),
    (plift T (X.U i) hf l hl).1 = ((Kos.cones l).obj X).U i
  | [], _ => rfl
  | k :: l, hl => by
    have hl' : ∀ m ∈ l, T m := fun m hm => hl m (List.mem_cons_of_mem _ hm)
    exact map_congr' _ _ ((plift T (X.U i) hf l hl').2 k (hl k List.mem_cons_self)) (((Kos.cones l).obj X).comm k i) (plift_U T X i hf l hl')



def toC : Kos ι 𝒞 ⥤ CochainComplex 𝒞 ℤ where
  obj := Kos.C
  map := Subtype.val

theorem ec [Fintype ι] {C : CochainComplex 𝒞 ℤ} (U U' : ι → (C ⟶ C)) (hU : ∀ i j, U i ≫ U j = U j ≫ U i)
    (hU' : ∀ i j, U' i ≫ U' j = U' j ≫ U' i) (i k : ι) (hik : i ≠ k) (t : C ⟶ C) (ht : ∀ m, m ≠ i → U m ≫ t = t ≫ U m)
    (jumpPattern_of_ne : ∀ m, m ≠ i → U' m = U m) (hi : U' i = U i + t ≫ U k) :
    Nonempty (kos.obj (⟨C, U, hU⟩ : Kos ι 𝒞) ≅ kos.obj (⟨C, U', hU'⟩ : Kos ι 𝒞)) := by
  classical
  let X : Kos ι 𝒞 := ⟨C, U, hU⟩
  let Y : Kos ι 𝒞 := ⟨C, U', hU'⟩
  let L : List ι := Finset.univ.toList
  let rest := (L.erase i).erase k
  have hnd : L.Nodup := Finset.nodup_toList _
  have hiL : i ∈ L := Finset.mem_toList.2 (Finset.mem_univ _)
  have hkL : k ∈ L.erase i := (List.mem_erase_of_ne hik.symm).2 (Finset.mem_toList.2 (Finset.mem_univ _))
  have hp : L.Perm (i :: k :: rest) := (List.perm_cons_erase hiL).trans (List.Perm.cons i (List.perm_cons_erase hkL))
  obtain ⟨P⟩ := cones_perm (𝒞 := 𝒞) hp
  let T : ι → Prop := (· ≠ i)
  have hrest : ∀ m ∈ rest, T m := fun m hm => ((hnd.mem_erase_iff).1 (List.mem_of_mem_erase hm)).1
  have hXY : ∀ m, T m → X.U m ≫ (𝟙 C : X.C ⟶ Y.C) = (𝟙 C : X.C ⟶ Y.C) ≫ Y.U m := fun m hm => by
    simp [X, Y, jumpPattern_of_ne m hm]
  have hYX : ∀ m, T m → Y.U m ≫ (𝟙 C : Y.C ⟶ X.C) = (𝟙 C : Y.C ⟶ X.C) ≫ X.U m := fun m hm => by
    simp [X, Y, jumpPattern_of_ne m hm]
  let E := plift T (X := X) (Y := Y) (𝟙 C) hXY rest hrest
  let E' := plift T (X := Y) (Y := X) (𝟙 C) hYX rest hrest
  have hEE' : E.1 ≫ E'.1 = 𝟙 _ := by
    rw [← plift_comp T (X := X) (Y := Y) (Z := X) _ _ hXY hYX (fun m hm => by simp [X, Y]) rest hrest]
    exact (plift_congr T (X := X) (Y := X) (𝟙 C ≫ 𝟙 C) (𝟙 C) _ (fun _ _ => by rw [Category.comp_id, Category.id_comp]) (Category.comp_id _) rest hrest).trans (plift_id T X (fun _ _ => by rw [Category.comp_id, Category.id_comp]) rest hrest)
  have hE'E : E'.1 ≫ E.1 = 𝟙 _ := by
    rw [← plift_comp T (X := Y) (Y := X) (Z := Y) _ _ hYX hXY (fun m hm => by simp [X, Y]) rest hrest]
    exact (plift_congr T (X := Y) (Y := Y) (𝟙 C ≫ 𝟙 C) (𝟙 C) _ (fun _ _ => by rw [Category.comp_id, Category.id_comp]) (Category.comp_id _) rest hrest).trans (plift_id T Y (fun _ _ => by rw [Category.comp_id, Category.id_comp]) rest hrest)
  let Ei : ((Kos.cones rest).obj X).C ≅ ((Kos.cones rest).obj Y).C := ⟨E.1, E'.1, hEE', hE'E⟩
  let W := (Kos.cones rest).obj X
  let W' := (Kos.cones rest).obj Y
  have htX : ∀ m, T m → X.U m ≫ t = t ≫ X.U m := ht
  let T0 := plift T (X := X) (Y := X) t htX rest hrest
  have hbt : W.U k ≫ T0.1 = T0.1 ≫ W.U k := T0.2 k hik.symm
  have hk : W.U k ≫ Ei.hom = Ei.hom ≫ W'.U k := E.2 k hik.symm
  have ha' : W.U k ≫ (W.U i + T0.1 ≫ W.U k) = (W.U i + T0.1 ≫ W.U k) ≫ W.U k := by
    rw [Preadditive.comp_add, Preadditive.add_comp, W.comm k i, reassoc_of% hbt, Category.assoc]
  have hA : (W.U i + T0.1 ≫ W.U k) ≫ Ei.hom = Ei.hom ≫ W'.U i := by
    have h1 : ∀ m, T m → Y.U m ≫ Y.U i = Y.U i ≫ Y.U m := fun m _ => hU' m i
    have h2 : ∀ m, T m → X.U m ≫ X.U i = X.U i ≫ X.U m := fun m _ => hU m i
    have h3 : ∀ m, T m → X.U m ≫ X.U k = X.U k ≫ X.U m := fun m _ => hU m k
    have hs1 : ∀ m, T m → X.U m ≫ ((𝟙 C : X.C ⟶ Y.C) ≫ Y.U i) = ((𝟙 C : X.C ⟶ Y.C) ≫ Y.U i) ≫ Y.U m :=
      fun m hm => comm_comp (hXY m hm) (h1 m hm)
    have hs2 : ∀ m, T m → X.U m ≫ (X.U i ≫ (𝟙 C : X.C ⟶ Y.C)) = (X.U i ≫ (𝟙 C : X.C ⟶ Y.C)) ≫ Y.U m :=
      fun m hm => comm_comp (h2 m hm) (hXY m hm)
    have htk : ∀ m, T m → X.U m ≫ (t ≫ X.U k) = (t ≫ X.U k) ≫ X.U m := fun m hm => comm_comp (htX m hm) (h3 m hm)
    have hs3 : ∀ m, T m → X.U m ≫ ((t ≫ X.U k) ≫ (𝟙 C : X.C ⟶ Y.C)) = ((t ≫ X.U k) ≫ (𝟙 C : X.C ⟶ Y.C)) ≫ Y.U m :=
      fun m hm => comm_comp (htk m hm) (hXY m hm)
    have hs23 : ∀ m, T m → X.U m ≫ (X.U i ≫ (𝟙 C : X.C ⟶ Y.C) + (t ≫ X.U k) ≫ (𝟙 C : X.C ⟶ Y.C)) =
        (X.U i ≫ (𝟙 C : X.C ⟶ Y.C) + (t ≫ X.U k) ≫ (𝟙 C : X.C ⟶ Y.C)) ≫ Y.U m := fun m hm => by
      rw [Preadditive.comp_add, Preadditive.add_comp, hs2 m hm, hs3 m hm]
    have e1 : Ei.hom ≫ W'.U i = (plift T (X := X) (Y := Y) _ hs1 rest hrest).1 := by
      rw [plift_comp T (X := X) (Y := Y) (Z := Y) _ _ hXY h1 hs1 rest hrest, plift_U T Y i h1 rest hrest]
    have e2 : (plift T (X := X) (Y := Y) _ hs1 rest hrest).1 = (plift T (X := X) (Y := Y) _ hs23 rest hrest).1 :=
      plift_congr T (X := X) (Y := Y) _ _ _ _ (by simp [X, Y, hi]) rest hrest
    rw [e1, e2, plift_add T (X := X) (Y := Y) _ _ hs2 hs3 hs23 rest hrest, plift_comp T (X := X) (Y := X) (Z := Y) _ _ h2 hXY hs2 rest hrest,
      plift_comp T (X := X) (Y := X) (Z := Y) _ _ htk hXY hs3 rest hrest, plift_comp T (X := X) (Y := X) (Z := X) _ _ htX h3 htk rest hrest, plift_U T X i h2 rest hrest,
      plift_U T X k h3 rest hrest, Preadditive.add_comp, Category.assoc]
  obtain ⟨E2, hE2⟩ := cone_congr Ei hk
  obtain ⟨E3, -⟩ := cone_congr E2 (hE2 _ _ ha' (W'.comm k i) hA)
  exact ⟨toC.mapIso (P.app X) ≪≫ (shearIso (W.U k) (W.U i) T0.1 (W.comm k i) hbt ha').symm ≪≫ E3 ≪≫ toC.mapIso (P.app Y).symm⟩



theorem kos_eq_iso [Fintype ι] {C : CochainComplex 𝒞 ℤ} (U U' : ι → (C ⟶ C)) (hU : ∀ i j, U i ≫ U j = U j ≫ U i)
    (hU' : ∀ i j, U' i ≫ U' j = U' j ≫ U' i) (e : U = U') :
    Nonempty (kos.obj (⟨C, U, hU⟩ : Kos ι 𝒞) ≅ kos.obj (⟨C, U', hU'⟩ : Kos ι 𝒞)) := by
  subst e; exact ⟨Iso.refl _⟩

omit [HasBinaryBiproducts 𝒞] in
theorem kos_of_eq {C : CochainComplex 𝒞 ℤ} (U : ι → (C ⟶ C)) (hU : ∀ i j, U i ≫ U j = U j ≫ U i) :
    Kos.of C U = (⟨C, U, hU⟩ : Kos ι 𝒞) := by
  simp [Kos.of, hU]

section Tri
variable {R : Type} [CommRing R] [Linear R 𝒞]

theorem triangle_iso [Fintype ι] (C : CochainComplex 𝒞 ℤ) (f g : ι → (C ⟶ C)) (c : ι → R) (rank : ι → ℕ) (S : ι → Finset ι)
    (s : ι → ι → (C ⟶ C)) (hf : ∀ i j, f i ≫ f j = f j ≫ f i) (hg : ∀ i j, g i ≫ g j = g j ≫ g i)
    (hfg : ∀ i j, f i ≫ g j = g j ≫ f i) (hsf : ∀ i k j, s i k ≫ f j = f j ≫ s i k) (hsg : ∀ i k j, s i k ≫ g j = g j ≫ s i k)
    (hS : ∀ i, ∀ k ∈ S i, rank i < rank k) (e : ∀ i, f i = c i • g i + ∑ k ∈ S i, s i k ≫ f k)
    (hcg : ∀ i j, (c i • g i) ≫ (c j • g j) = (c j • g j) ≫ (c i • g i)) :
    Nonempty (kos.obj (⟨C, f, hf⟩ : Kos ι 𝒞) ≅ kos.obj (⟨C, fun i => c i • g i, hcg⟩ : Kos ι 𝒞)) := by
  classical
  let P : (C ⟶ C) → Prop := fun y => (∀ j, y ≫ f j = f j ≫ y) ∧ (∀ j, y ≫ g j = g j ≫ y) ∧ (∀ a b, y ≫ s a b = s a b ≫ y)
  have Pf : ∀ m, P (f m) := fun m => ⟨fun j => hf m j, fun j => hfg m j, fun a b => (hsf a b m).symm⟩
  have Pg : ∀ m, P (c m • g m) := fun m => ⟨fun j => by rw [Linear.smul_comp, Linear.comp_smul, ← hfg j m],
    fun j => by rw [Linear.smul_comp, Linear.comp_smul, hg m j], fun a b => by rw [Linear.smul_comp, Linear.comp_smul, hsg a b m]⟩
  let V : Finset ι → ι → (C ⟶ C) := fun Q m => if m ∈ Q then f m else c m • g m
  have PV : ∀ Q m, P (V Q m) := fun Q m => by
    by_cases h : m ∈ Q
    · simp only [V, if_pos h]; exact Pf m
    · simp only [V, if_neg h]; exact Pg m
  have PVf : ∀ Q m j, V Q m ≫ f j = f j ≫ V Q m := fun Q m j => (PV Q m).1 j
  have PVg : ∀ Q m j, V Q m ≫ (c j • g j) = (c j • g j) ≫ V Q m := fun Q m j => by
    rw [Linear.comp_smul, Linear.smul_comp, (PV Q m).2.1 j]
  have hV : ∀ Q a b, V Q a ≫ V Q b = V Q b ≫ V Q a := fun Q a b => by
    by_cases h : b ∈ Q
    · have : V Q b = f b := if_pos h
      rw [this, PVf]
    · have : V Q b = c b • g b := if_neg h
      rw [this, PVg]
  let x : ι → Finset ι → (C ⟶ C) := fun i S' => f i - ∑ k ∈ S', s i k ≫ f k
  have hx : ∀ i S' y, P y → y ≫ x i S' = x i S' ≫ y := fun i S' y hy => by
    simp only [x, Preadditive.comp_sub, Preadditive.sub_comp, Preadditive.comp_sum, Preadditive.sum_comp, Category.assoc]
    rw [hy.1 i]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Category.assoc, hy.2.2 i k, Category.assoc, hy.1 k]
  have hUx : ∀ Q i S', ∀ a b, Function.update (V Q) i (x i S') a ≫ Function.update (V Q) i (x i S') b =
      Function.update (V Q) i (x i S') b ≫ Function.update (V Q) i (x i S') a := fun Q i S' a b => by
    by_cases ha : a = i <;> by_cases hb : b = i
    · subst ha; subst hb; rfl
    · subst ha; rw [Function.update_self, Function.update_of_ne hb]; exact (hx _ S' _ (PV Q b)).symm
    · subst hb; rw [Function.update_self, Function.update_of_ne ha]; exact hx _ S' _ (PV Q a)
    · rw [Function.update_of_ne ha, Function.update_of_ne hb]; exact hV Q a b
  have step : ∀ Q i, i ∈ Q → (∀ k ∈ S i, k ∈ Q) →
      Nonempty (kos.obj (⟨C, V Q, hV Q⟩ : Kos ι 𝒞) ≅ kos.obj (⟨C, V (Q.erase i), hV (Q.erase i)⟩ : Kos ι 𝒞)) := by
    intro Q i hi hSQ
    have hVi : V Q i = f i := if_pos hi
    have part : ∀ S' ⊆ S i, Nonempty (kos.obj (⟨C, V Q, hV Q⟩ : Kos ι 𝒞) ≅
        kos.obj (⟨C, Function.update (V Q) i (x i S'), hUx Q i S'⟩ : Kos ι 𝒞)) := by
      intro S'
      induction S' using Finset.induction_on with
      | empty =>
        intro _
        refine kos_eq_iso _ _ _ _ ?_
        funext m
        by_cases hm : m = i
        · subst hm; simp [x, hVi]
        · rw [Function.update_of_ne hm]
      | insert k S' hk ih =>
        intro hsub
        obtain ⟨I⟩ := ih ((Finset.subset_insert k S').trans hsub)
        have hkS : k ∈ S i := hsub (Finset.mem_insert_self k S')
        have hki : i ≠ k := fun h => by have := hS i k hkS; rw [h] at this; exact lt_irrefl _ this
        have hVk : V Q k = f k := if_pos (hSQ k hkS)
        obtain ⟨J⟩ := ec (Function.update (V Q) i (x i S')) (Function.update (V Q) i (x i (insert k S'))) (hUx Q i S')
          (hUx Q i (insert k S')) i k hki (-s i k)
          (fun m hm => by rw [Function.update_of_ne hm, Preadditive.comp_neg, Preadditive.neg_comp, (PV Q m).2.2 i k])
          (fun m hm => by rw [Function.update_of_ne hm, Function.update_of_ne hm])
          (by
            rw [Function.update_self, Function.update_self, Function.update_of_ne hki.symm, hVk]
            simp only [x, Finset.sum_insert hk, Preadditive.neg_comp]
            abel)
        exact ⟨I ≪≫ J⟩
    obtain ⟨I⟩ := part (S i) (subset_refl _)
    refine ⟨I ≪≫ (kos_eq_iso _ _ _ _ ?_).some⟩
    funext m
    by_cases hm : m = i
    · subst hm
      have : x m (S m) = c m • g m := by simp only [x]; rw [e m]; abel
      rw [Function.update_self, this]
      simp [V]
    · rw [Function.update_of_ne hm]
      simp [V, Finset.mem_erase, hm]
  let closed : Finset ι → Prop := fun Q => ∀ a ∈ Q, ∀ b, rank a < rank b → b ∈ Q
  have main : ∀ n, ∀ Q : Finset ι, Q.card = n → closed Q →
      Nonempty (kos.obj (⟨C, V Q, hV Q⟩ : Kos ι 𝒞) ≅ kos.obj (⟨C, V ∅, hV ∅⟩ : Kos ι 𝒞)) := by
    intro n
    induction n with
    | zero =>
      intro Q hQ _
      rw [Finset.card_eq_zero] at hQ
      subst hQ
      exact ⟨Iso.refl _⟩
    | succ n ih =>
      intro Q hQ hcl
      have hne : Q.Nonempty := Finset.card_pos.1 (by omega)
      obtain ⟨i, hi, hmin⟩ := Finset.exists_min_image Q rank hne
      obtain ⟨I⟩ := step Q i hi (fun k hk => hcl i hi k (hS i k hk))
      have hcl' : closed (Q.erase i) := fun a ha b hab => by
        have haQ := Finset.mem_of_mem_erase ha
        refine Finset.mem_erase.2 ⟨fun hb => ?_, hcl a haQ b hab⟩
        subst hb
        exact absurd (hmin a haQ) (not_le.2 hab)
      obtain ⟨J⟩ := ih (Q.erase i) (by rw [Finset.card_erase_of_mem hi, hQ]; rfl) hcl'
      exact ⟨I ≪≫ J⟩
  obtain ⟨I⟩ := main _ Finset.univ rfl (fun _ _ b _ => Finset.mem_univ b)
  obtain ⟨A⟩ := kos_eq_iso f (V Finset.univ) hf (hV _) (by funext m; simp [V])
  obtain ⟨B⟩ := kos_eq_iso (V ∅) (fun i => c i • g i) (hV _) hcg (by funext m; simp [V])
  exact ⟨A ≪≫ I ≪≫ B⟩

theorem kos_triangle_core [Fintype ι] (C : CochainComplex 𝒞 ℤ) (f g : ι → (C ⟶ C)) (c : ι → R) (rank : ι → ℕ) (S : ι → Finset ι)
    (s : ι → ι → (C ⟶ C)) (hf : ∀ i j, f i ≫ f j = f j ≫ f i) (hg : ∀ i j, g i ≫ g j = g j ≫ g i)
    (hfg : ∀ i j, f i ≫ g j = g j ≫ f i) (hsf : ∀ i k j, s i k ≫ f j = f j ≫ s i k) (hsg : ∀ i k j, s i k ≫ g j = g j ≫ s i k)
    (hS : ∀ i, ∀ k ∈ S i, rank i < rank k) (e : ∀ i, f i = c i • g i + ∑ k ∈ S i, s i k ≫ f k) :
    ∃ (F : kos.obj (Kos.of C f) ⟶ kos.obj (Kos.of C g)) (G : kos.obj (Kos.of C g) ⟶ kos.obj (Kos.of C f)),
      F ≫ G = (∏ i, c i) • 𝟙 _ ∧ G ≫ F = (∏ i, c i) • 𝟙 _ := by
  have hcg : ∀ i j, (c i • g i) ≫ (c j • g j) = (c j • g j) ≫ (c i • g i) := fun i j => by
    rw [Linear.smul_comp, Linear.comp_smul, Linear.smul_comp, Linear.comp_smul, hg i j, smul_smul, smul_smul, mul_comm]
  obtain ⟨I⟩ := triangle_iso C f g c rank S s hf hg hfg hsf hsg hS e hcg
  have eS : ArtinAllFieldsProofs.KoszulPermutation.kosSmul (⟨C, g, hg⟩ : Kos ι 𝒞) c = ⟨C, fun i => c i • g i, hcg⟩ := kos_of_eq _ hcg
  have hsm := ArtinAllFieldsProofs.KoszulPermutation.kos_smul_isog (⟨C, g, hg⟩ : Kos ι 𝒞) c
  rw [eS] at hsm
  obtain ⟨F1, G1, h1, h2⟩ := hsm
  rw [kos_of_eq f hf, kos_of_eq g hg]
  refine ⟨I.hom ≫ F1, G1 ≫ I.inv, ?_, ?_⟩
  · rw [Category.assoc, reassoc_of% h1, Linear.smul_comp, Category.id_comp, Linear.comp_smul, Iso.hom_inv_id]
  · rw [Category.assoc, Iso.inv_hom_id_assoc, h2]

end Tri


end ArtinAllFieldsProofs.KoszulPermutation.KosTriK
