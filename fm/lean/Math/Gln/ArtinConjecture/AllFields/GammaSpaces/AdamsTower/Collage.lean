import Gln.ArtinConjecture.AllFields.GammaSpaces.SphericalLifts.DerivedCategory
open CategoryTheory Limits
noncomputable section
namespace ArtinAllFields.GammaSpaceModel.AdamsTower
open Ch ArtinAllFields.SphereSpectrum
set_option backward.isDefEq.respectTransparency false

variable {p : ℕ} {I J : Type} [SmallCategory I] [SmallCategory J]

inductive Col (u : I ⥤ J) : Type | l (j : J) | r (i : I)

namespace Col
variable {u : I ⥤ J}

inductive Hom : Col u → Col u → Type
  | ll {j j'} (f : j ⟶ j') : Hom (l j) (l j')
  | lr {j i} (f : j ⟶ u.obj i) : Hom (l j) (r i)
  | rr {i i'} (f : i ⟶ i') : Hom (r i) (r i')

def Hom.id : ∀ k : Col u, Hom k k | l j => .ll (𝟙 j) | r i => .rr (𝟙 i)

def Hom.comp : ∀ {a b c : Col u}, Hom a b → Hom b c → Hom a c
  | _, _, _, .ll f, .ll g => .ll (f ≫ g)
  | _, _, _, .ll f, .lr g => .lr (f ≫ g)
  | _, _, _, .lr f, .rr g => .lr (f ≫ u.map g)
  | _, _, _, .rr f, .rr g => .rr (f ≫ g)

instance : SmallCategory (Col u) where
  Hom := Hom
  id := Hom.id
  comp := Hom.comp
  id_comp f := by cases f <;> simp [Hom.id, Hom.comp]
  comp_id f := by cases f <;> simp [Hom.id, Hom.comp]
  assoc f g h := by cases f <;> cases g <;> cases h <;> simp [Hom.comp]

variable (u)
abbrev inl : J ⥤ Col u := { obj := l, map := Hom.ll, map_id _ := rfl, map_comp _ _ := rfl }
abbrev inr : I ⥤ Col u := { obj := r, map := Hom.rr, map_id _ := rfl, map_comp _ _ := rfl }

def edge : u ⋙ inl u ⟶ inr u where
  app _ := Hom.lr (𝟙 _)
  naturality _ _ _ := congrArg Hom.lr ((Category.comp_id _).trans (Category.id_comp _).symm)

variable {u}
lemma induct {P : ∀ {a b : Col u}, (a ⟶ b) → Prop} (hl : ∀ {j j'} (f : j ⟶ j'), P ((inl u).map f))
    (hr : ∀ {i i'} (f : i ⟶ i'), P ((inr u).map f)) (he : ∀ i, P ((edge u).app i))
    (hc : ∀ {a b c} (f : a ⟶ b) (g : b ⟶ c), P f → P g → P (f ≫ g)) {a b} (f : a ⟶ b) : P f := by
  rcases f with f | f | f
  · exact hl f
  · rw [← Category.comp_id f]; exact hc _ _ (hl f) (he _)
  · exact hr f

section
variable {C : Type*} [Category* C]

def glueObj (X : J ⥤ C) (U : I ⥤ C) : Col u → C | l j => X.obj j | r i => U.obj i

def glueMap {X : J ⥤ C} {U : I ⥤ C} (c : u ⋙ X ⟶ U) : ∀ {a b : Col u}, Hom a b → (glueObj X U a ⟶ glueObj X U b)
  | _, _, .ll f => X.map f
  | _, _, .lr f => X.map f ≫ c.app _
  | _, _, .rr f => U.map f

def glue {X : J ⥤ C} {U : I ⥤ C} (c : u ⋙ X ⟶ U) : Col u ⥤ C where
  obj := glueObj X U
  map := glueMap c
  map_id := by rintro (j | i); exacts [X.map_id j, U.map_id i]
  map_comp f g := by
    change glueMap c (Hom.comp f g) = _
    rcases f with f | f | f <;> rcases g with g | g | g <;> simp [Hom.comp, glueMap, ← c.naturality]

lemma glue_edge {X : J ⥤ C} {U : I ⥤ C} (c : u ⋙ X ⟶ U) (i : I) : (glue c).map ((edge u).app i) = c.app i := by
  change X.map (𝟙 _) ≫ _ = _
  simp

def natMk {A B : Col u ⥤ C} (f : inl u ⋙ A ⟶ inl u ⋙ B) (g : inr u ⋙ A ⟶ inr u ⋙ B)
    (h : ∀ i, A.map ((edge u).app i) ≫ g.app i = f.app (u.obj i) ≫ B.map ((edge u).app i)) : A ⟶ B where
  app k := k.rec f.app g.app
  naturality _ _ φ := by
    induction φ using induct with
    | hl φ => exact f.naturality φ
    | hr φ => exact g.naturality φ
    | he i => exact h i
    | hc φ ψ a b => rw [A.map_comp, B.map_comp, Category.assoc, b, reassoc_of% a]
end

variable (u) in
def proj : Col u ⥤ J := glue (X := 𝟭 J) (U := u) (𝟙 u)

lemma isNat_mk {A B : Cx p (Col u)} {e : ℤ} (f : ∀ k, A.M k → B.M k)
    (hl : IsNat (𝟭 J) (A.comap (inl u)) (B.comap (inl u)) e fun j => f (l j))
    (hr : IsNat (𝟭 I) (A.comap (inr u)) (B.comap (inr u)) e fun i => f (r i))
    (he : ∀ i x, f _ (A.map ((edge u).app i) x) = B.map ((edge u).app i) (f _ x)) : IsNat (𝟭 _) A B e f where
  add := Col.rec hl.add hr.add
  deg := Col.rec hl.deg hr.deg
  nat := induct (P := fun φ => ∀ x, f _ (A.map φ x) = B.map φ (f _ x)) hl.nat hr.nat he fun φ ψ a b x => by
    rw [A.map_comp, B.map_comp, b, a]

def str (N : Cx p (Col u)) : (N.comap (inl u)).comap u ⟶ N.comap (inr u) :=
  ⟨fun i => N.map ((edge u).app i), ⟨fun _ => map_add _, fun _ => (N.isHom _).deg, fun φ x =>
    (N.map_comp _ _ x).symm.trans ((congrArg (N.map · x) ((edge u).naturality φ)).trans (N.map_comp _ _ x))⟩, fun _ => (N.isHom _).comm⟩

section
variable {T : Cx p J} {N : Cx p (Col u)}

lemma proj_edge (i : I) (x : T.M (u.obj i)) : (T.comap (proj u)).map ((edge u).app i) x = x :=
  (congrArg (T.map · x) (glue_edge (X := 𝟭 J) (U := u) (𝟙 u) i)).trans (T.map_id _ x)

def collageExtendLeft (g : ∀ j, T.M j → N.M (l j)) : ∀ k, (T.comap (proj u)).M k → N.M k := Col.rec g fun i x => (str N).fn i (g _ x)

lemma isNat_collageExtendLeft {e g} (h : IsNat (𝟭 J) T (N.comap (inl u)) e g) : IsNat (𝟭 _) (T.comap (proj u)) N e (collageExtendLeft g) :=
  isNat_mk _ h (SphericalLifts.nat_comp (X := T.comap u) (Y := (N.comap (inl u)).comap u) (n := e) (e := e) (f := fun i => g (u.obj i))
    ⟨fun _ => h.add _, fun _ => h.deg _, fun φ => h.nat (u.map φ)⟩ (str N).2.1) fun i x => congrArg (collageExtendLeft g (r i)) (proj_edge i x)

def collageDescLeft (g : T ⟶ N.comap (inl u)) : T.comap (proj u) ⟶ N :=
  ⟨collageExtendLeft g.fn, isNat_collageExtendLeft g.2.1, Col.rec g.2.2 ((comapF p u).map g ≫ str N).2.2⟩

lemma collageDescLeft_surjective (f : T.comap (proj u) ⟶ N) : ∃ g, collageDescLeft g = f :=
  ⟨(comapF p (inl u)).map f, complexHomMk_ext <| Col.rec (fun _ _ => rfl) fun i x =>
    (f.2.nat ((edge u).app i) x).symm.trans (congrArg (f.fn (r i)) (proj_edge i x))⟩

lemma null_collageDescLeft_sub {f g : T ⟶ N.comap (inl u)} (h : Null (𝟭 J) T (N.comap (inl u)) 0 fun j x => f.fn j x - g.fn j x) :
    Null (𝟭 _) (T.comap (proj u)) N 0 fun k x => (collageDescLeft f).fn k x - (collageDescLeft g).fn k x := by
  obtain ⟨s, hs, e⟩ := h
  refine ⟨collageExtendLeft s, isNat_collageExtendLeft hs, Col.rec e fun i x => ?_⟩
  have := congrArg (N.map ((edge u).app i)) (e (u.obj i) x)
  rw [map_sub, map_add] at this
  exact this.trans (congrArg (· + _) ((N.isHom ((edge u).app i)).comm _).symm)

lemma bijective_lc {R M α β : Type} [CommRing R] [AddCommGroup M] [Module R M] {v : α → M} {w : β → M}
    (h : Function.Bijective (Finsupp.linearCombination R v)) (e : α → β) (he : e.Surjective) (hw : ∀ a, w (e a) = v a) :
    Function.Bijective (Finsupp.linearCombination R w) := by
  obtain rfl : w ∘ e = v := funext hw
  rw [Finsupp.linearCombination_comp, LinearMap.coe_comp] at h
  exact ⟨h.1.of_comp_right (Finsupp.mapDomain_surjective he), h.2.of_comp⟩

lemma free_proj (h : T.Free) : (T.comap (proj u)).Free := by
  obtain ⟨B, o, x, hd, hb⟩ := h
  refine ⟨B, fun b => l (o b), x, hd, ?_⟩
  rintro (j | i)
  · exact bijective_lc (hb j) (fun s => ⟨s.1, Hom.ll s.2⟩) (by rintro ⟨b, ⟨f⟩⟩; exact ⟨⟨b, f⟩, rfl⟩) fun _ => rfl
  · exact bijective_lc (hb (u.obj i)) (fun s => ⟨s.1, Hom.lr s.2⟩) (by rintro ⟨b, _ | f⟩; exact ⟨⟨b, f⟩, rfl⟩)
      fun s => congrArg (T.map · (x s.1)) (Category.comp_id s.2)
end

def zM (S : Cx p I) : Col u → Type | l _ => PUnit | r i => S.M i
instance zGrp (S : Cx p I) : ∀ k : Col u, AddCommGroup (zM S k) | l _ => PUnit.addCommGroup | r i => S.grp i
instance zMod (S : Cx p I) : ∀ k : Col u, Module (ZMod p) (zM S k) | l _ => PUnit.module | r i => S.mod i
instance zDG (S : Cx p I) : ∀ k : Col u, DifferentialGrading (zM S k) | l _ => ⟨0, fun _ => ⊥⟩ | r i => S.dg i

def zMap (S : Cx p I) : ∀ {a b : Col u}, Hom a b → (zM S a →+ zM S b)
  | _, _, .ll _ => 0
  | _, _, .lr _ => 0
  | _, _, .rr f => S.map f

variable (u) in
lemma exists_zeroExt (S : Cx p I) : ∃ A : Cx p (Col u), (∀ j (x : A.M (l j)), x = 0) ∧ A.comap (inr u) = S := by
  let _ : DifferentialGrading PUnit := ⟨0, fun _ => ⊥⟩
  have z : IsDifferentialGraded (ZMod p) PUnit := ⟨fun _ _ => rfl, fun _ _ _ h => h, fun _ => rfl, fun h => h,
    ⟨fun _ _ _ => DFinsupp.ext fun _ => Subtype.ext rfl, fun _ => ⟨0, rfl⟩⟩, fun _ _ => rfl⟩
  refine ⟨⟨zM S, ?_, zMap S, ?_, ?_, ?_⟩, fun _ _ => rfl, rfl⟩
  · rintro (j | i)
    exacts [z, S.isDG i]
  · rintro _ _ (f | f | f)
    exacts [IsHom.zero, IsHom.zero, S.isHom f]
  · rintro (j | i) x
    exacts [rfl, S.map_id i x]
  · rintro _ _ _ (f | f | f) (g | g | g) x
    exacts [rfl, rfl, (map_zero (S.map g)).symm, S.map_comp f g x]

variable {A N : Cx p (Col u)} (hA : ∀ j (x : A.M (l j)), x = 0)

def collageExtendRight (g : ∀ i, A.M (r i) → N.M (r i)) : ∀ k, A.M k → N.M k := Col.rec (fun _ _ => 0) g

include hA
lemma isNat_collageExtendRight {e g} (h : IsNat (𝟭 I) (A.comap (inr u)) (N.comap (inr u)) e g) : IsNat (𝟭 _) A N e (collageExtendRight g) :=
  isNat_mk _ ⟨fun _ _ _ => (add_zero _).symm, fun _ _ _ _ => zero_mem _, fun _ _ => (map_zero _).symm⟩ h fun i x => by
    rw [hA _ x, map_zero]
    exact (SphericalLifts.lm h i).map_zero.trans (map_zero _).symm

def collageDescRight (g : A.comap (inr u) ⟶ N.comap (inr u)) : A ⟶ N := ⟨collageExtendRight g.fn, isNat_collageExtendRight hA g.2.1, Col.rec (fun _ _ => map_zero _) g.2.2⟩

lemma null_of_inr (f g : A ⟶ N) (h : Null (𝟭 I) (A.comap (inr u)) (N.comap (inr u)) 0 fun i x => f.fn (r i) x - g.fn (r i) x) :
    Null (𝟭 _) A N 0 fun k x => f.fn k x - g.fn k x := by
  obtain ⟨s, hs, e⟩ := h
  refine ⟨collageExtendRight s, isNat_collageExtendRight hA hs, Col.rec (fun j x => ?_) e⟩
  change SphericalLifts.lm f.2.1 _ x - SphericalLifts.lm g.2.1 _ x = d 0 + 0
  simp [hA j x]

lemma free_of_inr (h : (A.comap (inr u)).Free) : A.Free := by
  obtain ⟨B, o, x, hd, hb⟩ := h
  refine ⟨B, fun b => r (o b), x, hd, ?_⟩
  rintro (j | i)
  · exact ⟨fun _ _ _ => Finsupp.ext (by rintro ⟨b, ⟨⟩⟩), fun y => ⟨0, (hA _ _).trans (hA _ _).symm⟩⟩
  · exact bijective_lc (hb i) (fun s => ⟨s.1, Hom.rr s.2⟩) (by rintro ⟨b, _ | _ | f⟩; exact ⟨⟨b, f⟩, rfl⟩) fun _ => rfl

end Col
end ArtinAllFields.GammaSpaceModel.AdamsTower
