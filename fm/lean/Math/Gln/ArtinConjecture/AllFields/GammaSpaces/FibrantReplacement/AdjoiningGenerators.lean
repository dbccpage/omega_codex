import Gln.ArtinConjecture.AllFields.GammaSpaces.Foundations.Operations
set_option backward.isDefEq.respectTransparency false
open CategoryTheory Limits Simplicial Opposite
noncomputable section
namespace ArtinAllFields.GammaSpaceModel.FibrantReplacement

structure Dat : Type 1 where
  G : GrpCat.{0}
  C : Type
  rel : C → G → Prop

namespace Dat
@[ext] structure Hom (D E : Dat) : Type where
  g : D.G ⟶ E.G
  c : D.C → E.C
  rel : ∀ x y, D.rel x y → E.rel (c x) (g y)

instance instCategory : Category.{0} Dat where
  Hom := Hom
  id _ := ⟨𝟙 _, id, fun _ _ h => h⟩
  comp f g := ⟨f.g ≫ g.g, g.c ∘ f.c, fun _ _ h => g.rel _ _ (f.rel _ _ h)⟩
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

lemma hom_ext {D E : Dat} {f g : D ⟶ E} (h : f.g = g.g) (h' : ∀ x, f.c x = g.c x) : f = g := Hom.ext h (funext h')

variable (D : Dat) {H : Type} [Group H]
abbrev N : Subgroup (Monoid.Coprod D.G (FreeGroup D.C)) :=
  Subgroup.normalClosure {z | ∃ x y, D.rel x y ∧ z = Monoid.Coprod.inr (FreeGroup.of x) / Monoid.Coprod.inl y}
def P : Type := _ ⧸ D.N
instance : Group D.P := QuotientGroup.Quotient.group D.N
def inl : D.G →* D.P := (QuotientGroup.mk' D.N).comp Monoid.Coprod.inl
def gen (x : D.C) : D.P := QuotientGroup.mk' D.N (Monoid.Coprod.inr (FreeGroup.of x))
lemma gen_eq {x y} (h : D.rel x y) : D.gen x = D.inl y :=
  (QuotientGroup.eq_iff_div_mem (N := D.N)).2 (Subgroup.subset_normalClosure ⟨x, y, h, rfl⟩)
def lift (f : D.G →* H) (c : D.C → H) (h : ∀ x y, D.rel x y → c x = f y) : D.P →* H :=
  QuotientGroup.lift D.N (Monoid.Coprod.lift f (FreeGroup.lift c)) <| Subgroup.normalClosure_le_normal <| by
    rintro _ ⟨x, y, e, rfl⟩
    simp [h x y e]
@[simp] lemma lift_inl (f : D.G →* H) (c h y) : D.lift f c h (D.inl y) = f y := rfl
@[simp] lemma lift_gen (f : D.G →* H) (c h x) : D.lift f c h (D.gen x) = c x := FreeGroup.lift_apply_of
lemma ext {f g : D.P →* H} (h : ∀ y, f (D.inl y) = g (D.inl y)) (h' : ∀ x, f (D.gen x) = g (D.gen x)) : f = g :=
  QuotientGroup.monoidHom_ext D.N (Monoid.Coprod.hom_ext (MonoidHom.ext h) (FreeGroup.ext_hom _ _ h'))

lemma ind {p : D.P → Prop} (inl : ∀ y, p (D.inl y)) (gen : ∀ x, p (D.gen x)) (mul : ∀ a b, p a → p b → p (a * b))
    (inv : ∀ a, p a → p a⁻¹) (z : D.P) : p z := by
  let S : Subgroup D.P := ⟨⟨⟨{z | p z}, mul _ _⟩, by simpa using inl 1⟩, inv _⟩
  let l : D.P →* S := D.lift (D.inl.codRestrict S inl) (fun x => ⟨_, gen x⟩) fun _ _ h => Subtype.ext (D.gen_eq h)
  have : S.subtype.comp l = .id _ := D.ext (fun _ => rfl) (fun _ => by simp [l])
  have e : (l z).1 = z := DFunLike.congr_fun this z
  exact e ▸ (l z).2

lemma inl_surjective (h : ∀ x, D.rel x 1) : Function.Surjective D.inl :=
  D.ind (p := (· ∈ D.inl.range)) (fun y => ⟨y, rfl⟩) (fun x => ⟨1, (D.gen_eq (h x)).symm⟩) (fun _ _ => mul_mem) fun _ => inv_mem

lemma inl_injective (h : ∀ x y, D.rel x y → y = 1) : Function.Injective D.inl :=
  Function.LeftInverse.injective (g := D.lift (.id _) 1 fun x y e => (h x y e).symm) fun _ => rfl

variable {D} {E : Dat}
def map (f : D ⟶ E) : D.P →* E.P := D.lift (E.inl.comp f.g.hom) (fun x => E.gen (f.c x)) fun _ _ h => E.gen_eq (f.rel _ _ h)
@[simp] lemma map_inl (f : D ⟶ E) (y) : map f (D.inl y) = E.inl (f.g y) := rfl
@[simp] lemma map_gen (f : D ⟶ E) (x) : map f (D.gen x) = E.gen (f.c x) := D.lift_gen ..

def grp : Dat ⥤ GrpCat.{0} where
  obj D := .of D.P
  map f := GrpCat.ofHom (map f)
  map_id D := GrpCat.hom_ext (D.ext (fun _ => rfl) (map_gen (𝟙 D)))
  map_comp {D _ _} f g := GrpCat.hom_ext (D.ext (fun _ => rfl) fun x => by
    show map (f ≫ g) (D.gen x) = map g (map f (D.gen x))
    rw [map_gen, map_gen, map_gen]; rfl)

abbrev gammaGroupOfData : SimplicialObject (FinPt ⥤ Dat) ⥤ SimplicialGammaGroup :=
  (Functor.whiskeringRight _ _ _).obj ((Functor.whiskeringRight _ _ _).obj grp)
end Dat

open FinPt
variable {K L M K' L' : FinPt}
def il (K L : FinPt) : K ⟶ wedge K L := hom fun k => some (.inl k)
def ir (K L : FinPt) : L ⟶ wedge K L := hom fun k => some (.inr k)
def wedgeDesc (f : K ⟶ M) (g : L ⟶ M) : wedge K L ⟶ M := hom (Sum.elim f.fn g.fn)
@[reassoc (attr := simp)] lemma il_comp_wedgeDesc (f : K ⟶ M) (g : L ⟶ M) : il K L ≫ wedgeDesc f g = f := rfl
@[reassoc (attr := simp)] lemma ir_comp_wedgeDesc (f : K ⟶ M) (g : L ⟶ M) : ir K L ≫ wedgeDesc f g = g := rfl
@[reassoc (attr := simp)] lemma wedgeInl_projLeft : il K L ≫ prl K L = 𝟙 _ := rfl
@[reassoc (attr := simp)] lemma wedgeInr_projRight : ir K L ≫ prr K L = 𝟙 _ := rfl
@[reassoc (attr := simp)] lemma wedgeInl_projRight : il K L ≫ prr K L = null _ _ := rfl
@[reassoc (attr := simp)] lemma wedgeInr_projLeft : ir K L ≫ prl K L = null _ _ := rfl
lemma null_comp (f : L ⟶ M) : null K L ≫ f = null _ _ := rfl
lemma comp_null (f : K ⟶ L) : f ≫ null L M = null _ _ := FinPt.hom_ext fun k => by simp [null]
lemma wedge_hom_ext {f g : wedge K L ⟶ M} (h : il K L ≫ f = il K L ≫ g) (h' : ir K L ≫ f = ir K L ≫ g) : f = g :=
  FinPt.hom_ext (Sum.rec (fun k => congrArg (·.fn k) h) fun k => congrArg (·.fn k) h')
def wedgeMap₂ (f : K ⟶ K') (g : L ⟶ L') : wedge K L ⟶ wedge K' L' := wedgeDesc (f ≫ il _ _) (g ≫ ir _ _)
abbrev fld (K : FinPt) : wedge K K ⟶ K := wedgeDesc (𝟙 _) (𝟙 _)
lemma wmap_comp_prl (f : K ⟶ K') (g : L ⟶ L') : wedgeMap₂ f g ≫ prl _ _ = prl _ _ ≫ f := by
  apply wedge_hom_ext <;> simp [wedgeMap₂, FibrantReplacement.null_comp, FibrantReplacement.comp_null]
lemma wmap_comp_prr (f : K ⟶ K') (g : L ⟶ L') : wedgeMap₂ f g ≫ prr _ _ = prr _ _ ≫ g := by
  apply wedge_hom_ext <;> simp [wedgeMap₂, FibrantReplacement.null_comp, FibrantReplacement.comp_null]
lemma wmap_comp_fld (f : K ⟶ L) : wedgeMap₂ f f ≫ fld _ = fld _ ≫ f := by apply wedge_hom_ext <;> simp [wedgeMap₂]
lemma wedgeMap_id : wedgeMap₂ (𝟙 K) (𝟙 L) = 𝟙 _ := wedge_hom_ext rfl rfl
lemma wedgeMap_comp {K'' L''} (f : K ⟶ K') (g : L ⟶ L') (f' : K' ⟶ K'') (g' : L' ⟶ L'') :
    wedgeMap₂ (f ≫ f') (g ≫ g') = wedgeMap₂ f g ≫ wedgeMap₂ f' g' := by apply wedge_hom_ext <;> simp [wedgeMap₂]

lemma mm (G : FinPt ⥤ GrpCat.{0}) (f : K ⟶ L) (g : L ⟶ M) (x) : G.map g (G.map f x) = G.map (f ≫ g) x := by
  rw [G.map_comp]; rfl
lemma mid (G : FinPt ⥤ GrpCat.{0}) (x) : G.map (𝟙 K) x = x := by rw [G.map_id]; rfl
lemma nat {G G' : FinPt ⥤ GrpCat.{0}} (φ : G ⟶ G') (f : K ⟶ L) (x) : φ.app L (G.map f x) = G'.map f (φ.app K x) :=
  ConcreteCategory.congr_hom (φ.naturality f) x

@[ext] structure CrossEffectMap (G : SimplicialGammaGroup) (S : SSet.{0}) (K L : FinPt) : Type where
  x : ∀ m, S.obj m → (G.obj m).obj (wedge K L)
  hx : ∀ m m' (θ : m ⟶ m') s, x m' (S.map θ s) = (G.map θ).app _ (x m s)
  hl : ∀ m s, (G.obj m).map (prl K L) (x m s) = 1
  hr : ∀ m s, (G.obj m).map (prr K L) (x m s) = 1

namespace CrossEffectMap
variable {G G' : SimplicialGammaGroup} {S : SSet.{0}}
def Triv (c : CrossEffectMap G S K L) : Prop := ∀ m s, c.x m s = 1
def map (f : K ⟶ K') (g : L ⟶ L') (c : CrossEffectMap G S K L) : CrossEffectMap G S K' L' where
  x m s := (G.obj m).map (wedgeMap₂ f g) (c.x m s)
  hx m m' θ s := by rw [c.hx, nat]
  hl m s := by rw [mm, wmap_comp_prl, ← mm, c.hl, map_one]
  hr m s := by rw [mm, wmap_comp_prr, ← mm, c.hr, map_one]
def push (φ : G ⟶ G') (c : CrossEffectMap G S K L) : CrossEffectMap G' S K L where
  x m s := (φ.app m).app _ (c.x m s)
  hx m m' θ s := by rw [c.hx]; exact ConcreteCategory.congr_hom (NatTrans.congr_app (φ.naturality θ) _) _
  hl m s := by rw [← nat, c.hl, map_one]
  hr m s := by rw [← nat, c.hr, map_one]
lemma map_id (c : CrossEffectMap G S K L) : c.map (𝟙 _) (𝟙 _) = c := by ext m s; simp only [map, wedgeMap_id, mid]
lemma map_comp {K'' L''} (f : K ⟶ K') (g : L ⟶ L') (f' : K' ⟶ K'') (g' : L' ⟶ L'') (c : CrossEffectMap G S K L) :
    c.map (f ≫ f') (g ≫ g') = (c.map f g).map f' g' := by ext m s; simp only [map, wedgeMap_comp, mm]
lemma push_map (φ : G ⟶ G') (f : K ⟶ K') (g : L ⟶ L') (c : CrossEffectMap G S K L) : (c.map f g).push φ = (c.push φ).map f g := by
  ext m s; exact nat _ _ _
lemma Triv.map {c : CrossEffectMap G S K L} (h : c.Triv) (f : K ⟶ K') (g : L ⟶ L') : (c.map f g).Triv := fun m s => by
  simp only [CrossEffectMap.map, h m s, map_one]
lemma Triv.push {c : CrossEffectMap G S K L} (h : c.Triv) (φ : G ⟶ G') : (c.push φ).Triv := fun m s => by
  simp only [CrossEffectMap.push, h m s, map_one]
lemma triv_l (c : CrossEffectMap G S K nil) : c.Triv := fun m s => by
  have : 𝟙 _ = prl K nil ≫ il K nil := wedge_hom_ext rfl (FinPt.hom_ext fun k => k.elim)
  rw [← mid _ (c.x m s), this, ← mm, c.hl, map_one]
lemma triv_r (c : CrossEffectMap G S nil K) : c.Triv := fun m s => by
  have : 𝟙 _ = prr nil K ≫ ir nil K := wedge_hom_ext (FinPt.hom_ext fun k => k.elim) rfl
  rw [← mid _ (c.x m s), this, ← mm, c.hr, map_one]
end CrossEffectMap

structure Cell (G : SimplicialGammaGroup) (m : SimplexCategoryᵒᵖ) (K L : FinPt) : Type where
  n : ℕ
  s : (Δ[n] : SSet.{0}).obj m
  c : CrossEffectMap G ∂Δ[n] K L

abbrev stepObj (G : SimplicialGammaGroup) (m : SimplexCategoryᵒᵖ) (K : FinPt) : Dat where
  G := (G.obj m).obj K
  C := Cell G m K K
  rel c g := (∃ h, g = (G.obj m).map (fld K) (c.c.x m ⟨c.s, h⟩)) ∨ g = 1 ∧ c.c.Triv

def step₁ (G : SimplicialGammaGroup) (m : SimplexCategoryᵒᵖ) : FinPt ⥤ Dat where
  obj := stepObj G m
  map f := ⟨(G.obj m).map f, fun c => ⟨c.n, c.s, c.c.map f f⟩, by
    rintro c _ (⟨h, rfl⟩ | ⟨rfl, h⟩)
    · exact .inl ⟨h, by simp only [CrossEffectMap.map, mm, wmap_comp_fld]⟩
    · exact .inr ⟨map_one _, h.map _ _⟩⟩
  map_id K := Dat.hom_ext ((G.obj m).map_id K) fun c => congrArg (Cell.mk c.n c.s) c.c.map_id
  map_comp f g := Dat.hom_ext ((G.obj m).map_comp f g) fun c => congrArg (Cell.mk c.n c.s) (c.c.map_comp f f g g)

def step₂ (G : SimplicialGammaGroup) : SimplicialObject (FinPt ⥤ Dat) where
  obj := step₁ G
  map {m m'} θ :=
    { app K := ⟨(G.map θ).app K, fun c => ⟨c.n, Δ[c.n].map θ c.s, c.c⟩, by
        rintro c _ (⟨h, rfl⟩ | ⟨rfl, h⟩)
        · exact .inl ⟨(∂Δ[c.n]).map θ h, (nat (G.map θ) _ _).trans (congrArg _ (c.c.hx m m' θ ⟨c.s, h⟩).symm)⟩
        · exact .inr ⟨map_one _, h⟩⟩
      naturality _ _ f := Dat.hom_ext ((G.map θ).naturality f) fun _ => rfl }
  map_id m := NatTrans.ext (funext fun K => Dat.hom_ext (NatTrans.congr_app (G.map_id m) K) fun c =>
    congrArg (Cell.mk c.n · c.c) (ConcreteCategory.congr_hom (Δ[c.n].map_id m) c.s))
  map_comp f g := NatTrans.ext (funext fun K => Dat.hom_ext (NatTrans.congr_app (G.map_comp f g) K) fun _ => rfl)

def step₃ : SimplicialGammaGroup ⥤ SimplicialObject (FinPt ⥤ Dat) where
  obj := step₂
  map φ :=
    { app m :=
        { app K := ⟨(φ.app m).app K, fun c => ⟨c.n, c.s, c.c.push φ⟩, by
            rintro c _ (⟨h, rfl⟩ | ⟨rfl, h⟩)
            · exact .inl ⟨h, nat (φ.app m) _ _⟩
            · exact .inr ⟨map_one _, h.push φ⟩⟩
          naturality _ _ f := Dat.hom_ext ((φ.app m).naturality f) fun c => congrArg (Cell.mk c.n c.s) (c.c.push_map φ f f) }
      naturality _ _ θ := NatTrans.ext (funext fun K => Dat.hom_ext (NatTrans.congr_app (φ.naturality θ) K) fun _ => rfl) }
  map_id _ := rfl
  map_comp _ _ := rfl

def step : SimplicialGammaGroup ⥤ SimplicialGammaGroup := step₃ ⋙ Dat.gammaGroupOfData

def toStep : 𝟭 SimplicialGammaGroup ⟶ step where
  app G :=
    { app m := { app K := GrpCat.ofHom (stepObj G m K).inl, naturality _ _ _ := rfl }
      naturality _ _ _ := rfl }
  naturality _ _ _ := rfl

abbrev freeObj (X : GammaSet₂) (K : FinPt) : Dat := ⟨.of PUnit, X.obj K, fun x _ => ∃ y, x = X.map (null nil K) y⟩

def freeDat : GammaSet₂ ⥤ FinPt ⥤ Dat where
  obj X :=
    { obj := freeObj X
      map f := ⟨𝟙 _, X.map f, by
        rintro _ _ ⟨y, rfl⟩
        exact ⟨y, (ConcreteCategory.congr_hom (X.map_comp (null _ _) f) y).symm⟩⟩
      map_id K := Dat.hom_ext rfl (ConcreteCategory.congr_hom (X.map_id K))
      map_comp f g := Dat.hom_ext rfl (ConcreteCategory.congr_hom (X.map_comp f g)) }
  map φ :=
    { app K := ⟨𝟙 _, φ.app K, by
        rintro _ _ ⟨y, rfl⟩
        exact ⟨φ.app _ y, ConcreteCategory.congr_hom (φ.naturality _) y⟩⟩
      naturality _ _ f := Dat.hom_ext rfl (ConcreteCategory.congr_hom (φ.naturality f)) }
  map_id _ := rfl
  map_comp _ _ := rfl

def freeGrp : GSp ⥤ SimplicialGammaGroup := (Functor.whiskeringRight _ _ _).obj freeDat ⋙ Dat.gammaGroupOfData

abbrev freeSet (X : GammaSet₂) : GammaSet₂ := (freeDat.obj X ⋙ Dat.grp) ⋙ forget GrpCat

def toFreeSet (X : GammaSet₂) : X ⟶ freeSet X where
  app K := ↾(freeObj X K).gen
  naturality _ _ f := ConcreteCategory.hom_ext _ _ fun x => (Dat.map_gen ((freeDat.obj X).map f) x).symm

def toFree : 𝟭 GSp ⟶ freeGrp ⋙ ofGrp where
  app X :=
    { app m := toFreeSet (X.obj m)
      naturality _ _ θ := GammaSet₂.hom_ext fun K x => (Dat.map_gen ((freeDat.map (X.map θ)).app K) x).symm }
  naturality _ _ f := GSp.hom_ext fun m K x => (Dat.map_gen ((freeDat.map (f.app m)).app K) x).symm

section eqv
variable {R : Type} [CommRing R] {X Y Z : GSp} {f : X ⟶ Y} {g : Y ⟶ Z}
lemma eqv_iff : IsEqv R f ↔ ∀ i, IsIso ((H R i).map f) := by
  simp only [IsEqv, quasiIso_iff, quasiIsoAt_iff_isIso_homologyMap]; rfl
lemma eqv_iso (f : X ⟶ Y) [IsIso f] : IsEqv R f := eqv_iff.2 fun _ => inferInstance
lemma eqv_comp_iff (h : IsEqv R f) : IsEqv R (f ≫ g) ↔ IsEqv R g := by
  unfold IsEqv at *
  rw [Functor.map_comp, quasiIso_iff_comp_left]
lemma eqv_comp (h : IsEqv R f) (h' : IsEqv R g) : IsEqv R (f ≫ g) := (eqv_comp_iff h).2 h'
end eqv

end ArtinAllFields.GammaSpaceModel.FibrantReplacement
