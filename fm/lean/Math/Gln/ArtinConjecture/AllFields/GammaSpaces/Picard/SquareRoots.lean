import Gln.ArtinConjecture.AllFields.GammaSpaces.Picard.Telescope
open CategoryTheory MonoidalCategory Limits
noncomputable section
namespace ArtinAllFields.GammaSpaceModel.Pic

variable (G : Type) [Group G]

structure Faces (V : Type) [MulAction G V] where
  mem : ∀ {n}, (Fin (n + 1) → V) → Prop
  comp : ∀ {m n} (f : Fin (m + 1) → Fin (n + 1)) {x}, mem x → mem fun i => x (f i)
  smul : ∀ {n} (g : G) {x : Fin (n + 1) → V}, mem x → mem fun i => g • x i

structure EquivariantSimplicialComplex where
  V : Type
  [act : MulAction G V]
  pt : V
  smul_pt : ∀ g : G, g • pt = pt
  F : Faces G V

attribute [instance] EquivariantSimplicialComplex.act

variable {G}

def Faces.comap {V W : Type} [MulAction G V] [MulAction G W] (P : Faces G W) (f : V → W) (h : ∀ (g : G) v, f (g • v) = g • f v) : Faces G V :=
  ⟨fun x => P.mem fun i => f (x i), fun u _ m => P.comp u m, fun g _ m => by simpa only [h] using P.smul g m⟩

namespace EquivariantSimplicialComplex
structure Hom (Y Z : EquivariantSimplicialComplex G) where
  f : Y.V → Z.V
  smul : ∀ (g : G) v, f (g • v) = g • f v
  mem : ∀ {n} {x : Fin (n + 1) → Y.V}, Y.F.mem x → Z.F.mem fun i => f (x i)

instance instCategory : Category (EquivariantSimplicialComplex G) where
  Hom := Hom
  id _ := ⟨id, fun _ _ => rfl, id⟩
  comp a b := ⟨fun v => b.f (a.f v), by simp [a.smul, b.smul], fun m => b.mem (a.mem m)⟩

variable (Y Z : EquivariantSimplicialComplex G)

def sub (P : Faces G Y.V) : EquivariantSimplicialComplex G :=
  ⟨Y.V, Y.pt, Y.smul_pt, fun x => Y.F.mem x ∧ P.mem x, fun u _ m => m.imp (Y.F.comp u) (P.comp u), fun g _ m => m.imp (Y.F.smul g) (P.smul g)⟩

def incl (P : Faces G Y.V) : Y.sub P ⟶ Y := ⟨id, fun _ _ => rfl, And.left⟩

def join : EquivariantSimplicialComplex G := ⟨Y.V × Z.V, (Y.pt, Z.pt), fun g => Prod.ext (Y.smul_pt g) (Z.smul_pt g), fun x => (Y.F.mem fun i => (x i).1) ∨ Z.F.mem fun i => (x i).2,
  fun u _ m => m.imp (Y.F.comp u) (Z.F.comp u), fun g _ m => m.imp (Y.F.smul g) (Z.F.smul g)⟩

def inl : Y ⟶ Y.join Z := ⟨(·, Z.pt), fun g _ => Prod.ext rfl (Z.smul_pt g).symm, Or.inl⟩
def inr : Z ⟶ Y.join Z := ⟨(Y.pt, ·), fun g _ => Prod.ext (Y.smul_pt g).symm rfl, Or.inr⟩

def Cover (P Q : Faces G Y.V) : Prop := ∀ n (x : Fin (n + 1) → Y.V), Y.F.mem x → P.mem x ∨ Q.mem x
end EquivariantSimplicialComplex

variable {C : Type*} [Category* C] [Preadditive C] [MonoidalCategory C] [BraidedCategory C]

variable (G C) in
structure Spaces where
  obj : EquivariantSimplicialComplex G → CocommComonoid C
  map {Y Z} : (Y ⟶ Z) → ((obj Y).X ⟶ (obj Z).X)
  id (Y) : map (𝟙 Y) = 𝟙 _
  comp {Y Z W} (f : Y ⟶ Z) (g : Z ⟶ W) : map f ≫ map g = map (f ≫ g)
  map_e {Y Z} (f : Y ⟶ Z) : map f ≫ (obj Z).e = (obj Y).e
  map_δ {Y Z} (f : Y ⟶ Z) : map f ≫ (obj Z).δ = (obj Y).pr (map f) (map f)
  glue {Y : EquivariantSimplicialComplex G} {P Q} {L : C} (a : (obj (Y.sub P)).X ⟶ L) (b) : Y.Cover P Q →
    (∀ {W} (f : W ⟶ _) g, f ≫ Y.incl P = g ≫ Y.incl Q → map f ≫ a = map g ≫ b) → ∃ s, map (Y.incl P) ≫ s = a ∧ map (Y.incl Q) ≫ s = b
  nil {Y : EquivariantSimplicialComplex G} {P Q} (c : (obj Y).X ⟶ 𝟙_ C) : Y.Cover P Q → map (Y.incl P) ≫ c = 0 → map (Y.incl Q) ≫ c = 0 → (obj Y).pr c c = 0
  join (Y Z : EquivariantSimplicialComplex G) : (obj Z).κ _ ≫ map (Y.inl Z) = (obj Y).e ▷ _ ≫ (λ_ _).hom ≫ map (Y.inr Z)

namespace Spaces
variable (F : Spaces G C) {Y K W : EquivariantSimplicialComplex G} {L M : C}

@[reassoc] theorem map_pr (f : W ⟶ Y) (a : _ ⟶ L) (b : _ ⟶ M) : F.map f ≫ (F.obj Y).pr a b = (F.obj W).pr (F.map f ≫ a) (F.map f ≫ b) := by
  simp only [CocommComonoid.pr, reassoc_of% F.map_δ f, Category.assoc, tensorHom_comp_tensorHom]

@[reassoc] theorem map_m (f : W ⟶ Y) (c) : F.map f ≫ (F.obj Y).m c = (F.obj W).m (F.map f ≫ c) ≫ F.map f := by
  rw [CocommComonoid.m, map_pr_assoc, CocommComonoid.pr_comp_leftUnitor, Category.comp_id]

structure Normal (u : L ⊗ L ⟶ 𝟙_ C) (t : (F.obj K).X ⟶ L) (s : (F.obj Y).X ⟶ L) : Prop where
  sq : (F.obj Y).pr s s ≫ u = (F.obj Y).e
  eq {W : EquivariantSimplicialComplex G} (f : W ⟶ Y) (g : W ⟶ K) : F.map f ≫ s = F.map g ≫ t

theorem sq_map {u : L ⊗ L ⟶ 𝟙_ C} {s} (h : (F.obj Y).pr s s ≫ u = (F.obj Y).e) (f : W ⟶ Y) :
    (F.obj W).pr (F.map f ≫ s) (F.map f ≫ s) ≫ u = (F.obj W).e := by rw [← map_pr_assoc, h, map_e]

variable [MonoidalPreadditive C] {t : (F.obj K).X ⟶ L} {h : 𝟙_ C ⟶ 𝟙_ C} (half : h + h = 𝟙 _) (tr : ∀ W (g : W ⟶ K), (F.obj W).Triv (F.map g ≫ t))
include half tr

theorem step {u} {s : (F.obj Y).X ⟶ L} (ht : F.Normal u t t) (hs : F.Normal u t s) : ∃ r, F.Normal u t r ∧ F.map (Y.inl K) ≫ r = s := by
  let J := Y.join K
  let P : Faces G J.V := Y.F.comap Prod.fst fun _ _ => rfl
  let Q : Faces G J.V := K.F.comap Prod.snd fun _ _ => rfl
  let a : J.sub P ⟶ Y := ⟨Prod.fst, fun _ _ => rfl, And.right⟩
  let b : J.sub Q ⟶ K := ⟨Prod.snd, fun _ _ => rfl, And.right⟩
  have cov : J.Cover P Q := fun _ _ m => m
  obtain ⟨r, ra, rb, sq⟩ : ∃ r, F.map (J.incl P) ≫ r = F.map a ≫ s ∧ F.map (J.incl Q) ≫ r = F.map b ≫ t ∧ (F.obj J).pr r r ≫ u = (F.obj J).e := by
    obtain ⟨r, ra, rb⟩ := F.glue (F.map a ≫ s) (F.map b ≫ t) cov fun f g _ => by simpa only [← F.comp, Category.assoc] using hs.eq (f ≫ a) (g ≫ b)
    obtain ⟨ν, e⟩ : ∃ ν, ν = ((F.obj J).e - (F.obj J).pr r r ≫ u) ≫ h := ⟨_, rfl⟩
    have na : F.map (J.incl P) ≫ ν = 0 := by rw [e, ← Category.assoc, Preadditive.comp_sub, map_e, map_pr_assoc, ra, F.sq_map hs.sq, sub_self, zero_comp]
    have nb : F.map (J.incl Q) ≫ ν = 0 := by rw [e, ← Category.assoc, Preadditive.comp_sub, map_e, map_pr_assoc, rb, F.sq_map ht.sq, sub_self, zero_comp]
    have n : (F.obj J).m ν ≫ ν = 0 := by rw [← CocommComonoid.pr_comp_leftUnitor, F.nil ν cov na nb, zero_comp]
    replace e : (F.obj J).pr r r ≫ u = (F.obj J).e - (ν + ν) := by rw [e, ← Preadditive.comp_add, half]; simp
    exact ⟨r + (F.obj J).m ν ≫ r, by simp [map_m_assoc, na, ra], by simp [map_m_assoc, nb, rb], by simp [e, n]; abel⟩
  refine ⟨r, ⟨sq, fun {W} (f : W ⟶ J) g => ?_⟩, ?_⟩
  · obtain ⟨ν, e⟩ := CocommComonoid.exists_ratio (tr W g) (F.map f ≫ r - F.map g ≫ t)
    have z {P Y s} {a : J.sub P ⟶ Y} (hs : F.Normal u t s) (ra : F.map (J.incl P) ≫ r = F.map a ≫ s) : F.map (W.incl (P.comap f.f f.smul)) ≫ ν = 0 := by
      obtain ⟨f', c⟩ : ∃ f', W.incl (P.comap f.f f.smul) ≫ f = f' ≫ J.incl P := ⟨⟨f.f, f.smul, And.imp_left f.mem⟩, rfl⟩
      have := hs.eq (f' ≫ a) (W.incl _ ≫ g)
      replace c := congrArg F.map c
      refine CocommComonoid.cancel (tr _ (W.incl _ ≫ g)) ?_
      simp only [← F.comp, Category.assoc] at this c ⊢
      rw [← map_m_assoc, e, Preadditive.comp_sub, reassoc_of% c, ra, this]
      simp
    have n : (F.obj W).m ν ≫ ν = 0 := by
      rw [← CocommComonoid.pr_comp_leftUnitor, F.nil (P := P.comap f.f f.smul) (Q := Q.comap f.f f.smul) ν (fun _ _ => f.mem) (z hs ra) (z ht rb), zero_comp]
    have k := F.sq_map sq f
    rw [← add_eq_of_eq_sub' e] at k ⊢
    replace k : ν + ν = 0 := by simpa [F.sq_map ht.sq g, n, add_assoc] using k
    replace k := k =≫ h
    rw [Preadditive.add_comp, ← Preadditive.comp_add, half, Category.comp_id] at k
    simp [k]
  · let i : Y ⟶ J.sub P := ⟨(Y.inl K).f, (Y.inl K).smul, fun m => ⟨.inl m, m⟩⟩
    have := F.map i ≫= ra
    rwa [← Category.assoc, ← Category.assoc, F.comp, F.comp, show i ≫ a = 𝟙 _ from rfl, F.id, Category.id_comp] at this

theorem sqrt [Exact C] [(tensorRight (F.obj K).X).ReflectsIsomorphisms] (add : ∀ W (f g : W ⟶ K), (F.obj W).Triv (F.map f ≫ t + F.map g ≫ t))
    (const : ∀ c : (F.obj K).X ⟶ 𝟙_ C, ∃ w, (F.obj K).e ≫ w = c) (v : L ⊗ L ≅ 𝟙_ C) : Nonempty (𝟙_ C ≅ L) := by
  have t0 : (F.obj K).Triv t := by simpa only [F.id, Category.id_comp] using tr K (𝟙 K)
  obtain ⟨u, sq⟩ : ∃ u, (F.obj K).pr t t ≫ u = (F.obj K).e := by
    obtain ⟨w, e⟩ := const ((F.obj K).pr t t ≫ v.hom)
    have := CocommComonoid.isIso_of_triv (K := F.obj K) (w := w) (e ▸ CocommComonoid.triv_sq t0 v)
    exact ⟨v.hom ≫ inv w, by simp [← reassoc_of% e]⟩
  have ht : F.Normal u t t := ⟨sq, fun f g => CocommComonoid.eq_of_sq (tr _ f) (add _ f g) (F.sq_map sq f) (F.sq_map sq g)⟩
  obtain ⟨w, e⟩ : ∃ w, (F.obj K).e ≫ w = t := by
    refine (telescope (F.obj K) (rightUnitorNatIso C) (S := Σ Y, {s : (F.obj Y).X ⟶ L // F.Normal u t s}) (fun x => (F.obj x.1).X)
      (fun x => (F.obj x.1).e) (·.2.1) ?_ ⟨K, t, ht⟩).2
    rintro ⟨Y, s, hs⟩
    obtain ⟨r, hr, e⟩ := F.step half tr ht hs
    have : ((λ_ _).hom ≫ F.map (Y.inr K)) ≫ (F.obj _).e = (F.obj K).κ _ := by
      rw [Category.assoc, map_e, CocommComonoid.κ, ← unitors_equal, leftUnitor_naturality]
    exact ⟨⟨_, r, hr⟩, F.map (Y.inl K), _, F.map_e _, e, this, F.join Y K⟩
  have := CocommComonoid.isIso_of_triv (K := F.obj K) (w := w) (e ▸ t0)
  exact ⟨asIso w⟩

end Spaces
end ArtinAllFields.GammaSpaceModel.Pic
