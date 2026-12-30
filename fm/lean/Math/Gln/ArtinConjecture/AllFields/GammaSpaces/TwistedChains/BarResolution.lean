import Gln.ArtinConjecture.AllFields.GammaSpaces.StableHomology.LongExactSequence
open CategoryTheory Limits Opposite
noncomputable section
namespace ArtinAllFields.GammaSpaceModel.Twist

variable {J : Type} [SmallCategory J] (R : Type) [CommRing R]

theorem projective_of_basis (F : J ⥤ ModuleCat.{0} R) {G : J → Type} (b : ∀ j, Module.Basis (G j) R (F.obj j))
    (m : ∀ {i j}, (i ⟶ j) → G i → G j) (hm : ∀ {i j} (t : i ⟶ j) s, F.map t (b i s) = b j (m t s)) (ρ : ∀ j, G j → Σ i, G i × (i ⟶ j))
    (h : ∀ j s, m (ρ j s).2.2 (ρ j s).2.1 = s) (h' : ∀ {i j} (t : i ⟶ j) s, ρ j (m t s) = ⟨_, (ρ i s).2.1, (ρ i s).2.2 ≫ t⟩) : Projective F := by
  refine ⟨fun {E N} f e _ => ?_⟩
  choose l hl using fun j s => (ModuleCat.epi_iff_surjective (e.app j)).1 inferInstance (f.app j (b j s))
  let v (j) (x : Σ i, G i × (i ⟶ j)) := E.map x.2.2 (l _ x.2.1)
  refine ⟨⟨fun j => ModuleCat.ofHom ((b j).constr R fun s => v j (ρ j s)), fun i j t => ModuleCat.hom_ext ((b i).ext fun s => ?_)⟩,
    NatTrans.ext (funext fun j => ModuleCat.hom_ext ((b j).ext fun s => ?_))⟩
  · change (b j).constr R _ (F.map t (b i s)) = E.map t ((b i).constr R _ (b i s))
    rw [hm, Module.Basis.constr_basis, Module.Basis.constr_basis, h']
    simp [v]
  · change e.app j ((b j).constr R _ (b j s)) = f.app j (b j s)
    rw [Module.Basis.constr_basis, NatTrans.naturality_apply, hl, ← NatTrans.naturality_apply, hm, h]

variable (X : J ⥤ GSp) {i j k : J} {n m : SimplexCategoryᵒᵖ} {K L : FinPt}

structure DiagramBarSimplex (j : J) (n : SimplexCategoryᵒᵖ) (K : FinPt) : Type where
  σ : Fin (n.unop.len + 1) ⥤ J
  c : ∀ i, σ.obj i ⟶ j
  w : ∀ {a b} (u : a ⟶ b), σ.map u ≫ c b = c a
  x : ((X.obj (σ.obj 0)).obj n).obj K

namespace DiagramBarSimplex
theorem ext (σ) {c c'} {w w'} {x x'} (h : ∀ i, c i = c' i) (h' : x = x') : (⟨σ, c, @w, x⟩ : DiagramBarSimplex X j n K) = ⟨σ, c', @w', x'⟩ := by
  obtain rfl := funext h
  rw [h']

def ap (t : i ⟶ j) (x : ((X.obj i).obj n).obj K) := ((X.map t).app n).app K x
def fc (θ : n ⟶ m) (x : ((X.obj i).obj n).obj K) := ((X.obj i).map θ).app K x

theorem ap_id {t : i ⟶ i} (h : t = 𝟙 _) (x : ((X.obj i).obj n).obj K) : ap X t x = x := by rw [ap, h, X.map_id]; rfl
theorem ap_ap {t : i ⟶ j} {u : j ⟶ k} {v} (h : t ≫ u = v) (x : ((X.obj i).obj n).obj K) : ap X u (ap X t x) = ap X v x := by
  rw [← h, ap, ap, ap, X.map_comp]; rfl
theorem diagram_map_comm_simplicial_map (t : i ⟶ j) (θ : n ⟶ m) (x : ((X.obj i).obj n).obj K) : ap X t (fc X θ x) = fc X θ (ap X t x) :=
  congrArg (·.app K x) ((X.map t).naturality θ)

def term (j : J) (n : SimplexCategoryᵒᵖ) : GammaSet₂ where
  obj := DiagramBarSimplex X j n
  map f := ↾fun b => ⟨b.σ, b.c, b.w, ((X.obj _).obj n).map f b.x⟩
  map_id K := ConcreteCategory.hom_ext _ _ fun b => ext X b.σ (fun _ => rfl) (ConcreteCategory.congr_hom (((X.obj _).obj n).map_id K) b.x)
  map_comp f g := ConcreteCategory.hom_ext _ _ fun b => ext X b.σ (fun _ => rfl) (ConcreteCategory.congr_hom (((X.obj _).obj n).map_comp f g) b.x)

def face (j : J) (θ : n ⟶ m) : term X j n ⟶ term X j m where
  app K := ↾fun b => ⟨θ.unop.toOrderHom.monotone.functor ⋙ b.σ, fun _ => b.c _, fun _ => b.w _, ap X (b.σ.map (homOfLE (Fin.zero_le _))) (fc X θ b.x)⟩
  naturality _ _ f := ConcreteCategory.hom_ext _ _ fun b => ext X (θ.unop.toOrderHom.monotone.functor ⋙ b.σ) (fun _ => rfl)
    (NatTrans.naturality_apply ((X.obj _).map θ ≫ (X.map (b.σ.map (homOfLE (Fin.zero_le (θ.unop.toOrderHom 0))))).app m) f b.x)

def space (j : J) : GSp where
  obj := term X j
  map := face X j
  map_id n := GammaSet₂.hom_ext fun K b => ext X b.σ (fun _ => rfl)
    ((ap_id X (b.σ.map_id 0) _).trans (congrArg (·.app K b.x) ((X.obj _).map_id n)))
  map_comp θ η := GammaSet₂.hom_ext fun K b => by
    have h {a a' a''} (u : a ⟶ a') (v : a' ⟶ a'') (x) :
        ap X (b.σ.map (u ≫ v)) (fc X (K := K) (θ ≫ η) x) = ap X (b.σ.map v) (fc X η (ap X (b.σ.map u) (fc X θ x))) := by
      rw [← diagram_map_comm_simplicial_map, ap_ap X (b.σ.map_comp u v).symm, fc, (X.obj _).map_comp]; rfl
    exact ext X ((θ ≫ η).unop.toOrderHom.monotone.functor ⋙ b.σ) (fun _ => rfl)
      (h (homOfLE (Fin.zero_le _)) (θ.unop.toOrderHom.monotone.functor.map (homOfLE (Fin.zero_le (η.unop.toOrderHom 0)))) b.x)

def push (t : i ⟶ j) (b : DiagramBarSimplex X i n K) : DiagramBarSimplex X j n K := ⟨b.σ, fun a => b.c a ≫ t, fun u => by rw [reassoc_of% b.w u], b.x⟩

def diag : J ⥤ GSp where
  obj := space X
  map t := ⟨fun _ => ⟨fun _ => ↾push X t, fun _ _ _ => rfl⟩, fun _ _ _ => rfl⟩
  map_id _ := GSp.hom_ext fun _ _ b => ext X b.σ (fun _ => Category.comp_id _) rfl
  map_comp _ _ := GSp.hom_ext fun _ _ b => ext X b.σ (fun _ => (Category.assoc _ _ _).symm) rfl

def aug (j : J) : space X j ⟶ X.obj j where
  app n := ⟨fun _ => ↾fun b => ap X (b.c 0) b.x, fun _ _ f => ConcreteCategory.hom_ext _ _ fun b => NatTrans.naturality_apply ((X.map (b.c 0)).app n) f b.x⟩
  naturality _ _ θ := GammaSet₂.hom_ext fun _ b => (ap_ap X (b.w (homOfLE (Fin.zero_le (θ.unop.toOrderHom 0)))) _).trans (diagram_map_comm_simplicial_map X _ θ b.x)

def sec (j : J) : X.obj j ⟶ space X j where
  app _ := ⟨fun _ => ↾fun x => ⟨(Functor.const _).obj j, fun _ => 𝟙 j, fun _ => Category.id_comp _, x⟩, fun _ _ _ => rfl⟩
  naturality _ _ θ := GammaSet₂.hom_ext fun _ x => ext X ((Functor.const _).obj j) (fun _ => rfl) (ap_id X rfl (fc X θ x)).symm

def inn (c : i ⟶ j) : ∀ s : Bool, i ⟶ (bif s then j else i) := fun s => match s with
  | false => 𝟙 i
  | true => c
def out (c : i ⟶ j) : ∀ s : Bool, (bif s then j else i) ⟶ j := fun s => match s with
  | false => c
  | true => 𝟙 j
def piece (u : i ⟶ k) (c : i ⟶ j) : ∀ s t : Bool, s ≤ t → ((bif s then j else i) ⟶ (bif t then j else k)) := fun s t => match s, t with
  | false, false => fun _ => u
  | false, true => fun _ => c
  | true, true => fun _ => 𝟙 j
  | true, false => fun h => absurd h (by decide)

theorem piece_id (c : i ⟶ j) (s h) : piece (𝟙 i) c s s h = 𝟙 _ := by cases s <;> rfl

theorem piece_comp {l} (u : i ⟶ k) (v : k ⟶ l) {c : i ⟶ j} {c'} (e : u ≫ c' = c) {s t r} (h : s ≤ t) (h' : t ≤ r) :
    piece (u ≫ v) c s r (h.trans h') = piece u c s t h ≫ piece v c' t r h' := by
  cases s <;> cases t <;> cases r <;> first | exact absurd h (by decide) | exact absurd h' (by decide) | rfl | exact e.symm | exact (Category.comp_id _).symm

theorem inclusion_comp_piece {u : i ⟶ k} {c : i ⟶ j} {c'} (e : u ≫ c' = c) {s t} (h : s ≤ t) : inn c s ≫ piece u c s t h = u ≫ inn c' t := by
  cases s <;> cases t
  exacts [(Category.id_comp u).trans (Category.comp_id u).symm, (Category.id_comp c).trans e.symm, absurd h (by decide), (Category.comp_id c).trans e.symm]

theorem piece_out {u : i ⟶ k} {c : i ⟶ j} {c'} (e : u ≫ c' = c) {s t} (h : s ≤ t) : piece u c s t h ≫ out c' t = out c s := by
  cases s <;> cases t
  exacts [e, Category.comp_id c, absurd h (by decide), Category.comp_id (𝟙 j)]

def cone (α : Fin (n.unop.len + 1) →o Bool) (b : DiagramBarSimplex X j n K) : DiagramBarSimplex X j n K where
  σ :=
    { obj a := bif α a then j else b.σ.obj a
      map u := piece (b.σ.map u) (b.c _) _ _ (α.monotone u.le)
      map_id a := by rw [b.σ.map_id, piece_id]
      map_comp u v := by rw [b.σ.map_comp]; exact piece_comp _ _ (b.w u) _ _ }
  c a := out (b.c a) (α a)
  w u := piece_out (b.w u) (α.monotone u.le)
  x := ap X (inn (b.c 0) (α 0)) b.x

def htpy (j : J) : SimplicialObjectHomotopy (𝟙 _) (aug X j ≫ sec X j) where
  h n α := ⟨fun _ => ↾cone X α, fun _ _ f => ConcreteCategory.hom_ext _ _ fun b =>
    ext X (cone X α b).σ (fun _ => rfl) (NatTrans.naturality_apply ((X.map (inn (b.c 0) (α 0))).app n) f b.x)⟩
  nat θ α := GammaSet₂.hom_ext fun K b => by
    have h {a a'} (u : a ⟶ a') (x) : ap X (piece (b.σ.map u) (b.c a) _ _ (α.monotone u.le)) (fc X (K := K) θ (ap X (inn (b.c a) (α a)) x)) =
        ap X (inn (b.c a') (α a')) (ap X (b.σ.map u) (fc X θ x)) := by
      rw [← diagram_map_comm_simplicial_map, ap_ap X (inclusion_comp_piece (b.w u) _), ap_ap X rfl]
    exact ext X (θ.unop.toOrderHom.monotone.functor ⋙ (cone X α b).σ) (fun _ => rfl) (h (homOfLE (Fin.zero_le (θ.unop.toOrderHom 0))) b.x)
  h₀ _ := GammaSet₂.hom_ext fun _ b => ext X b.σ (fun _ => rfl) (ap_id X rfl b.x)
  h₁ _ := GammaSet₂.hom_ext fun _ _ => rfl

theorem isEqv_aug (j : J) : IsEqv R (aug X j) := (isEqv_iff_isIso R _).2 fun i => ⟨(H R i).map (sec X j),
  by rw [← Functor.map_comp, ← (htpy X j).H_eq R i, CategoryTheory.Functor.map_id],
  by rw [← Functor.map_comp, show sec X j ≫ aug X j = 𝟙 _ from GSp.hom_ext fun _ _ x => ap_id X rfl x, CategoryTheory.Functor.map_id]⟩
end DiagramBarSimplex

theorem exists_projective : ∃ (Y : J ⥤ GSp) (f : Y ⟶ X), (∀ j, IsEqv R (f.app j)) ∧ ∀ n, Projective (((pack R J _).obj (Y ⋙ ch R)).X n) := by
  refine ⟨DiagramBarSimplex.diag X, ⟨DiagramBarSimplex.aug X, fun _ _ t => GSp.hom_ext fun _ _ b => (DiagramBarSimplex.ap_ap X (t := b.c 0) (u := t) rfl b.x).symm⟩, DiagramBarSimplex.isEqv_aug R X, fun n => ?_⟩
  have hm {A B : GSp} (f : A ⟶ B) (n s) : ((stableSimplicialChains R).map f).app n (stableChainBasis R A n s) = stableChainBasis R B n (s.map (f.app n)) := by
    rw [stableChainBasis_apply, stableChainBasis_apply, map_app_stableChainMk]
  exact projective_of_basis R (DiagramBarSimplex.diag X ⋙ stableSimplicialChains R ⋙ (evaluation _ _).obj (op (.mk n))) (fun j => stableChainBasis R ((DiagramBarSimplex.diag X).obj j) _)
    (fun t => BarCell.map (((DiagramBarSimplex.diag X).map t).app _)) (fun t => hm _ _)
    (fun j s => ⟨s.2.1.σ.obj (Fin.last _), ⟨s.1, ⟨s.2.1.σ, fun a => s.2.1.σ.map (homOfLE (Fin.le_last a)),
      fun u => (s.2.1.σ.map_comp u _).symm, s.2.1.x⟩, s.2.2⟩, s.2.1.c _⟩)
    (fun j s => Sigma.ext rfl (heq_of_eq (Prod.ext (DiagramBarSimplex.ext X s.2.1.σ (fun a => s.2.1.w _) rfl) rfl))) fun _ _ => rfl

end ArtinAllFields.GammaSpaceModel.Twist
