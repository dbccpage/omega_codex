import Gln.ArtinConjecture.AllFields.GammaSpaces.StableChains.Adjunction
import Gln.ArtinConjecture.AllFields.GammaSpaces.Simplicial.DiagonalLemma
import Gln.ArtinConjecture.AllFields.GammaSpaces.Foundations.Flat
open CategoryTheory Limits Opposite AlgebraicTopology MonoidalCategory
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
noncomputable section
namespace ArtinAllFields.GammaSpaceModel

namespace BarH
variable {n : ℕ}

def cut (α : Fin (n + 1) →o Bool) (σ : Fin (n + 1) ⥤ Gam) : Fin (n + 1) ⥤ Gam where
  obj := σ.obj
  map {i j} u := InducedCategory.homMk (bif α i == α j then (σ.map u).hom else FinPt.null _ _)
  map_id i := InducedCategory.hom_ext (by simp)
  map_comp {i j k} u v := InducedCategory.hom_ext <| by
    have h := Bool.le_iff_imp.1 (α.monotone u.le)
    have h' := Bool.le_iff_imp.1 (α.monotone v.le)
    revert h h'
    cases α i <;> cases α j <;> cases α k <;> simp

def cutMap (B : SSet.{0}) (n : SimplexCategoryᵒᵖ) (α : Fin (n.unop.len + 1) →o Bool) :
    (flatResolution.obj (cst.obj B)).obj n ⟶ (flatResolution.obj (cst.obj B)).obj n where
  app K := ↾fun x => ⟨cut α x.1, x.2.1, bif α (Fin.last _) then x.2.2 else FinPt.null _ _⟩
  naturality K L f := ConcreteCategory.hom_ext _ _ fun x => by
    have h (s : Bool) {M} (g : M ⟶ K) : (bif s then g ≫ f else FinPt.null _ _) = (bif s then g else FinPt.null _ _) ≫ f := by
      cases s <;> rfl
    exact Bar.ext (X := (cst.obj B).obj n) (σ := cut α x.1) rfl (h _ x.2.2)

lemma cutMap_nat (B : SSet.{0}) {n m : SimplexCategoryᵒᵖ} (θ : n ⟶ m) (α) :
    cutMap B n α ≫ (flatResolution.obj _).map θ = (flatResolution.obj _).map θ ≫ cutMap B m (α.comp θ.unop.toOrderHom) := by
  have h {s t : Bool} (h : s ≤ t) {K L M : FinPt} (u : K ⟶ L) (g : L ⟶ M) :
      (bif s == t then u else FinPt.null _ _) ≫ (bif t then g else FinPt.null _ _) = bif s then u ≫ g else FinPt.null _ _ := by
    rw [Bool.le_iff_imp] at h
    revert h
    cases s <;> cases t <;> simp
  exact GammaSet₂.hom_ext fun K x => Bar.ext (X := (cst.obj B).obj m) (σ := θ.unop.toOrderHom.monotone.functor ⋙ cut α x.1) rfl
    (h (α.monotone (Fin.le_last _)) _ x.2.2)

variable {a : Gam}

def piece {b b' : Gam} (u : b ⟶ b') (c : b ⟶ a) : ∀ s t : Bool, (bif s then a else b) ⟶ (bif t then a else b') := fun s t => match s, t with
  | false, false => u
  | false, true => c
  | true, true => 𝟙 a
  | true, false => InducedCategory.homMk (FinPt.null _ _)

def inn {b : Gam} (c : b ⟶ a) : ∀ s : Bool, b ⟶ (bif s then a else b) := fun s => match s with
  | false => 𝟙 b
  | true => c

def out {b : Gam} {K : FinPt} (g : Gam.ι.obj b ⟶ K) (e : Gam.ι.obj a ⟶ K) : ∀ s : Bool, Gam.ι.obj (bif s then a else b) ⟶ K := fun s => match s with
  | false => g
  | true => e

open Simplicial

lemma piece_id {b : Gam} (c : b ⟶ a) (s) : piece (𝟙 b) c s s = 𝟙 _ := by cases s <;> rfl

lemma piece_comp {b b' b'' : Gam} (u : b ⟶ b') (v : b' ⟶ b'') {c : b ⟶ a} {c'} (e : u ≫ c' = c) {s t r} (h : s ≤ t) (h' : t ≤ r) :
    piece (u ≫ v) c s r = piece u c s t ≫ piece v c' t r := by
  rw [Bool.le_iff_imp] at h h'
  revert h h'
  cases s <;> cases t <;> cases r <;> simp [piece, e] <;> exact (CategoryTheory.Category.comp_id _).symm

lemma inclusion_comp_piece {b b' : Gam} {u : b ⟶ b'} {c : b ⟶ a} {c'} (e : u ≫ c' = c) {s t} (h : s ≤ t) :
    inn c s ≫ piece u c s t = u ≫ inn c' t := by
  rw [Bool.le_iff_imp] at h
  revert h
  cases s <;> cases t <;> simp [piece, inn, e] <;> exact CategoryTheory.Category.comp_id _

lemma piece_out {b b' : Gam} {u : b ⟶ b'} {c : b ⟶ a} {K} {g : Gam.ι.obj b' ⟶ K} {e} (w : Gam.ι.map c ≫ e = Gam.ι.map u ≫ g)
    {s t} (h : s ≤ t) : Gam.ι.map (piece u c s t) ≫ out g e t = out (Gam.ι.map u ≫ g) e s := by
  cases s <;> cases t
  exacts [rfl, w, absurd h (by decide), rfl]

def cone (α : Fin (n + 1) →o Bool) (σ : Fin (n + 1) ⥤ Gam) (c : ∀ i, σ.obj i ⟶ a) (hc : ∀ i j (u : i ⟶ j), σ.map u ≫ c j = c i) :
    Fin (n + 1) ⥤ Gam where
  obj i := bif α i then a else σ.obj i
  map {i j} u := piece (σ.map u) (c i) (α i) (α j)
  map_id i := by rw [σ.map_id, piece_id]
  map_comp u v := by rw [σ.map_comp, piece_comp _ _ (hc _ _ u) (α.monotone u.le) (α.monotone v.le)]

variable {X : GammaSet₂} {K : FinPt} (e : Gam.ι.obj a ≅ K)

def coneBar (α : Fin (n + 1) →o Bool) (b : Bar X n K) (c : ∀ i, b.1.obj i ⟶ a) (hc : ∀ i j (u : i ⟶ j), b.1.map u ≫ c j = c i) : Bar X n K :=
  ⟨cone α b.1 c hc, X.map (Gam.ι.map (inn (c 0) (α 0))) b.2.1, out b.2.2 e.hom _⟩

def leg (b : Bar X n K) (i) : b.1.obj i ⟶ a := b.1.map (homOfLE (Fin.le_last i)) ≫ InducedCategory.homMk (b.2.2 ≫ e.inv)

lemma leg_w (b : Bar X n K) (i j) (u : i ⟶ j) : b.1.map u ≫ leg e b j = leg e b i := (b.1.map_comp_assoc _ _ _).symm

lemma leg_hom (b : Bar X n K) (i) : Gam.ι.map (leg e b i) ≫ e.hom = Gam.ι.map (b.1.map (homOfLE (Fin.le_last i))) ≫ b.2.2 := by
  simp [leg]

lemma leg_barMap {n m : SimplexCategoryᵒᵖ} (θ : n ⟶ m) (b : Bar X n.unop.len K) :
    leg e ((barMap X θ).app K b) = fun i => leg e b (θ.unop.toOrderHom i) :=
  funext fun i => Gam.ι.map_injective <| (cancel_mono e.hom).1 <| (leg_hom e _ i).trans <|
    ((b.1 ⋙ Gam.ι).map_comp_assoc (θ.unop.toOrderHom.monotone.functor.map (homOfLE (Fin.le_last i)))
      (homOfLE (Fin.le_last _)) b.2.2).symm.trans (leg_hom e b _).symm

lemma coneBar_nat {n m : SimplexCategoryᵒᵖ} (θ : n ⟶ m) (α) (b : Bar X n.unop.len K)
    (c : ∀ i, b.1.obj (θ.unop.toOrderHom i) ⟶ a) (hc) (h : c = fun i => leg e b (θ.unop.toOrderHom i)) :
    (barMap X θ).app K (coneBar e α b _ (leg_w e b)) = coneBar e (α.comp θ.unop.toOrderHom) ((barMap X θ).app K b) c hc := by
  subst h
  have h1 := inclusion_comp_piece (leg_w e b _ _ (homOfLE (Fin.zero_le (θ.unop.toOrderHom 0)))) (α.monotone (Fin.zero_le (θ.unop.toOrderHom 0)))
  have h2 := piece_out (leg_hom e b (θ.unop.toOrderHom (Fin.last _))) (α.monotone (Fin.le_last (θ.unop.toOrderHom (Fin.last _))))
  exact Bar.ext (X := X) (σ := θ.unop.toOrderHom.monotone.functor ⋙ cone α b.1 _ (leg_w e b))
    (ConcreteCategory.congr_hom ((CommSq.mk h1).map (Gam.ι ⋙ X)).w b.2.1) h2

variable (X)

def aug : bar ⟶ disc where
  app X := { app := barEval X, naturality _ _ θ := barMap_eval X θ }
  naturality _ _ f := NatTrans.ext (funext (bar_map_eval f))

def sec : (level K).obj (disc.obj X) ⟶ (level K).obj (bar.obj X) where
  app _ := ↾fun x => ⟨(Functor.const _).obj a, X.map e.inv x, e.hom⟩
  naturality _ _ _ := ConcreteCategory.hom_ext _ _ fun x =>
    Bar.ext (X := X) (σ := (Functor.const _).obj a) (ConcreteCategory.congr_hom (X.map_id _) (X.map e.inv x)).symm rfl

lemma sec_aug : sec X e ≫ (level K).map (aug.app X) = 𝟙 _ :=
  NatTrans.ext <| funext fun _ => show X.map e.inv ≫ X.map (𝟙 _) ≫ X.map e.hom = 𝟙 (X.obj K) by
    rw [← X.map_comp, ← X.map_comp, Category.id_comp, e.inv_hom_id, X.map_id]

def htpy : SimplicialObjectHomotopy (𝟙 _) ((level K).map (aug.app X) ≫ sec X e) where
  h _ α := ↾fun b => coneBar e α b _ (leg_w e b)
  nat θ α := ConcreteCategory.hom_ext _ _ fun b => coneBar_nat e θ α b _ (leg_w e _) (leg_barMap e θ b)
  h₀ _ := ConcreteCategory.hom_ext _ _ fun b => Bar.ext (X := X) (σ := b.1) (ConcreteCategory.congr_hom (X.map_id _) b.2.1) rfl
  h₁ _ := ConcreteCategory.hom_ext _ _ fun b => Bar.ext (X := X) (σ := (Functor.const _).obj a)
    ((GammaSet₂.map_map X b.2.2 e.inv _).trans (GammaSet₂.map_map X _ _ b.2.1)).symm rfl

lemma quasiIso_aug {C : Type*} [Category* C] [Abelian C] (F : Type ⥤ C) (K : FinPt) :
    QuasiIso ((level K ⋙ each _ F ⋙ alternatingFaceMapComplex _).map (aug.app X)) := by
  obtain ⟨a, ⟨e⟩⟩ := K.exists_gam
  refine SimplicialObjectHomotopy.quasiIso ((each _ F).map (sec X e)) ?_ (.inr ?_)
  · rw [← Functor.map_comp, sec_aug, CategoryTheory.Functor.map_id]
  · rw [← Functor.map_comp, ← CategoryTheory.Functor.map_id]
    exact (htpy X e).whisker F

def cofork : Cofork ((bar.obj X).δ (n := 0) 0) ((bar.obj X).δ 1) :=
  Cofork.ofπ (barEval X _) ((barMap_eval X _).trans (barMap_eval X _).symm)

def isColimit : IsColimit (cofork X) :=
  evaluationJointlyReflectsColimits _ fun K => (isColimitMapCoconeCoforkEquiv _ _).symm <|
    let e := K.exists_gam.choose_spec.some
    IsSplitCoequalizer.isCoequalizer (f := ((bar.obj X).δ (n := 0) 0).app K) (g := ((bar.obj X).δ 1).app K) (h := (barEval X _).app K)
      ⟨(sec X e).app _, (htpy X e).toHomotopy.h (n := 0) 0, congr_app (cofork X).condition K, congr_app (sec_aug X e) (op ⦋0⦌),
        (htpy X e).toHomotopy.h_last_comp_δ_last 0, (htpy X e).toHomotopy.h_zero_comp_δ_zero 0⟩
end BarH
open Simplicial

section
variable {C : Type*} [Category* C] [Abelian C]
open HomologicalComplex

def zeroClass : eval C (.down ℕ) 0 ⟶ homologyFunctor C _ 0 where
  app K := K.pOpcycles 0 ≫ (ChainComplex.isoHomologyι₀ K).inv

instance epi_zeroClass (K : ChainComplex C ℕ) : Epi (zeroClass.app K) := epi_comp _ _

lemma BarH.exists_iso (M : SimplicialObject C) {Q : C} {q : M _⦋0⦌ ⟶ Q} {w : M.δ 0 ≫ q = M.δ 1 ≫ q} (h : IsColimit (Cofork.ofπ q w)) :
    ∃ e : (AlternatingFaceMapComplex.obj M).homology 0 ≅ Q, zeroClass.app _ ≫ e.hom = q := by
  have key (K : ChainComplex C ℕ) (a b : K.X 1 ⟶ K.X 0) (d : K.d 1 0 = a - b) (q : K.X 0 ⟶ Q) (w : a ≫ q = b ≫ q)
      (h : IsColimit (Cofork.ofπ q w)) : ∃ e : K.homology 0 ≅ Q, zeroClass.app K ≫ e.hom = q := by
    obtain ⟨l, hl : q ≫ l = _⟩ := Cofork.IsColimit.desc' h (K.pOpcycles 0) (by
      rw [← sub_eq_zero, ← Preadditive.sub_comp, ← d, d_pOpcycles])
    refine ⟨K.isoHomologyι₀ ≪≫ ⟨K.descOpcycles q 1 (by simp) (by simp [d, w]), l, ?_, Cofork.IsColimit.hom_ext h ?_⟩, ?_⟩
    · simp [← cancel_epi (K.pOpcycles 0), hl]
    · simp [reassoc_of% hl]
    · simp [zeroClass]
  exact key (AlternatingFaceMapComplex.obj M) _ _ (by simp [sub_eq_add_neg]) q w h

lemma BarH.exists_natIso {A : Type*} [Category* A] {F G G' : A ⥤ C} (u : F ⟶ G) (v : F ⟶ G') (hu : ∀ X, Epi (u.app X))
    (h : ∀ X, ∃ e : G.obj X ≅ G'.obj X, u.app X ≫ e.hom = v.app X) : ∃ e : G ≅ G', ∀ X, u.app X ≫ e.hom.app X = v.app X := by
  choose e he using h
  exact ⟨NatIso.ofComponents e fun {X Y} f => by
    rw [← cancel_epi (u.app X), ← u.naturality_assoc, he, reassoc_of% he X, v.naturality], he⟩

lemma SimplicialObjectHomotopy.isZero {M : SimplicialObject C} (T : SimplicialObjectHomotopy 0 (𝟙 M)) (i : ℕ) :
    IsZero ((alternatingFaceMapComplex C ⋙ homologyFunctor C _ i).obj M) := by
  rw [IsZero.iff_id_eq_zero, ← CategoryTheory.Functor.map_id, ← Functor.map_zero]
  exact (T.homologyMap_eq i).symm
end

variable (R : Type) [CommRing R]

theorem acyclic_const (B : SSet.{0}) : Acyclic R (cst.obj B) :=
  SimplicialObjectHomotopy.isZero (M := (stableSimplicialChains R).obj (cst.obj B))
    { h n α := (lin R).map (BarH.cutMap B n α)
      nat θ α := ((CommSq.mk (BarH.cutMap_nat B θ α)).map (lin R)).w
      h₀ n := lin_hom_ext fun x => (lin_map_mk R _ _).trans
        (linMk_null R (X := (flatResolution.obj (cst.obj B)).obj n) ⟨x.1, x.2.1, 𝟙 _⟩)
      h₁ _ := (lin R).map_id _ }

theorem acyclic_point : Acyclic R (𝟙_ GSp) := acyclic_const R (𝟙_ _)

lemma exists_H0Iso : ∃ e : disc ⋙ H R 0 ≅ lin R, ∀ X,
    zeroClass.app ((ch R).obj (disc.obj X)) ≫ e.hom.app X = (lin R).map (barEval X (op ⦋0⦌)) :=
  BarH.exists_natIso (G' := lin R) (Functor.whiskerLeft (disc ⋙ ch R) zeroClass)
    ⟨fun X => (lin R).map (barEval X (op ⦋0⦌)), fun _ _ f => ((CommSq.mk (bar_map_eval f _)).map (lin R)).w⟩
    (fun _ => epi_zeroClass _) fun X =>
      BarH.exists_iso ((stableSimplicialChains R).obj (disc.obj X)) (isColimitCoforkMapOfIsColimit (lin R) _ (BarH.isColimit X))

def H0Iso : disc ⋙ H R 0 ≅ lin R := (exists_H0Iso R).choose

lemma zeroClass_H0Iso (X : GammaSet₂) :
    zeroClass.app ((ch R).obj (disc.obj X)) ≫ (H0Iso R).hom.app X = (lin R).map (barEval X (op ⦋0⦌)) :=
  (exists_H0Iso R).choose_spec X

end ArtinAllFields.GammaSpaceModel
