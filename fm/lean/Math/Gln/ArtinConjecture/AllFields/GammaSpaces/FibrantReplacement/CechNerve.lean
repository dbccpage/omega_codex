import Gln.ArtinConjecture.AllFields.GammaSpaces.FibrantReplacement.AdjoiningGenerators
import Gln.ArtinConjecture.AllFields.GammaSpaces.StableHomology.Properties
set_option backward.isDefEq.respectTransparency false
open CategoryTheory Limits Simplicial Opposite AlgebraicTopology MonoidalCategory CartesianMonoidalCategory
noncomputable section
namespace ArtinAllFields.GammaSpaceModel.FibrantReplacement
variable (R : Type) [CommRing R]

section cech
variable {A T B C : GammaSet₂} (g : B ⟶ C)

@[ext] structure Cech (n : ℕ) (K : FinPt) : Type where
  c : C.obj K
  b : Fin (n + 1) → B.obj K
  h : ∀ i, g.app K (b i) = c

def cechObj (n : ℕ) : GammaSet₂ where
  obj := Cech g n
  map f := ↾fun x => ⟨C.map f x.c, fun i => B.map f (x.b i),
    fun i => (ConcreteCategory.congr_hom (g.naturality f) (x.b i)).trans (congrArg (C.map f) (x.h i))⟩
  map_id K := ConcreteCategory.hom_ext _ _ fun x => Cech.ext (ConcreteCategory.congr_hom (C.map_id K) x.c)
    (funext fun i => ConcreteCategory.congr_hom (B.map_id K) (x.b i))
  map_comp f f' := ConcreteCategory.hom_ext _ _ fun x => Cech.ext (ConcreteCategory.congr_hom (C.map_comp f f') x.c)
    (funext fun i => ConcreteCategory.congr_hom (B.map_comp f f') (x.b i))

def cech : GSp where
  obj n := cechObj g n.unop.len
  map θ := { app _ := ↾fun x => ⟨x.c, fun i => x.b (θ.unop.toOrderHom i), fun _ => x.h _⟩, naturality _ _ _ := rfl }
  map_id _ := rfl
  map_comp _ _ := rfl

def cechAug : cech g ⟶ disc.obj C where
  app _ := { app _ := ↾fun x => x.c, naturality _ _ _ := rfl }
  naturality _ _ _ := rfl

def toCech : disc.obj B ⟶ cech g where
  app _ :=
    { app K := ↾fun b => ⟨g.app K b, fun _ => b, fun _ => rfl⟩
      naturality _ _ f := ConcreteCategory.hom_ext _ _ fun b => Cech.ext (ConcreteCategory.congr_hom (g.naturality f) b) rfl }
  naturality _ _ _ := rfl

def cechMap (t : A ⟶ T) (f : A ⟶ B) (e : T ⟶ C) (w : f ≫ g = t ≫ e) : cech t ⟶ cech g where
  app _ :=
    { app K := ↾fun x => ⟨e.app K x.c, fun i => f.app K (x.b i),
        fun i => (ConcreteCategory.congr_hom (NatTrans.congr_app w K) (x.b i)).trans (congrArg (e.app K) (x.h i))⟩
      naturality _ _ φ := ConcreteCategory.hom_ext _ _ fun x => Cech.ext (ConcreteCategory.congr_hom (e.naturality φ) x.c)
        (funext fun i => ConcreteCategory.congr_hom (f.naturality φ) (x.b i)) }
  naturality _ _ _ := rfl

open SimplicialObject.Augmented in
lemma quasiIso_of_extra {X Y : SimplicialObject.Augmented (ModuleCat.{0} R)} (f : X ⟶ Y) (hf : IsIso (point.map f))
    (a : ExtraDegeneracy X) (b : ExtraDegeneracy Y) : QuasiIso ((drop ⋙ alternatingFaceMapComplex _).map f) := by
  have h1 : QuasiIso (AlternatingFaceMapComplex.ε.app X) := a.homotopyEquiv.quasiIso_hom
  have h2 : QuasiIso (AlternatingFaceMapComplex.ε.app Y) := b.homotopyEquiv.quasiIso_hom
  rw [← quasiIso_iff_comp_right _ (AlternatingFaceMapComplex.ε.app Y), AlternatingFaceMapComplex.ε.naturality f, Functor.comp_map]
  infer_instance

open SimplicialObject.Augmented in
theorem isEqv_cechAug (hg : ∀ K, Function.Surjective (g.app K)) : IsEqv R (cechAug g) := by
  refine isEqv_of_level R _ fun K => ?_
  choose s hs using hg K
  let X : SimplicialObject.Augmented Type := ⟨(level K).obj (cech g), C.obj K, (level K).map (cechAug g)⟩
  let f : X ⟶ SimplicialObject.Augmented.const.obj (C.obj K) := ⟨(level K).map (cechAug g), 𝟙 _, rfl⟩
  let t (n) (x : Cech g n K) : Cech g (n + 1) K := ⟨x.c, Fin.cons (s x.c) x.b, Fin.cases (hs _) x.h⟩
  have a : ExtraDegeneracy X :=
    { s' := ↾fun c => ⟨c, fun _ => s c, fun _ => hs c⟩
      s n := ↾(t n)
      s'_comp_ε := rfl
      s₀_comp_δ₁ := ConcreteCategory.hom_ext _ _ fun x => by
        apply Cech.ext
        · rfl
        refine funext fun j : Fin 1 => ?_
        obtain rfl : j = 0 := Subsingleton.elim _ _
        rfl
      s_comp_δ₀ _ := rfl
      s_comp_δ n i := ConcreteCategory.hom_ext _ _ fun x => (by
        apply Cech.ext
        · rfl
        refine funext fun j : Fin (n + 2) => ?_
        cases j using Fin.cases with
        | zero => exact congrArg (t (n + 1) x).b (Fin.succ_succAbove_zero i)
        | succ j => exact congrArg (t (n + 1) x).b (Fin.succ_succAbove_succ i j))
      s_comp_σ n i := ConcreteCategory.hom_ext _ _ fun x => (by
        apply Cech.ext
        · rfl
        refine funext fun j : Fin (n + 3) => ?_
        cases j using Fin.cases with
        | zero => rfl
        | succ j => exact congrArg (t n x).b (Fin.succ_predAbove_succ i j)) }
  exact quasiIso_of_extra R (((whiskering _ _).obj (ModuleCat.free R)).map f)
    (inferInstanceAs (IsIso ((ModuleCat.free R).map (𝟙 (C.obj K))))) (a.map _) ((ExtraDegeneracy.const _).map _)
end cech

theorem isEqv_pushout_prod {A B Z P : GammaSet₂} (f : A ⟶ B) (z : 𝟙_ GammaSet₂ ⟶ Z) (hf : Function.Bijective (f.app .nil))
    (hZ : Subsingleton (Z.obj .nil)) {l : B ⟶ P} {r : A ⊗ Z ⟶ P} (s : IsPushout f (lift (𝟙 A) (toUnit A ≫ z)) l r)
    (w : P ⟶ B ⊗ Z) (hl : l ≫ w = lift (𝟙 B) (toUnit B ≫ z)) (hr : r ≫ w = f ▷ Z) : IsEqv R (disc.map w) := by
  let p := CategoryTheory.Prod.fst FinPt FinPt
  let Z' := CategoryTheory.Prod.snd FinPt FinPt ⋙ Z
  let z' : 𝟙_ _ ⟶ Z' := Functor.whiskerLeft (CategoryTheory.Prod.snd FinPt FinPt) z
  let i (X : GammaSet₂) : p ⋙ X ⟶ (p ⋙ X) ⊗ Z' := lift (𝟙 _) (toUnit _ ≫ z')
  let f' := Functor.whiskerLeft p f
  have hi (X K) : IsIso ((i X).app (K, .nil)) := (isIso_iff_bijective _).2
    ⟨fun _ _ h => congrArg _root_.Prod.fst h, fun x => ⟨x.1, _root_.Prod.ext rfl (hZ.elim _ _)⟩⟩
  obtain ⟨P', l', r', s'⟩ : ∃ (P' : _) (l' : _ ⟶ P') (r' : _), IsPushout f' (i A) l' r' := ⟨_, _, _, .of_hasPushout _ _⟩
  obtain ⟨w', hl', hr'⟩ := s'.exists_desc (i B) (f' ▷ Z') rfl
  have h := isEqv_of_bifunctor R w' (fun K => by
    have := hi A K
    have := hi B K
    have t : IsPushout (f'.app (K, .nil)) ((i A).app _) (l'.app _) (r'.app _) := s'.map ((evaluation _ _).obj (K, FinPt.nil))
    have := t.isIso_inl_of_isIso
    exact IsIso.of_isIso_fac_left (f := l'.app (K, .nil)) (NatTrans.congr_app hl' (K, .nil))) (fun K => by
    have : IsIso (f'.app (.nil, K)) := (isIso_iff_bijective _).2 hf
    have : IsIso ((f' ▷ Z').app (.nil, K)) := (isIso_iff_bijective _).2 (hf.prodMap Function.bijective_id)
    have t : IsPushout (f'.app (.nil, K)) ((i A).app _) (l'.app _) (r'.app _) := s'.map ((evaluation _ _).obj (FinPt.nil, K))
    have := t.isIso_inr_of_isIso
    exact IsIso.of_isIso_fac_left (f := r'.app (.nil, K)) (NatTrans.congr_app hr' (.nil, K)))
  let d := (Functor.whiskeringLeft _ _ Type).obj (Functor.diag FinPt)
  have t : IsPushout f (lift (𝟙 A) (toUnit A ≫ z)) (d.map l') (d.map r') := s'.map d
  have : w = (s.isoIsPushout _ _ t).hom ≫ d.map w' := s.hom_ext
    (by rw [IsPushout.inl_isoIsPushout_hom_assoc, hl]; exact (congrArg d.map hl').symm)
    (by rw [IsPushout.inr_isoIsPushout_hom_assoc, hr]; exact (congrArg d.map hr').symm)
  rw [this, Functor.map_comp]
  exact eqv_comp (eqv_iso _) h

section
variable {A B : FinPt ⥤ GrpCat.{0}} {C : GammaSet₂}
abbrev und (A : FinPt ⥤ GrpCat.{0}) : GammaSet₂ := A ⋙ forget GrpCat
abbrev underlyingMap (f : A ⟶ B) : und A ⟶ und B := Functor.whiskerRight f _

def tup (A : FinPt ⥤ GrpCat.{0}) (n : ℕ) : GammaSet₂ where
  obj K := {a : Fin (n + 1) → A.obj K // a 0 = 1}
  map f := ↾fun a => ⟨fun i => A.map f (a.1 i), (congrArg _ a.2).trans (map_one _)⟩
  map_id _ := ConcreteCategory.hom_ext _ _ fun _ => Subtype.ext (funext fun _ => mid A _)
  map_comp f g := ConcreteCategory.hom_ext _ _ fun _ => Subtype.ext (funext fun _ => (mm A f g _).symm)

def tupleOne (A : FinPt ⥤ GrpCat.{0}) (n : ℕ) : 𝟙_ GammaSet₂ ⟶ tup A n where
  app _ := ↾fun _ => ⟨1, rfl⟩
  naturality _ _ f := ConcreteCategory.hom_ext _ _ fun _ => Subtype.ext (funext fun _ => (map_one (A.map f).hom).symm)

variable (f : A ⟶ B) (g : und B ⟶ C) (h : ∀ K (b b' : B.obj K), g.app K b' = g.app K b ↔ ∃ a, b * f.app K a = b') (n : ℕ)

def shear : und B ⊗ tup A n ⟶ cechObj g n where
  app K := ↾fun x : B.obj K × (tup A n).obj K => ⟨g.app K x.1, fun i => (x.1 * f.app K (x.2.1 i) : B.obj K), fun _ => (h K _ _).2 ⟨_, rfl⟩⟩
  naturality K L φ := ConcreteCategory.hom_ext _ _ fun x : B.obj K × (tup A n).obj K =>
    Cech.ext (ConcreteCategory.congr_hom (g.naturality φ) x.1) (funext fun i => by
      show B.map φ x.1 * f.app L (A.map φ (x.2.1 i)) = B.map φ (x.1 * f.app K (x.2.1 i))
      rw [map_mul, nat])

lemma one_shear : lift (𝟙 _) (toUnit _ ≫ tupleOne A n) ≫ shear f g h n = (toCech g).app (op ⦋n⦌) :=
  GammaSet₂.hom_ext fun K (b : B.obj K) => Cech.ext rfl (funext fun _ => by
    show b * f.app K 1 = b
    rw [map_one, mul_one])

lemma isIso_shear (hf : ∀ K, Function.Injective (f.app K)) : IsIso (shear f g h n) := by
  refine (NatTrans.isIso_iff_isIso_app _).2 fun K => (isIso_iff_bijective _).2 ⟨fun (x y : B.obj K × (tup A n).obj K) e => ?_, fun x => ?_⟩
  · have e' (i) : x.1 * f.app K (x.2.1 i) = y.1 * f.app K (y.2.1 i) := congrArg (Cech.b · i) e
    have : x.1 = y.1 := by simpa only [x.2.2, y.2.2, map_one, mul_one] using e' 0
    rw [this] at e'
    exact _root_.Prod.ext this (Subtype.ext (funext fun i => hf K (mul_left_cancel (e' i))))
  · choose a ha using fun i => (h K (x.b 0) (x.b i)).1 ((x.h i).trans (x.h 0).symm)
    exact ⟨(x.b 0, ⟨a, hf K ((mul_eq_left.1 (ha 0)).trans (map_one _).symm)⟩), Cech.ext (x.h 0) (funext ha)⟩

include h in
theorem isEqv_of_cosets (hB : Subsingleton (B.obj .nil)) (hf : ∀ K, Function.Injective (f.app K))
    (hg : ∀ K, Function.Surjective (g.app K)) {P : GammaSet₂} {l : und B ⟶ P} {r : 𝟙_ GammaSet₂ ⟶ P}
    (s : IsPushout (underlyingMap f) (toUnit _) l r) (u : P ⟶ C) (hu : l ≫ u = g) : IsEqv R (disc.map u) := by
  let t := toUnit (und A)
  have w₀ : underlyingMap f ≫ g = t ≫ r ≫ u := by rw [← hu, s.w_assoc]
  have w₁ (K) (a : A.obj K) : g.app K (f.app K a) = u.app K (r.app K ⟨⟩) := by
    have := ConcreteCategory.congr_hom (NatTrans.congr_app w₀ K) a
    exact this
  obtain ⟨W, l', r', s'⟩ : ∃ (W : _) (l' : _ ⟶ W) (r' : _), IsPushout (disc.map (underlyingMap f)) (toCech t) l' r' :=
    ⟨_, _, _, .of_hasPushout _ _⟩
  obtain ⟨w, hl, hr⟩ := s'.exists_desc (toCech g) (cechMap g t _ _ w₀)
    (GSp.hom_ext fun _ K x => Cech.ext (w₁ K x) rfl)
  obtain ⟨v, vl, vr⟩ := s'.exists_desc (disc.map l) (cechAug t ≫ disc.map r) (congrArg disc.map s.w)
  have sn (n) : IsPushout (underlyingMap f) ((toCech t).app n) (l'.app n) (r'.app n) := s'.map ((evaluation _ _).obj n)
  have hv : IsEqv R v := by
    have : Mono (underlyingMap f) := (NatTrans.mono_iff_mono_app _).2 fun K => (mono_iff_injective _).2 (hf K)
    have : Mono r' := (NatTrans.mono_iff_mono_app _).2 fun n => Adhesive.mono_of_isPushout_of_mono_left (sn n)
    have s₂ : IsPushout r' (cechAug t) v (disc.map r) := IsPushout.of_top (by rw [vl]; exact s.map disc) vr s'
    exact (isEqv_pushout R s₂).2.1 (isEqv_cechAug R t fun K _ => ⟨(1 : A.obj K), rfl⟩)
  have hw : IsEqv R w := isEqv_of_terms R _ fun m => by
    let n := m.unop.len
    have hA (K) (b b' : A.obj K) : t.app K b' = t.app K b ↔ ∃ a, b * NatTrans.app (𝟙 A) K a = b' :=
      ⟨fun _ => ⟨b⁻¹ * b', mul_inv_cancel_left b b'⟩, fun _ => rfl⟩
    have := isIso_shear (𝟙 A) t hA n fun _ => Function.injective_id
    have := isIso_shear f g h n hf
    have s₃ : IsPushout (underlyingMap f) (lift (𝟙 _) (toUnit _ ≫ tupleOne A n)) (l'.app m) (shear (𝟙 A) t hA n ≫ r'.app m) :=
      (sn m).of_iso' (Iso.refl _) (Iso.refl _) (asIso (shear (𝟙 A) t hA n)) (Iso.refl _) rfl (one_shear (𝟙 A) t hA n).symm rfl rfl
    have e := isEqv_pushout_prod R (underlyingMap f) (tupleOne A n) ⟨hf _, fun _ => ⟨(1 : A.obj _), hB.elim _ _⟩⟩
      ⟨fun _ _ => Subtype.ext (funext fun _ => hf _ (hB.elim _ _))⟩ s₃ (w.app m ≫ inv (shear f g h n))
      (by rw [← Category.assoc, IsIso.comp_inv_eq, one_shear]; exact NatTrans.congr_app hl m)
      (by
        rw [← Category.assoc, IsIso.comp_inv_eq, Category.assoc, ← NatTrans.comp_app, hr]
        exact GammaSet₂.hom_ext fun K x => Cech.ext (w₁ K x.1).symm
          (funext fun _ => map_mul (f.app K).hom _ _))
    have e' := eqv_comp e (eqv_iso (disc.map (shear f g h n)))
    rwa [← Functor.map_comp, Category.assoc, IsIso.inv_hom_id, Category.comp_id] at e'
  have : v ≫ disc.map u = w ≫ cechAug g := s'.hom_ext
    (by rw [reassoc_of% vl, reassoc_of% hl]; exact congrArg disc.map hu) (by rw [reassoc_of% vr, reassoc_of% hr]; rfl)
  rw [← eqv_comp_iff hv, this]
  exact eqv_comp hw (isEqv_cechAug R g hg)
end

theorem isEqv_of_exact' {A B C : SimplicialGammaGroup} (f : A ⟶ B) (g : B ⟶ C) (hB : Reduced (ofGrp.obj B))
    (hf : ∀ n K, Function.Injective ((f.app n).app K)) (hg : ∀ n K, Function.Surjective ((g.app n).app K))
    (h : ∀ n K, ((g.app n).app K).hom.ker = ((f.app n).app K).hom.range)
    (u : collapse.obj (Arrow.mk (ofGrp.map f)) ⟶ ofGrp.obj C) (hu : pushout.inl _ _ ≫ u = ofGrp.map g) : IsEqv R u := by
  refine isEqv_of_terms R _ fun n => ?_
  have s := (IsPushout.of_hasPushout (ofGrp.map f) (toUnit _)).map ((evaluation _ _).obj n)
  refine isEqv_of_cosets R (f.app n) (underlyingMap (g.app n)) (fun K b b' => ?_) (hB n).some.instSubsingleton (hf n) (hg n) s
    (u.app n) (NatTrans.congr_app hu n)
  refine (((g.app n).app K).hom.eq_iff (x := b') (y := b)).trans ?_
  rw [h]
  exact exists_congr fun _ => eq_inv_mul_iff_mul_eq

end ArtinAllFields.GammaSpaceModel.FibrantReplacement
