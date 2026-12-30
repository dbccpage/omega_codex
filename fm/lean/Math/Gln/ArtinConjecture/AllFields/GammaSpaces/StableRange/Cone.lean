import Gln.ArtinConjecture.AllFields.GammaSpaces.Delooping.Defs
open CategoryTheory Limits Simplicial Opposite AlgebraicTopology MonoidalCategory
noncomputable section
namespace ArtinAllFields.GammaSpaceModel.StableRange

variable {K L M : FinPt} {n m : SimplexCategoryᵒᵖ}

@[reassoc] lemma mc {C : Type*} [Category* C] (G : FinPt ⥤ C) (f : K ⟶ L) (g : L ⟶ M) : G.map f ≫ G.map g = G.map (f ≫ g) :=
  (G.map_comp f g).symm
lemma gammaSet_map_map (G : GammaSet₂) (f : K ⟶ L) (g : L ⟶ M) (x) : G.map g (G.map f x) = G.map (f ≫ g) x := by simp
@[simp] lemma null_nil : FinPt.null .nil .nil = 𝟙 _ := FinPt.hom_ext fun k => k.elim

def wd (K L : FinPt) : FinPt := .wedge K L
def winl (K L : FinPt) : K ⟶ wd K L := ⟨fun k => some (.inl k)⟩
def winr (K L : FinPt) : L ⟶ wd K L := ⟨fun k => some (.inr k)⟩
def wedgeDesc (f : K ⟶ M) (g : L ⟶ M) : wd K L ⟶ M := ⟨Sum.elim f.fn g.fn⟩
@[reassoc (attr := simp)] lemma wedge_inl_comp_wedgeDesc (f : K ⟶ M) (g : L ⟶ M) : winl K L ≫ wedgeDesc f g = f := rfl
@[reassoc (attr := simp)] lemma wedge_inr_comp_wedgeDesc (f : K ⟶ M) (g : L ⟶ M) : winr K L ≫ wedgeDesc f g = g := rfl
lemma wedge_hom_ext_inl_inr {f g : wd K L ⟶ M} (h : winl K L ≫ f = winl K L ≫ g ∧ winr K L ≫ f = winr K L ≫ g) : f = g :=
  FinPt.hom_ext (Sum.rec (congrFun (congrArg FinPt.Hom.fn h.1)) (congrFun (congrArg FinPt.Hom.fn h.2)))

@[reducible] def mkHom {X Y : GSp} (f : ∀ n K, (X.obj n).obj K ⟶ (Y.obj n).obj K)
    (h : ∀ n K L (u : K ⟶ L), (X.obj n).map u ≫ f n L = f n K ≫ (Y.obj n).map u)
    (h' : ∀ n m K (θ : n ⟶ m), (X.map θ).app K ≫ f m K = f n K ≫ (Y.map θ).app K) : X ⟶ Y where
  app n := ⟨f n, h n⟩
  naturality n m θ := NatTrans.ext (funext fun K => h' n m K θ)

lemma ext₂ {X Y : GSp} {f g : X ⟶ Y} (h : ∀ n K, (f.app n).app K = (g.app n).app K) : f = g :=
  NatTrans.ext (funext fun n => NatTrans.ext (funext (h n)))

@[reducible] def base : GSp ⥤ GSp where
  obj X :=
    { obj n := { obj _ := (X.obj n).obj .nil, map _ := 𝟙 _ }
      map θ := { app _ := (X.map θ).app .nil }
      map_id := ((level .nil ⋙ cst).obj X).map_id
      map_comp := ((level .nil ⋙ cst).obj X).map_comp }
  map f := { app n := { app _ := (f.app n).app .nil }, naturality := ((level .nil ⋙ cst).map f).naturality }
  map_id _ := rfl
  map_comp _ _ := rfl

scoped macro "gsimp" "[" l:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| simp [mc, mc_assoc, -Functor.map_comp, $l,*])

def ε : 𝟭 GSp ⟶ base where
  app X := mkHom (X := X) (fun n K => (X.obj n).map (FinPt.null K .nil)) (by gsimp []) (by gsimp [])
  naturality _ _ f := ext₂ fun n _ => ((f.app n).naturality _).symm

def β (X : GSp) : base.obj X ⟶ X := mkHom (fun n K => (X.obj n).map (FinPt.null .nil K)) (by gsimp []) (by gsimp [])

lemma β_nat {X Y : GSp} (f : X ⟶ Y) : β X ≫ f = base.map f ≫ β Y := ext₂ fun n _ => (f.app n).naturality _

@[reassoc (attr := simp)] lemma β_ε (X : GSp) : β X ≫ ε.app X = 𝟙 _ := ext₂ (by gsimp [β, ε])

instance (X : GSp) : IsSplitMono (β X) := .mk' ⟨ε.app X, β_ε X⟩

def SimplicialEndofunctor.π (Φ : SimplicialEndofunctor) : Φ.along ⟶ base where
  app X := mkHom (fun n K => (X.obj n).map (FinPt.null _ .nil)) (by gsimp []) (by gsimp [])
  naturality _ _ f := ext₂ fun n _ => ((f.app n).naturality _).symm

def SimplicialEndofunctor.b (Φ : SimplicialEndofunctor) : base ⟶ Φ.along where
  app X := mkHom (fun n K => (X.obj n).map (FinPt.null .nil _)) (by gsimp []) (by gsimp [])
  naturality _ _ f := ext₂ fun n _ => ((f.app n).naturality _).symm

instance (Φ : SimplicialEndofunctor) : PreservesColimitsOfSize.{0, 0} Φ.along :=
  ⟨preservesColimitsOfShape_of_evaluation _ _ fun n => preservesColimitsOfShape_of_evaluation _ _ fun K =>
    inferInstanceAs (PreservesColimitsOfShape _ ((evaluation _ GammaSet₂).obj n ⋙ (evaluation _ _).obj (Φ.obj n K)))⟩

instance (Φ : SimplicialEndofunctor) : Φ.along.PreservesMonomorphisms :=
  ⟨fun f _ => (NatTrans.mono_iff_mono_app _).2 fun n => (NatTrans.mono_iff_mono_app _).2 fun K =>
    inferInstanceAs (Mono ((f.app n).app (Φ.obj n K)))⟩

def vx (k : Fin 2) (n : SimplexCategoryᵒᵖ) : (Δ[1] : SSet.{0}).obj n := SSet.stdSimplex.const 1 k n
@[simp] lemma interval_map_vertex (k) (θ : n ⟶ m) : (Δ[1] : SSet.{0}).map θ (vx k n) = vx k m := rfl

open SSet.stdSimplex

lemma t_ext {s t : (Δ[1] : SSet.{0}).obj n} (h : ∀ i, asOrderHom s i = asOrderHom t i) : s = t :=
  congrArg (objMk (n := ⦋1⦌) (m := n)) (OrderHom.ext _ _ (funext h))

@[simp] lemma interval_vertex_zero_ne_one : vx 0 n ≠ vx 1 n := fun h => absurd (congrArg (asOrderHom · 0) h) (by decide : (0 : Fin 2) ≠ 1)

def V : (Δ[1] : SSet.{0}).Subcomplex where
  obj n := {vx 0 n}
  map θ := by rintro _ rfl; rfl

lemma interval_vertex_mem_boundary (k) : vx k n ∈ (SSet.boundary 1).obj n := fun h => by
  obtain ⟨i, (hi : k = k + 1)⟩ := h (k + 1)
  omega

lemma of_mem_bd {t} (h : t ∈ (SSet.boundary 1).obj n) : t = vx 0 n ∨ t = vx 1 n := by
  obtain ⟨k, hk⟩ := not_forall.1 h
  have : ∀ k : Fin 2, (∀ a, a ≠ k → a = 0) ∨ ∀ a, a ≠ k → a = 1 := by decide
  refine (this k).imp ?_ ?_ <;> exact fun h => t_ext fun i => h _ (not_exists.1 hk i)

@[simp] lemma coneInclusion_vertex_zero : cin (V.obj n) K (vx 0 n) = FinPt.null _ _ := copower_inclusion_eq_null_of_mem rfl
@[simp] lemma cin_boundary_eq_null (k) : cin ((SSet.boundary 1).obj n) K (vx k n) = FinPt.null _ _ := copower_inclusion_eq_null_of_mem (interval_vertex_mem_boundary k)

@[simp] lemma copowerDesc_null {T : Type} [Finite T] (A : Set T) (h) : copowerDesc A (fun _ => FinPt.null K L) h = FinPt.null _ _ := rfl

abbrev IntervalEndofunctor : SimplicialEndofunctor := sm V
abbrev S1 : SimplicialEndofunctor := sm (SSet.boundary 1)
abbrev P : GSp ⥤ GSp := IntervalEndofunctor.along
abbrev T : GSp ⥤ GSp := S1.along

abbrev intervalToCircle (n K) : IntervalEndofunctor.obj n K ⟶ S1.obj n K := copowerDesc _ (cin _ K) (by rintro _ rfl; simp)

open scoped Classical in
abbrev circleToInterval (n K) : S1.obj n K ⟶ IntervalEndofunctor.obj n K :=
  copowerDesc _ (fun t => if t = vx 1 n then FinPt.null _ _ else cin _ K t) fun t h => by obtain rfl | rfl := of_mem_bd h <;> simp

open scoped Classical in
@[reducible] def isoI (n K) : IntervalEndofunctor.obj n K ≅ wd K (S1.obj n K) where
  hom := copowerDesc _ (fun t => if t = vx 1 n then winl _ _ else cin _ K t ≫ winr _ _) (by rintro _ rfl; simp)
  inv := wedgeDesc (cin _ K (vx 1 n)) (circleToInterval n K)
  hom_inv_id := cop_ext fun t => by by_cases h : t = vx 1 n <;> simp [h]
  inv_hom_id := wedge_hom_ext_inl_inr ⟨by simp, cop_ext fun t => by by_cases h : t = vx 1 n <;> simp [h]⟩

def ιP : 𝟭 GSp ⟶ P where
  app X := mkHom (X := X) (fun n K => (X.obj n).map (cin _ K (vx 1 n))) (by gsimp []) (by gsimp [])
  naturality _ _ f := ext₂ fun n _ => ((f.app n).naturality _).symm

def coneToCircleMap : P ⟶ T where
  app X := mkHom (fun n K => (X.obj n).map (intervalToCircle n K)) (by intros; gsimp []; exact congrArg _ (cop_ext (by simp)))
    (by intros; gsimp []; congr 2; exact cop_ext (by simp))
  naturality _ _ f := ext₂ fun n _ => ((f.app n).naturality _).symm

instance (X : GSp) : Mono (ιP.app X) := (NatTrans.mono_iff_mono_app _).2 fun n => (NatTrans.mono_iff_mono_app _).2 fun K =>
  have : IsSplitMono (cin (V.obj n) K (vx 1 n)) := .mk' ⟨(isoI n K).hom ≫ wedgeDesc (𝟙 K) (FinPt.null _ _), by simp⟩
  inferInstanceAs (Mono ((X.obj n).map (cin (V.obj n) K (vx 1 n))))

lemma cone_inclusion_comp_quotient (X : GSp) : ιP.app X ≫ coneToCircleMap.app X = ε.app X ≫ S1.b.app X := ext₂ (by gsimp [ιP, coneToCircleMap, ε, SimplicialEndofunctor.b])
@[reassoc (attr := simp)] lemma ιP_π (X : GSp) : ιP.app X ≫ IntervalEndofunctor.π.app X = ε.app X := ext₂ (by gsimp [ιP, ε, SimplicialEndofunctor.π])
@[reassoc (attr := simp)] lemma qP_comp_pi (X : GSp) : coneToCircleMap.app X ≫ S1.π.app X = IntervalEndofunctor.π.app X := ext₂ (by gsimp [coneToCircleMap, SimplicialEndofunctor.π])
@[reassoc (attr := simp)] lemma b_π (Φ : SimplicialEndofunctor) (X : GSp) : Φ.b.app X ≫ Φ.π.app X = 𝟙 _ := ext₂ (by gsimp [SimplicialEndofunctor.b, SimplicialEndofunctor.π])
lemma ε_β_T (X : GSp) : ε.app (T.obj X) ≫ β _ = S1.π.app X ≫ S1.b.app X := ext₂ (by gsimp [SimplicialEndofunctor.b, SimplicialEndofunctor.π, ε, β])
lemma T_ε_β (X : GSp) : T.map (ε.app X ≫ β X) = ε.app (T.obj X) ≫ β _ := ext₂ (by gsimp [ε, β])

def tmin (s t : (Δ[1] : SSet.{0}).obj n) : (Δ[1] : SSet.{0}).obj n := objMk (asOrderHom s ⊓ asOrderHom t)
@[simp] lemma map_tmin (s t) (θ : n ⟶ m) : (Δ[1] : SSet.{0}).map θ (tmin s t) = tmin (Δ[1].map θ s) (Δ[1].map θ t) := rfl
@[simp] lemma zero_tmin (t) : tmin (vx 0 n) t = vx 0 n := t_ext fun i => min_eq_left (Fin.zero_le (asOrderHom t i))
@[simp] lemma tmin_zero (t) : tmin t (vx 0 n) = vx 0 n := t_ext fun i => min_eq_right (Fin.zero_le (asOrderHom t i))
@[simp] lemma tmin_one (t) : tmin t (vx 1 n) = t := t_ext fun i => min_eq_left (Fin.le_last (asOrderHom t i))

def contrAt (X : GSp) (t : (Δ[1] : SSet.{0}).obj n) : (P.obj X).obj n ⟶ (P.obj X).obj n where
  app K := (X.obj n).map (copowerDesc _ (fun s => cin _ K (tmin s t)) (by rintro _ rfl; simp))
  naturality K L f := by gsimp []; exact congrArg _ (cop_ext (by simp))

lemma contrAt_map (X : GSp) (t) (θ : n ⟶ m) : (P.obj X).map θ ≫ contrAt X (Δ[1].map θ t) = contrAt X t ≫ (P.obj X).map θ :=
  NatTrans.ext (funext fun K => by gsimp [contrAt]; congr 2; exact cop_ext (by simp))

lemma contrAt_nat {X Y : GSp} (f : X ⟶ Y) (t) : contrAt X t ≫ (P.map f).app n = (P.map f).app n ≫ contrAt Y t :=
  NatTrans.ext (funext fun _ => (f.app n).naturality _)

lemma contrAt_zero (X : GSp) : contrAt X (vx 0 n) = (IntervalEndofunctor.π.app X ≫ β X ≫ ιP.app X).app n :=
  NatTrans.ext (funext fun K => by gsimp [contrAt, SimplicialEndofunctor.π, β, ιP])

lemma contrAt_one (X : GSp) : contrAt X (vx 1 n) = 𝟙 _ :=
  NatTrans.ext (funext fun K => (congrArg (X.obj n).map (cop_ext (by simp))).trans ((X.obj n).map_id (IntervalEndofunctor.obj n K)))

def contr (X : GSp) : cst.obj Δ[1] ⊗ P.obj X ⟶ P.obj X :=
  mkHom (fun n K => ↾fun x => (contrAt X x.1).app K x.2)
    (fun _ _ _ u => ConcreteCategory.hom_ext _ _ fun x => ConcreteCategory.congr_hom ((contrAt X x.1).naturality u) x.2)
    fun _ _ K θ => ConcreteCategory.hom_ext _ _ fun x => ConcreteCategory.congr_hom (congr_app (contrAt_map X x.1 θ) K) x.2

def RelativeSuspension : GSp ⥤ GSp := pushout ιP ε
def sl : P ⟶ RelativeSuspension := pushout.inl _ _
def sr : base ⟶ RelativeSuspension := pushout.inr _ _
lemma sq' : IsPushout ιP ε sl sr := .of_hasPushout _ _
attribute [irreducible] sl sr RelativeSuspension
lemma sq (X : GSp) : IsPushout (ιP.app X) (ε.app X) (sl.app X) (sr.app X) := sq'.app X

def toT : RelativeSuspension ⟶ T := sq'.desc coneToCircleMap S1.b (NatTrans.ext (funext cone_inclusion_comp_quotient))
@[reassoc (attr := simp)] lemma suspension_inl_comp_toCircleSmash (X : GSp) : sl.app X ≫ toT.app X = coneToCircleMap.app X := congr_app (sq'.inl_desc coneToCircleMap S1.b _) X
@[reassoc (attr := simp)] lemma suspension_inr_comp_toCircleSmash (X : GSp) : sr.app X ≫ toT.app X = S1.b.app X := congr_app (sq'.inr_desc coneToCircleMap S1.b _) X
attribute [irreducible] toT

def Lin (X : GammaSet₂) : Prop := ∀ K (x : X.obj K), ∃ (u : .one ⟶ K) (y : X.obj .one), X.map u y = x

def pnt (k : Option K) : FinPt.one ⟶ K := ⟨fun _ => k⟩

lemma one_cop {T : Type} [Finite T] (t₀ : T) {A : Set T} (u : .one ⟶ cop A K) : ∃ v t, v ≫ cin A K t = u := by
  rcases h : u.fn () with _ | x
  · exact ⟨FinPt.null _ _, t₀, FinPt.hom_ext fun _ => h.symm⟩
  · exact ⟨pnt (some x.2), x.1.1, FinPt.hom_ext fun _ => (copower_inclusion_apply x).trans h.symm⟩

lemma Lin.at {X : GammaSet₂} (h : Lin X) (n) : Lin (S1.at n X) := fun K x => by
  obtain ⟨u, y, rfl⟩ := h _ x
  obtain ⟨v, t, rfl⟩ := one_cop (vx 0 n) u
  exact ⟨v, X.map (cin _ _ t) y, (gammaSet_map_map X _ _ y).trans (congrArg (X.map · y) (by simp))⟩

lemma isPushout_split (G : GammaSet₂) (i : K ⟶ L) (q : L ⟶ M) (j : M ⟶ L) (h₁ : i ≫ q = FinPt.null _ _) (h₂ : j ≫ q = 𝟙 _)
    (h : ∀ x, (∃ y, G.map i y = x) ∨ ∃ y, G.map j y = x) :
    IsPushout (G.map i) (G.map (FinPt.null K .nil)) (G.map q) (G.map (FinPt.null .nil M)) := by
  have w : G.map i ≫ G.map q = G.map (FinPt.null K .nil) ≫ G.map (FinPt.null .nil M) := by gsimp [h₁]
  have k (s : PushoutCocone (G.map i) (G.map (FinPt.null K .nil))) : G.map (FinPt.null .nil M) ≫ G.map j ≫ s.inl = s.inr := by
    have := G.map (FinPt.null .nil K) ≫= s.condition
    revert this; gsimp []
  refine .of_isColimit (PushoutCocone.IsColimit.mk w (fun s => G.map j ≫ s.inl) (fun s => ?_) k fun s m e _ => ?_)
  · refine ConcreteCategory.hom_ext _ _ fun x => ?_
    obtain ⟨y, rfl⟩ | ⟨y, rfl⟩ := h x
    · have : G.map i ≫ G.map q ≫ G.map j ≫ s.inl = G.map i ≫ s.inl := by rw [reassoc_of% w, k, s.condition]
      exact ConcreteCategory.congr_hom this y
    · have : G.map j ≫ G.map q ≫ G.map j ≫ s.inl = G.map j ≫ s.inl := by rw [mc_assoc, h₂]; simp
      exact ConcreteCategory.congr_hom this y
  · gsimp [← e, h₂]

lemma isIso_of_pushouts {C : Type*} [Category* C] {A B E D D' : C} {f : A ⟶ B} {g : A ⟶ E} {u : B ⟶ D} {v u' v'} (m : D ⟶ D')
    (s : IsPushout f g u v) (h : u ≫ m = u') (h' : v ≫ m = v') (s' : IsPushout f g u' v') : IsIso m := by
  rw [show m = (s.isoIsPushout _ _ s').hom from s.hom_ext (by simpa) (by simpa)]
  infer_instance

lemma isIso_suspension_toCircleSmash_of_linear {X : GSp} (h : ∀ n, Lin (X.obj n)) : IsIso (toT.app X) := by
  refine (NatTrans.isIso_iff_isIso_app _).2 fun n => (NatTrans.isIso_iff_isIso_app _).2 fun K => ?_
  refine isIso_of_pushouts _ (((sq X).app n).app K) (congr_app (congr_app (suspension_inl_comp_toCircleSmash X) n) K) (congr_app (congr_app (suspension_inr_comp_toCircleSmash X) n) K) ?_
  refine isPushout_split (X.obj n) (cin _ K (vx 1 n)) (intervalToCircle n K) (circleToInterval n K) (by simp)
    (cop_ext fun t => by by_cases h : t = vx 1 n <;> simp [h]) fun x => ?_
  obtain ⟨u, y, rfl⟩ := h n _ x
  obtain ⟨v, t, rfl⟩ := one_cop (vx 0 n) u
  by_cases ht : t = vx 1 n
  · exact .inl ⟨(X.obj n).map v y, by simp [ht]⟩
  · exact .inr ⟨(X.obj n).map (v ≫ cin _ _ t) y, (gammaSet_map_map _ _ _ y).trans (congrArg ((X.obj n).map · y) (by simp [ht]))⟩

lemma reduced_T {X : GSp} (h : Reduced X) : Reduced (T.obj X) := fun n => (h n).map
  ((X.obj n).mapIso (X := S1.obj n .nil) (Y := .nil) ⟨FinPt.null _ _, FinPt.null _ _, FinPt.hom_ext fun k => k.2.elim, by simp⟩).toEquiv.symm.uniqueCongr

end ArtinAllFields.GammaSpaceModel.StableRange
