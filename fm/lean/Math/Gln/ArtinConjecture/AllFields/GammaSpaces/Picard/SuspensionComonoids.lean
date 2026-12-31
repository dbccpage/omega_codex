import Gln.ArtinConjecture.AllFields.GammaSpaces.DayConvolution.HomotopyCategory
import Gln.ArtinConjecture.AllFields.GammaSpaces.Picard.ComonoidSections
open CategoryTheory MonoidalCategory Limits Simplicial
noncomputable section
namespace ArtinAllFields.GammaSpaceModel.Pic
open DayConvolution₂ FinPt

section
variable {S T S' T' : Type} {X Y : GammaSet₂}

def gs (S : Type) : GammaSet₂ := (Functor.const _).obj S ⊗ GammaSet₂.unit
def gen (s : S) : (gs S).obj one := (s, pt)
def suspensionGammaSetMap (f : S → T) : gs S ⟶ gs T := ⟨fun _ => ↾fun x => (f x.1, x.2), fun _ _ _ => rfl⟩
def aug (S : Type) : gs S ⟶ GammaSet₂.unit := ⟨fun _ => ↾fun x => x.2, fun _ _ _ => rfl⟩

theorem exists_gen {K} (x : (gs S).obj K) : ∃ s u, (gs S).map u (gen s) = x := ⟨x.1, hom fun _ => x.2, rfl⟩

def gmk (x : S → X.obj one) : gs S ⟶ X := ⟨fun _ => ↾fun z => X.map (hom fun _ => z.2) (x z.1),
  fun _ _ u => ConcreteCategory.hom_ext _ _ fun z => (map_map X (hom fun _ => z.2) u (x z.1)).symm⟩

@[simp] theorem suspensionGammaSet_mk_generator (x : S → X.obj one) (s) : (gmk x).app _ (gen s) = x s := map_eq_self _ rfl
@[simp] theorem gmap_app_gen (f : S → T) (s) : (suspensionGammaSetMap f).app _ (gen s) = gen (f s) := rfl
@[simp] theorem aug_gen (s : S) : (aug S).app _ (gen s) = pt := rfl

theorem suspensionGammaSet_hom_ext {f g : gs S ⟶ X} (h : ∀ s, f.app _ (gen s) = g.app _ (gen s)) : f = g :=
  GammaSet₂.hom_ext fun K x => by obtain ⟨s, u, rfl⟩ := exists_gen x; simp only [app_map, h]

theorem day_hom_ext_generators {f g : day (gs S) (gs T) ⟶ X} (h : ∀ s t, f.app _ (dot (gen s) (gen t)) = g.app _ (dot (gen s) (gen t))) : f = g := ext₂ fun x y => by
  obtain ⟨s, u, rfl⟩ := exists_gen x
  obtain ⟨t, v, rfl⟩ := exists_gen y
  have : (day _ _).map (hom (L := smash one one) fun _ => some ((), ())) (dot (gen s) (gen t)) = DayConvolution₂.pair (gen s) (gen t) := (map_map ..).trans (map_eq_self _ rfl)
  rw [pair_map, ← this]
  simp only [app_map, h]

def dg (S : Type) : gs S ⟶ day (gs S) (gs S) := gmk fun s => dot (gen s) (gen s)

theorem dg_naturality (f : S → T) : suspensionGammaSetMap f ≫ dg T = dg S ≫ map (suspensionGammaSetMap f) (suspensionGammaSetMap f) := suspensionGammaSet_hom_ext fun _ => by simp [dg]
theorem suspension_diagonal_counit (S) : dg S ≫ map (aug S) (𝟙 _) ≫ unit _ = 𝟙 _ := suspensionGammaSet_hom_ext fun _ => by simp [dg]
theorem dg_coassoc (S) : dg S ≫ map (dg S) (𝟙 _) ≫ assoc _ _ _ = dg S ≫ map (𝟙 _) (dg S) := suspensionGammaSet_hom_ext fun _ => by simp [dg]
theorem dg_comp_swap (S) : dg S ≫ swap _ _ = dg S := suspensionGammaSet_hom_ext fun _ => by simp [dg]

theorem exists_day_cross_product (S T) : ∃ f : day (gs S) (gs T) ⟶ gs (S × T), ∀ s t, f.app _ (dot (gen s) (gen t)) = gen (s, t) := by
  obtain ⟨f, h⟩ := DayConvolution₂.exists_desc (X := gs S) (Y := gs T) (Z := gs (S × T))
    (fun a b x y => ((x.1, y.1), (smashMap (hom (K := one) (L := a) fun _ => x.2) (hom (K := one) (L := b) fun _ => y.2)).fn ((), ())))
    fun _ _ _ _ u v x y => Prod.ext rfl (congrArg (·.fn ((), ())) (smashMap_comp (hom (K := one) fun _ => x.2) u (hom (K := one) fun _ => y.2) v))
  exact ⟨f, fun s t => by rw [dot, app_map, h]; rfl⟩

def cr (S T) : day (gs S) (gs T) ⟶ gs (S × T) := (exists_day_cross_product S T).choose
@[simp] theorem cr_app_dot_gen (s t) : (cr S T).app _ (dot (gen s) (gen t)) = gen (s, t) := (exists_day_cross_product S T).choose_spec s t
theorem cross_product_naturality (f : S → S') (g : T → T') : map (suspensionGammaSetMap f) (suspensionGammaSetMap g) ≫ cr _ _ = cr _ _ ≫ suspensionGammaSetMap (Prod.map f g) := day_hom_ext_generators fun _ _ => by simp
theorem cr_comp_gmap_fst (S T) : cr S T ≫ suspensionGammaSetMap Prod.fst = map (𝟙 _) (aug T) ≫ swap _ _ ≫ unit _ := day_hom_ext_generators fun _ _ => by simp
theorem cr_comp_gmap_snd (S T) : cr S T ≫ suspensionGammaSetMap Prod.snd = map (aug S) (𝟙 _) ≫ unit _ := day_hom_ext_generators fun _ _ => by simp

def fs : Type ⥤ FlatGammaSet where
  obj S := ⟨gs S, .of_elements (fun x y e => ⟨one, gen x.1, hom fun _ => x.2, hom fun _ => y.2, rfl, Prod.ext (congrArg Prod.fst e :) rfl⟩)
    fun _ _ x e => ⟨one, gen x.1, hom fun _ => x.2, rfl, hom_ext fun _ => congrArg Prod.snd e⟩⟩
  map f := ⟨suspensionGammaSetMap f⟩
  map_id _ := rfl
  map_comp _ _ := rfl

theorem quotientSigma_ext {P : S → Prop} {s} {k l : ¬P s → Option T} (h : ∀ n, k n = l n) : (⟨s, k⟩ : Σ s, ¬P s → Option T) = ⟨s, l⟩ := by rw [funext h]

def qs (P : S → Prop) : GammaSet₂ where
  obj K := Σ s, ¬P s → Option K
  map u := ↾fun x => ⟨x.1, fun h => (x.2 h).bind u.fn⟩
  map_id _ := ConcreteCategory.hom_ext _ _ fun ⟨s, k⟩ => quotientSigma_ext (P := P) (s := s) (k := fun h => (k h).bind some) (l := k) fun h => by simp
  map_comp u v := ConcreteCategory.hom_ext _ _ fun x => quotientSigma_ext (fun h => (Option.bind_assoc (x.2 h) u.fn v.fn).symm)

theorem flat_suspension_quotient (P : S → Prop) : GammaSet₂.Flat (qs P) := (GammaSet₂.flat_sigmaCorepresentable fun s => of (PLift ¬P s)).of_iso <| NatIso.ofComponents
  (fun _ => ⟨↾fun x => ⟨x.1, fun h => x.2.fn ⟨h⟩⟩, ↾fun x => ⟨x.1, hom fun h => x.2 h.1⟩, rfl, rfl⟩) fun _ => rfl

def quotientGammaSetMap {P : S → Prop} {Q : T → Prop} (f : S ⟶ T) (h : ∀ s, P s → Q (f s)) : qs P ⟶ qs Q :=
  ⟨fun _ => ↾fun x => ⟨f x.1, fun n => x.2 (mt (h _) n)⟩, fun _ _ _ => rfl⟩

theorem qmap_congr_of_eq {P : S → Prop} {Q : T → Prop} {f g : S ⟶ T} (e : f = g) (h : ∀ s, P s → Q (f s)) : quotientGammaSetMap f h = quotientGammaSetMap g (e ▸ h) := by subst e; rfl

def toQ (P : S → Prop) : gs S ⟶ qs P := ⟨fun _ => ↾fun x => ⟨x.1, fun _ => x.2⟩, fun _ _ _ => rfl⟩

theorem dg_comp_map_toQ_eq_null_comp {P Q : S → Prop} (c : ∀ s, P s ∨ Q s) (z : gs S ⟶ gs S) (hz : ∀ s, z.app _ (gen s) = (gs S).map (null _ _) (gen s)) :
    dg S ≫ map (toQ P) (toQ Q) = z ≫ dg S ≫ map (toQ P) (toQ Q) := suspensionGammaSet_hom_ext fun s => by
  have k {P : S → Prop} (h : P s) : (toQ P).app _ (gen s) = (qs P).map (null _ _) ((toQ P).app _ (gen s)) := quotientSigma_ext (fun n => (n h).elim)
  simp only [comp_app, hz, app_map, dg, suspensionGammaSet_mk_generator, map_dot]
  rcases c s with h | h <;> rw [k h] <;> simp only [dot, pair_left, pair_right, map_map] <;> rfl

theorem isPushout_types {A B C E : Type} {l : A ⟶ B} {t : A ⟶ C} {b : B ⟶ E} {r : C ⟶ E} (c : t ≫ r = l ≫ b) (il : Function.Injective l) (ir : Function.Injective r)
    (pb : ∀ x y, r x = b y → ∃ a, t a = x ∧ l a = y) (su : ∀ e, (∃ x, r x = e) ∨ ∃ y, b y = e) (ib : ∀ x y, (¬∃ a, l a = x) → b x = b y → x = y) :
    Mono l ∧ IsPushout l t b r :=
  have := (mono_iff_injective r).2 ir
  ⟨(mono_iff_injective l).2 il, (Types.isPushout_of_isPullback_of_mono' ((Types.isPullback_iff _ _ _ _).2 ⟨c, fun _ _ h => il h.2, pb⟩)
    (Set.eq_univ_of_forall su) fun x y h _ => ib x y h).flip⟩
end

variable {p : ℕ} [Fact p.Prime] {I : Type} [SmallCategory I]

def fr : (I ⥤ SSet.{0}) ⥤ FlatGammaDiagram I := each I (each _ fs)

def co (B : I ⥤ SSet.{0}) : CocommComonoid (FlatGammaDiagram I) where
  X := fr.obj B
  e := ⟨fun _ => ⟨fun _ => ⟨aug _⟩, fun _ _ _ => rfl⟩, fun _ _ _ => rfl⟩
  δ := ⟨fun _ => ⟨fun _ => ⟨dg _⟩, fun _ _ _ => FlatGammaSet.Hom.ext (dg_naturality _)⟩, fun _ _ _ => NatTrans.ext (funext fun _ => FlatGammaSet.Hom.ext (dg_naturality _))⟩
  counit := FlatGammaDiagram.hom_ext fun _ _ => suspension_diagonal_counit _
  assoc := FlatGammaDiagram.hom_ext fun _ _ => dg_coassoc _
  comm := FlatGammaDiagram.hom_ext fun _ _ => dg_comp_swap _

variable {A B E : I ⥤ SSet.{0}}

def cm (f : A ⟶ B) : (co A).X ⟶ (co B).X := fr.map f

theorem cm_δ (f : A ⟶ B) : cm f ≫ (co B).δ = (co A).pr (cm f) (cm f) := FlatGammaDiagram.hom_ext fun _ _ => dg_naturality _

theorem exists_prod (A B : I ⥤ SSet.{0}) : ∃ m, m ≫ cm (CartesianMonoidalCategory.fst A B) = (co B).κ _ ∧
    m ≫ cm (CartesianMonoidalCategory.snd A B) = (co A).e ▷ _ ≫ (λ_ _).hom :=
  ⟨⟨fun _ => ⟨fun _ => ⟨cr _ _⟩, fun _ _ _ => FlatGammaSet.Hom.ext (cross_product_naturality _ _)⟩, fun _ _ _ => NatTrans.ext (funext fun _ => FlatGammaSet.Hom.ext (cross_product_naturality _ _))⟩,
    FlatGammaDiagram.hom_ext fun _ _ => cr_comp_gmap_fst _ _, FlatGammaDiagram.hom_ext fun _ _ => cr_comp_gmap_snd _ _⟩

theorem desc_of_level {A B C E : I ⥤ GSp} (f : A ⟶ B) (g : A ⟶ C) (u : B ⟶ E) (v : C ⟶ E)
    (h : ∀ i n K, Mono (((f.app i).app n).app K) ∧ IsPushout (((f.app i).app n).app K) (((g.app i).app n).app K) (((u.app i).app n).app K) (((v.app i).app n).app K))
    {Z : HomotopyCategoryOfSpectra p I} (b : _ ⟶ Z) (c) : (toHo p I).map f ≫ b = (toHo p I).map g ≫ c → ∃ e, (toHo p I).map u ≫ e = b ∧ (toHo p I).map v ≫ e = c :=
  have : Mono f := (NatTrans.mono_iff_mono_app _).2 fun i => (NatTrans.mono_iff_mono_app _).2 fun n => (NatTrans.mono_iff_mono_app _).2 fun K => (h i n K).1
  GammaSpaceModel.exists_desc (.of_forall_isPushout_app fun i => .of_forall_isPushout_app fun n => .of_forall_isPushout_app fun K => (h i n K).2) b c

def cylinderEnd₂ (B : I ⥤ SSet.{0}) (k : Fin 2) : B ⟶ B ⋙ tensorLeft Δ[1] :=
  ⟨fun _ => ⟨fun n => ↾fun x => (SSet.stdSimplex.const 1 k n, x), fun _ _ _ => rfl⟩, fun _ _ _ => rfl⟩

theorem ho_htpy (H : B ⋙ tensorLeft Δ[1] ⟶ E) : (FlatGammaDiagram.ho p I).map (cm (cylinderEnd₂ B 0 ≫ H)) = (FlatGammaDiagram.ho p I).map (cm (cylinderEnd₂ B 1 ≫ H)) := by
  let j (X : I ⥤ GSp) (k : Fin 2) : X ⟶ X ⋙ tensorLeft (cst.obj Δ[1]) :=
    ⟨fun _ => ⟨fun n => ⟨fun _ => ↾fun x => (SSet.stdSimplex.const 1 k n, x), fun _ _ _ => rfl⟩, fun _ _ _ => rfl⟩, fun _ _ _ => rfl⟩
  have (X Y) (h : _ ⟶ Y) : (toHo p I).map (j X 0 ≫ h) = (toHo p I).map (j X 1 ≫ h) := by
    let r : X ⋙ tensorLeft (cst.obj Δ[1]) ⟶ X := ⟨fun _ => CartesianMonoidalCategory.snd _ _, fun _ _ _ => rfl⟩
    have := Localization.inverts (toHo p I) (stableHomologyEquivalences p I) r fun _ => isEqv_simplex _ 1 _
    rw [Functor.map_comp, Functor.map_comp]
    exact (cancel_mono ((toHo p I).map r)).1 (by rw [← Functor.map_comp, ← Functor.map_comp]; exact congrArg _ rfl) =≫ _
  exact this (FlatGammaDiagram.ι.obj (fr.obj B)) _ ((⟨fun _ => ⟨fun _ => ⟨fun _ => ↾fun x => ((x.1, x.2.1), x.2.2), fun _ _ _ => rfl⟩, fun _ _ _ => rfl⟩, fun _ _ _ => rfl⟩ :
    FlatGammaDiagram.ι.obj (fr.obj B) ⋙ tensorLeft (cst.obj Δ[1]) ⟶ FlatGammaDiagram.ι.obj (fr.obj (B ⋙ tensorLeft Δ[1]))) ≫ FlatGammaDiagram.ι.map (fr.map H))

def InIm (f : A ⟶ B) (i n) (y : (B.obj i).obj n) : Prop := ∃ x, (f.app i).app n x = y

theorem inIm_face (f : A ⟶ B) (i) {m n} (θ : m ⟶ n) : ∀ s, InIm f i m s → InIm f i n ((B.obj i).map θ s) := by
  rintro _ ⟨x, rfl⟩; exact ⟨_, ConcreteCategory.congr_hom ((f.app i).naturality θ) x⟩

theorem inIm_map (f : A ⟶ B) {i j} (φ : i ⟶ j) (n) : ∀ s, InIm f i n s → InIm f j n ((B.map φ).app n s) := by
  rintro _ ⟨x, rfl⟩; exact ⟨_, ConcreteCategory.congr_hom (congr_app (f.naturality φ) n) x⟩

def quot (f : A ⟶ B) : FlatGammaDiagram I where
  obj i :=
    { obj n := ⟨qs (InIm f i n), flat_suspension_quotient _⟩
      map θ := ⟨quotientGammaSetMap ((B.obj i).map θ) (inIm_face f i θ)⟩
      map_id _ := FlatGammaSet.Hom.ext (qmap_congr_of_eq ((B.obj i).map_id _) (inIm_face f i _))
      map_comp _ _ := FlatGammaSet.Hom.ext (qmap_congr_of_eq ((B.obj i).map_comp _ _) (inIm_face f i _)) }
  map {i j} φ := ⟨fun n => ⟨quotientGammaSetMap ((B.map φ).app n) (inIm_map f φ n)⟩, fun m n θ => FlatGammaSet.Hom.ext
    (qmap_congr_of_eq (P := InIm f i m) (Q := InIm f j n) ((B.map φ).naturality θ) fun s h => inIm_map f φ n _ (inIm_face f i θ s h))⟩
  map_id i := NatTrans.ext (funext fun n => FlatGammaSet.Hom.ext (qmap_congr_of_eq (congr_app (B.map_id i) n) (inIm_map f _ n)))
  map_comp φ ψ := NatTrans.ext (funext fun n => FlatGammaSet.Hom.ext (qmap_congr_of_eq (congr_app (B.map_comp φ ψ) n) (inIm_map f _ n)))

def toQuot (f : A ⟶ B) : (co B).X ⟶ quot f := ⟨fun _ => ⟨fun _ => ⟨toQ _⟩, fun _ _ _ => rfl⟩, fun _ _ _ => rfl⟩

def toBase (B : I ⥤ SSet.{0}) : FlatGammaDiagram.ι.obj (co B).X ⟶ B ⋙ cst := ⟨fun _ => ⟨fun _ => ⟨fun _ => ↾fun x => x.1, fun _ _ _ => rfl⟩, fun _ _ _ => rfl⟩, fun _ _ _ => rfl⟩
def ofBase (B : I ⥤ SSet.{0}) : B ⋙ cst ⟶ FlatGammaDiagram.ι.obj (co B).X := ⟨fun _ => ⟨fun _ => ⟨fun _ => ↾fun x => (x, none), fun _ _ _ => rfl⟩, fun _ _ _ => rfl⟩, fun _ _ _ => rfl⟩

variable [Preadditive (HomotopyCategoryOfSpectra p I)]

theorem quot_desc (f : A ⟶ B) (inj : ∀ i n, Function.Injective ((f.app i).app n)) {Z} (c : _ ⟶ Z) (h : (FlatGammaDiagram.ho p I).map (cm f) ≫ c = 0) :
    ∃ e, (FlatGammaDiagram.ho p I).map (toQuot f) ≫ e = c := by
  refine (desc_of_level (FlatGammaDiagram.ι.map (cm f)) (toBase A) (FlatGammaDiagram.ι.map (toQuot f)) (ofBase A ≫ FlatGammaDiagram.ι.map (cm f ≫ toQuot f)) (fun i n K => ?_) c 0
    (h.trans comp_zero.symm)).imp fun _ => And.left
  classical
  refine isPushout_types (ConcreteCategory.hom_ext _ _ fun x => quotientSigma_ext (fun h => (h ⟨x.1, rfl⟩).elim))
    ((inj i n).prodMap Function.injective_id) (fun _ _ e => inj i n (congrArg Sigma.fst e))
    (fun x y e => ⟨(x, y.2), rfl, Prod.ext (congrArg Sigma.fst e) rfl⟩)
    (fun e => .inr ⟨(e.1, if h : InIm f i n e.1 then none else e.2 h), quotientSigma_ext (P := InIm f i n) (s := e.1)
      (k := fun _ => if h : InIm f i n e.1 then none else e.2 h) (l := e.2) (fun h => dif_neg h)⟩) ?_
  rintro ⟨x, k⟩ ⟨y, l⟩ h e
  obtain rfl : x = y := congrArg Sigma.fst e
  exact Prod.ext rfl (congrFun (sigma_mk_injective (β := fun s => ¬InIm f i n s → Option K) e) fun ⟨a, e⟩ => h ⟨(a, k), Prod.ext e rfl⟩)

theorem quot_null (f : A ⟶ B) (g : E ⟶ B) (c : ∀ i n y, InIm f i n y ∨ InIm g i n y) : (FlatGammaDiagram.ho p I).map ((co B).pr (toQuot f) (toQuot g)) = 0 := by
  have e : FlatGammaDiagram.ι.map ((co B).pr (toQuot f) (toQuot g)) = toBase B ≫ ofBase B ≫ FlatGammaDiagram.ι.map ((co B).pr (toQuot f) (toQuot g)) :=
    NatTrans.ext (funext fun i => NatTrans.ext (funext fun n => dg_comp_map_toQ_eq_null_comp (c i n) (((toBase B ≫ ofBase B).app i).app n) fun _ => rfl))
  replace e := congrArg (toHo p I).map e
  rwa [Functor.map_comp, ((isZero_toHo_iff (B ⋙ cst)).2 fun _ => acyclic_cst _ _).eq_of_tgt ((toHo p I).map (toBase B)) 0, zero_comp] at e

end ArtinAllFields.GammaSpaceModel.Pic
