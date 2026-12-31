import Gln.ArtinConjecture.AllFields.GammaSpaces.StableCategory.InvertEndofunctorDefs
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory Limits Filter Category
open scoped Classical ZeroObject
namespace ArtinAllFields.GammaSpaceModel
namespace InvertEndofunctor
variable {C D : Type 1} [Category.{1} C] [Category.{1} D] [HasShift D ℤ] {F : C ⥤ C} {G : C ⥤ D} (θ : F ⋙ G ≅ G ⋙ shiftFunctor D (1 : ℤ))

variable (F G) in
structure Dat where
  X : ℤ → C
  A : D
  s : ∀ n m, F.obj (X n) ⟶ X m
  u : ∀ n, G.obj (X n) ⟶ A⟦n⟧

structure Good (A : Dat F G) (n : ℤ) : Prop where
  iso : IsIso (A.u n)
  eq : ∀ m h, G.map (A.s n m) ≫ A.u m ≫ (shiftFunctorAdd' D n 1 m h).hom.app A.A = θ.hom.app _ ≫ (A.u n)⟦(1 : ℤ)⟧'

structure Pre extends Dat F G where
  good : ∀ᶠ n in atTop, Good θ toDat n

variable {θ} {A B B' : Pre θ}

structure IsCompatibleSequenceMap (A B : Pre θ) (f : ∀ n, A.X n ⟶ B.X n) (g : A.A ⟶ B.A) (n : ℤ) : Prop where
  s : ∀ m, n + 1 = m → A.s n m ≫ f m = F.map (f n) ≫ B.s n m
  u : A.u n ≫ g⟦n⟧' = G.map (f n) ≫ B.u n

structure Hom (A B : Pre θ) where
  f : ∀ n, A.X n ⟶ B.X n
  g : A.A ⟶ B.A
  sq : ∀ᶠ n in atTop, IsCompatibleSequenceMap A B f g n

instance : Category.{1} (Pre θ) where
  Hom := Hom
  id _ := ⟨fun _ => 𝟙 _, 𝟙 _, .of_forall fun _ => ⟨by simp, by simp⟩⟩
  comp φ ψ := ⟨fun n => φ.f n ≫ ψ.f n, φ.g ≫ ψ.g, (φ.sq.and ψ.sq).mono fun n ⟨a, b⟩ =>
    ⟨fun m h => by simp [reassoc_of% a.s m h, b.s m h], by simp [reassoc_of% a.u, b.u]⟩⟩

@[simp] theorem id_f (n) : Hom.f (𝟙 A) n = 𝟙 _ := rfl
@[simp] theorem comp_f (φ : A ⟶ B) (ψ : B ⟶ B') (n) : (φ ≫ ψ).f n = φ.f n ≫ ψ.f n := rfl
@[simp] theorem eqToHom_f (h : A = B) (n) : (eqToHom h).f n = eqToHom (by rw [h]) := by subst h; rfl

variable (θ) in
def rel : HomRel (Pre θ) := fun _ _ φ ψ => ∀ᶠ n in atTop, φ.f n = ψ.f n

theorem g_eq {φ ψ : A ⟶ B} (h : rel θ φ ψ) : φ.g = ψ.g := by
  obtain ⟨n, ⟨_, -⟩, a, b, e⟩ := (A.good.and (φ.sq.and (ψ.sq.and h))).exists
  exact (shiftFunctor D n).map_injective ((cancel_epi (A.u n)).1 (by rw [a.u, b.u, e]))

@[ext] theorem hom_ext {φ ψ : A ⟶ B} (h : ∀ n, φ.f n = ψ.f n) : φ = ψ := by
  have := g_eq (.of_forall h)
  change Hom.mk φ.f φ.g φ.sq = Hom.mk ψ.f ψ.g ψ.sq; congr 1; exact funext h

instance : Congruence (rel θ) where
  equivalence := ⟨fun _ => .of_forall fun _ => rfl, fun h => Eventually.mono h fun _ => Eq.symm, fun a b => (Eventually.and a b).mono fun _ h => h.1.trans h.2⟩
  comp_left _ _ _ h := Eventually.mono h fun _ e => by simp [e]
  comp_right _ h := Eventually.mono h fun _ e => by simp [e]

@[simps] def isoMk (f : ∀ n, A.X n ≅ B.X n) (g : A.A ≅ B.A) (h : ∀ n, IsCompatibleSequenceMap A B (fun n => (f n).hom) g.hom n) : A ≅ B where
  hom := ⟨_, _, .of_forall h⟩
  inv := ⟨fun n => (f n).inv, g.inv, .of_forall fun n => ⟨fun m e => by rw [Iso.comp_inv_eq, assoc, (h n).s m e]; simp,
    (cancel_mono (g.hom⟦n⟧')).1 (by simp [(h n).u])⟩⟩

theorem ev_add {P : ℤ → Prop} (h : ∀ᶠ n in atTop, P n) (k : ℤ) : ∀ᶠ n in atTop, P (k + n) := (tendsto_atTop_add_const_left _ k tendsto_id).eventually h

abbrev Dat.sh (A : Dat F G) (k : ℤ) : Dat F G := ⟨fun n => A.X (k + n), A.A⟦k⟧, fun _ _ => A.s _ _, fun n => A.u _ ≫ (shiftFunctorAdd' D k n _ rfl).hom.app _⟩

theorem Good.sh {A : Dat F G} {k n} (h : Good θ A (k + n)) : Good θ (A.sh k) n := ⟨have := h.iso; IsIso.comp_isIso, fun m e => by
  dsimp only
  rw [assoc, ← shiftFunctorAdd'_assoc_hom_app k n 1 _ m (k + m) rfl e (by omega), reassoc_of% h.eq (k + m) (by omega), Functor.map_comp]⟩

variable (θ) in
abbrev sh (k : ℤ) : Pre θ ⥤ Pre θ where
  obj A := ⟨A.toDat.sh k, (ev_add A.good k).mono fun _ => Good.sh⟩
  map φ := ⟨fun _ => φ.f _, φ.g⟦k⟧', (ev_add φ.sq k).mono fun n h => ⟨fun _ _ => h.s _ (by omega), by simp [← reassoc_of% h.u]⟩⟩
  map_id _ := hom_ext fun _ => rfl
  map_comp _ _ := hom_ext fun _ => rfl

theorem s_cast (A : Pre θ) {n n' m m'} (a : n = n') (b : m = m') :
    A.s n m ≫ eqToHom (congrArg A.X b) = F.map (eqToHom (congrArg A.X a)) ≫ A.s n' m' := by subst a b; simp

variable (θ) in
def core : ShiftMkCore (Pre θ) ℤ where
  F := sh θ
  zero := NatIso.ofComponents (fun A => isoMk (fun n => eqToIso (congrArg A.X (zero_add n))) ((shiftFunctorZero D ℤ).app A.A) fun n =>
    ⟨fun m _ => s_cast A (zero_add n) (zero_add m), by
      have (m : ℤ) (e : m = n) (h) : (A.u m ≫ (shiftFunctorAdd' D 0 n m h).hom.app _) ≫ ((shiftFunctorZero D ℤ).hom.app A.A)⟦n⟧' =
          G.map (eqToHom (congrArg A.X e)) ≫ A.u n := by subst e; simp [shiftFunctorAdd'_zero_add_hom_app, ← Functor.map_comp]
      exact this _ (zero_add n) _⟩) fun φ => hom_ext fun n => eqToHom_naturality φ.f (zero_add n)
  add a b := NatIso.ofComponents (fun A => isoMk (fun n => eqToIso (congrArg A.X (add_assoc a b n))) ((shiftFunctorAdd' D a b _ rfl).app A.A) fun n =>
    ⟨fun m _ => s_cast A (add_assoc a b n) (add_assoc a b m), by
      have (m : ℤ) (e : m = a + (b + n)) (h) : (A.u m ≫ (shiftFunctorAdd' D (a + b) n m h).hom.app _) ≫ ((shiftFunctorAdd' D a b _ rfl).hom.app A.A)⟦n⟧' =
          G.map (eqToHom (congrArg A.X e)) ≫ ((A.toDat.sh a).sh b).u n := by
        subst e; rw [assoc, shiftFunctorAdd'_assoc_hom_app a b n _ _ _ rfl rfl h]; simp
      exact this _ (add_assoc a b n) _⟩) fun φ => hom_ext fun n => eqToHom_naturality φ.f (add_assoc a b n)
  assoc_hom_app _ _ _ _ := by ext; simp
  zero_add_hom_app _ _ := by ext; simp
  add_zero_hom_app _ _ := by ext; simp

instance : HasShift (Pre θ) ℤ := hasShiftMk _ _ (core θ)
instance : (rel θ).IsCompatibleWithShift ℤ := ⟨fun k _ _ _ _ h => ev_add h k⟩

variable (θ) in
def ch : Pre θ ⥤ D := ⟨(·.A), (·.g), fun _ => rfl, fun _ _ => rfl⟩

instance : (ch θ).CommShift ℤ where
  commShiftIso _ := .refl _
  commShiftIso_zero := by ext A; rw [Functor.CommShift.isoZero_hom_app]; exact ((shiftFunctorZero D ℤ).hom_inv_id_app A.A).symm
  commShiftIso_add a b := by
    ext A; rw [Functor.CommShift.isoAdd_hom_app]
    change 𝟙 _ = (shiftFunctorAdd' D a b _ rfl).hom.app A.A ≫ 𝟙 (A.A⟦a⟧⟦b⟧) ≫ (𝟙 (A.A⟦a⟧))⟦b⟧' ≫ (shiftFunctorAdd D a b).inv.app A.A
    rw [CategoryTheory.Functor.map_id, id_comp, shiftFunctorAdd'_eq_shiftFunctorAdd]; exact ((_ ≫= id_comp _).trans ((shiftFunctorAdd D a b).hom_inv_id_app A.A)).symm

variable [Preadditive C] [Preadditive D]

theorem isIso_of [G.ReflectsIsomorphisms] (φ : A ⟶ B) (_ : IsIso φ.g) : IsIso ((Quotient.functor (rel θ)).map φ) := by
  have h : ∀ᶠ n in atTop, IsIso (φ.f n) := by
    filter_upwards [A.good, B.good, φ.sq] with n ⟨_, _⟩ ⟨_, _⟩ h
    have := IsIso.of_isIso_fac_right h.u.symm
    exact isIso_of_reflects_iso _ G
  refine ⟨(Quotient.functor _).map ⟨fun n => if _ : IsIso (φ.f n) then inv (φ.f n) else 0, inv φ.g, ?_⟩,
    CategoryTheory.Quotient.sound _ (h.mono fun n i => by simp [i]; rfl), CategoryTheory.Quotient.sound _ (h.mono fun n i => by simp [i]; rfl)⟩
  filter_upwards [eventually_forall_ge_atTop.2 h, φ.sq] with n i s
  exact ⟨fun m e => by simp [i n le_rfl, i m (by omega), ← reassoc_of% s.s m e], by simp [i n le_rfl, ← reassoc_of% s.u]⟩

variable (F) in
def it : ℕ → C ⥤ C
  | 0 => 𝟭 C
  | n + 1 => it n ⋙ F

variable (θ)

def iterateCompShiftIso : ∀ n : ℕ, it F n ⋙ G ≅ G ⋙ shiftFunctor D (n : ℤ)
  | 0 => G.isoWhiskerLeft (shiftFunctorZero D ℤ).symm
  | n + 1 => (it F n).isoWhiskerLeft θ ≪≫ Functor.isoWhiskerRight (iterateCompShiftIso n) (shiftFunctor D (1 : ℤ)) ≪≫ G.isoWhiskerLeft (shiftFunctorAdd' D (n : ℤ) 1 (n + 1 : ℕ) rfl).symm

def ob (X : C) : Dat F G where
  X n := (it F n.toNat).obj X
  A := G.obj X
  s n m := if h : F.obj ((it F n.toNat).obj X) = (it F m.toNat).obj X then eqToHom h else 0
  u | (n : ℕ) => (iterateCompShiftIso θ n).hom.app X | .negSucc _ => 0

theorem ob_s_succ_eq_id (X) (n : ℕ) : (ob θ X).s n (n + 1) = 𝟙 _ := dif_pos rfl

theorem good_ob (X) {n} (h : 0 ≤ n) : Good θ (ob θ X) n := by
  lift n to ℕ using h
  refine ⟨((iterateCompShiftIso θ n).app X).isIso_hom, ?_⟩
  rintro _ rfl
  rw [ob_s_succ_eq_id, G.map_id]
  refine (id_comp _).trans (((shiftFunctorAdd' D (n : ℤ) 1 _ rfl).app (G.obj X)).eq_comp_inv.1 (assoc _ _ _).symm)

theorem ev_nat {P : ℤ → Prop} (h : ∀ n : ℕ, P n) : ∀ᶠ n in atTop, P n := (eventually_ge_atTop 0).mono fun _ l => Int.toNat_of_nonneg l ▸ h _

def ι : C ⥤ Pre θ where
  obj X := ⟨ob θ X, (eventually_ge_atTop 0).mono fun _ => good_ob θ X⟩
  map f := ⟨fun _ => (it F _).map f, G.map f, ev_nat fun n =>
    ⟨by rintro _ rfl; simp only [ob_s_succ_eq_id]; exact (id_comp _).trans (comp_id _).symm, ((iterateCompShiftIso θ n).hom.naturality f).symm⟩⟩
  map_id _ := hom_ext fun _ => (it F _).map_id _
  map_comp _ _ := hom_ext fun _ => (it F _).map_comp _ _

variable {θ}

def up {X} (B : Pre θ) (f : X ⟶ B.X 0) : ∀ n : ℕ, (it F n).obj X ⟶ B.X n
  | 0 => f
  | n + 1 => F.map (up B f n) ≫ B.s _ _

def lift {X} (B : Pre θ) (h : ∀ n : ℕ, Good θ B.toDat n) (f : X ⟶ B.X 0) : (ι θ).obj X ⟶ B where
  f | (n : ℕ) => up B f n | .negSucc _ => 0
  g := G.map f ≫ B.u 0 ≫ (shiftFunctorZero D ℤ).hom.app _
  sq := ev_nat fun n => ⟨by rintro _ rfl; exact (ob_s_succ_eq_id θ X n =≫ _).trans (id_comp _), by
    suffices ∀ g : G.obj X ⟶ B.A, G.map f ≫ B.u 0 ≫ (shiftFunctorZero D ℤ).hom.app _ = g →
      (iterateCompShiftIso θ n).hom.app X ≫ g⟦(n : ℤ)⟧' = G.map (up B f n) ≫ B.u n from this _ rfl
    intro g e
    induction n with
    | zero => exact ((shiftFunctorZero D ℤ).inv.naturality g).symm.trans (by simp [← e, up])
    | succ n ih =>
      rw [← cancel_mono ((shiftFunctorAdd' D (n : ℤ) 1 (n + 1 : ℕ) rfl).hom.app B.A), up, G.map_comp, assoc, assoc, assoc, (h n).eq, NatTrans.naturality]
      refine .trans ?_ (θ.hom.naturality_assoc (up B f n) _).symm
      simp [iterateCompShiftIso, ← Functor.map_comp, ← ih]⟩

variable (θ)

def σ : F ⋙ ι θ ⟶ ι θ ⋙ shiftFunctor _ (1 : ℤ) where
  app X := lift ((sh θ 1).obj ((ι θ).obj X)) (fun n => (good_ob θ X (by omega)).sh) (𝟙 (F.obj X))
  naturality X Y f := by
    ext (n | n)
    swap; exact comp_zero.trans zero_comp.symm
    change (it F n).map (F.map f) ≫ up ((sh θ 1).obj ((ι θ).obj Y)) (𝟙 (F.obj Y)) n = up ((sh θ 1).obj ((ι θ).obj X)) (𝟙 (F.obj X)) n ≫ ((ι θ).map f).f (1 + n)
    induction n with
    | zero => exact (comp_id _).trans (id_comp _).symm
    | succ n ih =>
      have (a b : ℤ) (l : 0 ≤ a) (e : a + 1 = b) : F.map (((ι θ).map f).f a) ≫ (ob θ Y).s a b = (ob θ X).s a b ≫ ((ι θ).map f).f b := by
        subst e; lift a to ℕ using l; simp only [ob_s_succ_eq_id]; exact (comp_id _).trans (id_comp _).symm
      refine (F.map_comp_assoc _ _ _).symm.trans ?_
      rw [ih, F.map_comp_assoc, up, assoc]
      exact _ ≫= this (1 + n) (1 + (n + 1 : ℕ)) (by omega) (by omega)

theorem σ_g (X) : ((σ θ).app X).g = θ.hom.app X := by
  change G.map (𝟙 (F.obj X)) ≫ ((θ.hom.app X ≫ ((shiftFunctorZero D ℤ).inv.app (G.obj X))⟦(1 : ℤ)⟧' ≫ (shiftFunctorAdd' D (0 : ℤ) 1 1 rfl).inv.app (G.obj X)) ≫
    (shiftFunctorAdd' D (1 : ℤ) 0 1 rfl).hom.app (G.obj X)) ≫ (shiftFunctorZero D ℤ).hom.app ((G.obj X)⟦(1 : ℤ)⟧) = _
  simp [shiftFunctorAdd'_zero_add_inv_app, shiftFunctorAdd'_add_zero_hom_app, ← Functor.map_comp]

theorem ι_bij [F.Full] [F.Faithful] (X Y) : Function.Bijective ((ι θ ⋙ Quotient.functor (rel θ)).map : (X ⟶ Y) → _) := by
  have ff (n : ℕ) : (it F n).FullyFaithful := n.rec (.id _) fun _ h => h.comp (.ofFullyFaithful F)
  refine ⟨fun f g e => ?_, (Quotient.functor _).map_surjective.forall.2 fun φ => ?_⟩
  · obtain ⟨n, e⟩ := (tendsto_natCast_atTop_atTop.eventually ((Quotient.functor_map_eq_iff (rel θ) _ _).1 e)).exists
    exact (ff n).map_injective e
  obtain ⟨N, h⟩ := eventually_atTop.1 (tendsto_natCast_atTop_atTop.eventually φ.sq)
  obtain ⟨f, e⟩ := (ff N).map_surjective (φ.f N)
  refine ⟨f, CategoryTheory.Quotient.sound _ (eventually_atTop.2 ⟨N, Int.le_induction e fun n l ih => ?_⟩)⟩
  lift n to ℕ using by omega
  have := (ob_s_succ_eq_id θ X n =≫ _).symm.trans (((h n (by omega)).s _ rfl).trans (_ ≫= ob_s_succ_eq_id θ Y n))
  exact (congrArg F.map ih).trans ((comp_id _).symm.trans (this.symm.trans (id_comp _)))

variable [F.Additive] [G.Additive] [∀ n : ℤ, (shiftFunctor D n).Additive]

instance : Preadditive (Pre θ) where
  homGroup A B :=
    let S : AddSubgroup ((∀ n, A.X n ⟶ B.X n) × (A.A ⟶ B.A)) := .ofSub {x | ∀ᶠ n in atTop, IsCompatibleSequenceMap A B x.1 x.2 n} ⟨0, .of_forall fun _ => ⟨by simp, by simp⟩⟩
      fun _ a _ b => (Eventually.and a b).mono fun _ ⟨a, b⟩ => ⟨fun m h => by simp [a.s m h, b.s m h], by simp [a.u, b.u]⟩
    Equiv.addCommGroup (β := S) { toFun φ := ⟨(φ.f, φ.g), φ.sq⟩, invFun x := ⟨_, _, x.2⟩ }
  add_comp _ _ _ _ _ _ := hom_ext fun _ => Preadditive.add_comp ..
  comp_add _ _ _ _ _ _ := hom_ext fun _ => Preadditive.comp_add ..

instance : (ι θ).Additive := by
  have (n : ℕ) : (it F n).Additive := by induction n <;> rw [it] <;> infer_instance
  exact ⟨hom_ext fun _ => (it F _).map_add⟩

end InvertEndofunctor

open InvertEndofunctor in
theorem nonempty_hull {C D : Type 1} [Category.{1} C] [Preadditive C] [HasFiniteProducts C] [Category.{1} D] [Preadditive D]
    [HasShift D ℤ] [∀ n : ℤ, (shiftFunctor D n).Additive] {F : C ⥤ C} [F.Full] [F.Faithful] {G : C ⥤ D} [G.Additive]
    [G.ReflectsIsomorphisms] (θ : F ⋙ G ≅ G ⋙ shiftFunctor D (1 : ℤ)) : Nonempty (Hull θ) := by
  have := HasFiniteBiproducts.of_hasFiniteProducts (C := C)
  have : F.Additive := by
    have := Functor.additive_of_iso θ.symm
    have : PreservesFiniteProducts F := ⟨fun n =>
      have : ReflectsLimitsOfShape (Discrete (Fin n)) G := reflectsLimitsOfShape_of_reflectsIsomorphisms
      preservesLimitsOfShape_of_reflects_of_preserves F G⟩
    exact F.additive_of_preserves_binary_products
  let := Quotient.preadditive (rel θ) fun _ _ _ _ _ _ a b => (Eventually.and a b).mono fun _ h => congrArg₂ (· + ·) h.1 h.2
  let q := Quotient.functor (rel θ)
  have : q.Additive := ⟨rfl⟩
  have (X : C) : IsIso ((Functor.whiskerRight (σ θ) q).app X) := isIso_of _ (by rw [σ_g]; exact (θ.app X).isIso_hom)
  have := NatIso.isIso_of_isIso_app (Functor.whiskerRight (σ θ) q)
  refine ⟨{
    T := CategoryTheory.Quotient (rel θ)
    zero := ⟨_, (ι θ ⋙ q).map_isZero (isZero_zero C)⟩
    additive n := by
      have : (shiftFunctor (Pre θ) n).Additive := ⟨hom_ext fun _ => rfl⟩
      have := Functor.additive_of_iso (q.commShiftIso n)
      exact q.additive_of_full_essSurj_comp _
    ι := ι θ ⋙ q
    full := ⟨(ι_bij θ _ _).2⟩
    faithful := ⟨fun {_ _} => (ι_bij θ _ _).1⟩
    σ := asIso (Functor.whiskerRight (σ θ) q) ≪≫ (ι θ).isoWhiskerLeft (q.commShiftIso (1 : ℤ))
    ch := CategoryTheory.Quotient.lift _ (InvertEndofunctor.ch θ) fun _ _ _ _ => g_eq
    chains_additive := ⟨by rintro _ _ ⟨_⟩ ⟨_⟩; rfl⟩
    reflects := ⟨by rintro _ _ ⟨φ⟩ h; exact isIso_of φ h⟩
    e := .refl _
    compat X := ?_
    ess := fun ⟨A⟩ => ?_ }⟩
  · have := NatTrans.shift_app_comm (Quotient.lift.isLift (rel θ) (InvertEndofunctor.ch θ) fun _ _ _ _ => g_eq).hom (1 : ℤ) ((ι θ).obj X)
    rw [Functor.commShiftIso_comp_hom_app, assoc] at this
    exact (Functor.map_comp_assoc ..).trans ((congrArg₂ (· ≫ ·) (σ_g θ X) (this.trans (id_comp (𝟙 _)))).trans ((comp_id _).trans (id_comp _).symm))
  · obtain ⟨N, h⟩ := eventually_atTop.1 A.good
    let B := (sh θ N.toNat).obj A
    have g (n : ℕ) : Good θ B.toDat n := (h _ (by omega)).sh
    have : IsIso (B.u 0) := (g 0).iso
    have := isIso_of (lift B g (𝟙 _)) (IsIso.comp_isIso' inferInstance (IsIso.comp_isIso' this inferInstance))
    exact ⟨N.toNat, _, ⟨asIso (q.map (lift B g (𝟙 _))) ≪≫ (q.commShiftIso (N.toNat : ℤ)).app A⟩⟩

end ArtinAllFields.GammaSpaceModel
