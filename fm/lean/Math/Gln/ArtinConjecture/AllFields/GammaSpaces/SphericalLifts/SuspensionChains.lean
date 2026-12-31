import Gln.ArtinConjecture.AllFields.GammaSpaces.SphericalLifts.DegreeZero
open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory
open CategoryTheory Limits AlgebraicTopology
noncomputable section
namespace ArtinAllFields.GammaSpaceModel
open Ch ArtinAllFields.SphereSpectrum

namespace SphericalLifts
variable {p : ℕ} [Fact p.Prime] {I : Type} [SmallCategory I] {A B E A' E' : I ⥤ GSp}

def conn (s : SuspSq p A E) : ((chD (ZMod p) I).obj A)⟦(1 : ℤ)⟧ ⟶ (chD (ZMod p) I).obj E :=
  (chainComplexDerivedIso p A).inv⟦(1 : ℤ)⟧' ≫ s.sq.δ ≫ (chainComplexDerivedIso p E).hom

@[reassoc] theorem conn_spec (s : SuspSq p A E) : (chainComplexDerivedIso p A).hom⟦(1 : ℤ)⟧' ≫ conn s = s.sq.δ ≫ (chainComplexDerivedIso p E).hom :=
  ((shiftFunctor _ (1 : ℤ)).mapIso (chainComplexDerivedIso p A)).hom_inv_id_assoc _

theorem conn_nat (s : SuspSq p A E) (t : SuspSq p A' E') (α : A ⟶ A') (η : E ⟶ E') (u : s.L ⟶ t.L) (v : s.R ⟶ t.R)
    (h₁ : s.toL ≫ u = α ≫ t.toL) (h₂ : s.toR ≫ v = α ≫ t.toR) (h₃ : s.ofL ≫ η = u ≫ t.ofL) (h₄ : s.ofR ≫ η = v ≫ t.ofR) :
    conn s ≫ (chD _ I).map η = ((chD _ I).map α)⟦(1 : ℤ)⟧' ≫ conn t := by
  have k {A B C D : I ⥤ GSp} {a : A ⟶ B} {b : B ⟶ D} {c : A ⟶ C} {e} (h : a ≫ b = c ≫ e) : stableChainHom p a ≫ stableChainHom p b = stableChainHom p c ≫ stableChainHom p e := by
    rw [← stableChainHom_comp, h, stableChainHom_comp]
  have := s.sq.δ_nat t.sq _ _ _ _ (k h₁) (k h₂) (k h₃) (k h₄)
  rw [← cancel_epi ((chainComplexDerivedIso p A).hom⟦(1 : ℤ)⟧'), conn_spec_assoc, ← Functor.map_comp_assoc, ← chainComplexDerivedIso_nat, ← chainComplexDerivedIso_nat,
    Functor.map_comp_assoc, conn_spec, reassoc_of% this]

omit [Fact p.Prime] in
theorem isZero_derivedChains_of_acyclic (h : ∀ i, Acyclic (ZMod p) (A.obj i)) : IsZero ((chD (ZMod p) I).obj A) :=
  (Exact.isZero (X := stableChainComplex p A) fun i => (acyclic_iff_tot _).1 (h i)).of_iso (chainComplexDerivedIso p A).symm

theorem module_pushout {R : Type} [CommRing R] {A B C E : ModuleCat.{0} R} {f : A ⟶ B} {g : A ⟶ C} {u : B ⟶ E} {v : C ⟶ E}
    (s : IsPushout f g u v) : (∀ x y, u x = v y → ∃ a, f a = x ∧ g a = y) ∧ ∀ z, ∃ x y, u x - v y = z := by
  refine ⟨fun x y e => ?_, fun z => ?_⟩
  · let S := (f.hom.prod (-g.hom)).range
    obtain ⟨t, a, b⟩ := s.exists_desc (ModuleCat.ofHom (S.mkQ ∘ₗ .inl _ _ _)) (ModuleCat.ofHom (S.mkQ ∘ₗ .inr _ _ _))
      (ConcreteCategory.hom_ext _ _ fun x => (Submodule.Quotient.eq S (x := (f x, 0)) (y := (0, g x))).2 ⟨x, by simp⟩)
    obtain ⟨z, h⟩ := (Submodule.Quotient.eq S (x := (x, 0)) (y := (0, y))).1
      ((ConcreteCategory.congr_hom a x).symm.trans ((congrArg t e).trans (ConcreteCategory.congr_hom b y)))
    exact ⟨z, by simpa using h⟩
  · let S := u.hom.range ⊔ v.hom.range
    have : ModuleCat.ofHom S.mkQ = 0 := s.hom_ext
      (ConcreteCategory.hom_ext _ _ fun x => (Submodule.Quotient.mk_eq_zero S).2 (Submodule.mem_sup_left ⟨x, rfl⟩))
      (ConcreteCategory.hom_ext _ _ fun x => (Submodule.Quotient.mk_eq_zero S).2 (Submodule.mem_sup_right ⟨x, rfl⟩))
    obtain ⟨_, ⟨x, rfl⟩, _, ⟨y, rfl⟩, e⟩ := Submodule.mem_sup.1 ((Submodule.Quotient.mk_eq_zero S).1 (ConcreteCategory.congr_hom this z))
    exact ⟨x, -y, by simpa using e⟩

theorem tot_pushout {R : Type} [CommRing R] {A B C E : ChainComplex (ModuleCat.{0} R) ℕ} (f : A ⟶ B) (g : A ⟶ C) (u : B ⟶ E) (v : C ⟶ E)
    (m : ∀ n, Mono (f.f n)) (s : ∀ n, IsPushout (f.f n) (g.f n) (u.f n) (v.f n)) : Function.Injective (Tot.map f) ∧
    (∀ x y, Tot.map u x = Tot.map v y → ∃ a, Tot.map f a = x ∧ Tot.map g a = y) ∧ ∀ z, ∃ x y, Tot.map u x - Tot.map v y = z := by
  have get {A B : ChainComplex (ModuleCat.{0} R) ℕ} (f : A ⟶ B) (n x) : Tot.get B n (Tot.map f x) = f.f n (Tot.get A n x) := by
    induction x using Tot.induct with
    | of k x => obtain rfl | h := eq_or_ne n k; exacts [by simp, by simp [Tot.get_of_ne h]]
    | add x y a b => simp [a, b]
  have inj (n) := (ModuleCat.mono_iff_injective _).1 (m n)
  refine ⟨fun x y e => Tot.ext fun n => inj n (by rw [← get, e, get]), fun x y e => ?_, fun z => ?_⟩
  · choose a h k using fun n => (module_pushout (s n)).1 (Tot.get _ n x) (Tot.get _ n y) (by rw [← get, e, get])
    choose r hr using fun n => (inj n).hasLeftInverse
    obtain ⟨b, hb⟩ : ∃ b : Tot A, ∀ n, Tot.get A n b = r n (Tot.get B n x) :=
      ⟨DFinsupp.mapRange r (fun n => by simpa using hr n 0) x, fun _ => rfl⟩
    exact ⟨b, Tot.ext fun n => by rw [get, hb, ← h, hr], Tot.ext fun n => by rw [get, hb, ← h, hr, k]⟩
  · induction z using Tot.induct with
    | of n z => obtain ⟨x, y, rfl⟩ := (module_pushout (s n)).2 z; exact ⟨Tot.of _ n x, Tot.of _ n y, by simp⟩
    | add _ _ a b =>
      obtain ⟨x, y, rfl⟩ := a
      obtain ⟨x', y', rfl⟩ := b
      exact ⟨x + x', y + y', by simp only [map_add]; abel⟩

theorem isIso_conn (s : SuspSq p A E) (m : Mono s.toL) (h : IsPushout s.toL s.toR s.ofL s.ofR) : IsIso (conn s) := by
  have k (i : I) := tot_pushout ((ch (ZMod p)).map (s.toL.app i)) ((ch _).map (s.toR.app i)) ((ch _).map (s.ofL.app i)) ((ch _).map (s.ofR.app i))
    (fun n => inferInstanceAs (Mono (((stableSimplicialChains (ZMod p)).map (s.toL.app i)).app (.op ⦋n⦌)))) fun n => ((h.app i).map (stableSimplicialChains (ZMod p))).app (.op ⦋n⦌)
  have := s.sq.isIso_δ (fun i => (k i).1) (fun i => (k i).2.1) fun i => (k i).2.2
  unfold conn; infer_instance

def vertex (k : Fin 2) (n : SimplexCategoryᵒᵖ) : (∂Δ[1] : SSet.{0}).obj n :=
  ⟨SSet.stdSimplex.const 1 k n, fun h => let ⟨_, (a : k = 0)⟩ := h 0; let ⟨_, (b : k = 1)⟩ := h 1; by omega⟩

theorem exists_vertex {n} (x : (∂Δ[1] : SSet.{0}).obj n) : ∃ k, vertex k n = x := by
  obtain ⟨⟨n⟩⟩ := n
  obtain ⟨x : Δ[1] _⦋n⦌, h : ¬∀ b : Fin 2, ∃ a, x a = b⟩ := x
  refine ⟨x 0, Subtype.ext (SSet.stdSimplex.ext _ _ fun j => show x 0 = x j from ?_)⟩
  obtain ⟨b, k⟩ := not_forall.1 h
  have := not_exists.1 k 0
  have := not_exists.1 k j
  omega

variable (A) in
def times (B : SSet.{0}) : I ⥤ GSp := A ⋙ tensorLeft (cst.obj B)

def timesMap (f : A ⟶ A') (B) : times A B ⟶ times A' B := Functor.whiskerRight f _

variable (A) in
def side (k : Fin 2) : A ⟶ times A ∂Δ[1] where
  app _ := { app n := { app _ := ↾fun x => (vertex k n, x), naturality _ _ _ := rfl }, naturality _ _ _ := rfl }
  naturality _ _ _ := rfl

variable (A) in
def cylinderBoundaryInclusion : times A ∂Δ[1] ⟶ times A Δ[1] where
  app i := cst.map (SSet.boundary 1).ι ▷ A.obj i
  naturality _ _ _ := rfl

variable (A) in
def face (k : Fin 2) : A ⟶ times A Δ[1] := side A k ≫ cylinderBoundaryInclusion A

variable (A) in
def proj : times A Δ[1] ⟶ A where
  app i := snd (cst.obj Δ[1]) (A.obj i)
  naturality _ _ _ := rfl

@[reassoc (attr := simp)] theorem face_proj (k) : face A k ≫ proj A = 𝟙 A := rfl
@[reassoc (attr := simp)] theorem face_map (f : A ⟶ A') (k) : face A k ≫ timesMap f _ = f ≫ face A' k := rfl

instance (k) : Mono (face A k) := mono_of_mono_fac (face_proj k)

theorem side_ext {f g : times A ∂Δ[1] ⟶ B} (h : ∀ k, side A k ≫ f = side A k ≫ g) : f = g :=
  NatTrans.ext <| funext fun i => GSp.hom_ext fun n K ⟨v, x⟩ => by
    obtain ⟨k, rfl⟩ := exists_vertex v
    exact congrArg (fun t => ((t.app i).app n).app K x) (h k)

theorem type_pushout {T A B E : Type} {a b : T} (ne : a ≠ b) {g : A ⟶ B} {u : T × A ⟶ E} {v} (s : IsPushout (↾fun x => (b, x)) g u v) :
    Function.Injective fun x => u (a, x) := fun x y e => by
  classical
  obtain ⟨t, h, -⟩ := s.exists_desc (↾fun z : T × A => if z.1 = b then none else some z.2) (↾fun _ => none)
    (ConcreteCategory.hom_ext _ _ fun _ => if_pos rfl)
  have k (x) : t (u (a, x)) = some x := (congrArg (fun f : T × A ⟶ Option A => f (a, x)) h).trans (if_neg ne)
  exact Option.some_injective _ ((k x).symm.trans ((congrArg t e).trans (k y)))

theorem mono_face_comp_of_isPushout {f : A ⟶ B} {u : _ ⟶ E} {v} (s : IsPushout (face A 1) f u v) : Mono (face A 0 ≫ u) :=
  (NatTrans.mono_iff_mono_app _).2 fun i => (NatTrans.mono_iff_mono_app _).2 fun n => (NatTrans.mono_iff_mono_app _).2 fun K =>
    (mono_iff_injective _).2 <| type_pushout (a := (vertex 0 n).1) (b := (vertex 1 n).1)
      (fun e => absurd (show (0 : Fin 2) = 1 from congrArg (SSet.stdSimplex.asOrderHom · 0) e) (by decide)) (((s.app i).app n).app K)

omit [Fact p.Prime] in
theorem acyclic_of_isPushout_face {f : A ⟶ B} {u : _ ⟶ E} {v} (s : IsPushout (face A 1) f u v) (h : ∀ i, Acyclic (ZMod p) (B.obj i)) (i) :
    Acyclic (ZMod p) (E.obj i) := fun n => by
  have := (stableHomologyEquivalences_iff_isIso_derivedChains (p := p) (proj A)).1 fun i => isEqv_simplex _ 1 _
  have w : stableHomologyEquivalences p I (face A 1) := (stableHomologyEquivalences_iff_isIso_derivedChains _).2 <| IsIso.of_isIso_fac_right (g := (chD (ZMod p) I).map (face A 1)) (f := (chD (ZMod p) I).map (proj A)) (h := 𝟙 _) <| by
    rw [← Functor.map_comp, face_proj, CategoryTheory.Functor.map_id]
  have : QuasiIso ((ch (ZMod p)).map (v.app i)) := (isEqv_pushout (ZMod p) (s.app i)).1.1 (w i)
  exact (h i n).of_iso (asIso (HomologicalComplex.homologyMap ((ch (ZMod p)).map (v.app i)) n)).symm

variable (I) in
def DiagramSuspension : (I ⥤ GSp) ⥤ I ⥤ GSp := each I (susp 1)

variable (A) in
def quot : times A Δ[1] ⟶ (DiagramSuspension I).obj A where
  app i := pushout.inl (cst.map (SSet.boundary 1).ι ▷ A.obj i) (toUnit _)
  naturality _ _ _ := Eq.symm (pushout.inl_desc _ _ _)

variable (A) in
def base : 𝟙_ (I ⥤ GSp) ⟶ (DiagramSuspension I).obj A where
  app i := pushout.inr (cst.map (SSet.boundary 1).ι ▷ A.obj i) (toUnit _)
  naturality _ _ _ := Eq.symm (pushout.inr_desc _ _ _)

@[simp] theorem quot_map (f : A ⟶ B) : quot A ≫ (DiagramSuspension I).map f = timesMap f _ ≫ quot B := NatTrans.ext (funext fun _ => pushout.inl_desc _ _ _)
@[simp] theorem base_map (f : A ⟶ B) : base A ≫ (DiagramSuspension I).map f = base B := NatTrans.ext (funext fun _ => pushout.inr_desc _ _ _)

variable (A) in
theorem isPushout_susp : IsPushout (cylinderBoundaryInclusion A) (toUnit _) (quot A) (base A) :=
  .of_forall_isPushout_app fun i => .of_hasPushout (cst.map (SSet.boundary 1).ι ▷ A.obj i) (toUnit _)

@[simp] theorem face_quot (k) : face A k ≫ quot A = toUnit A ≫ base A := by simp [face, (isPushout_susp A).w]

attribute [local simp] pushout.inl_desc pushout.inr_desc pushout.inl_desc_assoc pushout.inr_desc_assoc

variable (p A) in
abbrev std : SuspSq p A ((DiagramSuspension I).obj A) where
  L := pushout (face A 1) (toUnit A)
  R := 𝟙_ _
  toL := face A 0 ≫ pushout.inl _ _
  toR := toUnit A
  ofL := pushout.desc (quot A) (base A) (face_quot 1)
  ofR := base A
  comm := by simp
  acyclicL := acyclic_of_isPushout_face (.of_hasPushout _ _) fun _ => acyclic_cst _ (𝟙_ _)
  acyclicR _ := acyclic_cst _ (𝟙_ _)

variable (p A) in
omit [Fact p.Prime] in
theorem exists_empty : ∃ (O : I ⥤ GSp) (z : O ⟶ A), Mono z ∧ (∀ i, Acyclic (ZMod p) (O.obj i)) ∧ IsPushout z z (side A 0) (side A 1) := by
  refine ⟨(Functor.const I).obj (cst.obj ((Functor.const _).obj Empty)),
    { app _ :=
        { app _ := { app _ := ↾Empty.elim, naturality _ _ _ := ConcreteCategory.hom_ext _ _ fun x => Empty.elim x }
          naturality _ _ _ := GammaSet₂.hom_ext fun _ x => Empty.elim x }
      naturality _ _ _ := GSp.hom_ext fun _ _ x => Empty.elim x }, ?_, fun _ => acyclic_cst _ _, ?_⟩
  · exact (NatTrans.mono_iff_mono_app _).2 fun i => (NatTrans.mono_iff_mono_app _).2 fun n => (NatTrans.mono_iff_mono_app _).2 fun K =>
      (mono_iff_injective _).2 fun x => Empty.elim x
  have k {T : Type} (A : Type) (v : Fin 2 → T) (ne : v 0 ≠ v 1) (s : ∀ t, ∃ k, v k = t) :
      IsPushout (↾Empty.elim) (↾Empty.elim) (↾fun x : A => (v 0, x)) (↾fun x : A => (v 1, x)) := by
    classical
    refine .mk' (ConcreteCategory.hom_ext _ _ fun x => Empty.elim x) (fun _ f g a b => ConcreteCategory.hom_ext _ _ fun ⟨t, x⟩ => ?_)
      fun _ a b _ => ⟨↾fun z : T × A => if v 0 = z.1 then a z.2 else b z.2, ConcreteCategory.hom_ext _ _ fun _ => if_pos rfl,
        ConcreteCategory.hom_ext _ _ fun _ => if_neg ne⟩
    obtain rfl | rfl := Fin.exists_fin_two.1 (s t)
    exacts [ConcreteCategory.congr_hom a x, ConcreteCategory.congr_hom b x]
  exact .of_forall_isPushout_app fun i => .of_forall_isPushout_app fun n => .of_forall_isPushout_app fun K => k _ (vertex · n)
    (fun e => absurd (show (0 : Fin 2) = 1 from congrArg (fun x : (∂Δ[1] : SSet.{0}).obj n => SSet.stdSimplex.asOrderHom x.1 0) e) (by decide)) exists_vertex

instance : IsIso (conn (std p A)) := by
  obtain ⟨O, z, _, hO, h₀⟩ := exists_empty p A
  obtain ⟨P, a, b, h₁⟩ : ∃ (P : I ⥤ GSp) (a : _ ⟶ P) (b : _), IsPushout (side A 1) (toUnit A) a b := ⟨_, _, _, .of_hasPushout _ _⟩
  obtain ⟨j, ja, jb⟩ := h₁.exists_desc (cylinderBoundaryInclusion A ≫ pushout.inl (face A 1) (toUnit A)) (pushout.inr _ _)
    ((Category.assoc _ _ _).symm.trans (pushout.condition (f := face A 1)))
  have h₂ : IsPushout (cylinderBoundaryInclusion A) a (pushout.inl (face A 1) (toUnit A)) j := .of_left (by rw [jb]; exact .of_hasPushout (face A 1) _) ja.symm h₁
  have h₃ : IsPushout j (toUnit P) (pushout.desc (quot A) (base A) (face_quot 1)) (base A) := by
    refine .of_top ?_ (h₁.hom_ext ?_ ?_) h₂
    · simpa using isPushout_susp A
    · simp [reassoc_of% ja, (isPushout_susp A).w]
    · simp [reassoc_of% jb]
  have : Mono (cylinderBoundaryInclusion A) := (NatTrans.mono_iff_mono_app _).2 fun i => (NatTrans.mono_iff_mono_app _).2 fun n =>
    (NatTrans.mono_iff_mono_app _).2 fun K => (mono_iff_injective _).2 (Subtype.val_injective.prodMap Function.injective_id)
  let T : SuspSq p P ((DiagramSuspension I).obj A) := ⟨_, _, j, _, _, _, h₃.w, (std p A).acyclicL, (std p A).acyclicR⟩
  have := isIso_conn T (Adhesive.mono_of_isPushout_of_mono_left h₂) h₃
  have w : stableHomologyEquivalences p I (z ≫ toUnit A) := (stableHomologyEquivalences_iff_isIso_derivedChains _).2 ((isZero_derivedChains_of_acyclic hO).isIso (isZero_derivedChains_of_acyclic (std p A).acyclicR) _)
  have := (stableHomologyEquivalences_iff_isIso_derivedChains (p := p) (side A 0 ≫ a)).1 fun i => (isEqv_pushout (ZMod p) ((h₀.paste_vert h₁).app i)).2.1 (w i)
  have e := conn_nat (std p A) T (side A 0 ≫ a) (𝟙 _) (𝟙 _) (𝟙 _) (congrArg (side A 0 ≫ ·) ja.symm) (toUnit_unique _ _)
    ((Category.comp_id _).trans (Category.id_comp _).symm) ((Category.comp_id _).trans (Category.id_comp _).symm)
  exact IsIso.of_isIso_fac_right e

variable (p A) in
def τ : ((chD (ZMod p) I).obj A)⟦(1 : ℤ)⟧ ≅ (chD (ZMod p) I).obj ((DiagramSuspension I).obj A) := asIso (conn (std p A))

theorem τ_nat (f : A ⟶ B) : (chD _ I).map ((DiagramSuspension I).map f) = (τ p A).inv ≫ ((chD _ I).map f)⟦(1 : ℤ)⟧' ≫ (τ p B).hom :=
  (Iso.eq_inv_comp _).2 <| conn_nat (std p A) (std p B) f _
    (pushout.desc (timesMap f _ ≫ pushout.inl _ _) (pushout.inr _ _) (by simp [pushout.condition])) (𝟙 _) (by simp) (by simp)
    (by apply pushout.hom_ext <;> simp) (by simp)

theorem spherical_conn (s : SuspSq p A E) : Spherical ((DiagramSuspension I).obj A) E ((τ p A).inv ≫ conn s) := by
  obtain ⟨M, a, b, h⟩ : ∃ (M : I ⥤ GSp) (a : _ ⟶ M) (b : _), IsPushout (face A 1) s.toL a b := ⟨_, _, _, .of_hasPushout _ _⟩
  obtain ⟨F, l, r, k⟩ : ∃ (F : I ⥤ GSp) (l : _ ⟶ F) (r : _), IsPushout (face A 0 ≫ a) s.toR l r := ⟨_, _, _, .of_hasPushout _ _⟩
  let T : SuspSq p A F := ⟨M, s.R, _, _, l, r, k.w, acyclic_of_isPushout_face h s.acyclicL, s.acyclicR⟩
  have := isIso_conn T (mono_face_comp_of_isPushout h) k
  have key {E} (t : SuspSq p A E) (u v) (hu : (face A 0 ≫ a) ≫ u = t.toL) (hv : s.toR ≫ v = t.toR) : ∃ η, conn T ≫ (chD _ I).map η = conn t := by
    obtain ⟨η, e, e'⟩ := k.exists_desc (u ≫ t.ofL) (v ≫ t.ofR) (by rw [← Category.assoc, hu, ← Category.assoc, hv, t.comm])
    exact ⟨η, (conn_nat T t (𝟙 A) η u v hu hv e e').trans (by simp)⟩
  clear_value T
  obtain ⟨η, e⟩ := key s (h.desc (proj A ≫ s.toL) (𝟙 _) (by simp)) (𝟙 _) (by simp) (by simp)
  obtain ⟨θ, e'⟩ := key (std p A) (h.desc (pushout.inl _ _) (toUnit _ ≫ pushout.inr _ _) (by simp [pushout.condition])) (toUnit _) (by simp) (by simp)
  change _ = (τ p A).hom at e'
  have := IsIso.of_isIso_fac_left e'
  rw [show (τ p A).inv ≫ conn s = inv ((chD _ I).map θ) ≫ (chD _ I).map η by rw [Iso.inv_comp_eq, ← e, ← e']; simp]
  exact sp_comp (spherical_inv (spherical_derivedChains_map θ)) (spherical_derivedChains_map η)

theorem spherical_suspension_iff (φ : (chD (ZMod p) I).obj A ⟶ (chD (ZMod p) I).obj B) :
    Spherical ((DiagramSuspension I).obj A) ((DiagramSuspension I).obj B) ((τ p A).inv ≫ φ⟦(1 : ℤ)⟧' ≫ (τ p B).hom) ↔ Spherical A B φ := by
  obtain ⟨F, ⟨e⟩, full, -⟩ := exists_suspHo (p := p) (I := I)
  have aux {C D : Type 1} [Category.{1} C] [Category.{1} D] (L : C ⥤ D) (S : C ⥤ C) (F : D ⥤ D) (_ : F.Full) (e : L ⋙ F ≅ S ⋙ L) (A B : C) :
      ∃ σ : (L.obj A ⟶ L.obj B) → (L.obj (S.obj A) ⟶ L.obj (S.obj B)), Function.Surjective σ ∧
        ∀ x Z (f : A ⟶ Z) s, x ≫ L.map s = L.map f → σ x ≫ L.map (S.map s) = L.map (S.map f) := by
    refine ⟨conjMap e, fun y => ⟨F.preimage (e.hom.app A ≫ y ≫ e.inv.app B), by simp [conjMap]⟩, fun x Z f s h => ?_⟩
    have n {A} (f : A ⟶ Z) : conjMap e (L.map f) = L.map (S.map f) := NatIso.naturality_1 e f
    rw [← n, ← n, ← h]
    exact (conjMap_comp e _ _).symm
  obtain ⟨σ, sur, h⟩ := aux (toHo p I) (DiagramSuspension I) F full e A B
  have k (x) : chMap (σ x) = (τ p A).inv ≫ (chMap x)⟦(1 : ℤ)⟧' ≫ (τ p B).hom := by
    obtain ⟨Z, f, s, -, w, r⟩ := exists_roof x
    rw [stableHomologyEquivalences_iff_isIso_derivedChains] at w
    have a := congrArg chMap r
    have b := congrArg chMap (h x Z f s r)
    rw [chMap_comp, chMap_map, chMap_map] at a b
    simpa only [τ_nat, ← a, Functor.map_comp, ← Category.assoc, cancel_mono, Iso.comp_inv_eq] using b
  rw [spherical_iff, spherical_iff, sur.exists]
  exact exists_congr fun x => by rw [k, cancel_epi, cancel_mono, Functor.map_injective_iff]

end SphericalLifts
end ArtinAllFields.GammaSpaceModel
