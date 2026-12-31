import Gln.ArtinConjecture.AllFields.GammaSpaces.CyclicTower.InductionDefs
import Gln.ArtinConjecture.AllFields.BaseChange.LefschetzCongruence.Spaces.FiniteDimension
open CategoryTheory Limits Simplicial Opposite AlgebraicTopology HomologicalComplex
noncomputable section
namespace ArtinAllFields.GammaSpaceModel.Cell

structure SimplicialGSet (G : Type) [Group G] where
  S : SimplexCategory → Type
  [inst : ∀ n, MulAction G (S n)]
  face {m n} : (m ⟶ n) → S n → S m
  face_id (n) (x : S n) : face (𝟙 n) x = x := by intros; first | rfl | simp
  face_face {l m n} (θ : l ⟶ m) (η : m ⟶ n) (x) : face θ (face η x) = face (θ ≫ η) x := by intros; first | rfl | simp
  face_smul {m n} (θ : m ⟶ n) (g : G) (x) : face θ (g • x) = g • face θ x := by intros; first | rfl | simp

attribute [instance] SimplicialGSet.inst
attribute [simp] SimplicialGSet.face_id SimplicialGSet.face_face SimplicialGSet.face_smul

section
variable {G : Type} [Group G]

@[ext] structure SimplicialGSet.Hom (X Y : SimplicialGSet G) where
  f {n} : X.S n → Y.S n
  face {m n} (θ : m ⟶ n) (x) : f (X.face θ x) = Y.face θ (f x) := by intros; first | rfl | simp
  smul {n} (g : G) (x : X.S n) : f (g • x) = g • f x := by intros; first | rfl | simp

attribute [simp] SimplicialGSet.Hom.face SimplicialGSet.Hom.smul

instance : Category (SimplicialGSet G) where
  Hom := SimplicialGSet.Hom
  id _ := { f x := x }
  comp u v := { f x := v.f (u.f x) }

variable {X Y Z : SimplicialGSet G} {n : SimplexCategory}
@[simp] lemma SimplicialGSet.id_f (x : X.S n) : SimplicialGSet.Hom.f (𝟙 X) x = x := rfl
@[simp] lemma SimplicialGSet.comp_f (u : X ⟶ Y) (v : Y ⟶ Z) (x : X.S n) : (u ≫ v).f x = v.f (u.f x) := rfl
lemma SimplicialGSet.hom_ext {u v : X ⟶ Y} (h : ∀ n (x : X.S n), u.f x = v.f x) : u = v := SimplicialGSet.Hom.ext (funext₂ h)

abbrev pt : SimplicialGSet G := { S _ := Unit, face _ _ := () }
abbrev toPt (X : SimplicialGSet G) : X ⟶ pt := { f _ := () }

def Low (X : SimplicialGSet G) (d : ℕ) (x : X.S n) : Prop := ∃ (m : SimplexCategory) (θ : n ⟶ m) (y : _), m.len ≤ d ∧ X.face θ y = x

def Dim (X : SimplicialGSet G) (d : ℕ) : Prop := ∀ n (x : X.S n), Low X d x

variable {d e : ℕ} {x : X.S n}
lemma Low.self (x : X.S n) (h : n.len ≤ d) : Low X d x := ⟨n, 𝟙 _, x, h, by simp⟩
lemma Low.mono (h : Low X d x) (he : d ≤ e) : Low X e x := let ⟨m, θ, y, h, h'⟩ := h; ⟨m, θ, y, h.trans he, h'⟩
lemma Low.face {m} (η : m ⟶ n) : Low X d x → Low X d (X.face η x) := by rintro ⟨_, θ, y, h, rfl⟩; exact ⟨_, η ≫ θ, y, h, by simp⟩
lemma Low.smul (g : G) : Low X d x → Low X d (g • x) := by rintro ⟨_, θ, y, h, rfl⟩; exact ⟨_, θ, g • y, h, by simp⟩
lemma Low.map (u : X ⟶ Y) : Low X d x → Low Y d (u.f x) := by rintro ⟨_, θ, y, h, rfl⟩; exact ⟨_, θ, u.f y, h, by simp⟩
lemma Dim.mono (h : Dim X d) (he : d ≤ e) : Dim X e := fun n x => (h n x).mono he
lemma dim_pt (d : ℕ) : Dim (pt : SimplicialGSet G) d := fun n _ => ⟨⦋0⦌, SimplexCategory.const n _ 0, (), d.zero_le, rfl⟩

abbrev sub (X : SimplicialGSet G) (P : ∀ n, SubMulAction G (X.S n)) (h : ∀ m n (θ : m ⟶ n), ∀ x ∈ P n, X.face θ x ∈ P m) : SimplicialGSet G where
  S n := P n
  face θ x := ⟨X.face θ x, h _ _ θ _ x.2⟩

abbrev skel (X : SimplicialGSet G) (d : ℕ) : SimplicialGSet G := sub X (fun _ => ⟨{x | Low X d x}, fun g _ => Low.smul g⟩) fun _ _ θ _ => Low.face θ
abbrev skelι (X : SimplicialGSet G) (d : ℕ) : skel X d ⟶ X := { f x := x.1 }
lemma dim_skel (X : SimplicialGSet G) (d : ℕ) : Dim (skel X d) d := fun _ ⟨_, m, θ, y, h, e⟩ => ⟨m, θ, ⟨y, .self y h⟩, h, Subtype.ext e⟩

abbrev SimplicialGSet.sset (X : SimplicialGSet G) : SSet.{0} where
  obj n := X.S n.unop
  map θ := ↾(X.face θ.unop)
  map_id _ := by ext x; exact X.face_id _ x
  map_comp _ _ := by ext x; exact (X.face_face _ _ x).symm
end

variable {Γ A R : Type} [Group Γ] [CommGroup A] [CommRing R] (χ : A →* R)

def toK : SimplicialGSet (Γ × A) ⥤ SingleObj Γ × SingleObj A ⥤ SSet.{0} where
  obj X :=
    { obj _ := X.sset
      map g := { app n := ↾fun x : X.S n.unop => (Prod.mk (α := Γ) (β := A) g.1 g.2) • x
                 naturality _ _ θ := by ext x; exact (X.face_smul _ _ x).symm }
      map_id _ := by ext n x; exact one_smul (Γ × A) (α := X.S n.unop) x
      map_comp g h := by ext n x; exact mul_smul (α := Γ × A) (β := X.S n.unop) h g x }
  map u := { app _ := { app _ := ↾u.f, naturality _ _ _ := by ext x; exact u.face _ x }
             naturality _ _ _ := by ext n x; exact u.smul _ x }
  map_id _ := rfl
  map_comp _ _ := rfl

def ofK (Y : SingleObj Γ × SingleObj A ⥤ SSet.{0}) : SimplicialGSet (Γ × A) :=
  letI o : SingleObj Γ × SingleObj A := (.star _, .star _)
  { S n := (Y.obj o).obj (op n)
    inst n := { smul g x := (Y.map (X := o) (Y := o) g).app _ x
                one_smul x := congrArg (·.app (op n) x) (Y.map_id o)
                mul_smul g h x := congrArg (·.app (op n) x) (Y.map_comp (X := o) (Y := o) (Z := o) h g) }
    face θ x := (Y.obj o).map θ.op x
    face_smul θ g x := (NatTrans.naturality_apply (Y.map (X := o) (Y := o) g) θ.op x).symm }

lemma toK_ofK (Y : SingleObj Γ × SingleObj A ⥤ SSet.{0}) : toK.obj (ofK Y) = Y := rfl

def TwistedLinearizations : SimplicialGSet (Γ × A) ⥤ SingleObj Γ ⥤ SimplicialObject (ModuleCat.{0} R) := toK ⋙ spaces _ ⋙ each _ (Tr.linearize χ)
def Lin : SimplicialGSet (Γ × A) ⥤ SimplicialObject (ModuleCat.{0} R) := TwistedLinearizations χ ⋙ (evaluation _ _).obj (.star Γ)
def C : SimplicialGSet (Γ × A) ⥤ ChainComplex (ModuleCat.{0} R) ℕ := Lin χ ⋙ alternatingFaceMapComplex _

variable {X Y : SimplicialGSet (Γ × A)} {i : ℕ} {M : Type} [AddCommGroup M] [Module R M]

def twistedChainAction (X : SimplicialGSet (Γ × A)) (g : Γ) : (C χ).obj X ⟶ (C χ).obj X :=
  (alternatingFaceMapComplex _).map (((TwistedLinearizations χ).obj X).map (X := .star Γ) (Y := .star Γ) g)

abbrev SimplicialGSet.sp (X : SimplicialGSet (Γ × A)) : Tr.Space A := ((spaces _).obj (toK.obj X)).obj (.star Γ)

def gen (X : SimplicialGSet (Γ × A)) (x : X.S ⦋i⦌) : ((C χ).obj X).X i := Tr.TwistedCoefficientModule.of χ (S := X.sp.V _⦋i⦌) x

lemma gen_smul (a : A) (x : X.S ⦋i⦌) : gen χ X (((1 : Γ), a) • x) = χ a • gen χ X x := Tr.TwistedCoefficientModule.of_smul χ (S := X.sp.V _⦋i⦌) a x

@[simp] lemma map_gen (u : X ⟶ Y) (x : X.S ⦋i⦌) : ((C χ).map u).f i (gen χ X x) = gen χ Y (u.f x) :=
  Tr.TwistedCoefficientModule.map_of χ _ (Tr.hom_smul (((spaces _).map (toK.map u)).app (.star Γ))) x

@[simp] lemma cact_gen_eq_gen_smul (g : Γ) (x : X.S ⦋i⦌) : (twistedChainAction χ X g).f i (gen χ X x) = gen χ X ((g, (1 : A)) • x) :=
  Tr.TwistedCoefficientModule.map_of χ _ (Tr.hom_smul (((spaces _).obj (toK.obj X)).map (X := .star Γ) (Y := .star Γ) g)) x

lemma face_gen {j : ℕ} (θ : ⦋j⦌ ⟶ ⦋i⦌) (x : X.S ⦋i⦌) : (((Lin χ).obj X).map θ.op).hom (gen χ X x) = gen χ X (X.face θ x) :=
  Tr.TwistedCoefficientModule.map_of χ _ (Tr.face_smul (X := X.sp) θ.op) x

lemma d_gen (x : X.S ⦋i + 1⦌) :
    ((C χ).obj X).d (i + 1) i (gen χ X x) = ∑ k : Fin (i + 2), (-1 : ℤ) ^ k.1 • gen χ X (X.face (SimplexCategory.δ k) x) := by
  have h (L : SimplicialObject (ModuleCat.{0} R)) (z : L _⦋i + 1⦌) :
      (AlternatingFaceMapComplex.objD L i).hom z = ∑ k : Fin (i + 2), (-1 : ℤ) ^ k.1 • (L.δ k).hom z := by simp
  simp only [← face_gen]
  exact (congrArg (·.hom (gen χ X x)) (alternatingFaceMapComplex_obj_d ((Lin χ).obj X) i)).trans (h _ _)

lemma exists_lift (X : SimplicialGSet (Γ × A)) (f : X.S ⦋i⦌ → M) (h : ∀ (a : A) x, f (((1 : Γ), a) • x) = χ a • f x) :
    ∃ g : ((C χ).obj X).X i →ₗ[R] M, ∀ x, g (gen χ X x) = f x :=
  ⟨Tr.TwistedCoefficientModule.lift χ (S := X.sp.V _⦋i⦌) f h, Tr.TwistedCoefficientModule.lift_of χ (S := X.sp.V _⦋i⦌) f h⟩

variable {χ} in
lemma lin_ext {f g : ((C χ).obj X).X i →ₗ[R] M} (h : ∀ x, f (gen χ X x) = g (gen χ X x)) : f = g := Tr.TwistedCoefficientModule.hom_ext χ (S := X.sp.V _⦋i⦌) h

variable {χ} in
lemma lin_eq (f g : ((C χ).obj X).X i →ₗ[R] M) (h : ∀ x, f (gen χ X x) = g (gen χ X x)) (z) : f z = g z := by rw [lin_ext h]

variable {χ} in
lemma lin_mem (f : ((C χ).obj X).X i →ₗ[R] M) (N : Submodule R M) (h : ∀ x, f (gen χ X x) ∈ N) (z) : f z ∈ N := by
  simpa using lin_eq (N.mkQ ∘ₗ f) 0 (by simpa using h) z

def IsScalarFixedSimplex (X : SimplicialGSet (Γ × A)) {n} (x : X.S n) : Prop := ∀ a : A, ((1 : Γ), a) • x = x

class Nontriv : Prop where
  out : ∃ a, IsUnit (χ a - 1)

lemma IsScalarFixedSimplex.gen [Nontriv χ] {x : X.S ⦋i⦌} (h : IsScalarFixedSimplex X x) : gen χ X x = 0 := by
  obtain ⟨a, ha⟩ := Nontriv.out (χ := χ)
  rw [← ha.smul_eq_zero, sub_smul, ← gen_smul, h a, one_smul, sub_self]

def P (X : SimplicialGSet (Γ × A)) : (C χ).obj X ⟶ (C χ).obj X := DoldKan.PInfty (X := (Lin χ).obj X)

def homotopyP (X : SimplicialGSet (Γ × A)) : Homotopy (P χ X) (𝟙 _) := DoldKan.homotopyPInftyToId _

@[simp] lemma P_P (z) : (P χ X).f i ((P χ X).f i z) = (P χ X).f i z := congrArg (·.hom z) (DoldKan.PInfty_f_idem (X := (Lin χ).obj X) i)

lemma P_map (u : X ⟶ Y) (z) : (P χ Y).f i (((C χ).map u).f i z) = ((C χ).map u).f i ((P χ X).f i z) :=
  congrArg (·.hom z) (DoldKan.PInfty_f_naturality i ((Lin χ).map u))

lemma P_cact_comm (g : Γ) (z) : (P χ X).f i ((twistedChainAction χ X g).f i z) = (twistedChainAction χ X g).f i ((P χ X).f i z) :=
  congrArg (·.hom z) (DoldKan.PInfty_f_naturality i (((TwistedLinearizations χ).obj X).map (X := .star Γ) (Y := .star Γ) g))

lemma P_low {x : X.S ⦋i + 1⦌} (h : Low X i x) : (P χ X).f (i + 1) (gen χ X x) = 0 := by
  have : x ∈ X.sset.degenerate (i + 1) := let ⟨m, θ, y, h, e⟩ := h; ⟨m.len, Nat.lt_succ_of_le h, θ, y, e⟩
  rw [SSet.degenerate_eq_iUnion_range_σ] at this
  obtain ⟨k, y, rfl⟩ := Set.mem_iUnion.1 this
  exact (congrArg _ (face_gen χ (SimplexCategory.σ k) y).symm).trans (congrArg (·.hom (gen χ X y)) (DoldKan.σ_comp_PInfty ((Lin χ).obj X) k))

lemma PInfty_comp {𝒜 : Type*} [Category 𝒜] [Preadditive 𝒜] (L : SimplicialObject 𝒜) {N : 𝒜} (f : L _⦋i + 1⦌ ⟶ N)
    (h : ∀ k, L.σ k ≫ f = 0) : DoldKan.PInfty.f (i + 1) ≫ f = f := by
  have key (p q : L _⦋i + 1⦌ ⟶ L _⦋i + 1⦌) (s : Finset (Fin (i + 1))) (r : Fin (i + 1) → (L _⦋i + 1⦌ ⟶ L _⦋i + 1⦌)) (h₁ : p + q = 𝟙 _)
      (h₂ : q = ∑ k ∈ s, r k ≫ L.δ k.rev.succ ≫ L.σ k.rev) : p ≫ f = f := by
    simpa [h₂, Preadditive.sum_comp, h] using h₁ =≫ f
  exact key _ _ _ _ (DoldKan.PInfty_f_add_QInfty_f (i + 1)) (DoldKan.decomposition_Q i (i + 1))

variable {χ} in
lemma apply_P (f : ((C χ).obj X).X (i + 1) →ₗ[R] M) (h : ∀ x, Low X i x → f (gen χ X x) = 0) (z) : f ((P χ X).f (i + 1) z) = f z :=
  congrArg (·.hom z) (PInfty_comp ((Lin χ).obj X) (i := i) (N := .of R M) (ModuleCat.ofHom f) fun k =>
    ModuleCat.hom_ext (lin_ext (χ := χ) (X := X) (i := i) fun y => (congrArg f (face_gen χ (SimplexCategory.σ k) y)).trans (h _ ⟨_, _, y, le_rfl, rfl⟩)))

end ArtinAllFields.GammaSpaceModel.Cell
