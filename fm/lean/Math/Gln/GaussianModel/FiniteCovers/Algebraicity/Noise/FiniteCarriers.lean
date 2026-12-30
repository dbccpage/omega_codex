import Gln.GaussianModel.FiniteCovers.Algebraicity.TameNumbers.Arithmetic
import Gln.GaussianModel.FiniteCovers.Algebraicity.TameNumbers.InternalFunctions
import Gln.GaussianModel.FiniteCovers.Algebraicity.TameNumbers.TameSums

noncomputable section
namespace FiniteCoverTheory.DivisibilityMarkings
open Filter

structure Space (I : Index) where
  α : I → Type
  [finite : ∀ i, Finite (α i)]
  [nonempty : ∀ i, Nonempty (α i)]
  tame : I.Tame fun i => Real.log (Nat.card (α i)) / I.U i

structure FinAb (I : Index) extends Space I where
  [group : ∀ i, AddCommGroup (α i)]

attribute [instance] Space.finite Space.nonempty FinAb.group
attribute [coe] FinAb.toSpace

variable {I : Index}

instance : CoeFun (Space I) fun _ => I → Type := ⟨Space.α⟩
instance : CoeFun (FinAb I) fun _ => I → Type := ⟨fun A => A.α⟩
instance : Coe (FinAb I) (Space I) := ⟨FinAb.toSpace⟩

def Space.size (Ω : Space I) : I.K := I.st fun i => Real.log (Nat.card (Ω i)) / I.U i

abbrev Space.prod (Ω Ω' : Space I) : Space I := ⟨fun i => Ω i × Ω' i, (Ω.tame.add Ω'.tame).mono <| .of_forall fun i => by
  rw [Nat.card_prod, Nat.cast_mul, Real.log_mul (mod_cast Nat.card_pos.ne') (mod_cast Nat.card_pos.ne'), add_div]⟩

abbrev Space.pow (Ω : Space I) (n : I.N) : Space I := ⟨fun i => Fin (n.out i) → Ω i,
  (n.is_out.tame.mul Ω.tame).mono <| .of_forall fun i => by simp [Nat.card_fun, mul_div_assoc]⟩

theorem Space.is_size (Ω : Space I) : I.IsTameRepresentative (fun i => Real.log (Nat.card (Ω i)) / I.U i) Ω.size := Ω.tame.is

namespace FinAb

abbrev prod (A B : FinAb I) : FinAb I := ⟨A.toSpace.prod B⟩
abbrev pow (A : FinAb I) (n : I.N) : FinAb I := ⟨A.toSpace.pow n⟩

abbrev Hom (A B : FinAb I) := ∀ i, A i →+ B i

namespace Hom
variable {A B C : FinAb I}

protected def id (A : FinAb I) : A.Hom A := fun _ => .id _
def comp (g : B.Hom C) (f : A.Hom B) : A.Hom C := fun i => (g i).comp (f i)
def fst (A B : FinAb I) : (A.prod B).Hom A := fun _ => .fst _ _
def snd (A B : FinAb I) : (A.prod B).Hom B := fun _ => .snd _ _
def inl (A B : FinAb I) : A.Hom (A.prod B) := fun _ => .inl _ _
def inr (A B : FinAb I) : B.Hom (A.prod B) := fun _ => .inr _ _
protected def prod (f : A.Hom B) (g : A.Hom C) : A.Hom (B.prod C) := fun i => (f i).prod (g i)
def coprod (f : A.Hom C) (g : B.Hom C) : (A.prod B).Hom C := fun i => (f i).coprod (g i)

def eval (A : FinAb I) (n j : I.N) : (A.pow n).Hom A :=
  fun i => if h : j.out i < n.out i then Pi.evalAddMonoidHom (fun _ => A i) ⟨_, h⟩ else 0

def single (A : FinAb I) (n j : I.N) : A.Hom (A.pow n) :=
  fun i => if h : j.out i < n.out i then AddMonoidHom.single (fun _ => A i) ⟨_, h⟩ else 0

end Hom
end FinAb

structure FinElements (I : Index) where
  E : FinAb I → Type 1
  [group : ∀ A, AddCommGroup (E A)]
  hom {A B : FinAb I} : A.Hom B → E A →+ E B
  hom_id {A} (x : E A) : hom (.id A) x = x
  hom_comp {A B C : FinAb I} (g : B.Hom C) (f : A.Hom B) (x) : hom (g.comp f) x = hom g (hom f x)
  hom_add {A B : FinAb I} (f g : A.Hom B) (x) : hom (f + g) x = hom f x + hom g x
  hom_congr {A B : FinAb I} {f g : A.Hom B} : (∀ᶠ i in I.𝒰, f i = g i) → hom f = hom g

attribute [instance] FinElements.group

def FinAb.Hom.app {A B : FinAb I} (f : A.Hom B) {F : FinElements I} (x : F.E A) : F.E B := F.hom f x

variable {A B C : FinAb I} {F : FinElements I}

def FinElements.pair (x : F.E A) (y : F.E B) : F.E (A.prod B) := (FinAb.Hom.inl A B).app x + (FinAb.Hom.inr A B).app y

namespace FinAb.Hom

@[simp] theorem id_apply (i) : Hom.id A i = .id (A i) := rfl
@[simp] theorem comp_apply (g : B.Hom C) (f : A.Hom B) (i) : g.comp f i = (g i).comp (f i) := rfl
@[simp] theorem fst_apply (i) : fst A B i = .fst (A i) (B i) := rfl
@[simp] theorem snd_apply (i) : snd A B i = .snd (A i) (B i) := rfl
@[simp] theorem inl_apply (i) : inl A B i = .inl (A i) (B i) := rfl
@[simp] theorem inr_apply (i) : inr A B i = .inr (A i) (B i) := rfl
@[simp] theorem prod_apply (f : A.Hom B) (g : A.Hom C) (i) : f.prod g i = (f i).prod (g i) := rfl
@[simp] theorem coprod_apply (f : A.Hom C) (g : B.Hom C) (i) : f.coprod g i = (f i).coprod (g i) := rfl

@[simp] theorem hom_eq (f : A.Hom B) (x : F.E A) : F.hom f x = f.app x := rfl
@[simp] theorem app_zero (f : A.Hom B) : f.app (0 : F.E A) = 0 := map_zero (F.hom f)
@[simp] theorem app_add (f : A.Hom B) (x y : F.E A) : f.app (x + y) = f.app x + f.app y := map_add (F.hom f) x y
@[simp] theorem app_neg (f : A.Hom B) (x : F.E A) : f.app (-x) = -f.app x := map_neg (F.hom f) x
@[simp] theorem app_sub (f : A.Hom B) (x y : F.E A) : f.app (x - y) = f.app x - f.app y := map_sub (F.hom f) x y
@[simp] theorem id_app (x : F.E A) : (Hom.id A).app x = x := F.hom_id x
@[simp] theorem comp_app (g : B.Hom C) (f : A.Hom B) (x : F.E A) : (g.comp f).app x = g.app (f.app x) := F.hom_comp g f x
@[simp] theorem add_app (f g : A.Hom B) (x : F.E A) : app (f + g) x = f.app x + g.app x := F.hom_add f g x
@[simp] theorem zero_app (x : F.E A) : app (0 : A.Hom B) x = 0 := by simpa using add_app (0 : A.Hom B) 0 x
@[simp] theorem sub_app (f g : A.Hom B) (x : F.E A) : app (f - g) x = f.app x - g.app x := by
  rw [eq_sub_iff_add_eq, ← add_app, sub_add_cancel]
@[simp] theorem neg_app (f : A.Hom B) (x : F.E A) : app (-f) x = -f.app x := by simpa using sub_app 0 f x

theorem app_congr {f g : A.Hom B} (h : ∀ᶠ i in I.𝒰, ∀ a, f i a = g i a) (x : F.E A) : f.app x = g.app x :=
  congr($(F.hom_congr (h.mono fun _ h => AddMonoidHom.ext h)) x)

theorem app_app {f : A.Hom B} {g : B.Hom C} (k : A.Hom C) (h : ∀ᶠ i in I.𝒰, ∀ a, g i (f i a) = k i a) (x : F.E A) :
    g.app (f.app x) = k.app x := (comp_app g f x).symm.trans (app_congr h x)

end FinAb.Hom

namespace FinElements
open FinAb.Hom
variable (x x' : F.E A) (y y' : F.E B) (z : F.E (A.prod B))

@[simp] theorem fst_pair : (fst A B).app (pair x y) = x := by
  rw [pair, app_add, app_app (.id A) (by simp), app_app 0 (by simp)]; simp

@[simp] theorem snd_pair : (snd A B).app (pair x y) = y := by
  rw [pair, app_add, app_app 0 (by simp), app_app (.id B) (by simp)]; simp

@[simp] theorem pair_eta : pair ((fst A B).app z) ((snd A B).app z) = z := by
  rw [pair, ← comp_app, ← comp_app, ← add_app, app_congr (g := .id _) (by simp), id_app]

theorem exists_pair : ∃ x y, z = pair x y := ⟨_, _, (pair_eta z).symm⟩

@[ext] theorem prod_ext {z z' : F.E (A.prod B)} (h : (fst A B).app z = (fst A B).app z')
    (k : (snd A B).app z = (snd A B).app z') : z = z' := by rw [← pair_eta z, h, k, pair_eta]

@[simp] theorem pair_inj : pair x y = pair x' y' ↔ x = x' ∧ y = y' := by simp [FinElements.prod_ext_iff]
@[simp] theorem pair_eq_zero : pair x y = 0 ↔ x = 0 ∧ y = 0 := by simp [FinElements.prod_ext_iff]
@[simp] theorem pair_add : pair x y + pair x' y' = pair (x + x') (y + y') := by simp [FinElements.prod_ext_iff]
@[simp] theorem pair_sub : pair x y - pair x' y' = pair (x - x') (y - y') := by simp [FinElements.prod_ext_iff]
@[simp] theorem pair_neg : -pair x y = pair (-x) (-y) := by simp [FinElements.prod_ext_iff]
@[simp] theorem inl_app : (inl A B).app x = pair x 0 := by simp [pair]
@[simp] theorem inr_app : (inr A B).app y = pair 0 y := by rw [pair, app_zero, zero_add]

@[simp] theorem prod_app (f : A.Hom B) (g : A.Hom C) : (f.prod g).app x = pair (f.app x) (g.app x) :=
  prod_ext (by rw [fst_pair, app_app f (by simp)]) (by rw [snd_pair, app_app g (by simp)])

@[simp] theorem coprod_app (f : A.Hom C) (g : B.Hom C) : (f.coprod g).app z = f.app ((fst A B).app z) + g.app ((snd A B).app z) := by
  rw [← comp_app, ← comp_app, ← add_app]; exact app_congr (by simp) z

end FinElements

end FiniteCoverTheory.DivisibilityMarkings
