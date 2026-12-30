import Mathlib
noncomputable section
namespace ArtinAllFields.EisensteinLadder
variable {n : ℕ} {R S : Type} [CommRing R] [CommRing S]

def Same (i k : Fin (n+1)) : Prop := i = Fin.last n ↔ k = Fin.last n
instance (i k : Fin (n+1)) : Decidable (Same i k) := by unfold Same; infer_instance

def coneStructureConst (t : R) (i j k : Fin (n+1)) : R := if Same i k ∧ ¬ Same i j then t else 1

theorem coneStructureConst_assoc (t : R) (i j k l : Fin (n+1)) :
    coneStructureConst t i k l * coneStructureConst t i j k = coneStructureConst t i j l * coneStructureConst t j k l := by
  by_cases hi : i = Fin.last n <;> by_cases hj : j = Fin.last n <;> by_cases hk : k = Fin.last n <;>
    by_cases hl : l = Fin.last n <;> simp [coneStructureConst, Same, hi, hj, hk, hl]
@[simp] theorem coneStructureConst_self_left (t : R) (i k : Fin (n+1)) : coneStructureConst t i i k = 1 := by simp [coneStructureConst, Same]
@[simp] theorem coneStructureConst_self_right (t : R) (i k : Fin (n+1)) : coneStructureConst t i k k = 1 := by simp [coneStructureConst]

@[ext] structure Cone (n : ℕ) (t : R) where
  m : Matrix (Fin (n+1)) (Fin (n+1)) R

namespace Cone
variable {t : R}
theorem m_injective : Function.Injective (m : Cone n t → _) := fun _ _ => Cone.ext
instance instZero : Zero (Cone n t) := ⟨⟨0⟩⟩
instance instOne : One (Cone n t) := ⟨⟨1⟩⟩
instance instAdd : Add (Cone n t) := ⟨fun a b => ⟨a.m + b.m⟩⟩
instance instNeg : Neg (Cone n t) := ⟨fun a => ⟨-a.m⟩⟩
instance instSub : Sub (Cone n t) := ⟨fun a b => ⟨a.m - b.m⟩⟩
instance instSMul {M : Type} [SMul M R] : SMul M (Cone n t) := ⟨fun c a => ⟨c • a.m⟩⟩
instance instMul : Mul (Cone n t) := ⟨fun a b => ⟨Matrix.of fun i k => ∑ j, coneStructureConst t i j k * (a.m i j * b.m j k)⟩⟩
@[simp] theorem zero_m : (0 : Cone n t).m = 0 := rfl
@[simp] theorem one_m : (1 : Cone n t).m = 1 := rfl
@[simp] theorem add_m (a b : Cone n t) : (a + b).m = a.m + b.m := rfl
@[simp] theorem neg_m (a : Cone n t) : (-a).m = -a.m := rfl
@[simp] theorem sub_m (a b : Cone n t) : (a - b).m = a.m - b.m := rfl
@[simp] theorem smul_m {M : Type} [SMul M R] (c : M) (a : Cone n t) : (c • a).m = c • a.m := rfl
theorem mul_m (a b : Cone n t) (i k) : (a * b).m i k = ∑ j, coneStructureConst t i j k * (a.m i j * b.m j k) := rfl

instance instAddCommGroup : AddCommGroup (Cone n t) :=
  m_injective.addCommGroup _ rfl (fun _ _ => rfl) (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) fun _ _ => rfl
instance instModule : Module R (Cone n t) := m_injective.module R ⟨⟨m, rfl⟩, fun _ _ => rfl⟩ fun _ _ => rfl
instance instRing : Ring (Cone n t) where
  left_distrib a b c := by ext; simp [mul_m, mul_add, Finset.sum_add_distrib]
  right_distrib a b c := by ext; simp [mul_m, mul_add, add_mul, Finset.sum_add_distrib]
  zero_mul a := by ext; simp [mul_m]
  mul_zero a := by ext; simp [mul_m]
  one_mul a := by ext; simp [mul_m, Matrix.one_apply]
  mul_one a := by ext; simp [mul_m, Matrix.one_apply]
  mul_assoc a b c := by
    ext i l
    simp only [mul_m, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
    linear_combination a.m i j * b.m j k * c.m k l * coneStructureConst_assoc t i j k l
instance instAlgebra : Algebra R (Cone n t) :=
  Algebra.ofModule (fun c a b => by ext; simp [mul_m, Finset.mul_sum, mul_assoc, mul_left_comm])
    fun c a b => by ext; simp [mul_m, Finset.mul_sum, mul_left_comm]

def map (f : R →+* S) {s : S} (h : f t = s) : Cone n t →+* Cone n s where
  toFun a := ⟨a.m.map f⟩
  map_one' := by ext1; simp
  map_zero' := by ext; simp
  map_add' a b := by ext; simp
  map_mul' a b := by
    have : ∀ i j k : Fin (n+1), f (coneStructureConst t i j k) = coneStructureConst s i j k := fun i j k => by
      unfold coneStructureConst; split_ifs <;> simp [h]
    ext; simp [mul_m, this]
@[simp] theorem map_m (f : R →+* S) {s : S} (h : f t = s) (a : Cone n t) : (map f h a).m = a.m.map f := rfl

def reg (a : Cone n t) : R :=
  (a.m.submatrix Fin.castSucc Fin.castSucc - a.m (Fin.last n) (Fin.last n) • (1 : Matrix (Fin n) (Fin n) R)).det

def cross (a a' : Cone n t) : R := ∑ i, ∑ k, if Same i k then 0 else a.m i k * a'.m k i
end Cone

abbrev Full (n : ℕ) := Fin (n+1) × Fin (n+1)
abbrev Levi (n : ℕ) := {a : Full n // Same a.1 a.2}

section
variable {Γ Λ ι : Type} [Monoid Γ] [Fintype ι] [DecidableEq ι]

abbrev ConeRepresentation (n : ℕ) (Γ R : Type) [Monoid Γ] [CommRing R] := Γ →* Cone n (0 : R)
def ConeRepresentation.push (x : ConeRepresentation n Γ R) (f : R →+* S) : ConeRepresentation n Γ S := (Cone.map f f.map_zero).toMonoidHom.comp x
@[simp] theorem ConeRepresentation.push_m (x : ConeRepresentation n Γ R) (f : R →+* S) (g) : (x.push f g).m = (x g).m.map f := rfl
def full (x : ConeRepresentation n Γ R) (g : Γ) (a : Full n) : R := (x g).m a.1 a.2
def levi (x : ConeRepresentation n Γ R) (g : Γ) (a : Levi n) : R := (x g).m a.1.1 a.1.2

def frameDet (c : Γ → ι → R) (f : ι → Γ) : R := (Matrix.of fun a => c (f a)).det

def rel (c : Γ → ι → R) (g : Option ι → Γ) (i : Option ι) : R :=
  (Matrix.of fun j (a : Option ι) => a.elim (if j = i then 1 else 0) (c (g j))).det

def onRel (c : Γ → ι → R) (b : Γ → Γ → R) (g h : Option ι → Γ) : R :=
  ∑ i, ∑ j, rel c g i * rel c h j * b (g i) (h j)

def pairing (c : Γ → ι → R) (e : Γ → R) := onRel c fun g h => e (g * h)

def e0 (x : ConeRepresentation n Γ R) := onRel (levi x) fun g h => (x g).cross (x h)

def gram (T : Γ → R) (g h : Option ι → Γ) : R := (Matrix.of fun i j => T (g i * h j)).det

def IsTrace {M : Type} (e : Γ → M) : Prop := ∀ g h, e (g * h) = e (h * g)

structure Fields (R : Type) [CommRing R] where
  S : Submodule R (Derivation ℤ R R)
  lie_mem : ∀ ξ ∈ S, ∀ η ∈ S, ⁅ξ, η⁆ ∈ S

def Scales (ξ : Derivation ℤ R R) (β γ : R) (y : Cone n (0 : R)) : Prop :=
  ∀ i k, ξ (y.m i k) = (if Same i k then 0 else if k = Fin.last n then β else γ) * y.m i k

def Local (𝒟 : Fields R) (x : ConeRepresentation n Γ R) (X : Set Γ) (s : R) : Prop :=
  ∀ ξ ∈ 𝒟.S, (∀ g ∈ X, ∀ i k, ξ ((x g).m i k) = 0) → ξ s = 0

def Effaced (𝒟 : Fields R) (x : ConeRepresentation n Γ R) (X : Set Γ) (μ : ℕ) (s : R) : Prop :=
  ∀ ξ ∈ 𝒟.S, ∀ β γ : R, (∀ g ∈ X, Scales ξ β γ (x g)) → ξ s = μ * (β + γ) * s

theorem Effaced.local {𝒟 : Fields R} {x : ConeRepresentation n Γ R} {X μ s} (h : Effaced 𝒟 x X μ s) : Local 𝒟 x X s :=
  fun ξ hξ H => by simpa using h ξ hξ 0 0 fun g hg i k => by simp [H g hg]

def Indep (𝒟 : Fields R) (x : ConeRepresentation n Γ R) (ℓ : Λ → Γ) (δ : R) : Prop :=
  ∀ Y : Λ → Full n → R, ∃ ξ ∈ 𝒟.S, ∀ a c, ξ (full x (ℓ a) c) = δ * Y a c

structure IsDual [DecidableEq Λ] (𝒟 : Fields R) (x : ConeRepresentation n Γ R) (X : Set Γ) (ℓ : Λ → Γ)
    (D : Λ → Full n → Derivation ℤ R R) : Prop where
  mem : ∀ a c, D a c ∈ 𝒟.S
  frame : ∀ a c, ∀ g ∈ X, ∀ c', D a c (full x g c') = 0
  dual : ∀ a c a' c', D a c (full x (ℓ a') c') = if a' = a ∧ c' = c then 1 else 0
end
end ArtinAllFields.EisensteinLadder
