import Mathlib
noncomputable section
open Filter Topology
namespace ArtinSoluble.L.BerkovichSpaces
variable {𝕜 X A : Type} [CommRing 𝕜] [Ring A] [Algebra 𝕜 A]

def AlexanderSpanierCochain₃ (X : Type) (_ε : A →ₐ[𝕜] A) : Type := X → List X → A

namespace AlexanderSpanierCochain₃
variable {ε : A →ₐ[𝕜] A}
def mk (f : X → List X → A) : AlexanderSpanierCochain₃ X ε := f
def val (φ : AlexanderSpanierCochain₃ X ε) (x : X) (l : List X) : A := φ x l
@[ext] theorem ext {φ ψ : AlexanderSpanierCochain₃ X ε} (h : ∀ x l, φ.val x l = ψ.val x l) : φ = ψ := funext₂ h
instance instAddCommGroup : AddCommGroup (AlexanderSpanierCochain₃ X ε) := inferInstanceAs (AddCommGroup (X → List X → A))
instance instModule : Module 𝕜 (AlexanderSpanierCochain₃ X ε) := inferInstanceAs (Module 𝕜 (X → List X → A))
def cone (x : X) (φ : AlexanderSpanierCochain₃ X ε) : AlexanderSpanierCochain₃ X ε := mk fun y l => φ.val x (y :: l)
def of (f : X → A) : AlexanderSpanierCochain₃ X ε := mk fun x l => match l with | [] => f x | _ :: _ => 0
def mulAux : List X → AlexanderSpanierCochain₃ X ε → AlexanderSpanierCochain₃ X ε → X → A
  | [], φ, ψ, x => φ.val x [] * ψ.val x []
  | y :: l, φ, ψ, x => (ε ^ (l.length + 1)) (φ.val x []) * ψ.val x (y :: l) + mulAux l (cone x φ) ψ y
instance instMul : Mul (AlexanderSpanierCochain₃ X ε) := ⟨fun φ ψ => mk fun x l => mulAux l φ ψ x⟩
instance instOne : One (AlexanderSpanierCochain₃ X ε) := ⟨of 1⟩
section
variable (φ ψ : AlexanderSpanierCochain₃ X ε) (x y : X) (l : List X) (c : 𝕜) (f : X → A)
@[simp] theorem val_mk (f : X → List X → A) : (mk f : AlexanderSpanierCochain₃ X ε).val x l = f x l := rfl
@[simp] theorem val_zero : (0 : AlexanderSpanierCochain₃ X ε).val x l = 0 := rfl
@[simp] theorem val_add : (φ + ψ).val x l = φ.val x l + ψ.val x l := rfl
@[simp] theorem val_sub : (φ - ψ).val x l = φ.val x l - ψ.val x l := rfl
@[simp] theorem val_neg : (-φ).val x l = -φ.val x l := rfl
@[simp] theorem val_smul : (c • φ).val x l = c • φ.val x l := rfl
@[simp] theorem val_cone : (cone x φ).val y l = φ.val x (y :: l) := rfl
@[simp] theorem val_of_nil : (of f : AlexanderSpanierCochain₃ X ε).val x [] = f x := rfl
@[simp] theorem val_of_cons : (of f : AlexanderSpanierCochain₃ X ε).val x (y :: l) = 0 := rfl
@[simp] theorem val_one_nil : (1 : AlexanderSpanierCochain₃ X ε).val x [] = 1 := rfl
@[simp] theorem val_one_cons : (1 : AlexanderSpanierCochain₃ X ε).val x (y :: l) = 0 := rfl
@[simp] theorem cone_zero : cone x (0 : AlexanderSpanierCochain₃ X ε) = 0 := rfl
@[simp] theorem cone_one : cone x (1 : AlexanderSpanierCochain₃ X ε) = 0 := rfl
@[simp] theorem cone_of : cone x (of f : AlexanderSpanierCochain₃ X ε) = 0 := rfl
@[simp] theorem cone_add : cone x (φ + ψ) = cone x φ + cone x ψ := rfl
@[simp] theorem cone_smul : cone x (c • φ) = c • cone x φ := rfl
@[simp] theorem val_mul_nil : (φ * ψ).val x [] = φ.val x [] * ψ.val x [] := rfl
theorem val_mul_cons : (φ * ψ).val x (y :: l) =
    (ε ^ (l.length + 1)) (φ.val x []) * ψ.val x (y :: l) + (cone x φ * ψ).val y l := rfl
end
attribute [-simp] AlgHom.coe_pow
private theorem zero_mul' (φ : AlexanderSpanierCochain₃ X ε) : 0 * φ = 0 := by
  ext x l; induction l generalizing x <;> simp_all [val_mul_cons]
private theorem add_mul' (φ φ' ψ : AlexanderSpanierCochain₃ X ε) : (φ + φ') * ψ = φ * ψ + φ' * ψ := by
  ext x l; induction l generalizing x φ φ' <;> simp_all [val_mul_cons, add_mul]; abel
theorem val_of_mul (f : X → A) (φ : AlexanderSpanierCochain₃ X ε) (x l) : (of f * φ).val x l = (ε ^ l.length) (f x) * φ.val x l := by
  cases l <;> simp [val_mul_cons, zero_mul']
theorem cone_mul (x : X) (φ ψ : AlexanderSpanierCochain₃ X ε) : cone x (φ * ψ) = of (fun _ => ε (φ.val x [])) * cone x ψ + cone x φ * ψ := by
  ext y l; simp [val_mul_cons, val_of_mul, pow_succ]
instance instRing : Ring (AlexanderSpanierCochain₃ X ε) where
  zero_mul := zero_mul'
  right_distrib := add_mul'
  mul_zero φ := by ext x l; induction l generalizing x φ <;> simp_all [val_mul_cons]
  left_distrib φ ψ ψ' := by ext x l; induction l generalizing x φ <;> simp_all [val_mul_cons, mul_add]; abel
  one_mul φ := by ext x l; cases l <;> simp [val_mul_cons, zero_mul']
  mul_one φ := by ext x l; induction l generalizing x φ <;> simp_all [val_mul_cons]
  mul_assoc φ ψ χ := by
    ext x l
    induction l generalizing x φ ψ with
    | nil => simp [mul_assoc]
    | cons y l ih => simp [val_mul_cons, cone_mul, add_mul', ih, val_of_mul, pow_succ, mul_add, mul_assoc, add_assoc]
instance instAlgebra : Algebra 𝕜 (AlexanderSpanierCochain₃ X ε) := .ofModule
  (fun c φ ψ => by ext x l; induction l generalizing x φ <;> simp_all [val_mul_cons])
  (fun c φ ψ => by ext x l; induction l generalizing x φ <;> simp_all [val_mul_cons])

def δAux : List X → AlexanderSpanierCochain₃ X ε → X → A
  | [], _, _ => 0
  | y :: l, φ, x => φ.val y l - (of fun _ => φ.val x [] : AlexanderSpanierCochain₃ X ε).val y l - δAux l (cone x φ) y
def δ : AlexanderSpanierCochain₃ X ε →ₗ[𝕜] AlexanderSpanierCochain₃ X ε where
  toFun φ := mk fun x l => δAux l φ x
  map_add' φ ψ := by
    ext x l
    simp only [val_add, val_mk]
    induction l generalizing x φ ψ with
    | nil => simp [δAux]
    | cons y l ih => simp only [δAux, cone_add, ih]; cases l <;> simp <;> abel
  map_smul' c φ := by
    ext x l
    simp only [val_smul, val_mk, RingHom.id_apply]
    induction l generalizing x φ with
    | nil => simp [δAux]
    | cons y l ih => simp only [δAux, cone_smul, ih]; cases l <;> simp [smul_sub]
@[simp] theorem val_δ_nil (φ : AlexanderSpanierCochain₃ X ε) (x : X) : (δ φ).val x [] = 0 := rfl
theorem cone_δ (φ : AlexanderSpanierCochain₃ X ε) (x : X) : cone x (δ φ) = φ - of (fun _ => φ.val x []) - δ (cone x φ) := rfl

def vert (d : A →ₗ[𝕜] A) : AlexanderSpanierCochain₃ X ε →ₗ[𝕜] AlexanderSpanierCochain₃ X ε where
  toFun φ := mk fun x l => (-1 : 𝕜) ^ l.length • d (φ.val x l)
  map_add' _ _ := by ext; simp
  map_smul' c _ := by ext; simp [smul_comm c]

def pull {Y B : Type} [Ring B] [Algebra 𝕜 B] {ε' : B →ₐ[𝕜] B} (f : Y → X) (g : A →ₗ[𝕜] B) : AlexanderSpanierCochain₃ X ε →ₗ[𝕜] AlexanderSpanierCochain₃ Y ε' where
  toFun φ := mk fun y l => g (φ.val (f y) (l.map f))
  map_add' _ _ := by ext; simp
  map_smul' _ _ := by ext; simp

def deg (𝒜 : ℤ → Submodule 𝕜 A) (k : ℤ) : Submodule 𝕜 (AlexanderSpanierCochain₃ X ε) where
  carrier := {φ | (∃ s : Set A, s.Finite ∧ ∀ x l, φ.val x l ∈ s) ∧ ∀ x l, φ.val x l ∈ 𝒜 (k - l.length)}
  zero_mem' := ⟨⟨{0}, Set.finite_singleton _, fun _ _ => rfl⟩, fun _ _ => zero_mem _⟩
  add_mem' := fun ⟨⟨_, hs, h⟩, d⟩ ⟨⟨_, ht, k⟩, e⟩ =>
    ⟨⟨_, hs.add ht, fun x l => Set.add_mem_add (h x l) (k x l)⟩, fun x l => add_mem (d x l) (e x l)⟩
  smul_mem' := fun c _ ⟨⟨_, hs, h⟩, d⟩ => ⟨⟨_, hs.image (c • ·), fun x l => ⟨_, h x l, rfl⟩⟩, fun x l => Submodule.smul_mem _ c (d x l)⟩

def loc [TopologicalSpace X] (x : X) (G : AddSubgroup A) : AddSubgroup (AlexanderSpanierCochain₃ X ε) where
  carrier := {φ | ∃ U ∈ 𝓝 x, ∀ y ∈ U, ∀ l : List X, (∀ z ∈ l, z ∈ U) → φ.val y l ∈ G}
  zero_mem' := ⟨_, univ_mem, fun _ _ _ _ => zero_mem _⟩
  neg_mem' := fun ⟨U, hU, h⟩ => ⟨U, hU, fun y hy l hl => neg_mem (h y hy l hl)⟩
  add_mem' := fun ⟨_, hU, h⟩ ⟨_, hV, k⟩ => ⟨_, inter_mem hU hV, fun y hy l hl =>
    add_mem (h y hy.1 l fun z hz => (hl z hz).1) (k y hy.2 l fun z hz => (hl z hz).2)⟩
end AlexanderSpanierCochain₃
end ArtinSoluble.L.BerkovichSpaces
