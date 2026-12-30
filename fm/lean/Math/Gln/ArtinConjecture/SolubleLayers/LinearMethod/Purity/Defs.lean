import Mathlib
namespace ArtinSoluble.L.Purity₂

variable {k Γ : Type} [Field k] [Group Γ]

def IsChar (L : Subgroup Γ) (χ : Γ → kˣ) : Prop := ∀ a ∈ L, ∀ b ∈ L, χ (a * b) = χ a * χ b

structure CharOf (N L : Subgroup Γ) (η : Γ → kˣ) : Prop where
  isChar : IsChar L η
  triv : ∀ g ∈ N, η g = 1

structure Lists (N L : Subgroup Γ) {ι : Type} [Fintype ι] (η : ι → Γ → kˣ) : Prop where
  le : N ≤ L
  char : ∀ i, CharOf N L (η i)
  inj : ∀ i j, (∀ g ∈ L, η i g = η j g) → i = j
  card : Fintype.card ι = N.relIndex L

def Reach (L M : Subgroup Γ) : Prop := Relation.ReflTransGen (fun A B : Subgroup Γ => B ≤ A ∧ ⁅A, A⁆ ≤ B) L M

def Galois (N L : Subgroup Γ) : Prop := N ≤ L ∧ ∀ g ∈ L, ∀ x ∈ N, g * x * g⁻¹ ∈ N

section
variable {X V : Type} [MulAction Γ X]

def Inv (L : Subgroup Γ) (x : X → V) : Prop := ∀ l ∈ L, ∀ r, x (l • r) = x r

def Eig [SMul k V] (L : Subgroup Γ) (χ : Γ → kˣ) (u : X → V) : Prop := ∀ l ∈ L, ∀ r, u (l • r) = (χ l : k) • u r

def tr (g : Γ) (x : X → V) : X → V := fun r => x (g⁻¹ • r)

def orb (L : Subgroup Γ) (s : X) : Set X := {t | ∃ l ∈ L, l • s = t}

def NonSplit (N L : Subgroup Γ) (s : X) : Prop := ∀ l ∈ L, l • s ∈ orb N s

def SameAt (L : Subgroup Γ) (s : X) (χ χ' : Γ → kˣ) : Prop := ∀ l ∈ L, l • s = s → χ l = χ' l

variable [AddCommGroup V] [Module k V]

def mix (f : (X → V) → k) (x y y' : X → V) : k := f x * f (x + y + y') - f (x + y) * f (x + y')

def defect (f : (X → V) → k) (x : X → V) (φ φ' : X → k) (e e' : X → V) : k :=
  mix f x (φ • e) (φ' • e') + (f (x + φ • e') - f x) * (f (x + φ' • e) - f x)
end

variable (k Γ) in
structure PreBlocks where
  X : Type
  S : Type
  V : Type
  [actX : MulAction Γ X]
  [actS : MulAction Γ S]
  [addV : AddCommGroup V]
  [modV : Module k V]
  slot : X → S
  slot_smul : ∀ (g : Γ) r, slot (g • r) = g • slot r
  slot_surj : Function.Surjective slot
  finite : Finite (MulAction.orbitRel.Quotient Γ X)
  cols : Submodule k (X → V)
  cols_tr : ∀ g : Γ, ∀ e ∈ cols, tr g e ∈ cols
  cols_mul : ∀ c : S → k, ∀ e ∈ cols, (c ∘ slot) • e ∈ cols
  junk : X → Submodule k V
  commonKernel_smul : ∀ (g : Γ) r, junk (g • r) = junk r

attribute [instance] PreBlocks.actX PreBlocks.actS PreBlocks.addV PreBlocks.modV

namespace PreBlocks
variable (B : PreBlocks k Γ) (L : Subgroup Γ) (χ : Γ → kˣ)

abbrev Pt : Type := B.X → B.V

def VanishesOutsideSlots {M : Type} [Zero M] (T : Set B.S) (u : B.X → M) : Prop := ∀ r, B.slot r ∉ T → u r = 0

structure IsRow (s : B.S) (φ : B.X → k) : Prop where
  eig : Eig L χ⁻¹ φ
  on : B.VanishesOutsideSlots (orb L s) φ

structure IsCol (s : B.S) (e : B.Pt) : Prop where
  mem : e ∈ B.cols
  eig : Eig L χ e
  on : B.VanishesOutsideSlots (orb L s) e

def null (r : B.X) : Submodule k B.V :=
  B.junk r ⊔ .span k {v | ∃ e ∈ B.cols, ∃ l ∈ L, l • B.slot r = B.slot r ∧ v = e (l • r) - (χ l : k) • e r}

def dirs (T : Set B.S) : Submodule k B.Pt := .span k {d | ∃ s ∈ T, ∃ φ e, B.IsRow L χ s φ ∧ B.IsCol L χ s e ∧ d = φ • e}

structure IsForm (f : B.Pt → k) : Prop where
  finite : L.FiniteIndex
  isChar : IsChar L χ
  affine : ∀ x s φ e, Inv L x → B.IsRow L χ s φ → B.IsCol L χ s e → ∀ t : k,
    f (x + t • φ • e) = f x + t * (f (x + φ • e) - f x)
  null : ∀ x x', Inv L x → Inv L x' → (∀ r, x r - x' r ∈ B.null L χ r) → f x = f x'

def Coupled (f : B.Pt → k) (s s' : B.S) : Prop :=
  ∃ x y y', Inv L x ∧ Inv L y ∧ Inv L y' ∧ B.VanishesOutsideSlots (orb L s) y ∧ B.VanishesOutsideSlots (orb L s') y' ∧ mix f x y y' ≠ 0

def PureAt (s : B.S) (f : B.Pt → k) (x : B.Pt) : Prop :=
  ∀ φ φ' e e', B.IsRow L χ s φ → B.IsRow L χ s φ' → B.IsCol L χ s e → B.IsCol L χ s e' → defect f x φ φ' e e' = 0

abbrev Mat : Type := B.S → B.Pt →ₗ[k] (B.X → k) →ₗ[k] k

def Lifts (T : Set B.S) (f : B.Pt → k) (x : B.Pt) (G : B.Mat) : Prop :=
  ∀ (n : ℕ) (s : Fin n → B.S) (φ : Fin n → B.X → k) (e : Fin n → B.Pt),
    (∀ i, s i ∈ T ∧ B.IsRow L χ (s i) (φ i) ∧ B.IsCol L χ (s i) (e i)) →
    f (x + ∑ i, φ i • e i) = f x * (1 + Matrix.of fun i j => G (s i) (e i) (φ j)).det

def Gaussian (T : Set B.S) (f : B.Pt → k) : Prop := ∀ x, Inv L x → f x ≠ 0 → ∃ G, B.Lifts L χ T f x G

def Gauge (T : Set B.S) (G G' : B.Mat) : Prop := ∃ c : B.S → kˣ, Inv L c ∧
  ∀ s ∈ T, ∀ s' ∈ T, ∀ e φ, B.IsCol L χ s e → B.IsRow L χ s' φ → G' s e φ = (c s / c s' : k) * G s e φ

structure Tower (N L : Subgroup Γ) (χ : Γ → kˣ) (F : Subgroup Γ → (Γ → kˣ) → B.Pt → k) : Prop where
  galois : Galois N L
  reach : Reach L N
  isForm : ∀ M η, N ≤ M → Reach L M → CharOf N M η → B.IsForm M (χ * η) (F M η)
  artin : ∀ M M' η, N ≤ M' → Reach L M → CharOf N M η → ∀ (ι : Type) [Fintype ι] (θ : ι → Γ → kˣ), Lists M' M θ →
    ∃ c, ∀ x, Inv M x → F M' η x = c * ∏ i, F M (η * θ i) x
  conj : ∀ M η, N ≤ M → Reach L M → CharOf N M η → ∀ g ∈ L, (∀ m ∈ M, g * m * g⁻¹ ∈ M ∧ η (g * m * g⁻¹) = η m) →
    ∀ x, Inv M x → F M η (tr g x) = F M η x
  ne_zero : ∀ M η, N ≤ M → Reach L M → CharOf N M η → ∃ x, Inv L x ∧ F M η x ≠ 0

structure Deform (ψ : Γ → kˣ) where
  loc : B.X → B.V →ₗ[k] B.V
  inv : Inv L loc
  u : B.X → k
  u_ne : ∀ r, u r ≠ 0
  u_eig : Eig L ψ u
  mem : ∀ e ∈ B.cols, (fun r => u r • loc r (e r)) ∈ B.cols

variable {B L} in
def Deform.pt {ψ : Γ → kˣ} (Φ : B.Deform L ψ) (x : B.Pt) : B.Pt := fun r => Φ.loc r (x r)

end PreBlocks

variable (k Γ) in
structure Blocks extends PreBlocks k Γ where
  full : ∀ (L : Subgroup Γ) χ, L.FiniteIndex → IsChar L χ → ∀ r v, ∃ e, toPreBlocks.IsCol L χ (slot r) e ∧ v - e r ∈ toPreBlocks.null L χ r
  bound : ∀ L : Subgroup Γ, L.FiniteIndex → ∃ n : ℕ, ∀ χ, IsChar L χ → ∀ s, Module.rank k (Submodule.span k {e | toPreBlocks.IsCol L χ s e}) ≤ n

end ArtinSoluble.L.Purity₂
