import Gln.AutomorphicForms.GeneralLinear.BridgeTransfers.Statement

open Filter Topology

noncomputable section
namespace GeneralLinearForms.InfinitesimalCharacterComparison
open GeneralLinearForms.RamanujanBridge GeneralLinearForms.AdelicTransferComparison

variable {E T C : Type} [Ops E] [Ops T] [Ops C] {n : Nat}
def doubleSum₂ (f : Fin n → Fin n → C) : C := sum (List.ofFn fun a => sum (List.ofFn fun b => f a b))
def sgn (σ : Fin n → Fin n) : C := prod fun b : Fin n => prod fun a : Fin n => if a.val < b.val ∧ (σ b).val ≤ (σ a).val then -1 else 1
def Perms {r : Nat} (p : Fin r → Fin n → Fin n) : Prop :=
  (∀ i j, p i = p j → i = j) ∧ ∀ σ : Fin n → Fin n, (∀ a b, σ a = σ b → a = b) ↔ ∃ i, p i = σ
def word {X : Type} (D : Fin n → Fin n → (X → C) → X → C) (s : Fin n → C) (σ : Fin n → Fin n) (φ : X → C) : X → C :=
  List.rec φ (fun b _ f x => D (σ b) b f x + if σ b = b then s b * f x else 0) (List.ofFn fun b : Fin n => b)
variable [TopologicalSpace C]
def IsReal (x : C) : Prop := Nonneg x ∨ Nonneg (-x)
def HasDer (i : C) (κ : C → T) (ψ : Mat n T → C) (g : Mat n T) (d d' : Mat n C) : Prop :=
  ∃ W ∈ 𝓝 (0 : C), ∀ U ∈ 𝓝 (0 : C), ∃ V ∈ 𝓝 (0 : C), ∀ t ∈ V, IsReal t → ∀ y z : Mat n C, (∀ a b, y a b ∈ W ∧ z a b ∈ W ∧ IsReal (y a b) ∧ IsReal (z a b)) →
    ∃ u ∈ U, ψ (mul g fun a b => diagonalMatrix (fun _ => 1) a b + κ (t * y a b + t * z a b * i)) = ψ g + t * (doubleSum₂ (fun a b => y a b * d a b + z a b * d' a b) + u)
def InfAt (i h : C) (κ : C → T) (φ : Mat n T → C) (l : Fin n → C) : Prop :=
  ∃ (S : (Mat n T → C) → Prop) (D D' : Fin n → Fin n → (Mat n T → C) → Mat n T → C), S φ ∧
    (∀ ψ, S ψ → (∀ g, RamanujanBridge.Inv g → HasDer i κ ψ g (fun a b => D a b ψ g) fun a b => D' a b ψ g) ∧
      ∀ a b (x y z : C), S fun g => x * D a b ψ g + y * D' a b ψ g + z * ψ g) ∧
    ∀ (r : Nat) (p : Fin r → Fin n → Fin n) (η u : C) g, Perms p → η + η = 1 → RamanujanBridge.Inv g →
      sum (List.ofFn fun k => sgn (p k) * word (fun a b f x => h * (D a b f x + -(i * D' a b f x))) (fun b => u + η * (nat n + -1) + -nat b.val) (p k) φ g) =
        (prod fun j => u + l j) * φ g
variable [TopologicalSpace T]
structure IsInfinite (ι : E → T) (ε : T) (i : C) (τ : E → C) (h : C) (κ : C → T) : Prop where
  cont : Continuous κ
  add : ∀ x y, κ (x + y) = κ x + κ y
  mul : ∀ x y, IsReal x → κ (x * y) = κ x * κ y
  ne : κ 1 ≠ 0
  inf : ε * κ 1 = κ 1
  map : ∀ x, κ (τ x) = κ 1 * ι x
  kind : (h = 1 ∧ κ i = 0 ∧ ∀ x, IsReal (τ x)) ∨ (h + h = 1 ∧ κ i * κ i = -κ 1)
def Inf (ι : E → T) (ε : T) (i : C) (τ : E → C) (φ : Mat n T → C) (l : Fin n → C) : Prop := ∀ h κ, IsInfinite ι ε i τ h κ → InfAt i h κ φ l
def Unramified {ι : E → T} (ε : T) (f : Form C ι) : Prop := ∃ (m : Nat) (s : Fin m → T), ∀ e q, IsPlace e ε q → (∀ k, e ≠ s k) → ∃ α, f.Sat e q α
def Algebraic {ι : E → T} (ε : T) (i : C) (f : Form C ι) (x : C) : Prop :=
  ∀ τ : E → C, IsHom τ → ∃ l, Inf ι ε i τ f.φ l ∧ ∀ j, ∃ a : Int, l j + x = int a

end GeneralLinearForms.InfinitesimalCharacterComparison
