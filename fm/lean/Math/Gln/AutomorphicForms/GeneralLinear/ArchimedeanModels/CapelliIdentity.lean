import Mathlib

open Equiv

namespace GeneralLinearForms.ArchimedeanModels
variable {R : Type} [Ring R] {n : ℕ}

def columnDeterminant (A : Fin n → Fin n → R) : R := ∑ σ : Perm (Fin n), (σ.sign : ℤ) • ((List.finRange n).map fun b => A (σ b) b).prod
def rdt (A : Fin n → Fin n → R) : R := ∑ σ : Perm (Fin n), (σ.sign : ℤ) • ((List.finRange n).map fun a => A a (σ a)).prod
def Wey (x d : Fin n → Fin n → R) : Prop := (∀ i j k l, x i j * x k l = x k l * x i j) ∧ (∀ i j k l, d i j * d k l = d k l * d i j) ∧
  ∀ i j k l, d i j * x k l - x k l * d i j = if i = k ∧ j = l then 1 else 0
def PolarisationOperator (x d : Fin n → Fin n → R) (a b : Fin n) : R := ∑ k, x k a * d k b
def nrm (d : Fin n → Fin n → R) (X : Fin n → Fin n → R) : List (Fin n) → R → R
  | [], D => D
  | b :: l, D => ∑ k, X b k * nrm d X l (d k b * D)

def NormalOrderedProductCommutation : Prop := ∀ (R : Type) [Ring R] (n : ℕ) (d X : Fin n → Fin n → R) (y : Fin n → R) (s : Fin n → Fin n) (c : Fin n), (∀ i j k l, d i j * d k l = d k l * d i j) →
  (∀ b k k', y k * X b k' = X b k' * y k) → (∀ i j b k, d i j * X b k - X b k * d i j = if i = k ∧ s b = j then 1 else 0) → ∀ (l : List (Fin n)) (D : R), l.Nodup →
  ∑ k, y k * (d k c * nrm d X l D) = ∑ k, y k * nrm d X l (d k c * D) + (l.map fun b => if s b = c then nrm d (Function.update X b y) l D else 0).sum
def CapelliOneColumnStep : Prop := ∀ (R : Type) [Ring R] (n : ℕ) (x d : Fin n → Fin n → R), Wey x d → ∀ (l : List (Fin n)) (c : Fin n) (P : Perm (Fin n) → R), (c :: l).Nodup → (∀ σ, ∀ b ∈ l, P (σ * swap c b) = P σ) →
  ∑ σ : Perm (Fin n), (σ.sign : ℤ) • (P σ * ((PolarisationOperator x d (σ c) c + if σ c = c then (l.length : R) else 0) * nrm d (fun b k => x k (σ b)) l 1)) =
  ∑ σ : Perm (Fin n), (σ.sign : ℤ) • (P σ * nrm d (fun b k => x k (σ b)) (c :: l) 1)
def ColumnDeterminantNormalOrdering : Prop := ∀ (R : Type) [Ring R] (n : ℕ) (x d : Fin n → Fin n → R), Wey x d →
  columnDeterminant (fun a b => PolarisationOperator x d a b + if a = b then ((n - 1 - b.val : ℕ) : R) else 0) = ∑ σ : Perm (Fin n), (σ.sign : ℤ) • nrm d (fun b k => x k (σ b)) (List.finRange n) 1
def NormalOrderedSumEqDetMulDet : Prop := ∀ (R : Type) [Ring R] (n : ℕ) (x d : Fin n → Fin n → R), Wey x d →
  ∑ σ : Perm (Fin n), (σ.sign : ℤ) • nrm d (fun b k => x k (σ b)) (List.finRange n) 1 = columnDeterminant x * columnDeterminant d
def CapelliIdentityColumns : Prop := ∀ (R : Type) [Ring R] (n : ℕ) (x d : Fin n → Fin n → R), Wey x d →
  columnDeterminant (fun a b => PolarisationOperator x d a b + if a = b then ((n - 1 - b.val : ℕ) : R) else 0) = columnDeterminant x * columnDeterminant d
def CapelliIdentityRows : Prop := ∀ (R : Type) [Ring R] (n : ℕ) (x d : Fin n → Fin n → R), Wey x d →
  rdt (fun a b => PolarisationOperator x d a b + if a = b then (a.val : R) else 0) = columnDeterminant x * columnDeterminant d
def WeylRelationsUnderConjugation : Prop := ∀ (R : Type) [Ring R] (n : ℕ) (x d : Fin n → Fin n → R) (m : Rˣ), Wey x d → (∀ i j, (m : R) * x i j = x i j * m) →
  Wey x (fun i j => (↑m⁻¹ : R) * d i j * m) ∧ ∀ a b, PolarisationOperator x (fun i j => (↑m⁻¹ : R) * d i j * m) a b = ↑m⁻¹ * PolarisationOperator x d a b * m
def St_row : Prop := ∀ (R : Type) [Ring R] (n : ℕ) (A : Fin (n + 1) → Fin (n + 1) → R),
  rdt A = ∑ b : Fin (n + 1), A 0 b * (((-1 : ℤ) ^ b.val) • rdt fun a c : Fin n => A a.succ (b.succAbove c))
def St_pol : Prop := ∀ (R : Type) [Ring R] (n : ℕ) (A : Fin n → Fin n → R), ∃ C : ℕ → R, C n = 1 ∧ ∀ T : R, (∀ a b, T * A a b = A a b * T) →
  rdt (fun a b => A a b + if a = b then T else 0) = ∑ j ∈ Finset.range (n + 1), T ^ j * C j

end GeneralLinearForms.ArchimedeanModels
