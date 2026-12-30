import Mathlib.Topology.Defs.Filter
import Mathlib.Topology.Separation.Hausdorff
import Mathlib.Order.Filter.AtTopBot.Defs

open Filter Topology

noncomputable section
namespace GeneralLinearForms.RamanujanBridge

class Ops (T : Type) extends Add T, Mul T, Neg T, Zero T, One T

section
variable {T : Type} [Ops T] {n : Nat}
def nat : Nat → T := Nat.rec 0 fun _ x => x + 1
def int : Int → T := Int.rec nat fun m => -(nat m + 1)
def pow (x : T) : Nat → T := Nat.rec 1 fun _ y => y * x
def sum : List T → T := List.rec 0 fun x _ y => x + y
def esym : List T → Nat → T := List.rec (Nat.rec 1 fun _ _ => 0) fun x _ f => Nat.rec 1 fun j _ => f (j + 1) + x * f j
def comb {d : Nat} (b : Fin d → T) (m : Fin d → Int) : T := sum (List.ofFn fun i => int (m i) * b i)
def Box {d : Nat} (b : Fin d → T) (N : Nat) (x : T) : Prop := ∃ (M : Nat) (m : Fin d → Int), (∀ i, N * (m i).natAbs ≤ M + 1) ∧ nat (M + 1) * x = comb b m
abbrev Mat (n : Nat) (T : Type) : Type := Fin n → Fin n → T
def mul (g h : Mat n T) : Mat n T := fun a c => sum (List.ofFn fun b => g a b * h b c)
def diagonalMatrix (t : Fin n → T) : Mat n T := fun a b => if a = b then t a else 0
def Inv (g : Mat n T) : Prop := ∃ h, mul g h = diagonalMatrix fun _ => 1
def Uni (k : Nat) (u : Mat n T) : Prop := ∀ a b, a.val < k ∧ k ≤ b.val ∨ u a b = diagonalMatrix (fun _ => 1) a b
variable (T) in
structure IsRing : Prop where
  add_assoc : ∀ a b c : T, a + b + c = a + (b + c)
  zero_add : ∀ a : T, 0 + a = a
  neg_add : ∀ a : T, -a + a = 0
  mul_assoc : ∀ a b c : T, a * b * c = a * (b * c)
  mul_comm : ∀ a b : T, a * b = b * a
  one_mul : ∀ a : T, 1 * a = a
  distrib : ∀ a b c : T, a * (b + c) = a * b + a * c
  unit : ∀ m, ∃ y : T, nat (m + 1) * y = 1
variable [TopologicalSpace T]
variable (T) in
structure IsTop : Prop extends IsRing T where
  add : Continuous fun p : T × T => p.1 + p.2
  mul : Continuous fun p : T × T => p.1 * p.2
  t2 : T2Space T
  lc : WeaklyLocallyCompactSpace T
def Small (x : T) : Prop := Tendsto (pow x) atTop (𝓝 0)
structure IsComplex (b : Fin 2 → T) : Prop extends IsTop T where
  one : b 0 = 1
  sq : b 1 * b 1 = -1
  ne : (1 : T) ≠ 0
  dense : Dense {x | Box b 0 x}
  nhds : ∀ S : Set T, (∃ U ∈ 𝓝 (0 : T), ∀ x ∈ U, Box b 0 x → x ∈ S) ↔ ∃ N, ∀ x, Box b N x → x ∈ S
structure IsAdeles {E : Type} [Ops E] {d : Nat} (b : Fin d → E) (ι : E → T) (ε : T) : Prop extends IsTop T where
  ring : IsRing E
  ne : (1 : E) ≠ 0
  inv : ∀ x : E, x ≠ 0 → ∃ y, x * y = 1
  span : ∀ x, Box b 0 x
  map_one : ι 1 = 1
  map_add : ∀ x y, ι (x + y) = ι x + ι y
  map_mul : ∀ x y, ι (x * y) = ι x * ι y
  idem : ε * ε = ε
  dense : DenseRange fun p : E × E => ε * ι p.1 + (1 + -ε) * ι p.2
  nhds : ∀ S : Set (E × E), (∃ U ∈ 𝓝 (0 : T), ∀ p : E × E, ε * ι p.1 + (1 + -ε) * ι p.2 ∈ U → p ∈ S) ↔
    ∃ N, ∀ x m, Box b N x → (x, nat (N + 1) * comb b m) ∈ S
variable (e : T)
def InFactorPrimeIdeal (x : T) : Prop := e * x = x ∧ Small x
def In (x : T) : Prop := e * x = x ∧ ∀ y, InFactorPrimeIdeal e y → InFactorPrimeIdeal e (x * y)
def Unif (ϖ : T) : Prop := InFactorPrimeIdeal e ϖ ∧ ∀ y, InFactorPrimeIdeal e y → ∃ z, In e z ∧ y = ϖ * z
def SubOneIntegralInFactor (k : Mat n T) : Prop := ∀ a b, In e (k a b + -diagonalMatrix (fun _ => 1) a b)
def Max (k : Mat n T) : Prop := SubOneIntegralInFactor e k ∧ ∃ h, SubOneIntegralInFactor e h ∧ mul k h = diagonalMatrix fun _ => 1
structure IsPlace (ε : T) (q : Nat) : Prop where
  idem : e * e = e
  ne : e ≠ 0
  fin : ε * e = 0
  min : ∀ f, f * f = f → f * e = 0 ∨ f * e = e
  card : ∃ ρ : Fin q → T, (∀ i, In e (ρ i)) ∧ ∀ x, In e x → ∃ i, InFactorPrimeIdeal e (x + -ρ i) ∧ ∀ j, InFactorPrimeIdeal e (x + -ρ j) → j = i
def Reps {r : Nat} (t : Mat n T) (x : Fin r → Mat n T) : Prop := (∀ i, ∃ k k', Max e k ∧ Max e k' ∧ x i = mul (mul k t) k') ∧
  ∀ k, Max e k → ∃ i, (∃ k', Max e k' ∧ mul k t = mul (x i) k') ∧ ∀ j, (∃ k', Max e k' ∧ mul k t = mul (x j) k') → j = i
variable {C : Type} [Ops C] [TopologicalSpace C]
structure IsCusp {E : Type} [Ops E] (ι : E → T) (φ : Mat n T → C) : Prop where
  ne : ∃ g, Inv g ∧ φ g ≠ 0
  cont : ContinuousOn (fun p : Mat n T × Mat n T => φ p.1) {p | mul p.1 p.2 = diagonalMatrix fun _ => 1}
  bdd : ∃ B, IsCompact B ∧ ∀ g, Inv g → φ g ∈ B
  left : ∀ (γ : Mat n E) g, Inv γ → Inv g → φ (mul (fun a b => ι (γ a b)) g) = φ g
  cusp : ∀ k, 0 < k → k < n → ∀ g, Inv g → ∀ U ∈ 𝓝 (0 : C), ∃ (r : Nat) (c : Fin r → C) (u : Fin r → Mat n T), sum (List.ofFn c) = 1 ∧ (∀ i, Uni k (u i)) ∧
    ∀ y, Uni k y → sum (List.ofFn fun i => c i * φ (mul (mul (u i) y) g)) ∈ U
structure IsSat (s : C) (φ : Mat n T → C) (α : Fin n → C) : Prop where
  unr : ∀ k g, Max e k → Inv g → φ (mul g k) = φ g
  hecke : ∀ ϖ, Unif e ϖ → ∀ j, 1 ≤ j → j ≤ n → ∀ (r : Nat) (x : Fin r → Mat n T), Reps e (diagonalMatrix fun a => if a.val < j then 1 + -e + ϖ else 1) x → ∀ g, Inv g →
    sum (List.ofFn fun i => φ (mul g (x i))) = pow s (j * (n - j)) * esym (List.ofFn α) j * φ g
end

def Claim : Prop := ∀ (n : Nat) (E T C : Type) [Ops E] [Ops T] [Ops C] [TopologicalSpace T] [TopologicalSpace C] (d : Nat) (b : Fin d → E) (ι : E → T) (ε e : T) (q : Nat)
  (c : Fin 2 → C) (s : C) (φ : Mat n T → C) (α : Fin n → C), IsAdeles b ι ε → IsComplex c → IsPlace e ε q → s * s = nat q → s ∈ closure {x | ∃ M m, nat (M + 1) * x = nat m} →
  IsCusp ι φ → IsSat e s φ α → ∀ i, ¬ Small (α i) ∧ ∀ β, α i * β = 1 → ¬ Small β

end GeneralLinearForms.RamanujanBridge
