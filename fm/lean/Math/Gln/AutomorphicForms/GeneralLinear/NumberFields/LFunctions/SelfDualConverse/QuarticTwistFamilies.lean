import Gln.AutomorphicForms.GeneralLinear.BridgeTransfers.Statement
import Mathlib.Data.Fin.SuccPred

open Filter Topology

noncomputable section
namespace GeneralLinearForms.QuarticTwistFamilies
open GeneralLinearForms.RamanujanBridge GeneralLinearForms.AdelicTransferComparison

class Fn (C : Type) where
  i : C
  (inv exp log re im nrm : C → C)
open Fn
structure FiniteList (C : Type) where
  n : Nat
  z : Fin n → C
def Inj {X Y : Type} (f : X → Y) : Prop := ∀ x y, f x = f y → x = y
def ForAllButFinitelyMany {P : Type} (p : P → Prop) : Prop := ∃ (l : Nat) (s : Fin l → P), ∀ v, (∀ i, v ≠ s i) → p v
def Prime (p : Nat) : Prop := 2 ≤ p ∧ ∀ a b, a * b = p → a = 1 ∨ b = 1
def Cong (p : Nat) (x y : Nat → Nat) : Prop := ∀ n, ∃ s t, x n + Nat.pow p n * s = y n + Nat.pow p n * t
def Appr (p : Nat) : Type := {x : Nat → Nat // Cong p (fun n => x (n + 1)) x}

section
variable {C E Ω : Type} [Ops C] [Ops E] [Ops Ω]
def FiniteList.map (f : C → C) (a : FiniteList C) : FiniteList C := ⟨a.n, fun i => f (a.z i)⟩
def FiniteList.loc (a : FiniteList C) (X : C) : C := prod fun i => 1 + -(a.z i * X)
def FiniteList.ch (a : FiniteList C) (X : C) : C := prod fun i => X + -a.z i
def mon {n : Nat} (a : Fin n → C) (x : C) : C := pow x n + sum (List.ofFn fun i => a i * pow x i.val)
def IsIntegralOverImage {R : Type} (f : R → C) (x : C) : Prop := ∃ (n : Nat) (a : Fin n → R), mon (fun i => f (a i)) x = 0
def det : ∀ n, Mat n C → C := Nat.rec (fun _ => 1) fun n d g =>
  sum (List.ofFn fun j : Fin (n + 1) => pow (-1) j.val * g ⟨0, Nat.succ_pos n⟩ j * d fun a b => g a.succ (j.succAbove b))
structure IsAdic (p : Nat) (j : Appr p → C) : Prop where
  one : ∀ z, Cong p z.1 (fun _ => 1) → j z = 1
  add : ∀ x y z, Cong p z.1 (fun n => x.1 n + y.1 n) → j z = j x + j y
  mul : ∀ x y z, Cong p z.1 (fun n => x.1 n * y.1 n) → j z = j x * j y
  alg : ∀ x, ∃ M, IsIntegralOverImage j (nat (M + 1) * x)
def IsVal (p : Nat) (O : C → Prop) : Prop := ∃ j, IsAdic p j ∧ ∀ x, O x ↔ IsIntegralOverImage j x
structure IsClosure (κ : E → Ω) : Prop extends IsRing Ω, IsHom κ where
  ne : (1 : Ω) ≠ 0
  inv : ∀ x : Ω, x ≠ 0 → ∃ y, x * y = 1
  alg : ∀ x, IsIntegralOverImage κ x
  root : ∀ (n : Nat) (a : Fin (n + 1) → Ω), ∃ x, mon a x = 0
variable (κ : E → Ω)
def Aut (σ : Ω → Ω) : Prop := IsHom σ ∧ ∀ x, σ (κ x) = κ x
structure Over (m : E → Prop) (J : Ω → Prop) : Prop where
  sub : ∀ x, J x → IsIntegralOverImage int x
  zero : J 0
  add : ∀ x y, J x → J y → J (x + y)
  mul : ∀ x y, IsIntegralOverImage int x → J y → J (x * y)
  one : ¬ J 1
  prime : ∀ x y, IsIntegralOverImage int x → IsIntegralOverImage int y → J (x * y) → J x ∨ J y
  over : ∀ x, IsIntegralOverImage int x → (J (κ x) ↔ m x)
def Power (m : E → Prop) (a : Nat) (σ : Ω → Ω) : Prop := ∃ J, Over κ m J ∧ ∀ x, IsIntegralOverImage int x → J (σ x + -pow x a)
def Gal {P : Type} (m : P → E → Prop) (q : P → Nat) (n : Nat) (β : P → FiniteList C) (O : C → Prop) : Prop := ∃ r : (Ω → Ω) → Mat n C,
  r (fun x => x) = diagonalMatrix (fun _ => 1) ∧ (∀ σ τ, Aut κ σ → Aut κ τ → r (fun x => σ (τ x)) = mul (r σ) (r τ)) ∧
  (∀ N, ∃ (l : Nat) (x : Fin l → Ω), ∀ σ, Aut κ σ → (∀ i, σ (x i) = x i) → ∀ a b, ∃ y, O y ∧ r σ a b = diagonalMatrix (fun _ => 1) a b + pow (nat 2) N * y) ∧
  ForAllButFinitelyMany fun v => ∀ σ, Aut κ σ → (Power κ (m v) 1 σ → r σ = diagonalMatrix fun _ => 1) ∧
    ∀ τ, Aut κ τ → (∀ x, τ (σ x) = x) → Power κ (m v) (q v) σ → ∀ X, det n (fun a b => diagonalMatrix (fun _ => X) a b + -r τ a b) = (β v).ch X
end

variable {C : Type} [Ops C] [TopologicalSpace C] [Fn C]
def le (x y : C) : Prop := Nonneg (y + -x)
def lt (x y : C) : Prop := Pos (y + -x)
def cj (x : C) : C := re x + -(i * im x)
def pw (t s : C) : C := exp (log t * s)
def Der (f : C → C) (d s : C) : Prop := Tendsto (fun h => inv h * (f (s + h) + -f s)) (𝓝[{h | h ≠ 0}] 0) (𝓝 d)
def Entire (f : C → C) : Prop := ∀ s, ∃ d, Der f d s
structure IsFn (c : Fin 2 → C) : Prop extends IsComplex c where
  i : i = c 1
  inv : inv (0 : C) = 0 ∧ ∀ x : C, x ≠ 0 → x * inv x = 1
  re : ∀ x : C, Nonneg (re x * re x) ∧ Nonneg (im x * im x) ∧ x = re x + Fn.i * im x
  nrm : ∀ x : C, Nonneg (nrm x) ∧ nrm x * nrm x = x * cj x
  exp : exp (0 : C) = 1 ∧ ∀ s : C, Der exp (exp s) s
  log : ∀ t : C, Pos t → im (log t) = 0 ∧ Fn.exp (log t) = t
def Factor (a : C → C) : Prop := Entire a ∧ ∃ T, im T = 0 ∧ ∀ s, lt T (nrm (im s)) → a s ≠ 0

variable {P : Type} (q : P → Nat) (V : P → Prop)
def Eul (F : P → C → C) (s x : C) : Prop := ∀ U ∈ 𝓝 x, ∃ (l : Nat) (u : Fin l → P), ∀ (r : Nat) (w : Fin r → P), Inj w → (∀ i, ¬ V (w i)) →
  (∀ j, V (u j) ∨ ∃ i, w i = u j) → (prod fun i => inv (F (w i) (pw (nat (q (w i))) (-s)))) ∈ U
def Eqn (F F' : P → C → C) (a b : C → C) (c N : C) : Prop := c ≠ 0 ∧ ∃ L L' : C → C, Entire L ∧ Entire L' ∧
  (∀ s, lt (nat 2) (re s) → Eul q V F s (L s) ∧ Eul q V F' s (L' s)) ∧ ∀ s, L (1 + -s) * b s = c * pw N s * a s * L' s
def Nice (F F' : P → C → C) (h : C → C) : Prop := ∃ Λ : C → C, Entire Λ ∧
  (∀ a, im a = 0 → ∃ K, im K = 0 ∧ ∃ n, ∀ s, le (nrm (re s)) a → le (nrm (Λ s)) (K * pow (1 + nrm (im s)) n)) ∧
  ∀ s, le (nat 3) (re s) → ∃ y, Eul q V F s (Λ s) ∧ Eul q V F' s y ∧ Λ (1 + -s) = h s * y
def phases {d : Nat} (t : Fin d → C) (q : Nat) (f : C → C) : C := prod fun j => f (pw (nat q) (t j * i)) * f (pw (nat q) (-(t j * i)))

variable {E T Ω : Type} [Ops E] [Ops T] [Ops Ω] [TopologicalSpace T] (κ : E → Ω)
structure Arith (m : P → E → Prop) (n : Nat) (β : P → FiniteList C) : Prop where
  iso : ∀ p, Prime p → ∃ O : C → Prop, IsVal p O
  rat : ∃ (r : Nat) (b : Fin r → C), (∀ i, IsIntegralOverImage int (b i)) ∧ ForAllButFinitelyMany fun v => (β v).n = n ∧ ∀ j, Box b 0 (esym (List.ofFn (β v).z) j)
  denom : ∃ B, ForAllButFinitelyMany fun v => ∀ p O, Prime p → IsVal p O → ∀ i, O (pow (nat (q v)) B * (β v).z i)
  size : ∀ σ : C → C, IsHom σ → (∀ y, ∃ x, σ x = y) → ∃ B, ForAllButFinitelyMany fun v => ∀ i, le (nrm (σ ((β v).z i))) (pow (nat (q v)) B)
  gal : ∀ O, IsVal 2 O → Gal κ m q n β O

variable (C) in
structure Family (ι : E → T) (pl : P → T) (d : Nat) : Type 1 where
  J : Type
  (A A' : J → P → FiniteList C)
  (N ε : J → C)
  pos : ∀ τ, Pos (N τ)
  small : ∀ τ v, (∀ i, lt (pow (nrm ((A τ v).z i)) 2) (nat (q v))) ∧ ∀ i, lt (pow (nrm ((A' τ v).z i)) 2) (nat (q v))
  form : ∀ τ, ∃ (f : Form C ι) (c : P → P), Inj c ∧ (∀ w, ∃ v, c v = w) ∧ (∀ v, q (c v) = q v) ∧ ForAllButFinitelyMany fun v =>
    (∃ α, f.Sat (pl v) (q v) α ∧ (A τ v).ch = FiniteList.ch ⟨_, α⟩) ∧ (A' τ v).ch = ((A τ v).map cj).ch ∧ (A' τ v).ch = (A τ (c v)).ch
  arith : ∀ τ, ∃ n m, Arith q κ (fun v x => Small (pl v * ι x)) n fun v => (A τ v).map fun z => pow (nat (q v)) m * z
  fe : ∃ a b, Factor a ∧ Factor b ∧ ∀ τ, Eqn q V (fun v => (A τ v).loc) (fun v => (A' τ v).loc) a b (ε τ) (N τ)
  twist : ∀ (e : Form C ι) (x : P → C), e.n = 1 → (∀ v, ¬ V v → e.Sat (pl v) (q v) fun _ => x v) → ∃ a b, Factor a ∧ Factor b ∧
    ∀ τ, ∃ c, Eqn q V (fun v X => (A τ v).loc (x v * X)) (fun v X => (A' τ v).loc (inv (x v) * X)) a b c (N τ)
  converse : ∀ (t : P → Fin d → C) (g : C → C), (∀ v j, im (t v j) = 0) →
    (∀ τ, Nice q V (fun v X => phases (t v) (q v) fun z => (A τ v).loc (z * X)) (fun v X => phases (t v) (q v) fun z => (A' τ v).loc (z * X))
      fun s => g s * pow (ε τ * pw (N τ) s) (2 * d)) →
    ∃ Y : IsobaricSum₄ C ι, ForAllButFinitelyMany fun v => Y.Sat (pl v) (q v) fun X => phases (t v) (q v) fun z => X + -z

def Claim : Prop := ∃ (C : Type) (_ : Ops C) (_ : TopologicalSpace C) (_ : Fn C) (c : Fin 2 → C), IsFn c ∧
  ∀ (d l : Nat) (S : Fin (l + 1) → Nat), 1 ≤ d → (∀ i, Prime (S i)) →
  ∃ (E T Ω P : Type) (_ : Ops E) (_ : Ops T) (_ : Ops Ω) (_ : TopologicalSpace T) (b : Fin 4 → E) (ι : E → T) (ε : T) (κ : E → Ω) (pl : P → T) (q : P → Nat),
    IsAdeles b ι ε ∧ Inj (comb b) ∧ IsClosure κ ∧ Inj pl ∧ (∀ e n, IsPlace e ε n ↔ ∃ v, e = pl v ∧ n = q v) ∧
    (∀ i, ∃ w : Fin 4 → P, Inj w ∧ ∀ j, Small (pl (w j) * ι (nat (S i)))) ∧ Nonempty (Family C q (fun v => ∃ i, Small (pl v * ι (nat (S i)))) κ ι pl d)

end GeneralLinearForms.QuarticTwistFamilies
