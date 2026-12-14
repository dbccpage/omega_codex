import Game.Core
import Mathlib.Tactic.Cases
import Mathlib.Tactic.Use

/-!
# Matrix product states: definitions built on the rules of `Game/Core.lean`

Nothing here is assumed. Word products, powers, finite sums and sums over configurations
are defined by recursion, and their rules are proved from the rules of `QI.Model`.
No finite-set library is used: a sum over `Fin d` is a recursion on `d`, and a sum over
the configurations of `n` sites is a recursion on `n`.
-/

namespace QI

-- as in `Game/Core.lean`: nothing built on the postulated model can be run as a program
noncomputable section

/-! ## One-line induction for the game -/

/-- `induction n with n ih` (on a number) or `induction w with s w ih` (on a list): the
form of the Natural Number Game, which fits the game's one-line input. -/
syntax (name := gameInduction) "induction " term " with" (ppSpace colGt Lean.binderIdent)+ : tactic

macro_rules
  | `(tactic| induction $t:term with $ids*) => `(tactic| induction' $t:term with $ids*)

/-- `cases h with h1 h2` splits an assumption `h : P ∧ Q` into `h1 : P` and `h2 : Q`:
the form of the Natural Number Game, which fits the game's one-line input. -/
syntax (name := gameCases) "cases " term " with" (ppSpace colGt Lean.binderIdent)+ : tactic

macro_rules
  | `(tactic| cases $t:term with $ids*) => `(tactic| cases' $t:term with $ids*)

/-! ## Inverses -/

/-- An inverse of `A`: an operator `inv` together with the proofs that it is a left and a
right inverse. -/
structure Inverse {R : Type} [Ring R] (A : R) where
  /-- the inverse operator -/
  inv : R
  /-- it is a left inverse -/
  left : inv * A = 1
  /-- it is a right inverse -/
  right : A * inv = 1

/-! ## Powers of a matrix -/

/-- `A ^ n` by recursion: `A ^ 0 = 1` and `A ^ (n + 1) = A * A ^ n`. -/
def mpow {k : Nat} (A : Mat k) : Nat → Mat k
  | 0 => 1
  | n + 1 => A * mpow A n

instance {k : Nat} : Pow (Mat k) Nat := ⟨mpow⟩

theorem pow_zero {k : Nat} (A : Mat k) : A ^ 0 = 1 := rfl
theorem pow_succ' {k : Nat} (A : Mat k) (n : Nat) : A ^ (n + 1) = A * A ^ n := rfl

/-- A fact about adding natural numbers, used to bring an exponent `(m + 1) + n` into the
form `(m + n) + 1`. -/
theorem succ_add (m n : Nat) : m + 1 + n = m + n + 1 := Nat.add_right_comm m 1 n

/-! ## Finite sums -/

/-- The sum of `f s` over the `d` values of `s`. -/
def finSum {V : Type} [AddGroup V] : {d : Nat} → (Fin d → V) → V
  | 0, _ => 0
  | _ + 1, f => f 0 + finSum fun i => f i.succ

/-- `∑ s, f s` is the sum of `f s` over all values of the index `s`. -/
scoped syntax:67 "∑ " ident ", " term:67 : term

macro_rules
  | `(∑ $x:ident, $b) => `(finSum fun $x => $b)

/-- Display `finSum fun s => b` as `∑ s, b`. -/
@[app_unexpander finSum] def unexpandFinSum : Lean.PrettyPrinter.Unexpander
  | `($_ fun $x:ident => $b) => `(∑ $x:ident, $b)
  | _ => throw ()

section sums
variable {V : Type} [AddGroup V] {d k : Nat}

/-- Two sums are equal when their terms are. -/
theorem finSum_congr {f g : Fin d → V} (h : ∀ s, f s = g s) : finSum f = finSum g := by
  have hfg : f = g := funext h
  rw [hfg]

theorem trace_finSum (f : Fin d → Mat k) : trace (∑ s, f s) = ∑ s, trace (f s) := by
  induction d with
  | zero => exact trace_zero
  | succ d ih =>
    show trace (f 0 + finSum fun i => f i.succ) = trace (f 0) + finSum fun i => trace (f i.succ)
    rw [trace_add, ih]

theorem finSum_mul (f : Fin d → Mat k) (B : Mat k) : (∑ s, f s) * B = ∑ s, f s * B := by
  induction d with
  | zero => exact zero_mul B
  | succ d ih =>
    show (f 0 + finSum fun i => f i.succ) * B = f 0 * B + finSum fun i => f i.succ * B
    rw [add_mul, ih]

theorem mul_finSum (B : Mat k) (f : Fin d → Mat k) : B * (∑ s, f s) = ∑ s, B * f s := by
  induction d with
  | zero => exact mul_zero B
  | succ d ih =>
    show B * (f 0 + finSum fun i => f i.succ) = B * f 0 + finSum fun i => B * f i.succ
    rw [mul_add, ih]

/-! ## Sums over configurations -/

/-- The sum of `f w` over all words `w` of length `n` in the letters `Fin d`: over all
configurations of a chain of `n` sites. -/
def wsum : (n : Nat) → (List (Fin d) → V) → V
  | 0, f => f []
  | n + 1, f => finSum fun s => wsum n fun w => f (s :: w)

/-- The only configuration of an empty chain is the empty word. -/
theorem wsum_zero (f : List (Fin d) → V) : wsum 0 f = f [] := rfl

/-- A chain of `n + 1` sites: sum over the first site, then over the remaining `n`. -/
theorem wsum_succ (n : Nat) (f : List (Fin d) → V) :
    wsum (n + 1) f = ∑ s, wsum n fun w => f (s :: w) := rfl

/-- Two sums over configurations are equal when their terms are. -/
theorem wsum_congr {n : Nat} {f g : List (Fin d) → V} (h : ∀ w, f w = g w) :
    wsum n f = wsum n g := by
  have hfg : f = g := funext h
  rw [hfg]

theorem trace_wsum (n : Nat) (f : List (Fin d) → Mat k) :
    trace (wsum n f) = wsum n fun w => trace (f w) := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    show trace (finSum fun s => wsum n fun w => f (s :: w)) =
      finSum fun s => wsum n fun w => trace (f (s :: w))
    rw [trace_finSum]
    exact finSum_congr fun s => ih _

theorem mul_wsum (n : Nat) (B : Mat k) (f : List (Fin d) → Mat k) :
    B * wsum n f = wsum n fun w => B * f w := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    show B * (finSum fun s => wsum n fun w => f (s :: w)) =
      finSum fun s => wsum n fun w => B * f (s :: w)
    rw [mul_finSum]
    exact finSum_congr fun s => ih _

/-- If a quantity on a chain factorises as (first site) times (rest of the chain), its sum
over the configurations of `n + 1` sites is the sum over one site times the sum over `n`. -/
theorem wsum_succ_mul {f : List (Fin d) → Mat k} {g : Fin d → Mat k}
    (h : ∀ s w, f (s :: w) = g s * f w) (n : Nat) :
    wsum (n + 1) f = (∑ s, g s) * wsum n f := by
  show (finSum fun s => wsum n fun w => f (s :: w)) = _
  rw [finSum_mul]
  refine finSum_congr fun s => ?_
  rw [mul_wsum]
  exact wsum_congr fun w => h s w

end sums

/-! ## Matrix product states -/

section mps
variable {d D : Nat}

/-- The product of the matrices of `A` along a word: `wprod A [s₁, …, sₙ] = A s₁ * ⋯ * A sₙ`. -/
def wprod (A : Fin d → Mat D) : List (Fin d) → Mat D
  | [] => 1
  | s :: w => A s * wprod A w

theorem wprod_nil (A : Fin d → Mat D) : wprod A [] = 1 := rfl
theorem wprod_cons (A : Fin d → Mat D) (s : Fin d) (w : List (Fin d)) :
    wprod A (s :: w) = A s * wprod A w := rfl

/-- The amplitude of the configuration `w` in the matrix product state of `A` on a ring. -/
def amp (A : Fin d → Mat D) (w : List (Fin d)) : ℂ := trace (wprod A w)

theorem amp_def (A : Fin d → Mat D) (w : List (Fin d)) : amp A w = trace (wprod A w) := rfl

/-- The weight `|ψ(w)|²` of a configuration: the amplitude times its complex conjugate. -/
def prob (A : Fin d → Mat D) (w : List (Fin d)) : ℂ := amp A w * conj (amp A w)

theorem prob_def (A : Fin d → Mat D) (w : List (Fin d)) :
    prob A w = amp A w * conj (amp A w) := rfl

/-- The double layer: the word product tensored with its complex conjugate. -/
def dbl (A : Fin d → Mat D) (w : List (Fin d)) : Mat (D * D) := wprod A w ⊗ conj (wprod A w)

theorem dbl_def (A : Fin d → Mat D) (w : List (Fin d)) :
    dbl A w = wprod A w ⊗ conj (wprod A w) := rfl

/-- The transfer matrix `E = Σ_s A s ⊗ conj (A s)`. -/
def E (A : Fin d → Mat D) : Mat (D * D) := ∑ s, A s ⊗ conj (A s)

theorem E_def (A : Fin d → Mat D) : E A = ∑ s, A s ⊗ conj (A s) := rfl

end mps

/-! ## Registers of many qubits -/

/-- The dimension of `n + 1` copies of a `k`-dimensional system. It is marked reducible so
that Lean sees `cdim k (n + 1)` and `cdim k n * k` as the same size while rewriting. -/
@[reducible] def cdim (k : Nat) : Nat → Nat
  | 0 => k
  | n + 1 => cdim k n * k

/-- `tpow A n` is the operator `A` on each of `n + 1` sites: `A ⊗ A ⊗ ⋯ ⊗ A`. -/
def tpow {k : Nat} (A : Mat k) : (n : Nat) → Mat (cdim k n)
  | 0 => A
  | n + 1 => tpow A n ⊗ A

/-- `kpow v n` is the product state with `v` on each of `n + 1` sites. -/
def kpow {k : Nat} (v : Vec k) : (n : Nat) → Vec (cdim k n)
  | 0 => v
  | n + 1 => kpow v n ⊗ᵥ v

theorem tpow_zero {k : Nat} (A : Mat k) : tpow A 0 = A := rfl
theorem tpow_succ {k : Nat} (A : Mat k) (n : Nat) : tpow A (n + 1) = tpow A n ⊗ A := rfl
theorem kpow_zero {k : Nat} (v : Vec k) : kpow v 0 = v := rfl
theorem kpow_succ {k : Nat} (v : Vec k) (n : Nat) : kpow v (n + 1) = kpow v n ⊗ᵥ v := rfl

/-- The GHZ state `(|00…0⟩ + |11…1⟩)/√2` of `n + 1` qubits. -/
def ghzState (n : Nat) : Vec (cdim 2 n) := c • (kpow ket0 n + kpow ket1 n)

theorem ghzState_def (n : Nat) : ghzState n = c • (kpow ket0 n + kpow ket1 n) := rfl

/-! ## Operators at a chosen site of a register -/

/-- `site n i A` is the operator `A` at site `i` of a register of `n + 1` sites, numbered
`0, …, n` from the left, and the identity at every other site. For `i > n` there is no such
site, and the value is the identity: a junk value, chosen so that some rules need no
condition. -/
def site {k : Nat} : (n : Nat) → Nat → Mat k → Mat (cdim k n)
  | 0, i, A => if i = 0 then A else 1
  | n + 1, i, A => if i = n + 1 then (1 : Mat (cdim k n)) ⊗ A else site n i A ⊗ 1

section site
variable {k : Nat}

theorem site_mul {n i : Nat} (A B : Mat k) : site n i A * site n i B = site n i (A * B) := by
  induction n with
  | zero =>
    by_cases h : i = 0 <;> simp only [site, h, ↓reduceIte]
    exact one_mul _
  | succ n ih =>
    by_cases h : i = n + 1
    · simp only [site, h, ↓reduceIte]
      rw [kron_mul, one_mul]
    · simp only [site, h, ↓reduceIte]
      rw [kron_mul, ih, one_mul]

theorem site_comm {n i j : Nat} (h : i ≠ j) (A B : Mat k) :
    site n i A * site n j B = site n j B * site n i A := by
  induction n with
  | zero =>
    by_cases hi : i = 0 <;> by_cases hj : j = 0 <;> simp only [site, hi, hj, ↓reduceIte] <;>
      first | omega | (rw [mul_one, one_mul]) | (rw [one_mul, mul_one])
  | succ n ih =>
    by_cases hi : i = n + 1 <;> by_cases hj : j = n + 1 <;> simp only [site, hi, hj, ↓reduceIte] <;>
      first | omega | (rw [kron_mul, kron_mul, ih]) | simp only [kron_mul, one_mul, mul_one]

theorem site_one {n i : Nat} : site n i (1 : Mat k) = 1 := by
  induction n with
  | zero => by_cases h : i = 0 <;> simp only [site, h, ↓reduceIte]
  | succ n ih =>
    by_cases h : i = n + 1 <;> simp only [site, h, ↓reduceIte]
    · exact one_kron_one
    · rw [ih]; exact one_kron_one

theorem site_neg {n i : Nat} (h : i ≤ n) (A : Mat k) : site n i (-A) = -site n i A := by
  induction n with
  | zero =>
    have h0 : i = 0 := by omega
    simp only [site, h0, ↓reduceIte]
  | succ n ih =>
    by_cases hi : i = n + 1 <;> simp only [site, hi, ↓reduceIte]
    · exact kron_neg _ _
    · rw [ih (by omega)]; exact neg_kron _ _

/-- An operator that fixes `v` fixes the product state, at whatever site it acts. -/
theorem site_fix {n i : Nat} {A : Mat k} {v : Vec k} (h : A *ᵥ v = v) :
    site n i A *ᵥ kpow v n = kpow v n := by
  induction n with
  | zero =>
    by_cases hi : i = 0 <;> simp only [site, hi, ↓reduceIte]
    · exact h
    · exact one_mulVec _
  | succ n ih =>
    by_cases hi : i = n + 1 <;> simp only [site, hi, ↓reduceIte]
    · rw [kpow_succ, kron_mulVec, one_mulVec, h]
    · rw [kpow_succ, kron_mulVec, ih, one_mulVec]

/-- An operator that changes the sign of `v` changes the sign of the product state, if it
acts at a site of the register. -/
theorem site_flip {n i : Nat} (hi : i ≤ n) {A : Mat k} {v : Vec k} (h : A *ᵥ v = -v) :
    site n i A *ᵥ kpow v n = -kpow v n := by
  induction n with
  | zero =>
    have h0 : i = 0 := by omega
    simp only [site, h0, ↓reduceIte]
    exact h
  | succ n ih =>
    by_cases hi' : i = n + 1 <;> simp only [site, hi', ↓reduceIte]
    · rw [kpow_succ, kron_mulVec, one_mulVec, h, kprod_neg]
    · rw [kpow_succ, kron_mulVec, ih (by omega), one_mulVec, neg_kprod]

/-- If `A` and `B` anticommute, then `A` on every site anticommutes with `B` at one site. -/
theorem tpow_anti_site {n i : Nat} (hi : i ≤ n) {A B : Mat k} (h : A * B = -(B * A)) :
    tpow A n * site n i B = -(site n i B * tpow A n) := by
  induction n with
  | zero =>
    have h0 : i = 0 := by omega
    simp only [site, h0, ↓reduceIte]
    exact h
  | succ n ih =>
    by_cases hi' : i = n + 1 <;> simp only [site, hi', ↓reduceIte]
    · rw [tpow_succ, kron_mul, kron_mul, mul_one, one_mul, h, kron_neg]
    · rw [tpow_succ, kron_mul, kron_mul, ih (by omega), mul_one, one_mul, neg_kron]

/-- The identity on every site is the identity. -/
theorem tpow_one (n : Nat) : tpow (1 : Mat k) n = 1 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [tpow_succ, ih, one_kron_one]

end site

/-- The GHZ tensor: `ghz 0 = P0` and `ghz 1 = P1`, with bond dimension two. -/
def ghz : Fin 2 → Op := fun s => if s = 0 then P0 else P1

theorem ghz_zero : ghz 0 = P0 := rfl
theorem ghz_one : ghz 1 = P1 := rfl

/-! ## The vector of a matrix product state of qubits -/

/-- A sum over the two values of a qubit index has two terms. -/
theorem sum_two {V : Type} [AddGroup V] (f : Fin 2 → V) : (∑ s, f s) = f 0 + f 1 := by
  show f 0 + (f 1 + 0) = f 0 + f 1
  rw [add_zero]

/-- The basis vector of one qubit with the label `s`: `bket 0 = ket0` and `bket 1 = ket1`. -/
def bket (s : Fin 2) : Vec 2 := if s = 0 then ket0 else ket1

theorem bket_zero : bket 0 = ket0 := rfl
theorem bket_one : bket 1 = ket1 := rfl

/-- The vector of the matrix product state of `A` on `n + 1` qubits with the boundary
matrix `B`: the sum over all configurations `s₀ … sₙ` of
`trace (B * A s₀ * ⋯ * A sₙ) • |s₀ … sₙ⟩`. The ring is `B = 1`. The recursion splits off
the last qubit, as `kpow` does: under the trace, `A sₙ₊₁` moves to the front and joins
the boundary matrix. -/
def mpsVec {D : Nat} (A : Fin 2 → Mat D) : (n : Nat) → Mat D → Vec (cdim 2 n)
  | 0, B => ∑ s, trace (B * A s) • bket s
  | n + 1, B => ∑ s, mpsVec A n (A s * B) ⊗ᵥ bket s

theorem mpsVec_zero {D : Nat} (A : Fin 2 → Mat D) (B : Mat D) :
    mpsVec A 0 B = ∑ s, trace (B * A s) • bket s := rfl
theorem mpsVec_succ {D : Nat} (A : Fin 2 → Mat D) (n : Nat) (B : Mat D) :
    mpsVec A (n + 1) B = ∑ s, mpsVec A n (A s * B) ⊗ᵥ bket s := rfl

/-! ## A tool for routine steps -/

/-- One routine step: a factor `1`, a zero or a double minus sign removed by one rewrite. -/
syntax "tidy_step" : tactic
macro_rules
  | `(tactic| tidy_step) => `(tactic| first
      | rw [mul_one] | rw [one_mul] | rw [one_mulVec] | rw [one_smul]
      | rw [add_zero] | rw [zero_add] | rw [zero_mul] | rw [mul_zero] | rw [zero_smul]
      | rw [zero_kron] | rw [kron_zero] | rw [zero_kprod] | rw [kprod_zero]
      | rw [neg_neg])

/-- `tidy` removes factors `1`, zeros and double minus signs from the goal, by rewriting
with the rules of `tidy_step` until none applies, and nothing else. Like `rw`, it closes the
goal when the two sides have become identical. It is built from single rewrites and not
from `simp`, so that it never turns part of a goal into `True`. -/
macro "tidy" : tactic => `(tactic| first
  | (tidy_step; repeat tidy_step)
  | fail "tidy found no factor 1, no zero and no double minus sign to remove in the goal")

/-- `nth_rewrite 2 [h]` rewrites like `rw [h]`, but only at the second place where the
pattern occurs, counting from the left through the whole goal. Several places may be
listed: `nth_rewrite 1 3 [h]`. The occurrence option of `rw` in core Lean does the work. -/
syntax (name := nthRewrite) "nth_rewrite" (ppSpace num)+ Lean.Parser.Tactic.rwRuleSeq
  (ppSpace Lean.Parser.Tactic.location)? : tactic
macro_rules
  | `(tactic| nth_rewrite $[$n]* $rules:rwRuleSeq $[$loc]?) =>
      `(tactic| rw (occs := .pos [$[$n],*]) $rules:rwRuleSeq $[$loc]?)

end

end QI
