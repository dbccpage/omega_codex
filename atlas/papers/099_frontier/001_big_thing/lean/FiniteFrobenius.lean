/-
Finite Frobenius comparison on a nine-element carrier.

`F_9 = F_3[i]` with `i^2 = -1`. The Frobenius is `σ(x) = x^3`, which on this
presentation is `a + bi ↦ a - bi`. Two semilinear maps share that carrier:

* `Φ₁(x) = σ(x)`, so `Φ₁² = id`
* `Φ₂(x) = (1+i) σ(x)`, so `Φ₂²(x) = -x`

Both are invertible. They are not the same semilinear structure.
Forgetting the Frobenius comparison loses that distinction.

AuthorityEffect: None.
This file is Init-only. It is not part of the AlephMonster lake build.
It is not a geometric shtuka and not an absolute shtuka over Spec Z.
-/

namespace FiniteFrobenius

abbrev K := Fin 3

structure F9 where
  re : K
  im : K
deriving DecidableEq, Repr

namespace F9

def add (x y : F9) : F9 := ⟨x.re + y.re, x.im + y.im⟩

def neg (x : F9) : F9 := ⟨-x.re, -x.im⟩

def mul (x y : F9) : F9 :=
  ⟨x.re * y.re - x.im * y.im, x.re * y.im + x.im * y.re⟩

/-- `(a + bi)^3 = a - bi` on this presentation. -/
def sigma (x : F9) : F9 := ⟨x.re, -x.im⟩

def phi1 (x : F9) : F9 := sigma x

/-- `Φ₂(x) = (1 + i) σ(x)`. -/
def phi2 (x : F9) : F9 := mul ⟨1, 1⟩ (sigma x)

theorem phi1_sq (x : F9) : phi1 (phi1 x) = x := by
  match x with
  | ⟨0, 0⟩ => decide
  | ⟨0, 1⟩ => decide
  | ⟨0, 2⟩ => decide
  | ⟨1, 0⟩ => decide
  | ⟨1, 1⟩ => decide
  | ⟨1, 2⟩ => decide
  | ⟨2, 0⟩ => decide
  | ⟨2, 1⟩ => decide
  | ⟨2, 2⟩ => decide

theorem add_self_eq_neg (x : F9) : add x x = neg x := by
  match x with
  | ⟨0, 0⟩ => decide
  | ⟨0, 1⟩ => decide
  | ⟨0, 2⟩ => decide
  | ⟨1, 0⟩ => decide
  | ⟨1, 1⟩ => decide
  | ⟨1, 2⟩ => decide
  | ⟨2, 0⟩ => decide
  | ⟨2, 1⟩ => decide
  | ⟨2, 2⟩ => decide

theorem phi2_sq (x : F9) : phi2 (phi2 x) = neg x := by
  match x with
  | ⟨0, 0⟩ => decide
  | ⟨0, 1⟩ => decide
  | ⟨0, 2⟩ => decide
  | ⟨1, 0⟩ => decide
  | ⟨1, 1⟩ => decide
  | ⟨1, 2⟩ => decide
  | ⟨2, 0⟩ => decide
  | ⟨2, 1⟩ => decide
  | ⟨2, 2⟩ => decide

theorem neg_neg (x : F9) : neg (neg x) = x := by
  match x with
  | ⟨0, 0⟩ => decide
  | ⟨0, 1⟩ => decide
  | ⟨0, 2⟩ => decide
  | ⟨1, 0⟩ => decide
  | ⟨1, 1⟩ => decide
  | ⟨1, 2⟩ => decide
  | ⟨2, 0⟩ => decide
  | ⟨2, 1⟩ => decide
  | ⟨2, 2⟩ => decide

/-- `Φ₂⁴ = id`, so `Φ₂` is invertible. -/
theorem phi2_fourth (x : F9) : phi2 (phi2 (phi2 (phi2 x))) = x := by
  rw [phi2_sq, phi2_sq, neg_neg]

theorem add_self_eq_self_iff_zero (y : F9) (h : add y y = y) : y = ⟨0, 0⟩ := by
  match y with
  | ⟨0, 0⟩ => rfl
  | ⟨0, 1⟩ => exact absurd h (by decide)
  | ⟨0, 2⟩ => exact absurd h (by decide)
  | ⟨1, 0⟩ => exact absurd h (by decide)
  | ⟨1, 1⟩ => exact absurd h (by decide)
  | ⟨1, 2⟩ => exact absurd h (by decide)
  | ⟨2, 0⟩ => exact absurd h (by decide)
  | ⟨2, 1⟩ => exact absurd h (by decide)
  | ⟨2, 2⟩ => exact absurd h (by decide)

/-- An additive map intertwining `Φ₂` with `Φ₁` cannot hit `1`.
In characteristic not 2, `f(-x) = f(x)` and `f(x) + f(x) = f(-x)` force `f = 0`. -/
theorem no_surjective_additive_intertwiner (f : F9 → F9)
    (hadd : ∀ x y, f (add x y) = add (f x) (f y))
    (hinter : ∀ x, f (phi2 x) = phi1 (f x))
    (hhit : ∃ x, f x = ⟨1, 0⟩) : False := by
  have hfix : ∀ x, f (neg x) = f x := by
    intro x
    have hstep : f (phi2 (phi2 x)) = phi1 (phi1 (f x)) := by
      rw [hinter (phi2 x), hinter x]
    simpa [phi2_sq, phi1_sq] using hstep
  have hzero : ∀ x, f x = ⟨0, 0⟩ := by
    intro x
    have hsum : add (f x) (f x) = f x := by
      have hcall := hadd x x
      rw [add_self_eq_neg, hfix] at hcall
      exact hcall.symm
    exact add_self_eq_self_iff_zero (f x) hsum
  obtain ⟨x, hx⟩ := hhit
  have hz := hzero x
  rw [hx] at hz
  cases hz

end F9

end FiniteFrobenius
