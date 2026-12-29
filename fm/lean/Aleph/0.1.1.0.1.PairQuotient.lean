/-!
# Generic PairQuotient (Grothendieck / localization completion)

Migrated from the `GenerativeReconstruction` benchmark (`R14` / `R16`)
to its earliest justified flat address under `0.1.1.*` (before both
`0.1.1.2.0.SignedDifference` and `0.1.1.3.0.RatioResidual`).

Unifies additive signed-difference pairs `(a, b) ~ (c, d) ↔ a + d = b + c`
and multiplicative positive-ratio pairs `(p, q) ~ (r, s) ↔ p * s = q * r`
as two instances of one universe-polymorphic cancellative commutative-monoid
quotient construction, with abelian group laws (`mul_assoc`, `mul_comm`,
`one_mul`, `mul_one`, `inv_cancel`) and an injective monoid embedding `embed`.

AuthorityEffect: None.

Terms: a `CancellativeCommMonoid M` witness (associativity, commutativity, unit,
left cancellation) and Lean's quotient rules for equality and elimination. The axiom census records
the trust base of each public theorem.
-/

set_option autoImplicit false

universe u

namespace Aleph.Arithmetic.PairQuotient

universe u

/-- A cancellative commutative monoid presented explicitly without Mathlib typeclasses. -/
structure CancellativeCommMonoid (M : Type u) where
  op : M → M → M
  e : M
  assoc : ∀ a b c, op (op a b) c = op a (op b c)
  comm : ∀ a b, op a b = op b a
  left_id : ∀ a, op e a = a
  cancel_left : ∀ c a b, op c a = op c b → a = b

private theorem right_id {M : Type u} (C : CancellativeCommMonoid M) (a : M) :
    C.op a C.e = a :=
  (C.comm a C.e).trans (C.left_id a)

private theorem exchange {M : Type u} (C : CancellativeCommMonoid M) (x y z w : M) :
    C.op (C.op x y) (C.op z w) = C.op (C.op x z) (C.op y w) := by
  rw [C.assoc x y (C.op z w), ← C.assoc y z w, C.comm y z,
    C.assoc z y w, ← C.assoc x z (C.op y w)]

/-- The Grothendieck / localization equivalence on ordered pairs `M × M`. -/
def pairRel {M : Type u} (C : CancellativeCommMonoid M) (p q : M × M) : Prop :=
  C.op p.1 q.2 = C.op p.2 q.1

/-- `pairRel` is a `Setoid` under associativity, commutativity, and left cancellation. -/
def pairSetoid {M : Type u} (C : CancellativeCommMonoid M) : Setoid (M × M) where
  r := pairRel C
  iseqv := {
    refl := fun p => C.comm p.1 p.2
    symm := fun {p q} h => by
      dsimp [pairRel] at h ⊢
      rw [C.comm q.1 p.2, C.comm q.2 p.1]
      exact h.symm
    trans := fun {p q r} hpq hqr => by
      dsimp [pairRel] at hpq hqr ⊢
      apply C.cancel_left (C.op q.1 q.2)
      calc
        C.op (C.op q.1 q.2) (C.op p.1 r.2) =
            C.op (C.op p.1 q.2) (C.op q.1 r.2) := by
          rw [C.comm q.1 q.2, exchange C, C.comm q.2 p.1]
        _ = C.op (C.op p.2 q.1) (C.op q.2 r.1) := by rw [hpq, hqr]
        _ = C.op (C.op q.1 q.2) (C.op p.2 r.1) := by
          rw [C.comm p.2 q.1, exchange C]
  }

/-- Quotient of `M × M` by `pairSetoid C`. -/
def PairQuotient {M : Type u} (C : CancellativeCommMonoid M) : Type u :=
  Quotient (pairSetoid C)

/-- Embed an ordered pair into `PairQuotient C`. -/
def mk {M : Type u} (C : CancellativeCommMonoid M) (a b : M) : PairQuotient C :=
  Quotient.mk (pairSetoid C) (a, b)

/-- Identity element `[(e, e)]`. -/
def one {M : Type u} (C : CancellativeCommMonoid M) : PairQuotient C :=
  mk C C.e C.e

/-- Pairwise monoid operation lifted to `PairQuotient C`. -/
def mul {M : Type u} (C : CancellativeCommMonoid M) :
    PairQuotient C → PairQuotient C → PairQuotient C :=
  Quotient.lift₂
    (fun p q => mk C (C.op p.1 q.1) (C.op p.2 q.2))
    (fun {p₁ p₂ q₁ q₂} hp hq => by
      apply Quotient.sound
      change pairRel C _ _
      dsimp [pairRel] at hp hq ⊢
      rw [exchange C p₁.1 p₂.1 q₁.2 q₂.2, hp, hq,
        ← exchange C p₁.2 q₁.1 p₂.2 q₂.1])


/-- Swap involution `[(a, b)] ↦ [(b, a)]`, acting as the inverse in `PairQuotient C`. -/
def inv {M : Type u} (C : CancellativeCommMonoid M) : PairQuotient C → PairQuotient C :=
  Quotient.lift
    (fun p => mk C p.2 p.1)
    (fun {p q} h => by
      apply Quotient.sound
      change pairRel C p q at h
      change pairRel C _ _
      dsimp [pairRel] at h ⊢
      exact h.symm)

/-- Equality of quotient classes is exactly the cross-product condition. -/
theorem mk_eq_mk_iff {M : Type u} (C : CancellativeCommMonoid M) (a b c d : M) :
    mk C a b = mk C c d ↔ C.op a d = C.op b c :=
  ⟨Quotient.exact, fun h => Quotient.sound (s := pairSetoid C) h⟩

/-- The canonical map uses the unit in the denominator. -/
def embed {M : Type u} (C : CancellativeCommMonoid M) (a : M) : PairQuotient C :=
  mk C a C.e

theorem embed_injective {M : Type u} (C : CancellativeCommMonoid M) :
    Function.Injective (embed C) := by
  intro a b h
  have rel : C.op a C.e = C.op C.e b := Quotient.exact h
  rwa [right_id C, C.left_id] at rel

theorem embed_mul {M : Type u} (C : CancellativeCommMonoid M) (a b : M) :
    embed C (C.op a b) = mul C (embed C a) (embed C b) :=
  congrArg (mk C (C.op a b)) (C.left_id C.e).symm

theorem mul_assoc {M : Type u} (C : CancellativeCommMonoid M) (x y z : PairQuotient C) :
    mul C (mul C x y) z = mul C x (mul C y z) := by
  refine Quotient.inductionOn₃ x y z ?_
  intro p q r
  change mk C (C.op (C.op p.1 q.1) r.1) (C.op (C.op p.2 q.2) r.2) =
    mk C (C.op p.1 (C.op q.1 r.1)) (C.op p.2 (C.op q.2 r.2))
  rw [C.assoc p.1 q.1 r.1, C.assoc p.2 q.2 r.2]

theorem mul_comm {M : Type u} (C : CancellativeCommMonoid M) (x y : PairQuotient C) :
    mul C x y = mul C y x := by
  refine Quotient.inductionOn₂ x y ?_
  intro p q
  change mk C (C.op p.1 q.1) (C.op p.2 q.2) = mk C (C.op q.1 p.1) (C.op q.2 p.2)
  rw [C.comm p.1 q.1, C.comm p.2 q.2]

theorem one_mul {M : Type u} (C : CancellativeCommMonoid M) (x : PairQuotient C) :
    mul C (one C) x = x := by
  refine Quotient.inductionOn x ?_
  rintro ⟨a, b⟩
  change mk C (C.op C.e a) (C.op C.e b) = mk C a b
  rw [C.left_id a, C.left_id b]

theorem mul_one {M : Type u} (C : CancellativeCommMonoid M) (x : PairQuotient C) :
    mul C x (one C) = x :=
  (mul_comm C x (one C)).trans (one_mul C x)

theorem inv_involutive {M : Type u} (C : CancellativeCommMonoid M) (x : PairQuotient C) :
    inv C (inv C x) = x :=
  Quotient.inductionOn x fun ⟨_, _⟩ => rfl

/-- Every element in `PairQuotient C` cancels against its swap inverse. -/
theorem inv_cancel {M : Type u} (C : CancellativeCommMonoid M) (x : PairQuotient C) :
    mul C x (inv C x) = one C := by
  refine Quotient.inductionOn x ?_
  intro p
  apply Quotient.sound
  change pairRel C _ _
  dsimp [pairRel]
  rw [C.comm (C.op p.1 p.2) C.e, C.left_id, C.comm (C.op p.2 p.1) C.e, C.left_id, C.comm p.1 p.2]

theorem mul_cancel_left {M : Type u} (C : CancellativeCommMonoid M)
    {x y z : PairQuotient C} (h : mul C x y = mul C x z) : y = z := by
  have undo (a : PairQuotient C) : mul C (inv C x) (mul C x a) = a := by
    rw [← mul_assoc, mul_comm C (inv C x) x, inv_cancel, one_mul]
  have lifted := congrArg (mul C (inv C x)) h
  rwa [undo y, undo z] at lifted

theorem mul_cancel_right {M : Type u} (C : CancellativeCommMonoid M)
    {x y z : PairQuotient C} (h : mul C x z = mul C y z) : x = y :=
  mul_cancel_left C ((mul_comm C z x).trans (h.trans (mul_comm C y z)))

/-- Additive instance over `Nat` (unifies `SignedDifference` / `BalanceCompletion`). -/
def natAddCCM : CancellativeCommMonoid Nat where
  op := Nat.add
  e := 0
  assoc := Nat.add_assoc
  comm := Nat.add_comm
  left_id := Nat.zero_add
  cancel_left := fun _ _ _ h => Nat.add_left_cancel h

/-- Signed integers constructed as `PairQuotient natAddCCM`. -/
abbrev SignedBalance : Type := PairQuotient natAddCCM

/-- Positive natural numbers `{ n : Nat // 0 < n }`. -/
abbrev PosNat : Type := { n : Nat // 0 < n }

/-- Multiplicative instance over `PosNat` (unifies `RatioResidual` / `GaussianLocalization`). -/
def posNatMulCCM : CancellativeCommMonoid PosNat where
  op := fun a b => ⟨a.val * b.val, Nat.mul_pos a.property b.property⟩
  e := ⟨1, Nat.one_pos⟩
  assoc := fun a b c => Subtype.ext (Nat.mul_assoc a.val b.val c.val)
  comm := fun a b => Subtype.ext (Nat.mul_comm a.val b.val)
  left_id := fun a => Subtype.ext (Nat.one_mul a.val)
  cancel_left := fun c a b h => by
    have hval : c.val * a.val = c.val * b.val := congrArg Subtype.val h
    exact Subtype.ext (Nat.eq_of_mul_eq_mul_left c.property hval)

/-- Positive ratios constructed as `PairQuotient posNatMulCCM`. -/
abbrev PosRatio : Type := PairQuotient posNatMulCCM

theorem signed_balance_inv_cancel (x : SignedBalance) :
    mul natAddCCM x (inv natAddCCM x) = one natAddCCM :=
  inv_cancel natAddCCM x

theorem pos_ratio_inv_cancel (x : PosRatio) :
    mul posNatMulCCM x (inv posNatMulCCM x) = one posNatMulCCM :=
  inv_cancel posNatMulCCM x

/-- Without the quotient lift, `Nat` lacks an additive inverse for `1`. -/
theorem nat_no_add_inverse : ¬ ∃ x : Nat, 1 + x = 0 := by
  intro ⟨x, hx⟩
  exact Nat.succ_ne_zero x (by rw [Nat.add_comm] at hx; exact hx)

/-- Allowing `0` as a denominator collapses cross-multiplication (`1 * 0 = 2 * 0` with `1 ≠ 2`). -/
theorem zero_den_collapses_cross_mul : (1 : Nat) * 0 = 2 * 0 ∧ (1 : Nat) ≠ 2 :=
  ⟨rfl, by decide⟩

#print axioms mk_eq_mk_iff
#print axioms embed_injective
#print axioms embed_mul
#print axioms mul_assoc
#print axioms mul_comm
#print axioms one_mul
#print axioms mul_one
#print axioms inv_involutive
#print axioms inv_cancel
#print axioms mul_cancel_left
#print axioms mul_cancel_right
#print axioms signed_balance_inv_cancel
#print axioms pos_ratio_inv_cancel
#print axioms nat_no_add_inverse
#print axioms zero_den_collapses_cross_mul

end Aleph.Arithmetic.PairQuotient
