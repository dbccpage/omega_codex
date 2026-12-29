import Aleph.«0.1.5.1.0.GeneratedTallyLaws»
import Aleph.«0.1.1.2.0.SignedDifference»

/-!
# Balance completion (Grothendieck quotient of generated tallies)

AuthorityEffect: None.

Constructs `BalInt` as formal differences of `Tally` with full commutative ring
laws, universal property into arbitrary groups, `SignedInt` normal form,
quadratic obstruction (`balInt_no_sqrt_neg_one`), and `B_Int` independence
countermodels. Also bridges to `Aleph.Arithmetic.Signed.Diff` (`0.1.1.2.0`).
-/

set_option autoImplicit false

/-!
# Balance completion of generated tallies

Integer balances identify pairs with equal cross-sums. Quotient operations, the universal mapping property, normalization and the interpretation in host Int are proved for this relation.

Source: TheLibraryOfBabel/aleph_001.lean at 62385639f939, lines 2565–3878.
-/

namespace Aleph.Arithmetic.Balance

open Aleph.GeneratedCounting

/-! ## 3.1 Concrete balance obstruction in positive counting (`Aleph.GeneratedCounting.Tally`) -/

theorem tally_no_neg_one : ¬ ∃ x : Aleph.GeneratedCounting.Tally, tAdd tOne x = tZero := by
  intro ⟨x, hx⟩
  rw [tOne, tAdd_extend_left] at hx
  exact tally_sep _ hx

theorem tally_balance_obstructed (a b : Aleph.GeneratedCounting.Tally) (h : TallyLt b a) :
    ¬ ∃ x : Aleph.GeneratedCounting.Tally, tAdd a x = b := by
  intro ⟨x, hx⟩
  rw [← hx] at h
  exact tallyLt_of_add_right a x h

/-! ## 3.2 Balance completion (`BalInt := Quotient balSetoid`) + Ring Multiplication -/

abbrev BalPair : Type := Aleph.GeneratedCounting.Tally × Aleph.GeneratedCounting.Tally

def balEquiv (p q : BalPair) : Prop :=
  tAdd p.1 q.2 = tAdd q.1 p.2

theorem balEquiv_refl (p : BalPair) : balEquiv p p := rfl
theorem balEquiv_symm {p q : BalPair} (h : balEquiv p q) : balEquiv q p := h.symm

private theorem tAdd_swap_mid (a b c d : Aleph.GeneratedCounting.Tally) :
    tAdd (tAdd a b) (tAdd c d) = tAdd (tAdd a d) (tAdd c b) := by
  calc
    tAdd (tAdd a b) (tAdd c d)
        = tAdd a (tAdd b (tAdd c d)) := tAdd_assoc a b (tAdd c d)
    _   = tAdd a (tAdd b (tAdd d c)) := by rw [tAdd_comm c d]
    _   = tAdd a (tAdd (tAdd b d) c) := by rw [← tAdd_assoc b d c]
    _   = tAdd a (tAdd (tAdd d b) c) := by rw [tAdd_comm b d]
    _   = tAdd a (tAdd d (tAdd b c)) := by rw [tAdd_assoc d b c]
    _   = tAdd a (tAdd d (tAdd c b)) := by rw [tAdd_comm b c]
    _   = tAdd (tAdd a d) (tAdd c b) := (tAdd_assoc a d (tAdd c b)).symm

private theorem tAdd_swap_inner (a b c d : Aleph.GeneratedCounting.Tally) :
    tAdd (tAdd a b) (tAdd c d) = tAdd (tAdd a c) (tAdd b d) := by
  calc
    tAdd (tAdd a b) (tAdd c d)
        = tAdd a (tAdd (tAdd b c) d) := by rw [tAdd_assoc a b (tAdd c d), ← tAdd_assoc b c d]
    _   = tAdd a (tAdd (tAdd c b) d) := by rw [tAdd_comm b c]
    _   = tAdd (tAdd a c) (tAdd b d) := by rw [tAdd_assoc c b d, ← tAdd_assoc a c (tAdd b d)]

theorem balEquiv_trans {p q r : BalPair} (hpq : balEquiv p q) (hqr : balEquiv q r) :
    balEquiv p r := by
  dsimp only [balEquiv] at hpq hqr ⊢
  have hsum : tAdd (tAdd p.1 r.2) (tAdd q.1 q.2) = tAdd (tAdd r.1 p.2) (tAdd q.1 q.2) := by
    calc
      tAdd (tAdd p.1 r.2) (tAdd q.1 q.2)
          = tAdd (tAdd p.1 q.2) (tAdd q.1 r.2) := tAdd_swap_mid p.1 r.2 q.1 q.2
      _   = tAdd (tAdd q.1 p.2) (tAdd r.1 q.2) := by rw [hpq, hqr]
      _   = tAdd (tAdd r.1 q.2) (tAdd q.1 p.2) := tAdd_comm _ _
      _   = tAdd (tAdd r.1 p.2) (tAdd q.1 q.2) := tAdd_swap_mid r.1 q.2 q.1 p.2
  exact tAdd_cancel_right hsum

def boolBalRel (p q : Bool × Bool) : Prop :=
  (p.1 || q.2) = (q.1 || p.2)

theorem cm_noncancellative_trans_fails :
    boolBalRel (false, false) (true, true) ∧
    boolBalRel (true, true) (true, false) ∧
    ¬ boolBalRel (false, false) (true, false) := by
  refine ⟨rfl, rfl, fun h => Bool.noConfusion h⟩

theorem balEquiv_shift (a b k : Aleph.GeneratedCounting.Tally) :
    balEquiv (tAdd a k, tAdd b k) (a, b) := by
  dsimp only [balEquiv]
  rw [tAdd_assoc a k b, tAdd_comm k b, ← tAdd_assoc a b k]

def balSetoid : Setoid BalPair where
  r := balEquiv
  iseqv := ⟨balEquiv_refl, balEquiv_symm, balEquiv_trans⟩

abbrev BalInt : Type := Quotient balSetoid

def bMk (a b : Aleph.GeneratedCounting.Tally) : BalInt := Quotient.mk balSetoid (a, b)

theorem bMk_sound {a b c d : Aleph.GeneratedCounting.Tally} (h : tAdd a d = tAdd c b) :
    bMk a b = bMk c d :=
  Quotient.sound h

theorem balRecord_distinct_same_balance :
    ((tOne, tOne) : BalPair) ≠ (tZero, tZero) ∧
    bMk tOne tOne = bMk tZero tZero :=
  ⟨by decide, bMk_sound rfl⟩

def bZero   : BalInt := bMk .empty .empty
def bOne    : BalInt := bMk tOne .empty
def bTwo    : BalInt := bMk tTwo .empty
def bNegOne : BalInt := bMk .empty tOne

theorem balAdd_respects {p₁ p₂ q₁ q₂ : BalPair}
    (hp : balEquiv p₁ p₂) (hq : balEquiv q₁ q₂) :
    balEquiv (tAdd p₁.1 q₁.1, tAdd p₁.2 q₁.2) (tAdd p₂.1 q₂.1, tAdd p₂.2 q₂.2) := by
  dsimp only [balEquiv] at hp hq ⊢
  calc
    tAdd (tAdd p₁.1 q₁.1) (tAdd p₂.2 q₂.2)
        = tAdd (tAdd p₁.1 p₂.2) (tAdd q₁.1 q₂.2) := tAdd_swap_inner p₁.1 q₁.1 p₂.2 q₂.2
    _   = tAdd (tAdd p₂.1 p₁.2) (tAdd q₂.1 q₁.2) := by rw [hp, hq]
    _   = tAdd (tAdd p₂.1 q₂.1) (tAdd p₁.2 q₁.2) := tAdd_swap_inner p₂.1 p₁.2 q₂.1 q₁.2

def bAdd : BalInt → BalInt → BalInt :=
  Quotient.lift₂
    (fun p q => bMk (tAdd p.1 q.1) (tAdd p.2 q.2))
    (fun _ _ _ _ hp hq => Quotient.sound (balAdd_respects hp hq))

theorem balNeg_respects {p q : BalPair} (h : balEquiv p q) :
    balEquiv (p.2, p.1) (q.2, q.1) := by
  dsimp only [balEquiv] at h ⊢
  rw [tAdd_comm p.2 q.1, tAdd_comm q.2 p.1]
  exact h.symm

def bNeg : BalInt → BalInt :=
  Quotient.lift
    (fun p => bMk p.2 p.1)
    (fun _ _ h => Quotient.sound (balNeg_respects h))

theorem bAdd_mk (a b c d : Aleph.GeneratedCounting.Tally) :
    bAdd (bMk a b) (bMk c d) = bMk (tAdd a c) (tAdd b d) := rfl

theorem bNeg_mk (a b : Aleph.GeneratedCounting.Tally) :
    bNeg (bMk a b) = bMk b a := rfl

theorem bAdd_zero_right (x : BalInt) : bAdd x bZero = x := by
  induction x using Quotient.ind with
  | _ p => cases p; exact bMk_sound rfl

theorem bAdd_zero_left (x : BalInt) : bAdd bZero x = x := by
  induction x using Quotient.ind with
  | _ p => cases p; apply bMk_sound; rw [tAdd_empty_left, tAdd_empty_left]

theorem bAdd_assoc (x y z : BalInt) : bAdd (bAdd x y) z = bAdd x (bAdd y z) := by
  induction x using Quotient.ind with
  | _ px =>
    induction y using Quotient.ind with
    | _ py =>
      induction z using Quotient.ind with
      | _ pz =>
        cases px with | mk a b =>
        cases py with | mk c d =>
        cases pz with | mk e f =>
        apply bMk_sound
        rw [tAdd_assoc a c e, tAdd_assoc b d f]

theorem bAdd_comm (x y : BalInt) : bAdd x y = bAdd y x := by
  induction x using Quotient.ind with
  | _ px =>
    induction y using Quotient.ind with
    | _ py =>
      cases px with | mk a b =>
      cases py with | mk c d =>
      apply bMk_sound
      rw [tAdd_comm a c, tAdd_comm b d]

theorem bAdd_neg_right (x : BalInt) : bAdd x (bNeg x) = bZero := by
  induction x using Quotient.ind with
  | _ p =>
    cases p with | mk a b =>
    apply bMk_sound
    rw [tAdd_empty_right, tAdd_empty_left, tAdd_comm]

theorem bAdd_neg_left (x : BalInt) : bAdd (bNeg x) x = bZero := by
  rw [bAdd_comm]
  exact bAdd_neg_right x

theorem bNeg_bNeg (x : BalInt) : bNeg (bNeg x) = x := by
  induction x using Quotient.ind with
  | _ p => cases p; rfl

theorem bNeg_bAdd (x y : BalInt) : bNeg (bAdd x y) = bAdd (bNeg x) (bNeg y) := by
  induction x using Quotient.ind with
  | _ px => induction y using Quotient.ind with
    | _ py => cases px; cases py; rfl

theorem bAdd_cancel_left {x y z : BalInt} (h : bAdd z x = bAdd z y) : x = y := by
  have h1 : bAdd (bNeg z) (bAdd z x) = bAdd (bNeg z) (bAdd z y) := congrArg (bAdd (bNeg z)) h
  rw [← bAdd_assoc, ← bAdd_assoc, bAdd_neg_left, bAdd_zero_left, bAdd_zero_left] at h1
  exact h1

theorem bAdd_cancel_right {x y z : BalInt} (h : bAdd x z = bAdd y z) : x = y := by
  rw [bAdd_comm x z, bAdd_comm y z] at h
  exact bAdd_cancel_left h

/-! ### Intrinsic ring multiplication `bMul` on `BalInt` -/

def balMulPair (p q : BalPair) : BalPair :=
  (tAdd (tMul p.1 q.1) (tMul p.2 q.2), tAdd (tMul p.1 q.2) (tMul p.2 q.1))

theorem balMulPair_comm (p q : BalPair) : balMulPair p q = balMulPair q p := by
  dsimp only [balMulPair]
  refine Prod.ext ?_ ?_
  · rw [tMul_comm p.1 q.1, tMul_comm p.2 q.2]
  · rw [tMul_comm p.1 q.2, tMul_comm p.2 q.1, tAdd_comm (tMul q.2 p.1) (tMul q.1 p.2)]

theorem balMul_respects_left {p₁ p₂ : BalPair} (hp : balEquiv p₁ p₂) (q : BalPair) :
    balEquiv (balMulPair p₁ q) (balMulPair p₂ q) := by
  cases p₁ with | mk a b =>
  cases p₂ with | mk a' b' =>
  cases q with | mk c d =>
  dsimp only [balEquiv] at hp
  dsimp only [balEquiv, balMulPair]
  calc
    tAdd (tAdd (tMul a c) (tMul b d)) (tAdd (tMul a' d) (tMul b' c))
        = tAdd (tAdd (tMul a c) (tMul b' c)) (tAdd (tMul a' d) (tMul b d)) :=
            tAdd_swap_mid (tMul a c) (tMul b d) (tMul a' d) (tMul b' c)
    _   = tAdd (tMul (tAdd a b') c) (tMul (tAdd a' b) d) := by
            rw [← tMul_distrib_right, ← tMul_distrib_right]
    _   = tAdd (tMul (tAdd a' b) c) (tMul (tAdd a b') d) := by rw [hp]
    _   = tAdd (tAdd (tMul a' c) (tMul b c)) (tAdd (tMul a d) (tMul b' d)) := by
            rw [tMul_distrib_right, tMul_distrib_right]
    _   = tAdd (tAdd (tMul a' c) (tMul b' d)) (tAdd (tMul a d) (tMul b c)) :=
            tAdd_swap_mid (tMul a' c) (tMul b c) (tMul a d) (tMul b' d)

theorem balMul_respects {p₁ p₂ q₁ q₂ : BalPair}
    (hp : balEquiv p₁ p₂) (hq : balEquiv q₁ q₂) :
    balEquiv (balMulPair p₁ q₁) (balMulPair p₂ q₂) := by
  refine balEquiv_trans (balMul_respects_left hp q₁) ?_
  rw [balMulPair_comm p₂ q₁, balMulPair_comm p₂ q₂]
  exact balMul_respects_left hq p₂

/-- Intrinsic ring multiplication on `BalInt` (`(a-b)*(c-d) = (ac+bd) - (ad+bc)`). -/
def bMul : BalInt → BalInt → BalInt :=
  Quotient.lift₂
    (fun p q => Quotient.mk balSetoid (balMulPair p q))
    (fun _ _ _ _ hp hq => Quotient.sound (balMul_respects hp hq))

theorem bMul_mk (a b c d : Aleph.GeneratedCounting.Tally) :
    bMul (bMk a b) (bMk c d) = bMk (tAdd (tMul a c) (tMul b d)) (tAdd (tMul a d) (tMul b c)) := rfl

theorem bMul_comm (x y : BalInt) : bMul x y = bMul y x := by
  induction x using Quotient.ind with
  | _ px =>
    induction y using Quotient.ind with
    | _ py =>
      show Quotient.mk balSetoid (balMulPair px py) = Quotient.mk balSetoid (balMulPair py px)
      rw [balMulPair_comm px py]

theorem bMul_zero_right (x : BalInt) : bMul x bZero = bZero := by
  induction x using Quotient.ind with
  | _ p =>
    cases p with | mk a b =>
    apply bMk_sound
    rw [tMul_empty_right, tMul_empty_right, tAdd_empty_left, tAdd_empty_right]

theorem bMul_zero_left (x : BalInt) : bMul bZero x = bZero := by
  rw [bMul_comm]; exact bMul_zero_right x

theorem bMul_one_right (x : BalInt) : bMul x bOne = x := by
  induction x using Quotient.ind with
  | _ p =>
    cases p with | mk a b =>
    apply bMk_sound
    rw [tMul_one_right, tMul_empty_right, tMul_empty_right, tMul_one_right,
        tAdd_empty_right, tAdd_empty_left]

theorem bMul_one_left (x : BalInt) : bMul bOne x = x := by
  rw [bMul_comm]; exact bMul_one_right x

theorem bMul_distrib_left (x y z : BalInt) :
    bMul x (bAdd y z) = bAdd (bMul x y) (bMul x z) := by
  induction x using Quotient.ind with
  | _ px =>
    induction y using Quotient.ind with
    | _ py =>
      induction z using Quotient.ind with
      | _ pz =>
        cases px with | mk a b =>
        cases py with | mk c d =>
        cases pz with | mk e f =>
        apply bMk_sound
        dsimp only [balMulPair]
        rw [tMul_distrib_left, tMul_distrib_left, tMul_distrib_left, tMul_distrib_left]
        have hFirst : tAdd (tAdd (tMul a c) (tMul a e)) (tAdd (tMul b d) (tMul b f)) =
                      tAdd (tAdd (tMul a c) (tMul b d)) (tAdd (tMul a e) (tMul b f)) :=
          tAdd_swap_inner (tMul a c) (tMul a e) (tMul b d) (tMul b f)
        have hSecond : tAdd (tAdd (tMul a d) (tMul b c)) (tAdd (tMul a f) (tMul b e)) =
                       tAdd (tAdd (tMul a d) (tMul a f)) (tAdd (tMul b c) (tMul b e)) :=
          (tAdd_swap_inner (tMul a d) (tMul a f) (tMul b c) (tMul b e)).symm
        rw [hFirst, hSecond]

theorem bMul_distrib_right (x y z : BalInt) :
    bMul (bAdd x y) z = bAdd (bMul x z) (bMul y z) := by
  rw [bMul_comm (bAdd x y) z, bMul_distrib_left, bMul_comm z x, bMul_comm z y]

theorem bMul_assoc (x y z : BalInt) :
    bMul (bMul x y) z = bMul x (bMul y z) := by
  induction x using Quotient.ind with
  | _ px =>
    induction y using Quotient.ind with
    | _ py =>
      induction z using Quotient.ind with
      | _ pz =>
        cases px with | mk a b =>
        cases py with | mk c d =>
        cases pz with | mk e f =>
        apply bMk_sound
        dsimp only [balMulPair]
        rw [tMul_distrib_right, tMul_distrib_right, tMul_distrib_right, tMul_distrib_right]
        rw [tMul_distrib_left, tMul_distrib_left, tMul_distrib_left, tMul_distrib_left]
        simp only [tMul_assoc]
        have h1 :
            tAdd (tAdd (tAdd (tMul a (tMul c e)) (tMul b (tMul d e)))
                       (tAdd (tMul a (tMul d f)) (tMul b (tMul c f))))
                 (tAdd (tAdd (tMul a (tMul c f)) (tMul a (tMul d e)))
                       (tAdd (tMul b (tMul c e)) (tMul b (tMul d f))))
            =
            tAdd (tAdd (tAdd (tMul a (tMul c e)) (tMul a (tMul d f)))
                       (tAdd (tMul b (tMul c f)) (tMul b (tMul d e))))
                 (tAdd (tAdd (tMul a (tMul c f)) (tMul b (tMul d f)))
                       (tAdd (tMul a (tMul d e)) (tMul b (tMul c e)))) := by
          rw [tAdd_swap_inner (tMul a (tMul c e)) (tMul b (tMul d e)) (tMul a (tMul d f)) (tMul b (tMul c f))]
          rw [tAdd_comm (tMul b (tMul d e)) (tMul b (tMul c f))]
          rw [tAdd_swap_mid (tMul a (tMul c f)) (tMul a (tMul d e)) (tMul b (tMul c e)) (tMul b (tMul d f))]
          rw [tAdd_comm (tMul b (tMul c e)) (tMul a (tMul d e))]
        exact h1

theorem bMul_neg_left (x y : BalInt) : bMul (bNeg x) y = bNeg (bMul x y) := by
  induction x using Quotient.ind with
  | _ px => induction y using Quotient.ind with
    | _ py =>
      cases px with | mk a b =>
      cases py with | mk c d =>
      apply bMk_sound
      dsimp only [balMulPair]
      rw [tAdd_comm (tMul b c) (tMul a d), tAdd_comm (tMul b d) (tMul a c)]

theorem bMul_neg_right (x y : BalInt) : bMul x (bNeg y) = bNeg (bMul x y) := by
  rw [bMul_comm, bMul_neg_left, bMul_comm]

def embedTally (n : Aleph.GeneratedCounting.Tally) : BalInt := bMk n .empty

theorem embedTally_zero : embedTally .empty = bZero := rfl
theorem embedTally_one  : embedTally tOne = bOne := rfl

theorem embedTally_add (a b : Aleph.GeneratedCounting.Tally) :
    embedTally (tAdd a b) = bAdd (embedTally a) (embedTally b) := rfl

theorem embedTally_mul (a b : Aleph.GeneratedCounting.Tally) :
    embedTally (tMul a b) = bMul (embedTally a) (embedTally b) := by
  apply bMk_sound
  rw [tMul_empty_left, tMul_empty_right, tMul_empty_left, tAdd_empty_right, tAdd_empty_right, tAdd_empty_right]

theorem embedTally_inj {a b : Aleph.GeneratedCounting.Tally} (h : embedTally a = embedTally b) : a = b :=
  Quotient.exact h

theorem balInt_is_difference (z : BalInt) :
    ∃ a b : Aleph.GeneratedCounting.Tally, z = bAdd (embedTally a) (bNeg (embedTally b)) := by
  induction z using Quotient.ind with
  | _ p =>
    cases p with | mk a b =>
    refine ⟨a, b, ?_⟩
    apply bMk_sound
    rw [tAdd_empty_right, tAdd_empty_left]

theorem balInt_solves_all_balances (a b : Aleph.GeneratedCounting.Tally) :
    (∃ x : BalInt, bAdd (embedTally a) x = embedTally b) ∧
    (∀ x y : BalInt, bAdd (embedTally a) x = embedTally b →
      bAdd (embedTally a) y = embedTally b → x = y) := by
  refine ⟨⟨bMk b a, ?_⟩, fun x y hx hy => bAdd_cancel_left (hx.trans hy.symm)⟩
  apply bMk_sound
  rw [tAdd_empty_right, tAdd_empty_left, tAdd_comm]

/-! ### Universal property of `BalInt` -/

structure GroupStruct (G : Type) where
  zero     : G
  add      : G → G → G
  neg      : G → G
  zero_add : ∀ x, add zero x = x
  add_zero : ∀ x, add x zero = x
  assoc    : ∀ x y z, add (add x y) z = add x (add y z)
  add_neg  : ∀ x, add x (neg x) = zero
  neg_add  : ∀ x, add (neg x) x = zero

theorem group_cancel_left {G : Type} (g : GroupStruct G) {x y z : G}
    (h : g.add z x = g.add z y) : x = y := by
  have h1 := congrArg (g.add (g.neg z)) h
  rw [← g.assoc, ← g.assoc, g.neg_add, g.zero_add, g.zero_add] at h1
  exact h1

theorem group_cancel_right {G : Type} (g : GroupStruct G) {x y z : G}
    (h : g.add x z = g.add y z) : x = y := by
  have h1 := congrArg (fun u => g.add u (g.neg z)) h
  rw [g.assoc, g.assoc, g.add_neg, g.add_zero, g.add_zero] at h1
  exact h1

theorem group_neg_unique {G : Type} (g : GroupStruct G) {x y : G}
    (h : g.add x y = g.zero) : y = g.neg x :=
  group_cancel_left g (h.trans (g.add_neg x).symm)

theorem group_neg_add_rev {G : Type} (g : GroupStruct G) (x y : G) :
    g.neg (g.add x y) = g.add (g.neg y) (g.neg x) := by
  apply (group_neg_unique g _).symm
  rw [g.assoc, ← g.assoc y (g.neg y), g.add_neg, g.zero_add, g.add_neg]

theorem group_neg_zero {G : Type} (g : GroupStruct G) : g.neg g.zero = g.zero :=
  (group_neg_unique g (g.add_zero g.zero)).symm

theorem tally_hom_comm {G : Type} (g : GroupStruct G) (φ : Aleph.GeneratedCounting.Tally → G)
    (hadd : ∀ a b, φ (tAdd a b) = g.add (φ a) (φ b))
    (a b : Aleph.GeneratedCounting.Tally) : g.add (φ a) (φ b) = g.add (φ b) (φ a) := by
  rw [← hadd a b, tAdd_comm, hadd b a]

theorem tally_hom_comm_neg {G : Type} (g : GroupStruct G) (φ : Aleph.GeneratedCounting.Tally → G)
    (hadd : ∀ a b, φ (tAdd a b) = g.add (φ a) (φ b))
    (a b : Aleph.GeneratedCounting.Tally) : g.add (φ a) (g.neg (φ b)) = g.add (g.neg (φ b)) (φ a) := by
  apply group_cancel_left g (z := φ b)
  apply group_cancel_right g (z := φ b)
  calc
    g.add (g.add (φ b) (g.add (φ a) (g.neg (φ b)))) (φ b)
        = g.add (φ b) (g.add (g.add (φ a) (g.neg (φ b))) (φ b)) := g.assoc _ _ _
    _   = g.add (φ b) (g.add (φ a) (g.add (g.neg (φ b)) (φ b))) := by rw [g.assoc]
    _   = g.add (φ b) (φ a) := by rw [g.neg_add, g.add_zero]
    _   = g.add (φ a) (φ b) := tally_hom_comm g φ hadd b a
    _   = g.add (g.add (g.add (φ b) (g.neg (φ b))) (φ a)) (φ b) := by rw [g.add_neg, g.zero_add]
    _   = g.add (g.add (φ b) (g.add (g.neg (φ b)) (φ a))) (φ b) := by rw [g.assoc (φ b) (g.neg (φ b)) (φ a)]

theorem tally_hom_neg_comm_neg {G : Type} (g : GroupStruct G) (φ : Aleph.GeneratedCounting.Tally → G)
    (hadd : ∀ a b, φ (tAdd a b) = g.add (φ a) (φ b))
    (a b : Aleph.GeneratedCounting.Tally) : g.add (g.neg (φ a)) (g.neg (φ b)) = g.add (g.neg (φ b)) (g.neg (φ a)) := by
  rw [← group_neg_add_rev g (φ b) (φ a), ← group_neg_add_rev g (φ a) (φ b),
      tally_hom_comm g φ hadd b a]

theorem balInt_universal_property {G : Type} (g : GroupStruct G) (φ : Aleph.GeneratedCounting.Tally → G)
    (h0 : φ .empty = g.zero) (hadd : ∀ a b, φ (tAdd a b) = g.add (φ a) (φ b)) :
    ∃ Φ : BalInt → G,
      (∀ x y, Φ (bAdd x y) = g.add (Φ x) (Φ y)) ∧
      (∀ n, Φ (embedTally n) = φ n) ∧
      (∀ Ψ : BalInt → G,
        (∀ x y, Ψ (bAdd x y) = g.add (Ψ x) (Ψ y)) →
        (∀ n, Ψ (embedTally n) = φ n) →
        ∀ z, Ψ z = Φ z) := by
  have hresp : ∀ p q : BalPair, balEquiv p q →
      g.add (φ p.1) (g.neg (φ p.2)) = g.add (φ q.1) (g.neg (φ q.2)) := by
    intro ⟨a, b⟩ ⟨c, d⟩ hab
    dsimp only [balEquiv] at hab
    have hφ : g.add (φ a) (φ d) = g.add (φ c) (φ b) := by
      rw [← hadd, ← hadd, hab]
    apply group_cancel_right g (z := φ d)
    apply group_cancel_right g (z := φ b)
    calc
      g.add (g.add (g.add (φ a) (g.neg (φ b))) (φ d)) (φ b)
          = g.add (g.add (φ a) (g.add (g.neg (φ b)) (φ d))) (φ b) := by rw [g.assoc (φ a) (g.neg (φ b)) (φ d)]
      _   = g.add (g.add (φ a) (g.add (φ d) (g.neg (φ b)))) (φ b) := by rw [← tally_hom_comm_neg g φ hadd d b]
      _   = g.add (g.add (g.add (φ a) (φ d)) (g.neg (φ b))) (φ b) := by rw [← g.assoc (φ a) (φ d) (g.neg (φ b))]
      _   = g.add (g.add (φ a) (φ d)) (g.add (g.neg (φ b)) (φ b)) := g.assoc _ _ _
      _   = g.add (φ a) (φ d) := by rw [g.neg_add, g.add_zero]
      _   = g.add (φ c) (φ b) := hφ
      _   = g.add (g.add (φ c) (g.add (g.neg (φ d)) (φ d))) (φ b) := by rw [g.neg_add, g.add_zero]
      _   = g.add (g.add (g.add (φ c) (g.neg (φ d))) (φ d)) (φ b) := by rw [← g.assoc (φ c) (g.neg (φ d)) (φ d)]
  let Φ : BalInt → G := Quotient.lift (fun p => g.add (φ p.1) (g.neg (φ p.2))) hresp
  have hΦadd : ∀ x y, Φ (bAdd x y) = g.add (Φ x) (Φ y) := by
    intro x y
    induction x using Quotient.ind with
    | _ px =>
      induction y using Quotient.ind with
      | _ py =>
        cases px with | mk a b =>
        cases py with | mk c d =>
        show g.add (φ (tAdd a c)) (g.neg (φ (tAdd b d))) =
             g.add (g.add (φ a) (g.neg (φ b))) (g.add (φ c) (g.neg (φ d)))
        rw [hadd a c, hadd b d, group_neg_add_rev g (φ b) (φ d)]
        calc
          g.add (g.add (φ a) (φ c)) (g.add (g.neg (φ d)) (g.neg (φ b)))
              = g.add (φ a) (g.add (φ c) (g.add (g.neg (φ d)) (g.neg (φ b)))) := g.assoc _ _ _
          _   = g.add (φ a) (g.add (φ c) (g.add (g.neg (φ b)) (g.neg (φ d)))) := by
                  rw [tally_hom_neg_comm_neg g φ hadd d b]
          _   = g.add (φ a) (g.add (g.add (φ c) (g.neg (φ b))) (g.neg (φ d))) := by
                  rw [← g.assoc (φ c) (g.neg (φ b)) (g.neg (φ d))]
          _   = g.add (φ a) (g.add (g.add (g.neg (φ b)) (φ c)) (g.neg (φ d))) := by
                  rw [tally_hom_comm_neg g φ hadd c b]
          _   = g.add (φ a) (g.add (g.neg (φ b)) (g.add (φ c) (g.neg (φ d)))) := by
                  rw [g.assoc (g.neg (φ b)) (φ c) (g.neg (φ d))]
          _   = g.add (g.add (φ a) (g.neg (φ b))) (g.add (φ c) (g.neg (φ d))) :=
                  (g.assoc _ _ _).symm
  have hΦemb : ∀ n, Φ (embedTally n) = φ n := by
    intro n
    show g.add (φ n) (g.neg (φ .empty)) = φ n
    rw [h0, group_neg_zero g, g.add_zero]
  have hΦzero : Φ bZero = g.zero := (hΦemb .empty).trans h0
  refine ⟨Φ, hΦadd, hΦemb, ?_⟩
  intro Ψ hΨadd hΨemb z
  have hΨzero : Ψ bZero = g.zero := (hΨemb .empty).trans h0
  have hΨneg : ∀ u, Ψ (bNeg u) = g.neg (Ψ u) := by
    intro u; apply group_neg_unique g; rw [← hΨadd, bAdd_neg_right, hΨzero]
  have hΦneg : ∀ u, Φ (bNeg u) = g.neg (Φ u) := by
    intro u; apply group_neg_unique g; rw [← hΦadd, bAdd_neg_right, hΦzero]
  obtain ⟨a, b, rfl⟩ := balInt_is_difference z
  rw [hΨadd, hΨneg, hΨemb, hΨemb, hΦadd, hΦneg, hΦemb, hΦemb]

/-! ### Normalized Signed Records (`SignedInt`), Derived `DecidableEq`, and Quadratic Obstruction -/

inductive SignedInt : Type where
  | zero : SignedInt
  | pos  : Aleph.GeneratedCounting.Tally → SignedInt
  | neg  : Aleph.GeneratedCounting.Tally → SignedInt
  deriving DecidableEq, Repr

def normalizePair : Aleph.GeneratedCounting.Tally → Aleph.GeneratedCounting.Tally → SignedInt
  | .empty, .empty => .zero
  | .extend a, .empty => .pos a
  | .empty, .extend b => .neg b
  | .extend a, .extend b => normalizePair a b

theorem normalizePair_add_cancel (a b k : Aleph.GeneratedCounting.Tally) :
    normalizePair (tAdd a k) (tAdd b k) = normalizePair a b := by
  induction k with
  | empty => rfl
  | extend k ih => rw [tAdd_extend_right, tAdd_extend_right]; exact ih

theorem normalizePair_respects {p q : BalPair} (h : balEquiv p q) :
    normalizePair p.1 p.2 = normalizePair q.1 q.2 := by
  obtain ⟨a, b⟩ := p
  obtain ⟨c, d⟩ := q
  dsimp only [balEquiv] at h
  calc
    normalizePair a b
        = normalizePair (tAdd a d) (tAdd b d) := (normalizePair_add_cancel a b d).symm
    _   = normalizePair (tAdd c b) (tAdd d b) := by rw [h, tAdd_comm b d]
    _   = normalizePair c d                   := normalizePair_add_cancel c d b

def balIntToSigned : BalInt → SignedInt :=
  Quotient.lift (fun p => normalizePair p.1 p.2) (fun _ _ h => normalizePair_respects h)

def signedToBalInt : SignedInt → BalInt
  | .zero  => bZero
  | .pos a => bMk (.extend a) .empty
  | .neg b => bMk .empty (.extend b)

theorem balIntToSigned_signedToBalInt (s : SignedInt) :
    balIntToSigned (signedToBalInt s) = s := by
  cases s <;> rfl

theorem signedToBalInt_normalizePair (a b : Aleph.GeneratedCounting.Tally) :
    signedToBalInt (normalizePair a b) = bMk a b := by
  induction a generalizing b with
  | empty => cases b <;> rfl
  | extend a ih =>
      cases b with
      | empty => rfl
      | extend b =>
          show signedToBalInt (normalizePair a b) = bMk (.extend a) (.extend b)
          rw [ih b]
          apply bMk_sound
          rw [tAdd_extend_right, tAdd_extend_left]

theorem signedToBalInt_balIntToSigned (z : BalInt) :
    signedToBalInt (balIntToSigned z) = z := by
  induction z using Quotient.ind with
  | _ p => cases p with | mk a b => exact signedToBalInt_normalizePair a b

instance : DecidableEq BalInt := fun x y =>
  if h : balIntToSigned x = balIntToSigned y then
    isTrue (by rw [← signedToBalInt_balIntToSigned x, ← signedToBalInt_balIntToSigned y, h])
  else
    isFalse (fun hxy => h (congrArg balIntToSigned hxy))

theorem balInt_ne_isApart : Aleph.Apartness.IsApart (fun x y : BalInt => x ≠ y) :=
  Aleph.Apartness.decidableEq_ne_isApart

/-- Every square in `BalInt` equals an embedded positive count (`x^2 ≥ 0`). -/
theorem bMul_self_eq_embedTally (x : BalInt) :
    ∃ m : Aleph.GeneratedCounting.Tally, bMul x x = embedTally m := by
  rw [← signedToBalInt_balIntToSigned x]
  cases balIntToSigned x with
  | zero => exact ⟨.empty, by rw [signedToBalInt, bMul_zero_right]; rfl⟩
  | pos a =>
      refine ⟨tMul (.extend a) (.extend a), ?_⟩
      exact (embedTally_mul (.extend a) (.extend a)).symm
  | neg b =>
      refine ⟨tMul (.extend b) (.extend b), ?_⟩
      show bMul (bNeg (embedTally (.extend b))) (bNeg (embedTally (.extend b))) =
           embedTally (tMul (.extend b) (.extend b))
      rw [bMul_neg_left, bMul_neg_right, bNeg_bNeg, embedTally_mul]

/-- Zero-product / integral-domain property on `BalInt`. -/
theorem balInt_mul_eq_zero_iff (x y : BalInt) :
    bMul x y = bZero ↔ x = bZero ∨ y = bZero := by
  constructor
  · intro h
    rw [← signedToBalInt_balIntToSigned x, ← signedToBalInt_balIntToSigned y] at h
    cases hx : balIntToSigned x with
    | zero => exact Or.inl (by rw [← signedToBalInt_balIntToSigned x, hx]; rfl)
    | pos a =>
      cases hy : balIntToSigned y with
      | zero => exact Or.inr (by rw [← signedToBalInt_balIntToSigned y, hy]; rfl)
      | pos c =>
        rw [hx, hy] at h
        have h' : embedTally (tMul (.extend a) (.extend c)) = embedTally .empty := by
          change bMul (embedTally (.extend a)) (embedTally (.extend c)) = bZero at h
          rwa [← embedTally_mul] at h
        have hm := (tMul_eq_empty_iff (.extend a) (.extend c)).mp (embedTally_inj h')
        cases hm with
        | inl h0 => exact False.elim (tally_sep a h0)
        | inr h0 => exact False.elim (tally_sep c h0)
      | neg d =>
        rw [hx, hy] at h
        have h' : bNeg (embedTally (tMul (.extend a) (.extend d))) = bZero := by
          change bMul (embedTally (.extend a)) (bNeg (embedTally (.extend d))) = bZero at h
          rwa [bMul_neg_right, ← embedTally_mul] at h
        have h0 : embedTally (tMul (.extend a) (.extend d)) = embedTally .empty := by
          have hb := congrArg bNeg h'
          rwa [bNeg_bNeg] at hb
        have hm := (tMul_eq_empty_iff (.extend a) (.extend d)).mp (embedTally_inj h0)
        cases hm with
        | inl ha => exact False.elim (tally_sep a ha)
        | inr hd => exact False.elim (tally_sep d hd)
    | neg b =>
      cases hy : balIntToSigned y with
      | zero => exact Or.inr (by rw [← signedToBalInt_balIntToSigned y, hy]; rfl)
      | pos c =>
        rw [hx, hy] at h
        have h' : bNeg (embedTally (tMul (.extend b) (.extend c))) = bZero := by
          change bMul (bNeg (embedTally (.extend b))) (embedTally (.extend c)) = bZero at h
          rwa [bMul_neg_left, ← embedTally_mul] at h
        have h0 : embedTally (tMul (.extend b) (.extend c)) = embedTally .empty := by
          have hb := congrArg bNeg h'
          rwa [bNeg_bNeg] at hb
        have hm := (tMul_eq_empty_iff (.extend b) (.extend c)).mp (embedTally_inj h0)
        cases hm with
        | inl hb => exact False.elim (tally_sep b hb)
        | inr hc => exact False.elim (tally_sep c hc)
      | neg d =>
        rw [hx, hy] at h
        have h0 : embedTally (tMul (.extend b) (.extend d)) = embedTally .empty := by
          change bMul (bNeg (embedTally (.extend b))) (bNeg (embedTally (.extend d))) = bZero at h
          rwa [bMul_neg_left, bMul_neg_right, bNeg_bNeg, ← embedTally_mul] at h
        have hm := (tMul_eq_empty_iff (.extend b) (.extend d)).mp (embedTally_inj h0)
        cases hm with
        | inl hb => exact False.elim (tally_sep b hb)
        | inr hd => exact False.elim (tally_sep d hd)
  · intro h
    cases h with
    | inl hx => rw [hx, bMul_zero_left]
    | inr hy => rw [hy, bMul_zero_right]

theorem bMul_self_eq_zero_iff (x : BalInt) : bMul x x = bZero ↔ x = bZero := by
  constructor
  · intro h
    cases (balInt_mul_eq_zero_iff x x).mp h with
    | inl hx => exact hx
    | inr hx => exact hx
  · intro hx; rw [hx, bMul_zero_left]

theorem balInt_sq_add_sq_eq_zero_iff (a b : BalInt) :
    bAdd (bMul a a) (bMul b b) = bZero ↔ a = bZero ∧ b = bZero := by
  constructor
  · intro h
    obtain ⟨ma, hma⟩ := bMul_self_eq_embedTally a
    obtain ⟨mb, hmb⟩ := bMul_self_eq_embedTally b
    rw [hma, hmb, ← embedTally_add] at h
    have ⟨hma0, hmb0⟩ := (tAdd_eq_empty_iff ma mb).mp (embedTally_inj h)
    rw [hma0] at hma
    rw [hmb0] at hmb
    exact ⟨(bMul_self_eq_zero_iff a).mp hma, (bMul_self_eq_zero_iff b).mp hmb⟩
  · intro ⟨ha, hb⟩
    rw [ha, hb, bMul_zero_left, bAdd_zero_right]

/-- **Concrete quadratic obstruction inside `BalInt`:**
`x^2 + 1 = 0` has NO solution in `BalInt` (driving the quadratic/complex extension `SnGauss`). -/
theorem balInt_no_sqrt_neg_one : ¬ ∃ x : BalInt, bAdd (bMul x x) bOne = bZero := by
  rintro ⟨x, hx⟩
  obtain ⟨m, hm⟩ := bMul_self_eq_embedTally x
  rw [hm] at hx
  have hExt : embedTally (.extend m) = embedTally .empty := by
    calc
      embedTally (.extend m) = embedTally (tAdd m tOne) := by rfl
      _ = bAdd (embedTally m) bOne := embedTally_add m tOne
      _ = bZero := hx
  exact tally_sep m (embedTally_inj hExt)

/-! ## 3.3 Derived Commutativity and Declared Demand Conditions (`B_Int`)

These are conditions within `TallyExtension`, not a globally minimal axiom system.
`I_inv` asserts existence of inverses. The sufficiency theorem below separately
requires a supplied inverse function `negE` and its two inverse laws; this file
does not extract that function from `I_inv` alone. Uniqueness in the accompanying
universal property is relative to the fixed embedding of `Aleph.GeneratedCounting.Tally`.
-/

structure TallyExtension where
  G        : Type
  zero     : G
  add      : G → G → G
  zero_add : ∀ x, add zero x = x
  add_zero : ∀ x, add x zero = x
  ι        : Aleph.GeneratedCounting.Tally → G

def I_assoc (E : TallyExtension) : Prop :=
  ∀ x y z : E.G, E.add (E.add x y) z = E.add x (E.add y z)
def I_inv (E : TallyExtension) : Prop :=
  ∀ x : E.G, ∃ y : E.G, E.add x y = E.zero ∧ E.add y x = E.zero
def I_hom (E : TallyExtension) : Prop :=
  E.ι .empty = E.zero ∧ ∀ a b : Aleph.GeneratedCounting.Tally, E.ι (tAdd a b) = E.add (E.ι a) (E.ι b)
def I_inj (E : TallyExtension) : Prop :=
  ∀ a b : Aleph.GeneratedCounting.Tally, E.ι a = E.ι b → a = b
def I_gen (E : TallyExtension) : Prop :=
  ∀ x : E.G, ∃ a b : Aleph.GeneratedCounting.Tally, ∃ y : E.G,
    E.add (E.ι b) y = E.zero ∧ E.add y (E.ι b) = E.zero ∧ x = E.add (E.ι a) y

theorem group_generated_by_tally_is_comm (E : TallyExtension)
    (hAssoc : I_assoc E) (hHom : I_hom E) (hGen : I_gen E) :
    ∀ x y : E.G, E.add x y = E.add y x := by
  have hCommI : ∀ a b : Aleph.GeneratedCounting.Tally, E.add (E.ι a) (E.ι b) = E.add (E.ι b) (E.ι a) := by
    intro a b; rw [← hHom.2 a b, tAdd_comm, hHom.2 b a]
  have hCancelL : ∀ {u v w w' : E.G},
      E.add w' w = E.zero → E.add w u = E.add w v → u = v := by
    intro u v w w' hww' h
    have h1 := congrArg (E.add w') h
    rw [← hAssoc, ← hAssoc, hww', E.zero_add, E.zero_add] at h1
    exact h1
  have hCancelR : ∀ {u v w w' : E.G},
      E.add w w' = E.zero → E.add u w = E.add v w → u = v := by
    intro u v w w' hww' h
    have h1 := congrArg (fun t => E.add t w') h
    rw [hAssoc, hAssoc, hww', E.add_zero, E.add_zero] at h1
    exact h1
  have hCommINeg : ∀ (a b : Aleph.GeneratedCounting.Tally) (yb : E.G),
      E.add (E.ι b) yb = E.zero → E.add yb (E.ι b) = E.zero →
      E.add (E.ι a) yb = E.add yb (E.ι a) := by
    intro a b yb h1 h2
    apply hCancelL (w := E.ι b) (w' := yb) h2
    apply hCancelR (w := E.ι b) (w' := yb) h1
    calc
      E.add (E.add (E.ι b) (E.add (E.ι a) yb)) (E.ι b)
          = E.add (E.ι b) (E.add (E.add (E.ι a) yb) (E.ι b)) := hAssoc _ _ _
      _   = E.add (E.ι b) (E.add (E.ι a) (E.add yb (E.ι b))) := by rw [hAssoc]
      _   = E.add (E.ι b) (E.ι a) := by rw [h2, E.add_zero]
      _   = E.add (E.ι a) (E.ι b) := hCommI b a
      _   = E.add (E.add (E.add (E.ι b) yb) (E.ι a)) (E.ι b) := by rw [h1, E.zero_add]
      _   = E.add (E.add (E.ι b) (E.add yb (E.ι a))) (E.ι b) := by rw [hAssoc (E.ι b) yb (E.ι a)]
  have hCommNegNeg : ∀ (b d : Aleph.GeneratedCounting.Tally) (yb yd : E.G),
      E.add (E.ι b) yb = E.zero → E.add yb (E.ι b) = E.zero →
      E.add (E.ι d) yd = E.zero → E.add yd (E.ι d) = E.zero →
      E.add yb yd = E.add yd yb := by
    intro b d yb yd hb1 hb2 hd1 hd2
    apply hCancelL (w := E.ι b) (w' := yb) hb2
    apply hCancelL (w := E.ι d) (w' := yd) hd2
    calc
      E.add (E.ι d) (E.add (E.ι b) (E.add yb yd))
          = E.add (E.ι d) (E.add (E.add (E.ι b) yb) yd) := by rw [← hAssoc (E.ι b) yb yd]
      _   = E.zero := by rw [hb1, E.zero_add, hd1]
      _   = E.add (E.ι b) (E.add (E.add (E.ι d) yd) yb) := by rw [hd1, E.zero_add, hb1]
      _   = E.add (E.ι b) (E.add (E.ι d) (E.add yd yb)) := by rw [hAssoc (E.ι d) yd yb]
      _   = E.add (E.add (E.ι b) (E.ι d)) (E.add yd yb) := (hAssoc _ _ _).symm
      _   = E.add (E.add (E.ι d) (E.ι b)) (E.add yd yb) := by rw [hCommI b d]
      _   = E.add (E.ι d) (E.add (E.ι b) (E.add yd yb)) := hAssoc _ _ _
  intro x y
  obtain ⟨a, b, yb, hb1, hb2, rfl⟩ := hGen x
  obtain ⟨c, d, yd, hd1, hd2, rfl⟩ := hGen y
  calc
    E.add (E.add (E.ι a) yb) (E.add (E.ι c) yd)
        = E.add (E.ι a) (E.add yb (E.add (E.ι c) yd)) := hAssoc _ _ _
    _   = E.add (E.ι a) (E.add (E.add yb (E.ι c)) yd) := by rw [← hAssoc yb (E.ι c) yd]
    _   = E.add (E.ι a) (E.add (E.add (E.ι c) yb) yd) := by rw [← hCommINeg c b yb hb1 hb2]
    _   = E.add (E.ι a) (E.add (E.ι c) (E.add yb yd)) := by rw [hAssoc (E.ι c) yb yd]
    _   = E.add (E.add (E.ι a) (E.ι c)) (E.add yb yd) := (hAssoc _ _ _).symm
    _   = E.add (E.add (E.ι c) (E.ι a)) (E.add yd yb) := by rw [hCommI a c, hCommNegNeg b d yb yd hb1 hb2 hd1 hd2]
    _   = E.add (E.ι c) (E.add (E.ι a) (E.add yd yb)) := hAssoc _ _ _
    _   = E.add (E.ι c) (E.add (E.add (E.ι a) yd) yb) := by rw [← hAssoc (E.ι a) yd yb]
    _   = E.add (E.ι c) (E.add (E.add yd (E.ι a)) yb) := by rw [hCommINeg a d yd hd1 hd2]
    _   = E.add (E.ι c) (E.add yd (E.add (E.ι a) yb)) := by rw [hAssoc yd (E.ι a) yb]
    _   = E.add (E.add (E.ι c) yd) (E.add (E.ι a) yb) := (hAssoc _ _ _).symm

theorem bInt_sufficient (E : TallyExtension) (negE : E.G → E.G)
    (hAssoc : I_assoc E)
    (hNegR : ∀ x, E.add x (negE x) = E.zero)
    (hNegL : ∀ x, E.add (negE x) x = E.zero)
    (hHom : I_hom E) (hInj : I_inj E) (hGen : I_gen E) :
    ∃ Φ : BalInt → E.G,
      (∀ x y, Φ (bAdd x y) = E.add (Φ x) (Φ y)) ∧
      (∀ n, Φ (embedTally n) = E.ι n) ∧
      (∀ x y, Φ x = Φ y → x = y) ∧
      (∀ g : E.G, ∃ z : BalInt, Φ z = g) := by
  let grp : GroupStruct E.G :=
    { zero := E.zero, add := E.add, neg := negE,
      zero_add := E.zero_add, add_zero := E.add_zero,
      assoc := hAssoc, add_neg := hNegR, neg_add := hNegL }
  obtain ⟨Φ, hΦadd, hΦemb, _⟩ := balInt_universal_property grp E.ι hHom.1 hHom.2
  have hΦzero : Φ bZero = E.zero := (hΦemb .empty).trans hHom.1
  have hΦneg : ∀ u, Φ (bNeg u) = negE (Φ u) := by
    intro u; apply group_neg_unique grp; rw [← hΦadd, bAdd_neg_right, hΦzero]
  refine ⟨Φ, hΦadd, hΦemb, ?_, ?_⟩
  · intro x y hxy
    induction x using Quotient.ind with
    | _ px =>
      induction y using Quotient.ind with
      | _ py =>
        cases px with | mk a b =>
        cases py with | mk c d =>
        have ha : bMk a b = bAdd (embedTally a) (bNeg (embedTally b)) :=
          bMk_sound (by rw [tAdd_empty_right, tAdd_empty_left])
        have hc : bMk c d = bAdd (embedTally c) (bNeg (embedTally d)) :=
          bMk_sound (by rw [tAdd_empty_right, tAdd_empty_left])
        have h1 : Φ (bAdd (embedTally a) (bNeg (embedTally b))) =
                  Φ (bAdd (embedTally c) (bNeg (embedTally d))) := by
          rw [← ha, ← hc]; exact hxy
        have h2 : Φ (embedTally (tAdd a d)) = Φ (embedTally (tAdd c b)) := by
          rw [embedTally_add, embedTally_add, hΦadd, hΦadd, hΦemb, hΦemb, hΦemb, hΦemb]
          rw [hΦadd, hΦadd, hΦneg, hΦneg, hΦemb, hΦemb, hΦemb, hΦemb] at h1
          have hcomm := group_generated_by_tally_is_comm E hAssoc hHom hGen
          have hstep := congrArg (fun u => E.add (E.add u (E.ι b)) (E.ι d)) h1
          calc
            E.add (E.ι a) (E.ι d)
                = E.add (E.add (E.ι a) (E.add (negE (E.ι b)) (E.ι b))) (E.ι d) := by rw [hNegL, E.add_zero]
            _   = E.add (E.add (E.add (E.ι a) (negE (E.ι b))) (E.ι b)) (E.ι d) := by rw [← hAssoc (E.ι a) (negE (E.ι b)) (E.ι b)]
            _   = E.add (E.add (E.add (E.ι c) (negE (E.ι d))) (E.ι b)) (E.ι d) := hstep
            _   = E.add (E.add (E.add (E.ι c) (negE (E.ι d))) (E.ι d)) (E.ι b) := by rw [hAssoc, hcomm (E.ι b) (E.ι d), ← hAssoc]
            _   = E.add (E.add (E.ι c) (E.add (negE (E.ι d)) (E.ι d))) (E.ι b) := by rw [hAssoc (E.ι c) (negE (E.ι d)) (E.ι d)]
            _   = E.add (E.ι c) (E.ι b) := by rw [hNegL, E.add_zero]
        rw [hΦemb, hΦemb] at h2
        exact bMk_sound (hInj (tAdd a d) (tAdd c b) h2)
  · intro gVal
    obtain ⟨a, b, yb, hb1, _, rfl⟩ := hGen gVal
    have hyb : yb = negE (E.ι b) := group_neg_unique grp hb1
    refine ⟨bAdd (embedTally a) (bNeg (embedTally b)), ?_⟩
    rw [hΦadd, hΦneg, hΦemb, hΦemb, ← hyb]

def tallyParity : Aleph.GeneratedCounting.Tally → Bool
  | .empty => false
  | .extend n => !(tallyParity n)

theorem tallyParity_add (a b : Aleph.GeneratedCounting.Tally) :
    tallyParity (tAdd a b) = xor (tallyParity a) (tallyParity b) := by
  induction b with
  | empty => rw [tAdd_empty_right]; cases tallyParity a <;> rfl
  | extend b ih => rw [tAdd_extend_right]; dsimp only [tallyParity]; rw [ih]; cases tallyParity a <;> cases tallyParity b <;> rfl

def cmIntZ2 : TallyExtension where
  G := Bool
  zero := false
  add := xor
  zero_add := fun x => by cases x <;> rfl
  add_zero := fun x => by cases x <;> rfl
  ι := tallyParity

theorem cm_int_drop_inj_z2 :
    I_assoc cmIntZ2 ∧ I_inv cmIntZ2 ∧ I_hom cmIntZ2 ∧ ¬ I_inj cmIntZ2 ∧ I_gen cmIntZ2 := by
  refine ⟨?_, ?_, ⟨rfl, tallyParity_add⟩, ?_, ?_⟩
  · intro x y z; cases x <;> cases y <;> cases z <;> rfl
  · intro x; exact ⟨x, by cases x <;> rfl, by cases x <;> rfl⟩
  · intro hInj; exact Aleph.GeneratedCounting.Tally.noConfusion (hInj tZero tTwo rfl)
  · intro x
    cases x with
    | false => exact ⟨tZero, tZero, false, rfl, rfl, rfl⟩
    | true  => exact ⟨tOne, tZero, false, rfl, rfl, rfl⟩

def fin3Add (x y : Fin 3) : Fin 3 := ⟨(x.val + y.val) % 3, Nat.mod_lt _ (by decide)⟩
def fin3Neg (x : Fin 3) : Fin 3 := ⟨(3 - x.val) % 3, Nat.mod_lt _ (by decide)⟩

def tallyMod3 : Aleph.GeneratedCounting.Tally → Fin 3
  | .empty    => ⟨0, by decide⟩
  | .extend n => fin3Add (tallyMod3 n) ⟨1, by decide⟩

theorem tallyMod3_add (a b : Aleph.GeneratedCounting.Tally) :
    tallyMod3 (tAdd a b) = fin3Add (tallyMod3 a) (tallyMod3 b) := by
  induction b with
  | empty =>
      rw [tAdd_empty_right]
      cases h : tallyMod3 a with
      | mk v hv => apply Fin.ext; dsimp only [fin3Add, tallyMod3]; omega
  | extend b ih =>
      rw [tAdd_extend_right]; dsimp only [tallyMod3]; rw [ih]
      cases tallyMod3 a with | mk va hva => cases tallyMod3 b with | mk vb hvb =>
      apply Fin.ext; dsimp only [fin3Add]; omega

def cmIntZ3 : TallyExtension where
  G := Fin 3
  zero := ⟨0, by decide⟩
  add := fin3Add
  zero_add := fun x => by cases x; apply Fin.ext; dsimp only [fin3Add]; omega
  add_zero := fun x => by cases x; apply Fin.ext; dsimp only [fin3Add]; omega
  ι := tallyMod3

theorem cm_int_drop_inj_z3 :
    I_assoc cmIntZ3 ∧ I_inv cmIntZ3 ∧ I_hom cmIntZ3 ∧ ¬ I_inj cmIntZ3 ∧ I_gen cmIntZ3 := by
  refine ⟨?_, ?_, ⟨rfl, tallyMod3_add⟩, ?_, ?_⟩
  · intro x y z
    cases x with | mk vx _ => cases y with | mk vy _ => cases z with | mk vz _ =>
    apply Fin.ext; dsimp only [cmIntZ3, fin3Add]; omega
  · intro x
    refine ⟨fin3Neg x, ?_, ?_⟩ <;>
      (cases x; apply Fin.ext; dsimp only [cmIntZ3, fin3Add, fin3Neg]; omega)
  · intro hInj; exact Aleph.GeneratedCounting.Tally.noConfusion (hInj tZero tThree rfl)
  · intro x
    cases x with | mk v hv =>
      match v, hv with
      | 0, _ => exact ⟨tZero, tZero, ⟨0, by decide⟩, rfl, rfl, rfl⟩
      | 1, _ => exact ⟨tOne, tZero, ⟨0, by decide⟩, rfl, rfl, rfl⟩
      | 2, _ => exact ⟨tTwo, tZero, ⟨0, by decide⟩, rfl, rfl, rfl⟩

def cmIntTally : TallyExtension where
  G := Aleph.GeneratedCounting.Tally
  zero := .empty
  add := tAdd
  zero_add := tAdd_empty_left
  add_zero := tAdd_empty_right
  ι := id

theorem cm_int_drop_inv_tally :
    I_assoc cmIntTally ∧ ¬ I_inv cmIntTally ∧ I_hom cmIntTally ∧ I_inj cmIntTally ∧ I_gen cmIntTally := by
  refine ⟨tAdd_assoc, ?_, ⟨rfl, fun _ _ => rfl⟩, fun _ _ h => h, ?_⟩
  · intro hInv; obtain ⟨y, hy, _⟩ := hInv tOne; exact tally_no_neg_one ⟨y, hy⟩
  · intro x; exact ⟨x, .empty, .empty, rfl, rfl, rfl⟩

def cmIntExtraGen : TallyExtension where
  G := BalInt × Bool
  zero := (bZero, false)
  add := fun p q => (bAdd p.1 q.1, xor p.2 q.2)
  zero_add := fun ⟨a, b⟩ => Prod.ext (bAdd_zero_left a) (by cases b <;> rfl)
  add_zero := fun ⟨a, b⟩ => Prod.ext (bAdd_zero_right a) (by cases b <;> rfl)
  ι := fun n => (embedTally n, false)

theorem cm_int_drop_gen_extra :
    I_assoc cmIntExtraGen ∧ I_inv cmIntExtraGen ∧ I_hom cmIntExtraGen ∧
    I_inj cmIntExtraGen ∧ ¬ I_gen cmIntExtraGen := by
  refine ⟨?_, ?_, ⟨rfl, fun _ _ => rfl⟩, fun _ _ h => embedTally_inj (congrArg Prod.fst h), ?_⟩
  · intro ⟨a1, b1⟩ ⟨a2, b2⟩ ⟨a3, b3⟩
    exact Prod.ext (bAdd_assoc a1 a2 a3) (by cases b1 <;> cases b2 <;> cases b3 <;> rfl)
  · intro ⟨a, b⟩
    refine ⟨(bNeg a, b), Prod.ext (bAdd_neg_right a) (by cases b <;> rfl),
                         Prod.ext (bAdd_neg_left a) (by cases b <;> rfl)⟩
  · intro hGen
    obtain ⟨_, _, ⟨_, yb⟩, h1, _, hEq⟩ := hGen (bZero, true)
    have hyb : yb = false := by
      have hs := congrArg Prod.snd h1
      cases yb <;> simp [cmIntExtraGen] at hs ⊢
    have htrue := congrArg Prod.snd hEq
    rw [hyb] at htrue
    exact Bool.noConfusion htrue

def cmIntShifted : TallyExtension where
  G := BalInt
  zero := bZero
  add := bAdd
  zero_add := bAdd_zero_left
  add_zero := bAdd_zero_right
  ι := fun n => embedTally (.extend n)

theorem cm_int_drop_hom_shifted :
    I_assoc cmIntShifted ∧ I_inv cmIntShifted ∧ ¬ I_hom cmIntShifted ∧
    I_inj cmIntShifted ∧ I_gen cmIntShifted := by
  refine ⟨bAdd_assoc, fun x => ⟨bNeg x, bAdd_neg_right x, bAdd_neg_left x⟩, ?_, ?_, ?_⟩
  · intro ⟨h0, _⟩; exact tally_sep .empty (embedTally_inj h0)
  · intro _ _ h; exact tally_inj (embedTally_inj h)
  · intro x
    obtain ⟨a, b, rfl⟩ := balInt_is_difference x
    refine ⟨a, b, bNeg (embedTally (.extend b)),
            bAdd_neg_right (embedTally (.extend b)),
            bAdd_neg_left (embedTally (.extend b)), ?_⟩
    show bAdd (embedTally a) (bNeg (embedTally b)) =
         bAdd (embedTally (.extend a)) (bNeg (embedTally (.extend b)))
    apply bMk_sound
    rw [tAdd_empty_right, tAdd_empty_right, tAdd_empty_left, tAdd_empty_left,
        tAdd_extend_right, tAdd_extend_left]

def bAddTweaked (x y : BalInt) : BalInt :=
  if x = bNegOne ∧ y = bNegOne then bMk .empty tThree else bAdd x y

theorem bAddTweaked_nonneg_left (a : Aleph.GeneratedCounting.Tally) (y : BalInt) :
    bAddTweaked (embedTally a) y = bAdd (embedTally a) y := by
  dsimp only [bAddTweaked]
  split
  · rename_i h; have h1 := congrArg balIntToSigned h.1; cases a <;> cases h1
  · rfl

theorem bAddTweaked_zero_right (x : BalInt) : bAddTweaked x bZero = x := by
  dsimp only [bAddTweaked]
  split
  · rename_i h; have h2 := congrArg balIntToSigned h.2; cases h2
  · exact bAdd_zero_right x

def cmIntNonAssoc : TallyExtension where
  G := BalInt
  zero := bZero
  add := bAddTweaked
  zero_add := fun x => by rw [← embedTally_zero, bAddTweaked_nonneg_left, embedTally_zero, bAdd_zero_left]
  add_zero := bAddTweaked_zero_right
  ι := embedTally

theorem cm_int_drop_assoc_loop :
    ¬ I_assoc cmIntNonAssoc ∧ I_inv cmIntNonAssoc ∧ I_hom cmIntNonAssoc ∧
    I_inj cmIntNonAssoc ∧ I_gen cmIntNonAssoc := by
  refine ⟨?_, ?_, ⟨rfl, fun a b => (bAddTweaked_nonneg_left a (embedTally b)).symm⟩,
          fun _ _ => embedTally_inj, ?_⟩
  · intro hAssoc
    have h := hAssoc bNegOne bNegOne bOne
    have hL : bAddTweaked (bAddTweaked bNegOne bNegOne) bOne = bMk .empty tTwo := by
      have h1 : bAddTweaked bNegOne bNegOne = bMk .empty tThree := by simp [bAddTweaked]
      rw [h1]; dsimp only [bAddTweaked]
      split
      · rename_i hc; have h2 := congrArg balIntToSigned hc.2; cases h2
      · exact bMk_sound rfl
    have hR : bAddTweaked bNegOne (bAddTweaked bNegOne bOne) = bNegOne := by
      have h1 : bAddTweaked bNegOne bOne = bZero := by
        dsimp only [bAddTweaked]; split
        · rename_i hc; have h2 := congrArg balIntToSigned hc.2; cases h2
        · exact bMk_sound rfl
      rw [h1, bAddTweaked_zero_right]
    change bAddTweaked (bAddTweaked bNegOne bNegOne) bOne =
           bAddTweaked bNegOne (bAddTweaked bNegOne bOne) at h
    rw [hL, hR] at h
    cases congrArg balIntToSigned h
  · intro x
    refine ⟨bNeg x, ?_, ?_⟩
    · change bAddTweaked x (bNeg x) = bZero; dsimp only [bAddTweaked]; split
      · rename_i hc; have hx := hc.1; have hnx := hc.2; rw [hx] at hnx; cases congrArg balIntToSigned hnx
      · exact bAdd_neg_right x
    · change bAddTweaked (bNeg x) x = bZero; dsimp only [bAddTweaked]; split
      · rename_i hc; have hx := hc.2; have hnx := hc.1; rw [hx] at hnx; cases congrArg balIntToSigned hnx
      · exact bAdd_neg_left x
  · intro x
    obtain ⟨a, b, rfl⟩ := balInt_is_difference x
    refine ⟨a, b, bNeg (embedTally b), ?_, ?_, ?_⟩
    · show bAddTweaked (embedTally b) (bNeg (embedTally b)) = bZero
      rw [bAddTweaked_nonneg_left]; exact bAdd_neg_right _
    · show bAddTweaked (bNeg (embedTally b)) (embedTally b) = bZero
      dsimp only [bAddTweaked]; split
      · rename_i hc; have hs := congrArg balIntToSigned hc.2; cases b <;> cases hs
      · exact bAdd_neg_left _
    · exact (bAddTweaked_nonneg_left a (bNeg (embedTally b))).symm

/-! ## 3.4 Explicit Integer Encodings and Finite-Range Accounting

The signed encoding uses three glyph types; the paired encoding uses two.
Their injectivity is proved. Absence of a negative balance from the `Aleph.GeneratedCounting.Tally`
image is a semantic obstruction, not a lower bound against all encodings over
an unchanged alphabet. Any exact fresh-glyph minimum needs a declared rival
class of grammars/readers in addition to these constructions.
-/

inductive SignedUnaryGlyph where
  | mark  : SignedUnaryGlyph
  | delim : SignedUnaryGlyph
  | minus : SignedUnaryGlyph
  deriving DecidableEq, Repr

def encodePosUnary : Aleph.GeneratedCounting.Tally → List SignedUnaryGlyph
  | .empty    => [.delim]
  | .extend n => .mark :: encodePosUnary n

theorem encodePosUnary_inj : ∀ m n : Aleph.GeneratedCounting.Tally, encodePosUnary m = encodePosUnary n → m = n
  | .empty, .empty, _ => rfl
  | .empty, .extend _, h => by cases h
  | .extend _, .empty, h => by cases h
  | .extend m, .extend n, h =>
      congrArg Aleph.GeneratedCounting.Tally.extend (encodePosUnary_inj m n (List.cons.inj h).2)

theorem encodePosUnary_prefix_free :
    ∀ m n : Aleph.GeneratedCounting.Tally, ∀ r₁ r₂ : List SignedUnaryGlyph,
      encodePosUnary m ++ r₁ = encodePosUnary n ++ r₂ → m = n ∧ r₁ = r₂
  | .empty, .empty, _, _, h => by
      simp only [encodePosUnary, List.cons_append, List.nil_append] at h
      exact ⟨rfl, (List.cons.inj h).2⟩
  | .empty, .extend _, _, _, h => by
      simp only [encodePosUnary, List.cons_append, List.nil_append] at h; cases h
  | .extend _, .empty, _, _, h => by
      simp only [encodePosUnary, List.cons_append, List.nil_append] at h; cases h
  | .extend m, .extend n, r₁, r₂, h => by
      simp only [encodePosUnary, List.cons_append] at h
      have ⟨hmn, hr⟩ := encodePosUnary_prefix_free m n r₁ r₂ (List.cons.inj h).2
      exact ⟨congrArg Aleph.GeneratedCounting.Tally.extend hmn, hr⟩

def encodeSignedUnaryAux : SignedInt → List SignedUnaryGlyph
  | .zero  => [.delim]
  | .pos n => .mark :: encodePosUnary n
  | .neg n => .minus :: .mark :: encodePosUnary n

def encodeSignedUnary (z : BalInt) : List SignedUnaryGlyph :=
  encodeSignedUnaryAux (balIntToSigned z)

theorem encodeSignedUnaryAux_inj : ∀ s₁ s₂ : SignedInt,
    encodeSignedUnaryAux s₁ = encodeSignedUnaryAux s₂ → s₁ = s₂
  | .zero, .zero, _ => rfl
  | .zero, .pos _, h => by cases h
  | .zero, .neg _, h => by cases h
  | .pos _, .zero, h => by cases h
  | .pos a, .pos b, h => congrArg SignedInt.pos (encodePosUnary_inj a b (List.cons.inj h).2)
  | .pos _, .neg _, h => by cases h
  | .neg _, .zero, h => by cases h
  | .neg _, .pos _, h => by cases h
  | .neg a, .neg b, h =>
      congrArg SignedInt.neg (encodePosUnary_inj a b (List.cons.inj (List.cons.inj h).2).2)

theorem encodeSignedUnaryAux_prefix_free :
    ∀ s₁ s₂ : SignedInt, ∀ r₁ r₂ : List SignedUnaryGlyph,
      encodeSignedUnaryAux s₁ ++ r₁ = encodeSignedUnaryAux s₂ ++ r₂ → s₁ = s₂ ∧ r₁ = r₂
  | .zero, .zero, _, _, h => by
      simp only [encodeSignedUnaryAux, List.cons_append, List.nil_append] at h
      exact ⟨rfl, (List.cons.inj h).2⟩
  | .zero, .pos _, _, _, h => by simp only [encodeSignedUnaryAux, List.cons_append, List.nil_append] at h; cases h
  | .zero, .neg _, _, _, h => by simp only [encodeSignedUnaryAux, List.cons_append, List.nil_append] at h; cases h
  | .pos _, .zero, _, _, h => by simp only [encodeSignedUnaryAux, List.cons_append, List.nil_append] at h; cases h
  | .pos a, .pos b, r₁, r₂, h => by
      simp only [encodeSignedUnaryAux, List.cons_append] at h
      have ⟨hab, hr⟩ := encodePosUnary_prefix_free a b r₁ r₂ (List.cons.inj h).2
      exact ⟨congrArg SignedInt.pos hab, hr⟩
  | .pos _, .neg _, _, _, h => by simp only [encodeSignedUnaryAux, List.cons_append] at h; cases h
  | .neg _, .zero, _, _, h => by simp only [encodeSignedUnaryAux, List.cons_append, List.nil_append] at h; cases h
  | .neg _, .pos _, _, _, h => by simp only [encodeSignedUnaryAux, List.cons_append] at h; cases h
  | .neg a, .neg b, r₁, r₂, h => by
      simp only [encodeSignedUnaryAux, List.cons_append] at h
      have ⟨hab, hr⟩ := encodePosUnary_prefix_free a b r₁ r₂ (List.cons.inj (List.cons.inj h).2).2
      exact ⟨congrArg SignedInt.neg hab, hr⟩

theorem encodeSignedUnary_inj (x y : BalInt)
    (h : encodeSignedUnary x = encodeSignedUnary y) : x = y := by
  have hs := encodeSignedUnaryAux_inj (balIntToSigned x) (balIntToSigned y) h
  rw [← signedToBalInt_balIntToSigned x, ← signedToBalInt_balIntToSigned y, hs]

/-- Minus one is absent from the old value image. This is not a lower bound over all encoders. -/
theorem neg_one_not_in_tally_image :
    ¬ ∃ n : Aleph.GeneratedCounting.Tally, embedTally n = bNegOne := by
  intro ⟨n, hn⟩
  cases n <;> cases congrArg balIntToSigned hn

def encodePairUnaryAux : SignedInt → List UnaryGlyph
  | .zero  => encodeUnary .empty ++ encodeUnary .empty
  | .pos a => encodeUnary (.extend a) ++ encodeUnary .empty
  | .neg b => encodeUnary .empty ++ encodeUnary (.extend b)

def encodePairUnary (z : BalInt) : List UnaryGlyph :=
  encodePairUnaryAux (balIntToSigned z)

theorem encodePairUnaryAux_prefix_free :
    ∀ s₁ s₂ : SignedInt, ∀ r₁ r₂ : List UnaryGlyph,
      encodePairUnaryAux s₁ ++ r₁ = encodePairUnaryAux s₂ ++ r₂ → s₁ = s₂ ∧ r₁ = r₂
  | .zero, .zero, r₁, r₂, h => by
      simp only [encodePairUnaryAux, List.append_assoc] at h
      have ⟨_, h2⟩ := encodeUnary_prefix_free .empty .empty _ _ h
      have ⟨_, h3⟩ := encodeUnary_prefix_free .empty .empty r₁ r₂ h2
      exact ⟨rfl, h3⟩
  | .zero, .pos a, _, _, h => by
      simp only [encodePairUnaryAux, List.append_assoc] at h
      have ⟨h1, _⟩ := encodeUnary_prefix_free .empty (.extend a) _ _ h
      cases h1
  | .zero, .neg b, _, _, h => by
      simp only [encodePairUnaryAux, List.append_assoc] at h
      have ⟨_, h2⟩ := encodeUnary_prefix_free .empty .empty _ _ h
      have ⟨h3, _⟩ := encodeUnary_prefix_free .empty (.extend b) _ _ h2
      cases h3
  | .pos a, .zero, _, _, h => by
      simp only [encodePairUnaryAux, List.append_assoc] at h
      have ⟨h1, _⟩ := encodeUnary_prefix_free (.extend a) .empty _ _ h
      cases h1
  | .pos a, .pos b, r₁, r₂, h => by
      simp only [encodePairUnaryAux, List.append_assoc] at h
      have ⟨h1, h2⟩ := encodeUnary_prefix_free (.extend a) (.extend b) _ _ h
      have ⟨_, h3⟩ := encodeUnary_prefix_free .empty .empty r₁ r₂ h2
      exact ⟨congrArg SignedInt.pos (tally_inj h1), h3⟩
  | .pos a, .neg b, _, _, h => by
      simp only [encodePairUnaryAux, List.append_assoc] at h
      have ⟨h1, _⟩ := encodeUnary_prefix_free (.extend a) .empty _ _ h
      cases h1
  | .neg a, .zero, _, _, h => by
      simp only [encodePairUnaryAux, List.append_assoc] at h
      have ⟨_, h2⟩ := encodeUnary_prefix_free .empty .empty _ _ h
      have ⟨h3, _⟩ := encodeUnary_prefix_free (.extend a) .empty _ _ h2
      cases h3
  | .neg a, .pos b, _, _, h => by
      simp only [encodePairUnaryAux, List.append_assoc] at h
      have ⟨h1, _⟩ := encodeUnary_prefix_free .empty (.extend b) _ _ h
      cases h1
  | .neg a, .neg b, r₁, r₂, h => by
      simp only [encodePairUnaryAux, List.append_assoc] at h
      have ⟨_, h2⟩ := encodeUnary_prefix_free .empty .empty _ _ h
      have ⟨h3, h4⟩ := encodeUnary_prefix_free (.extend a) (.extend b) r₁ r₂ h2
      exact ⟨congrArg SignedInt.neg (tally_inj h3), h4⟩

theorem encodePairUnary_inj (x y : BalInt)
    (h : encodePairUnary x = encodePairUnary y) : x = y := by
  have hApp : encodePairUnaryAux (balIntToSigned x) ++ [] =
              encodePairUnaryAux (balIntToSigned y) ++ [] := by simpa [encodePairUnary] using h
  have hs := (encodePairUnaryAux_prefix_free _ _ [] [] hApp).1
  rw [← signedToBalInt_balIntToSigned x, ← signedToBalInt_balIntToSigned y, hs]

def symmetricRange (M : Nat) (i : Fin (2 * M + 1)) : BalInt :=
  if i.val ≤ M then
    bMk (natToTally i.val) .empty
  else
    bMk .empty (natToTally (i.val - M))

theorem symmetricRange_inj (M : Nat) (i j : Fin (2 * M + 1))
    (h : symmetricRange M i = symmetricRange M j) : i = j := by
  unfold symmetricRange at h
  split at h <;> split at h
  · exact Fin.ext (natToTally_inj i.val j.val (embedTally_inj h))
  · rename_i hi hj
    have heq : balEquiv (natToTally i.val, .empty) (.empty, natToTally (j.val - M)) := Quotient.exact h
    dsimp only [balEquiv] at heq; rw [tAdd_empty_left] at heq
    cases hjSub : j.val - M with
    | zero => omega
    | succ k => rw [hjSub] at heq; exact False.elim (tally_sep _ heq)
  · rename_i hi hj
    have heq : balEquiv (.empty, natToTally (i.val - M)) (natToTally j.val, .empty) := Quotient.exact h
    dsimp only [balEquiv] at heq; rw [tAdd_empty_left] at heq
    cases hiSub : i.val - M with
    | zero => omega
    | succ k => rw [hiSub] at heq; exact False.elim (tally_sep _ heq.symm)
  · rename_i hi hj
    have heq : balEquiv (.empty, natToTally (i.val - M)) (.empty, natToTally (j.val - M)) := Quotient.exact h
    dsimp only [balEquiv] at heq; rw [tAdd_empty_left, tAdd_empty_left] at heq
    have hsub := natToTally_inj (j.val - M) (i.val - M) heq
    exact Fin.ext (by omega)

/-! ## 3.5 Post-construction comparison with conventional `Int` -/

def balIntToInt : BalInt → Int :=
  Quotient.lift
    (fun p => (tallyToNat p.1 : Int) - (tallyToNat p.2 : Int))
    (fun ⟨a, b⟩ ⟨c, d⟩ h => by
      dsimp only
      have h' : tAdd a d = tAdd c b := h
      have hn : tallyToNat a + tallyToNat d = tallyToNat c + tallyToNat b := by
        rw [← tallyToNat_add, ← tallyToNat_add, h']
      omega)

def intToBalInt : Int → BalInt
  | Int.ofNat n   => bMk (natToTally n) .empty
  | Int.negSucc n => bMk .empty (natToTally (n + 1))

theorem balIntToInt_intToBalInt (k : Int) : balIntToInt (intToBalInt k) = k := by
  cases k with
  | ofNat n =>
      show (tallyToNat (natToTally n) : Int) - (tallyToNat .empty : Int) = Int.ofNat n
      rw [tallyToNat_natToTally]; show (n : Int) - 0 = (n : Int); omega
  | negSucc n =>
      show (tallyToNat .empty : Int) - (tallyToNat (natToTally (n + 1)) : Int) = Int.negSucc n
      rw [tallyToNat_natToTally]; show (0 : Int) - ((n + 1 : Nat) : Int) = Int.negSucc n; omega

theorem intToBalInt_balIntToInt (z : BalInt) : intToBalInt (balIntToInt z) = z := by
  induction z using Quotient.ind with
  | _ p =>
    cases p with | mk a b =>
    show intToBalInt ((tallyToNat a : Int) - (tallyToNat b : Int)) = bMk a b
    cases h : ((tallyToNat a : Int) - (tallyToNat b : Int)) with
    | ofNat n =>
        show bMk (natToTally n) .empty = bMk a b
        apply bMk_sound
        have h' : (tallyToNat a : Int) - (tallyToNat b : Int) = (n : Int) := h
        have hn : n + tallyToNat b = tallyToNat a := by omega
        have ht : tAdd (natToTally n) b = a := by
          rw [← natToTally_tallyToNat (tAdd (natToTally n) b),
              tallyToNat_add, tallyToNat_natToTally, hn, natToTally_tallyToNat]
        rw [tAdd_empty_right]; exact ht
    | negSucc n =>
        show bMk .empty (natToTally (n + 1)) = bMk a b
        apply bMk_sound
        have h' : (tallyToNat a : Int) - (tallyToNat b : Int) = -((n + 1 : Nat) : Int) := h
        have hn : tallyToNat a + (n + 1) = tallyToNat b := by omega
        have ht : tAdd a (natToTally (n + 1)) = b := by
          rw [← natToTally_tallyToNat (tAdd a (natToTally (n + 1))),
              tallyToNat_add, tallyToNat_natToTally, hn, natToTally_tallyToNat]
        rw [tAdd_empty_left]; exact ht.symm

theorem balIntToInt_add (x y : BalInt) :
    balIntToInt (bAdd x y) = balIntToInt x + balIntToInt y := by
  induction x using Quotient.ind with
  | _ px => induction y using Quotient.ind with
    | _ py =>
      cases px with | mk a b => cases py with | mk c d =>
      show (tallyToNat (tAdd a c) : Int) - (tallyToNat (tAdd b d) : Int) =
           ((tallyToNat a : Int) - (tallyToNat b : Int)) +
           ((tallyToNat c : Int) - (tallyToNat d : Int))
      rw [tallyToNat_add, tallyToNat_add]; omega

theorem balIntToInt_neg (x : BalInt) :
    balIntToInt (bNeg x) = - balIntToInt x := by
  induction x using Quotient.ind with
  | _ p => cases p with | mk a b =>
    show (tallyToNat b : Int) - (tallyToNat a : Int) = - ((tallyToNat a : Int) - (tallyToNat b : Int))
    omega

theorem balIntToInt_mul (x y : BalInt) :
    balIntToInt (bMul x y) = balIntToInt x * balIntToInt y := by
  induction x using Quotient.ind with
  | _ px => induction y using Quotient.ind with
    | _ py =>
      cases px with | mk a b => cases py with | mk c d =>
      show (tallyToNat (tAdd (tMul a c) (tMul b d)) : Int) -
           (tallyToNat (tAdd (tMul a d) (tMul b c)) : Int) =
           ((tallyToNat a : Int) - (tallyToNat b : Int)) *
           ((tallyToNat c : Int) - (tallyToNat d : Int))
      rw [tallyToNat_add, tallyToNat_add, tallyToNat_mul, tallyToNat_mul, tallyToNat_mul, tallyToNat_mul]
      rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
      simp only [Int.natCast_add, Int.natCast_mul]
      omega

theorem balIntToInt_embed (n : Aleph.GeneratedCounting.Tally) :
    balIntToInt (embedTally n) = (tallyToNat n : Int) := by
  show (tallyToNat n : Int) - 0 = (tallyToNat n : Int); omega

theorem balInt_iso_int :
    (∀ k : Int, balIntToInt (intToBalInt k) = k) ∧
    (∀ z : BalInt, intToBalInt (balIntToInt z) = z) ∧
    (balIntToInt bZero = 0) ∧
    (balIntToInt bOne = 1) ∧
    (∀ x y : BalInt, balIntToInt (bAdd x y) = balIntToInt x + balIntToInt y) ∧
    (∀ x : BalInt, balIntToInt (bNeg x) = - balIntToInt x) ∧
    (∀ x y : BalInt, balIntToInt (bMul x y) = balIntToInt x * balIntToInt y) ∧
    (∀ n : Aleph.GeneratedCounting.Tally, balIntToInt (embedTally n) = (tallyToNat n : Int)) :=
  ⟨balIntToInt_intToBalInt, intToBalInt_balIntToInt, rfl, rfl,
   balIntToInt_add, balIntToInt_neg, balIntToInt_mul, balIntToInt_embed⟩

/-- Equality of host integer readouts reflects equality of balances. -/
theorem balIntToInt_injective {x y : BalInt} (h : balIntToInt x = balIntToInt y) : x = y := by
  rw [← intToBalInt_balIntToInt x, ← intToBalInt_balIntToInt y, h]

/-- Send a retained pair of host counts to its class in the balance quotient. -/
def ofSignedDifference (d : Aleph.Arithmetic.Signed.Diff) : BalInt :=
  bMk (natToTally d.pos) (natToTally d.neg)

theorem ofSignedDifference_reads (d : Aleph.Arithmetic.Signed.Diff) :
    balIntToInt (ofSignedDifference d) = d.toInt := by
  change (tallyToNat (natToTally d.pos) : Int) - (tallyToNat (natToTally d.neg) : Int) = _
  rw [tallyToNat_natToTally, tallyToNat_natToTally]
  rfl

theorem ofSignedDifference_eq_iff (d e : Aleph.Arithmetic.Signed.Diff) :
    ofSignedDifference d = ofSignedDifference e ↔ d.same e := by
  rw [Aleph.Arithmetic.Signed.same_iff_toInt, ← ofSignedDifference_reads d, ← ofSignedDifference_reads e]
  exact ⟨congrArg balIntToInt, fun h =>
    (intToBalInt_balIntToInt _).symm.trans ((congrArg intToBalInt h).trans (intToBalInt_balIntToInt _))⟩

theorem ofSignedDifference_add (d e : Aleph.Arithmetic.Signed.Diff) :
    ofSignedDifference (d.add e) = bAdd (ofSignedDifference d) (ofSignedDifference e) := by
  apply (fun {x y : BalInt} (h : balIntToInt x = balIntToInt y) =>
    (intToBalInt_balIntToInt x).symm.trans ((congrArg intToBalInt h).trans (intToBalInt_balIntToInt y)))
  rw [ofSignedDifference_reads, balIntToInt_add, ofSignedDifference_reads, ofSignedDifference_reads]
  exact Aleph.Arithmetic.Signed.toInt_add d e

#print axioms ofSignedDifference_reads
#print axioms ofSignedDifference_eq_iff
#print axioms ofSignedDifference_add

end Aleph.Arithmetic.Balance

/-! ## Public theorem axiom census -/

#print axioms Aleph.Arithmetic.Balance.bAddTweaked_nonneg_left
#print axioms Aleph.Arithmetic.Balance.bAddTweaked_zero_right
#print axioms Aleph.Arithmetic.Balance.bAdd_assoc
#print axioms Aleph.Arithmetic.Balance.bAdd_cancel_left
#print axioms Aleph.Arithmetic.Balance.bAdd_cancel_right
#print axioms Aleph.Arithmetic.Balance.bAdd_comm
#print axioms Aleph.Arithmetic.Balance.bAdd_mk
#print axioms Aleph.Arithmetic.Balance.bAdd_neg_left
#print axioms Aleph.Arithmetic.Balance.bAdd_neg_right
#print axioms Aleph.Arithmetic.Balance.bAdd_zero_left
#print axioms Aleph.Arithmetic.Balance.bAdd_zero_right
#print axioms Aleph.Arithmetic.Balance.bInt_sufficient
#print axioms Aleph.Arithmetic.Balance.bMk_sound
#print axioms Aleph.Arithmetic.Balance.bMul_assoc
#print axioms Aleph.Arithmetic.Balance.bMul_comm
#print axioms Aleph.Arithmetic.Balance.bMul_distrib_left
#print axioms Aleph.Arithmetic.Balance.bMul_distrib_right
#print axioms Aleph.Arithmetic.Balance.bMul_mk
#print axioms Aleph.Arithmetic.Balance.bMul_neg_left
#print axioms Aleph.Arithmetic.Balance.bMul_neg_right
#print axioms Aleph.Arithmetic.Balance.bMul_one_left
#print axioms Aleph.Arithmetic.Balance.bMul_one_right
#print axioms Aleph.Arithmetic.Balance.bMul_self_eq_embedTally
#print axioms Aleph.Arithmetic.Balance.bMul_self_eq_zero_iff
#print axioms Aleph.Arithmetic.Balance.bMul_zero_left
#print axioms Aleph.Arithmetic.Balance.bMul_zero_right
#print axioms Aleph.Arithmetic.Balance.bNeg_bAdd
#print axioms Aleph.Arithmetic.Balance.bNeg_bNeg
#print axioms Aleph.Arithmetic.Balance.bNeg_mk
#print axioms Aleph.Arithmetic.Balance.balAdd_respects
#print axioms Aleph.Arithmetic.Balance.balEquiv_refl
#print axioms Aleph.Arithmetic.Balance.balEquiv_shift
#print axioms Aleph.Arithmetic.Balance.balEquiv_symm
#print axioms Aleph.Arithmetic.Balance.balEquiv_trans
#print axioms Aleph.Arithmetic.Balance.balIntToInt_add
#print axioms Aleph.Arithmetic.Balance.balIntToInt_embed
#print axioms Aleph.Arithmetic.Balance.balIntToInt_injective
#print axioms Aleph.Arithmetic.Balance.balIntToInt_intToBalInt
#print axioms Aleph.Arithmetic.Balance.balIntToInt_mul
#print axioms Aleph.Arithmetic.Balance.balIntToInt_neg
#print axioms Aleph.Arithmetic.Balance.balIntToSigned_signedToBalInt
#print axioms Aleph.Arithmetic.Balance.balInt_is_difference
#print axioms Aleph.Arithmetic.Balance.balInt_iso_int
#print axioms Aleph.Arithmetic.Balance.balInt_mul_eq_zero_iff
#print axioms Aleph.Arithmetic.Balance.balInt_ne_isApart
#print axioms Aleph.Arithmetic.Balance.balInt_no_sqrt_neg_one
#print axioms Aleph.Arithmetic.Balance.balInt_solves_all_balances
#print axioms Aleph.Arithmetic.Balance.balInt_sq_add_sq_eq_zero_iff
#print axioms Aleph.Arithmetic.Balance.balInt_universal_property
#print axioms Aleph.Arithmetic.Balance.balMulPair_comm
#print axioms Aleph.Arithmetic.Balance.balMul_respects
#print axioms Aleph.Arithmetic.Balance.balMul_respects_left
#print axioms Aleph.Arithmetic.Balance.balNeg_respects
#print axioms Aleph.Arithmetic.Balance.balRecord_distinct_same_balance
#print axioms Aleph.Arithmetic.Balance.cm_int_drop_assoc_loop
#print axioms Aleph.Arithmetic.Balance.cm_int_drop_gen_extra
#print axioms Aleph.Arithmetic.Balance.cm_int_drop_hom_shifted
#print axioms Aleph.Arithmetic.Balance.cm_int_drop_inj_z2
#print axioms Aleph.Arithmetic.Balance.cm_int_drop_inj_z3
#print axioms Aleph.Arithmetic.Balance.cm_int_drop_inv_tally
#print axioms Aleph.Arithmetic.Balance.cm_noncancellative_trans_fails
#print axioms Aleph.Arithmetic.Balance.embedTally_add
#print axioms Aleph.Arithmetic.Balance.embedTally_inj
#print axioms Aleph.Arithmetic.Balance.embedTally_mul
#print axioms Aleph.Arithmetic.Balance.embedTally_one
#print axioms Aleph.Arithmetic.Balance.embedTally_zero
#print axioms Aleph.Arithmetic.Balance.encodePairUnaryAux_prefix_free
#print axioms Aleph.Arithmetic.Balance.encodePairUnary_inj
#print axioms Aleph.Arithmetic.Balance.encodePosUnary_inj
#print axioms Aleph.Arithmetic.Balance.encodePosUnary_prefix_free
#print axioms Aleph.Arithmetic.Balance.encodeSignedUnaryAux_inj
#print axioms Aleph.Arithmetic.Balance.encodeSignedUnaryAux_prefix_free
#print axioms Aleph.Arithmetic.Balance.encodeSignedUnary_inj
#print axioms Aleph.Arithmetic.Balance.group_cancel_left
#print axioms Aleph.Arithmetic.Balance.group_cancel_right
#print axioms Aleph.Arithmetic.Balance.group_generated_by_tally_is_comm
#print axioms Aleph.Arithmetic.Balance.group_neg_add_rev
#print axioms Aleph.Arithmetic.Balance.group_neg_unique
#print axioms Aleph.Arithmetic.Balance.group_neg_zero
#print axioms Aleph.Arithmetic.Balance.intToBalInt_balIntToInt
#print axioms Aleph.Arithmetic.Balance.neg_one_not_in_tally_image
#print axioms Aleph.Arithmetic.Balance.normalizePair_add_cancel
#print axioms Aleph.Arithmetic.Balance.normalizePair_respects
#print axioms Aleph.Arithmetic.Balance.signedToBalInt_balIntToSigned
#print axioms Aleph.Arithmetic.Balance.signedToBalInt_normalizePair
#print axioms Aleph.Arithmetic.Balance.symmetricRange_inj
#print axioms Aleph.Arithmetic.Balance.tallyMod3_add
#print axioms Aleph.Arithmetic.Balance.tallyParity_add
#print axioms Aleph.Arithmetic.Balance.tally_balance_obstructed
#print axioms Aleph.Arithmetic.Balance.tally_hom_comm
#print axioms Aleph.Arithmetic.Balance.tally_hom_comm_neg
#print axioms Aleph.Arithmetic.Balance.tally_hom_neg_comm_neg
#print axioms Aleph.Arithmetic.Balance.tally_no_neg_one
