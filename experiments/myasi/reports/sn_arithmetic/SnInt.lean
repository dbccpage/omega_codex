/-!
# Solution B: Integer Structure through S(n)

Standalone Lean 4.33.0 (Init-only, no Mathlib, zero `sorry`, zero `admit`).
`AuthorityEffect: None`. Experimental formalization under `experiments/myasi/`.

Three separate ledgers are maintained throughout:
- **Ledger 1 (Host metatheory):** Lean 4.33.0 dependent type theory (inductive types,
  structural recursion/induction, `Eq`, `Setoid`, `Quotient`, `Quot.sound`).
- **Ledger 2 (Presentation grammar & allowed operations):** The positive counting carrier
  `Tally` (identical to `SnNat.Tally`), opposing-contribution pairs `Tally × Tally`,
  the balance quotient `BalInt := Quotient balSetoid`, and the declared glyph grammars
  in Section 4.
- **Ledger 3 (Problem-specific demands):** Additive balance closure retaining `(Tally, 0, +)`
  faithfully, analyzed in the 5-demand atomic basis `B_Int = {I_assoc, I_inv, I_hom, I_inj, I_gen}`
  on pointed unital magmas `(G, 0, +, ι)` (with commutativity DERIVED rather than counted
  as an extra demand).

Lean's conventional `Int` appears ONLY in Section 5 (post-construction comparison).
Lean's `Nat`/`Fin` appear ONLY in Section 4 (explicitly labeled external metatheoretic
audit accounting for S(n) budgets) and Section 5 (comparison with `Int`).
-/

namespace SnInt

/-! ## 1. Positive counting core (`Tally`) and the concrete balance obstruction -/

/-- Generated positive counting carrier (identical to `SnNat.Tally`). -/
inductive Tally : Type where
  | empty  : Tally
  | extend : Tally → Tally
  deriving DecidableEq, Repr

def tZero  : Tally := .empty
def tOne   : Tally := .extend .empty
def tTwo   : Tally := .extend (.extend .empty)
def tThree : Tally := .extend (.extend (.extend .empty))

theorem tally_sep (n : Tally) : Tally.extend n ≠ Tally.empty :=
  fun h => Tally.noConfusion h

theorem tally_inj {m n : Tally} (h : Tally.extend m = Tally.extend n) : m = n :=
  Tally.noConfusion h id

def tAdd (a : Tally) : Tally → Tally
  | .empty    => a
  | .extend b => .extend (tAdd a b)

theorem tAdd_empty_right (a : Tally) : tAdd a .empty = a := rfl
theorem tAdd_extend_right (a b : Tally) : tAdd a (.extend b) = .extend (tAdd a b) := rfl

theorem tAdd_empty_left (a : Tally) : tAdd .empty a = a := by
  induction a with
  | empty => rfl
  | extend a ih => rw [tAdd_extend_right, ih]

theorem tAdd_extend_left (a b : Tally) : tAdd (.extend a) b = .extend (tAdd a b) := by
  induction b with
  | empty => rfl
  | extend b ih => rw [tAdd_extend_right, ih, tAdd_extend_right]

theorem tAdd_assoc (a b c : Tally) : tAdd (tAdd a b) c = tAdd a (tAdd b c) := by
  induction c with
  | empty => rfl
  | extend c ih => rw [tAdd_extend_right, tAdd_extend_right, tAdd_extend_right, ih]

theorem tAdd_comm (a b : Tally) : tAdd a b = tAdd b a := by
  induction b with
  | empty => exact (tAdd_empty_left a).symm
  | extend b ih => rw [tAdd_extend_right, tAdd_extend_left, ih]

theorem tAdd_cancel_right {a b c : Tally} (h : tAdd a c = tAdd b c) : a = b := by
  induction c with
  | empty => exact h
  | extend c ih => exact ih (tally_inj h)

theorem tAdd_cancel_left {a b c : Tally} (h : tAdd c a = tAdd c b) : a = b := by
  rw [tAdd_comm c a, tAdd_comm c b] at h
  exact tAdd_cancel_right h

inductive TallyLt : Tally → Tally → Prop where
  | zero_lt (n : Tally) : TallyLt .empty (.extend n)
  | extend_lt {m n : Tally} : TallyLt m n → TallyLt (.extend m) (.extend n)

theorem tallyLt_irrefl : ∀ n : Tally, ¬ TallyLt n n
  | .empty, h => nomatch h
  | .extend n, .extend_lt h => tallyLt_irrefl n h

theorem tallyLt_not_lt_empty (x : Tally) : ¬ TallyLt x .empty := by
  intro h
  cases h

theorem tallyLt_of_add_right (a x : Tally) : ¬ TallyLt (tAdd a x) a := by
  induction a with
  | empty => exact tallyLt_not_lt_empty (tAdd .empty x)
  | extend a ih =>
      intro h
      rw [tAdd_extend_left] at h
      cases h with
      | extend_lt h' => exact ih h'

/-- **Concrete obstruction in positive counting**:
"What added to one yields zero?" has NO solution inside `Tally`. -/
theorem tally_no_neg_one : ¬ ∃ x : Tally, tAdd tOne x = tZero := by
  intro ⟨x, hx⟩
  rw [tOne, tAdd_extend_left] at hx
  exact tally_sep _ hx

/-- General positive balance obstruction: whenever `b < a`, `a + x = b` has no solution in `Tally`. -/
theorem tally_balance_obstructed (a b : Tally) (h : TallyLt b a) :
    ¬ ∃ x : Tally, tAdd a x = b := by
  intro ⟨x, hx⟩
  rw [← hx] at h
  exact tallyLt_of_add_right a x h

/-! ## 2. Balance Completion (`BalInt := Quotient balSetoid`) -/

/-- Raw opposing-contribution record `(pos, neg)`. -/
abbrev BalPair : Type := Tally × Tally

/-- Balance equivalence: `(a, b) ~ (c, d)` iff `a + d = c + b`. -/
def balEquiv (p q : BalPair) : Prop :=
  tAdd p.1 q.2 = tAdd q.1 p.2

theorem balEquiv_refl (p : BalPair) : balEquiv p p := rfl

theorem balEquiv_symm {p q : BalPair} (h : balEquiv p q) : balEquiv q p := h.symm

private theorem tAdd_swap_mid (a b c d : Tally) :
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

/-- Transitivity of `balEquiv`: **EXACTLY HERE** natural cancellation (`tAdd_cancel_right`)
is used! Without cancellation, `a + d = c + b` is not transitive (see `cm_noncancellative_trans_fails`). -/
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

/-- Non-cancellative countermodel showing why natural cancellation is indispensable
for transitivity of the Grothendieck relation `a + d = c + b`:
on `(Bool, false, or)`, `(false, false) ~ (true, true)` and `(true, true) ~ (true, false)`,
yet `(false, false) ≁ (true, false)`. -/
def boolBalRel (p q : Bool × Bool) : Prop :=
  (p.1 || q.2) = (q.1 || p.2)

theorem cm_noncancellative_trans_fails :
    boolBalRel (false, false) (true, true) ∧
    boolBalRel (true, true) (true, false) ∧
    ¬ boolBalRel (false, false) (true, false) := by
  refine ⟨rfl, rfl, ?_⟩
  intro h
  exact Bool.noConfusion h

/-- Invariance under adding the same contribution `k` to both components. -/
theorem balEquiv_shift (a b k : Tally) :
    balEquiv (tAdd a k, tAdd b k) (a, b) := by
  dsimp only [balEquiv]
  rw [tAdd_assoc a k b, tAdd_comm k b, ← tAdd_assoc a b k]

def balSetoid : Setoid BalPair where
  r := balEquiv
  iseqv := ⟨balEquiv_refl, balEquiv_symm, balEquiv_trans⟩

/-- The generated integer object: balance completion of `Tally`. -/
abbrev BalInt : Type := Quotient balSetoid

def bMk (a b : Tally) : BalInt := Quotient.mk balSetoid (a, b)

theorem bMk_sound {a b c d : Tally} (h : tAdd a d = tAdd c b) :
    bMk a b = bMk c d :=
  Quotient.sound h

/-- Algebraic cancellation is distinct from annihilation of raw records:
`(1, 1)` and `(0, 0)` are distinct raw records that denote the same balance class. -/
theorem balRecord_distinct_same_balance :
    ((tOne, tOne) : BalPair) ≠ (tZero, tZero) ∧
    bMk tOne tOne = bMk tZero tZero :=
  ⟨by decide, bMk_sound rfl⟩

def bZero   : BalInt := bMk .empty .empty
def bOne    : BalInt := bMk tOne .empty
def bNegOne : BalInt := bMk .empty tOne

/-- Well-definedness of addition on balance pairs. -/
theorem balAdd_respects {p₁ p₂ q₁ q₂ : BalPair}
    (hp : balEquiv p₁ p₂) (hq : balEquiv q₁ q₂) :
    balEquiv (tAdd p₁.1 q₁.1, tAdd p₁.2 q₁.2) (tAdd p₂.1 q₂.1, tAdd p₂.2 q₂.2) := by
  dsimp only [balEquiv] at hp hq ⊢
  calc
    tAdd (tAdd p₁.1 q₁.1) (tAdd p₂.2 q₂.2)
        = tAdd (tAdd p₁.1 p₂.2) (tAdd q₁.1 q₂.2) := by
            rw [tAdd_assoc, ← tAdd_assoc q₁.1 p₂.2 q₂.2, tAdd_comm q₁.1 p₂.2,
                tAdd_assoc p₂.2 q₁.1 q₂.2, ← tAdd_assoc]
    _   = tAdd (tAdd p₂.1 p₁.2) (tAdd q₂.1 q₁.2) := by rw [hp, hq]
    _   = tAdd (tAdd p₂.1 q₂.1) (tAdd p₁.2 q₁.2) := by
            rw [tAdd_assoc, ← tAdd_assoc p₁.2 q₂.1 q₁.2, tAdd_comm p₁.2 q₂.1,
                tAdd_assoc q₂.1 p₁.2 q₁.2, ← tAdd_assoc]

/-- Well-defined addition on `BalInt`. -/
def bAdd : BalInt → BalInt → BalInt :=
  Quotient.lift₂
    (fun p q => bMk (tAdd p.1 q.1) (tAdd p.2 q.2))
    (fun _ _ _ _ hp hq => Quotient.sound (balAdd_respects hp hq))

/-- Well-definedness of opposition (component swap `(a, b) ↦ (b, a)`). -/
theorem balNeg_respects {p q : BalPair} (h : balEquiv p q) :
    balEquiv (p.2, p.1) (q.2, q.1) := by
  dsimp only [balEquiv] at h ⊢
  rw [tAdd_comm p.2 q.1, tAdd_comm q.2 p.1]
  exact h.symm

/-- Well-defined opposition on `BalInt` by swapping components. -/
def bNeg : BalInt → BalInt :=
  Quotient.lift
    (fun p => bMk p.2 p.1)
    (fun _ _ h => Quotient.sound (balNeg_respects h))

theorem bAdd_mk (a b c d : Tally) :
    bAdd (bMk a b) (bMk c d) = bMk (tAdd a c) (tAdd b d) := rfl

theorem bNeg_mk (a b : Tally) :
    bNeg (bMk a b) = bMk b a := rfl

theorem bAdd_zero_right (x : BalInt) : bAdd x bZero = x := by
  induction x using Quotient.ind with
  | _ p =>
      cases p with
      | mk a b =>
          exact bMk_sound rfl

theorem bAdd_zero_left (x : BalInt) : bAdd bZero x = x := by
  induction x using Quotient.ind with
  | _ p =>
      cases p with
      | mk a b =>
          apply bMk_sound
          rw [tAdd_empty_left, tAdd_empty_left]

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
  | _ p =>
    cases p with | mk _ _ => rfl

theorem bNeg_bAdd (x y : BalInt) : bNeg (bAdd x y) = bAdd (bNeg x) (bNeg y) := by
  induction x using Quotient.ind with
  | _ px =>
    induction y using Quotient.ind with
    | _ py =>
      cases px with | mk _ _ =>
      cases py with | mk _ _ => rfl

theorem bAdd_cancel_left {x y z : BalInt} (h : bAdd z x = bAdd z y) : x = y := by
  have h1 : bAdd (bNeg z) (bAdd z x) = bAdd (bNeg z) (bAdd z y) := congrArg (bAdd (bNeg z)) h
  rw [← bAdd_assoc, ← bAdd_assoc, bAdd_neg_left, bAdd_zero_left, bAdd_zero_left] at h1
  exact h1

theorem bAdd_cancel_right {x y z : BalInt} (h : bAdd x z = bAdd y z) : x = y := by
  rw [bAdd_comm x z, bAdd_comm y z] at h
  exact bAdd_cancel_left h

/-- Canonical additive embedding of generated positive counts `Tally` into `BalInt`. -/
def embedTally (n : Tally) : BalInt := bMk n .empty

theorem embedTally_zero : embedTally .empty = bZero := rfl

theorem embedTally_add (a b : Tally) :
    embedTally (tAdd a b) = bAdd (embedTally a) (embedTally b) := rfl

theorem embedTally_inj {a b : Tally} (h : embedTally a = embedTally b) : a = b := by
  have heq : balEquiv (a, .empty) (b, .empty) := Quotient.exact h
  exact heq

/-- Every generated integer is a difference of embedded positive counts. -/
theorem balInt_is_difference (z : BalInt) :
    ∃ a b : Tally, z = bAdd (embedTally a) (bNeg (embedTally b)) := by
  induction z using Quotient.ind with
  | _ p =>
    cases p with | mk a b =>
    refine ⟨a, b, ?_⟩
    apply bMk_sound
    rw [tAdd_empty_right, tAdd_empty_left]

/-- Every additive balance obligation `a + x = b` has a unique solution in `BalInt`. -/
theorem balInt_solves_all_balances (a b : Tally) :
    (∃ x : BalInt, bAdd (embedTally a) x = embedTally b) ∧
    (∀ x y : BalInt, bAdd (embedTally a) x = embedTally b →
      bAdd (embedTally a) y = embedTally b → x = y) := by
  refine ⟨⟨bMk b a, ?_⟩, fun x y hx hy => bAdd_cancel_left (hx.trans hy.symm)⟩
  apply bMk_sound
  rw [tAdd_empty_right, tAdd_empty_left, tAdd_comm]

/-! ### Universal property of `BalInt` (Grothendieck completion, for ANY group `G`) -/

/-- A group structure (identity, associativity, two-sided inverses — commutativity NOT assumed!). -/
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

/-- Values of any monoid hom `φ : Tally → G` commute with each other and with their
inverses inside ANY group `G`. -/
theorem tally_hom_comm {G : Type} (g : GroupStruct G) (φ : Tally → G)
    (hadd : ∀ a b, φ (tAdd a b) = g.add (φ a) (φ b))
    (a b : Tally) : g.add (φ a) (φ b) = g.add (φ b) (φ a) := by
  rw [← hadd a b, tAdd_comm, hadd b a]

theorem tally_hom_comm_neg {G : Type} (g : GroupStruct G) (φ : Tally → G)
    (hadd : ∀ a b, φ (tAdd a b) = g.add (φ a) (φ b))
    (a b : Tally) : g.add (φ a) (g.neg (φ b)) = g.add (g.neg (φ b)) (φ a) := by
  apply group_cancel_left g (z := φ b)
  apply group_cancel_right g (z := φ b)
  calc
    g.add (g.add (φ b) (g.add (φ a) (g.neg (φ b)))) (φ b)
        = g.add (φ b) (g.add (g.add (φ a) (g.neg (φ b))) (φ b)) := g.assoc _ _ _
    _   = g.add (φ b) (g.add (φ a) (g.add (g.neg (φ b)) (φ b))) := by rw [g.assoc]
    _   = g.add (φ b) (φ a) := by rw [g.neg_add, g.add_zero]
    _   = g.add (φ a) (φ b) := tally_hom_comm g φ hadd b a
    _   = g.add (g.add (g.add (φ b) (g.neg (φ b))) (φ a)) (φ b) := by
            rw [g.add_neg, g.zero_add]
    _   = g.add (g.add (φ b) (g.add (g.neg (φ b)) (φ a))) (φ b) := by
            rw [g.assoc (φ b) (g.neg (φ b)) (φ a)]

theorem tally_hom_neg_comm_neg {G : Type} (g : GroupStruct G) (φ : Tally → G)
    (hadd : ∀ a b, φ (tAdd a b) = g.add (φ a) (φ b))
    (a b : Tally) : g.add (g.neg (φ a)) (g.neg (φ b)) = g.add (g.neg (φ b)) (g.neg (φ a)) := by
  rw [← group_neg_add_rev g (φ b) (φ a), ← group_neg_add_rev g (φ a) (φ b),
      tally_hom_comm g φ hadd b a]

/-- **Universal property of `BalInt`**:
For any group `G` and any monoid hom `φ : Tally → G`, there exists a UNIQUE
group hom `Φ : BalInt → G` extending `φ` along `embedTally`. -/
theorem balInt_universal_property {G : Type} (g : GroupStruct G) (φ : Tally → G)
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
          = g.add (g.add (φ a) (g.add (g.neg (φ b)) (φ d))) (φ b) := by
              rw [g.assoc (φ a) (g.neg (φ b)) (φ d)]
      _   = g.add (g.add (φ a) (g.add (φ d) (g.neg (φ b)))) (φ b) := by
              rw [← tally_hom_comm_neg g φ hadd d b]
      _   = g.add (g.add (g.add (φ a) (φ d)) (g.neg (φ b))) (φ b) := by
              rw [← g.assoc (φ a) (φ d) (g.neg (φ b))]
      _   = g.add (g.add (φ a) (φ d)) (g.add (g.neg (φ b)) (φ b)) := g.assoc _ _ _
      _   = g.add (φ a) (φ d) := by rw [g.neg_add, g.add_zero]
      _   = g.add (φ c) (φ b) := hφ
      _   = g.add (g.add (φ c) (g.add (g.neg (φ d)) (φ d))) (φ b) := by
              rw [g.neg_add, g.add_zero]
      _   = g.add (g.add (g.add (φ c) (g.neg (φ d))) (φ d)) (φ b) := by
              rw [← g.assoc (φ c) (g.neg (φ d)) (φ d)]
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
    intro u
    apply group_neg_unique g
    rw [← hΨadd, bAdd_neg_right, hΨzero]
  have hΦneg : ∀ u, Φ (bNeg u) = g.neg (Φ u) := by
    intro u
    apply group_neg_unique g
    rw [← hΦadd, bAdd_neg_right, hΦzero]
  obtain ⟨a, b, rfl⟩ := balInt_is_difference z
  rw [hΨadd, hΨneg, hΨemb, hΨemb, hΦadd, hΦneg, hΦemb, hΦemb]

/-! ### Normalized Signed Records (`SignedInt`) and derived `DecidableEq` / `IsApart` -/

/-- Alternative representation: normalized signed records (`pos n` = `+(n+1)`, `neg n` = `-(n+1)`). -/
inductive SignedInt : Type where
  | zero : SignedInt
  | pos  : Tally → SignedInt
  | neg  : Tally → SignedInt
  deriving DecidableEq, Repr

def normalizePair : Tally → Tally → SignedInt
  | .empty, .empty => .zero
  | .extend a, .empty => .pos a
  | .empty, .extend b => .neg b
  | .extend a, .extend b => normalizePair a b

theorem normalizePair_add_cancel (a b k : Tally) :
    normalizePair (tAdd a k) (tAdd b k) = normalizePair a b := by
  induction k with
  | empty => rfl
  | extend k ih =>
      rw [tAdd_extend_right, tAdd_extend_right]
      exact ih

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

theorem signedToBalInt_normalizePair (a b : Tally) :
    signedToBalInt (normalizePair a b) = bMk a b := by
  induction a generalizing b with
  | empty =>
      cases b <;> rfl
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
  | _ p =>
    cases p with | mk a b => exact signedToBalInt_normalizePair a b

/-- Derived decidable equality on `BalInt` via its normalized signed representation. -/
instance : DecidableEq BalInt := fun x y =>
  if h : balIntToSigned x = balIntToSigned y then
    isTrue (by
      rw [← signedToBalInt_balIntToSigned x, ← signedToBalInt_balIntToSigned y, h])
  else
    isFalse (fun hxy => h (congrArg balIntToSigned hxy))

structure IsApart {X : Type} (r : X → X → Prop) : Prop where
  irrefl  : ∀ x, ¬ r x x
  symm    : ∀ x y, r x y → r y x
  cotrans : ∀ x y, r x y → ∀ z, r x z ∨ r z y

/-- Positive apartness on `BalInt` is DERIVED from `DecidableEq`, not separately assumed. -/
theorem balInt_ne_isApart : IsApart (fun x y : BalInt => x ≠ y) where
  irrefl  := fun _ h => h rfl
  symm    := fun _ _ h => Ne.symm h
  cotrans := fun x y hxy z => by
    by_cases hxz : x = z
    · right; intro hzy; exact hxy (hxz.trans hzy)
    · left; exact hxz

/-! ## 3. Deriving Commutativity & Minimum-Demand Analysis (`B_Int`) -/

/-- Comparison class for `B_Int`: a pointed unital magma `(G, zero, add)` equipped with
a retention map `ι : Tally → G` (commutativity is NOT in the signature or basis!). -/
structure TallyExtension where
  G        : Type
  zero     : G
  add      : G → G → G
  zero_add : ∀ x, add zero x = x
  add_zero : ∀ x, add x zero = x
  ι        : Tally → G

/-- Atomic demand `I_assoc`: associativity of addition. -/
def I_assoc (E : TallyExtension) : Prop :=
  ∀ x y z : E.G, E.add (E.add x y) z = E.add x (E.add y z)

/-- Atomic demand `I_inv`: every element has a two-sided additive opposite. -/
def I_inv (E : TallyExtension) : Prop :=
  ∀ x : E.G, ∃ y : E.G, E.add x y = E.zero ∧ E.add y x = E.zero

/-- Atomic demand `I_hom`: additive retention of `Tally`. -/
def I_hom (E : TallyExtension) : Prop :=
  E.ι .empty = E.zero ∧ ∀ a b : Tally, E.ι (tAdd a b) = E.add (E.ι a) (E.ι b)

/-- Atomic demand `I_inj`: faithful (injective) retention of `Tally`. -/
def I_inj (E : TallyExtension) : Prop :=
  ∀ a b : Tally, E.ι a = E.ι b → a = b

/-- Atomic demand `I_gen`: difference-generation (no unrelated extra generators). -/
def I_gen (E : TallyExtension) : Prop :=
  ∀ x : E.G, ∃ a b : Tally, ∃ y : E.G,
    E.add (E.ι b) y = E.zero ∧ E.add y (E.ι b) = E.zero ∧ x = E.add (E.ι a) y

/-- **Commutativity is DERIVED, not an independent demand!**
Any `TallyExtension` satisfying `I_assoc`, `I_hom`, and `I_gen` is automatically commutative. -/
theorem group_generated_by_tally_is_comm (E : TallyExtension)
    (hAssoc : I_assoc E) (hHom : I_hom E) (hGen : I_gen E) :
    ∀ x y : E.G, E.add x y = E.add y x := by
  have hCommI : ∀ a b : Tally, E.add (E.ι a) (E.ι b) = E.add (E.ι b) (E.ι a) := by
    intro a b
    rw [← hHom.2 a b, tAdd_comm, hHom.2 b a]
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
  have hCommINeg : ∀ (a b : Tally) (yb : E.G),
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
  have hCommNegNeg : ∀ (b d : Tally) (yb yd : E.G),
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
    _   = E.add (E.ι a) (E.add (E.add (E.ι c) yb) yd) := by
            rw [← hCommINeg c b yb hb1 hb2]
    _   = E.add (E.ι a) (E.add (E.ι c) (E.add yb yd)) := by rw [hAssoc (E.ι c) yb yd]
    _   = E.add (E.add (E.ι a) (E.ι c)) (E.add yb yd) := (hAssoc _ _ _).symm
    _   = E.add (E.add (E.ι c) (E.ι a)) (E.add yd yb) := by
            rw [hCommI a c, hCommNegNeg b d yb yd hb1 hb2 hd1 hd2]
    _   = E.add (E.ι c) (E.add (E.ι a) (E.add yd yb)) := hAssoc _ _ _
    _   = E.add (E.ι c) (E.add (E.add (E.ι a) yd) yb) := by rw [← hAssoc (E.ι a) yd yb]
    _   = E.add (E.ι c) (E.add (E.add yd (E.ι a)) yb) := by
            rw [hCommINeg a d yd hd1 hd2]
    _   = E.add (E.ι c) (E.add yd (E.add (E.ι a) yb)) := by rw [hAssoc yd (E.ι a) yb]
    _   = E.add (E.add (E.ι c) yd) (E.add (E.ι a) yb) := (hAssoc _ _ _).symm

/-- Sufficiency: any `TallyExtension` with explicit inverse map satisfying
`I_assoc ∧ I_inv ∧ I_hom ∧ I_inj ∧ I_gen` is uniquely bijective (and homomorphic)
with `BalInt`. -/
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
    intro u
    apply group_neg_unique grp
    rw [← hΦadd, bAdd_neg_right, hΦzero]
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
          rw [← ha, ← hc]
          exact hxy
        have h2 : Φ (embedTally (tAdd a d)) = Φ (embedTally (tAdd c b)) := by
          rw [embedTally_add, embedTally_add, hΦadd, hΦadd, hΦemb, hΦemb, hΦemb, hΦemb]
          rw [hΦadd, hΦadd, hΦneg, hΦneg, hΦemb, hΦemb, hΦemb, hΦemb] at h1
          have hcomm := group_generated_by_tally_is_comm E hAssoc hHom hGen
          have hstep := congrArg (fun u => E.add (E.add u (E.ι b)) (E.ι d)) h1
          calc
            E.add (E.ι a) (E.ι d)
                = E.add (E.add (E.ι a) (E.add (negE (E.ι b)) (E.ι b))) (E.ι d) := by
                    rw [hNegL, E.add_zero]
            _   = E.add (E.add (E.add (E.ι a) (negE (E.ι b))) (E.ι b)) (E.ι d) := by
                    rw [← hAssoc (E.ι a) (negE (E.ι b)) (E.ι b)]
            _   = E.add (E.add (E.add (E.ι c) (negE (E.ι d))) (E.ι b)) (E.ι d) := hstep
            _   = E.add (E.add (E.add (E.ι c) (negE (E.ι d))) (E.ι d)) (E.ι b) := by
                    rw [hAssoc, hcomm (E.ι b) (E.ι d), ← hAssoc]
            _   = E.add (E.add (E.ι c) (E.add (negE (E.ι d)) (E.ι d))) (E.ι b) := by
                    rw [hAssoc (E.ι c) (negE (E.ι d)) (E.ι d)]
            _   = E.add (E.ι c) (E.ι b) := by rw [hNegL, E.add_zero]
        rw [hΦemb, hΦemb] at h2
        exact bMk_sound (hInj (tAdd a d) (tAdd c b) h2)
  · intro gVal
    obtain ⟨a, b, yb, hb1, _, rfl⟩ := hGen gVal
    have hyb : yb = negE (E.ι b) := group_neg_unique grp hb1
    refine ⟨bAdd (embedTally a) (bNeg (embedTally b)), ?_⟩
    rw [hΦadd, hΦneg, hΦemb, hΦemb, ← hyb]

/-! ### Countermodels for EVERY dropped atomic demand in `B_Int` -/

/-- Countermodel B1a (drop `I_inj`, keep `I_assoc`, `I_inv`, `I_hom`, `I_gen`):
Finite cyclic rival `ℤ/2ℤ` (two-state toggle `Bool` with `xor`). -/
def tallyParity : Tally → Bool
  | .empty => false
  | .extend n => !(tallyParity n)

theorem tallyParity_add (a b : Tally) :
    tallyParity (tAdd a b) = xor (tallyParity a) (tallyParity b) := by
  induction b with
  | empty =>
      rw [tAdd_empty_right]
      cases tallyParity a <;> rfl
  | extend b ih =>
      rw [tAdd_extend_right]
      dsimp only [tallyParity]
      rw [ih]
      cases tallyParity a <;> cases tallyParity b <;> rfl

def cmIntZ2 : TallyExtension where
  G := Bool
  zero := false
  add := xor
  zero_add := fun x => by cases x <;> rfl
  add_zero := fun x => by cases x <;> rfl
  ι := tallyParity

theorem cm_int_drop_inj_z2 :
    I_assoc cmIntZ2 ∧ I_inv cmIntZ2 ∧ I_hom cmIntZ2 ∧ ¬ I_inj cmIntZ2 ∧ I_gen cmIntZ2 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro x y z; cases x <;> cases y <;> cases z <;> rfl
  · intro x; exact ⟨x, by cases x <;> rfl, by cases x <;> rfl⟩
  · exact ⟨rfl, tallyParity_add⟩
  · intro hInj
    have h02 : tZero = tTwo := hInj tZero tTwo rfl
    exact Tally.noConfusion h02
  · intro x
    cases x with
    | false => exact ⟨tZero, tZero, false, rfl, rfl, rfl⟩
    | true  => exact ⟨tOne, tZero, false, rfl, rfl, rfl⟩

/-- Countermodel B1b (drop `I_inj`): finite cyclic rival `ℤ/3ℤ` (`Fin 3`). -/
def fin3Add (x y : Fin 3) : Fin 3 := ⟨(x.val + y.val) % 3, Nat.mod_lt _ (by decide)⟩
def fin3Neg (x : Fin 3) : Fin 3 := ⟨(3 - x.val) % 3, Nat.mod_lt _ (by decide)⟩

def tallyMod3 : Tally → Fin 3
  | .empty    => ⟨0, by decide⟩
  | .extend n => fin3Add (tallyMod3 n) ⟨1, by decide⟩

theorem tallyMod3_add (a b : Tally) :
    tallyMod3 (tAdd a b) = fin3Add (tallyMod3 a) (tallyMod3 b) := by
  induction b with
  | empty =>
      rw [tAdd_empty_right]
      cases h : tallyMod3 a with
      | mk v hv =>
          apply Fin.ext
          dsimp only [fin3Add, tallyMod3]
          omega
  | extend b ih =>
      rw [tAdd_extend_right]
      dsimp only [tallyMod3]
      rw [ih]
      cases tallyMod3 a with
      | mk va hva =>
          cases tallyMod3 b with
          | mk vb hvb =>
              apply Fin.ext
              dsimp only [fin3Add]
              omega

def cmIntZ3 : TallyExtension where
  G := Fin 3
  zero := ⟨0, by decide⟩
  add := fin3Add
  zero_add := fun x => by cases x with | mk v hv => apply Fin.ext; dsimp only [fin3Add]; omega
  add_zero := fun x => by cases x with | mk v hv => apply Fin.ext; dsimp only [fin3Add]; omega
  ι := tallyMod3

theorem cm_int_drop_inj_z3 :
    I_assoc cmIntZ3 ∧ I_inv cmIntZ3 ∧ I_hom cmIntZ3 ∧ ¬ I_inj cmIntZ3 ∧ I_gen cmIntZ3 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro x y z
    cases x with | mk vx hvx => cases y with | mk vy hvy => cases z with | mk vz hvz =>
      apply Fin.ext; dsimp only [cmIntZ3, fin3Add]; omega
  · intro x
    refine ⟨fin3Neg x, ?_, ?_⟩ <;>
      (cases x with | mk vx hvx => apply Fin.ext; dsimp only [cmIntZ3, fin3Add, fin3Neg]; omega)
  · exact ⟨rfl, tallyMod3_add⟩
  · intro hInj
    have h03 : tZero = tThree := hInj tZero tThree rfl
    exact Tally.noConfusion h03
  · intro x
    cases x with
    | mk v hv =>
      match v, hv with
      | 0, _ => exact ⟨tZero, tZero, ⟨0, by decide⟩, rfl, rfl, rfl⟩
      | 1, _ => exact ⟨tOne, tZero, ⟨0, by decide⟩, rfl, rfl, rfl⟩
      | 2, _ => exact ⟨tTwo, tZero, ⟨0, by decide⟩, rfl, rfl, rfl⟩

/-- Countermodel B2 (drop `I_inv`, keep `I_assoc`, `I_hom`, `I_inj`, `I_gen`):
`Tally` itself satisfies everything except `I_inv`. -/
def cmIntTally : TallyExtension where
  G := Tally
  zero := .empty
  add := tAdd
  zero_add := tAdd_empty_left
  add_zero := tAdd_empty_right
  ι := id

theorem cm_int_drop_inv_tally :
    I_assoc cmIntTally ∧ ¬ I_inv cmIntTally ∧ I_hom cmIntTally ∧ I_inj cmIntTally ∧ I_gen cmIntTally := by
  refine ⟨tAdd_assoc, ?_, ⟨rfl, fun _ _ => rfl⟩, fun _ _ h => h, ?_⟩
  · intro hInv
    obtain ⟨y, hy, _⟩ := hInv tOne
    exact tally_no_neg_one ⟨y, hy⟩
  · intro x
    exact ⟨x, .empty, .empty, rfl, rfl, rfl⟩

/-- Countermodel B3 (drop `I_gen`, keep `I_assoc`, `I_inv`, `I_hom`, `I_inj`):
`BalInt × Bool` with an unrelated extra generator `(bZero, true)`. -/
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
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro ⟨a1, b1⟩ ⟨a2, b2⟩ ⟨a3, b3⟩
    exact Prod.ext (bAdd_assoc a1 a2 a3) (by cases b1 <;> cases b2 <;> cases b3 <;> rfl)
  · intro ⟨a, b⟩
    refine ⟨(bNeg a, b), Prod.ext (bAdd_neg_right a) (by cases b <;> rfl),
                         Prod.ext (bAdd_neg_left a) (by cases b <;> rfl)⟩
  · exact ⟨rfl, fun _ _ => rfl⟩
  · intro a b h
    exact embedTally_inj (congrArg Prod.fst h)
  · intro hGen
    obtain ⟨a, b, ⟨ya, yb⟩, h1, _, hEq⟩ := hGen (bZero, true)
    have hyb : yb = false := by
      have hs := congrArg Prod.snd h1
      cases yb <;> simp [cmIntExtraGen] at hs ⊢
    have htrue := congrArg Prod.snd hEq
    rw [hyb] at htrue
    exact Bool.noConfusion htrue

/-- Countermodel B4 (drop `I_hom`, keep `I_assoc`, `I_inv`, `I_inj`, `I_gen`):
`BalInt` with shifted map `ι n = embedTally (.extend n)` (fails `ι 0 = 0` and additivity). -/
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
  · intro ⟨h0, _⟩
    have hne : tOne ≠ tZero := tally_sep .empty
    exact hne (embedTally_inj h0)
  · intro a b h
    exact tally_inj (embedTally_inj h)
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

/-- Countermodel B5 (drop `I_assoc`, keep `I_inv`, `I_hom`, `I_inj`, `I_gen`):
`BalInt` with a tweaked non-associative operation `bAddTweaked` that equals `bAdd`
everywhere except `(-1) ⊕ (-1) := -3`. -/
def bAddTweaked (x y : BalInt) : BalInt :=
  if x = bNegOne ∧ y = bNegOne then bMk .empty tThree else bAdd x y

theorem bAddTweaked_nonneg_left (a : Tally) (y : BalInt) :
    bAddTweaked (embedTally a) y = bAdd (embedTally a) y := by
  dsimp only [bAddTweaked]
  split
  · rename_i h
    have h1 := congrArg balIntToSigned h.1
    cases a <;> cases h1
  · rfl

theorem bAddTweaked_zero_right (x : BalInt) : bAddTweaked x bZero = x := by
  dsimp only [bAddTweaked]
  split
  · rename_i h
    have h2 := congrArg balIntToSigned h.2
    cases h2
  · exact bAdd_zero_right x

def cmIntNonAssoc : TallyExtension where
  G := BalInt
  zero := bZero
  add := bAddTweaked
  zero_add := fun x => by
    rw [← embedTally_zero, bAddTweaked_nonneg_left, embedTally_zero, bAdd_zero_left]
  add_zero := bAddTweaked_zero_right
  ι := embedTally

theorem cm_int_drop_assoc_loop :
    ¬ I_assoc cmIntNonAssoc ∧ I_inv cmIntNonAssoc ∧ I_hom cmIntNonAssoc ∧
    I_inj cmIntNonAssoc ∧ I_gen cmIntNonAssoc := by
  refine ⟨?_, ?_, ?_, fun _ _ => embedTally_inj, ?_⟩
  · intro hAssoc
    have h := hAssoc bNegOne bNegOne bOne
    have hL : bAddTweaked (bAddTweaked bNegOne bNegOne) bOne = bMk .empty tTwo := by
      have h1 : bAddTweaked bNegOne bNegOne = bMk .empty tThree := by
        simp [bAddTweaked]
      rw [h1]
      dsimp only [bAddTweaked]
      split
      · rename_i hc
        have h2 := congrArg balIntToSigned hc.2
        cases h2
      · exact bMk_sound rfl
    have hR : bAddTweaked bNegOne (bAddTweaked bNegOne bOne) = bNegOne := by
      have h1 : bAddTweaked bNegOne bOne = bZero := by
        dsimp only [bAddTweaked]
        split
        · rename_i hc
          have h2 := congrArg balIntToSigned hc.2
          cases h2
        · exact bMk_sound rfl
      rw [h1, bAddTweaked_zero_right]
    change bAddTweaked (bAddTweaked bNegOne bNegOne) bOne =
           bAddTweaked bNegOne (bAddTweaked bNegOne bOne) at h
    rw [hL, hR] at h
    have hs := congrArg balIntToSigned h
    cases hs
  · intro x
    refine ⟨bNeg x, ?_, ?_⟩
    · change bAddTweaked x (bNeg x) = bZero
      dsimp only [bAddTweaked]
      split
      · rename_i hc
        have hx := hc.1
        have hnx := hc.2
        rw [hx] at hnx
        have hs := congrArg balIntToSigned hnx
        cases hs
      · exact bAdd_neg_right x
    · change bAddTweaked (bNeg x) x = bZero
      dsimp only [bAddTweaked]
      split
      · rename_i hc
        have hx := hc.2
        have hnx := hc.1
        rw [hx] at hnx
        have hs := congrArg balIntToSigned hnx
        cases hs
      · exact bAdd_neg_left x
  · refine ⟨rfl, fun a b => ?_⟩
    exact (bAddTweaked_nonneg_left a (embedTally b)).symm
  · intro x
    obtain ⟨a, b, rfl⟩ := balInt_is_difference x
    refine ⟨a, b, bNeg (embedTally b), ?_, ?_, ?_⟩
    · show bAddTweaked (embedTally b) (bNeg (embedTally b)) = bZero
      rw [bAddTweaked_nonneg_left]
      exact bAdd_neg_right _
    · show bAddTweaked (bNeg (embedTally b)) (embedTally b) = bZero
      dsimp only [bAddTweaked]
      split
      · rename_i hc
        have hs := congrArg balIntToSigned hc.2
        cases b <;> cases hs
      · exact bAdd_neg_left _
    · show bAdd (embedTally a) (bNeg (embedTally b)) =
           bAddTweaked (embedTally a) (bNeg (embedTally b))
      exact (bAddTweaked_nonneg_left a (bNeg (embedTally b))).symm

/-! ## 4. Integer S(n) Budget Results (External Metatheoretic Accounting in `Nat`/`Fin`) -/

/-- Policy L2 Grammar: delimited unary `{mark, delim}` (`g = 2`) plus 1 fresh polarity
glyph `minus` (`g = 3`). -/
inductive SignedUnaryGlyph where
  | mark  : SignedUnaryGlyph
  | delim : SignedUnaryGlyph
  | minus : SignedUnaryGlyph
  deriving DecidableEq, Repr

def encodePosUnary : Tally → List SignedUnaryGlyph
  | .empty    => [.delim]
  | .extend n => .mark :: encodePosUnary n

theorem encodePosUnary_inj : ∀ m n : Tally, encodePosUnary m = encodePosUnary n → m = n
  | .empty, .empty, _ => rfl
  | .empty, .extend _, h => by cases h
  | .extend _, .empty, h => by cases h
  | .extend m, .extend n, h =>
      congrArg Tally.extend (encodePosUnary_inj m n (List.cons.inj h).2)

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

/-- Policy L2 Upper Bound (`k = 1` fresh glyph, total `g = 3`):
all integers in `BalInt` are encoded injectively while retaining old positive readings unchanged. -/
theorem encodeSignedUnary_inj (x y : BalInt)
    (h : encodeSignedUnary x = encodeSignedUnary y) : x = y := by
  have hs := encodeSignedUnaryAux_inj (balIntToSigned x) (balIntToSigned y) h
  rw [← signedToBalInt_balIntToSigned x, ← signedToBalInt_balIntToSigned y, hs]

/-- Policy L2 Lower Bound (`k = 0` fails under single-word meaning retention):
if every single delimited unary word `|^n #` over `{mark, delim}` retains its positive
reading `embedTally n`, no such word can represent `bNegOne` (`-1`).
Together with `encodeSignedUnary_inj`, this establishes exact minimum increment `k = 1` (`g = 3`). -/
theorem int_g2_zero_fresh_glyph_fails :
    ¬ ∃ n : Tally, embedTally n = bNegOne := by
  intro ⟨n, hn⟩
  have hs := congrArg balIntToSigned hn
  cases n <;> cases hs

/-- Contrast: if the permitted composition grammar ALREADY admits ordered pairs of
delimited unary words `(w1, w2)` over `{mark, delim}` (`g = 2`, `k = 0` fresh glyphs),
normalized balance pairs encode all of `BalInt` injectively with `g = 2`. -/
inductive UnaryGlyph where
  | mark  : UnaryGlyph
  | delim : UnaryGlyph
  deriving DecidableEq, Repr

def encodeUnary : Tally → List UnaryGlyph
  | .empty    => [.delim]
  | .extend n => .mark :: encodeUnary n

theorem encodeUnary_prefix_free :
    ∀ m n : Tally, ∀ r₁ r₂ : List UnaryGlyph,
      encodeUnary m ++ r₁ = encodeUnary n ++ r₂ → m = n ∧ r₁ = r₂
  | .empty, .empty, _, _, h => by
      simp only [encodeUnary, List.cons_append, List.nil_append] at h
      exact ⟨rfl, (List.cons.inj h).2⟩
  | .empty, .extend _, _, _, h => by
      simp only [encodeUnary, List.cons_append, List.nil_append] at h; cases h
  | .extend _, .empty, _, _, h => by
      simp only [encodeUnary, List.cons_append, List.nil_append] at h; cases h
  | .extend m, .extend n, r₁, r₂, h => by
      simp only [encodeUnary, List.cons_append] at h
      have ⟨hmn, hr⟩ := encodeUnary_prefix_free m n r₁ r₂ (List.cons.inj h).2
      exact ⟨congrArg Tally.extend hmn, hr⟩

def encodePairUnaryAux : SignedInt → List UnaryGlyph
  | .zero  => encodeUnary .empty ++ encodeUnary .empty
  | .pos a => encodeUnary (.extend a) ++ encodeUnary .empty
  | .neg b => encodeUnary .empty ++ encodeUnary (.extend b)

def encodePairUnary (z : BalInt) : List UnaryGlyph :=
  encodePairUnaryAux (balIntToSigned z)

theorem encodePairUnaryAux_inj : ∀ s₁ s₂ : SignedInt,
    encodePairUnaryAux s₁ = encodePairUnaryAux s₂ → s₁ = s₂
  | .zero, .zero, _ => rfl
  | .zero, .pos a, h => by
      have ⟨h1, _⟩ := encodeUnary_prefix_free .empty (.extend a) (encodeUnary .empty) (encodeUnary .empty) h
      cases h1
  | .zero, .neg b, h => by
      have ⟨_, h2⟩ := encodeUnary_prefix_free .empty .empty (encodeUnary .empty) (encodeUnary (.extend b)) h
      have h2' : encodeUnary .empty ++ [] = encodeUnary (.extend b) ++ [] := by
        simpa using h2
      have ⟨h3, _⟩ := encodeUnary_prefix_free .empty (.extend b) [] [] h2'
      cases h3
  | .pos a, .zero, h => by
      have ⟨h1, _⟩ := encodeUnary_prefix_free (.extend a) .empty (encodeUnary .empty) (encodeUnary .empty) h
      cases h1
  | .pos a, .pos b, h => by
      have ⟨h1, _⟩ := encodeUnary_prefix_free (.extend a) (.extend b) (encodeUnary .empty) (encodeUnary .empty) h
      exact congrArg SignedInt.pos (tally_inj h1)
  | .pos a, .neg b, h => by
      have ⟨h1, _⟩ := encodeUnary_prefix_free (.extend a) .empty (encodeUnary .empty) (encodeUnary (.extend b)) h
      cases h1
  | .neg a, .zero, h => by
      have ⟨_, h2⟩ := encodeUnary_prefix_free .empty .empty (encodeUnary (.extend a)) (encodeUnary .empty) h
      have h2' : encodeUnary (.extend a) ++ [] = encodeUnary .empty ++ [] := by
        simpa using h2
      have ⟨h3, _⟩ := encodeUnary_prefix_free (.extend a) .empty [] [] h2'
      cases h3
  | .neg a, .pos b, h => by
      have ⟨h1, _⟩ := encodeUnary_prefix_free .empty (.extend b) (encodeUnary (.extend a)) (encodeUnary .empty) h
      cases h1
  | .neg a, .neg b, h => by
      have ⟨_, h2⟩ := encodeUnary_prefix_free .empty .empty (encodeUnary (.extend a)) (encodeUnary (.extend b)) h
      have h2' : encodeUnary (.extend a) ++ [] = encodeUnary (.extend b) ++ [] := by
        simpa using h2
      have ⟨h3, _⟩ := encodeUnary_prefix_free (.extend a) (.extend b) [] [] h2'
      exact congrArg SignedInt.neg (tally_inj h3)

theorem encodePairUnary_inj (x y : BalInt)
    (h : encodePairUnary x = encodePairUnary y) : x = y := by
  have hs := encodePairUnaryAux_inj (balIntToSigned x) (balIntToSigned y) h
  rw [← signedToBalInt_balIntToSigned x, ← signedToBalInt_balIntToSigned y, hs]

/-- Policy L1 & L3 exact cardinality witness (external accounting in `Nat`/`Fin`):
The differences `{a - b | a, b ∈ [0, N-1]}` injectively cover all `2N - 1` classes
`-(N-1), ..., +(N-1)` (and for `[-M, +M]`, exact count is `2M + 1`). -/
def natToTally : Nat → Tally
  | 0     => .empty
  | n + 1 => .extend (natToTally n)

def symmetricRange (M : Nat) (i : Fin (2 * M + 1)) : BalInt :=
  if i.val ≤ M then
    bMk (natToTally i.val) .empty
  else
    bMk .empty (natToTally (i.val - M))

theorem natToTally_inj : ∀ a b : Nat, natToTally a = natToTally b → a = b
  | 0, 0, _ => rfl
  | 0, _ + 1, h => False.elim (Tally.noConfusion h)
  | _ + 1, 0, h => False.elim (Tally.noConfusion h)
  | a + 1, b + 1, h => congrArg Nat.succ (natToTally_inj a b (tally_inj h))

theorem symmetricRange_inj (M : Nat) (i j : Fin (2 * M + 1))
    (h : symmetricRange M i = symmetricRange M j) : i = j := by
  unfold symmetricRange at h
  split at h <;> split at h
  · exact Fin.ext (natToTally_inj i.val j.val (embedTally_inj h))
  · rename_i hi hj
    have heq : balEquiv (natToTally i.val, .empty) (.empty, natToTally (j.val - M)) :=
      Quotient.exact h
    dsimp only [balEquiv] at heq
    rw [tAdd_empty_left] at heq
    cases hjSub : j.val - M with
    | zero => omega
    | succ k =>
        rw [hjSub] at heq
        exact False.elim (tally_sep _ heq)
  · rename_i hi hj
    have heq : balEquiv (.empty, natToTally (i.val - M)) (natToTally j.val, .empty) :=
      Quotient.exact h
    dsimp only [balEquiv] at heq
    rw [tAdd_empty_left] at heq
    cases hiSub : i.val - M with
    | zero => omega
    | succ k =>
        rw [hiSub] at heq
        exact False.elim (tally_sep _ heq.symm)
  · rename_i hi hj
    have heq : balEquiv (.empty, natToTally (i.val - M)) (.empty, natToTally (j.val - M)) :=
      Quotient.exact h
    dsimp only [balEquiv] at heq
    rw [tAdd_empty_left, tAdd_empty_left] at heq
    have hsub := natToTally_inj (j.val - M) (i.val - M) heq
    exact Fin.ext (by omega)

/-! ## 5. Post-construction comparison with conventional `Int` -/

def tallyToNat : Tally → Nat
  | .empty    => 0
  | .extend n => Nat.succ (tallyToNat n)

theorem tallyToNat_natToTally (n : Nat) : tallyToNat (natToTally n) = n := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg Nat.succ ih

theorem natToTally_tallyToNat (t : Tally) : natToTally (tallyToNat t) = t := by
  induction t with
  | empty => rfl
  | extend t ih => exact congrArg Tally.extend ih

theorem tallyToNat_add (a b : Tally) :
    tallyToNat (tAdd a b) = tallyToNat a + tallyToNat b := by
  induction b with
  | empty => rfl
  | extend b ih =>
      simp only [tAdd, tallyToNat, Nat.add_succ]
      exact congrArg Nat.succ ih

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
      rw [tallyToNat_natToTally]
      show (n : Int) - 0 = (n : Int)
      omega
  | negSucc n =>
      show (tallyToNat .empty : Int) - (tallyToNat (natToTally (n + 1)) : Int) = Int.negSucc n
      rw [tallyToNat_natToTally]
      show (0 : Int) - ((n + 1 : Nat) : Int) = Int.negSucc n
      omega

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
        rw [tAdd_empty_right]
        exact ht
    | negSucc n =>
        show bMk .empty (natToTally (n + 1)) = bMk a b
        apply bMk_sound
        have h' : (tallyToNat a : Int) - (tallyToNat b : Int) = -((n + 1 : Nat) : Int) := h
        have hn : tallyToNat a + (n + 1) = tallyToNat b := by omega
        have ht : tAdd a (natToTally (n + 1)) = b := by
          rw [← natToTally_tallyToNat (tAdd a (natToTally (n + 1))),
              tallyToNat_add, tallyToNat_natToTally, hn, natToTally_tallyToNat]
        rw [tAdd_empty_left]
        exact ht.symm

theorem balIntToInt_add (x y : BalInt) :
    balIntToInt (bAdd x y) = balIntToInt x + balIntToInt y := by
  induction x using Quotient.ind with
  | _ px =>
    induction y using Quotient.ind with
    | _ py =>
      cases px with | mk a b =>
      cases py with | mk c d =>
      show (tallyToNat (tAdd a c) : Int) - (tallyToNat (tAdd b d) : Int) =
           ((tallyToNat a : Int) - (tallyToNat b : Int)) +
           ((tallyToNat c : Int) - (tallyToNat d : Int))
      rw [tallyToNat_add, tallyToNat_add]
      omega

theorem balIntToInt_neg (x : BalInt) :
    balIntToInt (bNeg x) = - balIntToInt x := by
  induction x using Quotient.ind with
  | _ p =>
    cases p with | mk a b =>
    show (tallyToNat b : Int) - (tallyToNat a : Int) =
         - ((tallyToNat a : Int) - (tallyToNat b : Int))
    omega

theorem balIntToInt_embed (n : Tally) :
    balIntToInt (embedTally n) = (tallyToNat n : Int) := by
  show (tallyToNat n : Int) - (tallyToNat .empty : Int) = (tallyToNat n : Int)
  show (tallyToNat n : Int) - 0 = (tallyToNat n : Int)
  omega

/-- Full algebraic isomorphism between constructed `BalInt` and conventional `Int`,
proved strictly AFTER constructing `BalInt` and proving its intrinsic laws. -/
theorem balInt_iso_int :
    (∀ k : Int, balIntToInt (intToBalInt k) = k) ∧
    (∀ z : BalInt, intToBalInt (balIntToInt z) = z) ∧
    (balIntToInt bZero = 0) ∧
    (∀ x y : BalInt, balIntToInt (bAdd x y) = balIntToInt x + balIntToInt y) ∧
    (∀ x : BalInt, balIntToInt (bNeg x) = - balIntToInt x) ∧
    (∀ n : Tally, balIntToInt (embedTally n) = (tallyToNat n : Int)) :=
  ⟨balIntToInt_intToBalInt, intToBalInt_balIntToInt, rfl,
   balIntToInt_add, balIntToInt_neg, balIntToInt_embed⟩

/-! ## Axiom reports for all main theorems -/

#print axioms tally_no_neg_one
#print axioms tally_balance_obstructed
#print axioms balEquiv_trans
#print axioms cm_noncancellative_trans_fails
#print axioms balEquiv_shift
#print axioms balRecord_distinct_same_balance
#print axioms bAdd_assoc
#print axioms bAdd_comm
#print axioms bAdd_neg_right
#print axioms bAdd_neg_left
#print axioms embedTally_add
#print axioms embedTally_inj
#print axioms balInt_is_difference
#print axioms balInt_solves_all_balances
#print axioms balInt_universal_property
#print axioms balIntToSigned_signedToBalInt
#print axioms signedToBalInt_balIntToSigned
#print axioms balInt_ne_isApart
#print axioms group_generated_by_tally_is_comm
#print axioms bInt_sufficient
#print axioms cm_int_drop_inj_z2
#print axioms cm_int_drop_inj_z3
#print axioms cm_int_drop_inv_tally
#print axioms cm_int_drop_gen_extra
#print axioms cm_int_drop_hom_shifted
#print axioms cm_int_drop_assoc_loop
#print axioms encodeSignedUnary_inj
#print axioms int_g2_zero_fresh_glyph_fails
#print axioms encodePairUnary_inj
#print axioms symmetricRange_inj
#print axioms balInt_iso_int

end SnInt
