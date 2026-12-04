import Std

/-!
# Core-Only Eisenstein Star-Ring Semantics for Tao Laurent Products & Conjecture 2(b) Parity

Core Lean 4.33.0 only (zero Mathlib, zero `sorry`, zero `native_decide`,
zero custom declarations). AuthorityEffect: None.

Replaces the Mathlib `ℂ` layer of `fm/lean/MUB/MubTaoLaurent.lean` with a
universal core-only `EisensteinStarRing R` structure instantiated on
`Z[ω] = Pair` (historical `MubTaoLaurent.lean` and
`Conjecture2GeneralMechanization.lean` preserved byte-identical):
1. Section 1: multiplicative matrix-entry Laurent products over Carroll's Tao
   phase table satisfy `star (laurentExpr R mask) * laurentExpr R mask = ofInt 9`
   in every `EisensteinStarRing R` across all 20 balanced 6-row masks, plus the
   concrete `Z[ω]` corollary and unbalanced-mask negative control (`mask = 0`).
2. Section 2: bit-mask-free Tao positive-row norm identity
   (`tao_distinct_positive_rows`, `tao_not_balanced`) plus scalar `Int`
   odd-parity and anti-parallel pairing arithmetic identities from
   `Conjecture2GeneralMechanization.lean` (`alpha2_is_odd`,
   `sign_partition_exp_is_odd`, `odd_parity_monomial_vanishing`,
   `pairwise_column_cancellation_odd_partition`,
   `anti_parallel_pairing_sum_zero`,
   `permuted_anti_parallel_pairing_sum_zero`; explicitly omitting its
   hardcoded row-count `ModuliClass` table). Scope boundary: these scalar
   `Int` arithmetic identities do not by themselves prove matrix-level
   Fourier vanishing of `G_H`.
-/

namespace MUB.TaoLaurentRing

-- ============================================================================
-- Section 1: Eisenstein Integer-Pair Arithmetic & Universal `EisensteinStarRing`
-- ============================================================================

/-- Recorded Carroll phase-exponent table for Tao's isolated matrix `S_6` mod 3. -/
def phaseTable (r c : Nat) : Int :=
  match r, c with
  | 0, _ => 0
  | 1, 0 => 0 | 1, 1 => 0 | 1, 2 => 1 | 1, 3 => 1 | 1, 4 => 2 | 1, 5 => 2
  | 2, 0 => 0 | 2, 1 => 1 | 2, 2 => 0 | 2, 3 => 2 | 2, 4 => 2 | 2, 5 => 1
  | 3, 0 => 0 | 3, 1 => 1 | 3, 2 => 2 | 3, 3 => 0 | 3, 4 => 1 | 3, 5 => 2
  | 4, 0 => 0 | 4, 1 => 2 | 4, 2 => 2 | 4, 3 => 1 | 4, 4 => 0 | 4, 5 => 1
  | 5, 0 => 0 | 5, 1 => 2 | 5, 2 => 1 | 5, 3 => 2 | 5, 4 => 1 | 5, 5 => 0
  | _, _ => 0

def maskSign (mask : Fin 64) (r : Fin 6) : Int :=
  if mask.val / 2 ^ r.val % 2 = 1 then 1 else -1

def maskPositiveCount (mask : Fin 64) : Nat :=
  (List.finRange 6).countP fun r => maskSign mask r == 1

def signedColumnExponent (sign : Fin 6 → Int) (c : Fin 6) : Int :=
  ((List.finRange 6).map fun r => sign r * phaseTable r.val c.val).sum % 3

def signedExponentCount (sign : Fin 6 → Int) (target : Int) : Nat :=
  (List.finRange 6).countP fun c => signedColumnExponent sign c == target

def eisensteinNormSq (x y : Int) : Int := x * x - x * y + y * y

def signedTaoNormSq (sign : Fin 6 → Int) : Int :=
  eisensteinNormSq
    ((signedExponentCount sign 0 : Int) - (signedExponentCount sign 2 : Int))
    ((signedExponentCount sign 1 : Int) - (signedExponentCount sign 2 : Int))

def maskTaoNormSq (mask : Fin 64) : Int := signedTaoNormSq (maskSign mask)

/-- Element `p.1 + p.2 * ω` of `Z[ω]` with `ω^2 = -1 - ω`. -/
abbrev Pair := Int × Int

def addPair (p q : Pair) : Pair := (p.1 + q.1, p.2 + q.2)
def negPair (p : Pair) : Pair := (-p.1, -p.2)
def mulPair (p q : Pair) : Pair :=
  (p.1 * q.1 - p.2 * q.2, p.1 * q.2 + p.2 * q.1 - p.2 * q.2)
def starPair (p : Pair) : Pair := (p.1 - p.2, -p.2)
def normPair (p : Pair) : Int := p.1 * p.1 - p.1 * p.2 + p.2 * p.2
def sumPair (xs : List Pair) : Pair := xs.foldr addPair (0, 0)
def prodPair (xs : List Pair) : Pair := xs.foldr mulPair (1, 0)

def entryPair (r c : Fin 6) : Pair :=
  if phaseTable r.val c.val = 0 then (1, 0)
  else if phaseTable r.val c.val = 1 then (0, 1) else (-1, -1)

def termPair (mask : Fin 64) (r c : Fin 6) : Pair :=
  if maskSign mask r = 1 then entryPair r c else starPair (entryPair r c)

def expressionPair (mask : Fin 64) : Pair :=
  sumPair ((List.finRange 6).map fun c =>
    prodPair ((List.finRange 6).map fun r => termPair mask r c))

theorem entry_pair_norm : ∀ r c : Fin 6, normPair (entryPair r c) = 1 := by decide

theorem balanced_mask_count :
    ((List.finRange 64).filter fun mask => maskPositiveCount mask == 3).length = 20 := by
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
theorem tao_all_balanced_masks :
    ∀ mask : Fin 64, maskPositiveCount mask = 3 → maskTaoNormSq mask = 9 := by
  decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem pair_norm_eq_integer_norm :
    ∀ mask : Fin 64, normPair (expressionPair mask) = maskTaoNormSq mask := by
  decide

/-- Core-only commutative star-ring hosting a primitive cube root `omega`
(`omega^2 = -1 - omega`, `star omega = -1 - omega`) and integer embedding `ofInt`. -/
structure EisensteinStarRing (R : Type) where
  zero : R
  one : R
  omega : R
  add : R → R → R
  neg : R → R
  mul : R → R → R
  star : R → R
  ofInt : Int → R
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  add_comm : ∀ a b, add a b = add b a
  zero_add : ∀ a, add zero a = a
  neg_add_cancel : ∀ a, add (neg a) a = zero
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  mul_comm : ∀ a b, mul a b = mul b a
  one_mul : ∀ a, mul one a = a
  mul_add : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)
  star_add : ∀ a b, star (add a b) = add (star a) (star b)
  star_mul : ∀ a b, star (mul a b) = mul (star a) (star b)
  ofInt_zero : ofInt 0 = zero
  ofInt_one : ofInt 1 = one
  ofInt_add : ∀ x y, ofInt (x + y) = add (ofInt x) (ofInt y)
  ofInt_neg : ∀ x, ofInt (-x) = neg (ofInt x)
  ofInt_mul : ∀ x y, ofInt (x * y) = mul (ofInt x) (ofInt y)
  star_ofInt : ∀ x, star (ofInt x) = ofInt x
  omega_sq : mul omega omega = add (neg one) (neg omega)
  omega_star : star omega = add (neg one) (neg omega)

namespace EisensteinStarRing

variable {RT : Type} (R : EisensteinStarRing RT)

theorem add_zero (a : RT) : R.add a R.zero = a := by
  rw [R.add_comm, R.zero_add]

theorem mul_one (a : RT) : R.mul a R.one = a := by
  rw [R.mul_comm, R.one_mul]

theorem add_mul (a b c : RT) : R.mul (R.add a b) c = R.add (R.mul a c) (R.mul b c) := by
  rw [R.mul_comm, R.mul_add, R.mul_comm c a, R.mul_comm c b]

theorem mul_zero (a : RT) : R.mul a R.zero = R.zero := by
  have h : R.add (R.mul a R.zero) (R.mul a R.zero) = R.mul a R.zero := by
    rw [← R.mul_add, R.zero_add]
  have h1 := congrArg (R.add (R.neg (R.mul a R.zero))) h
  rw [← R.add_assoc, R.neg_add_cancel, R.zero_add] at h1
  exact h1

theorem zero_mul (a : RT) : R.mul R.zero a = R.zero := by
  rw [R.mul_comm, mul_zero]

theorem neg_mul (a b : RT) : R.mul (R.neg a) b = R.neg (R.mul a b) := by
  have hsum : R.add (R.mul (R.neg a) b) (R.mul a b) = R.zero := by
    rw [← add_mul, R.neg_add_cancel, zero_mul]
  have h1 := congrArg (fun x => R.add x (R.neg (R.mul a b))) hsum
  rw [R.add_assoc, R.add_comm (R.mul a b), R.neg_add_cancel, add_zero, R.zero_add] at h1
  exact h1

theorem mul_neg (a b : RT) : R.mul a (R.neg b) = R.neg (R.mul a b) := by
  rw [R.mul_comm, neg_mul, R.mul_comm]

theorem ofInt_sub (x y : Int) : R.ofInt (x - y) = R.add (R.ofInt x) (R.neg (R.ofInt y)) := by
  have h : x - y = x + -y := by omega
  rw [h, R.ofInt_add, R.ofInt_neg]

/-- Unit-norm inverse identity: in any `EisensteinStarRing`, a multiplicative inverse
of a unit-norm element (`star z * z = 1`) equals `star z`. -/
theorem unit_inv_eq_star (z invZ : RT)
    (hnorm : R.mul (R.star z) z = R.one) (hinv : R.mul z invZ = R.one) :
    invZ = R.star z := by
  calc invZ
      = R.mul R.one invZ := (R.one_mul invZ).symm
    _ = R.mul (R.mul (R.star z) z) invZ := by rw [hnorm]
    _ = R.mul (R.star z) (R.mul z invZ) := R.mul_assoc _ _ _
    _ = R.mul (R.star z) R.one := by rw [hinv]
    _ = R.star z := mul_one R _

end EisensteinStarRing

/-- Canonical ring homomorphism `Z[ω] → R` sending `(a, b) ↦ a + b * omega`. -/
def evalPair {RT : Type} (R : EisensteinStarRing RT) (p : Pair) : RT :=
  R.add (R.ofInt p.1) (R.mul (R.ofInt p.2) R.omega)

def sumR {RT : Type} (R : EisensteinStarRing RT) (xs : List RT) : RT :=
  xs.foldr R.add R.zero

def prodR {RT : Type} (R : EisensteinStarRing RT) (xs : List RT) : RT :=
  xs.foldr R.mul R.one

def taoEntryR {RT : Type} (R : EisensteinStarRing RT) (r c : Fin 6) : RT :=
  evalPair R (entryPair r c)

def signedTermR {RT : Type} (R : EisensteinStarRing RT) (mask : Fin 64) (r c : Fin 6) : RT :=
  if maskSign mask r = 1 then taoEntryR R r c else R.star (taoEntryR R r c)

def laurentExpr {RT : Type} (R : EisensteinStarRing RT) (mask : Fin 64) : RT :=
  sumR R ((List.finRange 6).map fun c =>
    prodR R ((List.finRange 6).map fun r => signedTermR R mask r c))

theorem evalPair_add {RT : Type} (R : EisensteinStarRing RT) (p q : Pair) :
    evalPair R (addPair p q) = R.add (evalPair R p) (evalPair R q) := by
  unfold evalPair addPair
  rw [R.ofInt_add, R.ofInt_add, R.add_mul]
  rw [R.add_assoc, R.add_assoc]
  apply congrArg (R.add (R.ofInt p.1))
  rw [← R.add_assoc, R.add_comm (R.ofInt q.1), R.add_assoc]

theorem evalPair_mul {RT : Type} (R : EisensteinStarRing RT) (p q : Pair) :
    evalPair R (mulPair p q) = R.mul (evalPair R p) (evalPair R q) := by
  rcases p with ⟨a, b⟩
  rcases q with ⟨c, d⟩
  unfold evalPair mulPair
  have hRHS :
      R.mul (R.add (R.ofInt a) (R.mul (R.ofInt b) R.omega))
            (R.add (R.ofInt c) (R.mul (R.ofInt d) R.omega)) =
      R.add
        (R.add (R.ofInt (a * c)) (R.neg (R.ofInt (b * d))))
        (R.mul (R.add (R.add (R.ofInt (a * d)) (R.ofInt (b * c))) (R.neg (R.ofInt (b * d))))
               R.omega) := by
    rw [R.add_mul, R.mul_add, R.mul_add]
    have h1 : R.mul (R.ofInt a) (R.ofInt c) = R.ofInt (a * c) := (R.ofInt_mul a c).symm
    have h2 : R.mul (R.ofInt a) (R.mul (R.ofInt d) R.omega) = R.mul (R.ofInt (a * d)) R.omega := by
      rw [← R.mul_assoc, ← R.ofInt_mul]
    have h3 : R.mul (R.mul (R.ofInt b) R.omega) (R.ofInt c) = R.mul (R.ofInt (b * c)) R.omega := by
      rw [R.mul_assoc, R.mul_comm R.omega (R.ofInt c), ← R.mul_assoc, ← R.ofInt_mul]
    have h4 : R.mul (R.mul (R.ofInt b) R.omega) (R.mul (R.ofInt d) R.omega) =
        R.add (R.neg (R.ofInt (b * d))) (R.mul (R.neg (R.ofInt (b * d))) R.omega) := by
      calc R.mul (R.mul (R.ofInt b) R.omega) (R.mul (R.ofInt d) R.omega)
          = R.mul (R.mul (R.ofInt b) (R.ofInt d)) (R.mul R.omega R.omega) := by
              rw [R.mul_assoc, R.mul_comm R.omega (R.mul (R.ofInt d) R.omega),
                  R.mul_assoc (R.ofInt d), ← R.mul_assoc]
        _ = R.mul (R.ofInt (b * d)) (R.add (R.neg R.one) (R.neg R.omega)) := by
              rw [← R.ofInt_mul, R.omega_sq]
        _ = R.add (R.mul (R.ofInt (b * d)) (R.neg R.one))
                  (R.mul (R.ofInt (b * d)) (R.neg R.omega)) := R.mul_add _ _ _
        _ = R.add (R.neg (R.ofInt (b * d))) (R.mul (R.neg (R.ofInt (b * d))) R.omega) := by
              rw [R.mul_neg, R.mul_one, R.mul_neg, ← R.neg_mul]
    rw [h1, h2, h3, h4]
    rw [R.add_mul, R.add_mul]
    let A := R.ofInt (a * c)
    let B := R.mul (R.ofInt (a * d)) R.omega
    let C := R.mul (R.ofInt (b * c)) R.omega
    let D := R.neg (R.ofInt (b * d))
    let E := R.mul (R.neg (R.ofInt (b * d))) R.omega
    change R.add (R.add A B) (R.add C (R.add D E)) =
      R.add (R.add A D) (R.add (R.add B C) E)
    rw [R.add_assoc A B, R.add_assoc A D]
    apply congrArg (R.add A)
    calc R.add B (R.add C (R.add D E))
        = R.add (R.add B C) (R.add D E) := (R.add_assoc B C (R.add D E)).symm
      _ = R.add (R.add D E) (R.add B C) := R.add_comm _ _
      _ = R.add D (R.add E (R.add B C)) := R.add_assoc D E (R.add B C)
      _ = R.add D (R.add (R.add B C) E) := by rw [R.add_comm E (R.add B C)]
  rw [hRHS, R.ofInt_sub, R.ofInt_sub, R.ofInt_add]

theorem evalPair_star {RT : Type} (R : EisensteinStarRing RT) (p : Pair) :
    evalPair R (starPair p) = R.star (evalPair R p) := by
  rcases p with ⟨a, b⟩
  unfold evalPair starPair
  rw [R.star_add, R.star_mul, R.star_ofInt, R.star_ofInt, R.omega_star,
      R.mul_add, R.mul_neg, R.mul_one, R.mul_neg, ← R.neg_mul,
      R.ofInt_sub, R.ofInt_neg, R.add_assoc]

theorem evalPair_mul_star {RT : Type} (R : EisensteinStarRing RT) (p : Pair) :
    R.mul (R.star (evalPair R p)) (evalPair R p) = R.ofInt (normPair p) := by
  rw [← evalPair_star, ← evalPair_mul]
  have hmul : mulPair (starPair p) p = (normPair p, 0) := by
    rcases p with ⟨a, b⟩
    simp only [mulPair, starPair, normPair, Prod.mk.injEq]
    constructor <;> grind
  rw [hmul]
  unfold evalPair
  rw [R.ofInt_zero, R.zero_mul, R.add_zero]

theorem evalPair_sum {RT : Type} (R : EisensteinStarRing RT) (xs : List Pair) :
    evalPair R (sumPair xs) = sumR R (xs.map (evalPair R)) := by
  induction xs with
  | nil =>
    unfold sumPair sumR evalPair
    simp only [List.foldr_nil, List.map_nil, R.ofInt_zero, R.zero_mul, R.add_zero]
  | cons p ps ih =>
    change evalPair R (addPair p (sumPair ps)) = R.add (evalPair R p) (sumR R (ps.map (evalPair R)))
    rw [evalPair_add, ih]

theorem evalPair_prod {RT : Type} (R : EisensteinStarRing RT) (xs : List Pair) :
    evalPair R (prodPair xs) = prodR R (xs.map (evalPair R)) := by
  induction xs with
  | nil =>
    unfold prodPair prodR evalPair
    simp only [List.foldr_nil, List.map_nil, R.ofInt_one, R.ofInt_zero, R.zero_mul, R.add_zero]
  | cons p ps ih =>
    change evalPair R (mulPair p (prodPair ps)) = R.mul (evalPair R p) (prodR R (ps.map (evalPair R)))
    rw [evalPair_mul, ih]

private theorem evalPair_term {RT : Type} (R : EisensteinStarRing RT)
    (mask : Fin 64) (r c : Fin 6) :
    evalPair R (termPair mask r c) = signedTermR R mask r c := by
  unfold termPair signedTermR taoEntryR
  split <;> simp [evalPair_star]

theorem evalPair_expression {RT : Type} (R : EisensteinStarRing RT) (mask : Fin 64) :
    evalPair R (expressionPair mask) = laurentExpr R mask := by
  unfold expressionPair laurentExpr
  rw [evalPair_sum, List.map_map]
  apply congrArg (sumR R)
  apply List.map_congr_left
  intro c _
  change evalPair R (prodPair _) = prodR R _
  rw [evalPair_prod, List.map_map]
  apply congrArg (prodR R)
  apply List.map_congr_left
  intro r _
  exact evalPair_term R mask r c

theorem tao_entry_unit_norm {RT : Type} (R : EisensteinStarRing RT) (r c : Fin 6) :
    R.mul (R.star (taoEntryR R r c)) (taoEntryR R r c) = R.one := by
  unfold taoEntryR
  rw [evalPair_mul_star, entry_pair_norm r c, R.ofInt_one]

/-- Universal core-only Tao balanced-mask Laurent theorem: in EVERY
`EisensteinStarRing R`, every balanced 6-row mask (`maskPositiveCount = 3`)
gives squared modulus `star (laurentExpr R mask) * laurentExpr R mask = ofInt 9`. -/
theorem tao_all_balanced_laurent_ring {RT : Type} (R : EisensteinStarRing RT)
    (mask : Fin 64) (h : maskPositiveCount mask = 3) :
    R.mul (R.star (laurentExpr R mask)) (laurentExpr R mask) = R.ofInt 9 := by
  rw [← evalPair_expression, evalPair_mul_star, pair_norm_eq_integer_norm,
      tao_all_balanced_masks mask h]

/-- Concrete `EisensteinStarRing` instance on `Z[ω] = Pair`. -/
def ZOmega.asEisensteinStarRing : EisensteinStarRing Pair where
  zero := (0, 0)
  one := (1, 0)
  omega := (0, 1)
  add := addPair
  neg := negPair
  mul := mulPair
  star := starPair
  ofInt := fun n => (n, 0)
  add_assoc := fun ⟨a1, a2⟩ ⟨b1, b2⟩ ⟨c1, c2⟩ => by
    simp only [addPair, Prod.mk.injEq]; constructor <;> omega
  add_comm := fun ⟨a1, a2⟩ ⟨b1, b2⟩ => by
    simp only [addPair, Prod.mk.injEq]; constructor <;> omega
  zero_add := fun ⟨a1, a2⟩ => by simp [addPair]
  neg_add_cancel := fun ⟨a1, a2⟩ => by
    simp only [addPair, negPair, Prod.mk.injEq]; constructor <;> omega
  mul_assoc := fun ⟨a1, a2⟩ ⟨b1, b2⟩ ⟨c1, c2⟩ => by
    simp only [mulPair, Prod.mk.injEq]; constructor <;> grind
  mul_comm := fun ⟨a1, a2⟩ ⟨b1, b2⟩ => by
    simp only [mulPair, Prod.mk.injEq]; constructor <;> grind
  one_mul := fun ⟨a1, a2⟩ => by simp [mulPair]
  mul_add := fun ⟨a1, a2⟩ ⟨b1, b2⟩ ⟨c1, c2⟩ => by
    simp only [mulPair, addPair, Prod.mk.injEq]; constructor <;> grind
  star_add := fun ⟨a1, a2⟩ ⟨b1, b2⟩ => by
    simp only [starPair, addPair, Prod.mk.injEq]; constructor <;> omega
  star_mul := fun ⟨a1, a2⟩ ⟨b1, b2⟩ => by
    simp only [starPair, mulPair, Prod.mk.injEq]; constructor <;> grind
  ofInt_zero := rfl
  ofInt_one := rfl
  ofInt_add := fun _ _ => rfl
  ofInt_neg := fun _ => rfl
  ofInt_mul := fun x y => by simp [mulPair]
  star_ofInt := fun x => by simp [starPair]
  omega_sq := by decide
  omega_star := by decide

/-- Concrete `Z[ω]` corollary of `tao_all_balanced_laurent_ring`. -/
theorem tao_all_balanced_laurent_zomega (mask : Fin 64) (h : maskPositiveCount mask = 3) :
    mulPair (starPair (laurentExpr ZOmega.asEisensteinStarRing mask))
            (laurentExpr ZOmega.asEisensteinStarRing mask) = (9, 0) :=
  tao_all_balanced_laurent_ring ZOmega.asEisensteinStarRing mask h

/-- Negative control: the unbalanced all-negative mask (`mask = 0`, 0 positive rows)
has squared modulus `36 ≠ 9`, demonstrating that the balanced-mask condition is load-bearing. -/
theorem unbalanced_mask_zero_norm_ne_nine :
    maskPositiveCount 0 = 0 ∧
    normPair (expressionPair 0) = 36 ∧
    normPair (expressionPair 0) ≠ 9 := by decide

-- ============================================================================
-- Section 2: Bit-Mask-Free Tao Row Norm & Scalar Int Odd-Parity Arithmetic
-- (From `Conjecture2GeneralMechanization.lean`, omitting `ModuliClass`.
--  Scope boundary: `tao_distinct_positive_rows` and `tao_not_balanced` check
--  Tao's recorded phase table; the remaining lemmas below are scalar `Int`
--  odd-parity and anti-parallel pairing arithmetic identities and do not by
--  themselves assert matrix-level Fourier vanishing of `G_H`.)
-- ============================================================================

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
/-- Every choice of three distinct positive rows yields Tao norm squared `9`,
without relying on 6-bit mask decoding. -/
theorem tao_distinct_positive_rows :
    ∀ a b c : Fin 6, a ≠ b → a ≠ c → b ≠ c →
      signedTaoNormSq (fun r => if r = a ∨ r = b ∨ r = c then 1 else -1) = 9 := by
  decide

def gamma1 : Fin 6 → Int
  | 0 => 1 | 1 => 1 | 2 => 1
  | 3 => -1 | 4 => -1 | 5 => -1

def isBalancedResidueCounts (n0 n1 n2 : Nat) : Prop :=
  n0 = 2 ∧ n1 = 2 ∧ n2 = 2

/-- For `gamma1 = (1, 1, 1, -1, -1, -1)`, Tao's residue counts `(3, 0, 3)` are
strictly unbalanced (`≠ (2, 2, 2)`). -/
theorem tao_not_balanced :
    ¬ isBalancedResidueCounts
      (signedExponentCount gamma1 0)
      (signedExponentCount gamma1 1)
      (signedExponentCount gamma1 2) := by
  intro ⟨h0, _, _⟩
  have hec : signedExponentCount gamma1 0 = 3 := by decide
  omega

def alpha2 (m : Fin 4) : Int := 6 * (m.val : Int) - 9
def beta2 (m : Fin 4) : Int := -alpha2 m
def paritySign (k : Int) : Int := if k % 2 == 0 then 1 else -1

theorem alpha2_explicit_values (m : Fin 4) :
    alpha2 m = -9 ∨ alpha2 m = -3 ∨ alpha2 m = 3 ∨ alpha2 m = 9 := by
  revert m; decide

theorem alpha2_is_odd (m : Fin 4) : alpha2 m % 2 ≠ 0 := by
  revert m; decide

/-- Both `Fin 4` cubic parity factors vanish (`1 + (-1)^(alpha2 m) = 0` and
`1 + (-1)^(beta2 m) = 0`). These are pure parity identities on `Fin 4`. -/
theorem conjecture2b_tensor_factors_vanish (m : Fin 4) :
    (1 + paritySign (alpha2 m) = 0) ∧ (1 + paritySign (beta2 m) = 0) := by
  revert m; decide

def signPartitionExp (n : Int) (m : Fin 4) : Int :=
  n * (2 * (m.val : Int) - 3)

theorem sign_partition_exp_is_odd (n : Int) (hn : n = 1 ∨ n = 3) (m : Fin 4) :
    signPartitionExp n m % 2 ≠ 0 := by
  rcases hn with rfl | rfl <;> revert m <;> decide

theorem sign_partition_exp_parity_sign (n : Int) (hn : n = 1 ∨ n = 3) (m : Fin 4) :
    paritySign (signPartitionExp n m) = -1 := by
  rcases hn with rfl | rfl <;> revert m <;> decide

/-- Scalar `Int` odd-parity cancellation identity: for `n ∈ {1, 3}` and `m : Fin 4`,
`w + paritySign (signPartitionExp n m) * w = 0`. Does not by itself assert
matrix-level Fourier vanishing. -/
theorem odd_parity_monomial_vanishing (w : Int) (n : Int) (hn : n = 1 ∨ n = 3) (m : Fin 4) :
    w + paritySign (signPartitionExp n m) * w = 0 := by
  rw [sign_partition_exp_parity_sign n hn m]
  omega

/-- Scalar `Int` three-pair odd-parity cancellation identity. Does not by itself
assert matrix-level Fourier vanishing. -/
theorem pairwise_column_cancellation_odd_partition (w0 w1 w2 : Int) (n : Int)
    (hn : n = 1 ∨ n = 3) (m : Fin 4) :
    let sigma := paritySign (signPartitionExp n m)
    (w0 + sigma * w0) + (w1 + sigma * w1) + (w2 + sigma * w2) = 0 := by
  intro sigma
  have hsigma : sigma = -1 := sign_partition_exp_parity_sign n hn m
  rw [hsigma]
  omega

/-- Scalar `Int` anti-parallel pairing sum identity on three summands. -/
theorem anti_parallel_pairing_sum_zero (p0 p1 p2 : Int) :
    (p0 + p1 + p2) + (-p0 + -p1 + -p2) = 0 := by omega

/-- Scalar `Int` anti-parallel pairing sum identity under the two nontrivial
cyclic permutations of three summands. -/
theorem permuted_anti_parallel_pairing_sum_zero (p0 p1 p2 : Int) :
    ((p0 + p1 + p2) + (-p1 + -p2 + -p0) = 0) ∧
    ((p0 + p1 + p2) + (-p2 + -p0 + -p1) = 0) := by
  constructor <;> omega

end MUB.TaoLaurentRing
