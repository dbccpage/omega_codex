import Aleph.«0.1.5.2.0.BalanceCompletion»

/-!
# Gaussian integers over the balance completion

AuthorityEffect: None.

Constructs `SnGauss` (`re, im : BalInt`), proves its commutative ring, norm,
integral-domain, division-obstruction, and universal-property laws, and records
four `IntRingExtension` independence countermodels.
-/

set_option autoImplicit false

/-!
# Gaussian integers over the balance quotient

A pair of balances supplies the real and imaginary components. The ring laws and universal property specify the admitted ring and square root of minus one.

Source: TheLibraryOfBabel/aleph_001.lean at 62385639f939, lines 3892–4758.
-/

namespace Aleph.Arithmetic.Gaussian

open Aleph.GeneratedCounting
open Aleph.Arithmetic.Balance

/-! ## 4.1 Gaussian Integer Carrier `SnGauss` & Commutative Ring Structure -/

/-- Complex / Gaussian integer balance pair `(re, im)` over `BalInt` (`Z[i]`).
Retains analytic continuum completion `Q[i] → C` explicitly as a separate boundary. -/
structure SnGauss where
  re : BalInt
  im : BalInt
  deriving DecidableEq

theorem snGauss_ext {z w : SnGauss} (hre : z.re = w.re) (him : z.im = w.im) : z = w := by
  cases z; cases w; simp_all

theorem snGauss_ne_isApart : Aleph.Apartness.IsApart (fun x y : SnGauss => x ≠ y) :=
  Aleph.Apartness.decidableEq_ne_isApart

def gZero : SnGauss := ⟨bZero, bZero⟩
def gOne  : SnGauss := ⟨bOne, bZero⟩
def gI    : SnGauss := ⟨bZero, bOne⟩

def gAdd (z w : SnGauss) : SnGauss := ⟨bAdd z.re w.re, bAdd z.im w.im⟩
def gNeg (z : SnGauss) : SnGauss := ⟨bNeg z.re, bNeg z.im⟩

def bSub (x y : BalInt) : BalInt := bAdd x (bNeg y)

def gMul (z w : SnGauss) : SnGauss :=
  ⟨bSub (bMul z.re w.re) (bMul z.im w.im), bAdd (bMul z.re w.im) (bMul z.im w.re)⟩

def gConj (z : SnGauss) : SnGauss := ⟨z.re, bNeg z.im⟩
def gNorm (z : SnGauss) : BalInt := bAdd (bMul z.re z.re) (bMul z.im z.im)

private theorem bSub_neg_neg (x y : BalInt) : bNeg (bSub x y) = bSub (bNeg x) (bNeg y) := by
  dsimp only [bSub]; rw [bNeg_bAdd]

private theorem bAdd_sub_assoc (a b c : BalInt) : bAdd (bAdd a b) (bNeg c) = bAdd a (bAdd b (bNeg c)) :=
  bAdd_assoc a b (bNeg c)

private theorem bBal_swap_mid (a b c d : BalInt) :
    bAdd (bAdd a b) (bAdd c d) = bAdd (bAdd a d) (bAdd c b) := by
  calc
    bAdd (bAdd a b) (bAdd c d)
        = bAdd a (bAdd b (bAdd c d)) := bAdd_assoc a b (bAdd c d)
    _   = bAdd a (bAdd b (bAdd d c)) := by rw [bAdd_comm c d]
    _   = bAdd a (bAdd (bAdd b d) c) := by rw [← bAdd_assoc b d c]
    _   = bAdd a (bAdd (bAdd d b) c) := by rw [bAdd_comm b d]
    _   = bAdd a (bAdd d (bAdd b c)) := by rw [bAdd_assoc d b c]
    _   = bAdd a (bAdd d (bAdd c b)) := by rw [bAdd_comm b c]
    _   = bAdd (bAdd a d) (bAdd c b) := (bAdd_assoc a d (bAdd c b)).symm

private theorem bBal_swap_inner (a b c d : BalInt) :
    bAdd (bAdd a b) (bAdd c d) = bAdd (bAdd a c) (bAdd b d) := by
  calc
    bAdd (bAdd a b) (bAdd c d)
        = bAdd a (bAdd (bAdd b c) d) := by rw [bAdd_assoc a b (bAdd c d), ← bAdd_assoc b c d]
    _   = bAdd a (bAdd (bAdd c b) d) := by rw [bAdd_comm b c]
    _   = bAdd (bAdd a c) (bAdd b d) := by rw [bAdd_assoc c b d, ← bAdd_assoc a c (bAdd b d)]

private theorem bMul_sub_left (x y z : BalInt) :
    bMul x (bSub y z) = bSub (bMul x y) (bMul x z) := by
  dsimp only [bSub]; rw [bMul_distrib_left, bMul_neg_right]

private theorem bMul_sub_right (x y z : BalInt) :
    bMul (bSub x y) z = bSub (bMul x z) (bMul y z) := by
  dsimp only [bSub]; rw [bMul_distrib_right, bMul_neg_left]

theorem gAdd_assoc (x y z : SnGauss) : gAdd (gAdd x y) z = gAdd x (gAdd y z) :=
  snGauss_ext (bAdd_assoc x.re y.re z.re) (bAdd_assoc x.im y.im z.im)

theorem gAdd_comm (x y : SnGauss) : gAdd x y = gAdd y x :=
  snGauss_ext (bAdd_comm x.re y.re) (bAdd_comm x.im y.im)

theorem gAdd_zero_right (x : SnGauss) : gAdd x gZero = x :=
  snGauss_ext (bAdd_zero_right x.re) (bAdd_zero_right x.im)

theorem gAdd_zero_left (x : SnGauss) : gAdd gZero x = x :=
  snGauss_ext (bAdd_zero_left x.re) (bAdd_zero_left x.im)

theorem gAdd_neg_right (x : SnGauss) : gAdd x (gNeg x) = gZero :=
  snGauss_ext (bAdd_neg_right x.re) (bAdd_neg_right x.im)

theorem gAdd_neg_left (x : SnGauss) : gAdd (gNeg x) x = gZero :=
  snGauss_ext (bAdd_neg_left x.re) (bAdd_neg_left x.im)

theorem gMul_comm (x y : SnGauss) : gMul x y = gMul y x := by
  refine snGauss_ext ?_ ?_
  · dsimp only [gMul, bSub]; rw [bMul_comm x.re y.re, bMul_comm x.im y.im]
  · dsimp only [gMul]; rw [bMul_comm x.re y.im, bMul_comm x.im y.re, bAdd_comm]

theorem gMul_zero_right (x : SnGauss) : gMul x gZero = gZero := by
  refine snGauss_ext ?_ ?_ <;>
    simp only [gMul, gZero, bSub, bMul_zero_right, bAdd_zero_right]; rfl

theorem gMul_zero_left (x : SnGauss) : gMul gZero x = gZero :=
  (gMul_comm gZero x).trans (gMul_zero_right x)

theorem gMul_one_right (x : SnGauss) : gMul x gOne = x := by
  refine snGauss_ext ?_ ?_
  · dsimp only [gMul, gOne, bSub]
    rw [bMul_one_right, bMul_zero_right]; have : bNeg bZero = bZero := rfl; rw [this, bAdd_zero_right]
  · dsimp only [gMul, gOne]
    rw [bMul_zero_right, bMul_one_right, bAdd_zero_left]

theorem gMul_one_left (x : SnGauss) : gMul gOne x = x :=
  (gMul_comm gOne x).trans (gMul_one_right x)

theorem gMul_distrib_left (x y z : SnGauss) :
    gMul x (gAdd y z) = gAdd (gMul x y) (gMul x z) := by
  refine snGauss_ext ?_ ?_
  · dsimp only [gMul, gAdd, bSub]
    rw [bMul_distrib_left, bMul_distrib_left, bNeg_bAdd]
    exact bBal_swap_inner (bMul x.re y.re) (bMul x.re z.re) (bNeg (bMul x.im y.im)) (bNeg (bMul x.im z.im))
  · dsimp only [gMul, gAdd]
    rw [bMul_distrib_left, bMul_distrib_left]
    exact bBal_swap_inner (bMul x.re y.im) (bMul x.re z.im) (bMul x.im y.re) (bMul x.im z.re)

theorem gMul_distrib_right (x y z : SnGauss) :
    gMul (gAdd x y) z = gAdd (gMul x z) (gMul y z) := by
  rw [gMul_comm (gAdd x y) z, gMul_distrib_left, gMul_comm z x, gMul_comm z y]

theorem gMul_assoc (x y z : SnGauss) : gMul (gMul x y) z = gMul x (gMul y z) := by
  refine snGauss_ext ?_ ?_
  · dsimp only [gMul, bSub]
    simp only [bMul_distrib_left, bMul_distrib_right, bMul_neg_left, bMul_neg_right,
               bNeg_bAdd, bMul_assoc]
    calc
      bAdd (bAdd (bMul x.re (bMul y.re z.re)) (bNeg (bMul x.im (bMul y.im z.re))))
           (bAdd (bNeg (bMul x.re (bMul y.im z.im))) (bNeg (bMul x.im (bMul y.re z.im))))
          = bAdd (bAdd (bMul x.re (bMul y.re z.re)) (bNeg (bMul x.re (bMul y.im z.im))))
                 (bAdd (bNeg (bMul x.im (bMul y.im z.re))) (bNeg (bMul x.im (bMul y.re z.im)))) :=
              bBal_swap_inner _ _ _ _
      _   = bAdd (bAdd (bMul x.re (bMul y.re z.re)) (bNeg (bMul x.re (bMul y.im z.im))))
                 (bAdd (bNeg (bMul x.im (bMul y.re z.im))) (bNeg (bMul x.im (bMul y.im z.re)))) := by
              rw [bAdd_comm (bNeg (bMul x.im (bMul y.im z.re))) (bNeg (bMul x.im (bMul y.re z.im)))]
  · dsimp only [gMul, bSub]
    simp only [bMul_distrib_left, bMul_distrib_right, bMul_neg_left, bMul_neg_right, bMul_assoc]
    calc
      bAdd (bAdd (bMul x.re (bMul y.re z.im)) (bNeg (bMul x.im (bMul y.im z.im))))
           (bAdd (bMul x.re (bMul y.im z.re)) (bMul x.im (bMul y.re z.re)))
          = bAdd (bAdd (bMul x.re (bMul y.re z.im)) (bMul x.re (bMul y.im z.re)))
                 (bAdd (bNeg (bMul x.im (bMul y.im z.im))) (bMul x.im (bMul y.re z.re))) :=
              bBal_swap_inner _ _ _ _
      _   = bAdd (bAdd (bMul x.re (bMul y.re z.im)) (bMul x.re (bMul y.im z.re)))
                 (bAdd (bMul x.im (bMul y.re z.re)) (bNeg (bMul x.im (bMul y.im z.im)))) := by
              rw [bAdd_comm (bNeg (bMul x.im (bMul y.im z.im))) (bMul x.im (bMul y.re z.re))]

/-! ## 4.2 Embedding, Quadratic Resolution, Conjugation, Norm, Integral Domain, Boundary to `Q[i]` -/

def embedInt (a : BalInt) : SnGauss := ⟨a, bZero⟩

theorem embedInt_inj {a b : BalInt} (h : embedInt a = embedInt b) : a = b :=
  congrArg SnGauss.re h

theorem embedInt_zero : embedInt bZero = gZero := rfl
theorem embedInt_one  : embedInt bOne = gOne := rfl

theorem embedInt_add (a b : BalInt) : embedInt (bAdd a b) = gAdd (embedInt a) (embedInt b) :=
  snGauss_ext rfl (bAdd_zero_right bZero).symm

theorem embedInt_mul (a b : BalInt) : embedInt (bMul a b) = gMul (embedInt a) (embedInt b) := by
  refine snGauss_ext ?_ ?_
  · dsimp only [embedInt, gMul, bSub]
    have hz0 : bNeg bZero = bZero := rfl
    rw [bMul_zero_right, hz0, bAdd_zero_right]
  · dsimp only [embedInt, gMul]
    rw [bMul_zero_right, bMul_zero_left, bAdd_zero_right]

theorem embedInt_neg (a : BalInt) : embedInt (bNeg a) = gNeg (embedInt a) :=
  snGauss_ext rfl rfl

/-- **Resolution of the quadratic obstruction:** `i^2 + 1 = 0` inside `SnGauss`. -/
theorem gI_sq_add_one : gAdd (gMul gI gI) gOne = gZero := by
  refine snGauss_ext ?_ ?_
  · dsimp only [gAdd, gMul, gI, gOne, gZero, bSub]
    rw [bMul_zero_left, bMul_one_right, bAdd_zero_left, bAdd_neg_left]
  · dsimp only [gAdd, gMul, gI, gOne, gZero]
    rw [bMul_zero_left, bMul_zero_right, bAdd_zero_left, bAdd_zero_right]

theorem gI_sq_eq_neg_one : gMul gI gI = gNeg gOne := by
  have h := congrArg (fun u => gAdd u (gNeg gOne)) gI_sq_add_one
  rw [gAdd_assoc, gAdd_neg_right, gAdd_zero_right, gAdd_zero_left] at h
  exact h

theorem gConj_involutive (z : SnGauss) : gConj (gConj z) = z :=
  snGauss_ext rfl (bNeg_bNeg z.im)

theorem gConj_add (z w : SnGauss) : gConj (gAdd z w) = gAdd (gConj z) (gConj w) :=
  snGauss_ext rfl (bNeg_bAdd z.im w.im)

theorem gConj_mul (z w : SnGauss) : gConj (gMul z w) = gMul (gConj z) (gConj w) := by
  refine snGauss_ext ?_ ?_
  · dsimp only [gConj, gMul, bSub]
    rw [bMul_neg_left, bMul_neg_right, bNeg_bNeg]
  · dsimp only [gConj, gMul]
    rw [bMul_neg_right, bMul_neg_left, bNeg_bAdd]

theorem gMul_conj_eq_norm (z : SnGauss) : gMul z (gConj z) = embedInt (gNorm z) := by
  refine snGauss_ext ?_ ?_
  · dsimp only [gMul, gConj, gNorm, embedInt, bSub]
    rw [bMul_neg_right, bNeg_bNeg]
  · dsimp only [gMul, gConj, embedInt]
    rw [bMul_neg_right, bMul_comm z.im z.re, bAdd_neg_left]

theorem gNorm_mul (z w : SnGauss) : gNorm (gMul z w) = bMul (gNorm z) (gNorm w) := by
  have h1 : embedInt (gNorm (gMul z w)) = gMul (gMul z w) (gConj (gMul z w)) :=
    (gMul_conj_eq_norm (gMul z w)).symm
  have h2 : gMul (gMul z w) (gConj (gMul z w)) = embedInt (bMul (gNorm z) (gNorm w)) := by
    calc
      gMul (gMul z w) (gConj (gMul z w))
          = gMul (gMul z w) (gMul (gConj z) (gConj w)) := by rw [gConj_mul]
      _   = gMul (gMul z (gConj z)) (gMul w (gConj w)) := by
              rw [gMul_assoc, ← gMul_assoc w (gConj z) (gConj w), gMul_comm w (gConj z),
                  gMul_assoc (gConj z) w (gConj w), ← gMul_assoc z (gConj z) _]
      _   = gMul (embedInt (gNorm z)) (embedInt (gNorm w)) := by
              rw [gMul_conj_eq_norm z, gMul_conj_eq_norm w]
      _   = embedInt (bMul (gNorm z) (gNorm w)) := (embedInt_mul (gNorm z) (gNorm w)).symm
  exact embedInt_inj (h1.trans h2)

theorem gNorm_eq_zero_iff (z : SnGauss) : gNorm z = bZero ↔ z = gZero := by
  constructor
  · intro h
    have ⟨hre, him⟩ := (balInt_sq_add_sq_eq_zero_iff z.re z.im).mp h
    exact snGauss_ext hre him
  · intro hz; rw [hz]; rfl

theorem snGauss_no_zero_divisors (z w : SnGauss) :
    gMul z w = gZero → z = gZero ∨ w = gZero := by
  intro h
  have hn : gNorm (gMul z w) = bZero := by rw [h]; rfl
  rw [gNorm_mul, balInt_mul_eq_zero_iff] at hn
  cases hn with
  | inl hz => exact Or.inl ((gNorm_eq_zero_iff z).mp hz)
  | inr hw => exact Or.inr ((gNorm_eq_zero_iff w).mp hw)

/-- **Explicit boundary separating `Z[i]` from `Q[i]` and analytic `C`:**
`2 * z = 1` has NO solution in `SnGauss`. -/
theorem snGauss_no_half : ¬ ∃ z : SnGauss, gMul (embedInt bTwo) z = gOne := by
  rintro ⟨z, hz⟩
  have hre := congrArg SnGauss.re hz
  dsimp only [embedInt, gMul, gOne, bSub] at hre
  rw [bMul_zero_left] at hre
  have hzero : bNeg bZero = bZero := rfl
  rw [hzero, bAdd_zero_right] at hre
  have hint := congrArg balIntToInt hre
  rw [balIntToInt_mul] at hint
  have htwo : balIntToInt bTwo = 2 := rfl
  have hone : balIntToInt bOne = 1 := rfl
  rw [htwo, hone] at hint
  omega

/-! ## 4.3 Universal Property and Declared Comparison Class (`B_Gauss`)

The universal map is unique among ring maps extending the supplied integer
homomorphism and sending `gI` to the specified root `j`. This does not assert
uniqueness when that root or the preserved embedding is allowed to change.
-/

structure CommRingStruct (T : Type) where
  zero     : T
  one      : T
  add      : T → T → T
  neg      : T → T
  mul      : T → T → T
  zero_add : ∀ x, add zero x = x
  add_zero : ∀ x, add x zero = x
  add_assoc : ∀ x y z, add (add x y) z = add x (add y z)
  add_comm  : ∀ x y, add x y = add y x
  add_neg  : ∀ x, add x (neg x) = zero
  neg_add  : ∀ x, add (neg x) x = zero
  one_mul  : ∀ x, mul one x = x
  mul_one  : ∀ x, mul x one = x
  mul_assoc : ∀ x y z, mul (mul x y) z = mul x (mul y z)
  mul_comm  : ∀ x y, mul x y = mul y x
  distrib_l : ∀ x y z, mul x (add y z) = add (mul x y) (mul x z)
  distrib_r : ∀ x y z, mul (add x y) z = add (mul x z) (mul y z)

private theorem ring_zero_mul {T : Type} (R : CommRingStruct T) (x : T) : R.mul R.zero x = R.zero := by
  have h1 : R.mul (R.add R.zero R.zero) x = R.add (R.mul R.zero x) (R.mul R.zero x) :=
    R.distrib_r R.zero R.zero x
  rw [R.zero_add] at h1
  have h2 := congrArg (fun u => R.add u (R.neg (R.mul R.zero x))) h1
  rw [R.add_neg, R.add_assoc, R.add_neg, R.add_zero] at h2
  exact h2.symm

private theorem ring_mul_zero {T : Type} (R : CommRingStruct T) (x : T) : R.mul x R.zero = R.zero := by
  rw [R.mul_comm]; exact ring_zero_mul R x

theorem ring_neg_mul {T : Type} (R : CommRingStruct T) (x y : T) :
    R.mul (R.neg x) y = R.neg (R.mul x y) := by
  have h1 : R.add (R.mul x y) (R.mul (R.neg x) y) = R.zero := by
    rw [← R.distrib_r, R.add_neg, ring_zero_mul]
  have h2 := congrArg (R.add (R.neg (R.mul x y))) h1
  rw [← R.add_assoc, R.neg_add, R.zero_add, R.add_zero] at h2
  exact h2

theorem ring_mul_neg {T : Type} (R : CommRingStruct T) (x y : T) :
    R.mul x (R.neg y) = R.neg (R.mul x y) := by
  rw [R.mul_comm, ring_neg_mul, R.mul_comm]

private theorem ring_neg_neg {T : Type} (R : CommRingStruct T) (x : T) :
    R.neg (R.neg x) = x := by
  have h1 : R.add (R.neg x) x = R.zero := R.neg_add x
  have h2 := congrArg (R.add (R.neg (R.neg x))) h1
  rw [← R.add_assoc, R.neg_add, R.zero_add, R.add_zero] at h2
  exact h2.symm

private theorem ring_swap_mid {T : Type} (R : CommRingStruct T) (a b c d : T) :
    R.add (R.add a b) (R.add c d) = R.add (R.add a c) (R.add b d) := by
  calc
    R.add (R.add a b) (R.add c d)
        = R.add a (R.add (R.add b c) d) := by rw [R.add_assoc a b (R.add c d), ← R.add_assoc b c d]
    _   = R.add a (R.add (R.add c b) d) := by rw [R.add_comm b c]
    _   = R.add (R.add a c) (R.add b d) := by rw [R.add_assoc c b d, ← R.add_assoc a c (R.add b d)]

theorem snGauss_universal_property {T : Type} (R : CommRingStruct T)
    (φ : BalInt → T)
    (h0 : φ bZero = R.zero) (h1 : φ bOne = R.one)
    (hadd : ∀ a b, φ (bAdd a b) = R.add (φ a) (φ b))
    (hmul : ∀ a b, φ (bMul a b) = R.mul (φ a) (φ b))
    (j : T) (hj : R.add (R.mul j j) R.one = R.zero) :
    ∃ Φ : SnGauss → T,
      (Φ gZero = R.zero ∧ Φ gOne = R.one) ∧
      (∀ x y, Φ (gAdd x y) = R.add (Φ x) (Φ y)) ∧
      (∀ x y, Φ (gMul x y) = R.mul (Φ x) (Φ y)) ∧
      (∀ a, Φ (embedInt a) = φ a) ∧
      (Φ gI = j) ∧
      (∀ Ψ : SnGauss → T,
        (∀ x y, Ψ (gAdd x y) = R.add (Ψ x) (Ψ y)) →
        (∀ x y, Ψ (gMul x y) = R.mul (Ψ x) (Ψ y)) →
        (∀ a, Ψ (embedInt a) = φ a) →
        Ψ gI = j →
        ∀ z, Ψ z = Φ z) := by
  let Φ : SnGauss → T := fun z => R.add (φ z.re) (R.mul (φ z.im) j)
  have hneg : ∀ a, φ (bNeg a) = R.neg (φ a) := by
    intro a
    have ha : R.add (φ a) (φ (bNeg a)) = R.zero := by rw [← hadd, bAdd_neg_right, h0]
    have hb := congrArg (R.add (R.neg (φ a))) ha
    rw [← R.add_assoc, R.neg_add, R.zero_add, R.add_zero] at hb
    exact hb
  have hjj : R.mul j j = R.neg R.one := by
    have ha := congrArg (fun u => R.add u (R.neg R.one)) hj
    rw [R.add_assoc, R.add_neg, R.add_zero, R.zero_add] at ha
    exact ha
  have hΦzero : Φ gZero = R.zero := by
    dsimp only [Φ, gZero]; rw [h0, ring_zero_mul R, R.add_zero]
  have hΦone : Φ gOne = R.one := by
    dsimp only [Φ, gOne]; rw [h1, h0, ring_zero_mul R, R.add_zero]
  have hΦadd : ∀ x y, Φ (gAdd x y) = R.add (Φ x) (Φ y) := by
    intro x y
    dsimp only [Φ, gAdd]
    rw [hadd x.re y.re, hadd x.im y.im, R.distrib_r]
    exact ring_swap_mid R (φ x.re) (φ y.re) (R.mul (φ x.im) j) (R.mul (φ y.im) j)
  have hΦmul : ∀ x y, Φ (gMul x y) = R.mul (Φ x) (Φ y) := by
    intro x y
    dsimp only [Φ, gMul, bSub]
    rw [hadd, hneg, hmul, hmul, hadd, hmul, hmul, R.distrib_r]
    have h4 : R.mul (R.mul (φ x.im) j) (R.mul (φ y.im) j) = R.neg (R.mul (φ x.im) (φ y.im)) := by
      calc
        R.mul (R.mul (φ x.im) j) (R.mul (φ y.im) j)
            = R.mul (φ x.im) (R.mul j (R.mul (φ y.im) j)) := R.mul_assoc _ _ _
        _   = R.mul (φ x.im) (R.mul (R.mul j (φ y.im)) j) := by rw [R.mul_assoc j (φ y.im) j]
        _   = R.mul (φ x.im) (R.mul (R.mul (φ y.im) j) j) := by rw [R.mul_comm j (φ y.im)]
        _   = R.mul (φ x.im) (R.mul (φ y.im) (R.mul j j)) := by rw [R.mul_assoc (φ y.im) j j]
        _   = R.mul (φ x.im) (R.mul (φ y.im) (R.neg R.one)) := by rw [hjj]
        _   = R.mul (φ x.im) (R.neg (R.mul (φ y.im) R.one)) := by rw [ring_mul_neg]
        _   = R.mul (φ x.im) (R.neg (φ y.im)) := by rw [R.mul_one]
        _   = R.neg (R.mul (φ x.im) (φ y.im)) := ring_mul_neg R _ _
    have h2 : R.mul (φ x.re) (R.mul (φ y.im) j) = R.mul (R.mul (φ x.re) (φ y.im)) j :=
      (R.mul_assoc (φ x.re) (φ y.im) j).symm
    have h3 : R.mul (R.mul (φ x.im) j) (φ y.re) = R.mul (R.mul (φ x.im) (φ y.re)) j := by
      rw [R.mul_assoc, R.mul_comm j (φ y.re), ← R.mul_assoc]
    symm
    calc
      R.mul (R.add (φ x.re) (R.mul (φ x.im) j)) (R.add (φ y.re) (R.mul (φ y.im) j))
          = R.add (R.mul (φ x.re) (R.add (φ y.re) (R.mul (φ y.im) j)))
                  (R.mul (R.mul (φ x.im) j) (R.add (φ y.re) (R.mul (φ y.im) j))) := R.distrib_r _ _ _
      _   = R.add (R.add (R.mul (φ x.re) (φ y.re)) (R.mul (φ x.re) (R.mul (φ y.im) j)))
                  (R.add (R.mul (R.mul (φ x.im) j) (φ y.re))
                         (R.mul (R.mul (φ x.im) j) (R.mul (φ y.im) j))) := by
              rw [R.distrib_l, R.distrib_l]
      _   = R.add (R.add (R.mul (φ x.re) (φ y.re)) (R.mul (R.mul (φ x.re) (φ y.im)) j))
                  (R.add (R.mul (R.mul (φ x.im) (φ y.re)) j)
                         (R.neg (R.mul (φ x.im) (φ y.im)))) := by
              rw [h2, h3, h4]
      _   = R.add (R.add (R.mul (φ x.re) (φ y.re)) (R.neg (R.mul (φ x.im) (φ y.im))))
                  (R.add (R.mul (R.mul (φ x.re) (φ y.im)) j)
                         (R.mul (R.mul (φ x.im) (φ y.re)) j)) := by
              rw [R.add_comm (R.mul (R.mul (φ x.im) (φ y.re)) j) (R.neg (R.mul (φ x.im) (φ y.im)))]
              exact ring_swap_mid R _ _ _ _
  have hΦemb : ∀ a, Φ (embedInt a) = φ a := by
    intro a; dsimp only [Φ, embedInt]; rw [h0, ring_zero_mul R, R.add_zero]
  have hΦi : Φ gI = j := by
    dsimp only [Φ, gI]; rw [h0, h1, R.zero_add, R.one_mul]
  refine ⟨Φ, ⟨hΦzero, hΦone⟩, hΦadd, hΦmul, hΦemb, hΦi, ?_⟩
  intro Ψ hΨadd hΨmul hΨemb hΨi z
  have hz : z = gAdd (embedInt z.re) (gMul (embedInt z.im) gI) := by
    refine snGauss_ext ?_ ?_
    · dsimp only [gAdd, embedInt, gMul, gI, bSub]
      rw [bMul_zero_right, bMul_zero_left]
      have hz0 : bNeg bZero = bZero := rfl
      rw [hz0, bAdd_zero_right, bAdd_zero_right]
    · dsimp only [gAdd, embedInt, gMul, gI]
      rw [bMul_one_right, bMul_zero_left, bAdd_zero_right, bAdd_zero_left]
  have hlw : Ψ z = Ψ (gAdd (embedInt z.re) (gMul (embedInt z.im) gI)) := congrArg Ψ hz
  rw [hlw, hΨadd, hΨmul, hΨemb, hΨemb, hΨi]

/-! ### Declared Demand Basis `B_Gauss = {C_hom, C_inj, C_quad, C_gen}`

The four countermodels test omission of these bundled conditions within
`IntRingExtension`; they do not establish a globally shortest axiom system.
-/

structure IntRingExtension where
  T : Type
  R : CommRingStruct T
  ι : BalInt → T
  j : T

def C_hom (E : IntRingExtension) : Prop :=
  E.ι bZero = E.R.zero ∧
  E.ι bOne = E.R.one ∧
  (∀ a b, E.ι (bAdd a b) = E.R.add (E.ι a) (E.ι b)) ∧
  (∀ a b, E.ι (bMul a b) = E.R.mul (E.ι a) (E.ι b))

def C_inj (E : IntRingExtension) : Prop :=
  ∀ a b, E.ι a = E.ι b → a = b

def C_quad (E : IntRingExtension) : Prop :=
  E.R.add (E.R.mul E.j E.j) E.R.one = E.R.zero

def C_gen (E : IntRingExtension) : Prop :=
  ∀ x : E.T, ∃ a b : BalInt, x = E.R.add (E.ι a) (E.R.mul (E.ι b) E.j)

theorem bGauss_sufficient (E : IntRingExtension)
    (hHom : C_hom E) (hInj : C_inj E) (hQuad : C_quad E) (hGen : C_gen E) :
    ∃ Φ : SnGauss → E.T,
      (∀ x y, Φ (gAdd x y) = E.R.add (Φ x) (Φ y)) ∧
      (∀ x y, Φ (gMul x y) = E.R.mul (Φ x) (Φ y)) ∧
      (∀ a, Φ (embedInt a) = E.ι a) ∧
      (Φ gI = E.j) ∧
      (∀ z w, Φ z = Φ w → z = w) ∧
      (∀ y : E.T, ∃ z : SnGauss, Φ z = y) := by
  obtain ⟨Φ, _, hΦadd, hΦmul, hΦemb, hΦi, _⟩ :=
    snGauss_universal_property E.R E.ι hHom.1 hHom.2.1 hHom.2.2.1 hHom.2.2.2 E.j hQuad
  have hΦdef : ∀ z : SnGauss, Φ z = E.R.add (E.ι z.re) (E.R.mul (E.ι z.im) E.j) := by
    intro z
    have hz : z = gAdd (embedInt z.re) (gMul (embedInt z.im) gI) := by
      refine snGauss_ext ?_ ?_
      · dsimp only [gAdd, embedInt, gMul, gI, bSub]
        rw [bMul_zero_right, bMul_zero_left]
        have hz0 : bNeg bZero = bZero := rfl
        rw [hz0, bAdd_zero_right, bAdd_zero_right]
      · dsimp only [gAdd, embedInt, gMul, gI]
        rw [bMul_one_right, bMul_zero_left, bAdd_zero_right, bAdd_zero_left]
    have hlw : Φ z = Φ (gAdd (embedInt z.re) (gMul (embedInt z.im) gI)) := congrArg Φ hz
    rw [hlw, hΦadd, hΦmul, hΦemb, hΦemb, hΦi]
  refine ⟨Φ, hΦadd, hΦmul, hΦemb, hΦi, ?_, ?_⟩
  · intro z w hzw
    let d : SnGauss := gAdd z (gNeg w)
    have hnegΦ : ∀ u, Φ (gNeg u) = E.R.neg (Φ u) := by
      intro u
      have hz0 : E.R.add (Φ u) (Φ (gNeg u)) = E.R.zero := by
        rw [← hΦadd, gAdd_neg_right]
        exact (hΦemb bZero).trans hHom.1
      have hstep := congrArg (E.R.add (E.R.neg (Φ u))) hz0
      rw [← E.R.add_assoc, E.R.neg_add, E.R.zero_add, E.R.add_zero] at hstep
      exact hstep
    have hΦsub : Φ d = E.R.zero := by
      dsimp only [d]; rw [hΦadd, hnegΦ, hzw, E.R.add_neg]
    have hnormZero : E.ι (gNorm d) = E.R.zero := by
      have hΦconj : Φ (gMul d (gConj d)) = E.R.zero := by
        rw [hΦmul, hΦsub, ring_zero_mul]
      rwa [gMul_conj_eq_norm, hΦemb] at hΦconj
    rw [← hHom.1] at hnormZero
    have hd0 : d = gZero := (gNorm_eq_zero_iff d).mp (hInj _ _ hnormZero)
    have hz : z = gAdd d w := by
      dsimp only [d]; rw [gAdd_assoc, gAdd_neg_left, gAdd_zero_right]
    rw [hz, hd0, gAdd_zero_left]
  · intro y
    obtain ⟨a, b, rfl⟩ := hGen y
    exact ⟨⟨a, b⟩, hΦdef ⟨a, b⟩⟩

/-- Countermodel G1 (drop `C_inj`): finite field `F_5` (`Fin 5`) with `j = 2` (`2^2 + 1 = 0 mod 5`). -/
def fin5Ring : CommRingStruct (Fin 5) where
  zero := ⟨0, by decide⟩
  one  := ⟨1, by decide⟩
  add  := fun x y => ⟨(x.val + y.val) % 5, Nat.mod_lt _ (by decide)⟩
  neg  := fun x => ⟨(5 - x.val) % 5, Nat.mod_lt _ (by decide)⟩
  mul  := fun x y => ⟨(x.val * y.val) % 5, Nat.mod_lt _ (by decide)⟩
  zero_add := fun x => by cases x; apply Fin.ext; dsimp only; omega
  add_zero := fun x => by cases x; apply Fin.ext; dsimp only; omega
  add_assoc := fun x y z => by cases x; cases y; cases z; apply Fin.ext; dsimp only; omega
  add_comm := fun x y => by cases x; cases y; apply Fin.ext; dsimp only; omega
  add_neg := fun x => by cases x; apply Fin.ext; dsimp only; omega
  neg_add := fun x => by cases x; apply Fin.ext; dsimp only; omega
  one_mul := fun x => by cases x; apply Fin.ext; dsimp only; omega
  mul_one := fun x => by cases x; apply Fin.ext; dsimp only; omega
  mul_assoc := fun x y z => by
    cases x with | mk vx hx =>
    cases y with | mk vy hy =>
    cases z with | mk vz hz =>
    apply Fin.ext; dsimp only
    have hL : vx * vy % 5 * vz % 5 = vx * vy * vz % 5 := by
      rw [Nat.mul_mod (vx * vy % 5) vz 5, Nat.mod_mod]
      exact (Nat.mul_mod (vx * vy) vz 5).symm
    have hR : vx * (vy * vz % 5) % 5 = vx * (vy * vz) % 5 := by
      rw [Nat.mul_mod vx (vy * vz % 5) 5, Nat.mod_mod]
      exact (Nat.mul_mod vx (vy * vz) 5).symm
    rw [hL, hR, Nat.mul_assoc]
  mul_comm := fun x y => by cases x; cases y; apply Fin.ext; dsimp only; rw [Nat.mul_comm]
  distrib_l := fun x y z => by
    cases x with | mk vx hx =>
    cases y with | mk vy hy =>
    cases z with | mk vz hz =>
    apply Fin.ext; dsimp only
    have hL : vx * ((vy + vz) % 5) % 5 = vx * (vy + vz) % 5 := by
      rw [Nat.mul_mod vx ((vy + vz) % 5) 5, Nat.mod_mod]
      exact (Nat.mul_mod vx (vy + vz) 5).symm
    have hR : (vx * vy % 5 + vx * vz % 5) % 5 = (vx * vy + vx * vz) % 5 :=
      (Nat.add_mod (vx * vy) (vx * vz) 5).symm
    rw [hL, hR, Nat.mul_add]
  distrib_r := fun x y z => by
    cases x with | mk vx hx =>
    cases y with | mk vy hy =>
    cases z with | mk vz hz =>
    apply Fin.ext; dsimp only
    have hL : (vx + vy) % 5 * vz % 5 = (vx + vy) * vz % 5 := by
      rw [Nat.mul_mod ((vx + vy) % 5) vz 5, Nat.mod_mod]
      exact (Nat.mul_mod (vx + vy) vz 5).symm
    have hR : (vx * vz % 5 + vy * vz % 5) % 5 = (vx * vz + vy * vz) % 5 :=
      (Nat.add_mod (vx * vz) (vy * vz) 5).symm
    rw [hL, hR, Nat.add_mul]

def balIntMod5 (x : BalInt) : Fin 5 :=
  ⟨Int.toNat (balIntToInt x % 5), by
    have h0 : 0 ≤ balIntToInt x % 5 := Int.emod_nonneg _ (by decide)
    have h5 : balIntToInt x % 5 < 5 := Int.emod_lt_of_pos _ (by decide)
    omega⟩

def cmGaussZ5 : IntRingExtension where
  T := Fin 5
  R := fin5Ring
  ι := balIntMod5
  j := ⟨2, by decide⟩

theorem cm_gauss_drop_inj_z5 :
    C_hom cmGaussZ5 ∧ ¬ C_inj cmGaussZ5 ∧ C_quad cmGaussZ5 ∧ C_gen cmGaussZ5 := by
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · apply Fin.ext; rfl
  · apply Fin.ext; rfl
  · intro a b
    apply Fin.ext
    dsimp only [cmGaussZ5, balIntMod5, fin5Ring]
    rw [balIntToInt_add]
    have ha0 : 0 ≤ balIntToInt a % 5 := Int.emod_nonneg _ (by decide)
    have hb0 : 0 ≤ balIntToInt b % 5 := Int.emod_nonneg _ (by decide)
    have hmod : (balIntToInt a + balIntToInt b) % 5 = (balIntToInt a % 5 + balIntToInt b % 5) % 5 :=
      Int.add_emod (balIntToInt a) (balIntToInt b) 5
    omega
  · intro a b
    apply Fin.ext
    dsimp only [cmGaussZ5, balIntMod5, fin5Ring]
    rw [balIntToInt_mul]
    have ha0 : 0 ≤ balIntToInt a % 5 := Int.emod_nonneg _ (by decide)
    have hb0 : 0 ≤ balIntToInt b % 5 := Int.emod_nonneg _ (by decide)
    have h0 : 0 ≤ (balIntToInt a * balIntToInt b) % 5 := Int.emod_nonneg _ (by decide)
    apply Int.ofNat.inj
    change ((Int.toNat ((balIntToInt a * balIntToInt b) % 5) : Nat) : Int) =
           (((Int.toNat (balIntToInt a % 5) * Int.toNat (balIntToInt b % 5)) % 5 : Nat) : Int)
    have h5c : ((5 : Nat) : Int) = 5 := rfl
    rw [Int.toNat_of_nonneg h0, Int.natCast_emod, Int.natCast_mul,
        Int.toNat_of_nonneg ha0, Int.toNat_of_nonneg hb0, h5c,
        ← Int.mul_emod (balIntToInt a) (balIntToInt b) 5]
  · intro hInj
    have h5 : balIntMod5 bZero = balIntMod5 (embedTally (natToTally 5)) := by apply Fin.ext; rfl
    have heq := hInj bZero (embedTally (natToTally 5)) h5
    exact Aleph.GeneratedCounting.Tally.noConfusion (embedTally_inj heq).symm
  · apply Fin.ext; rfl
  · intro x
    refine ⟨embedTally (natToTally x.val), bZero, ?_⟩
    apply Fin.ext
    dsimp only [cmGaussZ5, balIntMod5, fin5Ring]
    rw [balIntToInt_embed, tallyToNat_natToTally]
    have hx : x.val < 5 := x.isLt
    have hzeroMul : ((Int.toNat (balIntToInt bZero % 5)) * 2) % 5 = 0 := by decide
    omega

/-- Countermodel G2 (drop `C_quad`): dual numbers `Z[ε]/(ε^2)` with `j^2 = 0 ≠ -1`. -/
def dualRing : CommRingStruct (BalInt × BalInt) where
  zero := (bZero, bZero)
  one  := (bOne, bZero)
  add  := fun x y => (bAdd x.1 y.1, bAdd x.2 y.2)
  neg  := fun x => (bNeg x.1, bNeg x.2)
  mul  := fun x y => (bMul x.1 y.1, bAdd (bMul x.1 y.2) (bMul x.2 y.1))
  zero_add := fun ⟨a, b⟩ => Prod.ext (bAdd_zero_left a) (bAdd_zero_left b)
  add_zero := fun ⟨a, b⟩ => Prod.ext (bAdd_zero_right a) (bAdd_zero_right b)
  add_assoc := fun ⟨a1, b1⟩ ⟨a2, b2⟩ ⟨a3, b3⟩ => Prod.ext (bAdd_assoc a1 a2 a3) (bAdd_assoc b1 b2 b3)
  add_comm  := fun ⟨a1, b1⟩ ⟨a2, b2⟩ => Prod.ext (bAdd_comm a1 a2) (bAdd_comm b1 b2)
  add_neg   := fun ⟨a, b⟩ => Prod.ext (bAdd_neg_right a) (bAdd_neg_right b)
  neg_add   := fun ⟨a, b⟩ => Prod.ext (bAdd_neg_left a) (bAdd_neg_left b)
  one_mul   := fun ⟨a, b⟩ => Prod.ext (bMul_one_left a) (by dsimp only; rw [bMul_one_left, bMul_zero_left, bAdd_zero_right])
  mul_one   := fun ⟨a, b⟩ => Prod.ext (bMul_one_right a) (by dsimp only; rw [bMul_zero_right, bMul_one_right, bAdd_zero_left])
  mul_assoc := fun ⟨a1, b1⟩ ⟨a2, b2⟩ ⟨a3, b3⟩ => by
    refine Prod.ext (bMul_assoc a1 a2 a3) ?_
    dsimp only
    rw [bMul_distrib_right, bMul_distrib_left, bMul_assoc, bMul_assoc, bMul_assoc, bAdd_assoc]
  mul_comm := fun ⟨a1, b1⟩ ⟨a2, b2⟩ =>
    Prod.ext (bMul_comm a1 a2) (by dsimp only; rw [bMul_comm a1 b2, bMul_comm b1 a2, bAdd_comm])
  distrib_l := fun ⟨a1, b1⟩ ⟨a2, b2⟩ ⟨a3, b3⟩ => by
    refine Prod.ext (bMul_distrib_left a1 a2 a3) ?_
    dsimp only; rw [bMul_distrib_left, bMul_distrib_left]
    exact bBal_swap_inner (bMul a1 b2) (bMul a1 b3) (bMul b1 a2) (bMul b1 a3)
  distrib_r := fun ⟨a1, b1⟩ ⟨a2, b2⟩ ⟨a3, b3⟩ => by
    refine Prod.ext (bMul_distrib_right a1 a2 a3) ?_
    dsimp only; rw [bMul_distrib_right, bMul_distrib_right]
    exact bBal_swap_inner (bMul a1 b3) (bMul a2 b3) (bMul b1 a3) (bMul b2 a3)

def cmGaussDual : IntRingExtension where
  T := BalInt × BalInt
  R := dualRing
  ι := fun a => (a, bZero)
  j := (bZero, bOne)

theorem cm_gauss_drop_quad_dual :
    C_hom cmGaussDual ∧ C_inj cmGaussDual ∧ ¬ C_quad cmGaussDual ∧ C_gen cmGaussDual := by
  refine ⟨⟨rfl, rfl, ?_, ?_⟩, ?_, ?_, ?_⟩
  · intro a b; exact Prod.ext rfl (bAdd_zero_right bZero).symm
  · intro a b; exact Prod.ext rfl (by dsimp only [cmGaussDual, dualRing]; rw [bMul_zero_right, bMul_zero_left, bAdd_zero_right])
  · intro a b h; exact congrArg Prod.fst h
  · intro hQuad
    have hf : bOne = bZero := by
      have := congrArg Prod.fst hQuad
      simpa [cmGaussDual, dualRing, bMul_zero_left, bAdd_zero_left] using this
    exact tally_sep .empty (embedTally_inj hf)
  · intro ⟨a, b⟩
    refine ⟨a, b, ?_⟩
    dsimp only [cmGaussDual, dualRing]
    rw [bMul_zero_right, bMul_one_right, bMul_zero_left, bAdd_zero_right, bAdd_zero_right, bAdd_zero_left]

/-- Countermodel G3 (drop `C_gen`): product ring `SnGauss × SnGauss` contains `(gOne, gZero)` outside span. -/
def snGaussRing : CommRingStruct SnGauss where
  zero := gZero
  one  := gOne
  add  := gAdd
  neg  := gNeg
  mul  := gMul
  zero_add := gAdd_zero_left
  add_zero := gAdd_zero_right
  add_assoc := gAdd_assoc
  add_comm  := gAdd_comm
  add_neg   := gAdd_neg_right
  neg_add   := gAdd_neg_left
  one_mul   := gMul_one_left
  mul_one   := gMul_one_right
  mul_assoc := gMul_assoc
  mul_comm  := gMul_comm
  distrib_l := gMul_distrib_left
  distrib_r := gMul_distrib_right

def prodGaussRing : CommRingStruct (SnGauss × SnGauss) where
  zero := (gZero, gZero)
  one  := (gOne, gOne)
  add  := fun x y => (gAdd x.1 y.1, gAdd x.2 y.2)
  neg  := fun x => (gNeg x.1, gNeg x.2)
  mul  := fun x y => (gMul x.1 y.1, gMul x.2 y.2)
  zero_add := fun ⟨a, b⟩ => Prod.ext (gAdd_zero_left a) (gAdd_zero_left b)
  add_zero := fun ⟨a, b⟩ => Prod.ext (gAdd_zero_right a) (gAdd_zero_right b)
  add_assoc := fun ⟨a1, b1⟩ ⟨a2, b2⟩ ⟨a3, b3⟩ => Prod.ext (gAdd_assoc a1 a2 a3) (gAdd_assoc b1 b2 b3)
  add_comm  := fun ⟨a1, b1⟩ ⟨a2, b2⟩ => Prod.ext (gAdd_comm a1 a2) (gAdd_comm b1 b2)
  add_neg   := fun ⟨a, b⟩ => Prod.ext (gAdd_neg_right a) (gAdd_neg_right b)
  neg_add   := fun ⟨a, b⟩ => Prod.ext (gAdd_neg_left a) (gAdd_neg_left b)
  one_mul   := fun ⟨a, b⟩ => Prod.ext (gMul_one_left a) (gMul_one_left b)
  mul_one   := fun ⟨a, b⟩ => Prod.ext (gMul_one_right a) (gMul_one_right b)
  mul_assoc := fun ⟨a1, b1⟩ ⟨a2, b2⟩ ⟨a3, b3⟩ => Prod.ext (gMul_assoc a1 a2 a3) (gMul_assoc b1 b2 b3)
  mul_comm  := fun ⟨a1, b1⟩ ⟨a2, b2⟩ => Prod.ext (gMul_comm a1 a2) (gMul_comm b1 b2)
  distrib_l := fun ⟨a1, b1⟩ ⟨a2, b2⟩ ⟨a3, b3⟩ => Prod.ext (gMul_distrib_left a1 a2 a3) (gMul_distrib_left b1 b2 b3)
  distrib_r := fun ⟨a1, b1⟩ ⟨a2, b2⟩ ⟨a3, b3⟩ => Prod.ext (gMul_distrib_right a1 a2 a3) (gMul_distrib_right b1 b2 b3)

def cmGaussProd : IntRingExtension where
  T := SnGauss × SnGauss
  R := prodGaussRing
  ι := fun a => (embedInt a, embedInt a)
  j := (gI, gI)

theorem cm_gauss_drop_gen_prod :
    C_hom cmGaussProd ∧ C_inj cmGaussProd ∧ C_quad cmGaussProd ∧ ¬ C_gen cmGaussProd := by
  refine ⟨⟨rfl, rfl, ?_, ?_⟩, ?_, ?_, ?_⟩
  · intro a b; exact Prod.ext (embedInt_add a b) (embedInt_add a b)
  · intro a b; exact Prod.ext (embedInt_mul a b) (embedInt_mul a b)
  · intro a b h; exact embedInt_inj (congrArg Prod.fst h)
  · exact Prod.ext gI_sq_add_one gI_sq_add_one
  · intro hGen
    obtain ⟨a, b, hEq⟩ := hGen (gOne, gZero)
    have h1 : gOne = gAdd (embedInt a) (gMul (embedInt b) gI) := congrArg Prod.fst hEq
    have h2 : gZero = gAdd (embedInt a) (gMul (embedInt b) gI) := congrArg Prod.snd hEq
    have h12 : gOne = gZero := h1.trans h2.symm
    exact tally_sep .empty (embedTally_inj (congrArg SnGauss.re h12))

/-- Countermodel G4 (drop `C_hom`): swap `bZero` and `bOne` inside `embedInt` while keeping `SnGauss`. -/
def swapZeroOne (a : BalInt) : BalInt :=
  if a = bZero then bOne else if a = bOne then bZero else a

theorem swapZeroOne_involutive (a : BalInt) : swapZeroOne (swapZeroOne a) = a := by
  dsimp only [swapZeroOne]
  by_cases h0 : a = bZero
  · subst h0
    have hne : bOne ≠ bZero := fun h => tally_sep .empty (embedTally_inj h)
    rw [if_pos rfl, if_neg hne, if_pos rfl]
  · rw [if_neg h0]
    by_cases h1 : a = bOne
    · subst h1; rw [if_pos rfl, if_pos rfl]
    · rw [if_neg h1, if_neg h0, if_neg h1]

def cmGaussSwappedHom : IntRingExtension where
  T := SnGauss
  R := snGaussRing
  ι := fun a => embedInt (swapZeroOne a)
  j := gI

theorem cm_gauss_drop_hom_swapped :
    ¬ C_hom cmGaussSwappedHom ∧ C_inj cmGaussSwappedHom ∧ C_quad cmGaussSwappedHom ∧ C_gen cmGaussSwappedHom := by
  refine ⟨?_, ?_, gI_sq_add_one, ?_⟩
  · intro hHom
    have hz : embedInt bOne = gZero := by
      have : swapZeroOne bZero = bOne := rfl
      simpa [cmGaussSwappedHom, this, snGaussRing] using hHom.1
    exact tally_sep .empty (embedTally_inj (congrArg SnGauss.re hz))
  · intro a b h
    have he := congrArg swapZeroOne (embedInt_inj h)
    rwa [swapZeroOne_involutive, swapZeroOne_involutive] at he
  · intro z
    refine ⟨swapZeroOne z.re, swapZeroOne z.im, ?_⟩
    dsimp only [cmGaussSwappedHom, snGaussRing]
    rw [swapZeroOne_involutive, swapZeroOne_involutive]
    refine snGauss_ext ?_ ?_
    · dsimp only [gAdd, embedInt, gMul, gI, bSub]
      rw [bMul_zero_right, bMul_zero_left]
      have hz0 : bNeg bZero = bZero := rfl
      rw [hz0, bAdd_zero_right, bAdd_zero_right]
    · dsimp only [gAdd, embedInt, gMul, gI]
      rw [bMul_one_right, bMul_zero_left, bAdd_zero_right, bAdd_zero_left]

/-! ## 4.4 Explicit Gaussian Integer Encodings

The following four-glyph and two-glyph constructions are injective. The
non-membership result for `gI` concerns the embedded integer carrier; it is
not by itself a fresh-glyph lower bound over a quantified grammar/reader class.
-/

inductive SignedGaussGlyph where
  | mark    : SignedGaussGlyph
  | delim   : SignedGaussGlyph
  | minus   : SignedGaussGlyph
  | imagSep : SignedGaussGlyph
  deriving DecidableEq, Repr

def toGaussGlyph : SignedUnaryGlyph → SignedGaussGlyph
  | .mark  => .mark
  | .delim => .delim
  | .minus => .minus

theorem map_toGaussGlyph_prefix_free (s₁ s₂ : SignedInt) (r₁ r₂ : List SignedGaussGlyph)
    (h : (encodeSignedUnaryAux s₁).map toGaussGlyph ++ r₁ =
         (encodeSignedUnaryAux s₂).map toGaussGlyph ++ r₂) :
    s₁ = s₂ ∧ r₁ = r₂ := by
  have hpos : ∀ m n : Aleph.GeneratedCounting.Tally, ∀ u₁ u₂ : List SignedGaussGlyph,
      (encodePosUnary m).map toGaussGlyph ++ u₁ = (encodePosUnary n).map toGaussGlyph ++ u₂ →
      m = n ∧ u₁ = u₂ := by
    intro m
    induction m with
    | empty =>
      intro n u₁ u₂ hm
      cases n with
      | empty =>
        simp only [encodePosUnary, List.map_cons, List.map_nil, toGaussGlyph,
                   List.cons_append, List.nil_append] at hm
        exact ⟨rfl, (List.cons.inj hm).2⟩
      | extend n' =>
        simp only [encodePosUnary, List.map_cons, toGaussGlyph, List.cons_append] at hm
        cases hm
    | extend m' ih =>
      intro n u₁ u₂ hm
      cases n with
      | empty =>
        simp only [encodePosUnary, List.map_cons, toGaussGlyph, List.cons_append] at hm
        cases hm
      | extend n' =>
        simp only [encodePosUnary, List.map_cons, toGaussGlyph, List.cons_append] at hm
        have ⟨hmn, hu⟩ := ih n' u₁ u₂ (List.cons.inj hm).2
        exact ⟨congrArg Aleph.GeneratedCounting.Tally.extend hmn, hu⟩
  cases s₁ with
  | zero =>
    cases s₂ with
    | zero =>
      simp only [encodeSignedUnaryAux, List.map_cons, List.map_nil, toGaussGlyph,
                 List.cons_append, List.nil_append] at h
      exact ⟨rfl, (List.cons.inj h).2⟩
    | pos b => simp only [encodeSignedUnaryAux, List.map_cons, toGaussGlyph, List.cons_append] at h; cases h
    | neg b => simp only [encodeSignedUnaryAux, List.map_cons, toGaussGlyph, List.cons_append] at h; cases h
  | pos a =>
    cases s₂ with
    | zero => simp only [encodeSignedUnaryAux, List.map_cons, toGaussGlyph, List.cons_append] at h; cases h
    | pos b =>
      simp only [encodeSignedUnaryAux, List.map_cons, toGaussGlyph, List.cons_append] at h
      have ⟨hab, hr⟩ := hpos a b r₁ r₂ (List.cons.inj h).2
      exact ⟨congrArg SignedInt.pos hab, hr⟩
    | neg b => simp only [encodeSignedUnaryAux, List.map_cons, toGaussGlyph, List.cons_append] at h; cases h
  | neg a =>
    cases s₂ with
    | zero => simp only [encodeSignedUnaryAux, List.map_cons, toGaussGlyph, List.cons_append] at h; cases h
    | pos b => simp only [encodeSignedUnaryAux, List.map_cons, toGaussGlyph, List.cons_append] at h; cases h
    | neg b =>
      simp only [encodeSignedUnaryAux, List.map_cons, toGaussGlyph, List.cons_append] at h
      have ⟨hab, hr⟩ := hpos a b r₁ r₂ (List.cons.inj (List.cons.inj h).2).2
      exact ⟨congrArg SignedInt.neg hab, hr⟩

def encodeSignedGauss (z : SnGauss) : List SignedGaussGlyph :=
  (encodeSignedUnary z.re).map toGaussGlyph ++ [.imagSep] ++ (encodeSignedUnary z.im).map toGaussGlyph

theorem encodeSignedGauss_inj (z w : SnGauss)
    (h : encodeSignedGauss z = encodeSignedGauss w) : z = w := by
  dsimp only [encodeSignedGauss, encodeSignedUnary] at h
  simp only [List.append_assoc] at h
  have ⟨hreS, hrest⟩ := map_toGaussGlyph_prefix_free (balIntToSigned z.re) (balIntToSigned w.re) _ _ h
  have htail := (List.cons.inj hrest).2
  have himApp : (encodeSignedUnaryAux (balIntToSigned z.im)).map toGaussGlyph ++ [] =
                (encodeSignedUnaryAux (balIntToSigned w.im)).map toGaussGlyph ++ [] := by
    simpa using htail
  have ⟨himS, _⟩ := map_toGaussGlyph_prefix_free (balIntToSigned z.im) (balIntToSigned w.im) [] [] himApp
  have hre : z.re = w.re := by
    rw [← signedToBalInt_balIntToSigned z.re, ← signedToBalInt_balIntToSigned w.re, hreS]
  have him : z.im = w.im := by
    rw [← signedToBalInt_balIntToSigned z.im, ← signedToBalInt_balIntToSigned w.im, himS]
  exact snGauss_ext hre him

/-- The imaginary unit is absent from the integer image, independently of how words are encoded. -/
theorem imaginary_unit_not_in_integer_image :
    ¬ ∃ z : BalInt, embedInt z = gI := by
  rintro ⟨z, hz⟩
  have him := congrArg SnGauss.im hz
  exact tally_sep .empty (embedTally_inj him.symm)

def encodePairGauss (z : SnGauss) : List UnaryGlyph :=
  encodePairUnary z.re ++ encodePairUnary z.im

theorem encodePairGauss_inj (z w : SnGauss)
    (h : encodePairGauss z = encodePairGauss w) : z = w := by
  dsimp only [encodePairGauss, encodePairUnary] at h
  have ⟨hreS, hrest⟩ := encodePairUnaryAux_prefix_free (balIntToSigned z.re) (balIntToSigned w.re) _ _ h
  have himApp : encodePairUnaryAux (balIntToSigned z.im) ++ [] =
                encodePairUnaryAux (balIntToSigned w.im) ++ [] := by simpa using hrest
  have ⟨himS, _⟩ := encodePairUnaryAux_prefix_free (balIntToSigned z.im) (balIntToSigned w.im) [] [] himApp
  have hre : z.re = w.re := by
    rw [← signedToBalInt_balIntToSigned z.re, ← signedToBalInt_balIntToSigned w.re, hreS]
  have him : z.im = w.im := by
    rw [← signedToBalInt_balIntToSigned z.im, ← signedToBalInt_balIntToSigned w.im, himS]
  exact snGauss_ext hre him

end Aleph.Arithmetic.Gaussian

/-! ## Public theorem axiom census -/

#print axioms Aleph.Arithmetic.Gaussian.bGauss_sufficient
#print axioms Aleph.Arithmetic.Gaussian.cm_gauss_drop_gen_prod
#print axioms Aleph.Arithmetic.Gaussian.cm_gauss_drop_hom_swapped
#print axioms Aleph.Arithmetic.Gaussian.cm_gauss_drop_inj_z5
#print axioms Aleph.Arithmetic.Gaussian.cm_gauss_drop_quad_dual
#print axioms Aleph.Arithmetic.Gaussian.embedInt_add
#print axioms Aleph.Arithmetic.Gaussian.embedInt_inj
#print axioms Aleph.Arithmetic.Gaussian.embedInt_mul
#print axioms Aleph.Arithmetic.Gaussian.embedInt_neg
#print axioms Aleph.Arithmetic.Gaussian.embedInt_one
#print axioms Aleph.Arithmetic.Gaussian.embedInt_zero
#print axioms Aleph.Arithmetic.Gaussian.encodePairGauss_inj
#print axioms Aleph.Arithmetic.Gaussian.encodeSignedGauss_inj
#print axioms Aleph.Arithmetic.Gaussian.gAdd_assoc
#print axioms Aleph.Arithmetic.Gaussian.gAdd_comm
#print axioms Aleph.Arithmetic.Gaussian.gAdd_neg_left
#print axioms Aleph.Arithmetic.Gaussian.gAdd_neg_right
#print axioms Aleph.Arithmetic.Gaussian.gAdd_zero_left
#print axioms Aleph.Arithmetic.Gaussian.gAdd_zero_right
#print axioms Aleph.Arithmetic.Gaussian.gConj_add
#print axioms Aleph.Arithmetic.Gaussian.gConj_involutive
#print axioms Aleph.Arithmetic.Gaussian.gConj_mul
#print axioms Aleph.Arithmetic.Gaussian.gI_sq_add_one
#print axioms Aleph.Arithmetic.Gaussian.gI_sq_eq_neg_one
#print axioms Aleph.Arithmetic.Gaussian.gMul_assoc
#print axioms Aleph.Arithmetic.Gaussian.gMul_comm
#print axioms Aleph.Arithmetic.Gaussian.gMul_conj_eq_norm
#print axioms Aleph.Arithmetic.Gaussian.gMul_distrib_left
#print axioms Aleph.Arithmetic.Gaussian.gMul_distrib_right
#print axioms Aleph.Arithmetic.Gaussian.gMul_one_left
#print axioms Aleph.Arithmetic.Gaussian.gMul_one_right
#print axioms Aleph.Arithmetic.Gaussian.gMul_zero_left
#print axioms Aleph.Arithmetic.Gaussian.gMul_zero_right
#print axioms Aleph.Arithmetic.Gaussian.gNorm_eq_zero_iff
#print axioms Aleph.Arithmetic.Gaussian.gNorm_mul
#print axioms Aleph.Arithmetic.Gaussian.imaginary_unit_not_in_integer_image
#print axioms Aleph.Arithmetic.Gaussian.map_toGaussGlyph_prefix_free
#print axioms Aleph.Arithmetic.Gaussian.ring_mul_neg
#print axioms Aleph.Arithmetic.Gaussian.ring_neg_mul
#print axioms Aleph.Arithmetic.Gaussian.snGauss_ext
#print axioms Aleph.Arithmetic.Gaussian.snGauss_ne_isApart
#print axioms Aleph.Arithmetic.Gaussian.snGauss_no_half
#print axioms Aleph.Arithmetic.Gaussian.snGauss_no_zero_divisors
#print axioms Aleph.Arithmetic.Gaussian.snGauss_universal_property
#print axioms Aleph.Arithmetic.Gaussian.swapZeroOne_involutive
