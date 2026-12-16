/-
  ContainerlessFactoringKernel.lean

  Formal Core Lean 4.33.0 verification for the containerless-frontier bridge
  linking TFQM phase rings, DER-44992 CommAddMonoid pushforwards, OpenAI 279-01
  (exact quantum factoring over {NOT, CNOT, Toffoli, H, S}), OpenAI 142-01
  (F_p[x] factorization & composite ring-lifting obstruction), and OpenAI 378-01
  (measurement separation & mod-4 parity lift).

  Zero Mathlib imports. Zero `sorry`. Zero `native_decide`.
  AuthorityEffect: None.
-/

namespace ContainerlessFactoringKernel

-- ============================================================================
-- 1. Gaussian Integers Z[i] and Quarter-Integer Phase Arithmetic
-- ============================================================================

structure GI where
  re : Int
  im : Int
deriving DecidableEq, Repr

namespace GI

def zero : GI := ⟨0, 0⟩
def one : GI := ⟨1, 0⟩

def add (a b : GI) : GI := ⟨a.re + b.re, a.im + b.im⟩

def mul (a b : GI) : GI :=
  ⟨a.re * b.re - a.im * b.im, a.re * b.im + a.im * b.re⟩

def conj (a : GI) : GI := ⟨a.re, -a.im⟩

def scale (k : Int) (a : GI) : GI := ⟨k * a.re, k * a.im⟩

theorem add_assoc (a b c : GI) : add (add a b) c = add a (add b c) := by
  cases a; cases b; cases c
  simp [add, Int.add_assoc]

theorem add_comm (a b : GI) : add a b = add b a := by
  cases a; cases b
  simp [add, Int.add_comm]

theorem zero_add (a : GI) : add zero a = a := by
  cases a
  simp [add, zero]

theorem add_zero (a : GI) : add a zero = a := by
  cases a
  simp [add, zero]

theorem scale_zero (a : GI) : scale 0 a = zero := by
  cases a
  simp [scale, zero]

theorem scale_one (a : GI) : scale 1 a = a := by
  cases a
  simp [scale]

theorem scale_add (k l : Int) (a : GI) :
    add (scale k a) (scale l a) = scale (k + l) a := by
  cases a
  simp [add, scale, Int.add_mul]

theorem scale_mul (k l : Int) (a : GI) :
    scale k (scale l a) = scale (k * l) a := by
  cases a
  simp [scale, Int.mul_assoc]

end GI

/-- i^k in Z[i], cyclic of period 4. -/
def iPow (k : Nat) : GI :=
  match k % 4 with
  | 0 => ⟨1, 0⟩
  | 1 => ⟨0, 1⟩
  | 2 => ⟨-1, 0⟩
  | _ => ⟨0, -1⟩

/-- (-i)^k in Z[i], cyclic of period 4. -/
def negIpow (k : Nat) : GI :=
  match k % 4 with
  | 0 => ⟨1, 0⟩
  | 1 => ⟨0, -1⟩
  | 2 => ⟨-1, 0⟩
  | _ => ⟨0, 1⟩

theorem iPow_mod_four (k : Nat) : iPow (k % 4) = iPow k := by
  simp [iPow]

theorem conj_iPow_mul_iPow (k q : Nat) :
    GI.mul (GI.conj (iPow (k + q))) (iPow k) = negIpow q := by
  have hk : k % 4 < 4 := Nat.mod_lt k (by decide)
  have hq : q % 4 < 4 := Nat.mod_lt q (by decide)
  have hkq : (k + q) % 4 = (k % 4 + q % 4) % 4 := by omega
  unfold iPow negIpow
  rw [hkq]
  match k % 4, hk, q % 4, hq with
  | 0, _, 0, _ => decide
  | 0, _, 1, _ => decide
  | 0, _, 2, _ => decide
  | 0, _, 3, _ => decide
  | 1, _, 0, _ => decide
  | 1, _, 1, _ => decide
  | 1, _, 2, _ => decide
  | 1, _, 3, _ => decide
  | 2, _, 0, _ => decide
  | 2, _, 1, _ => decide
  | 2, _, 2, _ => decide
  | 2, _, 3, _ => decide
  | 3, _, 0, _ => decide
  | 3, _, 1, _ => decide
  | 3, _, 2, _ => decide
  | 3, _, 3, _ => decide

-- ============================================================================
-- 2. OpenAI 279-01 Lemma 3.2: Exact 4-Phase Shift Overlap (Q = 4 * M)
-- ============================================================================

def sumRange (n : Nat) (f : Nat → GI) : GI :=
  match n with
  | 0 => GI.zero
  | k + 1 => GI.add (sumRange k f) (f k)

theorem sumRange_add (n : Nat) (f g : Nat → GI) :
    sumRange n (fun j => GI.add (f j) (g j)) = GI.add (sumRange n f) (sumRange n g) := by
  induction n with
  | zero => simp [sumRange, GI.zero_add]
  | succ k ih =>
    simp only [sumRange]
    rw [ih]
    rw [GI.add_assoc (sumRange k f) (sumRange k g) (GI.add (f k) (g k))]
    rw [← GI.add_assoc (sumRange k g) (f k) (g k)]
    rw [GI.add_comm (sumRange k g) (f k)]
    rw [GI.add_assoc (f k) (sumRange k g) (g k)]
    rw [← GI.add_assoc (sumRange k f) (f k) (GI.add (sumRange k g) (g k))]

theorem sumRange_split (a b : Nat) (f : Nat → GI) :
    sumRange (a + b) f = GI.add (sumRange a f) (sumRange b (fun j => f (a + j))) := by
  induction b with
  | zero => simp [sumRange, GI.add_zero]
  | succ k ih =>
    have h1 : a + (k + 1) = (a + k) + 1 := by omega
    rw [h1]
    simp only [sumRange]
    rw [ih, GI.add_assoc]

theorem sumRange_const (n : Nat) (c : GI) :
    sumRange n (fun _ => c) = GI.scale (n : Int) c := by
  induction n with
  | zero => simp [sumRange, GI.scale_zero]
  | succ k ih =>
    simp only [sumRange]
    rw [ih]
    have h1 : GI.add (GI.scale (k : Int) c) c = GI.add (GI.scale (k : Int) c) (GI.scale 1 c) := by
      rw [GI.scale_one]
    rw [h1, GI.scale_add]
    have h2 : ((k + 1 : Nat) : Int) = (k : Int) + 1 := by omega
    rw [h2]

theorem sumRange_congr (n : Nat) (f g : Nat → GI) (h : ∀ j, j < n → f j = g j) :
    sumRange n f = sumRange n g := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [sumRange]
    rw [ih (fun j hj => h j (by omega)), h k (by omega)]

/-- Exact numerator of Q * <chi | T_D | chi> for Q = 4 * M. -/
def chiTerm (M D y : Nat) : GI :=
  GI.mul (GI.conj (iPow (((y + D) % (4 * M)) / M))) (iPow (y / M))

def chiOverlapNum (M D : Nat) : GI :=
  sumRange (4 * M) (chiTerm M D)

/-- Exact numerator of Q * g(D / Q) where D = q * M + r, 0 <= q < 4, 0 <= r < M. -/
def gNum (M q r : Nat) : GI :=
  GI.add (GI.scale (4 * ((M - r : Nat) : Int)) (negIpow q))
         (GI.scale (4 * (r : Int)) (negIpow (q + 1)))

private theorem div_block (M a rem : Nat) (hM : 0 < M) (hrem : rem < M) :
    (a * M + rem) / M = a := by
  have h1 : a * M + rem = rem + M * a := by rw [Nat.mul_comm a M, Nat.add_comm]
  rw [h1, Nat.add_mul_div_left _ _ hM, Nat.div_eq_of_lt hrem, Nat.zero_add]

private theorem mod4M_divM (M a rem : Nat) (hM : 0 < M) (hrem : rem < M) :
    ((a * M + rem) % (4 * M)) / M = a % 4 := by
  have hdiv : a = 4 * (a / 4) + a % 4 := Nat.div_add_mod a 4 |>.symm
  have hlt4 : a % 4 < 4 := Nat.mod_lt a (by decide)
  have hbound : (a % 4) * M + rem < 4 * M := by
    have h1 : (a % 4) * M + rem < (a % 4) * M + M := by omega
    have h2 : (a % 4) * M + M = (a % 4 + 1) * M := by rw [Nat.add_mul, Nat.one_mul]
    have h3 : (a % 4 + 1) * M ≤ 4 * M := Nat.mul_le_mul_right M (by omega)
    omega
  have hdecomp : a * M + rem = ((a % 4) * M + rem) + (4 * M) * (a / 4) := by
    have hdivM : a * M = (4 * (a / 4) + a % 4) * M := congrArg (· * M) hdiv
    rw [hdivM, Nat.add_mul, Nat.mul_assoc 4 (a / 4) M, Nat.mul_comm (a / 4) M,
        ← Nat.mul_assoc 4 M (a / 4), Nat.add_assoc, Nat.add_comm ((4 * M) * (a / 4)) _]
  rw [hdecomp, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hbound, div_block M (a % 4) rem hM hrem]

private theorem add4_eq_scale4 (z : GI) :
    GI.add (GI.add (GI.add z z) z) z = GI.scale 4 z := by
  cases z
  simp only [GI.add, GI.scale, GI.mk.injEq]
  constructor <;> omega

private theorem four_quarter_sum (q : Nat) :
    GI.add (GI.add (GI.add (GI.mul (GI.conj (iPow ((0 + q) % 4))) (iPow 0))
                           (GI.mul (GI.conj (iPow ((1 + q) % 4))) (iPow 1)))
                   (GI.mul (GI.conj (iPow ((2 + q) % 4))) (iPow 2)))
           (GI.mul (GI.conj (iPow ((3 + q) % 4))) (iPow 3))
    = GI.scale 4 (negIpow q) := by
  rw [iPow_mod_four (0 + q), iPow_mod_four (1 + q), iPow_mod_four (2 + q), iPow_mod_four (3 + q)]
  rw [conj_iPow_mul_iPow 0 q, conj_iPow_mul_iPow 1 q, conj_iPow_mul_iPow 2 q, conj_iPow_mul_iPow 3 q]
  exact add4_eq_scale4 (negIpow q)

private theorem mul_succ_left (k M : Nat) : (k + 1) * M = k * M + M := by
  rw [Nat.add_mul, Nat.one_mul]

/-- Exact OpenAI 279-01 Lemma 3.2 identity for ALL M >= 1, q >= 0, r < M. -/
theorem openai_279_lemma32_exact (M q r : Nat) (hM : 0 < M) (hr : r < M) :
    chiOverlapNum M (q * M + r) = gNum M q r := by
  unfold chiOverlapNum
  have h4M : 4 * M = ((M + M) + M) + M := by omega
  rw [h4M]
  rw [sumRange_split ((M + M) + M) M (chiTerm M (q * M + r))]
  rw [sumRange_split (M + M) M (chiTerm M (q * M + r))]
  rw [sumRange_split M M (chiTerm M (q * M + r))]
  rw [← sumRange_add, ← sumRange_add, ← sumRange_add]
  have hsplitSum := sumRange_split (M - r) r (fun j =>
      GI.add (GI.add (GI.add (chiTerm M (q * M + r) j)
                             (chiTerm M (q * M + r) (M + j)))
                     (chiTerm M (q * M + r) (M + M + j)))
             (chiTerm M (q * M + r) (M + M + M + j)))
  have hEq : (M - r) + r = M := by omega
  rw [hEq] at hsplitSum
  rw [hsplitSum]
  have hpart1 : sumRange (M - r) (fun j =>
      GI.add (GI.add (GI.add (chiTerm M (q * M + r) j)
                             (chiTerm M (q * M + r) (M + j)))
                     (chiTerm M (q * M + r) (M + M + j)))
             (chiTerm M (q * M + r) (M + M + M + j)))
      = GI.scale (4 * ((M - r : Nat) : Int)) (negIpow q) := by
    rw [sumRange_congr (M - r) _ (fun _ => GI.scale 4 (negIpow q))]
    · rw [sumRange_const, GI.scale_mul]
      have hcomm : ((M - r : Nat) : Int) * 4 = 4 * ((M - r : Nat) : Int) := Int.mul_comm _ _
      rw [hcomm]
    · intro j hj
      have hjr : j + r < M := by omega
      have hjM : j < M := by omega
      simp only [chiTerm]
      have hd0 : j / M = 0 := Nat.div_eq_of_lt hjM
      have hd1 : (M + j) / M = 1 := by
        have : M + j = 1 * M + j := by omega
        rw [this, div_block M 1 j hM hjM]
      have hd2 : (M + M + j) / M = 2 := by
        have : M + M + j = 2 * M + j := by omega
        rw [this, div_block M 2 j hM hjM]
      have hd3 : (M + M + M + j) / M = 3 := by
        have : M + M + M + j = 3 * M + j := by omega
        rw [this, div_block M 3 j hM hjM]
      have hM1 : (1 + q) * M = M + q * M := by rw [Nat.add_mul, Nat.one_mul]
      have hM2 : (2 + q) * M = (M + M) + q * M := by rw [Nat.add_mul]; omega
      have hM3 : (3 + q) * M = (M + M + M) + q * M := by rw [Nat.add_mul]; omega
      have hm0 : ((j + (q * M + r)) % (4 * M)) / M = (0 + q) % 4 := by
        have hidx : j + (q * M + r) = (0 + q) * M + (j + r) := by rw [Nat.zero_add]; omega
        rw [hidx, mod4M_divM M (0 + q) (j + r) hM hjr]
      have hm1 : ((M + j + (q * M + r)) % (4 * M)) / M = (1 + q) % 4 := by
        have hidx : M + j + (q * M + r) = (1 + q) * M + (j + r) := by rw [hM1]; omega
        rw [hidx, mod4M_divM M (1 + q) (j + r) hM hjr]
      have hm2 : ((M + M + j + (q * M + r)) % (4 * M)) / M = (2 + q) % 4 := by
        have hidx : M + M + j + (q * M + r) = (2 + q) * M + (j + r) := by rw [hM2]; omega
        rw [hidx, mod4M_divM M (2 + q) (j + r) hM hjr]
      have hm3 : ((M + M + M + j + (q * M + r)) % (4 * M)) / M = (3 + q) % 4 := by
        have hidx : M + M + M + j + (q * M + r) = (3 + q) * M + (j + r) := by rw [hM3]; omega
        rw [hidx, mod4M_divM M (3 + q) (j + r) hM hjr]
      rw [hd0, hd1, hd2, hd3, hm0, hm1, hm2, hm3]
      exact four_quarter_sum q
  have hpart2 : sumRange r (fun j =>
      GI.add (GI.add (GI.add (chiTerm M (q * M + r) (M - r + j))
                             (chiTerm M (q * M + r) (M + (M - r + j))))
                     (chiTerm M (q * M + r) (M + M + (M - r + j))))
             (chiTerm M (q * M + r) (M + M + M + (M - r + j))))
      = GI.scale (4 * (r : Int)) (negIpow (q + 1)) := by
    rw [sumRange_congr r _ (fun _ => GI.scale 4 (negIpow (q + 1)))]
    · rw [sumRange_const, GI.scale_mul]
      have hcomm : (r : Int) * 4 = 4 * (r : Int) := Int.mul_comm _ _
      rw [hcomm]
    · intro j hj
      have hjLtM : j < M := Nat.lt_trans hj hr
      have hjM : M - r + j < M := by omega
      simp only [chiTerm]
      have hd0 : (M - r + j) / M = 0 := Nat.div_eq_of_lt hjM
      have hd1 : (M + (M - r + j)) / M = 1 := by
        have : M + (M - r + j) = 1 * M + (M - r + j) := by omega
        rw [this, div_block M 1 (M - r + j) hM hjM]
      have hd2 : (M + M + (M - r + j)) / M = 2 := by
        have : M + M + (M - r + j) = 2 * M + (M - r + j) := by omega
        rw [this, div_block M 2 (M - r + j) hM hjM]
      have hd3 : (M + M + M + (M - r + j)) / M = 3 := by
        have : M + M + M + (M - r + j) = 3 * M + (M - r + j) := by omega
        rw [this, div_block M 3 (M - r + j) hM hjM]
      have hM0s : (0 + (q + 1)) * M = q * M + M := by
        rw [Nat.zero_add, Nat.add_mul q 1 M, Nat.one_mul]
      have hM1s : (1 + (q + 1)) * M = M + (q * M + M) := by
        rw [Nat.add_mul 1 (q + 1) M, Nat.one_mul, Nat.add_mul q 1 M, Nat.one_mul]
      have hM2s : (2 + (q + 1)) * M = (M + M) + (q * M + M) := by
        rw [Nat.add_mul 2 (q + 1) M, Nat.add_mul q 1 M, Nat.one_mul]; omega
      have hM3s : (3 + (q + 1)) * M = (M + M + M) + (q * M + M) := by
        rw [Nat.add_mul 3 (q + 1) M, Nat.add_mul q 1 M, Nat.one_mul]; omega
      have hm0 : (((M - r + j) + (q * M + r)) % (4 * M)) / M = (0 + (q + 1)) % 4 := by
        have hidx : (M - r + j) + (q * M + r) = (0 + (q + 1)) * M + j := by rw [hM0s]; omega
        rw [hidx, mod4M_divM M (0 + (q + 1)) j hM hjLtM]
      have hm1 : ((M + (M - r + j) + (q * M + r)) % (4 * M)) / M = (1 + (q + 1)) % 4 := by
        have hidx : M + (M - r + j) + (q * M + r) = (1 + (q + 1)) * M + j := by rw [hM1s]; omega
        rw [hidx, mod4M_divM M (1 + (q + 1)) j hM hjLtM]
      have hm2 : ((M + M + (M - r + j) + (q * M + r)) % (4 * M)) / M = (2 + (q + 1)) % 4 := by
        have hidx : M + M + (M - r + j) + (q * M + r) = (2 + (q + 1)) * M + j := by rw [hM2s]; omega
        rw [hidx, mod4M_divM M (2 + (q + 1)) j hM hjLtM]
      have hm3 : ((M + M + M + (M - r + j) + (q * M + r)) % (4 * M)) / M = (3 + (q + 1)) % 4 := by
        have hidx : M + M + M + (M - r + j) + (q * M + r) = (3 + (q + 1)) * M + j := by rw [hM3s]; omega
        rw [hidx, mod4M_divM M (3 + (q + 1)) j hM hjLtM]
      rw [hd0, hd1, hd2, hd3, hm0, hm1, hm2, hm3]
      exact four_quarter_sum (q + 1)
  rw [hpart1, hpart2]
  rfl

-- ============================================================================
-- 3. OpenAI 279-01 Eq. (28) Amplification, Lemma 5.1, & ZeroSumFree Obstruction
-- ============================================================================

def goodOut (g b : Int) : Int := 2 * (b - g) + (g + b)
def badOut (g b : Int) : Int := 2 * (b - g) - (g + b)

/-- At success mass p = g / (g + b) = 1/4 (so b = 3 * g), badOut vanishes identically. -/
theorem openai_279_exact_quarter_amplification (g b : Int) (hq : b = 3 * g) :
    goodOut g b = 2 * (g + b) ∧ badOut g b = 0 := by
  unfold goodOut badOut
  exact ⟨by omega, by omega⟩

/-- Negative control: unequal scalar mass numerators b ≠ 3*g give a nonzero bad coefficient.
    A nonzero bad component also requires a nonzero bad vector. -/
theorem openai_279_non_quarter_residual (g b : Int) (hne : b ≠ 3 * g) :
    badOut g b ≠ 0 := by
  unfold badOut
  omega

/-- OpenAI 279-01 Lemma 5.1 arithmetic sublemma: distribute a supplied decomposition.
    The dyadic quotient and probability bounds are separate terms of the source lemma. -/
theorem openai_279_lemma51_dyadic_completion (A C R delta powW z : Int)
    (hz : z = A * C + R) :
    (A * C) * delta * powW + delta * (R * powW) = z * delta * powW := by
  rw [hz, Int.add_mul, Int.add_mul, ← Int.mul_assoc delta R powW, Int.mul_comm delta R,
      Int.mul_assoc R delta powW]

/-- ZeroSumFree classical pushforward monoids (DER-44992) cannot cancel nonzero terms. -/
theorem nat_zero_sum_free_no_cancel (a b : Nat) (h : a + b = 0) : a = 0 ∧ b = 0 :=
  ⟨by omega, by omega⟩

theorem bool_or_zero_sum_free (a b : Bool) (h : (a || b) = false) :
    a = false ∧ b = false := by
  cases a <;> cases b <;> simp at h ⊢

-- ============================================================================
-- 4. OpenAI 142-01 Composite Ring-Lifting Obstruction & Parity Invariant
-- ============================================================================

private theorem pred_mul_succ_eq (m : Nat) : m * (m + 2) + 1 = (m + 1) * (m + 1) := by
  rw [Nat.mul_add, Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]
  omega

/-- Any integer r ≡ 1 (mod p) and r ≡ -1 (mod q) with gcd(p,q)=1 and q odd
    satisfies r^2 ≡ 1 (mod p*q) and splits p*q via gcd(r - 1, p*q) = p. -/
theorem ring_lifting_nontrivial_sqrt_splits (p q r : Nat)
    (hp : 1 < p) (hq : 1 < q) (hr : 1 ≤ r)
    (_hcop : Nat.gcd p q = 1) (hq_odd : Nat.gcd 2 q = 1)
    (hdivp : p ∣ r - 1) (hdivq : q ∣ r + 1) :
    (r * r) % (p * q) = 1 % (p * q) ∧
      Nat.gcd (r - 1) (p * q) = p ∧
      1 < Nat.gcd (r - 1) (p * q) ∧
      Nat.gcd (r - 1) (p * q) < p * q := by
  have hrm1_rp1 : (r - 1) * (r + 1) = r * r - 1 := by
    have hr1 : r = (r - 1) + 1 := by omega
    have hr2 : r + 1 = (r - 1) + 2 := by omega
    have hsq : r * r = ((r - 1) + 1) * ((r - 1) + 1) := by
      exact congrArg (fun x => x * x) hr1
    have hmul : (r - 1) * (r + 1) + 1 = r * r := by
      rw [hr2, hsq]
      exact pred_mul_succ_eq (r - 1)
    omega
  have hpq_div_diff : (p * q) ∣ (r * r - 1) := by
    rw [← hrm1_rp1]
    exact Nat.mul_dvd_mul hdivp hdivq
  have hr2_ge_1 : 1 ≤ r * r := Nat.mul_le_mul hr hr
  have hmod : (r * r) % (p * q) = 1 % (p * q) := by
    obtain ⟨k, hk⟩ := hpq_div_diff
    have h1 : r * r = 1 + (p * q) * k := by omega
    rw [h1, Nat.add_mul_mod_self_left]
  have hgcd_p : Nat.gcd (r - 1) p = p := Nat.gcd_eq_right hdivp
  have hgcd_q : Nat.gcd (r - 1) q = 1 := by
    have hgd_rm1 : Nat.gcd (r - 1) q ∣ r - 1 := Nat.gcd_dvd_left (r - 1) q
    have hgd_q : Nat.gcd (r - 1) q ∣ q := Nat.gcd_dvd_right (r - 1) q
    have hgd_rp1 : Nat.gcd (r - 1) q ∣ r + 1 := Nat.dvd_trans hgd_q hdivq
    have hgd_2 : Nat.gcd (r - 1) q ∣ 2 := by
      have hdiff : 2 = (r + 1) - (r - 1) := by omega
      rw [hdiff]
      exact Nat.dvd_sub hgd_rp1 hgd_rm1
    have hgd_1 : Nat.gcd (r - 1) q ∣ Nat.gcd 2 q := Nat.dvd_gcd hgd_2 hgd_q
    rw [hq_odd] at hgd_1
    exact Nat.eq_one_of_dvd_one hgd_1
  have hgcd_mul : Nat.gcd (r - 1) (p * q) = Nat.gcd (r - 1) p * Nat.gcd (r - 1) q := by
    apply Nat.dvd_antisymm
    · rw [hgcd_p, hgcd_q, Nat.mul_one]
      have hleft := Nat.gcd_dvd_left (r - 1) (p * q)
      have hright := Nat.gcd_dvd_right (r - 1) (p * q)
      have hdq1 : Nat.gcd (Nat.gcd (r - 1) (p * q)) q = 1 := by
        have hd1 : Nat.gcd (Nat.gcd (r - 1) (p * q)) q ∣ r - 1 :=
          Nat.dvd_trans (Nat.gcd_dvd_left _ _) hleft
        have hd2 : Nat.gcd (Nat.gcd (r - 1) (p * q)) q ∣ q := Nat.gcd_dvd_right _ _
        have hd3 : Nat.gcd (Nat.gcd (r - 1) (p * q)) q ∣ Nat.gcd (r - 1) q := Nat.dvd_gcd hd1 hd2
        rw [hgcd_q] at hd3
        exact Nat.eq_one_of_dvd_one hd3
      have : Nat.Coprime (Nat.gcd (r - 1) (p * q)) q := hdq1
      exact this.dvd_of_dvd_mul_right hright
    · rw [hgcd_p, hgcd_q, Nat.mul_one]
      exact Nat.dvd_gcd hdivp (Nat.dvd_mul_right p q)
  rw [hgcd_p, hgcd_q, Nat.mul_one] at hgcd_mul
  have hgt1 : 1 < Nat.gcd (r - 1) (p * q) := by
    rw [hgcd_mul]
    exact hp
  have hltN : Nat.gcd (r - 1) (p * q) < p * q := by
    rw [hgcd_mul]
    have hpos : 0 < p * (q - 1) := Nat.mul_pos (by omega) (by omega)
    have hsplit : p * q = p + p * (q - 1) := by
      have hq1 : q = 1 + (q - 1) := by omega
      have hmul : p * q = p * (1 + (q - 1)) := congrArg (p * ·) hq1
      rw [hmul, Nat.mul_add, Nat.mul_one]
    omega
  exact ⟨hmod, hgcd_mul, hgt1, hltN⟩

/-- OpenAI 142-01 Prop 2.3: for even N = 2k (k >= 1), N does not divide N(N-1)/2 = k(2k-1). -/
theorem openai_142_even_degree_orientation_obstruction (k : Nat) (hk : 1 ≤ k) :
    ¬ ((2 * k) ∣ (k * (2 * k - 1))) := by
  intro hdiv
  obtain ⟨m, hm⟩ := hdiv
  have hassoc : (2 * k) * m = k * (2 * m) := by
    rw [Nat.mul_comm 2 k, Nat.mul_assoc k 2 m]
  have h1 : k * (2 * m) = k * (2 * k - 1) := by
    rw [← hassoc, ← hm]
  have h2 : 2 * m = 2 * k - 1 := Nat.eq_of_mul_eq_mul_left hk h1
  omega

/-- Contrast for odd N = 3: 3 divides 3(3-1)/2 = 3. -/
theorem openai_142_odd_degree_orientation_divisible : 3 ∣ (3 * (3 - 1) / 2) := by
  decide

-- ============================================================================
-- 5. OpenAI 378-01 Remark 4.4 Separation & Lemma 5.1/5.2 Mod-4 Lift
-- ============================================================================

def c378 (z0 z1 z2 z12 : Int) : Int := z0 - z1 - z2 + z12
def Pu378 (T z0 z1 z2 : Int) : Int := 2 * z0 - T * z1 - 2 * T * z2

/-- Exact Remark 4.4 of OpenAI 378-01 (p. 30, scaled by 2 to stay in Z):
    at T = 0 it restores 2*z0; at T = 1 and T = 2 fixing c378 isolates group coords. -/
theorem openai_378_remark44_separation (z0 z1 z2 z12 : Int) :
    Pu378 0 z0 z1 z2 = 2 * z0 ∧
    Pu378 1 z0 z1 z2 = 2 * c378 z0 z1 z2 z12 + z1 - 2 * z12 ∧
    Pu378 2 z0 z1 z2 = 2 * c378 z0 z1 z2 z12 - 2 * z2 - 2 * z12 := by
  unfold Pu378 c378
  exact ⟨by omega, by omega, by omega⟩

def h378 (y : Int) : Int := y * (y - 1)
def p2_378 (y : Int) : Int := (1 - y) + (2 * y - 1) * h378 y
def trunc2_378 (y1 y2 : Int) : Int :=
  (1 - y1) * (1 - y2) + (2 * y1 - 1) * h378 y1 * (1 - y2) + (1 - y1) * (2 * y2 - 1) * h378 y2

private theorem int_mod2_cases (y : Int) : y % 2 = 0 ∨ y % 2 = 1 := by
  have h0 : 0 ≤ y % 2 := Int.emod_nonneg y (by decide)
  have h1 : y % 2 < 2 := Int.emod_lt_of_pos y (by decide)
  omega

private theorem even_mul_pred (y : Int) : ∃ k : Int, y * (y - 1) = 2 * k := by
  rcases int_mod2_cases y with he | ho
  · have hq : y = 2 * (y / 2) := by omega
    refine ⟨(y / 2) * (y - 1), ?_⟩
    have hl : y * (y - 1) = (2 * (y / 2)) * (y - 1) := congrArg (· * (y - 1)) hq
    rw [hl, Int.mul_assoc]
  · have hq : y - 1 = 2 * ((y - 1) / 2) := by omega
    refine ⟨y * ((y - 1) / 2), ?_⟩
    have hl : y * (y - 1) = y * (2 * ((y - 1) / 2)) := congrArg (y * ·) hq
    rw [hl, ← Int.mul_assoc, Int.mul_comm y 2, Int.mul_assoc]

private theorem p2_even_id (k : Int) :
    (1 - 2 * k) + (2 * (2 * k) - 1) * (2 * k * (2 * k - 1)) =
      1 + 4 * (4 * (k * (k * k)) - 3 * (k * k)) := by
  have hlin : 2 * (2 * k) - 1 = 4 * k - 1 := by omega
  have h1 : 2 * k * (2 * k - 1) = 4 * (k * k) - 2 * k := by
    rw [Int.mul_sub, Int.mul_one, Int.mul_assoc 2 k (2 * k), ← Int.mul_assoc k 2 k,
        Int.mul_comm k 2, Int.mul_assoc 2 k k, ← Int.mul_assoc 2 2 (k * k)]
    omega
  have h2 : (4 * k - 1) * (4 * (k * k) - 2 * k) =
      16 * (k * (k * k)) - 12 * (k * k) + 2 * k := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.one_mul]
    have ha : 4 * k * (4 * (k * k)) = 16 * (k * (k * k)) := by
      rw [Int.mul_assoc 4 k (4 * (k * k)), ← Int.mul_assoc k 4 (k * k),
          Int.mul_comm k 4, Int.mul_assoc 4 k (k * k), ← Int.mul_assoc 4 4 (k * (k * k))]
      rfl
    have hb : 4 * k * (2 * k) = 8 * (k * k) := by
      rw [Int.mul_assoc 4 k (2 * k), ← Int.mul_assoc k 2 k, Int.mul_comm k 2,
          Int.mul_assoc 2 k k, ← Int.mul_assoc 4 2 (k * k)]
      rfl
    rw [ha, hb]
    omega
  have hrhs : 4 * (4 * (k * (k * k)) - 3 * (k * k)) =
      16 * (k * (k * k)) - 12 * (k * k) := by
    rw [Int.mul_sub, ← Int.mul_assoc 4 4 (k * (k * k)), ← Int.mul_assoc 4 3 (k * k)]
    rfl
  rw [hlin, h1, h2, hrhs]
  omega

private theorem p2_odd_id (k : Int) :
    (1 - (2 * k + 1)) + (2 * (2 * k + 1) - 1) * ((2 * k + 1) * ((2 * k + 1) - 1)) =
      4 * (4 * (k * (k * k)) + 3 * (k * k)) := by
  have hlin1 : 2 * (2 * k + 1) - 1 = 4 * k + 1 := by omega
  have hlin2 : (2 * k + 1) - 1 = 2 * k := by omega
  have h1 : (2 * k + 1) * (2 * k) = 4 * (k * k) + 2 * k := by
    rw [Int.add_mul, Int.one_mul, Int.mul_assoc 2 k (2 * k), ← Int.mul_assoc k 2 k,
        Int.mul_comm k 2, Int.mul_assoc 2 k k, ← Int.mul_assoc 2 2 (k * k)]
    omega
  have h2 : (4 * k + 1) * (4 * (k * k) + 2 * k) =
      16 * (k * (k * k)) + 12 * (k * k) + 2 * k := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.one_mul]
    have ha : 4 * k * (4 * (k * k)) = 16 * (k * (k * k)) := by
      rw [Int.mul_assoc 4 k (4 * (k * k)), ← Int.mul_assoc k 4 (k * k),
          Int.mul_comm k 4, Int.mul_assoc 4 k (k * k), ← Int.mul_assoc 4 4 (k * (k * k))]
      rfl
    have hb : 4 * k * (2 * k) = 8 * (k * k) := by
      rw [Int.mul_assoc 4 k (2 * k), ← Int.mul_assoc k 2 k, Int.mul_comm k 2,
          Int.mul_assoc 2 k k, ← Int.mul_assoc 4 2 (k * k)]
      rfl
    rw [ha, hb]
    omega
  have hrhs : 4 * (4 * (k * (k * k)) + 3 * (k * k)) =
      16 * (k * (k * k)) + 12 * (k * k) := by
    rw [Int.mul_add, ← Int.mul_assoc 4 4 (k * (k * k)), ← Int.mul_assoc 4 3 (k * k)]
    rfl
  rw [hlin1, hlin2, h1, h2, hrhs]
  omega

/-- OpenAI 378-01 Lemma 5.1 (l = 2): p2(y) ≡ 1_{2 | y} (mod 4) for all integers y. -/
theorem openai_378_lemma51_p2_mod4 (y : Int) :
    p2_378 y % 4 = if y % 2 = 0 then 1 else 0 := by
  unfold p2_378 h378
  rcases int_mod2_cases y with he | ho
  · rw [if_pos he]
    have hy : y = 2 * (y / 2) := by omega
    rw [hy, p2_even_id (y / 2)]
    omega
  · have hne : y % 2 ≠ 0 := by omega
    rw [if_neg hne]
    have hy : y = 2 * (y / 2) + 1 := by omega
    rw [hy, p2_odd_id (y / 2)]
    omega

/-- OpenAI 378-01 Lemma 5.2 (l = 2): V^2-truncated product agrees with full product mod 4. -/
theorem openai_378_lemma52_trunc2_mod4 (y1 y2 : Int) :
    trunc2_378 y1 y2 % 4 = (p2_378 y1 * p2_378 y2) % 4 := by
  obtain ⟨k1, hk1⟩ := even_mul_pred y1
  obtain ⟨k2, hk2⟩ := even_mul_pred y2
  have hprod :
      p2_378 y1 * p2_378 y2 =
        trunc2_378 y1 y2 + 4 * (((2 * y1 - 1) * (2 * y2 - 1)) * (k1 * k2)) := by
    unfold p2_378 trunc2_378
    have h4 : (2 * y1 - 1) * h378 y1 * ((2 * y2 - 1) * h378 y2) =
        4 * (((2 * y1 - 1) * (2 * y2 - 1)) * (k1 * k2)) := by
      unfold h378
      rw [hk1, hk2]
      have ha : (2 * y1 - 1) * (2 * k1) = 2 * ((2 * y1 - 1) * k1) := by
        rw [← Int.mul_assoc, Int.mul_comm (2 * y1 - 1) 2, Int.mul_assoc]
      have hb : (2 * y2 - 1) * (2 * k2) = 2 * ((2 * y2 - 1) * k2) := by
        rw [← Int.mul_assoc, Int.mul_comm (2 * y2 - 1) 2, Int.mul_assoc]
      rw [ha, hb]
      have hc : (2 * ((2 * y1 - 1) * k1)) * (2 * ((2 * y2 - 1) * k2)) =
          4 * (((2 * y1 - 1) * k1) * ((2 * y2 - 1) * k2)) := by
        rw [Int.mul_assoc 2 ((2 * y1 - 1) * k1) (2 * ((2 * y2 - 1) * k2)),
            ← Int.mul_assoc ((2 * y1 - 1) * k1) 2 ((2 * y2 - 1) * k2),
            Int.mul_comm ((2 * y1 - 1) * k1) 2,
            Int.mul_assoc 2 ((2 * y1 - 1) * k1) ((2 * y2 - 1) * k2),
            ← Int.mul_assoc 2 2 _]
        rfl
      have hd : ((2 * y1 - 1) * k1) * ((2 * y2 - 1) * k2) =
          ((2 * y1 - 1) * (2 * y2 - 1)) * (k1 * k2) := by
        rw [Int.mul_assoc, ← Int.mul_assoc k1 (2 * y2 - 1) k2, Int.mul_comm k1 (2 * y2 - 1),
            Int.mul_assoc (2 * y2 - 1) k1 k2, ← Int.mul_assoc]
      rw [hc, hd]
    rw [Int.add_mul, Int.mul_add, Int.mul_add, h4]
    have hassoc : (1 - y1) * ((2 * y2 - 1) * h378 y2) = (1 - y1) * (2 * y2 - 1) * h378 y2 := by
      rw [Int.mul_assoc]
    rw [hassoc]
    omega
  rw [hprod]
  omega

end ContainerlessFactoringKernel
