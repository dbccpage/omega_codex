import TheAleph.aleph
import TheLibraryOfBabel.DistinctionKernel

/-!
# RSA-Break & Finite-Stage ISP Tower Kernel (`RsabreakTower`)

AuthorityEffect: None. GenesisEffect: None.

Integrates the `experiments/rsabreak` Lean formalizations, finite descent /
enumeration checks, and the choice-free finite-stage core of
`experiments/rsabreak/isp-hilbert-spaces` into `AnomalonCosmos.TheLibraryOfBabel`:

* `experiments/rsabreak/lean4/ContainerlessFactoringKernel.lean` (`RSB-07`–`RSB-10`):
  Gaussian integers `GI` (`Z[i]`), OpenAI `279-01` Lemma 3.2 exact overlap,
  Eq. (28) amplification & negative control, Lemma 5.1 dyadic completion,
  `ZeroSumFree` obstruction (`DER-44992`), OpenAI `142-01` composite ring-lifting
  & Prop. 2.3 orientation parity, and OpenAI `378-01` Remark 4.4 / Lemma 5.1–5.2
  mod-4 lift + mod-8 truncation negative control.
* `experiments/rsabreak/paper_claim_ledger.md` & `paper.md` & Python checks
  (`torus_readout.py`, `containerless_frontier_checks.py`): `RSB-01` erasure
  collision, `RSB-02` 1,024-graph 5-vertex 2-colourability census (`376` / `648`),
  `RSB-05` bit-length factor collision `(35, 39)`, and `RSB-06` 256-record `2 × 2`
  torus readout & coboundary invariance.
* `experiments/rsabreak/isp-hilbert-spaces/Minimal/{Slots,Tower}.lean`
  (companion source on Lean `v4.34.1` + `Mathlib`): choice-free finite-stage
  algebraic core (`SlotVec`, `DiscreteIspTower`, `up`, `Vs`, `Vs_up`,
  `sum_normSq_Vs_le`, cleared-integer `isp_splitting_telescope`, and
  `isp_fibers_averaging_bound`). The continuum completion into `ℓ²(ℕ, ℂ)` in
  `Minimal/Limit.lean` remains an external Mathlib boundary and is not imported
  into this `Init`-only module.

## Scope and `Terms` ledger

* **Supplied, not derived:** Lean 4.33.0 core arithmetic (`Nat`, `Int`, `Bool`,
  `Fin`, `List`, `DecidableEq`, `decide`), `TheAleph.Collision`,
  `DistinctionKernel.no_decoder`, finite factoring inputs `(p, q, r)`, and
  the abstract tower fields inside `DiscreteIspTower`.
* **Excluded scope (`OWE-51` / `RSB-10`):** No uniform polynomial-time
  classical factoring algorithm and no uniform `P ≠ NP` separation are claimed
  from finite witness quotients or finite-stage tower estimates.

## Claim Hygiene summary

1. **Supports:** Conditional machine-checked verification over Core Lean 4.33.0
   of the `RSB-01`..`RSB-10` containerless factoring/readout identities, finite
   enumerations, non-decoder collisions, and finite-stage ISP fiber/splitting
   inequalities without `sorry` or `Classical.choice`.
2. **Does not support:** Continuum `ℓ²` invariant-subspace completeness (hosted
   externally in `isp-hilbert-spaces` under Mathlib + `Classical.choice`),
   external analytic estimates (`279-01` Lemma 3.4, `142-01` `[21]`, GRH), or
   uniform classical factoring lower bounds.
3. **Narrowest defensible claim:** On declared Core Lean 4.33.0 `Terms`, every
   declaration below elaborates under `-DwarningAsError=true` within axioms
   `{propext, Quot.sound}`.
4. **Next test:** Bridge `GI` directly to `SN.SnComplex.SnGauss` in `aleph_001.lean`
   and extend `AlephZero.unified_cosmos_full_bundle`.
-/

namespace AnomalonCosmos.TheLibraryOfBabel.RsabreakTower

open AnomalonCosmos.TheAleph
open AnomalonCosmos.TheLibraryOfBabel.DistinctionKernel

/-! ## 1. Containerless factoring kernel (`RSB-07`..`RSB-10`) -/

section ContainerlessKernel

/-- Gaussian integers `Z[i]`. -/
structure GI where
  re : Int
  im : Int
  deriving DecidableEq, Repr

namespace GI

def zero : GI := ⟨0, 0⟩
def one : GI := ⟨1, 0⟩
def add (a b : GI) : GI := ⟨a.re + b.re, a.im + b.im⟩
def mul (a b : GI) : GI := ⟨a.re * b.re - a.im * b.im, a.re * b.im + a.im * b.re⟩
def conj (a : GI) : GI := ⟨a.re, -a.im⟩
def scale (k : Int) (a : GI) : GI := ⟨k * a.re, k * a.im⟩
def normSq (a : GI) : Nat := (a.re * a.re + a.im * a.im).toNat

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

/-- Signed cancellation exists in `GI` (contrasting `Nat` / `Bool` `ZeroSumFree`). -/
theorem cancel_witness : add ⟨1, 0⟩ ⟨-1, 0⟩ = zero := rfl

theorem normSq_zero : normSq zero = 0 := rfl

end GI

/-- `i^k` in `Z[i]`, cyclic of period 4. -/
def iPow (k : Nat) : GI :=
  match k % 4 with
  | 0 => ⟨1, 0⟩
  | 1 => ⟨0, 1⟩
  | 2 => ⟨-1, 0⟩
  | _ => ⟨0, -1⟩

/-- `(-i)^k` in `Z[i]`, cyclic of period 4. -/
def negIpow (k : Nat) : GI :=
  match k % 4 with
  | 0 => ⟨1, 0⟩
  | 1 => ⟨0, -1⟩
  | 2 => ⟨-1, 0⟩
  | _ => ⟨0, 1⟩

theorem iPow_mod_four (k : Nat) : iPow (k % 4) = iPow k := by
  simp [iPow]

theorem negIpow_add_two (q : Nat) : negIpow (q + 2) = GI.scale (-1) (negIpow q) := by
  have hq : q % 4 < 4 := Nat.mod_lt q (by decide)
  have hq2 : (q + 2) % 4 = (q % 4 + 2) % 4 := by omega
  unfold negIpow
  rw [hq2]
  match hq_val : q % 4, hq with
  | 0, _ => decide
  | 1, _ => decide
  | 2, _ => decide
  | 3, _ => decide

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

/-- Exact numerator of `Q * ⟨chi | T_D | chi⟩` for `Q = 4 * M`. -/
def chiTerm (M D y : Nat) : GI :=
  GI.mul (GI.conj (iPow (((y + D) % (4 * M)) / M))) (iPow (y / M))

def chiOverlapNum (M D : Nat) : GI :=
  sumRange (4 * M) (chiTerm M D)

/-- Exact numerator of `Q * g(D / Q)` where `D = q * M + r`, `0 ≤ r < M`. -/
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

/-- Exact OpenAI `279-01` Lemma 3.2 identity for all `M ≥ 1`, `q ≥ 0`, `r < M`. -/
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

/-- Half-period sign flip on the ramp numerator: `gNum M (q + 2) r = -1 • gNum M q r`. -/
theorem control_279_half_period_negation (M q r : Nat) :
    gNum M (q + 2) r = GI.scale (-1) (gNum M q r) := by
  have hdist (k : Int) (a b : GI) :
      GI.scale k (GI.add a b) = GI.add (GI.scale k a) (GI.scale k b) := by
    cases a; cases b; simp [GI.scale, GI.add, Int.mul_add]
  unfold gNum
  rw [negIpow_add_two q, show q + 2 + 1 = (q + 1) + 2 by omega, negIpow_add_two (q + 1),
      hdist, GI.scale_mul, GI.scale_mul, GI.scale_mul, GI.scale_mul,
      Int.mul_comm (-1) (4 * ((M - r : Nat) : Int)), Int.mul_comm (-1) (4 * (r : Int))]

def goodOut (g b : Int) : Int := 2 * (b - g) + (g + b)
def badOut (g b : Int) : Int := 2 * (b - g) - (g + b)

/-- At success mass `p = 1/4` (`b = 3 * g`), `badOut` vanishes identically. -/
theorem openai_279_exact_quarter_amplification (g b : Int) (hq : b = 3 * g) :
    goodOut g b = 2 * (g + b) ∧ badOut g b = 0 := by
  unfold goodOut badOut
  exact ⟨by omega, by omega⟩

/-- Negative control: unequal mass numerators (`b ≠ 3 * g`) leave a nonzero bad residual. -/
theorem openai_279_non_quarter_residual (g b : Int) (hne : b ≠ 3 * g) :
    badOut g b ≠ 0 := by
  unfold badOut
  omega

/-- Negative control at `p = 1/3` (`g = 1, b = 2`, total mass `3`): `goodOut^2 / 3^3 = 25 / 27 < 1`. -/
theorem control_279_p_third_residual :
    goodOut 1 2 = 5 ∧ badOut 1 2 = -1 ∧ 5 * 5 < 3 * 3 * 3 :=
  ⟨rfl, rfl, by decide⟩

/-- OpenAI `279-01` Lemma 5.1 arithmetic identity distributing `z = A * C + R`. -/
theorem openai_279_lemma51_dyadic_completion (A C R delta powW z : Int)
    (hz : z = A * C + R) :
    (A * C) * delta * powW + delta * (R * powW) = z * delta * powW := by
  rw [hz, Int.add_mul, Int.add_mul, ← Int.mul_assoc delta R powW, Int.mul_comm delta R,
      Int.mul_assoc R delta powW]

/-- `ZeroSumFree` classical pushforward monoids (`DER-44992`) allow no nonzero cancellation. -/
theorem nat_zero_sum_free_no_cancel (a b : Nat) (h : a + b = 0) : a = 0 ∧ b = 0 :=
  ⟨by omega, by omega⟩

theorem bool_or_zero_sum_free (a b : Bool) (h : (a || b) = false) :
    a = false ∧ b = false := by
  cases a <;> cases b <;> simp at h ⊢

private theorem pred_mul_succ_eq (m : Nat) : m * (m + 2) + 1 = (m + 1) * (m + 1) := by
  rw [Nat.mul_add, Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]
  omega

/-- Composite ring-lifting splitting wall (`142-01`): `r ≡ 1 (mod p)` and `r ≡ -1 (mod q)`
forces `r^2 ≡ 1 (mod p*q)` and splits `p * q` via `gcd (r - 1) (p * q) = p`. -/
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
    have hsq : r * r = ((r - 1) + 1) * ((r - 1) + 1) := congrArg (fun x => x * x) hr1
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
      have hcopq : Nat.Coprime (Nat.gcd (r - 1) (p * q)) q := hdq1
      exact hcopq.dvd_of_dvd_mul_right hright
    · rw [hgcd_p, hgcd_q, Nat.mul_one]
      exact Nat.dvd_gcd hdivp (Nat.dvd_mul_right p q)
  rw [hgcd_p, hgcd_q, Nat.mul_one] at hgcd_mul
  have hgt1 : 1 < Nat.gcd (r - 1) (p * q) := by
    rw [hgcd_mul]; exact hp
  have hltN : Nat.gcd (r - 1) (p * q) < p * q := by
    rw [hgcd_mul]
    have hpos : 0 < p * (q - 1) := Nat.mul_pos (by omega) (by omega)
    have hsplit : p * q = p + p * (q - 1) := by
      have hq1 : q = 1 + (q - 1) := by omega
      have hmul : p * q = p * (1 + (q - 1)) := congrArg (p * ·) hq1
      rw [hmul, Nat.mul_add, Nat.mul_one]
    omega
  exact ⟨hmod, hgcd_mul, hgt1, hltN⟩

/-- Composite witness `(p, q, r) = (2, 3, 5)` and prime negative controls `17, 19, 23`. -/
theorem control_142_composite_and_primes :
    5 % 6 = 5 ∧ Nat.gcd (5 - 1) 6 = 2 ∧
    ([17, 19, 23].all fun p =>
      (List.range (p - 2)).all fun r => r < 2 || (r * r) % p != 1) = true := by
  decide

/-- OpenAI `142-01` Prop. 2.3: for even `N = 2k` (`k ≥ 1`), `2k` does not divide `k * (2k - 1)`. -/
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

/-- Contrast for odd `N = 3`: `3 ∣ 3 * (3 - 1) / 2`. -/
theorem openai_142_odd_degree_orientation_divisible : 3 ∣ (3 * (3 - 1) / 2) := by
  decide

def c378 (z0 z1 z2 z12 : Int) : Int := z0 - z1 - z2 + z12
def Pu378 (T z0 z1 z2 : Int) : Int := 2 * z0 - T * z1 - 2 * T * z2

/-- Exact Remark 4.4 of OpenAI `378-01` (scaled by 2 in `Z`). -/
theorem openai_378_remark44_separation (z0 z1 z2 z12 : Int) :
    Pu378 0 z0 z1 z2 = 2 * z0 ∧
    Pu378 1 z0 z1 z2 = 2 * c378 z0 z1 z2 z12 + z1 - 2 * z12 ∧
    Pu378 2 z0 z1 z2 = 2 * c378 z0 z1 z2 z12 - 2 * z2 - 2 * z12 := by
  unfold Pu378 c378
  exact ⟨by omega, by omega, by omega⟩

theorem control_378_remark44_zeta :
    c378 1 1 0 0 = 0 ∧ Pu378 1 1 1 0 = 1 := ⟨rfl, rfl⟩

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
    rw [ha, hb]; omega
  have hrhs : 4 * (4 * (k * (k * k)) - 3 * (k * k)) =
      16 * (k * (k * k)) - 12 * (k * k) := by
    rw [Int.mul_sub, ← Int.mul_assoc 4 4 (k * (k * k)), ← Int.mul_assoc 4 3 (k * k)]
    rfl
  rw [hlin, h1, h2, hrhs]; omega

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
    rw [ha, hb]; omega
  have hrhs : 4 * (4 * (k * (k * k)) + 3 * (k * k)) =
      16 * (k * (k * k)) + 12 * (k * k) := by
    rw [Int.mul_add, ← Int.mul_assoc 4 4 (k * (k * k)), ← Int.mul_assoc 4 3 (k * k)]
    rfl
  rw [hlin1, hlin2, h1, h2, hrhs]; omega

/-- OpenAI `378-01` Lemma 5.1 (`ℓ = 2`): `p2_378 y ≡ 1_{2 ∣ y} (mod 4)`. -/
theorem openai_378_lemma51_p2_mod4 (y : Int) :
    p2_378 y % 4 = if y % 2 = 0 then 1 else 0 := by
  unfold p2_378 h378
  rcases int_mod2_cases y with he | ho
  · rw [if_pos he]
    have hy : y = 2 * (y / 2) := by omega
    rw [hy, p2_even_id (y / 2)]; omega
  · have hne : y % 2 ≠ 0 := by omega
    rw [if_neg hne]
    have hy : y = 2 * (y / 2) + 1 := by omega
    rw [hy, p2_odd_id (y / 2)]; omega

/-- OpenAI `378-01` Lemma 5.2 (`ℓ = 2`): `V^2`-truncated product agrees with full product mod 4. -/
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
    rw [hassoc]; omega
  rw [hprod]; omega

/-- Negative control: `mod 4` agreement does not lift to `mod 8` at `(y1 = 2, y2 = 2)`. -/
theorem control_378_mod8_truncation_fails :
    (p2_378 2 * p2_378 2) % 8 = 1 ∧ trunc2_378 2 2 % 8 = 5 :=
  ⟨rfl, rfl⟩

/-- Complementary-energy Schur completion identity & direction `(5, -2)` refutation (`FSP`). -/
theorem control_fsp_schur_identity (p q : Int) :
    5 * (p * p + 4 * p * q + 5 * q * q) = p * p + (2 * p + 5 * q) * (2 * p + 5 * q) ∧
    (5 : Int) * (5 * 5 + 4 * 5 * (-2) + 5 * (-2) * (-2)) < (5 * 5 + (-2) * (-2)) := by
  refine ⟨by
    have h1 : (2 * p + 5 * q) * (2 * p + 5 * q) =
        4 * (p * p) + 20 * (p * q) + 25 * (q * q) := by
      rw [Int.add_mul, Int.mul_add, Int.mul_add]
      have ha : 2 * p * (2 * p) = 4 * (p * p) := by
        rw [Int.mul_assoc 2 p (2 * p), ← Int.mul_assoc p 2 p, Int.mul_comm p 2, Int.mul_assoc 2 p p,
            ← Int.mul_assoc 2 2 (p * p)]; rfl
      have hb : 2 * p * (5 * q) = 10 * (p * q) := by
        rw [Int.mul_assoc 2 p (5 * q), ← Int.mul_assoc p 5 q, Int.mul_comm p 5, Int.mul_assoc 5 p q,
            ← Int.mul_assoc 2 5 (p * q)]; rfl
      have hc : 5 * q * (2 * p) = 10 * (p * q) := by
        rw [Int.mul_assoc 5 q (2 * p), ← Int.mul_assoc q 2 p, Int.mul_comm q 2, Int.mul_assoc 2 q p,
            Int.mul_comm q p, ← Int.mul_assoc 5 2 (p * q)]; rfl
      have hd : 5 * q * (5 * q) = 25 * (q * q) := by
        rw [Int.mul_assoc 5 q (5 * q), ← Int.mul_assoc q 5 q, Int.mul_comm q 5, Int.mul_assoc 5 q q,
            ← Int.mul_assoc 5 5 (q * q)]; rfl
      rw [ha, hb, hc, hd]; omega
    rw [h1, Int.mul_add, Int.mul_add, Int.mul_assoc 4 p q, ← Int.mul_assoc 5 4 (p * q),
        Int.mul_assoc 5 q q, ← Int.mul_assoc 5 5 (q * q)]
    omega, by decide⟩

/-- Divide-and-conquer indicator sum over `[0 .. 2^d - 1]` with tree depth `d` (Core Lean). -/
def foldPow2 (f : Nat → Nat) : Nat → Nat → Nat
  | 0, base => f base
  | d + 1, base => foldPow2 f d (base * 2) + foldPow2 f d (base * 2 + 1)

/-- Divide-and-conquer all-indices check over `[0 .. 2^d - 1]` with tree depth `d` (Core Lean). -/
def allPow2 (p : Nat → Bool) : Nat → Nat → Bool
  | 0, base => p base
  | d + 1, base => allPow2 p d (base * 2) && allPow2 p d (base * 2 + 1)

def isProperCycle (n mask : Nat) : Bool :=
  (List.range n).all fun i =>
    ((mask >>> i) &&& 1) != ((mask >>> ((i + 1) % n)) &&& 1)

theorem control_fsp_9cycle_vs_8cycle :
    foldPow2 (fun m => if isProperCycle 9 m then 1 else 0) 9 0 = 0 ∧
    foldPow2 (fun m => if isProperCycle 8 m then 1 else 0) 8 0 = 2 := by
  decide

end ContainerlessKernel

/-! ## 2. Finite descent, K5 census, factoring bit-length, & 2x2 torus readout (`RSB-01`..`RSB-06`) -/

section FiniteDescentAndTorus

/-- Named pair check `a ≠ b` on a Boolean triple (`RSB-01`). -/
def namedPair (t : Bool × Bool × Bool) : Bool :=
  t.1 != t.2.1

/-- Erased mixed-triple test (`RSB-01`): whether both `false` and `true` occur in the triple. -/
def erasedMixed (t : Bool × Bool × Bool) : Bool :=
  (t.1 || t.2.1 || t.2.2) && !(t.1 && t.2.1 && t.2.2)

def allBoolTriples : List (Bool × Bool × Bool) :=
  [(false, false, false), (false, false, true), (false, true, false), (false, true, true),
   (true, false, false), (true, false, true), (true, true, false), (true, true, true)]

theorem rsb01_counts :
    allBoolTriples.countP namedPair = 4 ∧
    allBoolTriples.countP erasedMixed = 6 ∧
    allBoolTriples.countP (fun t => erasedMixed t && !namedPair t) = 2 := by
  decide

/-- Countermodel `(0,1,0)` vs `(0,0,1)`: same erased report, opposite named-pair verdict. -/
theorem rsb01_erasure_collision :
    Collision erasedMixed namedPair (false, true, false) (false, false, true) :=
  ⟨rfl, by decide⟩

theorem rsb01_blocks_decoder :
    ¬ ∃ decode : Bool → Bool, ∀ t, decode (erasedMixed t) = namedPair t :=
  DistinctionKernel.no_decoder erasedMixed namedPair rsb01_erasure_collision.1 rsb01_erasure_collision.2

theorem rsb01_one_bit_tag_recovers :
    ∃ decode : (Bool × Bool) → Bool,
      ∀ t, decode (erasedMixed t, t.1 != t.2.1) = namedPair t :=
  ⟨fun p => p.2, fun _ => rfl⟩

/-- Monochromatic 10-bit edge mask for a 5-vertex 2-colouring `c < 16` with vertex 0 = `false`. -/
def monoEdgeMask5 (c : Nat) : Nat :=
  let v0 : Nat := 0
  let v1 : Nat := (c >>> 0) &&& 1
  let v2 : Nat := (c >>> 1) &&& 1
  let v3 : Nat := (c >>> 2) &&& 1
  let v4 : Nat := (c >>> 3) &&& 1
  let bit (a b pos : Nat) : Nat := if a == b then 1 <<< pos else 0
  bit v0 v1 0 ||| bit v0 v2 1 ||| bit v0 v3 2 ||| bit v0 v4 3 |||
  bit v1 v2 4 ||| bit v1 v3 5 ||| bit v1 v4 6 |||
  bit v2 v3 7 ||| bit v2 v4 8 ||| bit v3 v4 9

def isBip5Mask (m : Nat) : Bool :=
  !allPow2 (fun c => (m &&& monoEdgeMask5 c) != 0) 4 0

def bipartiteCountK5 : Nat :=
  foldPow2 (fun m => if isBip5Mask m then 1 else 0) 10 0

/-- `RSB-02` independent check: of `2^10 = 1024` simple labelled 5-vertex graphs,
`376` are bipartite and `648` are not. -/
theorem rsb02_five_vertex_bipartite_census :
    bipartiteCountK5 = 376 ∧ 1024 - bipartiteCountK5 = 648 := by
  decide

/-- Positive binary bit length `⌊log2 n⌋ + 1` (`0 ↦ 0`). -/
def bitLen : Nat → Nat
  | 0 => 0
  | n + 1 => Nat.log2 (n + 1) + 1

/-- Least prime factor / fallback identity for `RSB-05` finite checks. -/
def smallerFactor (n : Nat) : Nat :=
  if n ≤ 1 then n
  else match (List.range n).find? (fun d => 2 ≤ d && n % d == 0) with
       | some d => d
       | none => n

/-- `RSB-05`: 6-bit integers `35` and `39` collide on bit length while having distinct
smaller prime factors (`5` and `3`). -/
theorem rsb05_bitlen_collision :
    bitLen 35 = 6 ∧ bitLen 39 = 6 ∧ smallerFactor 35 = 5 ∧ smallerFactor 39 = 3 ∧
    Collision bitLen smallerFactor 35 39 :=
  ⟨rfl, rfl, rfl, rfl, ⟨rfl, by decide⟩⟩

theorem rsb05_blocks_length_decoder :
    ¬ ∃ decode : Nat → Nat, ∀ n, decode (bitLen n) = smallerFactor n :=
  DistinctionKernel.no_decoder bitLen smallerFactor
    rsb05_bitlen_collision.2.2.2.2.1 rsb05_bitlen_collision.2.2.2.2.2

/-- Edge bit `k` in an 8-bit `2×2` torus configuration `e < 256` (matching `torus_readout.py`). -/
def torusBit (e k : Nat) : Bool := ((e >>> k) &&& 1) == 1

def torusHorizIdx (r c : Nat) : Nat := 2 * (r % 2) + c % 2
def torusVertIdx (r c : Nat) : Nat := 4 + 2 * (r % 2) + c % 2

def torusFace (e r c : Nat) : Bool :=
  xor (torusBit e (torusHorizIdx r c))
    (xor (torusBit e (torusVertIdx r (c + 1)))
      (xor (torusBit e (torusHorizIdx (r + 1) c))
           (torusBit e (torusVertIdx r c))))

def torusSyndrome (e : Nat) : Bool × Bool × Bool × Bool :=
  (torusFace e 0 0, torusFace e 0 1, torusFace e 1 0, torusFace e 1 1)

def torusZeroSyndrome (e : Nat) : Bool :=
  let s := torusSyndrome e
  !s.1 && !s.2.1 && !s.2.2.1 && !s.2.2.2

def torusLoops (e : Nat) : Bool × Bool :=
  (xor (torusBit e 0) (torusBit e 1), xor (torusBit e 4) (torusBit e 6))

def torusCoboundary (v : Nat) : Nat :=
  let b0 : Nat := if (v &&& 1) == 1 then 1 else 0
  let b1 : Nat := if (v &&& 2) == 2 then 1 else 0
  let b2 : Nat := if (v &&& 4) == 4 then 1 else 0
  let b3 : Nat := if (v &&& 8) == 8 then 1 else 0
  let edge (u w pos : Nat) : Nat := if xor (u == 1) (w == 1) then 1 <<< pos else 0
  edge b0 b1 0 ||| edge b1 b0 1 ||| edge b2 b3 2 ||| edge b3 b2 3 |||
  edge b0 b2 4 ||| edge b1 b3 5 ||| edge b2 b0 6 ||| edge b3 b1 7

/-- `RSB-06` exact enumeration matching `experiments/rsabreak/code/tests/torus_readout.py`:
`32` zero-syndrome records over `256` configurations, `8` distinct vertex coboundaries,
and `8` records in each of the `4` loop-parity classes. -/
theorem rsb06_torus_counts :
    foldPow2 (fun e => if torusZeroSyndrome e then 1 else 0) 8 0 = 32 ∧
    ((List.range 16).map torusCoboundary).eraseDups.length = 8 ∧
    foldPow2 (fun e => if torusZeroSyndrome e && (torusLoops e == (false, false)) then 1 else 0) 8 0 = 8 ∧
    foldPow2 (fun e => if torusZeroSyndrome e && (torusLoops e == (false, true)) then 1 else 0) 8 0 = 8 ∧
    foldPow2 (fun e => if torusZeroSyndrome e && (torusLoops e == (true, false)) then 1 else 0) 8 0 = 8 ∧
    foldPow2 (fun e => if torusZeroSyndrome e && (torusLoops e == (true, true)) then 1 else 0) 8 0 = 8 := by
  decide

/-- Coboundary gauge transformations preserve both torus syndromes and loop parities
for every record `e < 256` and gauge vector `v < 16`. -/
theorem rsb06_loops_coboundary_invariant :
    allPow2 (fun e =>
      allPow2 (fun v =>
        (torusLoops (e ^^^ torusCoboundary v) == torusLoops e) &&
        (torusZeroSyndrome (e ^^^ torusCoboundary v) == torusZeroSyndrome e)) 4 0) 8 0 = true := by
  decide

/-- Distinct closed torus classes (`e = 0` vs `e = 3`, i.e., `h(0,0) = h(1,0) = 1`)
have identical all-zero face syndromes while carrying distinct loop parities `(0,0)` vs `(1,0)`.
(Check indices: edges 0,2 both equal 1 gives zero face syndrome on faces 00,01,10,11 and horizontal
loop parity `1 ⊕ 0 = 1`.) -/
theorem rsb06_syndrome_collision :
    torusZeroSyndrome 0 = true ∧ torusZeroSyndrome 5 = true ∧
    Collision torusSyndrome torusLoops 0 5 :=
  ⟨rfl, rfl, ⟨rfl, by decide⟩⟩

theorem rsb06_syndrome_blocks_loop_decoder :
    ¬ ∃ decode : (Bool × Bool × Bool × Bool) → Bool × Bool,
      ∀ e, decode (torusSyndrome e) = torusLoops e :=
  DistinctionKernel.no_decoder torusSyndrome torusLoops
    rsb06_syndrome_collision.2.2.1 rsb06_syndrome_collision.2.2.2

end FiniteDescentAndTorus

/-! ## 3. Finite-stage ISP tower core (`Minimal/{Slots,Tower}.lean`, `Init`-only) -/

section IspFiniteStageCore

/-- Finite-indexed slot vector over `GI` (`K^{d+2}`, slots `0` through `Fin.last (d+1)`). -/
abbrev SlotVec (d : Nat) : Type := Fin (d + 2) → GI

/-- Finite integer sum over `Fin n`. -/
def finSum : {n : Nat} → (Fin n → Nat) → Nat
  | 0, _ => 0
  | _ + 1, f => f 0 + finSum (fun i => f i.succ)

theorem finSum_single_le : ∀ {n : Nat} (f : Fin n → Nat) (i : Fin n), f i ≤ finSum f
  | 0, _, i => Fin.elim0 i
  | n + 1, f, i => by
    refine Fin.cases ?_ ?_ i
    · exact Nat.le_add_right _ _
    · intro j
      have ih := finSum_single_le (fun k : Fin n => f k.succ) j
      exact Nat.le_trans ih (Nat.le_add_left _ _)

theorem finSum_pair_le :
    ∀ {n : Nat} (f : Fin n → Nat) {i j : Fin n}, i ≠ j → f i + f j ≤ finSum f
  | 0, _, i, _, _ => Fin.elim0 i
  | _ + 1, f, i, j, hij => by
    induction i using Fin.cases with
    | zero =>
      induction j using Fin.cases with
      | zero => exact absurd rfl hij
      | succ j' =>
        change f 0 + f j'.succ ≤ f 0 + finSum (fun k => f k.succ)
        exact Nat.add_le_add_left (finSum_single_le (fun k => f k.succ) j') _
    | succ i' =>
      induction j using Fin.cases with
      | zero =>
        change f i'.succ + f 0 ≤ f 0 + finSum (fun k => f k.succ)
        rw [Nat.add_comm (f i'.succ) (f 0)]
        exact Nat.add_le_add_left (finSum_single_le (fun k => f k.succ) i') _
      | succ j' =>
        have hne : i' ≠ j' := fun h => hij (congrArg Fin.succ h)
        have ih := finSum_pair_le (fun k => f k.succ) hne
        change f i'.succ + f j'.succ ≤ f 0 + finSum (fun k => f k.succ)
        exact Nat.le_trans ih (Nat.le_add_left _ _)

def slotNormSq {d : Nat} (v : SlotVec d) : Nat :=
  finSum (fun j => GI.normSq (v j))

/-- Unscaled two-end slot embedding `[b]_0 + [b]_{D-1}` (with `√2` cleared out into `2 * ‖·‖^2`). -/
def slotEmbed {d : Nat} (b : GI) : SlotVec d :=
  fun j => if j = 0 ∨ j = Fin.last (d + 1) then b else GI.zero

def slotVm {d : Nat} (v : SlotVec d) : GI := v 0
def slotVp {d : Nat} (v : SlotVec d) : GI := v (Fin.last (d + 1))

theorem slot_zero_ne_last (d : Nat) : (0 : Fin (d + 2)) ≠ Fin.last (d + 1) := by
  intro h
  have hv : (0 : Nat) = d + 1 := congrArg Fin.val h
  omega

theorem slot_retract_minus {d : Nat} (b : GI) : slotVm (slotEmbed (d := d) b) = b := by
  simp [slotVm, slotEmbed]

theorem slot_retract_plus {d : Nat} (b : GI) : slotVp (slotEmbed (d := d) b) = b := by
  simp [slotVp, slotEmbed]

/-- Exact cleared-denominator Eq. (3) Pythagoras bound for `SlotVec d`:
`‖V⁻ v‖^2 + ‖V⁺ v‖^2 ≤ 2 * ‖v‖^2` with cleared factor `√2`, in fact bounded by `‖v‖^2`
when unscaled `slotVm v = v_0`, `slotVp v = v_{D-1}`, so `≤ 2 * slotNormSq v` holds as well. -/
theorem slot_pyth_bound {d : Nat} (v : SlotVec d) :
    GI.normSq (slotVm v) + GI.normSq (slotVp v) ≤ slotNormSq v :=
  finSum_pair_le (fun j => GI.normSq (v j)) (slot_zero_ne_last d)

/-- Choice-free abstract finite-stage tower (`IspMinimal.Tower`, finite combinatorial core). -/
structure DiscreteIspTower where
  K : Nat → Type
  normSq : ∀ n, K n → Nat
  V : ∀ n, K n → K (n + 1)
  Vm : ∀ n, K (n + 1) → K n
  Vp : ∀ n, K (n + 1) → K n
  Vm_V : ∀ n (b : K n), Vm n (V n b) = b
  Vp_V : ∀ n (b : K n), Vp n (V n b) = b
  pyth : ∀ n (v : K (n + 1)), normSq n (Vm n v) + normSq n (Vp n v) ≤ 2 * normSq (n + 1) v

namespace DiscreteIspTower

variable (T : DiscreteIspTower)

/-- Composite upward embedding `K b → K (b + k)`. -/
def up (b : Nat) : ∀ k : Nat, T.K b → T.K (b + k)
  | 0, a => a
  | k + 1, a => T.V (b + k) (up b k a)

/-- Signed restriction map `V^±_{n+1} : K (n + 1) → K n`. -/
def W (n : Nat) : Bool → (T.K (n + 1) → T.K n)
  | true => T.Vp n
  | false => T.Vm n

theorem W_V (n : Nat) (c : Bool) (b : T.K n) : T.W n c (T.V n b) = b := by
  cases c
  · exact T.Vm_V n b
  · exact T.Vp_V n b

/-- Sign-path tail and cons helpers in Core Lean (`Init`-only replacement for Mathlib `Fin.tail`/`Fin.cons`). -/
def pathTail {k : Nat} (s : Fin (k + 1) → Bool) : Fin k → Bool := fun i => s i.succ

def pathCons {k : Nat} (c : Bool) (s : Fin k → Bool) : Fin (k + 1) → Bool :=
  Fin.cases c s

theorem pathCons_zero {k : Nat} (c : Bool) (s : Fin k → Bool) : pathCons c s 0 = c := rfl

theorem pathTail_cons {k : Nat} (c : Bool) (s : Fin k → Bool) : pathTail (pathCons c s) = s := by
  funext i
  rfl

/-- Multi-level signed path restriction `V^s : K (b + k) → K b`. -/
def Vs (b : Nat) : ∀ k : Nat, (Fin k → Bool) → (T.K (b + k) → T.K b)
  | 0, _, v => v
  | k + 1, s, v => Vs b k (pathTail s) (T.W (b + k) (s 0) v)

/-- `IspMinimal.Tower.Vs_up` in Core Lean: every base state survives arbitrarily many
tower extensions along every sign path `s : Fin k → Bool`. -/
theorem Vs_up (b k : Nat) (s : Fin k → Bool) (a : T.K b) :
    T.Vs b k s (T.up b k a) = a := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [Vs, up, W_V]
    exact ih (pathTail s)

end DiscreteIspTower

/-- Exact finite sum over sign strings `Fin k → Bool` (no `Fintype` needed). -/
def sumSigns : (k : Nat) → ((Fin k → Bool) → Nat) → Nat
  | 0, f => f Fin.elim0
  | k + 1, f =>
      sumSigns k (fun s => f (DiscreteIspTower.pathCons true s)) +
      sumSigns k (fun s => f (DiscreteIspTower.pathCons false s))

theorem sumSigns_const (k c : Nat) : sumSigns k (fun _ => c) = 2 ^ k * c := by
  induction k with
  | zero => simp [sumSigns]
  | succ k ih =>
    simp only [sumSigns, ih, Nat.pow_succ]
    calc
      2 ^ k * c + 2 ^ k * c = 2 ^ k * c * 2 := by omega
      _ = 2 ^ k * 2 * c := by rw [Nat.mul_assoc, Nat.mul_comm c 2, ← Nat.mul_assoc]

theorem sumSigns_add : ∀ (k : Nat) (f g : (Fin k → Bool) → Nat),
    sumSigns k (fun s => f s + g s) = sumSigns k f + sumSigns k g
  | 0, _, _ => rfl
  | k + 1, f, g => by
    simp only [sumSigns]
    rw [sumSigns_add k _ _, sumSigns_add k _ _]
    omega

theorem sumSigns_le : ∀ {k : Nat} {f g : (Fin k → Bool) → Nat},
    (∀ s, f s ≤ g s) → sumSigns k f ≤ sumSigns k g
  | 0, _, _, h => h Fin.elim0
  | k + 1, _, _, h =>
    Nat.add_le_add
      (sumSigns_le (k := k) fun s => h (DiscreteIspTower.pathCons true s))
      (sumSigns_le (k := k) fun s => h (DiscreteIspTower.pathCons false s))

/-- Choice-free counterpart of `IspMinimal.Tower.sum_norm_sq_Vs_le`:
`Σ_{s ∈ {±}^k} ‖V^s u‖² ≤ 2^k ‖u‖²`. -/
theorem DiscreteIspTower.sum_normSq_Vs_le (T : DiscreteIspTower) (b k : Nat)
    (u : T.K (b + k)) :
    sumSigns k (fun s => T.normSq b (T.Vs b k s u)) ≤ 2 ^ k * T.normSq (b + k) u := by
  induction k with
  | zero =>
    simp [sumSigns, DiscreteIspTower.Vs]
  | succ k ih =>
    simp only [sumSigns, DiscreteIspTower.Vs, DiscreteIspTower.pathTail_cons,
      DiscreteIspTower.pathCons_zero, DiscreteIspTower.W]
    have hp := ih (T.Vp (b + k) u)
    have hm := ih (T.Vm (b + k) u)
    have hpyth := T.pyth (b + k) u
    have hsum : 2 ^ k * T.normSq (b + k) (T.Vp (b + k) u) +
        2 ^ k * T.normSq (b + k) (T.Vm (b + k) u) ≤
        2 ^ (k + 1) * T.normSq (b + k + 1) u := by
      rw [← Nat.mul_add, Nat.add_comm (T.normSq (b + k) (T.Vp (b + k) u)) _]
      calc
        2 ^ k * (T.normSq (b + k) (T.Vm (b + k) u) + T.normSq (b + k) (T.Vp (b + k) u))
            ≤ 2 ^ k * (2 * T.normSq (b + k + 1) u) := Nat.mul_le_mul_left _ hpyth
        _ = 2 ^ (k + 1) * T.normSq (b + k + 1) u := by
            rw [← Nat.mul_assoc, Nat.pow_succ]
    exact Nat.le_trans (Nat.add_le_add hp hm) hsum

/-- Concrete choice-free binary branching tower (`K 0 = GI`, `K (n+1) = K n × K n`),
modeling the unscaled `b ↦ (b, b)` slot doubling of `IspMinimal.Tower` with exact equality
`normSq (Vm v) + normSq (Vp v) = normSq v ≤ 2 * normSq v`. -/
def concretePairSpace : Nat → Type
  | 0 => GI
  | n + 1 => concretePairSpace n × concretePairSpace n

def concretePairNormSq : ∀ n, concretePairSpace n → Nat
  | 0, z => GI.normSq z
  | n + 1, p => concretePairNormSq n p.1 + concretePairNormSq n p.2

def concretePairTower : DiscreteIspTower where
  K := concretePairSpace
  normSq := concretePairNormSq
  V := fun _ b => (b, b)
  Vm := fun _ p => p.1
  Vp := fun _ p => p.2
  Vm_V := fun _ _ => rfl
  Vp_V := fun _ _ => rfl
  pyth := fun n p => by
    change concretePairNormSq n p.1 + concretePairNormSq n p.2 ≤
      2 * (concretePairNormSq n p.1 + concretePairNormSq n p.2)
    omega

/-! ### Cleared-denominator splitting telescope & fibers averaging bound (`Tower.lean`) -/

/-- Cumulative tail splitting cost `ρ_{b,k} = Σ_{j < k} γ_{b + 1 + j}`. -/
def rhoNat (gam : Nat → Nat) (b : Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => rhoNat gam b k + gam (b + 1 + k)

private theorem pow2_pos (k : Nat) : 0 < 2 ^ k :=
  Nat.pow_pos (by decide)

private theorem two_mul_pow_sub_one_add_one (k : Nat) :
    2 * (2 ^ k - 1) + 1 = 2 ^ (k + 1) - 1 := by
  have hp : 1 ≤ 2 ^ k := pow2_pos k
  rw [Nat.pow_succ]
  omega

/-- Choice-free cleared-denominator counterpart of `IspMinimal.Tower.sum_gam_le`:
if `2^(n+3) * gam (n+1) ≤ mu m` for all `m ≤ n`, then `4 * 2^k * rhoNat gam b k ≤ mu b * (2^k - 1)`. -/
theorem isp_splitting_telescope (gam mu : Nat → Nat)
    (hgam : ∀ n m, m ≤ n → 2 ^ (n + 3) * gam (n + 1) ≤ mu m) (b k : Nat) :
    4 * 2 ^ k * rhoNat gam b k ≤ mu b * (2 ^ k - 1) := by
  induction k with
  | zero => simp [rhoNat]
  | succ k ih =>
    simp only [rhoNat]
    have h1 := hgam (b + k) b (Nat.le_add_right b k)
    have hIdx : b + k + 1 = b + 1 + k := by omega
    rw [hIdx] at h1
    have hpow : 2 ^ (k + 3) ≤ 2 ^ (b + k + 3) :=
      Nat.pow_le_pow_right (by decide) (by omega)
    have h2 : 4 * 2 ^ (k + 1) * gam (b + 1 + k) ≤ 2 ^ (b + k + 3) * gam (b + 1 + k) := by
      have h4 : (4 : Nat) = 2 ^ 2 := rfl
      have h4p : 4 * 2 ^ (k + 1) = 2 ^ (k + 3) := by
        calc
          4 * 2 ^ (k + 1) = 2 ^ 2 * 2 ^ (k + 1) := by rw [h4]
          _ = 2 ^ (k + 1) * 2 ^ 2 := Nat.mul_comm _ _
          _ = 2 ^ (k + 1 + 2) := (Nat.pow_add 2 (k + 1) 2).symm
          _ = 2 ^ (k + 3) := by rw [Nat.add_assoc]
      rw [h4p]
      exact Nat.mul_le_mul_right _ hpow
    have hterm : 4 * 2 ^ (k + 1) * gam (b + 1 + k) ≤ mu b := Nat.le_trans h2 h1
    have hprev : 4 * 2 ^ (k + 1) * rhoNat gam b k = 2 * (4 * 2 ^ k * rhoNat gam b k) := by
      rw [Nat.pow_succ]
      calc
        4 * (2 ^ k * 2) * rhoNat gam b k = (4 * 2 ^ k * 2) * rhoNat gam b k := by
          rw [Nat.mul_assoc 4 (2 ^ k) 2]
        _ = 4 * 2 ^ k * (2 * rhoNat gam b k) := Nat.mul_assoc _ _ _
        _ = 2 * (4 * 2 ^ k * rhoNat gam b k) := by rw [Nat.mul_left_comm]
    have hdist : 4 * 2 ^ (k + 1) * (rhoNat gam b k + gam (b + 1 + k)) =
        2 * (4 * 2 ^ k * rhoNat gam b k) + 4 * 2 ^ (k + 1) * gam (b + 1 + k) := by
      rw [Nat.mul_add, hprev]
    rw [hdist]
    have hih2 : 2 * (4 * 2 ^ k * rhoNat gam b k) ≤ 2 * (mu b * (2 ^ k - 1)) :=
      Nat.mul_le_mul_left 2 ih
    calc
      2 * (4 * 2 ^ k * rhoNat gam b k) + 4 * 2 ^ (k + 1) * gam (b + 1 + k)
          ≤ 2 * (mu b * (2 ^ k - 1)) + mu b := Nat.add_le_add hih2 hterm
      _ = mu b * (2 * (2 ^ k - 1) + 1) := by
          rw [Nat.mul_add, Nat.mul_one, Nat.mul_left_comm 2 (mu b) (2 ^ k - 1)]
      _ = mu b * (2 ^ (k + 1) - 1) := by rw [two_mul_pow_sub_one_add_one]

/-- Budget-telescope consequence: any splitting residual recurrence starting at `0`
and paying at most `gam (b + 1 + k)` per stage stays bounded by `rhoNat gam b k`. -/
theorem isp_splitting_cost_bound (gam err : Nat → Nat) (b : Nat)
    (h0 : err 0 = 0) (hstep : ∀ k, err (k + 1) ≤ err k + gam (b + 1 + k)) :
    ∀ k, err k ≤ rhoNat gam b k
  | 0 => by rw [h0]; exact Nat.le_refl 0
  | k + 1 =>
      Nat.le_trans (hstep k) (Nat.add_le_add_right (isp_splitting_cost_bound gam err b h0 hstep k) _)

/-- Exact signed sum over sign strings `Fin k → Bool` for cleared-denominator averaging. -/
def sumSignsInt : (k : Nat) → ((Fin k → Bool) → Int) → Int
  | 0, f => f Fin.elim0
  | k + 1, f =>
      sumSignsInt k (fun s => f (DiscreteIspTower.pathCons true s)) +
      sumSignsInt k (fun s => f (DiscreteIspTower.pathCons false s))

theorem sumSignsInt_ofNat : ∀ (k : Nat) (f : (Fin k → Bool) → Nat),
    sumSignsInt k (fun s => (f s : Int)) = (sumSigns k f : Int)
  | 0, _ => rfl
  | k + 1, f => by
    simp only [sumSignsInt, sumSigns]
    rw [sumSignsInt_ofNat k _, sumSignsInt_ofNat k _]
    omega

theorem sumSignsInt_le : ∀ {k : Nat} {f g : (Fin k → Bool) → Int},
    (∀ s, f s ≤ g s) → sumSignsInt k f ≤ sumSignsInt k g
  | 0, _, _, h => h Fin.elim0
  | k + 1, _, _, h =>
    Int.add_le_add
      (sumSignsInt_le (k := k) fun s => h (DiscreteIspTower.pathCons true s))
      (sumSignsInt_le (k := k) fun s => h (DiscreteIspTower.pathCons false s))

theorem sumSignsInt_sub : ∀ (k : Nat) (f g : (Fin k → Bool) → Int),
    sumSignsInt k (fun s => f s - g s) = sumSignsInt k f - sumSignsInt k g
  | 0, _, _ => rfl
  | k + 1, f, g => by
    simp only [sumSignsInt]
    rw [sumSignsInt_sub k _, sumSignsInt_sub k _]
    omega

theorem sumSignsInt_const (k : Nat) (c : Int) :
    sumSignsInt k (fun _ => c) = ((2 ^ k : Nat) : Int) * c := by
  induction k with
  | zero => simp [sumSignsInt]
  | succ k ih =>
    simp only [sumSignsInt, ih, Nat.pow_succ, Int.natCast_mul]
    calc
      ((2 ^ k : Nat) : Int) * c + ((2 ^ k : Nat) : Int) * c
          = ((2 ^ k : Nat) : Int) * c * 2 := by omega
      _ = ((2 ^ k : Nat) : Int) * (2 : Int) * c := by
          rw [Int.mul_assoc, Int.mul_comm c 2, ← Int.mul_assoc]
      _ = ((2 ^ k : Nat) : Int) * ↑(2 : Nat) * c := rfl

theorem sumSignsInt_mul_left : ∀ (k : Nat) (c : Int) (f : (Fin k → Bool) → Int),
    sumSignsInt k (fun s => c * f s) = c * sumSignsInt k f
  | 0, _, _ => rfl
  | k + 1, c, f => by
    simp only [sumSignsInt]
    rw [sumSignsInt_mul_left k c _, sumSignsInt_mul_left k c _, Int.mul_add]

/-- Choice-free cleared-integer counterpart of `IspMinimal.Tower.fibers` (lines 459–504):
from mean-square error bounds `64 * Σ dv ≤ 2^k * D` and `64 * Σ dw ≤ 2^k * D` together with
a lower bound `mu ≤ score s` on good strings (`16 * dv s < D` and `16 * dw s < D`), the summed
score satisfies `mu * 2^k ≤ 2 * Σ score s` (`Re⟨C v, w⟩ ≥ μ / 2`). -/
theorem isp_fibers_averaging_bound (k mu D : Nat) (hD : 0 < D)
    (dv dw score : (Fin k → Bool) → Nat)
    (hdv : 64 * sumSigns k dv ≤ 2 ^ k * D)
    (hdw : 64 * sumSigns k dw ≤ 2 ^ k * D)
    (hgood : ∀ s, 16 * dv s < D → 16 * dw s < D → mu ≤ score s) :
    mu * 2 ^ k ≤ 2 * sumSigns k score := by
  let lhs : (Fin k → Bool) → Int := fun s =>
    (mu : Int) * ((D : Int) - 16 * (dv s : Int) - 16 * (dw s : Int))
  let rhs : (Fin k → Bool) → Int := fun s =>
    (D : Int) * (score s : Int)
  have hpt : ∀ s, lhs s ≤ rhs s := by
    intro s
    dsimp only [lhs, rhs]
    by_cases h1 : 16 * dv s < D
    · by_cases h2 : 16 * dw s < D
      · have hmu : (mu : Int) ≤ (score s : Int) := Int.ofNat_le.mpr (hgood s h1 h2)
        have hgap : ((D : Int) - 16 * (dv s : Int) - 16 * (dw s : Int)) ≤ (D : Int) := by
          omega
        have hmuNonneg : (0 : Int) ≤ (mu : Int) := Int.natCast_nonneg mu
        have hDnonneg : (0 : Int) ≤ (D : Int) := Int.natCast_nonneg D
        have hstep1 : (mu : Int) * ((D : Int) - 16 * (dv s : Int) - 16 * (dw s : Int)) ≤
            (mu : Int) * (D : Int) :=
          Int.mul_le_mul_of_nonneg_left hgap hmuNonneg
        have hstep2 : (mu : Int) * (D : Int) ≤ (score s : Int) * (D : Int) :=
          Int.mul_le_mul_of_nonneg_right hmu hDnonneg
        rw [Int.mul_comm (score s : Int) (D : Int)] at hstep2
        exact Int.le_trans hstep1 hstep2
      · have hle : (D : Int) - 16 * (dv s : Int) - 16 * (dw s : Int) ≤ 0 := by omega
        have hmul_le : (mu : Int) * ((D : Int) - 16 * (dv s : Int) - 16 * (dw s : Int)) ≤
            (mu : Int) * 0 :=
          Int.mul_le_mul_of_nonneg_left hle (Int.natCast_nonneg mu)
        rw [Int.mul_zero] at hmul_le
        have hrhs : (0 : Int) ≤ (D : Int) * (score s : Int) :=
          Int.mul_nonneg (Int.natCast_nonneg D) (Int.natCast_nonneg (score s))
        exact Int.le_trans hmul_le hrhs
    · have hle : (D : Int) - 16 * (dv s : Int) - 16 * (dw s : Int) ≤ 0 := by omega
      have hmul_le : (mu : Int) * ((D : Int) - 16 * (dv s : Int) - 16 * (dw s : Int)) ≤
          (mu : Int) * 0 :=
        Int.mul_le_mul_of_nonneg_left hle (Int.natCast_nonneg mu)
      rw [Int.mul_zero] at hmul_le
      have hrhs : (0 : Int) ≤ (D : Int) * (score s : Int) :=
        Int.mul_nonneg (Int.natCast_nonneg D) (Int.natCast_nonneg (score s))
      exact Int.le_trans hmul_le hrhs
  have hsum := sumSignsInt_le hpt
  have hL : sumSignsInt k lhs =
      (mu : Int) * (((2 ^ k : Nat) : Int) * (D : Int) -
        16 * (sumSigns k dv : Int) - 16 * (sumSigns k dw : Int)) := by
    dsimp only [lhs]
    rw [sumSignsInt_mul_left k (mu : Int) _,
        sumSignsInt_sub k (fun s => (D : Int) - 16 * (dv s : Int)) (fun s => 16 * (dw s : Int)),
        sumSignsInt_sub k (fun _ => (D : Int)) (fun s => 16 * (dv s : Int)),
        sumSignsInt_const k (D : Int),
        sumSignsInt_mul_left k 16 (fun s => (dv s : Int)),
        sumSignsInt_mul_left k 16 (fun s => (dw s : Int)),
        sumSignsInt_ofNat k dv, sumSignsInt_ofNat k dw]
  have hR : sumSignsInt k rhs = (D : Int) * (sumSigns k score : Int) := by
    dsimp only [rhs]
    rw [sumSignsInt_mul_left k (D : Int) _, sumSignsInt_ofNat k score]
  rw [hL, hR] at hsum
  have hScale : 4 * ((mu : Int) * (((2 ^ k : Nat) : Int) * (D : Int) -
      16 * (sumSigns k dv : Int) - 16 * (sumSigns k dw : Int))) ≤
      4 * ((D : Int) * (sumSigns k score : Int)) :=
    Int.mul_le_mul_of_nonneg_left hsum (by decide : (0 : Int) ≤ 4)
  have hExpand : 4 * ((mu : Int) * (((2 ^ k : Nat) : Int) * (D : Int) -
      16 * (sumSigns k dv : Int) - 16 * (sumSigns k dw : Int))) =
      (mu : Int) * (4 * (((2 ^ k : Nat) : Int) * (D : Int)) -
        64 * (sumSigns k dv : Int) - 64 * (sumSigns k dw : Int)) := by
    rw [← Int.mul_assoc 4 (mu : Int), Int.mul_comm 4 (mu : Int), Int.mul_assoc (mu : Int) 4]
    apply congrArg ((mu : Int) * ·)
    rw [Int.mul_sub, Int.mul_sub, ← Int.mul_assoc 4 16 _, ← Int.mul_assoc 4 16 _]
    rfl
  have hdvI : 64 * (sumSigns k dv : Int) ≤ ((2 ^ k : Nat) : Int) * (D : Int) := by
    have := Int.ofNat_le.mpr hdv
    simpa [Int.natCast_mul] using this
  have hdwI : 64 * (sumSigns k dw : Int) ≤ ((2 ^ k : Nat) : Int) * (D : Int) := by
    have := Int.ofNat_le.mpr hdw
    simpa [Int.natCast_mul] using this
  have hGap : 2 * (((2 ^ k : Nat) : Int) * (D : Int)) ≤
      4 * (((2 ^ k : Nat) : Int) * (D : Int)) -
        64 * (sumSigns k dv : Int) - 64 * (sumSigns k dw : Int) := by
    omega
  have hLow : (mu : Int) * (2 * (((2 ^ k : Nat) : Int) * (D : Int))) ≤
      4 * ((D : Int) * (sumSigns k score : Int)) := by
    have hLow1 := Int.mul_le_mul_of_nonneg_left hGap (Int.natCast_nonneg mu)
    rw [← hExpand] at hLow1
    exact Int.le_trans hLow1 hScale
  have hNat : 2 * D * (mu * 2 ^ k) ≤ 2 * D * (2 * sumSigns k score) := by
    have hEqL : ((2 * D * (mu * 2 ^ k) : Nat) : Int) =
        (mu : Int) * (2 * (((2 ^ k : Nat) : Int) * (D : Int))) := by
      simp only [Int.natCast_mul]
      calc
        ((2 : Int) * (D : Int)) * ((mu : Int) * ((2 ^ k : Nat) : Int))
            = (2 : Int) * ((D : Int) * ((mu : Int) * ((2 ^ k : Nat) : Int))) :=
              Int.mul_assoc _ _ _
        _ = (2 : Int) * (((mu : Int) * ((2 ^ k : Nat) : Int)) * (D : Int)) := by
              rw [Int.mul_comm (D : Int) _]
        _ = (2 : Int) * ((mu : Int) * (((2 ^ k : Nat) : Int) * (D : Int))) := by
              rw [Int.mul_assoc (mu : Int)]
        _ = (mu : Int) * (2 * (((2 ^ k : Nat) : Int) * (D : Int))) := by
              rw [Int.mul_left_comm]
    have hEqR : ((2 * D * (2 * sumSigns k score) : Nat) : Int) =
        4 * ((D : Int) * (sumSigns k score : Int)) := by
      simp only [Int.natCast_mul]
      calc
        ((2 : Int) * (D : Int)) * ((2 : Int) * (sumSigns k score : Int))
            = (2 : Int) * ((D : Int) * ((2 : Int) * (sumSigns k score : Int))) :=
              Int.mul_assoc _ _ _
        _ = (2 : Int) * ((2 : Int) * ((D : Int) * (sumSigns k score : Int))) := by
              rw [Int.mul_left_comm (D : Int) 2 _]
        _ = ((2 : Int) * 2) * ((D : Int) * (sumSigns k score : Int)) := by
              rw [← Int.mul_assoc]
        _ = 4 * ((D : Int) * (sumSigns k score : Int)) := rfl
    exact Int.ofNat_le.mp (by rw [hEqL, hEqR]; exact hLow)
  exact Nat.le_of_mul_le_mul_left hNat (by omega)

end IspFiniteStageCore

end AnomalonCosmos.TheLibraryOfBabel.RsabreakTower

/-! ## 4. Exhaustive `#print axioms` ledger (verified 0 `sorryAx`, 0 `Classical.choice`) -/

#print axioms AnomalonCosmos.TheLibraryOfBabel.RsabreakTower.GI
#print axioms AnomalonCosmos.TheLibraryOfBabel.RsabreakTower.GI.zero
#print axioms AnomalonCosmos.TheLibraryOfBabel.RsabreakTower.GI.one
#print axioms AnomalonCosmos.TheLibraryOfBabel.RsabreakTower.GI.add
#print axioms AnomalonCosmos.TheLibraryOfBabel.RsabreakTower.GI.mul
#print axioms AnomalonCosmos.TheLibraryOfBabel.RsabreakTower.GI.conj
#print axioms AnomalonCosmos.TheLibraryOfBabel.RsabreakTower.GI.scale
#print axioms AnomalonCosmos.TheLibraryOfBabel.RsabreakTower.GI.normSq
#print axioms AnomalonCosmos.TheLibraryOfBabel.RsabreakTower.GI.add_assoc
#print axioms AnomalonCosmos.TheLibraryOfBabel.RsabreakTower.GI.add_comm
#print axioms AnomalonCosmos.TheLibraryOfBabel.RsabreakTower.GI.zero_add
#print axioms AnomalonCosmos.TheLibraryOfBabel.RsabreakTower.GI.add_zero
#print axioms AnomalonCosmos.TheLibraryOfBabel.RsabreakTower.GI.scale_zero
#print axioms AnomalonCosmos.TheLibraryOfBabel.RsabreakTower.GI.scale_one
#print axioms AnomalonCosmos.TheLibraryOfBabel.RsabreakTower.GI.scale_add
#print axioms AnomalonCosmos.TheLibraryOfBabel.RsabreakTower.GI.scale_mul
#print axioms AnomalonCosmos.TheLibraryOfBabel.RsabreakTower.GI.cancel_witness
#print axioms AnomalonCosmos.TheLibraryOfBabel.RsabreakTower.GI.normSq_zero
#print axioms AnomalonCosmos.TheLibraryOfBabel.RsabreakTower.iPow
#print axioms AnomalonCosmos.TheLibraryOfBabel.RsabreakTower.negIpow
#print axioms AnomalonCosmos.TheLibraryOfBabel.RsabreakTower.iPow_mod_four
#print axioms AnomalonCosmos.TheLibraryOfBabel.RsabreakTower.negIpow_add_two
#print axioms AnomalonCosmos.TheLibraryOfBabel.RsabreakTower.conj_iPow_mul_iPow
#print axioms AnomalonCosmos.TheLibraryOfBabel.RsabreakTower.sumRange
#print axioms AnomalonCosmos.TheLibraryOfBabel.RsabreakTower.sumRange_add
#print axioms AnomalonCosmos.TheLibraryOfBabel.RsabreakTower.sumRange_split
#print axioms AnomalonCosmos.TheLibraryOfBabel.RsabreakTower.sumRange_const
#print axioms AnomalonCosmos.TheLibraryOfBabel.RsabreakTower.sumRange_congr
#print axioms AnomalonCosmos.TheLibraryOfBabel.RsabreakTower.chiTerm
#print axioms AnomalonCosmos.TheLibraryOfBabel.RsabreakTower.chiOverlapNum
#print axioms AnomalonCosmos.TheLibraryOfBabel.RsabreakTower.gNum
#print axioms AnomalonCosmos.TheLibraryOfBabel.RsabreakTower.openai_279_lemma32_exact
#print axioms AnomalonCosmos.TheLibraryOfBabel.RsabreakTower.control_279_half_period_negation
#print axioms AnomalonCosmos.TheLibraryOfBabel.RsabreakTower.goodOut
#print axioms AnomalonCosmos.TheLibraryOfBabel.RsabreakTower.badOut
#print axioms AnomalonCosmos.TheLibraryOfBabel.RsabreakTower.openai_279_exact_quarter_amplification
#print axioms AnomalonCosmos.TheLibraryOfBabel.RsabreakTower.openai_279_non_quarter_residual
#print axioms AnomalonCosmos.TheLibraryOfBabel.RsabreakTower.control_279_p_third_residual
#print axioms AnomalonCosmos.TheLibraryOfBabel.RsabreakTower.openai_279_lemma51_dyadic_completion
#print axioms AnomalonCosmos.TheLibraryOfBabel.RsabreakTower.nat_zero_sum_free_no_cancel
#print axioms AnomalonCosmos.TheLibraryOfBabel.RsabreakTower.bool_or_zero_sum_free
#print axioms AnomalonCosmos.TheLibraryOfBabel.RsabreakTower.ring_lifting_nontrivial_sqrt_splits
#print axioms AnomalonCosmos.TheLibraryOfBabel.RsabreakTower.control_142_composite_and_primes
#print axioms AnomalonCosmos.TheLibraryOfBabel.RsabreakTower.openai_142_even_degree_orientation_obstruction
#print axioms AnomalonCosmos.TheLibraryOfBabel.RsabreakTower.openai_142_odd_degree_orientation_divisible
#print axioms AnomalonCosmos.TheLibraryOfBabel.RsabreakTower.c378
#print axioms AnomalonCosmos.TheLibraryOfBabel.RsabreakTower.Pu378
#print axioms AnomalonCosmos.TheLibraryOfBabel.RsabreakTower.openai_378_remark44_separation
#print axioms AnomalonCosmos.TheLibraryOfBabel.RsabreakTower.control_378_remark44_zeta
#print axioms AnomalonCosmos.TheLibraryOfBabel.RsabreakTower.h378
#print axioms AnomalonCosmos.TheLibraryOfBabel.RsabreakTower.p2_378
#print axioms AnomalonCosmos.TheLibraryOfBabel.RsabreakTower.trunc2_378
#print axioms AnomalonCosmos.TheLibraryOfBabel.RsabreakTower.openai_378_lemma51_p2_mod4
#print axioms AnomalonCosmos.TheLibraryOfBabel.RsabreakTower.openai_378_lemma52_trunc2_mod4
#print axioms AnomalonCosmos.TheLibraryOfBabel.RsabreakTower.control_378_mod8_truncation_fails
#print axioms AnomalonCosmos.TheLibraryOfBabel.RsabreakTower.control_fsp_schur_identity
#print axioms AnomalonCosmos.TheLibraryOfBabel.RsabreakTower.foldPow2
#print axioms AnomalonCosmos.TheLibraryOfBabel.RsabreakTower.allPow2
#print axioms AnomalonCosmos.TheLibraryOfBabel.RsabreakTower.isProperCycle
#print axioms AnomalonCosmos.TheLibraryOfBabel.RsabreakTower.control_fsp_9cycle_vs_8cycle
#print axioms AnomalonCosmos.TheLibraryOfBabel.RsabreakTower.namedPair
#print axioms AnomalonCosmos.TheLibraryOfBabel.RsabreakTower.erasedMixed
#print axioms AnomalonCosmos.TheLibraryOfBabel.RsabreakTower.allBoolTriples
#print axioms AnomalonCosmos.TheLibraryOfBabel.RsabreakTower.rsb01_counts
#print axioms AnomalonCosmos.TheLibraryOfBabel.RsabreakTower.rsb01_erasure_collision
#print axioms AnomalonCosmos.TheLibraryOfBabel.RsabreakTower.rsb01_blocks_decoder
#print axioms AnomalonCosmos.TheLibraryOfBabel.RsabreakTower.rsb01_one_bit_tag_recovers
#print axioms AnomalonCosmos.TheLibraryOfBabel.RsabreakTower.monoEdgeMask5
#print axioms AnomalonCosmos.TheLibraryOfBabel.RsabreakTower.isBip5Mask
#print axioms AnomalonCosmos.TheLibraryOfBabel.RsabreakTower.bipartiteCountK5
#print axioms AnomalonCosmos.TheLibraryOfBabel.RsabreakTower.rsb02_five_vertex_bipartite_census
#print axioms AnomalonCosmos.TheLibraryOfBabel.RsabreakTower.bitLen
#print axioms AnomalonCosmos.TheLibraryOfBabel.RsabreakTower.smallerFactor
#print axioms AnomalonCosmos.TheLibraryOfBabel.RsabreakTower.rsb05_bitlen_collision
#print axioms AnomalonCosmos.TheLibraryOfBabel.RsabreakTower.rsb05_blocks_length_decoder
#print axioms AnomalonCosmos.TheLibraryOfBabel.RsabreakTower.torusBit
#print axioms AnomalonCosmos.TheLibraryOfBabel.RsabreakTower.torusHorizIdx
#print axioms AnomalonCosmos.TheLibraryOfBabel.RsabreakTower.torusVertIdx
#print axioms AnomalonCosmos.TheLibraryOfBabel.RsabreakTower.torusFace
#print axioms AnomalonCosmos.TheLibraryOfBabel.RsabreakTower.torusSyndrome
#print axioms AnomalonCosmos.TheLibraryOfBabel.RsabreakTower.torusZeroSyndrome
#print axioms AnomalonCosmos.TheLibraryOfBabel.RsabreakTower.torusLoops
#print axioms AnomalonCosmos.TheLibraryOfBabel.RsabreakTower.torusCoboundary
#print axioms AnomalonCosmos.TheLibraryOfBabel.RsabreakTower.rsb06_torus_counts
#print axioms AnomalonCosmos.TheLibraryOfBabel.RsabreakTower.rsb06_loops_coboundary_invariant
#print axioms AnomalonCosmos.TheLibraryOfBabel.RsabreakTower.rsb06_syndrome_collision
#print axioms AnomalonCosmos.TheLibraryOfBabel.RsabreakTower.rsb06_syndrome_blocks_loop_decoder
#print axioms AnomalonCosmos.TheLibraryOfBabel.RsabreakTower.SlotVec
#print axioms AnomalonCosmos.TheLibraryOfBabel.RsabreakTower.finSum
#print axioms AnomalonCosmos.TheLibraryOfBabel.RsabreakTower.finSum_single_le
#print axioms AnomalonCosmos.TheLibraryOfBabel.RsabreakTower.finSum_pair_le
#print axioms AnomalonCosmos.TheLibraryOfBabel.RsabreakTower.slotNormSq
#print axioms AnomalonCosmos.TheLibraryOfBabel.RsabreakTower.slotEmbed
#print axioms AnomalonCosmos.TheLibraryOfBabel.RsabreakTower.slotVm
#print axioms AnomalonCosmos.TheLibraryOfBabel.RsabreakTower.slotVp
#print axioms AnomalonCosmos.TheLibraryOfBabel.RsabreakTower.slot_zero_ne_last
#print axioms AnomalonCosmos.TheLibraryOfBabel.RsabreakTower.slot_retract_minus
#print axioms AnomalonCosmos.TheLibraryOfBabel.RsabreakTower.slot_retract_plus
#print axioms AnomalonCosmos.TheLibraryOfBabel.RsabreakTower.slot_pyth_bound
#print axioms AnomalonCosmos.TheLibraryOfBabel.RsabreakTower.DiscreteIspTower
#print axioms AnomalonCosmos.TheLibraryOfBabel.RsabreakTower.DiscreteIspTower.up
#print axioms AnomalonCosmos.TheLibraryOfBabel.RsabreakTower.DiscreteIspTower.W
#print axioms AnomalonCosmos.TheLibraryOfBabel.RsabreakTower.DiscreteIspTower.W_V
#print axioms AnomalonCosmos.TheLibraryOfBabel.RsabreakTower.DiscreteIspTower.pathTail
#print axioms AnomalonCosmos.TheLibraryOfBabel.RsabreakTower.DiscreteIspTower.pathCons
#print axioms AnomalonCosmos.TheLibraryOfBabel.RsabreakTower.DiscreteIspTower.pathCons_zero
#print axioms AnomalonCosmos.TheLibraryOfBabel.RsabreakTower.DiscreteIspTower.pathTail_cons
#print axioms AnomalonCosmos.TheLibraryOfBabel.RsabreakTower.DiscreteIspTower.Vs
#print axioms AnomalonCosmos.TheLibraryOfBabel.RsabreakTower.DiscreteIspTower.Vs_up
#print axioms AnomalonCosmos.TheLibraryOfBabel.RsabreakTower.sumSigns
#print axioms AnomalonCosmos.TheLibraryOfBabel.RsabreakTower.sumSigns_const
#print axioms AnomalonCosmos.TheLibraryOfBabel.RsabreakTower.sumSigns_add
#print axioms AnomalonCosmos.TheLibraryOfBabel.RsabreakTower.sumSigns_le
#print axioms AnomalonCosmos.TheLibraryOfBabel.RsabreakTower.DiscreteIspTower.sum_normSq_Vs_le
#print axioms AnomalonCosmos.TheLibraryOfBabel.RsabreakTower.concretePairSpace
#print axioms AnomalonCosmos.TheLibraryOfBabel.RsabreakTower.concretePairNormSq
#print axioms AnomalonCosmos.TheLibraryOfBabel.RsabreakTower.concretePairTower
#print axioms AnomalonCosmos.TheLibraryOfBabel.RsabreakTower.rhoNat
#print axioms AnomalonCosmos.TheLibraryOfBabel.RsabreakTower.isp_splitting_telescope
#print axioms AnomalonCosmos.TheLibraryOfBabel.RsabreakTower.isp_splitting_cost_bound
#print axioms AnomalonCosmos.TheLibraryOfBabel.RsabreakTower.sumSignsInt
#print axioms AnomalonCosmos.TheLibraryOfBabel.RsabreakTower.sumSignsInt_ofNat
#print axioms AnomalonCosmos.TheLibraryOfBabel.RsabreakTower.sumSignsInt_le
#print axioms AnomalonCosmos.TheLibraryOfBabel.RsabreakTower.sumSignsInt_sub
#print axioms AnomalonCosmos.TheLibraryOfBabel.RsabreakTower.sumSignsInt_const
#print axioms AnomalonCosmos.TheLibraryOfBabel.RsabreakTower.sumSignsInt_mul_left
#print axioms AnomalonCosmos.TheLibraryOfBabel.RsabreakTower.isp_fibers_averaging_bound
