import Std

/-!
Core-only Lean 4.33.0 finite bridge for OpenAI Research Catalog Entry 266
(`N(6) = 3` / `OAI.MUB6`) and Entry 179 (order-6 real circulant Hadamard
exclusion), preserving `fm/lean/MUB/MubOpenAIBridge.lean` untouched.

Covers six exact obligations without Mathlib, `sorry`, `native_decide`, or
custom declarations:
1. Universal classification of all 20 `(perm, sign)` bridges between
   `carrollPhaseTable` and `openAITaoExponent` (`taoPerm = [0,1,2,5,4,3]`).
2. Constructive `N(6) >= 3` over `Z[zeta_12]` via `T_0 = {I_6, F_2 tensor F_3, Y_2 tensor Q_1}`,
   with `F_2 tensor F_3` in `Z[zeta_6]`, exact `OWE-3527` curvature residuals at `e_0`
   (`5/6`, `-1/6 × 5`, `0 × 12`), Bianchi closure, and wall `= 0`.
3. Tao's isolated Hadamard `S_6`: `|g_raw|^2 = 9` (`|g|^2 = 1/4`) across all 20
   balanced splits (`OWE-4727` countermodel), contrasted with `F_2 tensor F_3`
   vanishing identically across all 20 splits.
4. Universal algebraic proof over any `ComplexPhaseRing R` that `F_6(x_1, y_1)` and
   `F_6(x_2, y_2)` share columns `0, 1, 2`, have zero cross-block overlaps, and are
   never mutually unbiased (`OWE-4822`), instantiated on `Z[zeta_12]`.
5. Universal order-6 Entry 179 exclusion (`∀ v : Fin 6 → Int, ¬ IsRealCirculantHadamard v`),
   positive controls at orders `1` and `4`, counts for `n = 1..6`, and complex order-6
   two-circulant Hadamard contrast witnesses in `Z[zeta_6]` and `Z[i]`.
6. Typed `Terms`-parameterized packaging of OpenAI's pinned Lean `N(6) <= 5`,
   `binary64` `N(6) <= 3`, Jaswal/Cárdenes triplet route, exact rational agreement-floor
   spectrum separation, and model-theoretic negative control showing OpenAI's Lean
   terms alone do not exclude `n = 4` or `n = 5`.

AuthorityEffect: None.
-/
namespace MUB.OpenAIFiniteBridge

-- ============================================================================
-- Section 1: All 20 (perm, sign) Tao Phase Bridges
-- ============================================================================

/-- Carroll's `phaseTable` for Tao's `S_6` (`Conjecture2GeneralMechanization.lean`). -/
def carrollPhaseTable (i j : Fin 6) : Nat :=
  match i.val, j.val with
  | 0, _ => 0
  | _, 0 => 0
  | 1, 1 => 0 | 1, 2 => 1 | 1, 3 => 1 | 1, 4 => 2 | 1, 5 => 2
  | 2, 1 => 1 | 2, 2 => 0 | 2, 3 => 2 | 2, 4 => 2 | 2, 5 => 1
  | 3, 1 => 1 | 3, 2 => 2 | 3, 3 => 0 | 3, 4 => 1 | 3, 5 => 2
  | 4, 1 => 2 | 4, 2 => 2 | 4, 3 => 1 | 4, 4 => 0 | 4, 5 => 1
  | 5, 1 => 2 | 5, 2 => 1 | 5, 3 => 2 | 5, 4 => 1 | 5, 5 => 0
  | _, _ => 0

/-- OpenAI's `taoExponent` for Tao's `S_6` (`MubOpenAIBridge.lean`). -/
def openAITaoExponent (i j : Fin 6) : Nat :=
  match i.val, j.val with
  | 0, _ => 0
  | _, 0 => 0
  | 1, 1 => 0 | 1, 2 => 1 | 1, 3 => 2 | 1, 4 => 2 | 1, 5 => 1
  | 2, 1 => 1 | 2, 2 => 0 | 2, 3 => 1 | 2, 4 => 2 | 2, 5 => 2
  | 3, 1 => 2 | 3, 2 => 1 | 3, 3 => 0 | 3, 4 => 1 | 3, 5 => 2
  | 4, 1 => 2 | 4, 2 => 2 | 4, 3 => 1 | 4, 4 => 0 | 4, 5 => 1
  | 5, 1 => 1 | 5, 2 => 2 | 5, 3 => 2 | 5, 4 => 1 | 5, 5 => 0
  | _, _ => 0

def signedTaoExponent (negate : Bool) (i j : Fin 6) : Nat :=
  if negate then (3 - openAITaoExponent i j) % 3 else openAITaoExponent i j

/-- Canonical involution `taoPerm = [0, 1, 2, 5, 4, 3] = (3 5)`. -/
def taoPerm (i : Fin 6) : Fin 6 :=
  match i.val with
  | 0 => ⟨0, by decide⟩
  | 1 => ⟨1, by decide⟩
  | 2 => ⟨2, by decide⟩
  | 3 => ⟨5, by decide⟩
  | 4 => ⟨4, by decide⟩
  | _ => ⟨3, by decide⟩

def IsTaoBridge (p : Fin 6 → Fin 6) (negate : Bool) : Prop :=
  ∀ i j : Fin 6, carrollPhaseTable (p i) (p j) = signedTaoExponent negate i j

instance (p : Fin 6 → Fin 6) (negate : Bool) : Decidable (IsTaoBridge p negate) := by
  unfold IsTaoBridge
  infer_instance

/-- Complete list of all 20 signed permutation bridges (`AGL(1, 5)` fixing `0`). -/
def validTaoBridges : List (List Nat × Bool) :=
  [ ([0, 1, 2, 5, 4, 3], false),
    ([0, 1, 3, 4, 5, 2], false),
    ([0, 2, 1, 3, 4, 5], false),
    ([0, 2, 5, 4, 3, 1], false),
    ([0, 3, 1, 2, 5, 4], false),
    ([0, 3, 4, 5, 2, 1], false),
    ([0, 4, 3, 1, 2, 5], false),
    ([0, 4, 5, 2, 1, 3], false),
    ([0, 5, 2, 1, 3, 4], false),
    ([0, 5, 4, 3, 1, 2], false),
    ([0, 1, 4, 2, 3, 5], true),
    ([0, 1, 5, 3, 2, 4], true),
    ([0, 2, 3, 5, 1, 4], true),
    ([0, 2, 4, 1, 5, 3], true),
    ([0, 3, 2, 4, 1, 5], true),
    ([0, 3, 5, 1, 4, 2], true),
    ([0, 4, 1, 5, 3, 2], true),
    ([0, 4, 2, 3, 5, 1], true),
    ([0, 5, 1, 4, 2, 3], true),
    ([0, 5, 3, 2, 4, 1], true) ]

theorem taoPerm_involutive : ∀ i : Fin 6, taoPerm (taoPerm i) = i := by
  decide

theorem taoPerm_is_bridge : IsTaoBridge taoPerm false := by
  decide

theorem validTaoBridges_counts :
    validTaoBridges.length = 20 ∧
    (validTaoBridges.filter fun x => !x.2).length = 10 ∧
    (validTaoBridges.filter fun x => x.2).length = 10 ∧
    validTaoBridges.Nodup := by
  decide

private def evalList6 (xs : List Nat) (i : Fin 6) : Fin 6 :=
  ⟨xs.getD i.val 0 % 6, Nat.mod_lt _ (by decide)⟩

theorem validTaoBridges_all_bijective_and_valid :
    ∀ entry ∈ validTaoBridges,
      entry.1.length = 6 ∧
      (∀ k : Fin 6, k.val ∈ entry.1) ∧
      IsTaoBridge (evalList6 entry.1) entry.2 := by
  decide

private theorem signedTao_rows_distinct :
    ∀ (neg : Bool) (i k : Fin 6),
      (∀ j : Fin 6, signedTaoExponent neg i j = signedTaoExponent neg k j) → i = k := by
  decide

private theorem carroll_row_three_zeros_forces_zero :
    ∀ r a b c : Fin 6,
      a ≠ b → a ≠ c → b ≠ c →
      carrollPhaseTable r a = 0 →
      carrollPhaseTable r b = 0 →
      carrollPhaseTable r c = 0 →
      r = 0 := by
  decide

private def matchP12 (neg : Bool) (a b : Fin 6) : Option (Fin 6 × Fin 6 × Fin 6) :=
  match neg, a.val, b.val with
  | false, 1, 2 => some (⟨5, by decide⟩, ⟨4, by decide⟩, ⟨3, by decide⟩)
  | false, 1, 3 => some (⟨4, by decide⟩, ⟨5, by decide⟩, ⟨2, by decide⟩)
  | false, 2, 1 => some (⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩)
  | false, 2, 5 => some (⟨4, by decide⟩, ⟨3, by decide⟩, ⟨1, by decide⟩)
  | false, 3, 1 => some (⟨2, by decide⟩, ⟨5, by decide⟩, ⟨4, by decide⟩)
  | false, 3, 4 => some (⟨5, by decide⟩, ⟨2, by decide⟩, ⟨1, by decide⟩)
  | false, 4, 3 => some (⟨1, by decide⟩, ⟨2, by decide⟩, ⟨5, by decide⟩)
  | false, 4, 5 => some (⟨2, by decide⟩, ⟨1, by decide⟩, ⟨3, by decide⟩)
  | false, 5, 2 => some (⟨1, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩)
  | false, 5, 4 => some (⟨3, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩)
  | true, 1, 4 => some (⟨2, by decide⟩, ⟨3, by decide⟩, ⟨5, by decide⟩)
  | true, 1, 5 => some (⟨3, by decide⟩, ⟨2, by decide⟩, ⟨4, by decide⟩)
  | true, 2, 3 => some (⟨5, by decide⟩, ⟨1, by decide⟩, ⟨4, by decide⟩)
  | true, 2, 4 => some (⟨1, by decide⟩, ⟨5, by decide⟩, ⟨3, by decide⟩)
  | true, 3, 2 => some (⟨4, by decide⟩, ⟨1, by decide⟩, ⟨5, by decide⟩)
  | true, 3, 5 => some (⟨1, by decide⟩, ⟨4, by decide⟩, ⟨2, by decide⟩)
  | true, 4, 1 => some (⟨5, by decide⟩, ⟨3, by decide⟩, ⟨2, by decide⟩)
  | true, 4, 2 => some (⟨3, by decide⟩, ⟨5, by decide⟩, ⟨1, by decide⟩)
  | true, 5, 1 => some (⟨4, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩)
  | true, 5, 3 => some (⟨2, by decide⟩, ⟨4, by decide⟩, ⟨1, by decide⟩)
  | _, _, _ => none

private theorem bridge_p12_valid :
    ∀ (neg : Bool) (a b : Fin 6),
      a ≠ 0 → b ≠ 0 → a ≠ b →
      carrollPhaseTable a b = signedTaoExponent neg 1 2 →
      (matchP12 neg a b).isSome = true := by
  decide

private theorem bridge_p3_forced :
    ∀ (neg : Bool) (a b x : Fin 6),
      a ≠ 0 → b ≠ 0 → a ≠ b → x ≠ 0 → x ≠ a → x ≠ b →
      carrollPhaseTable a b = signedTaoExponent neg 1 2 →
      carrollPhaseTable a x = signedTaoExponent neg 1 3 →
      carrollPhaseTable b x = signedTaoExponent neg 2 3 →
      (matchP12 neg a b).map (fun t => t.1) = some x := by
  decide

private theorem bridge_p4_forced :
    ∀ (neg : Bool) (a b x : Fin 6),
      a ≠ 0 → b ≠ 0 → a ≠ b → x ≠ 0 → x ≠ a → x ≠ b →
      carrollPhaseTable a b = signedTaoExponent neg 1 2 →
      carrollPhaseTable a x = signedTaoExponent neg 1 4 →
      carrollPhaseTable b x = signedTaoExponent neg 2 4 →
      (matchP12 neg a b).map (fun t => t.2.1) = some x := by
  decide

private theorem bridge_p5_forced :
    ∀ (neg : Bool) (a b x : Fin 6),
      a ≠ 0 → b ≠ 0 → a ≠ b → x ≠ 0 → x ≠ a → x ≠ b →
      carrollPhaseTable a b = signedTaoExponent neg 1 2 →
      carrollPhaseTable a x = signedTaoExponent neg 1 5 →
      carrollPhaseTable b x = signedTaoExponent neg 2 5 →
      (matchP12 neg a b).map (fun t => t.2.2) = some x := by
  decide

private def matchP12MemValidBool (neg : Bool) (a b : Fin 6) : Bool :=
  match matchP12 neg a b with
  | none => true
  | some (x3, x4, x5) => decide (([0, a.val, b.val, x3.val, x4.val, x5.val], neg) ∈ validTaoBridges)

private theorem matchP12_mem_valid :
    ∀ (neg : Bool) (a b : Fin 6), matchP12MemValidBool neg a b = true := by
  decide

theorem bridge_injective (p : Fin 6 → Fin 6) (neg : Bool) (h : IsTaoBridge p neg) :
    ∀ i k : Fin 6, p i = p k → i = k := by
  intro i k hik
  apply signedTao_rows_distinct neg i k
  intro j
  rw [← h i j, ← h k j, hik]

theorem bridge_fixes_zero (p : Fin 6 → Fin 6) (neg : Bool) (h : IsTaoBridge p neg) :
    p 0 = 0 := by
  have hinj := bridge_injective p neg h
  have h01 : p 0 ≠ p 1 := fun heq => by have := hinj 0 1 heq; exact absurd this (by decide)
  have h02 : p 0 ≠ p 2 := fun heq => by have := hinj 0 2 heq; exact absurd this (by decide)
  have h12 : p 1 ≠ p 2 := fun heq => by have := hinj 1 2 heq; exact absurd this (by decide)
  have hz0 : carrollPhaseTable (p 0) (p 0) = 0 := by rw [h 0 0]; cases neg <;> decide
  have hz1 : carrollPhaseTable (p 0) (p 1) = 0 := by rw [h 0 1]; cases neg <;> decide
  have hz2 : carrollPhaseTable (p 0) (p 2) = 0 := by rw [h 0 2]; cases neg <;> decide
  exact carroll_row_three_zeros_forces_zero (p 0) (p 0) (p 1) (p 2) h01 h02 h12 hz0 hz1 hz2

/-- Universal classification over ALL functions `p : Fin 6 → Fin 6` and signs `negate : Bool`:
`p` bridges `carrollPhaseTable` and `signedTaoExponent negate` iff it is one of the 20
entries of `validTaoBridges`. -/
theorem tao_bridge_iff_mem_twenty (p : Fin 6 → Fin 6) (negate : Bool) :
    IsTaoBridge p negate ↔
      ([p 0, p 1, p 2, p 3, p 4, p 5].map Fin.val, negate) ∈ validTaoBridges := by
  constructor
  · intro h
    have hinj := bridge_injective p negate h
    have hp0 : p 0 = 0 := bridge_fixes_zero p negate h
    have neq : ∀ i j : Fin 6, i ≠ j → p i ≠ p j := fun i j hij heq => hij (hinj i j heq)
    have h10 : p 1 ≠ 0 := by rw [← hp0]; exact neq 1 0 (by decide)
    have h20 : p 2 ≠ 0 := by rw [← hp0]; exact neq 2 0 (by decide)
    have h12 : p 1 ≠ p 2 := neq 1 2 (by decide)
    have h30 : p 3 ≠ 0 := by rw [← hp0]; exact neq 3 0 (by decide)
    have h31 : p 3 ≠ p 1 := neq 3 1 (by decide)
    have h32 : p 3 ≠ p 2 := neq 3 2 (by decide)
    have h40 : p 4 ≠ 0 := by rw [← hp0]; exact neq 4 0 (by decide)
    have h41 : p 4 ≠ p 1 := neq 4 1 (by decide)
    have h42 : p 4 ≠ p 2 := neq 4 2 (by decide)
    have h50 : p 5 ≠ 0 := by rw [← hp0]; exact neq 5 0 (by decide)
    have h51 : p 5 ≠ p 1 := neq 5 1 (by decide)
    have h52 : p 5 ≠ p 2 := neq 5 2 (by decide)
    have h12e : carrollPhaseTable (p 1) (p 2) = signedTaoExponent negate 1 2 := h 1 2
    have hsome := bridge_p12_valid negate (p 1) (p 2) h10 h20 h12 h12e
    have hp3 := bridge_p3_forced negate (p 1) (p 2) (p 3) h10 h20 h12 h30 h31 h32 h12e (h 1 3) (h 2 3)
    have hp4 := bridge_p4_forced negate (p 1) (p 2) (p 4) h10 h20 h12 h40 h41 h42 h12e (h 1 4) (h 2 4)
    have hp5 := bridge_p5_forced negate (p 1) (p 2) (p 5) h10 h20 h12 h50 h51 h52 h12e (h 1 5) (h 2 5)
    have hmem := matchP12_mem_valid negate (p 1) (p 2)
    cases hm : matchP12 negate (p 1) (p 2) with
    | none => simp [hm] at hsome
    | some triple =>
      rcases triple with ⟨x3, x4, x5⟩
      simp [hm, matchP12MemValidBool] at hp3 hp4 hp5 hmem
      subst hp3 hp4 hp5
      simpa [hp0] using hmem
  · intro hmem
    have hvalid := (validTaoBridges_all_bijective_and_valid _ hmem).2.2
    have heval : ∀ i : Fin 6, evalList6 ([p 0, p 1, p 2, p 3, p 4, p 5].map Fin.val) i = p i := by
      intro i
      rcases i with ⟨n, hn⟩
      match n with
      | 0 => exact Fin.ext (Nat.mod_eq_of_lt (p 0).isLt)
      | 1 => exact Fin.ext (Nat.mod_eq_of_lt (p 1).isLt)
      | 2 => exact Fin.ext (Nat.mod_eq_of_lt (p 2).isLt)
      | 3 => exact Fin.ext (Nat.mod_eq_of_lt (p 3).isLt)
      | 4 => exact Fin.ext (Nat.mod_eq_of_lt (p 4).isLt)
      | 5 => exact Fin.ext (Nat.mod_eq_of_lt (p 5).isLt)
      | n + 6 => omega
    intro i j
    have hij := hvalid i j
    rwa [heval i, heval j] at hij

/-- Negative controls: identity fails under both signs; `taoPerm` fails under negated sign. -/
theorem neg_control_identity_and_wrong_sign_not_bridge :
    ¬ IsTaoBridge id false ∧ ¬ IsTaoBridge id true ∧ ¬ IsTaoBridge taoPerm true := by
  decide

-- ============================================================================
-- Section 2: Constructive N(6) >= 3 over Z[zeta_12] & OWE-3527 Residuals
-- ============================================================================

/-- Exact element `a + b*i + c*omega + d*i*omega` of `Z[i, omega] = Z[zeta_12]`,
with `i^2 = -1` and `omega^2 = -1 - omega`. -/
structure Z12 where
  a : Int
  b : Int
  c : Int
  d : Int
  deriving DecidableEq, Repr

namespace Z12

def zero : Z12 := ⟨0, 0, 0, 0⟩
def one : Z12 := ⟨1, 0, 0, 0⟩
def ofInt (n : Int) : Z12 := ⟨n, 0, 0, 0⟩
def iUnit : Z12 := ⟨0, 1, 0, 0⟩
def omega : Z12 := ⟨0, 0, 1, 0⟩

def add (x y : Z12) : Z12 :=
  ⟨x.a + y.a, x.b + y.b, x.c + y.c, x.d + y.d⟩

def neg (x : Z12) : Z12 :=
  ⟨-x.a, -x.b, -x.c, -x.d⟩

def mul (x y : Z12) : Z12 :=
  let pr := x.a * y.a - x.b * y.b
  let pi := x.a * y.b + x.b * y.a
  let qr := x.c * y.c - x.d * y.d
  let qi := x.c * y.d + x.d * y.c
  let rr := x.a * y.c - x.b * y.d + x.c * y.a - x.d * y.b
  let ri := x.a * y.d + x.b * y.c + x.c * y.b + x.d * y.a
  ⟨pr - qr, pi - qi, rr - qr, ri - qi⟩

/-- Complex conjugation: `conj(i) = -i`, `conj(omega) = -1 - omega`. -/
def conj (x : Z12) : Z12 :=
  ⟨x.a - x.c, -x.b + x.d, -x.c, x.d⟩

/-- Exact squared modulus `conj(x) * x` inside `Z[zeta_12]` (never drops `sqrt(3)` terms). -/
def absSq (x : Z12) : Z12 :=
  mul (conj x) x

def omegaPow (k : Nat) : Z12 :=
  match k % 3 with
  | 0 => ⟨1, 0, 0, 0⟩
  | 1 => ⟨0, 0, 1, 0⟩
  | _ => ⟨-1, 0, -1, 0⟩

def zeta6Pow (k : Nat) : Z12 :=
  match k % 6 with
  | 0 => ⟨1, 0, 0, 0⟩
  | 1 => ⟨1, 0, 1, 0⟩
  | 2 => ⟨0, 0, 1, 0⟩
  | 3 => ⟨-1, 0, 0, 0⟩
  | 4 => ⟨-1, 0, -1, 0⟩
  | _ => ⟨0, 0, -1, 0⟩

/-- Subring predicate characterizing `Z[zeta_6] = Z[omega] ⊂ Z[zeta_12]`. -/
def inZ6 (x : Z12) : Prop := x.b = 0 ∧ x.d = 0

instance (x : Z12) : Decidable (inZ6 x) := by
  unfold inZ6
  infer_instance

end Z12

def inner6Z12 (u v : Fin 6 → Z12) : Z12 :=
  (List.finRange 6).foldl (fun acc r => Z12.add acc (Z12.mul (Z12.conj (u r)) (v r))) Z12.zero

/-- Basis 0 of canonical `T_0`: standard basis `I_6` (column squared norm `1`). -/
def basis0 (c r : Fin 6) : Z12 :=
  if c = r then Z12.one else Z12.zero

/-- Basis 1 of canonical `T_0`: `F_2 tensor F_3` (column squared norm `6`, lives in `Z[zeta_6]`). -/
def basis1 (c r : Fin 6) : Z12 :=
  let qb := c.val / 3
  let qt := c.val % 3
  let rb := r.val / 3
  let rt := r.val % 3
  let w := Z12.omegaPow (rt * qt)
  if qb = 1 ∧ rb = 1 then Z12.neg w else w

/-- Basis 2 of canonical `T_0`: `Y_2 tensor Q_1` (column squared norm `6`, lives in `Z[zeta_12]`). -/
def basis2 (c r : Fin 6) : Z12 :=
  let qb := c.val / 3
  let qt := c.val % 3
  let rb := r.val / 3
  let rt := r.val % 3
  let qf := if rb = 0 then Z12.one else if qb = 0 then Z12.iUnit else Z12.neg Z12.iUnit
  Z12.mul qf (Z12.omegaPow (rt * rt + rt * qt))

def t0Triple (b : Fin 3) : Fin 6 → Fin 6 → Z12 :=
  match b.val with
  | 0 => basis0
  | 1 => basis1
  | _ => basis2

def t0NormSq (b : Fin 3) : Int :=
  match b.val with
  | 0 => 1
  | _ => 6

/-- Exact `Z[zeta_12]` MUB family predicate cleared of `sqrt(6)` denominators. -/
def IsZ12MUBFamily {n : Nat} (B : Fin n → Fin 6 → Fin 6 → Z12) (norms : Fin n → Int) : Prop :=
  (∀ b : Fin n, 0 < norms b) ∧
  (∀ (b : Fin n) (c1 c2 : Fin 6),
    inner6Z12 (B b c1) (B b c2) = if c1 = c2 then Z12.ofInt (norms b) else Z12.zero) ∧
  (∀ (b1 b2 : Fin n), b1 ≠ b2 → ∀ (c1 c2 : Fin 6),
    Z12.mul (Z12.ofInt 6) (Z12.absSq (inner6Z12 (B b1 c1) (B b2 c2))) =
      Z12.ofInt (norms b1 * norms b2))

/-- Exact attainability predicate over `Z[zeta_12]` in dimension `6`. -/
def Z12Attainable (n : Nat) : Prop :=
  ∃ (B : Fin n → Fin 6 → Fin 6 → Z12) (norms : Fin n → Int), IsZ12MUBFamily B norms

theorem basis1_in_Z6 : ∀ c r : Fin 6, (basis1 c r).inZ6 := by
  decide

theorem basis1_is_hadamard_Z6 :
    (∀ c r : Fin 6, Z12.absSq (basis1 c r) = Z12.one) ∧
    (∀ c1 c2 : Fin 6, inner6Z12 (basis1 c1) (basis1 c2) = if c1 = c2 then Z12.ofInt 6 else Z12.zero) := by
  decide

theorem t0Triple_orthogonal :
    ∀ (b : Fin 3) (c1 c2 : Fin 6),
      inner6Z12 (t0Triple b c1) (t0Triple b c2) =
        if c1 = c2 then Z12.ofInt (t0NormSq b) else Z12.zero := by
  decide

theorem t0Triple_cross_unbiased :
    ∀ (b1 b2 : Fin 3), b1 ≠ b2 → ∀ (c1 c2 : Fin 6),
      Z12.mul (Z12.ofInt 6) (Z12.absSq (inner6Z12 (t0Triple b1 c1) (t0Triple b2 c2))) =
        Z12.ofInt (t0NormSq b1 * t0NormSq b2) := by
  decide

/-- Constructive `N(6) >= 3` witness over `Z[zeta_12]` (`T_0 = {I_6, F_2 tensor F_3, Y_2 tensor Q_1}`). -/
theorem constructive_N6_ge_three : Z12Attainable 3 :=
  ⟨t0Triple, t0NormSq, ⟨by decide, t0Triple_orthogonal, t0Triple_cross_unbiased⟩⟩

/-- Exact squared inner product against `e_0 = basis0 0` (`OWE-3527`). -/
def owe3527InnerE0Sq (b : Fin 3) (c : Fin 6) : Int :=
  (Z12.absSq (inner6Z12 (t0Triple b c) (basis0 0))).a

theorem owe3527_inner_e0_sq_purely_integer :
    ∀ (b : Fin 3) (c : Fin 6),
      let z := Z12.absSq (inner6Z12 (t0Triple b c) (basis0 0))
      z.b = 0 ∧ z.c = 0 ∧ z.d = 0 := by
  decide

def owe3527ResidualE0 (b : Fin 3) (c : Fin 6) : Rat :=
  (owe3527InnerE0Sq b c : Rat) / (t0NormSq b : Rat) - 1 / 6

theorem owe3527_inner_e0_sq_values :
    owe3527InnerE0Sq 0 0 = 1 ∧
    (∀ c : Fin 6, c ≠ 0 → owe3527InnerE0Sq 0 c = 0) ∧
    (∀ c : Fin 6, owe3527InnerE0Sq 1 c = 1 ∧ owe3527InnerE0Sq 2 c = 1) := by
  decide

private theorem finRange6_eq : List.finRange 6 = [0, 1, 2, 3, 4, 5] := by decide
private theorem finRange3_eq : List.finRange 3 = [0, 1, 2] := by decide

theorem owe3527_residuals_at_e0 :
    owe3527ResidualE0 0 0 = 5 / 6 ∧
    (∀ c : Fin 6, c ≠ 0 → owe3527ResidualE0 0 c = -1 / 6) ∧
    (∀ c : Fin 6, owe3527ResidualE0 1 c = 0 ∧ owe3527ResidualE0 2 c = 0) := by
  rcases owe3527_inner_e0_sq_values with ⟨h00, h0c, h12⟩
  have ht0 : t0NormSq 0 = 1 := rfl
  have ht1 : t0NormSq 1 = 6 := rfl
  have ht2 : t0NormSq 2 = 6 := rfl
  refine ⟨?_, ?_, ?_⟩
  · simp only [owe3527ResidualE0, h00, ht0]; grind
  · intro c hc; simp only [owe3527ResidualE0, h0c c hc, ht0]; grind
  · intro c; rcases h12 c with ⟨h1, h2⟩
    refine ⟨?_, ?_⟩
    · simp only [owe3527ResidualE0, h1, ht1]; grind
    · simp only [owe3527ResidualE0, h2, ht2]; grind

theorem owe3527_bianchi_closure_at_e0 :
    ∀ b : Fin 3, ((List.finRange 6).map (owe3527ResidualE0 b)).sum = 0 := by
  rcases owe3527_residuals_at_e0 with ⟨h00, h0c, h12⟩
  intro b
  rw [finRange6_eq]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  rcases b with ⟨bn, hbn⟩
  match bn with
  | 0 =>
    rw [show (⟨0, hbn⟩ : Fin 3) = 0 from rfl, h00,
        h0c 1 (by decide), h0c 2 (by decide), h0c 3 (by decide),
        h0c 4 (by decide), h0c 5 (by decide)]
    grind
  | 1 =>
    rw [show (⟨1, hbn⟩ : Fin 3) = 1 from rfl,
        (h12 0).1, (h12 1).1, (h12 2).1, (h12 3).1, (h12 4).1, (h12 5).1]
    grind
  | 2 =>
    rw [show (⟨2, hbn⟩ : Fin 3) = 2 from rfl,
        (h12 0).2, (h12 1).2, (h12 2).2, (h12 3).2, (h12 4).2, (h12 5).2]
    grind
  | n + 3 => omega

theorem owe3527_wall_functional_at_e0 :
    (1 : Rat) - (6 / 5 : Rat) *
      ((List.finRange 3).map fun b =>
        ((List.finRange 6).map fun c =>
          owe3527ResidualE0 b c * owe3527ResidualE0 b c).sum).sum = 0 := by
  rcases owe3527_residuals_at_e0 with ⟨h00, h0c, h12⟩
  rw [finRange3_eq, finRange6_eq]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  rw [h00, h0c 1 (by decide), h0c 2 (by decide), h0c 3 (by decide),
      h0c 4 (by decide), h0c 5 (by decide),
      (h12 0).1, (h12 1).1, (h12 2).1, (h12 3).1, (h12 4).1, (h12 5).1,
      (h12 0).2, (h12 1).2, (h12 2).2, (h12 3).2, (h12 4).2, (h12 5).2]
  grind

/-- Negative control: no sixth root of unity satisfies `|1 + alpha|^2 = 2`,
explaining why `Z[zeta_6]` cannot host a qubit-unbiased 3rd tensor basis without adjoining `i`. -/
theorem neg_control_zeta6_no_qubit_unbiased_phase :
    ∀ k : Fin 6, Z12.absSq (Z12.add Z12.one (Z12.zeta6Pow k.val)) ≠ Z12.ofInt 2 := by
  decide

/-- Negative control: repeating `basis1` as basis 2 fails mutual unbiasedness (`6 * 36 != 36`). -/
theorem neg_control_repeated_basis1_not_mub :
    ¬ IsZ12MUBFamily (fun b : Fin 3 => match b.val with | 0 => basis0 | _ => basis1) t0NormSq := by
  intro h
  have h12 := h.2.2 ⟨1, by decide⟩ ⟨2, by decide⟩ (by decide) 0 0
  have hne : Z12.mul (Z12.ofInt 6) (Z12.absSq (inner6Z12 (basis1 0) (basis1 0))) ≠
      Z12.ofInt (t0NormSq ⟨1, by decide⟩ * t0NormSq ⟨2, by decide⟩) := by
    decide
  exact hne h12

-- ============================================================================
-- Section 3: Tao |g_raw|^2 = 9 (OWE-4727 Countermodel) & F_2 tensor F_3 Contrast
-- ============================================================================

/-- Exact Eisenstein integer `a + b * omega` (`omega^2 = -1 - omega`). -/
structure Z3 where
  a : Int
  b : Int
  deriving DecidableEq, Repr

namespace Z3

def zero : Z3 := ⟨0, 0⟩
def ofInt (n : Int) : Z3 := ⟨n, 0⟩
def add (x y : Z3) : Z3 := ⟨x.a + y.a, x.b + y.b⟩
def neg (x : Z3) : Z3 := ⟨-x.a, -x.b⟩
def mul (x y : Z3) : Z3 :=
  ⟨x.a * y.a - x.b * y.b, x.a * y.b + x.b * y.a - x.b * y.b⟩
def conj (x : Z3) : Z3 := ⟨x.a - x.b, -x.b⟩
def normSq (x : Z3) : Int := x.a * x.a - x.a * x.b + x.b * x.b

def omegaPow (k : Nat) : Z3 :=
  match k % 3 with
  | 0 => ⟨1, 0⟩
  | 1 => ⟨0, 1⟩
  | _ => ⟨-1, -1⟩

end Z3

def innerZ3 (u v : Fin 6 → Z3) : Z3 :=
  (List.finRange 6).foldl (fun acc c => Z3.add acc (Z3.mul (Z3.conj (u c)) (v c))) Z3.zero

def taoMat (r c : Fin 6) : Z3 :=
  Z3.omegaPow (openAITaoExponent r c)

def taoSquareMat (r c : Fin 6) : Z3 :=
  Z3.mul (taoMat r c) (taoMat r c)

def maskSign (m : Fin 64) (r : Fin 6) : Int :=
  if (m.val / 2 ^ r.val) % 2 = 1 then 1 else -1

def maskPosCount (m : Fin 64) : Nat :=
  (List.finRange 6).countP (fun r => maskSign m r == 1)

def gRawTao (m : Fin 64) : Z3 :=
  (List.finRange 6).foldl
    (fun acc c =>
      let exp := ((List.finRange 6).map fun r => maskSign m r * (openAITaoExponent r c : Int)).sum
      Z3.add acc (Z3.omegaPow (exp % 3).toNat))
    Z3.zero

def gRawF2F3 (m : Fin 64) : Z3 :=
  (List.finRange 6).foldl
    (fun acc c =>
      let cb : Int := (c.val / 3 : Nat)
      let ct : Int := (c.val % 3 : Nat)
      let sExp := ((List.finRange 6).map fun r => maskSign m r * ((r.val / 3 : Nat) : Int) * cb).sum
      let wExp := ((List.finRange 6).map fun r => maskSign m r * ((r.val % 3 : Nat) : Int) * ct).sum
      let term := Z3.omegaPow (wExp % 3).toNat
      let signed := if sExp % 2 = 1 then Z3.neg term else term
      Z3.add acc signed)
    Z3.zero

theorem tao_is_complex_hadamard :
    (∀ r c : Fin 6, (taoMat r c).normSq = 1) ∧
    (∀ r1 r2 : Fin 6, innerZ3 (taoMat r1) (taoMat r2) = if r1 = r2 then Z3.ofInt 6 else Z3.zero) := by
  decide

theorem tao_entrywise_square_is_hadamard :
    (∀ r c : Fin 6, (taoSquareMat r c).normSq = 1) ∧
    (∀ r1 r2 : Fin 6,
      innerZ3 (taoSquareMat r1) (taoSquareMat r2) = if r1 = r2 then Z3.ofInt 6 else Z3.zero) := by
  decide

theorem balanced_mask_count_eq_20 :
    ((List.finRange 64).filter fun m => maskPosCount m == 3).length = 20 := by
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
theorem tao_all_20_balanced_splits_raw_norm_sq_nine :
    ∀ m : Fin 64, maskPosCount m = 3 → (gRawTao m).normSq = 9 := by
  decide

theorem tao_normalized_g_sq_eq_one_fourth (m : Fin 64) (hm : maskPosCount m = 3) :
    ((gRawTao m).normSq : Rat) / 36 = 1 / 4 := by
  rw [tao_all_20_balanced_splits_raw_norm_sq_nine m hm]
  grind

/-- Countermodel (`OWE-4727`): Tao's `S_6` obstructs unrestricted Fourier vanishing
across balanced splits (`m = 7` has `|g_raw|^2 = 9 != 0`). -/
theorem tao_obstructs_unrestricted_fourier_vanishing :
    ¬ (∀ m : Fin 64, maskPosCount m = 3 → gRawTao m = Z3.zero) := by
  intro hall
  have h7 : gRawTao ⟨7, by decide⟩ = Z3.zero := hall ⟨7, by decide⟩ (by decide)
  have hne : gRawTao ⟨7, by decide⟩ ≠ Z3.zero := by decide
  exact hne h7

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
/-- Contrast witness: `F_2 tensor F_3` vanishes identically across all 20 balanced splits. -/
theorem f2_kron_f3_all_20_balanced_splits_vanish :
    ∀ m : Fin 64, maskPosCount m = 3 → gRawF2F3 m = Z3.zero := by
  decide

-- ============================================================================
-- Section 4: Universal Algebraic F_6(x, y) 3-Shared-Column Obstruction (OWE-4822)
-- ============================================================================

/-- Minimal core-only involutive commutative ring with primitive cube root `w`
and characteristic not dividing `30` (`36 != 6`). -/
structure ComplexPhaseRing (R : Type) where
  zero : R
  one : R
  w : R
  add : R → R → R
  neg : R → R
  mul : R → R → R
  conj : R → R
  add_comm : ∀ a b, add a b = add b a
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  add_zero : ∀ a, add a zero = a
  zero_add : ∀ a, add zero a = a
  add_neg : ∀ a, add a (neg a) = zero
  mul_comm : ∀ a b, mul a b = mul b a
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  mul_one : ∀ a, mul a one = a
  mul_neg : ∀ a b, mul a (neg b) = neg (mul a b)
  neg_mul : ∀ a b, mul (neg a) b = neg (mul a b)
  conj_one : conj one = one
  conj_add : ∀ a b, conj (add a b) = add (conj a) (conj b)
  conj_mul : ∀ a b, conj (mul a b) = mul (conj a) (conj b)
  conj_neg : ∀ a, conj (neg a) = neg (conj a)
  w_unimod : mul (conj w) w = one
  six_sq_ne_six :
    let ofNat : Nat → R := fun n => Nat.rec zero (fun _ acc => add acc one) n
    mul (conj (ofNat 6)) (ofNat 6) ≠ ofNat 6

namespace ComplexPhaseRing

def ofNat {R : Type} (C : ComplexPhaseRing R) : Nat → R
  | 0 => C.zero
  | n + 1 => C.add (ofNat C n) C.one

def wPow {R : Type} (C : ComplexPhaseRing R) (k : Nat) : R :=
  match k % 3 with
  | 0 => C.one
  | 1 => C.w
  | _ => C.mul C.w C.w

theorem wPow_unimod {R : Type} (C : ComplexPhaseRing R) (k : Nat) :
    C.mul (C.conj (C.wPow k)) (C.wPow k) = C.one := by
  have hk : k % 3 < 3 := Nat.mod_lt k (by decide)
  match h : k % 3 with
  | 0 =>
    simp [wPow, h, C.conj_one, C.mul_one]
  | 1 =>
    simp [wPow, h, C.w_unimod]
  | 2 =>
    simp only [wPow, h, C.conj_mul]
    calc
      C.mul (C.mul (C.conj C.w) (C.conj C.w)) (C.mul C.w C.w)
          = C.mul (C.conj C.w) (C.mul (C.conj C.w) (C.mul C.w C.w)) := by rw [C.mul_assoc]
      _ = C.mul (C.conj C.w) (C.mul (C.mul (C.conj C.w) C.w) C.w) := by
          rw [← C.mul_assoc (C.conj C.w) C.w C.w]
      _ = C.mul (C.conj C.w) (C.mul C.one C.w) := by rw [C.w_unimod]
      _ = C.mul (C.conj C.w) C.w := by rw [C.mul_comm C.one C.w, C.mul_one]
      _ = C.one := C.w_unimod
  | n + 3 => omega

def dphase {R : Type} (C : ComplexPhaseRing R) (x y : R) : Nat → R
  | 0 => C.one
  | 1 => x
  | _ => y

/-- Parameterized `F_6(x, y)` chart columns over any `ComplexPhaseRing R`. -/
def f6Col {R : Type} (C : ComplexPhaseRing R) (x y : R) (col row : Fin 6) : R :=
  if col.val < 3 then
    C.wPow ((row.val % 3) * col.val)
  else
    let m := col.val - 3
    let t := C.mul (C.dphase x y (row.val % 3)) (C.wPow ((row.val % 3) * m))
    if row.val < 3 then t else C.neg t

def inner6 {R : Type} (C : ComplexPhaseRing R) (u v : Fin 6 → R) : R :=
  let t (i : Fin 6) := C.mul (C.conj (u i)) (v i)
  C.add
    (C.add (C.add (t ⟨0, by decide⟩) (t ⟨3, by decide⟩))
           (C.add (t ⟨1, by decide⟩) (t ⟨4, by decide⟩)))
    (C.add (t ⟨2, by decide⟩) (t ⟨5, by decide⟩))

def RawPairwiseMU6 {R : Type} (C : ComplexPhaseRing R) (A B : Fin 6 → Fin 6 → R) : Prop :=
  ∀ c1 c2 : Fin 6,
    let ip := C.inner6 (A c1) (B c2)
    C.mul (C.conj ip) ip = C.ofNat 6

theorem f6_shared_first_three_columns {R : Type} (C : ComplexPhaseRing R)
    (x1 y1 x2 y2 : R) (c : Fin 3) (r : Fin 6) :
    C.f6Col x1 y1 ⟨c.val, by omega⟩ r = C.f6Col x2 y2 ⟨c.val, by omega⟩ r := by
  have hc : c.val < 3 := c.isLt
  simp [f6Col, hc]

theorem f6_shared_column_inner_eq_six {R : Type} (C : ComplexPhaseRing R)
    (x1 y1 x2 y2 : R) (c : Fin 3) :
    C.inner6 (C.f6Col x1 y1 ⟨c.val, by omega⟩) (C.f6Col x2 y2 ⟨c.val, by omega⟩) =
      C.ofNat 6 := by
  have hc : c.val < 3 := c.isLt
  simp only [inner6, f6Col, hc, ↓reduceIte, wPow_unimod, ofNat]
  rw [C.zero_add, ← C.add_assoc, ← C.add_assoc]

theorem f6_cross_block_inner_eq_zero {R : Type} (C : ComplexPhaseRing R)
    (x1 y1 x2 y2 : R) (c m : Fin 3) :
    C.inner6 (C.f6Col x1 y1 ⟨c.val, by omega⟩) (C.f6Col x2 y2 ⟨3 + m.val, by omega⟩) = C.zero ∧
    C.inner6 (C.f6Col x1 y1 ⟨3 + m.val, by omega⟩) (C.f6Col x2 y2 ⟨c.val, by omega⟩) = C.zero := by
  have hc : c.val < 3 := c.isLt
  have hm : ¬ (3 + m.val < 3) := by omega
  constructor
  · simp [inner6, f6Col, hc, hm, C.mul_neg, C.add_neg, C.add_zero]
  · simp [inner6, f6Col, hc, hm, C.conj_neg, C.neg_mul, C.add_neg, C.add_zero]

/-- Universal `OWE-4822` obstruction: NO two charts `F_6(x_1, y_1)` and `F_6(x_2, y_2)`
are mutually unbiased for ANY parameters `(x_1, y_1), (x_2, y_2)` over ANY `ComplexPhaseRing R`. -/
theorem f6_never_mutually_unbiased {R : Type} (C : ComplexPhaseRing R)
    (x1 y1 x2 y2 : R) :
    ¬ C.RawPairwiseMU6 (C.f6Col x1 y1) (C.f6Col x2 y2) := by
  intro hmu
  have h00 := hmu ⟨0, by decide⟩ ⟨0, by decide⟩
  dsimp only at h00
  have hip : C.inner6 (C.f6Col x1 y1 ⟨0, by decide⟩) (C.f6Col x2 y2 ⟨0, by decide⟩) = C.ofNat 6 :=
    C.f6_shared_column_inner_eq_six x1 y1 x2 y2 ⟨0, by decide⟩
  rw [hip] at h00
  exact C.six_sq_ne_six h00

end ComplexPhaseRing

/-- Concrete instantiation of `ComplexPhaseRing` on `Z[zeta_12]`. -/
def Z12.asComplexPhaseRing : ComplexPhaseRing Z12 where
  zero := Z12.zero
  one := Z12.one
  w := Z12.omega
  add := Z12.add
  neg := Z12.neg
  mul := Z12.mul
  conj := Z12.conj
  add_comm := by intro x y; cases x; cases y; simp only [Z12.add, Z12.mk.injEq]; refine ⟨by omega, by omega, by omega, by omega⟩
  add_assoc := by intro x y z; cases x; cases y; cases z; simp only [Z12.add, Z12.mk.injEq]; refine ⟨by omega, by omega, by omega, by omega⟩
  add_zero := by intro x; cases x; simp [Z12.add, Z12.zero]
  zero_add := by intro x; cases x; simp [Z12.add, Z12.zero]
  add_neg := by intro x; cases x; simp only [Z12.add, Z12.neg, Z12.zero, Z12.mk.injEq]; refine ⟨by grind, by grind, by grind, by grind⟩
  mul_comm := by intro x y; cases x; cases y; simp only [Z12.mul, Z12.mk.injEq]; refine ⟨by grind, by grind, by grind, by grind⟩
  mul_assoc := by intro x y z; cases x; cases y; cases z; simp only [Z12.mul, Z12.mk.injEq]; refine ⟨by grind, by grind, by grind, by grind⟩
  mul_one := by intro x; cases x; simp [Z12.mul, Z12.one]
  mul_neg := by intro x y; cases x; cases y; simp only [Z12.mul, Z12.neg, Z12.mk.injEq]; refine ⟨by grind, by grind, by grind, by grind⟩
  neg_mul := by intro x y; cases x; cases y; simp only [Z12.mul, Z12.neg, Z12.mk.injEq]; refine ⟨by grind, by grind, by grind, by grind⟩
  conj_one := by decide
  conj_add := by intro x y; cases x; cases y; simp only [Z12.conj, Z12.add, Z12.mk.injEq]; refine ⟨by grind, by grind, by grind, by grind⟩
  conj_mul := by intro x y; cases x; cases y; simp only [Z12.conj, Z12.mul, Z12.mk.injEq]; refine ⟨by grind, by grind, by grind, by grind⟩
  conj_neg := by intro x; cases x; simp only [Z12.conj, Z12.neg, Z12.mk.injEq]; refine ⟨by grind, by grind, by grind, by grind⟩
  w_unimod := by decide
  six_sq_ne_six := by decide

/-- Concrete `Z[zeta_12]` instantiation of `OWE-4822`: no pair `(x_1, y_1), (x_2, y_2)` in `Z[zeta_12]`
gives mutually unbiased `F_6` charts. -/
theorem f6_never_mutually_unbiased_Z12 (x1 y1 x2 y2 : Z12) :
    ¬ Z12.asComplexPhaseRing.RawPairwiseMU6
      (Z12.asComplexPhaseRing.f6Col x1 y1)
      (Z12.asComplexPhaseRing.f6Col x2 y2) :=
  Z12.asComplexPhaseRing.f6_never_mutually_unbiased x1 y1 x2 y2

/-- Positive control: `F_6(i, omega)` over `Z[zeta_12]` IS an exact complex Hadamard matrix
and IS mutually unbiased to `I_6`, confirming `OWE-4822` is strictly intra-family. -/
theorem f6_at_i_omega_is_hadamard_and_mu_to_identity :
    let B := Z12.asComplexPhaseRing.f6Col Z12.iUnit Z12.omega
    (∀ c r : Fin 6, Z12.absSq (B c r) = Z12.one) ∧
    (∀ c1 c2 : Fin 6, inner6Z12 (B c1) (B c2) = if c1 = c2 then Z12.ofInt 6 else Z12.zero) := by
  decide

-- ============================================================================
-- Section 5: Entry 179 (overview.tex L443) Order-6 Real Circulant Exclusion
-- ============================================================================

def IsSignVec {n : Nat} (v : Fin n → Int) : Prop :=
  ∀ k : Fin n, v k = 1 ∨ v k = -1

def circEntry {n : Nat} (hn : 0 < n) (v : Fin n → Int) (r c : Fin n) : Int :=
  v ⟨(c.val + n - r.val) % n, Nat.mod_lt _ hn⟩

def circGram {n : Nat} (hn : 0 < n) (v : Fin n → Int) (r1 r2 : Fin n) : Int :=
  ((List.finRange n).map fun c => circEntry hn v r1 c * circEntry hn v r2 c).sum

def IsRealCirculantHadamard {n : Nat} (hn : 0 < n) (v : Fin n → Int) : Prop :=
  IsSignVec v ∧
  ∀ r1 r2 : Fin n, circGram hn v r1 r2 = if r1 = r2 then (n : Int) else 0

instance {n : Nat} (hn : 0 < n) (v : Fin n → Int) : Decidable (IsRealCirculantHadamard hn v) := by
  unfold IsRealCirculantHadamard IsSignVec
  infer_instance

def bitSign {n : Nat} (m : Nat) (k : Fin n) : Int :=
  if (m / 2 ^ k.val) % 2 = 1 then 1 else -1

def countRealCirculantHadamards (n : Nat) (hn : 0 < n) : Nat :=
  (List.range (2 ^ n)).countP fun m => decide (IsRealCirculantHadamard hn (bitSign m))

theorem no_real_circulant_hadamard_order6_masks :
    ∀ m : Fin 64, ¬ IsRealCirculantHadamard (n := 6) (by decide) (bitSign m.val) := by
  decide

private def bitOfSignFin (x : Int) : Fin 2 :=
  if x = 1 then ⟨1, by decide⟩ else ⟨0, by decide⟩

private def maskOfSign6 (v : Fin 6 → Int) : Fin 64 :=
  ⟨(bitOfSignFin (v 0)).val + 2 * (bitOfSignFin (v 1)).val + 4 * (bitOfSignFin (v 2)).val +
    8 * (bitOfSignFin (v 3)).val + 16 * (bitOfSignFin (v 4)).val + 32 * (bitOfSignFin (v 5)).val,
   by
     have h0 := (bitOfSignFin (v 0)).isLt
     have h1 := (bitOfSignFin (v 1)).isLt
     have h2 := (bitOfSignFin (v 2)).isLt
     have h3 := (bitOfSignFin (v 3)).isLt
     have h4 := (bitOfSignFin (v 4)).isLt
     have h5 := (bitOfSignFin (v 5)).isLt
     omega⟩

private theorem extract_bit_six :
    ∀ (b0 b1 b2 b3 b4 b5 : Fin 2) (k : Fin 6),
      ((b0.val + 2 * b1.val + 4 * b2.val + 8 * b3.val + 16 * b4.val + 32 * b5.val) / 2 ^ k.val) % 2 =
        match k.val with
        | 0 => b0.val
        | 1 => b1.val
        | 2 => b2.val
        | 3 => b3.val
        | 4 => b4.val
        | _ => b5.val := by
  decide

private theorem bitSign_maskOfSign6 (v : Fin 6 → Int) (hv : IsSignVec v) :
    bitSign (maskOfSign6 v).val = v := by
  funext k
  unfold bitSign maskOfSign6
  dsimp only
  rw [extract_bit_six (bitOfSignFin (v 0)) (bitOfSignFin (v 1)) (bitOfSignFin (v 2))
      (bitOfSignFin (v 3)) (bitOfSignFin (v 4)) (bitOfSignFin (v 5)) k]
  rcases k with ⟨kn, hkn⟩
  match kn with
  | 0 => rcases hv 0 with h | h <;> simp [bitOfSignFin, h]
  | 1 => rcases hv 1 with h | h <;> simp [bitOfSignFin, h]
  | 2 => rcases hv 2 with h | h <;> simp [bitOfSignFin, h]
  | 3 => rcases hv 3 with h | h <;> simp [bitOfSignFin, h]
  | 4 => rcases hv 4 with h | h <;> simp [bitOfSignFin, h]
  | 5 => rcases hv 5 with h | h <;> simp [bitOfSignFin, h]
  | n + 6 => omega

/-- Universal Entry 179 order-6 exclusion: NO integer vector `v : Fin 6 → Int`
generates a real circulant Hadamard matrix of order 6. -/
theorem no_real_circulant_hadamard_order6 (v : Fin 6 → Int) :
    ¬ IsRealCirculantHadamard (n := 6) (by decide) v := by
  intro h
  have heq := bitSign_maskOfSign6 v h.1
  rw [← heq] at h
  exact no_real_circulant_hadamard_order6_masks (maskOfSign6 v) h

/-- Positive controls for Entry 179: orders `1` and `4` DO admit real circulant Hadamards. -/
theorem order1_real_circulant_hadamard_pos :
    IsRealCirculantHadamard (n := 1) (by decide) (fun _ : Fin 1 => (1 : Int)) := by
  decide

theorem order4_real_circulant_hadamard_pos :
    IsRealCirculantHadamard (n := 4) (by decide)
      (fun k : Fin 4 => if k.val = 0 then (-1 : Int) else 1) := by
  decide

theorem real_circulant_counts_1_to_6 :
    countRealCirculantHadamards 1 (by decide) = 2 ∧
    countRealCirculantHadamards 2 (by decide) = 0 ∧
    countRealCirculantHadamards 3 (by decide) = 0 ∧
    countRealCirculantHadamards 4 (by decide) = 8 ∧
    countRealCirculantHadamards 5 (by decide) = 0 ∧
    countRealCirculantHadamards 6 (by decide) = 0 := by
  decide

/-- Complex `3x3`-block signed-adjoint two-circulant matrix over `Z[zeta_12]`. -/
def twoCirculantZ12 (a b : Fin 3 → Z12) (r c : Fin 6) : Z12 :=
  if r.val < 3 then
    if c.val < 3 then
      a ⟨(c.val + 3 - r.val) % 3, Nat.mod_lt _ (by decide)⟩
    else
      b ⟨((c.val - 3) + 3 - r.val) % 3, Nat.mod_lt _ (by decide)⟩
  else
    if c.val < 3 then
      Z12.conj (b ⟨((r.val - 3) + 3 - c.val) % 3, Nat.mod_lt _ (by decide)⟩)
    else
      Z12.neg (Z12.conj (a ⟨((r.val - 3) + 3 - (c.val - 3)) % 3, Nat.mod_lt _ (by decide)⟩))

def twoCircZ6Mat : Fin 6 → Fin 6 → Z12 :=
  let row : Fin 3 → Z12 := fun k => if k.val = 2 then Z12.omega else Z12.one
  twoCirculantZ12 row row

def twoCircZiMat : Fin 6 → Fin 6 → Z12 :=
  let a : Fin 3 → Z12 := fun k => if k.val = 2 then Z12.iUnit else Z12.one
  let b : Fin 3 → Z12 := fun k => if k.val = 2 then Z12.neg Z12.one else Z12.one
  twoCirculantZ12 a b

/-- Contrast witness A (`Z[zeta_6]`): complex order-6 two-circulant Hadamard matrix exists,
confirming Entry 179's real circulant exclusion does not obstruct complex order-6 Hadamards. -/
theorem complex_two_circulant_order6_Z6_is_hadamard :
    (∀ r c : Fin 6, Z12.absSq (twoCircZ6Mat r c) = Z12.one) ∧
    (∀ c1 c2 : Fin 6,
      inner6Z12 (fun r => twoCircZ6Mat r c1) (fun r => twoCircZ6Mat r c2) =
        if c1 = c2 then Z12.ofInt 6 else Z12.zero) := by
  decide

/-- Contrast witness B (`Z[i]`): coupled complex order-6 two-circulant Hadamard in `Z[i]`. -/
theorem complex_two_circulant_order6_Zi_is_hadamard :
    (∀ r c : Fin 6, Z12.absSq (twoCircZiMat r c) = Z12.one) ∧
    (∀ c1 c2 : Fin 6,
      inner6Z12 (fun r => twoCircZiMat r c1) (fun r => twoCircZiMat r c2) =
        if c1 = c2 then Z12.ofInt 6 else Z12.zero) := by
  decide

-- ============================================================================
-- Section 6: Typed Terms-Parameterized Packaging & Model-Theoretic Negative Control
-- ============================================================================

/-- Explicit typed `Terms` recording OpenAI's pinned Lean 4.34.1 `OAI.MUB6` results
(commit `1581d4cbdd69a0faf34b2089614fe2a814316a6a`, Apache-2.0). -/
structure OpenAILeanTerms (Attainable : Nat → Prop) where
  upstreamRepo : String := "https://github.com/openai/math"
  upstreamCommit : String := "1581d4cbdd69a0faf34b2089614fe2a814316a6a"
  leanToolchain : String := "leanprover/lean4:v4.34.1"
  mathlibCommit : String := "d13f23b723b8a846827a245b89c10fc7d3f11612"
  family_le_five : ∀ n : Nat, Attainable n → n ≤ 5
  no_seven : ¬ Attainable 7
  six_extend_to_seven : Attainable 6 → Attainable 7

/-- Explicit typed `Terms` recording OpenAI Entry 266's external `binary64`
certified computation under pinned arithmetic and compiler conditions. -/
structure OpenAIBinary64Terms (Attainable : Nat → Prop) where
  arithmeticModel : String := "IEEE-754 binary64 round-to-nearest ties-to-even, no FMA contraction"
  compilerFlags : String := "Ubuntu GCC 13.3.0 -O3 -march=native -ffp-contract=off"
  seedCenters : Nat := 249878
  binPairs : Nat := 151744086
  family_le_three : ∀ n : Nat, Attainable n → n ≤ 3

/-- Explicit typed `Terms` packaging the Jaswal / Cárdenes triplet-classification route. -/
structure TripletClassificationTerms
    (Attainable : Nat → Prop)
    (Triple Floor : Type)
    (InContinuousFamily IsIsolatedClass ExtendsToFourth : Triple → Prop)
    (floorOf : Triple → Floor)
    (InFamilyInterval : Floor → Prop)
    (isolatedFloor : Floor) where
  attainable_mono : ∀ m n : Nat, m ≤ n → Attainable n → Attainable m
  every_triple_classified : ∀ T : Triple, InContinuousFamily T ∨ IsIsolatedClass T
  four_mub_implies_triple_extends : Attainable 4 → ∃ T : Triple, ExtendsToFourth T
  no_continuous_extends : ∀ T : Triple, InContinuousFamily T → ¬ ExtendsToFourth T
  no_isolated_extends : ∀ T : Triple, IsIsolatedClass T → ¬ ExtendsToFourth T
  continuous_floor_in_interval : ∀ T : Triple, InContinuousFamily T → InFamilyInterval (floorOf T)
  isolated_floor_eq : ∀ T : Triple, IsIsolatedClass T → floorOf T = isolatedFloor

theorem combine_local_three_with_openAI_lean
    {Attainable : Nat → Prop}
    (hEmbed : Z12Attainable 3 → Attainable 3)
    (t : OpenAILeanTerms Attainable) :
    Attainable 3 ∧ (∀ n : Nat, Attainable n → n ≤ 5) ∧ ¬ Attainable 6 ∧ ¬ Attainable 7 :=
  ⟨hEmbed constructive_N6_ge_three, t.family_le_five,
   fun h6 => t.no_seven (t.six_extend_to_seven h6), t.no_seven⟩

theorem combine_local_three_with_openAI_binary64
    {Attainable : Nat → Prop}
    (hEmbed : Z12Attainable 3 → Attainable 3)
    (t : OpenAIBinary64Terms Attainable) :
    Attainable 3 ∧ (∀ n : Nat, Attainable n → n ≤ 3) ∧ ¬ Attainable 4 :=
  ⟨hEmbed constructive_N6_ge_three, t.family_le_three,
   fun h4 => by have := t.family_le_three 4 h4; omega⟩

theorem combine_local_three_with_triplet_classification
    {Attainable : Nat → Prop}
    {Triple Floor : Type}
    {InContinuousFamily IsIsolatedClass ExtendsToFourth : Triple → Prop}
    {floorOf : Triple → Floor}
    {InFamilyInterval : Floor → Prop}
    {isolatedFloor : Floor}
    (hEmbed : Z12Attainable 3 → Attainable 3)
    (t : TripletClassificationTerms Attainable Triple Floor
          InContinuousFamily IsIsolatedClass ExtendsToFourth
          floorOf InFamilyInterval isolatedFloor) :
    (Attainable 3 ∧ (∀ n : Nat, Attainable n → n ≤ 3) ∧ ¬ Attainable 4) ∧
    (∀ T : Triple, InFamilyInterval (floorOf T) ∨ floorOf T = isolatedFloor) := by
  have hno4 : ¬ Attainable 4 := by
    intro h4
    rcases t.four_mub_implies_triple_extends h4 with ⟨T, hExt⟩
    rcases t.every_triple_classified T with hCont | hIso
    · exact t.no_continuous_extends T hCont hExt
    · exact t.no_isolated_extends T hIso hExt
  have hle3 : ∀ n : Nat, Attainable n → n ≤ 3 := by
    intro n hn
    by_cases hle : n ≤ 3
    · exact hle
    · have h4n : 4 ≤ n := by omega
      exact False.elim (hno4 (t.attainable_mono 4 n h4n hn))
  refine ⟨⟨hEmbed constructive_N6_ge_three, hle3, hno4⟩, ?_⟩
  intro T
  rcases t.every_triple_classified T with hCont | hIso
  · exact Or.inl (t.continuous_floor_in_interval T hCont)
  · exact Or.inr (t.isolated_floor_eq T hIso)

/-- Exact rational verification of the pure-state agreement-floor spectrum separation:
`1/6 < E_-^{lo} < E_-^{hi} < E_+^{lo} < E_+^{hi} < (24 - sqrt(6)) / 120`. -/
theorem agreement_floor_spectrum_strict_separation :
    let eMinusLo : Rat := 17079113398914560 / 100000000000000000
    let eMinusHi : Rat := 17079113398914562 / 100000000000000000
    let ePlusLo  : Rat := 17755863007573567 / 100000000000000000
    let ePlusHi  : Rat := 17755863007573569 / 100000000000000000
    (1 / 6 : Rat) < eMinusLo ∧
    eMinusLo < eMinusHi ∧
    eMinusHi < ePlusLo ∧
    ePlusLo < ePlusHi ∧
    (0 : Rat) < 24 - 120 * ePlusHi ∧
    (6 : Rat) < (24 - 120 * ePlusHi) * (24 - 120 * ePlusHi) := by
  dsimp only
  refine ⟨by grind, by grind, by grind, by grind, by grind, by grind⟩

/-- Model-theoretic negative control: `OpenAILeanTerms` plus `Attainable 3` alone
does NOT exclude `n = 4` or `n = 5`, witnessed by explicit satisfying predicates
`fun n => n ≤ 4` and `fun n => n ≤ 5`. -/
theorem neg_control_openAI_lean_terms_permit_four_and_five :
    (∃ (_ : OpenAILeanTerms (fun n => n ≤ 4)), (3 ≤ 4) ∧ (4 ≤ 4)) ∧
    (∃ (_ : OpenAILeanTerms (fun n => n ≤ 5)), (3 ≤ 5) ∧ (4 ≤ 5) ∧ (5 ≤ 5)) := by
  let t4 : OpenAILeanTerms (fun n => n ≤ 4) :=
    { family_le_five := fun _ h => by omega
      no_seven := by omega
      six_extend_to_seven := fun h => by omega }
  let t5 : OpenAILeanTerms (fun n => n ≤ 5) :=
    { family_le_five := fun _ h => h
      no_seven := by omega
      six_extend_to_seven := fun h => by omega }
  exact ⟨⟨t4, by omega, by omega⟩, ⟨t5, by omega, by omega, by omega⟩⟩

end MUB.OpenAIFiniteBridge
