import Aleph.«0.4.1.12.2.CycleQuotient»
import Aleph.«0.6.4.2.6.LayerCakeLift»
import Aleph.«1.1.0.0.114.LocalGlobalObstructionSchema»

/-!
# BellPositiveExtension: the Bell positive-extension obstruction as a LocalGlobalSystem instance

Consolidation pass for `atlas/papers/006_quantum_mechanics_and_gravity/000_general_relativity/docs/two_ships` (Two Ships), paper
Part IV.2 (T-Q-01), Part V.1-V.4 (shared extension schema, local-green/global-red,
non-equivalence #2 "General CHSH is not support holonomy"), and `OP-3.5` / `A-20` /
`A-21`. Survey classification of the missing piece: **NEW** — the umbrella schema
`WitnessedDifference.LocalGlobalObstructionSchema` had three domain instantiations
(report closure, Z/2 Cech contextuality, gauge holonomy) but no Bell
positive-extension instance; this module adds it, in the house style of
`WitnessedDifference.EmpiricalModel` (four-bit deterministic assignments, exact
integer tables, core-only arithmetic).

Content:

1. **Bell instance of the canonical schema.** `bellLocalGlobal T D` instantiates
   `LocalGlobalSystem` with settings `Fin 4`, local sections the observed four-cell
   tables `T s`, global sections nonnegative joint weights `J : Fin 16 → Int` over
   the sixteen deterministic assignments (mass `D`) whose marginals reproduce `T`,
   and obstruction witnesses a scaled CHSH value strictly above `2 * D`.
   `bell_sound_bound` proves soundness: any such `J` forces `scaledChsh T ≤ 2 * D`,
   because each deterministic assignment has CHSH value at most `2` in absolute
   value (`chshDet4_le_two`) and nonnegativity is preserved by the convex
   combination. Completeness (the converse, i.e. LP strong duality / Farkas for the
   marginal system) is deliberately **not** claimed; the instance is a sound
   `LocalGlobalSystem`, not a `CompleteLocalGlobalSystem`, and that gap is recorded
   as the open obligation `OWE-BELL-COMPLETENESS` in the consolidation crosswalk.

2. **Support holonomy is present for the PR parity model.** `pr_parity_unrealizable4`:
   no deterministic assignment satisfies `a xor b = x && y` at all four settings —
   the four parity requirements form an inconsistent `Z/2` cycle (the paper's "PR
   parity model resembles a Z/2 loop").

3. **Support holonomy is absent for full-support violations.** `Tiso` is the
   isotropic `eta = 3/4` table scaled by `16` (cells `7` on parity-matching
   outcomes, `1` elsewhere): every cell is positive (`iso_full_support`), so no
   support-level parity obstruction exists, yet `scaledChsh Tiso = 48 > 32 = 2 * 16`
   (`iso_scaled_chsh`). `bell_local_green_global_red` combines these: the instance
   is locally fine and globally obstructed by convex feasibility alone.

Together `pr_parity_unrealizable4` and `iso_full_support` formalize the paper's
non-equivalence V.4 #2: a CHSH violation does not imply a support contradiction, and
a support contradiction does not exhaust the CHSH obstruction.

AuthorityEffect: None.

Terms: settings and outcome pairs are `Fin 4` (bit encoding `val / 2`, `val % 2`);
assignments are enumerated by `bitsOf : Nat → Fin 4 → Bool`; tables are
integer-scaled (`D = 16` for `Tiso`); sums are `Aleph.CycleQuotient.finSum`, with
the finite-sum plumbing of `Aleph.LayerCakeLift`.
-/

set_option autoImplicit false

namespace WitnessedDifference.BellPositiveExtension

open Aleph.CycleQuotient (finSum)
open Aleph.LayerCakeLift (finSum_congr finSum_mul_const finSum_finSum_comm)
open WitnessedDifference.LocalGlobalObstructionSchema

/-! ## 1. Encoding and the deterministic CHSH bound (paper IV.2, T-Q-01) -/

/-- Sign of a Bool outcome: `+1` for `false`, `-1` for `true`. -/
def sg (b : Bool) : Int := if b then 1 else -1

/-- `A` bit of outcome cell `c`: `c.val / 2 == 1`. -/
def bitA (c : Fin 4) : Bool := c.val / 2 == 1

/-- `B` bit of outcome cell `c`: `c.val % 2 == 1`. -/
def bitB (c : Fin 4) : Bool := c.val % 2 == 1

/-- Sign product of an outcome cell. -/
def cellSign (c : Fin 4) : Int := sg (bitA c) * sg (bitB c)

/-- Setting sign in the CHSH functional: `+1` except `-1` at setting `11`. -/
def settingSign (s : Fin 4) : Int := if s.val = 3 then -1 else 1

/-- Cell bits and setting signs at the four concrete cells. -/
theorem bitA0 : bitA (0 : Fin 4) = false := by decide
theorem bitA1 : bitA (1 : Fin 4) = false := by decide
theorem bitA2 : bitA (2 : Fin 4) = true := by decide
theorem bitA3 : bitA (3 : Fin 4) = true := by decide
theorem bitB0 : bitB (0 : Fin 4) = false := by decide
theorem bitB1 : bitB (1 : Fin 4) = true := by decide
theorem bitB2 : bitB (2 : Fin 4) = false := by decide
theorem bitB3 : bitB (3 : Fin 4) = true := by decide
theorem settingSign0 : settingSign (0 : Fin 4) = 1 := by decide
theorem settingSign1 : settingSign (1 : Fin 4) = 1 := by decide
theorem settingSign2 : settingSign (2 : Fin 4) = 1 := by decide
theorem settingSign3 : settingSign (3 : Fin 4) = -1 := by decide

/-- CHSH value of a deterministic assignment given as four bits. -/
def chshDet4 (a0 a1 b0 b1 : Bool) : Int :=
  sg a0 * sg b0 + sg a0 * sg b1 + sg a1 * sg b0 - sg a1 * sg b1

/-- Every deterministic assignment has CHSH value in `[-2, 2]`
    (paper IV.2 / T-Q-01, exhaustive over the 16 assignments). -/
theorem chshDet4_le_two (a0 a1 b0 b1 : Bool) :
    -2 ≤ chshDet4 a0 a1 b0 b1 ∧ chshDet4 a0 a1 b0 b1 ≤ 2 := by
  cases a0 <;> cases a1 <;> cases b0 <;> cases b1 <;>
    simp [chshDet4, sg] <;> decide

/-- CHSH value of a deterministic assignment `m` (bits `0, 1` for Alice,
    bits `2, 3` for Bob). -/
def chshDet (m : Fin 4 → Bool) : Int := chshDet4 (m 0) (m 1) (m 2) (m 3)

theorem chshDet_le_two (m : Fin 4 → Bool) :
    -2 ≤ chshDet m ∧ chshDet m ≤ 2 :=
  chshDet4_le_two (m 0) (m 1) (m 2) (m 3)

/-- The four PR parity requirements: `a xor b = x && y` at every setting. -/
def PrParityOk4 (a0 a1 b0 b1 : Bool) : Prop :=
  (xor a0 b0 = false) ∧ (xor a0 b1 = false)
    ∧ (xor a1 b0 = false) ∧ (xor a1 b1 = true)

/-- **PR parity support obstruction (paper V.4 #2, first half):** no deterministic
    assignment realizes the PR parity requirements at all four settings — the four
    constraints form an inconsistent `Z/2` cycle. -/
theorem pr_parity_unrealizable4 (a0 a1 b0 b1 : Bool) : ¬ PrParityOk4 a0 a1 b0 b1 := by
  intro h
  obtain ⟨h1, h2, h3, h4⟩ := h
  cases a0 <;> cases a1 <;> cases b0 <;> cases b1 <;>
    simp at h1 h2 h3 h4

/-- The four PR parity requirements for an assignment `m`. -/
def PrParityOk (m : Fin 4 → Bool) : Prop := PrParityOk4 (m 0) (m 1) (m 2) (m 3)

theorem pr_parity_unrealizable (m : Fin 4 → Bool) : ¬ PrParityOk m :=
  pr_parity_unrealizable4 (m 0) (m 1) (m 2) (m 3)

/-! ## 2. Four-term finite sums, bridged to the house `finSum` -/

/-- The four-term unfolding of the house finite sum on `Fin 4`. -/
theorem finSum4 (f : Fin 4 → Int) : finSum f = f 0 + f 1 + f 2 + f 3 := by
  have h1 : (1 : Fin 4) = Fin.succ (0 : Fin 3) := rfl
  have h2 : (2 : Fin 4) = Fin.succ (Fin.succ (0 : Fin 2)) := rfl
  have h3 : (3 : Fin 4) = Fin.succ (Fin.succ (Fin.succ (0 : Fin 1))) := rfl
  simp only [finSum, h1, h2, h3, Int.add_zero]
  omega

/-- Finite-sum monotonicity. -/
theorem finSum_le {n : Nat} {f g : Fin n → Int} (h : ∀ i, f i ≤ g i) :
    finSum f ≤ finSum g := by
  induction n with
  | zero => simp only [finSum]; omega
  | succ n ih =>
    simp only [finSum]
    have h0 := h (0 : Fin (n + 1))
    have htail : finSum (fun i : Fin n => f i.succ) ≤ finSum (fun i : Fin n => g i.succ) := by
      apply ih
      intro i
      exact h i.succ
    omega

/-! ## 3. Deterministic tables are point masses (paper V.1 restriction maps) -/

/-- Alice's output bit of assignment `m` at setting `s`. -/
def aChoice (m : Fin 4 → Bool) (s : Fin 4) : Bool := if s.val / 2 = 1 then m 1 else m 0

/-- Bob's output bit of assignment `m` at setting `s`. -/
def bChoice (m : Fin 4 → Bool) (s : Fin 4) : Bool := if s.val % 2 = 1 then m 3 else m 2

/-- Index of the outcome cell produced by bits `(A, B)`. -/
def pmIndex (A B : Bool) : Nat := (if A then 2 else 0) + (if B then 1 else 0)

theorem pmIndex_lt (A B : Bool) : pmIndex A B < 4 := by
  cases A <;> cases B <;> decide

theorem bitA_pmIndex (A B : Bool) : bitA ⟨pmIndex A B, pmIndex_lt A B⟩ = A := by
  cases A <;> cases B <;> decide

theorem bitB_pmIndex (A B : Bool) : bitB ⟨pmIndex A B, pmIndex_lt A B⟩ = B := by
  cases A <;> cases B <;> decide

/-- Deterministic table entry: `1` exactly at the produced outcome cell. -/
def detEntry (m : Fin 4 → Bool) (s c : Fin 4) : Int :=
  if bitA c == aChoice m s && bitB c == bChoice m s then 1 else 0

/-- Cell-weighted point masses, one per produced cell `(A, B)`. -/
theorem pointMass (g : Fin 4 → Int) (A B : Bool) :
    finSum (fun c => g c * (if bitA c == A && bitB c == B then (1 : Int) else 0))
      = g ⟨pmIndex A B, pmIndex_lt A B⟩ := by
  have h0 : ∀ p : (0 : Nat) < 4, g ⟨0, p⟩ = g 0 := fun p => rfl
  have h1 : ∀ p : (1 : Nat) < 4, g ⟨1, p⟩ = g 1 := fun p => rfl
  have h2 : ∀ p : (2 : Nat) < 4, g ⟨2, p⟩ = g 2 := fun p => rfl
  have h3 : ∀ p : (3 : Nat) < 4, g ⟨3, p⟩ = g 3 := fun p => rfl
  cases A <;> cases B <;>
    rw [finSum4, bitA0, bitA1, bitA2, bitA3, bitB0, bitB1, bitB2, bitB3] <;>
    simp [pmIndex, h0, h1, h2, h3]

/-- Cell-weighted deterministic table at one setting equals the cell sign at the
    produced cell. -/
theorem part_eq_cellSign (m : Fin 4 → Bool) (s : Fin 4) :
    finSum (fun c => cellSign c * detEntry m s c)
      = cellSign ⟨pmIndex (aChoice m s) (bChoice m s), pmIndex_lt _ _⟩ := by
  cases ha : aChoice m s <;> cases hb : bChoice m s <;>
    simp only [detEntry, ha, hb]
  · rw [pointMass cellSign false false]
  · rw [pointMass cellSign false true]
  · rw [pointMass cellSign true false]
  · rw [pointMass cellSign true true]

/-! ## 4. Deterministic total and the scaled CHSH functional (paper V.2 Bell row) -/

/-- CHSH cell weight: setting sign times cell sign. -/
def chshWeight (s c : Fin 4) : Int := settingSign s * cellSign c

/-- Total CHSH value of a deterministic assignment, as the double sum of
    cell-weighted deterministic table entries. -/
def detTotal (m : Fin 4 → Bool) : Int :=
  finSum (fun s => finSum (fun c => chshWeight s c * detEntry m s c))

theorem detTotal_eq_chshDet (m : Fin 4 → Bool) : detTotal m = chshDet m := by
  have hrow : ∀ s : Fin 4,
      finSum (fun c : Fin 4 => chshWeight s c * detEntry m s c)
        = settingSign s * cellSign ⟨pmIndex (aChoice m s) (bChoice m s), pmIndex_lt _ _⟩ := by
    intro s
    have hsplit : (fun c : Fin 4 => chshWeight s c * detEntry m s c)
        = (fun c : Fin 4 => settingSign s * (cellSign c * detEntry m s c)) := by
      funext c
      exact Int.mul_assoc _ _ _
    rw [hsplit, finSum_mul_const, part_eq_cellSign]
  rw [detTotal, finSum_congr hrow, finSum4]
  have e0 : aChoice m (0 : Fin 4) = m 0 := by
    show (if (0 : Fin 4).val / 2 = 1 then m 1 else m 0) = m 0
    rw [if_neg (by decide)]
  have e1 : aChoice m (1 : Fin 4) = m 0 := by
    show (if (1 : Fin 4).val / 2 = 1 then m 1 else m 0) = m 0
    rw [if_neg (by decide)]
  have e2 : aChoice m (2 : Fin 4) = m 1 := by
    show (if (2 : Fin 4).val / 2 = 1 then m 1 else m 0) = m 1
    rw [if_pos (by decide)]
  have e3 : aChoice m (3 : Fin 4) = m 1 := by
    show (if (3 : Fin 4).val / 2 = 1 then m 1 else m 0) = m 1
    rw [if_pos (by decide)]
  have f0 : bChoice m (0 : Fin 4) = m 2 := by
    show (if (0 : Fin 4).val % 2 = 1 then m 3 else m 2) = m 2
    rw [if_neg (by decide)]
  have f1 : bChoice m (1 : Fin 4) = m 3 := by
    show (if (1 : Fin 4).val % 2 = 1 then m 3 else m 2) = m 3
    rw [if_pos (by decide)]
  have f2 : bChoice m (2 : Fin 4) = m 2 := by
    show (if (2 : Fin 4).val % 2 = 1 then m 3 else m 2) = m 2
    rw [if_neg (by decide)]
  have f3 : bChoice m (3 : Fin 4) = m 3 := by
    show (if (3 : Fin 4).val % 2 = 1 then m 3 else m 2) = m 3
    rw [if_pos (by decide)]
  have g0 : cellSign ⟨pmIndex (m 0) (m 2), pmIndex_lt _ _⟩ = sg (m 0) * sg (m 2) := by
    simp only [cellSign]
    rw [bitA_pmIndex, bitB_pmIndex]
  have g1 : cellSign ⟨pmIndex (m 0) (m 3), pmIndex_lt _ _⟩ = sg (m 0) * sg (m 3) := by
    simp only [cellSign]
    rw [bitA_pmIndex, bitB_pmIndex]
  have g2 : cellSign ⟨pmIndex (m 1) (m 2), pmIndex_lt _ _⟩ = sg (m 1) * sg (m 2) := by
    simp only [cellSign]
    rw [bitA_pmIndex, bitB_pmIndex]
  have g3 : cellSign ⟨pmIndex (m 1) (m 3), pmIndex_lt _ _⟩ = sg (m 1) * sg (m 3) := by
    simp only [cellSign]
    rw [bitA_pmIndex, bitB_pmIndex]
  rw [e0, e1, e2, e3, f0, f1, f2, f3, g0, g1, g2, g3,
    settingSign0, settingSign1, settingSign2, settingSign3]
  show _ = chshDet4 (m 0) (m 1) (m 2) (m 3)
  simp only [chshDet4]
  omega

/-- Scaled CHSH functional of an observed table `T`: the double sum of
    cell-weighted table entries. -/
def scaledChsh (T : Fin 4 → Fin 4 → Int) : Int :=
  finSum (fun s => finSum (fun c => chshWeight s c * T s c))

/-- Enumeration of the sixteen deterministic assignments by bit decoding. -/
def bitsOf (w : Nat) : Fin 4 → Bool :=
  fun i => (w / 2 ^ i.val) % 2 == 1

/-- **Soundness of the Bell obstruction witness (paper V.2 Bell row, T-Q-01).**
    If a nonnegative joint `J` of mass `D` over deterministic assignments reproduces
    the observed tables `T` as its marginals, then the scaled CHSH value of `T` is
    at most `2 * D`. Hence any table with `scaledChsh T > 2 * D` admits no such
    positive joint: the obstruction is convex feasibility, not support. -/
theorem bell_sound_bound (T : Fin 4 → Fin 4 → Int) (D : Int)
    (J : Fin 16 → Int) (hJ0 : ∀ w, 0 ≤ J w) (hJ1 : finSum J = D)
    (hJ2 : ∀ s c, finSum (fun w : Fin 16 => J w * detEntry (bitsOf w.val) s c) = T s c) :
    scaledChsh T ≤ 2 * D := by
  have hswap : scaledChsh T
      = finSum (fun w : Fin 16 => J w * detTotal (bitsOf w.val)) := by
    unfold scaledChsh
    have hstep0 : ∀ s : Fin 4,
        finSum (fun c : Fin 4 => chshWeight s c * T s c)
          = finSum (fun c : Fin 4 => chshWeight s c *
              finSum (fun w : Fin 16 => J w * detEntry (bitsOf w.val) s c)) := by
      intro s
      refine finSum_congr (fun c => ?_)
      rw [← hJ2 s c]
    rw [finSum_congr hstep0]
    have hstepA : ∀ s : Fin 4,
        finSum (fun c : Fin 4 =>
            chshWeight s c * finSum (fun w : Fin 16 => J w * detEntry (bitsOf w.val) s c))
          = finSum (fun c : Fin 4 =>
            finSum (fun w : Fin 16 => J w * (chshWeight s c * detEntry (bitsOf w.val) s c))) := by
      intro s
      refine finSum_congr (fun c => ?_)
      rw [← finSum_mul_const]
      exact finSum_congr (fun w => Int.mul_left_comm _ _ _)
    rw [finSum_congr hstepA]
    have hsw1 : ∀ s : Fin 4,
        finSum (fun c : Fin 4 =>
            finSum (fun w : Fin 16 => J w * (chshWeight s c * detEntry (bitsOf w.val) s c)))
          = finSum (fun w : Fin 16 =>
            finSum (fun c : Fin 4 => J w * (chshWeight s c * detEntry (bitsOf w.val) s c))) :=
      fun s => finSum_finSum_comm _
    rw [finSum_congr hsw1]
    rw [finSum_finSum_comm
      (f := fun (s : Fin 4) (w : Fin 16) =>
        finSum (fun c : Fin 4 => J w * (chshWeight s c * detEntry (bitsOf w.val) s c)))]
    have hpull : ∀ w : Fin 16,
        finSum (fun s : Fin 4 =>
            finSum (fun c : Fin 4 => J w * (chshWeight s c * detEntry (bitsOf w.val) s c)))
          = J w * finSum (fun s : Fin 4 =>
            finSum (fun c : Fin 4 => chshWeight s c * detEntry (bitsOf w.val) s c)) := by
      intro w
      rw [finSum_congr (fun s => finSum_mul_const (J w)
        (fun c => chshWeight s c * detEntry (bitsOf w.val) s c))]
      rw [finSum_mul_const]
    rw [finSum_congr hpull]
    rfl
  rw [hswap]
  have hper : ∀ w : Fin 16, J w * detTotal (bitsOf w.val) ≤ J w * 2 := by
    intro w
    have hd : detTotal (bitsOf w.val) ≤ 2 := by
      rw [detTotal_eq_chshDet]
      exact (chshDet_le_two (bitsOf w.val)).2
    have hp := hJ0 w
    have h1 : 0 ≤ J w * (2 - detTotal (bitsOf w.val)) :=
      Int.mul_nonneg hp (by omega)
    have h2 : J w * (2 - detTotal (bitsOf w.val))
        = J w * 2 - J w * detTotal (bitsOf w.val) := by
      rw [Int.mul_sub]
    omega
  have hsum : finSum (fun w : Fin 16 => J w * detTotal (bitsOf w.val))
      ≤ finSum (fun w : Fin 16 => J w * 2) := finSum_le hper
  have hconst : finSum (fun w : Fin 16 => J w * 2) = 2 * D := by
    rw [finSum_congr (fun w => Int.mul_comm (J w) 2), finSum_mul_const, hJ1]
  omega

/-! ## 5. The Bell instance of the canonical schema -/

/-- Bell positive-extension instance of the canonical `LocalGlobalSystem`:
    local sections are the observed per-setting tables, global sections are
    nonnegative integer joint weights over the sixteen deterministic assignments
    (total mass `D`) reproducing every observed table as a marginal, and an
    obstruction witness is a scaled CHSH value strictly above `2 * D`. -/
def bellLocalGlobal (T : Fin 4 → Fin 4 → Int) (D : Int) : LocalGlobalSystem where
  Idx := Fin 4
  LocalSec s := { row : Fin 4 → Int // ∀ c, row c = T s c }
  GlobalSec := { J : Fin 16 → Int //
    (∀ w, 0 ≤ J w) ∧ finSum J = D
      ∧ ∀ s c, finSum (fun w : Fin 16 => J w * detEntry (bitsOf w.val) s c) = T s c }
  restrict s J :=
    ⟨fun c => finSum (fun w : Fin 16 => J.val w * detEntry (bitsOf w.val) s c),
      fun c => J.property.2.2 s c⟩
  ObstructionWitness := { q : Int // 2 * D < q ∧ scaledChsh T = q }
  sound_obstruction := by
    intro w
    rintro ⟨J, hJ0, hJ1, hJ2⟩
    have hb := bell_sound_bound T D J hJ0 hJ1 hJ2
    omega

/-- The Bell instance is locally fine: every observed table is its own local
    section (paper V.3, "locally valid but globally nonextendable positively"). -/
theorem bell_localFine (T : Fin 4 → Fin 4 → Int) (D : Int) :
    (bellLocalGlobal T D).LocalFine := by
  intro s
  exact ⟨⟨T s, fun c => rfl⟩⟩

/-! ## 6. The isotropic full-support violation and the V.4 #2 pairing -/

/-- `x && y` bit of a setting. -/
def xAndY (s : Fin 4) : Bool := (s.val / 2 == 1) && (s.val % 2 == 1)

theorem xAndY0 : xAndY (0 : Fin 4) = false := by decide
theorem xAndY1 : xAndY (1 : Fin 4) = false := by decide
theorem xAndY2 : xAndY (2 : Fin 4) = false := by decide
theorem xAndY3 : xAndY (3 : Fin 4) = true := by decide

/-- Isotropic `eta = 3/4` PR-mixture table scaled by `16`: cell `7` on
    parity-matching outcomes, `1` elsewhere. -/
def Tiso (s c : Fin 4) : Int := if (xor (bitA c) (bitB c)) == xAndY s then 7 else 1

/-- Every cell of `Tiso` is positive: the table has full support, so no
    support-level (parity-cocycle) obstruction is available. -/
theorem iso_full_support : ∀ s c, 0 < Tiso s c := by
  intro s c
  unfold Tiso
  split <;> decide

/-- Each setting row of `Tiso` has mass `16`. -/
theorem iso_row_mass (s : Fin 4) : finSum (fun c => Tiso s c) = 16 := by
  cases hx : xAndY s
  · rw [finSum4]
    simp [Tiso, hx, bitA0, bitA1, bitA2, bitA3, bitB0, bitB1, bitB2, bitB3]
  · rw [finSum4]
    simp [Tiso, hx, bitA0, bitA1, bitA2, bitA3, bitB0, bitB1, bitB2, bitB3]

/-- The isotropic full-support table violates CHSH: `scaledChsh Tiso = 48`,
    i.e. `S = 3` in probability units, strictly above the classical `2`. -/
theorem iso_scaled_chsh : scaledChsh Tiso = 48 := by
  unfold scaledChsh
  rw [finSum4]
  simp only [finSum4]
  simp [chshWeight, settingSign0, settingSign1, settingSign2, settingSign3,
    cellSign, sg, Tiso, xAndY0, xAndY1, xAndY2, xAndY3,
    bitA0, bitA1, bitA2, bitA3, bitB0, bitB1, bitB2, bitB3]

/-- **Non-equivalence V.4 #2 (paper): general CHSH is not support holonomy.**
    The full-support table violates CHSH while admitting no support contradiction,
    and the PR parity model has a support contradiction that is exactly a `Z/2`
    cycle obstruction. Both directions are witnessed. -/
theorem chsh_violation_not_support_holonomy :
    (∀ s c, 0 < Tiso s c) ∧ scaledChsh Tiso = 48
      ∧ (∀ m : Fin 4 → Bool, ¬ PrParityOk m) :=
  ⟨iso_full_support, iso_scaled_chsh, pr_parity_unrealizable⟩

/-- **Local-green / global-red for Bell (paper V.3):** the isotropic full-support
    table is locally fine — every observed table is a legitimate local section —
    yet no positive global joint exists, by the convex CHSH obstruction alone. -/
theorem bell_local_green_global_red :
    (bellLocalGlobal Tiso 16).LocalFine ∧ ¬ (bellLocalGlobal Tiso 16).GlobalExists := by
  constructor
  · exact bell_localFine Tiso 16
  · intro hJ
    have hw : (bellLocalGlobal Tiso 16).ObstructionWitness :=
      ⟨48, by decide, iso_scaled_chsh⟩
    exact (bellLocalGlobal Tiso 16).sound_obstruction hw hJ

end WitnessedDifference.BellPositiveExtension
