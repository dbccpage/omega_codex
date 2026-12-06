import Init

set_option autoImplicit false

/-!
# Degree-zero Dirichlet displacement

The 3,000-token atlas packet is not in this tree. The paragraph-compression
readme records that the Atlas CLI and the offline sqlite cache were unavailable.
The sources used here are the pinned local files: `Statements.lean`, `Main.lean`,
`PrimeMomentDisplacement.lean`, the necklace at `s = 3/4` in
`DualAccountAmplification.lean`, and the DDC modules under `code/rust/wdp/ddc`.

## Carrier

Degree `k = 0`. A record is one rational readout for one Dirichlet character.
The presentation index `n` enumerates two kinds of record:

* a finite list of rational real parts of hypothetical zeros of `L(s, χ)`;
* a cycle probe `(keepNumerator, q)` for the geometric comparison
  `(1 - 8/q) / (1 - 16/q)` against the full shift `1 / (1 - 16/q)`.

`S(0)` expresses that one rational, nothing about the ordinate `t`, and nothing
about a second presentation. Coefficient domain: `Rat` for the readout, `Int`
for real character values, and Gaussian integers for the conjugate of a
generator character modulo 5.

## Observable

`quantity` is the arithmetic quantity. It is available once a character is
given: the list is a list of real parts for that character, and `q` is a
conductor marker for that character (the control uses the legitimate conductor
`q = 8`). The flags exact recovery and cost-preserving reversal are not inputs.

* `quantity` of `[1/2, 1/2]` is the total squared displacement `0`.
* `quantity` of `[1/4, 3/4]` is `1/8`.
* `quantity` of the kept numerator at `q = 8` is `0`.
* `quantity` of the dropped numerator at `q = 8` is `-1`.

A degree-zero record distinguishes two inputs when these rationals differ.
It does not distinguish two zeros with the same real part and different
heights, and it does not distinguish two flag pairs that share a readout.

## Allowed moves

Permute a displacement list. Replace a real part `σ` by `1 - σ`
(`reflection_preserves_displacement`). Replace the attached character by
another character with the same list and the same cycle probe. These moves
preserve `quantity` on displacement records. Changing `keepNumerator` is not
an allowed move: that is how the two same-flag systems separate.

## How the answer is read

`Z r` means `r = 0`. For a one-point list `[β]`, the target conclusion
`Z (D β (1/2))` is exactly `quantity` of that list being zero.
`displacement_zero_iff` says this holds if and only if `β = 1/2`.
For a finite list, `total_zero_iff_all_on_line` says the total vanishes if and
only if every entry is `1/2`, because each term is a square.

## Proved inequality

`half_lt_not_Z`: for every rational `σ`, if `1/2 < σ` then `¬ Z (D σ (1/2))`.
There is no positive lower bound that works for every such `σ`
(`no_uniform_positive_gap`). Each positive rational gap still has positive
square, so the pointwise failure of `Z` does not need a uniform `ε`.

If a zero of `L(s, χ)` forced `Z (D β (1/2))`, this inequality would forbid
every rational `β > 1/2`, however small `β - 1/2` is. That forcing is not
proved. The identity `D` alone does not mention `L`.

## Refuted repairs

* Reflection-invariance and mean `1/2` do not force the line.
  Countermodel: `[1/4, 3/4]`, total `1/8` (`reflection_mean_countermodel`).
* The shared flags do not determine the readout at `3/4`.
  Countermodel: `q = 8`, readouts `0` and `-1`
  (`same_flags_do_not_determine_readout`).
* `∀ σ, 1/2 < σ < 1 → Z (D σ (1/2))` is false.
  Countermodel: `σ = 3/4`, displacement `1/16` (`falseStripZero_fails`).
* A uniform positive lower bound on `D` over `σ > 1/2` is false
  (`no_uniform_positive_gap`). Witness at a given `ε > 0`:
  `σ = 1/2 + ε/(ε+1)`, whose displacement is strictly less than `ε`.

## Character arithmetic that the quantity can see

`χ₄` has residue sum `0`. The principal character modulo `8` has residue sum
`4`. The principal character modulo `2` vanishes at `2`, and the rational
specialization `1 - 1/2` of the removed Euler factor is nonzero. A Gaussian
value `i` is not fixed by conjugation, so a conjugate character need not equal
the original character. None of these statements is an identification of an
`L`-function zero.

`DNat` is the absolute difference on `Nat`. Truncated subtraction is not that
detector: `(49 : Nat) - 56 = 0` while `DNat 49 56 = 7`.

## Strongest theorem

`displacement_zero_iff`, `half_lt_not_Z`, and `total_zero_iff_all_on_line`,
together with the character evaluations above. Inputs: the definitions in this
file and `Init` lemmas about `Rat` and `List`. No endpoint theorem is an input.

## Open run

The strip implication is not closed. Checks run: the theorems in this file, on
Lean `4.33.0`, `Init` only. Still unrun: partial summation, the Landau transfer
from a prime-sum bound to a pole of `-L'/L`, the functional equation, and the
finite Euler product as an identity of analytic functions. The completed
compact proof on Lean `4.35.0` is not rebuilt here.

First missing implication, for every integer `q ≥ 1`, every Dirichlet
character `χ` modulo `q`, and every real `β, t`:

`0 < β ∧ β < 1 ∧ L(β + i t, χ) = 0 → Z (D β (1/2))`.

Countermodel that still satisfies the present terms: `β = 3/4` has
`D(3/4, 1/2) = 1/16 ≠ 0`, and nothing proved here says `L(3/4 + i t, χ) ≠ 0`.
The same-flag cycle at `q = 8` still reads `0` and `-1`.

Next calculation: for the non-principal character `χ₄`, decide whether
`|∑_{n ≤ x} Λ(n) χ₄(n)| ≤ Cε x^{1/2+ε}` holds for every `ε > 0` and all large
`x`. The finite signed prime sum `chi4PrimeSumTo 20 = -1` is only a value of
the character on primes; it is not that bound.

No Alpöge–Sernau lemma is used. The historical compact proof stays untouched.
The laboratory continuum claim stays open.
-/

namespace GRH.DirichletC0

def D (u v : Rat) : Rat := (u - v) ^ 2

abbrev Z (r : Rat) : Prop := r = 0

def reflectReal (σ : Rat) : Rat := 1 - σ

def totalSqDisp (ts : List Rat) : Rat :=
  (ts.map (fun σ => D σ ((1 : Rat) / 2))).sum

def pairMean (ts : List Rat) : Rat :=
  ts.sum / (ts.length : Rat)

def onLinePair : List Rat := [(1 : Rat) / 2, (1 : Rat) / 2]

def offLinePair : List Rat := [(1 : Rat) / 4, (3 : Rat) / 4]

/-- Absolute difference. Not truncated `Nat` subtraction. -/
def DNat (x y : Nat) : Nat := (x - y) + (y - x)

abbrev ZNat (t : Nat) : Prop := t = 0

def cycleKeep (q : Rat) : Rat := (1 - (8 : Rat) / q) / (1 - (16 : Rat) / q)

def cycleDrop (q : Rat) : Rat := 1 / (1 - (16 : Rat) / q)

/-- Flags that the cycle control shows are not the observable. -/
structure FlagPair where
  exactRecovery : Bool
  costPreservingReversal : Bool

def sameFlags : FlagPair := { exactRecovery := true, costPreservingReversal := true }

/-- Non-principal real character modulo 4. -/
def chi4 (n : Nat) : Int :=
  if n % 2 = 0 then 0
  else if n % 4 = 1 then 1
  else -1

/-- Principal character modulo `q`, as an integer value. -/
def principal (q n : Nat) : Int :=
  if q = 0 then 0
  else if Nat.gcd n q = 1 then 1
  else 0

inductive Record where
  | displacement (points : List Rat)
  | cycle (keepNumerator : Bool) (q : Rat)

def quantity : Record → Rat
  | Record.displacement ts => totalSqDisp ts
  | Record.cycle true q => cycleKeep q
  | Record.cycle false q => cycleDrop q

structure Gauss where
  re : Int
  im : Int
deriving DecidableEq, Repr

def Gauss.mul (a b : Gauss) : Gauss :=
  ⟨a.re * b.re - a.im * b.im, a.re * b.im + a.im * b.re⟩

def Gauss.conj (a : Gauss) : Gauss :=
  ⟨a.re, -a.im⟩

/-- Value `i`, the image of a generator under a modulo-5 character of order 4. -/
def gaussI : Gauss := ⟨0, 1⟩

def trial (n d fuel : Nat) : Bool :=
  match fuel with
  | 0 => true
  | fuel + 1 =>
    if n < d * d then true
    else if n % d = 0 then false
    else trial n (d + 1) fuel

def isPrime (n : Nat) : Bool :=
  if n < 2 then false else trial n 2 n

def signedPrime (n : Nat) : Int :=
  if isPrime n then chi4 n else 0

def chi4PrimeSumTo : Nat → Int
  | 0 => 0
  | n + 1 => chi4PrimeSumTo n + signedPrime (n + 1)

def showRat (q : Rat) : String :=
  if q = 0 then "0"
  else if q = (1 : Rat) / 8 then "1/8"
  else if q = -1 then "-1"
  else if q = (1 : Rat) / 16 then "1/16"
  else s!"num={q.num} den={q.den}"

def controlReport : String :=
  "displacement " ++ showRat (quantity (Record.displacement onLinePair)) ++ " " ++
    showRat (quantity (Record.displacement offLinePair)) ++
    " readouts " ++ showRat (quantity (Record.cycle true (8 : Rat))) ++ " " ++
    showRat (quantity (Record.cycle false (8 : Rat)))

def truncationReport : String :=
  s!"truncatedNat {(49 : Nat) - 56} detector {DNat 49 56}"

def falseStripZero : Prop :=
  ∀ σ : Rat, (1 : Rat) / 2 < σ → σ < 1 → Z (D σ ((1 : Rat) / 2))

theorem truncated_sub_is_not_D :
    ((49 : Nat) - 56 = 0) ∧ DNat 49 56 = 7 ∧ ¬ ZNat (DNat 49 56) := by
  decide

theorem on_line_displacement_total :
    quantity (Record.displacement onLinePair) = 0 := by
  unfold quantity totalSqDisp onLinePair D
  with_unfolding_all decide

theorem off_line_displacement_total :
    quantity (Record.displacement offLinePair) = (1 : Rat) / 8 := by
  unfold quantity totalSqDisp offLinePair D
  with_unfolding_all decide

theorem both_pairs_have_mean_half :
    pairMean onLinePair = (1 : Rat) / 2 ∧ pairMean offLinePair = (1 : Rat) / 2 := by
  unfold pairMean onLinePair offLinePair
  with_unfolding_all decide

theorem off_pair_is_reflection_closed :
    reflectReal ((1 : Rat) / 4) = (3 : Rat) / 4 ∧
      reflectReal ((3 : Rat) / 4) = (1 : Rat) / 4 := by
  unfold reflectReal
  with_unfolding_all decide

theorem cycle_readouts_at_conductor_eight :
    quantity (Record.cycle true (8 : Rat)) = 0 ∧
      quantity (Record.cycle false (8 : Rat)) = -1 := by
  unfold quantity cycleKeep cycleDrop
  with_unfolding_all decide

theorem same_flags_do_not_determine_readout :
    sameFlags.exactRecovery = true ∧
      sameFlags.costPreservingReversal = true ∧
      quantity (Record.cycle true (8 : Rat)) = 0 ∧
      quantity (Record.cycle false (8 : Rat)) = -1 ∧
      quantity (Record.cycle true (8 : Rat)) ≠ quantity (Record.cycle false (8 : Rat)) := by
  unfold quantity cycleKeep cycleDrop sameFlags
  with_unfolding_all decide

theorem reflection_mean_countermodel :
    reflectReal ((1 : Rat) / 4) = (3 : Rat) / 4 ∧
      pairMean offLinePair = (1 : Rat) / 2 ∧
      quantity (Record.displacement offLinePair) = (1 : Rat) / 8 ∧
      ¬ Z (D ((1 : Rat) / 4) ((1 : Rat) / 2)) := by
  unfold reflectReal pairMean quantity totalSqDisp offLinePair D Z
  with_unfolding_all decide

theorem strip_zero_inequality_countermodel :
    (1 : Rat) / 2 < (3 : Rat) / 4 ∧
      (3 : Rat) / 4 < 1 ∧
      D ((3 : Rat) / 4) ((1 : Rat) / 2) = (1 : Rat) / 16 ∧
      ¬ Z (D ((3 : Rat) / 4) ((1 : Rat) / 2)) := by
  unfold D Z
  with_unfolding_all decide

theorem quantity_separates_both_controls :
    quantity (Record.displacement onLinePair) = 0 ∧
      quantity (Record.displacement offLinePair) = (1 : Rat) / 8 ∧
      quantity (Record.cycle true (8 : Rat)) = 0 ∧
      quantity (Record.cycle false (8 : Rat)) = -1 :=
  ⟨on_line_displacement_total, off_line_displacement_total,
    cycle_readouts_at_conductor_eight.1, cycle_readouts_at_conductor_eight.2⟩

theorem falseStripZero_fails : ¬ falseStripZero := by
  intro h
  exact strip_zero_inequality_countermodel.2.2.2
    (h ((3 : Rat) / 4) strip_zero_inequality_countermodel.1 strip_zero_inequality_countermodel.2.1)

theorem mul_self_nonneg (a : Rat) : 0 ≤ a * a := by
  cases Rat.le_total (a := (0 : Rat)) (b := a) with
  | inl h0 =>
    exact Rat.mul_nonneg h0 h0
  | inr ha =>
    have hna : 0 ≤ -a := by
      rw [Rat.le_iff_sub_nonneg, Rat.sub_eq_add_neg, Rat.zero_add] at ha
      exact ha
    have hmul : 0 ≤ (-a) * (-a) := Rat.mul_nonneg hna hna
    rw [Rat.neg_mul, Rat.mul_neg, Rat.neg_neg] at hmul
    exact hmul

theorem mul_self_eq_zero {a : Rat} : a * a = 0 ↔ a = 0 := by
  constructor
  · intro h
    cases (Rat.mul_eq_zero).1 h with
    | inl hz => exact hz
    | inr hz => exact hz
  · intro h
    rw [h, Rat.mul_zero]

theorem sub_eq_zero {a b : Rat} : a - b = 0 ↔ a = b := by
  constructor
  · intro h
    have h' := congrArg (fun x => x + b) h
    rw [Rat.sub_add_cancel, Rat.zero_add] at h'
    exact h'
  · intro h
    rw [h, Rat.sub_self]

theorem displacement_zero_iff (σ : Rat) :
    Z (D σ ((1 : Rat) / 2)) ↔ σ = (1 : Rat) / 2 := by
  unfold Z D
  rw [Lean.Grind.Semiring.pow_two, mul_self_eq_zero]
  exact sub_eq_zero

theorem half_lt_not_Z {σ : Rat} (h : (1 : Rat) / 2 < σ) :
    ¬ Z (D σ ((1 : Rat) / 2)) := by
  rw [displacement_zero_iff]
  exact (Rat.ne_of_lt h).symm

theorem half_sub_half : (1 : Rat) - (1 : Rat) / 2 = (1 : Rat) / 2 := by
  with_unfolding_all decide

theorem sub_sub_comm (a b c : Rat) : (a - b) - c = (a - c) - b := by
  rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.sub_eq_add_neg,
    Rat.add_assoc, Rat.add_assoc, Rat.add_comm (-b) (-c)]

theorem reflect_shift (σ : Rat) :
    reflectReal σ - (1 : Rat) / 2 = -(σ - (1 : Rat) / 2) := by
  unfold reflectReal
  rw [Rat.neg_sub, sub_sub_comm, half_sub_half]

theorem square_neg (a : Rat) : (-a) * (-a) = a * a := by
  rw [Rat.neg_mul, Rat.mul_neg, Rat.neg_neg]

theorem reflection_preserves_displacement (σ : Rat) :
    D (reflectReal σ) ((1 : Rat) / 2) = D σ ((1 : Rat) / 2) := by
  unfold D
  rw [Lean.Grind.Semiring.pow_two, Lean.Grind.Semiring.pow_two, reflect_shift, square_neg]

theorem d_nonneg (σ : Rat) : 0 ≤ D σ ((1 : Rat) / 2) := by
  unfold D
  rw [Lean.Grind.Semiring.pow_two]
  exact mul_self_nonneg (σ - (1 : Rat) / 2)

theorem add_eq_zero_of_nonneg {a b : Rat} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a + b = 0) :
    a = 0 ∧ b = 0 := by
  have hbEq : b = -a := by
    have h1 : -a + (a + b) = -a + 0 := congrArg (fun x => -a + x) h
    rw [← Rat.add_assoc, Rat.neg_add_cancel, Rat.zero_add, Rat.add_zero] at h1
    exact h1
  have hneg : 0 ≤ -a := by
    rw [← hbEq]
    exact hb
  have ha0 : a = 0 := Rat.nonneg_antisymm ha hneg
  exact ⟨ha0, by rw [hbEq, ha0, Rat.neg_zero]⟩

theorem sum_nonneg {l : List Rat} (h : ∀ x ∈ l, 0 ≤ x) : 0 ≤ l.sum := by
  induction l with
  | nil =>
    rw [List.sum_nil]
    exact Rat.le_refl
  | cons a t ih =>
    rw [List.sum_cons]
    exact Rat.add_nonneg (h a List.mem_cons_self)
      (ih (fun x hx => h x (List.mem_cons_of_mem a hx)))

theorem sum_eq_zero_iff {l : List Rat} (h : ∀ x ∈ l, 0 ≤ x) :
    l.sum = 0 ↔ ∀ x ∈ l, x = 0 := by
  induction l with
  | nil =>
    constructor
    · intro _ x hx
      cases hx
    · intro _
      rw [List.sum_nil]
  | cons a t ih =>
    rw [List.sum_cons]
    have ha : 0 ≤ a := h a List.mem_cons_self
    have ht : ∀ x ∈ t, 0 ≤ x := fun x hx => h x (List.mem_cons_of_mem a hx)
    have htsum : 0 ≤ t.sum := sum_nonneg ht
    constructor
    · intro hs
      have split := add_eq_zero_of_nonneg ha htsum hs
      intro x hx
      cases List.mem_cons.mp hx with
      | inl heq =>
        rw [heq]
        exact split.1
      | inr hmem =>
        exact (ih ht).1 split.2 x hmem
    · intro hz
      rw [hz a List.mem_cons_self,
        (ih ht).2 (fun x hx => hz x (List.mem_cons_of_mem a hx)), Rat.zero_add]

theorem map_d_nonneg (ts : List Rat) :
    ∀ x ∈ ts.map (fun σ => D σ ((1 : Rat) / 2)), 0 ≤ x := by
  intro x hx
  rcases List.mem_map.mp hx with ⟨σ, _, rfl⟩
  exact d_nonneg σ

theorem total_zero_iff_all_on_line (ts : List Rat) :
    totalSqDisp ts = 0 ↔ ∀ σ ∈ ts, σ = (1 : Rat) / 2 := by
  unfold totalSqDisp
  constructor
  · intro hs σ hσ
    have hall := (sum_eq_zero_iff (map_d_nonneg ts)).1 hs
    have hd : D σ ((1 : Rat) / 2) = 0 := hall _ (List.mem_map_of_mem hσ)
    exact (displacement_zero_iff σ).1 hd
  · intro hall
    apply (sum_eq_zero_iff (map_d_nonneg ts)).2
    intro x hx
    rcases List.mem_map.mp hx with ⟨σ, hσ, rfl⟩
    exact (displacement_zero_iff σ).2 (hall σ hσ)

theorem zero_lt_one : (0 : Rat) < 1 := by
  decide

theorem lt_trans {a b c : Rat} (hab : a < b) (hbc : b < c) : a < c := by
  have hle : a ≤ c := Rat.le_trans (Rat.le_of_lt hab) (Rat.le_of_lt hbc)
  have hne : a ≠ c := by
    intro h
    have hba : b < a := by
      rw [← h] at hbc
      exact hbc
    have heq : a = b := Rat.le_antisymm (Rat.le_of_lt hab) (Rat.le_of_lt hba)
    rw [heq] at hab
    exact Rat.lt_irrefl (a := b) hab
  exact Rat.lt_of_le_of_ne hle hne

theorem div_pos {a b : Rat} (ha : 0 < a) (hb : 0 < b) : 0 < a / b := by
  rw [Rat.div_def]
  exact Rat.mul_pos ha ((Rat.inv_pos).2 hb)

theorem no_uniform_positive_gap :
    ¬ ∃ ε : Rat, 0 < ε ∧ ∀ σ : Rat, (1 : Rat) / 2 < σ → ε ≤ D σ ((1 : Rat) / 2) := by
  intro h
  rcases h with ⟨ε, hε, hbound⟩
  have hden : (0 : Rat) < ε + 1 := by
    have hlt : ε + 0 < ε + 1 := (Rat.add_lt_add_left).2 zero_lt_one
    rw [Rat.add_zero] at hlt
    exact lt_trans hε hlt
  let δ : Rat := ε / (ε + 1)
  have hδpos : 0 < δ := div_pos hε hden
  have hδLtOne : δ < 1 := by
    rw [Rat.div_lt_iff' hden, Rat.mul_one]
    have hlt : ε + 0 < ε + 1 := (Rat.add_lt_add_left).2 zero_lt_one
    rw [Rat.add_zero] at hlt
    exact hlt
  have hδLtε : δ < ε := by
    rw [Rat.div_lt_iff' hden]
    have hsq : 0 < ε * ε := Rat.mul_pos hε hε
    have hlt : ε + 0 < ε + ε * ε := (Rat.add_lt_add_left).2 hsq
    rw [Rat.add_zero] at hlt
    have heq : ε + ε * ε = (ε + 1) * ε := by
      rw [Rat.add_mul, Rat.one_mul, Rat.add_comm]
    rw [heq] at hlt
    exact hlt
  have hδsq : δ * δ < δ := by
    have hmul : δ * δ < δ * 1 := Rat.mul_lt_mul_of_pos_left hδLtOne hδpos
    rw [Rat.mul_one] at hmul
    exact hmul
  have hSqLt : δ * δ < ε := lt_trans hδsq hδLtε
  let σ : Rat := (1 : Rat) / 2 + δ
  have hσ : (1 : Rat) / 2 < σ := by
    have hlt : (1 : Rat) / 2 + 0 < (1 : Rat) / 2 + δ := (Rat.add_lt_add_left).2 hδpos
    rw [Rat.add_zero] at hlt
    exact hlt
  have hD : D σ ((1 : Rat) / 2) = δ * δ := by
    unfold D
    rw [Lean.Grind.Semiring.pow_two]
    have hsub : σ - (1 : Rat) / 2 = δ := by
      unfold σ
      rw [Rat.sub_eq_add_neg, Rat.add_assoc, Rat.add_comm δ (-((1 : Rat) / 2)),
        ← Rat.add_assoc, Rat.add_neg_cancel, Rat.zero_add]
    rw [hsub]
  have hfail : D σ ((1 : Rat) / 2) < ε := by
    rw [hD]
    exact hSqLt
  exact (Rat.not_le.mpr hfail) (hbound σ hσ)

theorem chi4_residue_sum : chi4 1 + chi4 2 + chi4 3 + chi4 4 = 0 := by
  decide

theorem principal_mod_eight_sum :
    principal 8 1 + principal 8 2 + principal 8 3 + principal 8 4 +
        principal 8 5 + principal 8 6 + principal 8 7 + principal 8 8 = 4 := by
  decide

theorem principal_mod_two_euler_marker :
    principal 2 2 = 0 ∧ principal 2 1 = 1 ∧ principal 1 2 = 1 := by
  decide

theorem finite_euler_factor_nonzero : (1 : Rat) - (1 : Rat) / 2 ≠ 0 := by
  with_unfolding_all decide

theorem conjugate_character_differs :
    Gauss.conj gaussI = ⟨0, -1⟩ ∧
      Gauss.conj gaussI ≠ gaussI ∧
      Gauss.mul gaussI gaussI = ⟨-1, 0⟩ ∧
      Gauss.mul (Gauss.mul gaussI gaussI) gaussI = ⟨0, -1⟩ := by
  decide

theorem chi4_prime_sum_to_twenty : chi4PrimeSumTo 20 = -1 := by
  decide

#eval controlReport
#eval truncationReport

#print axioms truncated_sub_is_not_D
#print axioms on_line_displacement_total
#print axioms off_line_displacement_total
#print axioms both_pairs_have_mean_half
#print axioms off_pair_is_reflection_closed
#print axioms cycle_readouts_at_conductor_eight
#print axioms same_flags_do_not_determine_readout
#print axioms reflection_mean_countermodel
#print axioms strip_zero_inequality_countermodel
#print axioms quantity_separates_both_controls
#print axioms falseStripZero_fails
#print axioms mul_self_nonneg
#print axioms mul_self_eq_zero
#print axioms sub_eq_zero
#print axioms displacement_zero_iff
#print axioms half_lt_not_Z
#print axioms half_sub_half
#print axioms sub_sub_comm
#print axioms reflect_shift
#print axioms square_neg
#print axioms reflection_preserves_displacement
#print axioms d_nonneg
#print axioms add_eq_zero_of_nonneg
#print axioms sum_nonneg
#print axioms sum_eq_zero_iff
#print axioms map_d_nonneg
#print axioms total_zero_iff_all_on_line
#print axioms zero_lt_one
#print axioms lt_trans
#print axioms div_pos
#print axioms no_uniform_positive_gap
#print axioms chi4_residue_sum
#print axioms principal_mod_eight_sum
#print axioms principal_mod_two_euler_marker
#print axioms finite_euler_factor_nonzero
#print axioms conjugate_character_differs
#print axioms chi4_prime_sum_to_twenty

end GRH.DirichletC0
