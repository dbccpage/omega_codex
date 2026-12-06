import Init

set_option autoImplicit false

/-!
# Rational displacement and finite Dirichlet controls

At degree zero, a record carries either supplied rational coordinates or a
choice between two cycle models at a supplied scale. At `s = 3/4` the
geometric scale is `16^s = 8`. The input to `quantity` contains no Dirichlet
character, conductor, complex zero or proof that any input is a zero.
The shared flags omit the choice of numerator.

The squared displacement vanishes exactly at `1/2`. Its sum on a finite
list vanishes exactly when every entry is `1/2`. Reflection preserves each
square. No positive rational lower bound works on the whole right half-line.

Separately, `residueSum` evaluates a supplied arithmetic function on a
complete period. At modulus four it distinguishes the nonprincipal and
principal functions. For each cutoff the absolute unweighted sign sum
over prime powers is at most the number of odd prime powers.
The estimate on the von Mangoldt weighted sum and the implication for
actual complex Dirichlet zeros remain open in this route. See DIRICHLET_C0.md.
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

def cycleKeep (scale : Rat) : Rat := (1 - (8 : Rat) / scale) / (1 - (16 : Rat) / scale)

def cycleDrop (scale : Rat) : Rat := 1 / (1 - (16 : Rat) / scale)

/-- The two observations retained in the cycle control. -/
structure FlagPair where
  exactRecovery : Bool
  costPreservingReversal : Bool

/-- Both choices of numerator retain the same two flags. -/
def cycleFlags (_keepNumerator : Bool) : FlagPair := ⟨true, true⟩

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

/-- Sum over the representatives 1 through q of a supplied period. -/
def residueSum (q : Nat) (χ : Nat → Int) : Int := ((List.range' 1 q).map χ).sum

inductive Record where
  | displacement (points : List Rat)
  | cycle (keepNumerator : Bool) (scale : Rat)

def quantity : Record → Rat
  | Record.displacement ts => totalSqDisp ts
  | Record.cycle true scale => cycleKeep scale
  | Record.cycle false scale => cycleDrop scale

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

def smallestFactor (n d fuel : Nat) : Nat :=
  match fuel with
  | 0 => n
  | fuel + 1 =>
    if d * d > n then n
    else if n % d = 0 then d
    else smallestFactor n (d + 1) fuel

def purePower (p n fuel : Nat) : Bool :=
  match fuel with
  | 0 => false
  | fuel + 1 =>
    if n = 1 then true
    else if p ≤ 1 then false
    else if n % p = 0 then purePower p (n / p) fuel
    else false

def isPrimePower (n : Nat) : Bool :=
  if n ≤ 1 then false
  else
    let p := smallestFactor n 2 n
    purePower p n n

def chi4PrimePowerTerm (n : Nat) : Int :=
  if isPrimePower n then chi4 n else 0

def chi4OnPrimePowers : Nat → Int
  | 0 => 0
  | n + 1 => chi4OnPrimePowers n + chi4PrimePowerTerm (n + 1)

def oddPrimePowerCount : Nat → Nat
  | 0 => 0
  | n + 1 =>
    oddPrimePowerCount n +
      if isPrimePower (n + 1) && (n + 1) % 2 = 1 then 1 else 0

def controlReport : String :=
  s!"displacement {quantity (.displacement onLinePair)} {quantity (.displacement offLinePair)} " ++
    s!"readouts {quantity (.cycle true 8)} {quantity (.cycle false 8)}"

def truncationReport : String :=
  s!"truncatedNat {(49 : Nat) - 56} detector {DNat 49 56}"

def lambdaReport : String :=
  s!"signed={chi4OnPrimePowers 30} count={oddPrimePowerCount 30} primeTo20={chi4PrimeSumTo 20} powerTo20={chi4OnPrimePowers 20}"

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

theorem cycle_readouts_at_eight :
    quantity (Record.cycle true (8 : Rat)) = 0 ∧
      quantity (Record.cycle false (8 : Rat)) = -1 := by
  unfold quantity cycleKeep cycleDrop
  with_unfolding_all decide

theorem same_flags_do_not_determine_readout :
    ¬ ∃ decode : FlagPair → Rat, ∀ keep : Bool,
      decode (cycleFlags keep) = quantity (.cycle keep 8) := by
  rintro ⟨decode, h⟩
  have collision : quantity (.cycle true 8) = quantity (.cycle false 8) :=
    (h true).symm.trans (h false)
  exact (by decide : (0 : Rat) ≠ -1)
    (cycle_readouts_at_eight.1.symm.trans (collision.trans cycle_readouts_at_eight.2))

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
    cycle_readouts_at_eight.1, cycle_readouts_at_eight.2⟩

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

theorem same_modulus_residue_control :
    residueSum 4 chi4 = 0 ∧ residueSum 4 (principal 4) = 2 := by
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

theorem chi4_even_zero (n : Nat) (h : n % 2 = 0) : chi4 n = 0 := by
  unfold chi4
  rw [if_pos h]

private theorem term_natAbs (n : Nat) :
    (chi4PrimePowerTerm n).natAbs = (if isPrimePower n && n % 2 = 1 then 1 else 0) := by
  cases hp : isPrimePower n with
  | false => simp [chi4PrimePowerTerm, hp]
  | true =>
    rcases Nat.mod_two_eq_zero_or_one n with he | ho
    · simp [chi4PrimePowerTerm, hp, chi4, he]
    · by_cases h : n % 4 = 1 <;> simp [chi4PrimePowerTerm, hp, chi4, ho, h]

theorem signed_within_majorant (x : Nat) :
    (chi4OnPrimePowers x).natAbs ≤ oddPrimePowerCount x := by
  induction x with
  | zero => exact Nat.le_refl 0
  | succ n ih =>
    calc
      _ ≤ (chi4OnPrimePowers n).natAbs + (chi4PrimePowerTerm (n + 1)).natAbs :=
        Int.natAbs_add_le _ _
      _ ≤ oddPrimePowerCount n + (chi4PrimePowerTerm (n + 1)).natAbs :=
        Nat.add_le_add_right ih _
      _ = oddPrimePowerCount (n + 1) := by rw [term_natAbs, oddPrimePowerCount]

theorem signed_within_majorant_at_thirty :
    (chi4OnPrimePowers 30).natAbs ≤ oddPrimePowerCount 30 :=
  signed_within_majorant 30

theorem prime_power_checkpoints :
    chi4OnPrimePowers 20 = 0 ∧ chi4OnPrimePowers 30 = 0 ∧ oddPrimePowerCount 30 = 12 := by
  decide

theorem counting_majorant_exceeds_square_root :
    oddPrimePowerCount 30 * oddPrimePowerCount 30 > 30 := by
  decide

theorem prime_sum_differs_from_prime_power_sum :
    chi4PrimeSumTo 20 ≠ chi4OnPrimePowers 20 := by
  decide

/-- Public one-line identity for rational real parts. Not the Dirichlet strip. -/
theorem shirt_identity (σ : Rat) :
    Z (D σ ((1 : Rat) / 2)) ↔ σ = (1 : Rat) / 2 :=
  displacement_zero_iff σ

/-- The prime 2 has composite square 4. -/
theorem four_is_square_of_prime_two :
    isPrime 2 = true ∧ isPrime 4 = false ∧ 2 * 2 = 4 := by
  decide

/-- Five rational coordinates. Four sit on 1/2. One sits at 3/4.
The total is the same off-line displacement 1/16. Length does not remove it. -/
def fiveRealParts : List Rat :=
  [(1 : Rat) / 2, (1 : Rat) / 2, (1 : Rat) / 2, (1 : Rat) / 2, (3 : Rat) / 4]

theorem five_coordinates_repeat_the_obstruction :
    totalSqDisp fiveRealParts = (1 : Rat) / 16 ∧ ¬ Z (totalSqDisp fiveRealParts) := by
  unfold fiveRealParts totalSqDisp D Z
  with_unfolding_all decide

#eval controlReport
#eval truncationReport
#eval lambdaReport

#print axioms truncated_sub_is_not_D
#print axioms on_line_displacement_total
#print axioms off_line_displacement_total
#print axioms both_pairs_have_mean_half
#print axioms off_pair_is_reflection_closed
#print axioms cycle_readouts_at_eight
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
#print axioms same_modulus_residue_control
#print axioms principal_mod_eight_sum
#print axioms principal_mod_two_euler_marker
#print axioms finite_euler_factor_nonzero
#print axioms conjugate_character_differs
#print axioms chi4_prime_sum_to_twenty
#print axioms chi4_even_zero
#print axioms signed_within_majorant
#print axioms signed_within_majorant_at_thirty
#print axioms prime_power_checkpoints
#print axioms counting_majorant_exceeds_square_root
#print axioms prime_sum_differs_from_prime_power_sum
#print axioms shirt_identity
#print axioms four_is_square_of_prime_two
#print axioms five_coordinates_repeat_the_obstruction

end GRH.DirichletC0
