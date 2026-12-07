import Init

set_option autoImplicit false

/-!
# A weighted rival at audit height 2

`rivalFactor p` is `1` for `p ≤ 2` and `1 / 2^p` for `p > 2`. Through height 2 it
matches the genuine multiplier `1`. Both are positive at the primes `2` and `3`,
both sit under the ceiling `1` (cleared as `1 ≤ 2^p`), and every Nat weight has
interval-additive prefixes. The denominator-cleared series
`pairSum N ≤ 2^(N+1)` is `∑_{m=1}^{N} m/2^m ≤ 2`. The tail after height 2 is the
ratio `(H+2)/2^H`, and `tail_unit_at_height` says that ratio equals 1. The head
prime is multiplied by `rivalFactor`, which equals 1 at that prime. Their sum is
the majorant. Subtracting a center from that majorant gives an upper bound on the centered sum. For every `m ≥ 1`
and every constant `C` the defect from the majorant beats `C x^{(m-1)/m}`. At the
prime `3 > 2` the rival multiplier is `1/8`, so the divisor identity fails for
every nonzero formal logarithm. This refutes an inference from the shared
reports. It is not a bound on the genuine primes.
-/

namespace GRH.RivalWitness

def auditHeight : Nat := 2

def headPrime : Nat := 2

def rivalFactor (p : Nat) : Rat :=
  if p ≤ auditHeight then 1 else (1 : Rat) / (2 ^ p)

def genuineFactor (_p : Nat) : Rat := 1

theorem factor_agrees_through_height (p : Nat) (hp : p ≤ auditHeight) :
    rivalFactor p = genuineFactor p := by
  unfold rivalFactor genuineFactor
  rw [if_pos hp]

theorem factor_tail (p : Nat) (hp : auditHeight < p) :
    rivalFactor p = (1 : Rat) / (2 ^ p) := by
  unfold rivalFactor
  rw [if_neg (Nat.not_le.mpr hp)]

theorem factor_two_pos : (0 : Rat) < rivalFactor 2 := by
  unfold rivalFactor auditHeight
  rw [if_pos (by decide : 2 ≤ 2)]
  decide

theorem rat_two_pow_three : (2 : Rat) ^ 3 = 8 := by
  exact_mod_cast (show (2 : Nat) ^ 3 = 8 by decide)

theorem factor_three_pos : (0 : Rat) < rivalFactor 3 := by
  have h := factor_tail 3 (by decide : auditHeight < 3)
  rw [h, rat_two_pow_three]
  grind

theorem factor_two_le : rivalFactor 2 ≤ 1 := by
  unfold rivalFactor auditHeight
  rw [if_pos (by decide : 2 ≤ 2)]
  exact Rat.le_refl

theorem factor_three_le : rivalFactor 3 ≤ 1 := by
  have h := factor_tail 3 (by decide : auditHeight < 3)
  rw [h, rat_two_pow_three]
  grind

theorem one_le_two_pow : ∀ p, 1 ≤ 2 ^ p
  | 0 => by decide
  | p + 1 => by
      have ih := one_le_two_pow p
      have hmul : 2 ^ p * 1 ≤ 2 ^ p * 2 := Nat.mul_le_mul_left _ (by decide : 1 ≤ 2)
      rw [Nat.mul_one] at hmul
      calc
        1 ≤ 2 ^ p := ih
        _ ≤ 2 ^ p * 2 := hmul
        _ = 2 ^ (p + 1) := (Nat.pow_succ 2 p).symm

def pairSum : Nat → Nat
  | 0 => 0
  | N + 1 => 2 * pairSum N + (N + 1)

theorem pairSum_closed : ∀ N, pairSum N + (N + 2) = 2 ^ (N + 1) := by
  intro N
  induction N with
  | zero => decide
  | succ N ih =>
    show (2 * pairSum N + (N + 1)) + ((N + 1) + 2) = 2 ^ (N + 2)
    have hjoin : (2 * pairSum N + (N + 1)) + ((N + 1) + 2) =
        2 * (pairSum N + (N + 2)) := by omega
    rw [hjoin, ih]
    rw [Nat.mul_comm]
    exact (Nat.pow_succ 2 (N + 1)).symm

theorem pair_exact (N : Nat) : pairSum N = 2 ^ (N + 1) - (N + 2) := by
  have hcl := pairSum_closed N
  have hcancel : pairSum N + (N + 2) - (N + 2) = pairSum N := Nat.add_sub_cancel _ _
  calc
    pairSum N = pairSum N + (N + 2) - (N + 2) := hcancel.symm
    _ = 2 ^ (N + 1) - (N + 2) := by rw [hcl]

theorem index_le_pow : ∀ N, 2 ≤ N → N + 2 ≤ 2 ^ N
  | 0, h => absurd h (by decide)
  | 1, h => absurd h (by decide)
  | 2, _ => by decide
  | n + 3, _ => by
      have ih := index_le_pow (n + 2) (by omega)
      have hstep : (n + 3) + 2 ≤ 2 * ((n + 2) + 2) := by omega
      have hmul : 2 * ((n + 2) + 2) ≤ 2 * 2 ^ (n + 2) := Nat.mul_le_mul_left 2 ih
      have hpow : 2 * 2 ^ (n + 2) = 2 ^ (n + 3) := by
        rw [Nat.mul_comm]
        exact (Nat.pow_succ 2 (n + 2)).symm
      exact Nat.le_trans (Nat.le_trans hstep hmul) (Nat.le_of_eq hpow)

/-- Cleared head `1·2^{N-1} + 2·2^{N-2} = 2^N`, so `∑_{m=1}^{2} m/2^m = 1`. -/
theorem head_is_pow (N : Nat) (hN : 2 ≤ N) :
    2 ^ (N - 1) + 2 * 2 ^ (N - 2) = 2 ^ N := by
  have h1 : N - 1 = (N - 2) + 1 := by omega
  have hp : 2 ^ (N - 1) = 2 ^ (N - 2) * 2 := by
    rw [h1]
    exact Nat.pow_succ 2 (N - 2)
  have hcomm : 2 ^ (N - 2) * 2 = 2 * 2 ^ (N - 2) := Nat.mul_comm _ _
  have hsum : 2 ^ (N - 1) + 2 * 2 ^ (N - 2) = 2 * 2 ^ (N - 2) + 2 * 2 ^ (N - 2) := by
    rw [hp, hcomm]
  have hfour : 2 * 2 ^ (N - 2) + 2 * 2 ^ (N - 2) = 4 * 2 ^ (N - 2) := by
    have hdist : (2 + 2) * 2 ^ (N - 2) = 2 * 2 ^ (N - 2) + 2 * 2 ^ (N - 2) :=
      Nat.add_mul 2 2 (2 ^ (N - 2))
    have h22 : 2 + 2 = 4 := by decide
    rw [h22] at hdist
    exact hdist.symm
  have hpow2 : 4 * 2 ^ (N - 2) = 2 ^ 2 * 2 ^ (N - 2) := by
    have h4 : (4 : Nat) = 2 ^ 2 := by decide
    rw [h4]
  have hadd : 2 ^ 2 * 2 ^ (N - 2) = 2 ^ (2 + (N - 2)) := (Nat.pow_add 2 2 (N - 2)).symm
  have hidx : 2 + (N - 2) = N := by omega
  rw [hsum, hfour, hpow2, hadd, hidx]

/-- Cleared tail `∑_{m=3}^{N} m·2^{N-m} = 2^N - (N+2)`. Dividing by `2^N` gives
`1 - (N+2)/2^N`, the partial tail after height 2. -/
theorem tail_cleared (N : Nat) (hN : 2 ≤ N) :
    pairSum N - 2 ^ N = 2 ^ N - (N + 2) := by
  have hexact := pair_exact N
  have hle := index_le_pow N hN
  have hpow : 2 ^ (N + 1) = 2 * 2 ^ N := by
    calc
      2 ^ (N + 1) = 2 ^ N * 2 := Nat.pow_succ 2 N
      _ = 2 * 2 ^ N := Nat.mul_comm _ _
  rw [hexact, hpow]
  omega

theorem tail_within_pow (N : Nat) (hN : 2 ≤ N) : pairSum N - 2 ^ N ≤ 2 ^ N := by
  have h := tail_cleared N hN
  have hle := index_le_pow N hN
  omega

/-- At height 2 the formula `(H+2)/2^H` equals 1. -/
theorem tail_unit_at_height : auditHeight + 2 = 2 ^ auditHeight := by decide

theorem tail_quot_one : (auditHeight + 2) / 2 ^ auditHeight = 1 := by
  rw [tail_unit_at_height]
  exact Nat.div_eq_of_eq_mul_right (Nat.two_pow_pos _) (Nat.one_mul _).symm

/-- Head weight: the prime at height times its rival factor. -/
def headContribution : Rat := (headPrime : Rat) * rivalFactor headPrime

/-- Cleared tail `(H+2)/2^H`. -/
def tailContribution : Rat :=
  ((auditHeight + 2 : Nat) : Rat) / ((2 ^ auditHeight : Nat) : Rat)

/-- Prime-only majorant: head factor plus the cleared tail. -/
def rivalMajorant : Rat := headContribution + tailContribution

/-- The same sum in `Nat`, using the quotient proved by `tail_quot_one`. -/
def rivalMajorantNat : Nat := headPrime + (auditHeight + 2) / 2 ^ auditHeight

theorem head_from_factor : headContribution = (headPrime : Rat) := by
  unfold headContribution rivalFactor auditHeight headPrime
  rw [if_pos (by decide : 2 ≤ 2)]
  grind

theorem tail_from_unit : tailContribution = 1 := by
  unfold tailContribution auditHeight
  have hnum : ((2 + 2 : Nat) : Rat) = 4 := by exact_mod_cast (show (2 + 2 : Nat) = 4 by decide)
  rw [hnum]
  grind

theorem majorant_value : rivalMajorant = (headPrime : Rat) + 1 := by
  unfold rivalMajorant
  rw [head_from_factor, tail_from_unit]

theorem majorant_nat_value : rivalMajorantNat = headPrime + 1 := by
  unfold rivalMajorantNat
  rw [tail_quot_one]

theorem centered_shift (x : Rat) : rivalMajorant - x = -(x - rivalMajorant) := by
  have hhead : (headPrime : Rat) + 1 = 3 := by unfold headPrime; grind
  rw [majorant_value, hhead]
  grind

theorem envelope_cleared (N : Nat) : pairSum N ≤ 2 ^ (N + 1) := by
  have h := pairSum_closed N
  omega

theorem defect_beats_root_power (m C : Nat) (hm : 1 ≤ m) :
    ∃ x, rivalMajorantNat < x ∧ (x - rivalMajorantNat) ^ m > C * x ^ (m - 1) := by
  have hB := majorant_nat_value
  rw [hB]
  cases hgap : m - 1 with
  | zero =>
    have hm1 : m = 1 := by omega
    refine ⟨headPrime + 2 + C, ?_, ?_⟩
    · unfold headPrime
      omega
    · have hx : (headPrime + 2 + C) - (headPrime + 1) = C + 1 := by
        unfold headPrime
        omega
      rw [hm1, hx, Nat.pow_one, Nat.pow_zero, Nat.mul_one]
      omega
  | succ e =>
    have hm2 : m = e + 2 := by omega
    let k : Nat := C * 2 ^ (e + 1) + (headPrime + 1)
    let x : Nat := (headPrime + 1) + k
    refine ⟨x, ?_, ?_⟩
    · dsimp [x, k]
      unfold headPrime
      omega
    · have hxk : x - (headPrime + 1) = k := by
        dsimp [x]
        unfold headPrime
        omega
      have hle : (headPrime + 1) + k ≤ 2 * k := by
        dsimp [k]
        unfold headPrime
        omega
      have hpow : ((headPrime + 1) + k) ^ (e + 1) ≤ (2 * k) ^ (e + 1) :=
        Nat.pow_le_pow_left hle _
      have hmul : (2 * k) ^ (e + 1) = 2 ^ (e + 1) * k ^ (e + 1) := by rw [Nat.mul_pow]
      have hkpos : 0 < k := by
        dsimp [k]
        unfold headPrime
        omega
      have hexp : 0 < k ^ (e + 1) := Nat.pow_pos hkpos
      have hstrict : C * 2 ^ (e + 1) < k := by
        dsimp [k]
        unfold headPrime
        omega
      have hcross : C * 2 ^ (e + 1) * k ^ (e + 1) < k * k ^ (e + 1) :=
        Nat.mul_lt_mul_of_pos_right hstrict hexp
      have hkpow : k ^ (e + 2) = k * k ^ (e + 1) := by
        have hshift : k ^ (e + 2) = k ^ (e + 1 + 1) := rfl
        calc
          k ^ (e + 2) = k ^ (e + 1 + 1) := hshift
          _ = k ^ (e + 1) * k := Nat.pow_succ k (e + 1)
          _ = k * k ^ (e + 1) := Nat.mul_comm _ _
      have hbound : C * ((headPrime + 1) + k) ^ (e + 1) ≤ C * (2 * k) ^ (e + 1) :=
        Nat.mul_le_mul_left _ hpow
      have hident : C * (2 * k) ^ (e + 1) = C * 2 ^ (e + 1) * k ^ (e + 1) := by
        rw [hmul, Nat.mul_assoc]
      have hlt : C * (2 * k) ^ (e + 1) < k ^ (e + 2) := by
        rw [hident, hkpow]
        exact hcross
      have hfinal : C * ((headPrime + 1) + k) ^ (e + 1) < k ^ (e + 2) :=
        Nat.lt_of_le_of_lt hbound hlt
      rw [hm2, hxk]
      have hxeq : x = (headPrime + 1) + k := rfl
      rw [hxeq]
      exact hfinal

theorem concrete_root_witness :
    (8 - rivalMajorantNat) ^ 2 > 1 * 8 ^ (2 - 1) := by
  rw [majorant_nat_value]
  unfold headPrime
  decide

def IsPrime (n : Nat) : Prop := 2 ≤ n ∧ ∀ d, d ∣ n → d = 1 ∨ d = n

theorem two_is_prime : IsPrime 2 := by
  refine ⟨by decide, ?_⟩
  intro d hd
  have hdle : d ≤ 2 := Nat.le_of_dvd (by decide) hd
  match d with
  | 0 =>
    exact absurd hd (by decide : ¬ 0 ∣ 2)
  | 1 =>
    left
    rfl
  | 2 =>
    right
    rfl
  | n + 3 =>
    omega

theorem three_is_prime : IsPrime 3 := by
  refine ⟨by decide, ?_⟩
  intro d hd
  have hdle : d ≤ 3 := Nat.le_of_dvd (by decide) hd
  match d with
  | 0 =>
    exact absurd hd (by decide : ¬ 0 ∣ 3)
  | 1 =>
    left
    rfl
  | 2 =>
    exact absurd hd (by decide : ¬ 2 ∣ 3)
  | 3 =>
    right
    rfl
  | n + 4 =>
    omega

theorem three_past_height : auditHeight < 3 := by decide

theorem exact_law_fails_at_three (log3 : Rat) (hlog : log3 ≠ 0) :
    rivalFactor 3 * log3 ≠ genuineFactor 3 * log3 := by
  have h := factor_tail 3 three_past_height
  unfold genuineFactor
  rw [h, rat_two_pow_three, Rat.one_mul]
  grind

def prefixSum (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => prefixSum f n + f (n + 1)

theorem prefix_mono (f : Nat → Nat) (a : Nat) : ∀ b, prefixSum f a ≤ prefixSum f (a + b) := by
  intro b
  induction b with
  | zero =>
    rw [Nat.add_zero]
    exact Nat.le_refl _
  | succ b ih =>
    have hstep : a + (b + 1) = (a + b) + 1 := by omega
    have heq : prefixSum f ((a + b) + 1) = prefixSum f (a + b) + f ((a + b) + 1) := rfl
    rw [hstep, heq]
    exact Nat.le_trans ih (Nat.le_add_right _ _)

theorem shared_interval_additivity (f : Nat → Nat) (a b : Nat) :
    prefixSum f a + (prefixSum f (a + b) - prefixSum f a) = prefixSum f (a + b) := by
  have hle := prefix_mono f a b
  calc
    prefixSum f a + (prefixSum f (a + b) - prefixSum f a)
        = (prefixSum f (a + b) - prefixSum f a) + prefixSum f a := Nat.add_comm _ _
    _ = prefixSum f (a + b) := Nat.sub_add_cancel hle

/-- Genuine integer slots at the primes 2 and 3. The rival head keeps only the slot at 2. -/
def genuineSlot : Nat → Nat
  | 2 => 2
  | 3 => 3
  | _ => 0

def headSlot : Nat → Nat
  | 2 => 2
  | _ => 0

theorem genuine_interval (a b : Nat) :
    prefixSum genuineSlot a + (prefixSum genuineSlot (a + b) - prefixSum genuineSlot a) =
      prefixSum genuineSlot (a + b) :=
  shared_interval_additivity genuineSlot a b

theorem head_interval (a b : Nat) :
    prefixSum headSlot a + (prefixSum headSlot (a + b) - prefixSum headSlot a) =
      prefixSum headSlot (a + b) :=
  shared_interval_additivity headSlot a b

theorem slots_agree_through_height :
    genuineSlot 0 = headSlot 0 ∧ genuineSlot 1 = headSlot 1 ∧ genuineSlot 2 = headSlot 2 := by
  repeat constructor
  all_goals rfl

theorem slots_split_past_height : genuineSlot 3 ≠ headSlot 3 := by
  have hg : genuineSlot 3 = 3 := rfl
  have hr : headSlot 3 = 0 := rfl
  rw [hg, hr]
  decide

theorem reports_match_and_law_splits (log3 : Rat) (hlog : log3 ≠ 0) :
    rivalFactor 2 = genuineFactor 2 ∧
      (0 : Rat) < rivalFactor 2 ∧
      (0 : Rat) < rivalFactor 3 ∧
      rivalFactor 2 ≤ 1 ∧
      rivalFactor 3 ≤ 1 ∧
      rivalFactor 3 * log3 ≠ genuineFactor 3 * log3 := by
  refine ⟨factor_agrees_through_height 2 (by decide), factor_two_pos, factor_three_pos,
    factor_two_le, factor_three_le, exact_law_fails_at_three log3 hlog⟩

/-- Numerator of the selected tail at cutoff k+2 and denominator 2^(k+2).
    The summand for a retained index n is n/2^n. -/
def selectedTail (keep : Nat → Bool) : Nat → Nat
  | 0 => 0
  | k + 1 => 2 * selectedTail keep k + (if keep (k+3) then k+3 else 0)

theorem selected_tail_budget (keep : Nat → Bool) (k : Nat) :
    selectedTail keep k + (k+4) ≤ 2^(k+2) := by
  induction k with
  | zero => change 0 + 4 ≤ 2^2; decide
  | succ k ih =>
    change 2 * selectedTail keep k + (if keep (k+3) then k+3 else 0) +
      (k+1+4) ≤ 2^((k+2)+1)
    rw [Nat.pow_succ]
    split <;> omega

/-- Including the head bound 2 gives a strict finite upper bound 3. -/
theorem selected_envelope_lt_three (keep : Nat → Bool) (k : Nat) :
    2 * 2^(k+2) + selectedTail keep k < 3 * 2^(k+2) := by
  have h := selected_tail_budget keep k
  omega

/-- At cutoff 8 the retained tail indices are 3, 5 and 7. -/
theorem selected_at_eight :
    2 * 2^8 + selectedTail (fun n => n == 3 || n == 5 || n == 7) 6 = 662 := by
  decide

end GRH.RivalWitness

#print axioms GRH.RivalWitness.selected_tail_budget
#print axioms GRH.RivalWitness.selected_envelope_lt_three
#print axioms GRH.RivalWitness.selected_at_eight

#print axioms GRH.RivalWitness.factor_agrees_through_height
#print axioms GRH.RivalWitness.factor_tail
#print axioms GRH.RivalWitness.rat_two_pow_three
#print axioms GRH.RivalWitness.prefix_mono
#print axioms GRH.RivalWitness.three_past_height
#print axioms GRH.RivalWitness.factor_two_pos
#print axioms GRH.RivalWitness.factor_three_pos
#print axioms GRH.RivalWitness.factor_two_le
#print axioms GRH.RivalWitness.factor_three_le
#print axioms GRH.RivalWitness.one_le_two_pow
#print axioms GRH.RivalWitness.pairSum_closed
#print axioms GRH.RivalWitness.pair_exact
#print axioms GRH.RivalWitness.index_le_pow
#print axioms GRH.RivalWitness.head_is_pow
#print axioms GRH.RivalWitness.tail_cleared
#print axioms GRH.RivalWitness.tail_within_pow
#print axioms GRH.RivalWitness.tail_unit_at_height
#print axioms GRH.RivalWitness.tail_quot_one
#print axioms GRH.RivalWitness.head_from_factor
#print axioms GRH.RivalWitness.tail_from_unit
#print axioms GRH.RivalWitness.majorant_value
#print axioms GRH.RivalWitness.majorant_nat_value
#print axioms GRH.RivalWitness.centered_shift
#print axioms GRH.RivalWitness.envelope_cleared
#print axioms GRH.RivalWitness.defect_beats_root_power
#print axioms GRH.RivalWitness.concrete_root_witness
#print axioms GRH.RivalWitness.two_is_prime
#print axioms GRH.RivalWitness.three_is_prime
#print axioms GRH.RivalWitness.exact_law_fails_at_three
#print axioms GRH.RivalWitness.shared_interval_additivity
#print axioms GRH.RivalWitness.genuine_interval
#print axioms GRH.RivalWitness.head_interval
#print axioms GRH.RivalWitness.slots_agree_through_height
#print axioms GRH.RivalWitness.slots_split_past_height
#print axioms GRH.RivalWitness.reports_match_and_law_splits

#eval IO.println s!"H={GRH.RivalWitness.auditHeight} agreement_through_H factor2={GRH.RivalWitness.rivalFactor 2} genuine2={GRH.RivalWitness.genuineFactor 2} prefix2_genuine={GRH.RivalWitness.prefixSum GRH.RivalWitness.genuineSlot 2} prefix2_head={GRH.RivalWitness.prefixSum GRH.RivalWitness.headSlot 2} tail_numerator={GRH.RivalWitness.auditHeight + 2} tail_denominator={2 ^ GRH.RivalWitness.auditHeight} pairSum4={GRH.RivalWitness.pairSum 4} head_cleared_4={2 ^ 4} tail_cleared_4={GRH.RivalWitness.pairSum 4 - 2 ^ 4} tail_formula_4={2 ^ 4 - (4 + 2)} head_contribution={GRH.RivalWitness.headContribution} tail_contribution={GRH.RivalWitness.tailContribution} majorant={GRH.RivalWitness.rivalMajorant} majorant_nat={GRH.RivalWitness.rivalMajorantNat} envelope_minus_8={GRH.RivalWitness.rivalMajorant - (8 : Rat)} envelope_shift={-((8 : Rat) - GRH.RivalWitness.rivalMajorant)} prime_past_H=3 factor3={GRH.RivalWitness.rivalFactor 3} genuine3={GRH.RivalWitness.genuineFactor 3} exact_law_fails law_left={GRH.RivalWitness.rivalFactor 3 * (3 : Rat)} law_right={GRH.RivalWitness.genuineFactor 3 * (3 : Rat)} prefix3_genuine={GRH.RivalWitness.prefixSum GRH.RivalWitness.genuineSlot 3} prefix3_head={GRH.RivalWitness.prefixSum GRH.RivalWitness.headSlot 3} concrete_defect={(8 - GRH.RivalWitness.rivalMajorantNat) ^ 2} concrete_bound={1 * (8 : Nat) ^ 1}"
