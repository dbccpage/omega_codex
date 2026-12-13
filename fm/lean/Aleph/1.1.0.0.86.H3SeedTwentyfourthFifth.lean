/-!
Absorbed from `fm/lean/AnomalonCosmos/WitnessedDifference/H3SeedTwentyfourthFifth.lean` at `4d1e6e58264779eabeadda9fa27fa1a9e8c8d2f4`.
Declarations keep their statements. Imports of retired modules name the current owner.
-/

/-!
# Seeds twenty-fourth and twenty-fifth: unread modules, reading C-I3, and the rank

Source, read only: H3V7N5QF at `e38945d146faaa2c60dcae96cb6b6c6c5123bf38`.
* Twenty-fourth `lean4_core/Twentyfourth/Map.lean`, `Record.lean`, `Rename.lean`,
  `Swap.lean`. Reading C-I3 is `ID_NEVER` in `code/twentyfourth/changes.py`: the merged
  term is never filled, and a term that was not identified keeps its mark.
  Paper quote (`paper/twentyfourth/paper.md`): "C-I2 (filled only when both were)
  and C-I3 (never filled)".
* Twenty-fifth `lean4_core/Twentyfifth/Map.lean`, `Record.lean`, `Rename.lean`.
  Paper D7 (`paper/twentyfifth/paper.md`): a set of filled triples "decides exactly
  when the sums around the filled triples have rank `C(n − 1, 2) = C(n, 2) − (n − 1)`"
  on excesses with every loop and every two-way sum zero.
* The series `1, 4, 18, 44, 92, 170` is the twenty-second reading note
  (`research/twentysecond/reading_the_seed.md`). The same paragraph prints
  `c₂(t) = 4t(t² + 2)/3 + [t even]·t`. That expression is `noteFormula`.

No import. Each proof is closed. No added axiom.
DER-148 (`FilledMarkCost`) already has filled-mark cost and told-iff; they are not restated.
DER-98 (`TriangleBlindness`) already has blindness and cone deciding sets on general
integer tables; they are not restated. The rank here is only the zero-loop antisymmetric
quotient those tables reduce to once loops and two-way sums are zero.

Layers. Each theorem below is one layer, named on the declaration.
* Formal distinction: the two-term count, the record witnesses, the exchange, renaming,
  the maps, and the three identification readings.
* Structural obstruction: the rank minimum.

Lower bound. Task: decide whether a zero-loop antisymmetric excess on `n` terms is an
exact gradient, using only the sums around a family of triples. Comparison class: families
of ordered triples of distinct terms below `n`. Cost: the rank of those around-sums on the
quotient by gradients. That rank is at most `C(n − 1, 2)`, and a family decides if and only
if the rank equals `C(n − 1, 2)`. The cone through term `0` attains it. Any cone with one
triple removed does not.
-/

namespace WitnessedDifference.H3SeedTwentyfourthFifth

/-! ## Counting -/

def choose2 : Nat → Nat
  | 0 => 0
  | n + 1 => choose2 n + n

/-- Layer: formal distinction. `2 · C(n, 2) = n · (n − 1)`. -/
theorem choose2_double (n : Nat) : 2 * choose2 n = n * (n - 1) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [choose2, Nat.mul_add, ih]
    cases n with
    | zero => rfl
    | succ m =>
      rw [Nat.add_sub_cancel, Nat.add_sub_cancel, Nat.mul_comm (m + 1) m, ← Nat.add_mul]

def belowCount : Nat → (Nat → Bool) → Nat
  | 0, _ => 0
  | i + 1, p => belowCount i p + if p i = true then 1 else 0

theorem belowCount_pos (n : Nat) : belowCount n (fun x => decide (0 < x)) = n - 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [belowCount, ih]
    by_cases h : 0 < n
    · rw [decide_eq_true_iff.mpr h, if_pos rfl]
      omega
    · have hn : n = 0 := by omega
      rw [hn]
      rfl

/-- Pairs `0 < x < y < n`: the pairs below `n`, plus one new pair for each positive
index below the new top term. -/
def pairCount : Nat → Nat
  | 0 => 0
  | n + 1 => pairCount n + belowCount n (fun x => decide (0 < x))

/-- Layer: formal distinction. The listing equals `C(n − 1, 2)`. -/
theorem pairCount_eq (n : Nat) : pairCount n = choose2 (n - 1) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pairCount, ih, belowCount_pos]
    cases n with
    | zero => rfl
    | succ m =>
      rfl

/-! ### Two-term orbits

`ways d t` counts integer `d`-tuples of L1 norm `t` by the value of one coordinate.
`fixedSwap t` counts the tuples fixed by `(a,b,c,d) ↦ (d,c,b,a)`.
`twoTermOrbits t = (ways 4 t + fixedSwap t) / 2` is the number of orbits.
`noteFormula` is the closed form printed in the reading note. Neither definition is a list.
-/

def sumThrough (f : Nat → Nat) : Nat → Nat
  | 0 => f 0
  | t + 1 => sumThrough f t + f (t + 1)

def ways : Nat → Nat → Nat
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | _ + 1, 0 => 1
  | d + 1, t + 1 => ways d (t + 1) + 2 * sumThrough (ways d) t

def fixedSwap (t : Nat) : Nat :=
  if t % 2 = 1 then 0 else ways 2 (t / 2)

def twoTermOrbits (t : Nat) : Nat := (ways 4 t + fixedSwap t) / 2

def noteFormula (t : Nat) : Nat :=
  if t = 0 then 1 else 4 * t * (t * t + 2) / 3 + if t % 2 = 0 then t else 0

theorem sumThrough_ways0 (t : Nat) : sumThrough (ways 0) t = 1 := by
  induction t with
  | zero => rfl
  | succ t ih => rw [sumThrough, ih, ways]

theorem ways1 (t : Nat) : ways 1 t = if t = 0 then 1 else 2 := by
  cases t with
  | zero => rfl
  | succ t =>
    rw [ways, ways, sumThrough_ways0, Nat.zero_add, if_neg (Nat.succ_ne_zero t)]

theorem sumThrough_ways1 (t : Nat) : sumThrough (ways 1) t = 1 + 2 * t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [sumThrough, ih, ways1, if_neg (Nat.succ_ne_zero t)]
    omega

theorem ways2_succ (t : Nat) : ways 2 (t + 1) = 4 * (t + 1) := by
  rw [ways, ways1, sumThrough_ways1, if_neg (Nat.succ_ne_zero t)]
  omega

theorem ways2_of_pos {m : Nat} (hm : 0 < m) : ways 2 m = 4 * m := by
  cases m with
  | zero => omega
  | succ m => exact ways2_succ m

theorem sumThrough_ways2 (t : Nat) : sumThrough (ways 2) t = 1 + 2 * t * (t + 1) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [sumThrough, ih, ways2_succ]
    have s : t + 1 + 1 = t + 2 := by omega
    have bump : 2 * t * (t + 1) + 4 * (t + 1) = 2 * (t + 1) * (t + 2) := by
      calc
        2 * t * (t + 1) + 4 * (t + 1) = (2 * t + 4) * (t + 1) := by rw [← Nat.add_mul]
        _ = (2 * (t + 2)) * (t + 1) := by
          have : 2 * t + 4 = 2 * (t + 2) := by
            rw [show (4 : Nat) = 2 * 2 from rfl, ← Nat.mul_add]
          rw [this]
        _ = 2 * ((t + 2) * (t + 1)) := by rw [Nat.mul_assoc]
        _ = 2 * ((t + 1) * (t + 2)) := by rw [Nat.mul_comm (t + 2)]
        _ = 2 * (t + 1) * (t + 2) := by rw [← Nat.mul_assoc]
    calc
      1 + 2 * t * (t + 1) + 4 * (t + 1) = 1 + (2 * t * (t + 1) + 4 * (t + 1)) := by rw [Nat.add_assoc]
      _ = 1 + 2 * (t + 1) * (t + 2) := by rw [bump]
      _ = 1 + 2 * (t + 1) * (t + 1 + 1) := by rw [← s]

theorem ways3_succ (t : Nat) : ways 3 (t + 1) = 4 * (t + 1) * (t + 1) + 2 := by
  rw [ways, ways2_succ, sumThrough_ways2]
  have distrib : 2 * (1 + 2 * t * (t + 1)) = 2 + 2 * (2 * t * (t + 1)) := by
    rw [Nat.mul_add, Nat.mul_one]
  have coeff : 2 * (2 * t * (t + 1)) = 4 * (t * (t + 1)) := by
    have : 2 * ((2 * t) * (t + 1)) = (2 * 2) * (t * (t + 1)) := by ac_rfl
    simpa [Nat.mul_assoc] using this
  have step1 : 4 * (t + 1) + 2 * (1 + 2 * t * (t + 1))
      = 4 * (t + 1) + 2 + 4 * (t * (t + 1)) := by
    rw [distrib, coeff, Nat.add_assoc]
  have move : 4 * (t + 1) + 2 + 4 * (t * (t + 1))
      = 2 + (4 * (t + 1) + 4 * (t * (t + 1))) := by
    ac_rfl
  have factor : 4 * (t + 1) + 4 * (t * (t + 1)) = 4 * ((t + 1) + t * (t + 1)) :=
    (Nat.mul_add 4 (t + 1) (t * (t + 1))).symm
  have inside : (t + 1) + t * (t + 1) = (t + 1) * (t + 1) := by
    rw [Nat.mul_comm t (t + 1)]
    have pull : (t + 1) * 1 + (t + 1) * t = (t + 1) * (1 + t) :=
      (Nat.mul_add (t + 1) 1 t).symm
    have one : (t + 1) * 1 = t + 1 := Nat.mul_one (t + 1)
    have head : (t + 1) + (t + 1) * t = (t + 1) * 1 + (t + 1) * t :=
      congrArg (fun z => z + (t + 1) * t) one.symm
    rw [head, pull, Nat.add_comm]
  rw [step1, move, factor, inside, Nat.add_comm, Nat.mul_assoc]

theorem square_coeff (t : Nat) : (2 * t) * (2 * t) = 4 * (t * t) := by
  have : (2 * t) * (2 * t) = (2 * 2) * (t * t) := by ac_rfl
  simpa using this

theorem four_mul_square (t : Nat) : 4 * t * (2 * t) = 8 * (t * t) := by
  have : 4 * t * (2 * t) = (4 * 2) * (t * t) := by ac_rfl
  simpa using this

theorem key_sum3 (t : Nat) :
    2 * t * (2 * t + 1) + 12 * (t + 1) = 2 * (t + 2) * (2 * t + 3) := by
  have left : 2 * t * (2 * t + 1) + 12 * (t + 1) = 4 * (t * t) + 14 * t + 12 := by
    calc
      2 * t * (2 * t + 1) + 12 * (t + 1)
          = 2 * t * (2 * t) + 2 * t * 1 + 12 * (t + 1) := by rw [Nat.mul_add]
      _ = 4 * (t * t) + 2 * t + 12 * (t + 1) := by rw [square_coeff, Nat.mul_one]
      _ = 4 * (t * t) + 2 * t + (12 * t + 12) := by rw [Nat.mul_add, Nat.mul_one]
      _ = 4 * (t * t) + (2 * t + 12 * t) + 12 := by ac_rfl
      _ = 4 * (t * t) + 14 * t + 12 := by
        have : 2 * t + 12 * t = 14 * t := by rw [← Nat.add_mul]
        rw [this]
  have right : 2 * (t + 2) * (2 * t + 3) = 4 * (t * t) + 14 * t + 12 := by
    calc
      2 * (t + 2) * (2 * t + 3) = 2 * ((t + 2) * (2 * t + 3)) := by rw [Nat.mul_assoc]
      _ = 2 * (t * (2 * t + 3) + 2 * (2 * t + 3)) := by rw [Nat.add_mul]
      _ = 2 * (t * (2 * t + 3)) + 2 * (2 * (2 * t + 3)) := by rw [Nat.mul_add]
      _ = 2 * (t * (2 * t)) + 2 * (t * 3) + 2 * (2 * (2 * t + 3)) := by rw [Nat.mul_add, Nat.mul_add]
      _ = 2 * (t * (2 * t)) + 2 * (t * 3) + 2 * (2 * (2 * t) + 2 * 3) := by
        have inner : 2 * (2 * (2 * t + 3)) = 2 * (2 * (2 * t) + 2 * 3) := by rw [Nat.mul_add]
        rw [inner]
      _ = 2 * (2 * (t * t)) + 2 * (3 * t) + 2 * (4 * t + 6) := by
        have h1 : t * (2 * t) = 2 * (t * t) := by ac_rfl
        have h2 : t * 3 = 3 * t := by rw [Nat.mul_comm]
        have h3 : 2 * (2 * t) = 4 * t := by
          have : 2 * (2 * t) = (2 * 2) * t := by ac_rfl
          simpa using this
        have h4 : (2 : Nat) * 3 = 6 := rfl
        rw [h1, h2, h3, h4]
      _ = 2 * (2 * (t * t)) + 2 * (3 * t) + (2 * (4 * t) + 2 * 6) := by rw [Nat.mul_add]
      _ = 4 * (t * t) + 6 * t + (8 * t + 12) := by
        have a : 2 * (2 * (t * t)) = 4 * (t * t) := by
          have : 2 * (2 * (t * t)) = (2 * 2) * (t * t) := by ac_rfl
          simpa using this
        have b : 2 * (3 * t) = 6 * t := by
          have : 2 * (3 * t) = (2 * 3) * t := by ac_rfl
          simpa using this
        have c : 2 * (4 * t) = 8 * t := by
          have : 2 * (4 * t) = (2 * 4) * t := by ac_rfl
          simpa using this
        rw [a, b, c]
      _ = 4 * (t * t) + (6 * t + 8 * t) + 12 := by ac_rfl
      _ = 4 * (t * t) + 14 * t + 12 := by
        have : 6 * t + 8 * t = 14 * t := by rw [← Nat.add_mul]
        rw [this]
  exact left.trans right.symm

theorem sum3_step (t : Nat) :
    2 * t * (t + 1) * (2 * t + 1) + 12 * (t + 1) * (t + 1)
      = 2 * (t + 1) * (t + 2) * (2 * t + 3) := by
  have hcomm : 2 * t * (t + 1) * (2 * t + 1) = (t + 1) * (2 * t * (2 * t + 1)) := by ac_rfl
  have h12 : 12 * (t + 1) * (t + 1) = (t + 1) * (12 * (t + 1)) := by ac_rfl
  calc
    2 * t * (t + 1) * (2 * t + 1) + 12 * (t + 1) * (t + 1)
        = (t + 1) * (2 * t * (2 * t + 1)) + (t + 1) * (12 * (t + 1)) := by rw [hcomm, h12]
    _ = (t + 1) * (2 * t * (2 * t + 1) + 12 * (t + 1)) := by rw [← Nat.mul_add]
    _ = (t + 1) * (2 * (t + 2) * (2 * t + 3)) := by rw [key_sum3]
    _ = 2 * (t + 1) * (t + 2) * (2 * t + 3) := by ac_rfl

theorem sum3_triple (t : Nat) :
    3 * sumThrough (ways 3) t = 3 + 6 * t + 2 * t * (t + 1) * (2 * t + 1) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [sumThrough, Nat.mul_add, ih, ways3_succ]
    have grow : 3 * (4 * (t + 1) * (t + 1) + 2) = 12 * (t + 1) * (t + 1) + 6 := by
      calc
        3 * (4 * (t + 1) * (t + 1) + 2) = 3 * (4 * (t + 1) * (t + 1)) + 6 := by rw [Nat.mul_add]
        _ = 12 * (t + 1) * (t + 1) + 6 := by
          have : 3 * (4 * (t + 1) * (t + 1)) = (3 * 4) * (t + 1) * (t + 1) := by ac_rfl
          simpa using this
    rw [grow]
    have flat :
        3 + 6 * t + 2 * t * (t + 1) * (2 * t + 1) + (12 * (t + 1) * (t + 1) + 6)
          = 3 + (6 * t + 6) + (2 * t * (t + 1) * (2 * t + 1) + 12 * (t + 1) * (t + 1)) := by
      ac_rfl
    rw [flat, (Nat.mul_succ 6 t).symm, sum3_step]
    have b1 : (t + 1) + 1 = t + 2 := by omega
    have b2 : 2 * (t + 1) + 1 = 2 * t + 3 := by omega
    rw [← b1, ← b2]

theorem three_split (t : Nat) : t = 3 * (t / 3) + t % 3 := by
  exact (Nat.div_add_mod t 3).symm

theorem square3 (k : Nat) : (3 * k) * (3 * k) = 9 * (k * k) := by
  have : (3 * k) * (3 * k) = (3 * 3) * (k * k) := by ac_rfl
  simpa using this

theorem three_times_square (k : Nat) :
    3 * (3 * (k * k) + 2 * k + 1) = 9 * (k * k) + 6 * k + 3 := by
  calc
    3 * (3 * (k * k) + 2 * k + 1) = 3 * (3 * (k * k)) + 3 * (2 * k) + 3 := by
      rw [Nat.mul_add, Nat.mul_add, Nat.mul_one]
    _ = 9 * (k * k) + 6 * k + 3 := by
      have h1 : 3 * (3 * (k * k)) = 9 * (k * k) := by
        have : 3 * (3 * (k * k)) = (3 * 3) * (k * k) := by ac_rfl
        simpa using this
      have h2 : 3 * (2 * k) = 6 * k := by
        have : 3 * (2 * k) = (3 * 2) * k := by ac_rfl
        simpa using this
      rw [h1, h2]

theorem three_times_square2 (k : Nat) :
    3 * (3 * (k * k) + 4 * k + 2) = 9 * (k * k) + 12 * k + 6 := by
  calc
    3 * (3 * (k * k) + 4 * k + 2) = 3 * (3 * (k * k)) + 3 * (4 * k) + 3 * 2 := by
      rw [Nat.mul_add, Nat.mul_add]
    _ = 9 * (k * k) + 12 * k + 6 := by
      have h1 : 3 * (3 * (k * k)) = 9 * (k * k) := by
        have : 3 * (3 * (k * k)) = (3 * 3) * (k * k) := by ac_rfl
        simpa using this
      have h2 : 3 * (4 * k) = 12 * k := by
        have : 3 * (4 * k) = (3 * 4) * k := by ac_rfl
        simpa using this
      rw [h1, h2]

/-- Layer: formal distinction. `3 ∣ t · (t² + 2)`. -/
theorem three_dvd_poly (t : Nat) : 3 ∣ t * (t * t + 2) := by
  have hm : t % 3 < 3 := Nat.mod_lt _ (by decide)
  match h : t % 3 with
  | 0 =>
      have ht : t = 3 * (t / 3) := by
        have hs := (Nat.div_add_mod t 3).symm
        rw [h, Nat.add_zero] at hs
        exact hs
      refine ⟨(t / 3) * (t * t + 2), ?_⟩
      have step : t * (t * t + 2) = (3 * (t / 3)) * (t * t + 2) :=
        congrArg (fun z => z * (t * t + 2)) ht
      rw [step, Nat.mul_assoc]
  | 1 =>
      let k := t / 3
      have ht : t = 3 * k + 1 := by
        have hs := (Nat.div_add_mod t 3).symm
        simpa [h, k] using hs
      refine ⟨(3 * k + 1) * (3 * (k * k) + 2 * k + 1), ?_⟩
      rw [ht]
      have sq : (3 * k + 1) * (3 * k + 1) + 2 = 3 * (3 * (k * k) + 2 * k + 1) := by
        calc
          (3 * k + 1) * (3 * k + 1) + 2
              = (3 * k) * (3 * k + 1) + 1 * (3 * k + 1) + 2 := by rw [Nat.add_mul]
          _ = (3 * k) * (3 * k) + (3 * k) * 1 + (1 * (3 * k) + 1 * 1) + 2 := by
            rw [Nat.mul_add, Nat.mul_add]
          _ = 9 * (k * k) + 3 * k + (3 * k + 1) + 2 := by
            rw [square3, Nat.mul_one, Nat.one_mul, Nat.one_mul]
          _ = 9 * (k * k) + 3 * k + 3 * k + 1 + 2 := by ac_rfl
          _ = 9 * (k * k) + (3 * k + 3 * k) + (1 + 2) := by ac_rfl
          _ = 9 * (k * k) + 6 * k + 3 := by
            have hk : 3 * k + 3 * k = 6 * k := by rw [← Nat.add_mul]
            have h3 : (1 : Nat) + 2 = 3 := rfl
            rw [hk, h3]
          _ = 3 * (3 * (k * k) + 2 * k + 1) := by rw [← three_times_square]
      calc
        (3 * k + 1) * ((3 * k + 1) * (3 * k + 1) + 2)
            = (3 * k + 1) * (3 * (3 * (k * k) + 2 * k + 1)) := by rw [sq]
        _ = 3 * ((3 * k + 1) * (3 * (k * k) + 2 * k + 1)) := by ac_rfl
  | 2 =>
      let k := t / 3
      have ht : t = 3 * k + 2 := by
        have hs := (Nat.div_add_mod t 3).symm
        simpa [h, k] using hs
      refine ⟨(3 * k + 2) * (3 * (k * k) + 4 * k + 2), ?_⟩
      rw [ht]
      have sq : (3 * k + 2) * (3 * k + 2) + 2 = 3 * (3 * (k * k) + 4 * k + 2) := by
        calc
          (3 * k + 2) * (3 * k + 2) + 2
              = (3 * k) * (3 * k + 2) + 2 * (3 * k + 2) + 2 := by rw [Nat.add_mul]
          _ = (3 * k) * (3 * k) + (3 * k) * 2 + (2 * (3 * k) + 2 * 2) + 2 := by
            rw [Nat.mul_add, Nat.mul_add]
          _ = 9 * (k * k) + 6 * k + (6 * k + 2 * 2) + 2 := by
            rw [square3]
            have a : (3 * k) * 2 = 6 * k := by ac_rfl
            have b : 2 * (3 * k) = 6 * k := by ac_rfl
            rw [a, b]
          _ = 9 * (k * k) + 6 * k + 6 * k + 4 + 2 := by
            have h4 : (2 : Nat) * 2 = 4 := rfl
            rw [h4]
            ac_rfl
          _ = 9 * (k * k) + (6 * k + 6 * k) + (4 + 2) := by ac_rfl
          _ = 9 * (k * k) + 12 * k + 6 := by
            have hk : 6 * k + 6 * k = 12 * k := by rw [← Nat.add_mul]
            have h6 : (4 : Nat) + 2 = 6 := rfl
            rw [hk, h6]
          _ = 3 * (3 * (k * k) + 4 * k + 2) := by rw [← three_times_square2]
      calc
        (3 * k + 2) * ((3 * k + 2) * (3 * k + 2) + 2)
            = (3 * k + 2) * (3 * (3 * (k * k) + 4 * k + 2)) := by rw [sq]
        _ = 3 * ((3 * k + 2) * (3 * (k * k) + 4 * k + 2)) := by ac_rfl
  | n + 3 =>
      exfalso
      omega

theorem inside_square (t : Nat) :
    12 * (t + 1) + 12 + 4 * t * (2 * t + 1) = 8 * ((t + 1) * (t + 1) + 2) := by
  have left : 12 * (t + 1) + 12 + 4 * t * (2 * t + 1) = 8 * (t * t) + 16 * t + 24 := by
    calc
      12 * (t + 1) + 12 + 4 * t * (2 * t + 1)
          = 12 * t + 12 + 12 + (4 * t * (2 * t) + 4 * t * 1) := by
            rw [Nat.mul_add, Nat.mul_add]
      _ = 12 * t + 12 + 12 + (4 * t * (2 * t) + 4 * t) := by rw [Nat.mul_one]
      _ = 12 * t + 24 + (8 * (t * t) + 4 * t) := by rw [four_mul_square]
      _ = 8 * (t * t) + (12 * t + 4 * t) + 24 := by ac_rfl
      _ = 8 * (t * t) + 16 * t + 24 := by
        have : 12 * t + 4 * t = 16 * t := by rw [← Nat.add_mul]
        rw [this]
  have right : 8 * ((t + 1) * (t + 1) + 2) = 8 * (t * t) + 16 * t + 24 := by
    have exp : (t + 1) * (t + 1) = t * t + 2 * t + 1 := by
      calc
        (t + 1) * (t + 1) = t * (t + 1) + 1 * (t + 1) := by rw [Nat.add_mul]
        _ = t * t + t * 1 + (1 * t + 1 * 1) := by rw [Nat.mul_add, Nat.mul_add]
        _ = t * t + t + (t + 1) := by rw [Nat.mul_one, Nat.one_mul, Nat.one_mul]
        _ = t * t + (t + t) + 1 := by ac_rfl
        _ = t * t + 2 * t + 1 := by rw [Nat.two_mul]
    calc
      8 * ((t + 1) * (t + 1) + 2) = 8 * (t * t + 2 * t + 1 + 2) := by rw [exp]
      _ = 8 * (t * t + 2 * t + 3) := by
        have : (1 : Nat) + 2 = 3 := rfl
        rw [Nat.add_assoc, this]
      _ = 8 * (t * t) + 8 * (2 * t) + 8 * 3 := by rw [Nat.mul_add, Nat.mul_add]
      _ = 8 * (t * t) + 16 * t + 24 := by
        have : 8 * (2 * t) = 16 * t := by ac_rfl
        rw [this]
  exact left.trans right.symm

theorem ways4_key (t : Nat) :
    12 * (t + 1) * (t + 1) + 12 * (t + 1) + 4 * t * (t + 1) * (2 * t + 1)
      = 8 * (t + 1) * ((t + 1) * (t + 1) + 2) := by
  have h12 : 12 * (t + 1) * (t + 1) = (t + 1) * (12 * (t + 1)) := by ac_rfl
  have hplain : 12 * (t + 1) = (t + 1) * 12 := by ac_rfl
  have h4 : 4 * t * (t + 1) * (2 * t + 1) = (t + 1) * (4 * t * (2 * t + 1)) := by ac_rfl
  calc
    12 * (t + 1) * (t + 1) + 12 * (t + 1) + 4 * t * (t + 1) * (2 * t + 1)
        = (t + 1) * (12 * (t + 1)) + (t + 1) * 12 + (t + 1) * (4 * t * (2 * t + 1)) := by
          rw [h12, hplain, h4]
    _ = (t + 1) * (12 * (t + 1) + 12 + 4 * t * (2 * t + 1)) := by rw [← Nat.mul_add, ← Nat.mul_add]
    _ = (t + 1) * (8 * ((t + 1) * (t + 1) + 2)) := by rw [inside_square]
    _ = 8 * (t + 1) * ((t + 1) * (t + 1) + 2) := by ac_rfl

theorem ways4_succ (t : Nat) :
    3 * ways 4 (t + 1) = 8 * (t + 1) * ((t + 1) * (t + 1) + 2) := by
  have h3 := ways3_succ t
  have hs := sum3_triple t
  rw [ways]
  have split : 3 * (ways 3 (t + 1) + 2 * sumThrough (ways 3) t)
      = 3 * ways 3 (t + 1) + 2 * (3 * sumThrough (ways 3) t) := by
    calc
      3 * (ways 3 (t + 1) + 2 * sumThrough (ways 3) t)
          = 3 * ways 3 (t + 1) + 3 * (2 * sumThrough (ways 3) t) := by rw [Nat.mul_add]
      _ = 3 * ways 3 (t + 1) + 2 * (3 * sumThrough (ways 3) t) := by ac_rfl
  have grow : 3 * (4 * (t + 1) * (t + 1) + 2) = 12 * (t + 1) * (t + 1) + 6 := by
    calc
      3 * (4 * (t + 1) * (t + 1) + 2) = 3 * (4 * (t + 1) * (t + 1)) + 6 := by rw [Nat.mul_add]
      _ = 12 * (t + 1) * (t + 1) + 6 := by
        have raw : 3 * (4 * (t + 1) * (t + 1)) = (3 * 4) * (t + 1) * (t + 1) := by ac_rfl
        rw [raw]
  have twice : 2 * (3 + 6 * t + 2 * t * (t + 1) * (2 * t + 1))
      = 6 + 12 * t + 4 * t * (t + 1) * (2 * t + 1) := by
    calc
      2 * (3 + 6 * t + 2 * t * (t + 1) * (2 * t + 1))
          = 2 * 3 + 2 * (6 * t) + 2 * (2 * t * (t + 1) * (2 * t + 1)) := by
            rw [Nat.mul_add, Nat.mul_add]
      _ = 6 + 12 * t + 4 * t * (t + 1) * (2 * t + 1) := by
        have a : 2 * (6 * t) = (2 * 6) * t := by ac_rfl
        have b : 2 * (2 * t * (t + 1) * (2 * t + 1))
            = (2 * 2) * t * (t + 1) * (2 * t + 1) := by ac_rfl
        rw [a, b]
  calc
    3 * (ways 3 (t + 1) + 2 * sumThrough (ways 3) t)
        = 3 * ways 3 (t + 1) + 2 * (3 * sumThrough (ways 3) t) := split
    _ = 3 * (4 * (t + 1) * (t + 1) + 2) + 2 * (3 + 6 * t + 2 * t * (t + 1) * (2 * t + 1)) := by
      rw [h3, hs]
    _ = 12 * (t + 1) * (t + 1) + 6 + (6 + 12 * t + 4 * t * (t + 1) * (2 * t + 1)) := by
      rw [grow, twice]
    _ = 12 * (t + 1) * (t + 1) + 12 * (t + 1) + 4 * t * (t + 1) * (2 * t + 1) := by
      have six : (6 : Nat) + 6 = 12 := rfl
      have twelve : (6 : Nat) + (6 + 12 * t) = 12 * (t + 1) := by
        rw [← Nat.add_assoc, six, Nat.mul_add, Nat.mul_one, Nat.add_comm]
      have regroup :
          12 * (t + 1) * (t + 1) + 6 + (6 + 12 * t + 4 * t * (t + 1) * (2 * t + 1))
            = 12 * (t + 1) * (t + 1) + (6 + (6 + 12 * t)) + 4 * t * (t + 1) * (2 * t + 1) := by
        ac_rfl
      rw [regroup, twelve]
    _ = 8 * (t + 1) * ((t + 1) * (t + 1) + 2) := ways4_key t

theorem ways4_of_pos {m : Nat} (hm : 0 < m) :
    3 * ways 4 m = 8 * m * (m * m + 2) := by
  cases m with
  | zero => omega
  | succ t => exact ways4_succ t

theorem even_double (m : Nat) (h : m % 2 = 0) : m = 2 * (m / 2) := by
  have hs := Nat.div_add_mod m 2
  rw [h, Nat.add_zero] at hs
  exact hs.symm

theorem fixedSwap_pos {m : Nat} (hm : 0 < m) :
    fixedSwap m = if m % 2 = 0 then 2 * m else 0 := by
  by_cases h1 : m % 2 = 1
  · have h0 : ¬ m % 2 = 0 := by omega
    rw [fixedSwap, if_pos h1, if_neg h0]
  · have h0 : m % 2 = 0 := by
      have hlt : m % 2 < 2 := Nat.mod_lt _ (by decide)
      omega
    have hsplit : m = 2 * (m / 2) := by
      have hs := (Nat.div_add_mod m 2).symm
      rw [h0, Nat.add_zero] at hs
      exact hs
    have hdiv : 0 < m / 2 := by
      cases hd : m / 2 with
      | zero =>
        rw [hd, Nat.mul_zero] at hsplit
        omega
      | succ k => omega
    rw [fixedSwap, if_neg h1, ways2_of_pos hdiv, if_pos h0]
    omega

theorem four_poly_dvd (m : Nat) : 3 ∣ 4 * m * (m * m + 2) := by
  obtain ⟨r, hr⟩ := three_dvd_poly m
  refine ⟨4 * r, ?_⟩
  calc
    4 * m * (m * m + 2) = 4 * (m * (m * m + 2)) := by rw [← Nat.mul_assoc]
    _ = 4 * (3 * r) := by rw [hr]
    _ = 3 * (4 * r) := by rw [Nat.mul_left_comm]

theorem main_cancels {m : Nat} (hm : 0 < m) :
    ways 4 m = 2 * (4 * m * (m * m + 2) / 3) := by
  have hdvd := four_poly_dvd m
  have h3 := ways4_of_pos hm
  have hmain : 3 * (4 * m * (m * m + 2) / 3) = 4 * m * (m * m + 2) :=
    Nat.mul_div_cancel' hdvd
  apply Nat.eq_of_mul_eq_mul_left (Nat.succ_pos 2)
  rw [h3]
  calc
    8 * m * (m * m + 2) = 2 * (4 * m * (m * m + 2)) := by
      have : (2 * 4) * m * (m * m + 2) = 2 * (4 * m * (m * m + 2)) := by ac_rfl
      simpa using this
    _ = 2 * (3 * (4 * m * (m * m + 2) / 3)) := by
      have repl : 4 * m * (m * m + 2) = 3 * (4 * m * (m * m + 2) / 3) := hmain.symm
      exact congrArg (fun z => 2 * z) repl
    _ = 3 * (2 * (4 * m * (m * m + 2) / 3)) := by rw [Nat.mul_left_comm]

/-- Layer: formal distinction. The orbit count equals the printed closed form, including
`twoTermOrbits 0 = 1`. The form is not either six-term list. -/
theorem twoTermOrbits_eq_noteFormula (t : Nat) : twoTermOrbits t = noteFormula t := by
  cases t with
  | zero => rfl
  | succ s =>
    have hm : 0 < s + 1 := by omega
    have hw := main_cancels hm
    by_cases he : (s + 1) % 2 = 0
    · have hf : fixedSwap (s + 1) = 2 * (s + 1) := by
        rw [fixedSwap_pos hm, if_pos he]
      rw [twoTermOrbits, noteFormula, hf, hw, if_neg (Nat.succ_ne_zero s), if_pos he]
      rw [← Nat.mul_add, Nat.mul_div_cancel_left _ (Nat.succ_pos 1)]
    · have hf : fixedSwap (s + 1) = 0 := by
        rw [fixedSwap_pos hm, if_neg he]
      rw [twoTermOrbits, noteFormula, hf, hw, if_neg (Nat.succ_ne_zero s), if_neg he]
      rw [Nat.add_zero, Nat.add_zero]
      exact Nat.mul_div_cancel_left _ (Nat.succ_pos 1)

/-- Layer: formal distinction. Evaluating the count gives `1, 4, 18, 44, 100, 180`. -/
theorem twoTermOrbits_prefix :
    twoTermOrbits 0 = 1 ∧ twoTermOrbits 1 = 4 ∧ twoTermOrbits 2 = 18 ∧
    twoTermOrbits 3 = 44 ∧ twoTermOrbits 4 = 100 ∧ twoTermOrbits 5 = 180 := by
  simp only [twoTermOrbits_eq_noteFormula]
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Layer: formal distinction. The reading note's `92, 170` are not values of its own formula. -/
theorem reading_note_series_disagrees :
    noteFormula 4 ≠ 92 ∧ noteFormula 5 ≠ 170 := by
  have h4 : noteFormula 4 = 100 := rfl
  have h5 : noteFormula 5 = 180 := rfl
  constructor
  · rw [h4]; decide
  · rw [h5]; decide

/-! ## Atoms, excess, record, exchange, renaming, maps -/

inductive Rel where
  | r
  | s
  deriving DecidableEq, Repr

def Rel.other : Rel → Rel
  | .r => .s
  | .s => .r

structure Atom where
  q : Rel
  x : Nat
  y : Nat
  deriving DecidableEq, Repr

def swapAtom (a : Atom) : Atom := ⟨a.q.other, a.x, a.y⟩

def Atom.mapT (f : Nat → Nat) (a : Atom) : Atom := ⟨a.q, f a.x, f a.y⟩

def countAtom (a : Atom) : List Atom → Nat
  | [] => 0
  | b :: t => (if b = a then 1 else 0) + countAtom a t

def excess (A : List Atom) (x y : Nat) : Int :=
  (countAtom ⟨.r, x, y⟩ A : Int) - countAtom ⟨.s, x, y⟩ A

def recordOf (n : Nat) (A : List Atom) : Nat × Nat × Nat :=
  (n, countRel A .r, countRel A .s)
where
  countRel : List Atom → Rel → Nat
    | [], _ => 0
    | a :: t, q => (if a.q = q then 1 else 0) + countRel t q

theorem excess_nil (x y : Nat) : excess [] x y = 0 := by
  unfold excess
  rfl

theorem excess_cons_match_r (t : List Atom) (x y : Nat) :
    excess (⟨.r, x, y⟩ :: t) x y = excess t x y + 1 := by
  unfold excess
  have heq : (⟨.r, x, y⟩ : Atom) = ⟨.r, x, y⟩ := rfl
  have hne : (⟨.r, x, y⟩ : Atom) ≠ ⟨.s, x, y⟩ := by intro h; cases h
  rw [countAtom, if_pos heq, countAtom, if_neg hne]
  omega

theorem excess_cons_match_s (t : List Atom) (x y : Nat) :
    excess (⟨.s, x, y⟩ :: t) x y = excess t x y + (-1) := by
  unfold excess
  have heq : (⟨.s, x, y⟩ : Atom) = ⟨.s, x, y⟩ := rfl
  have hne : (⟨.s, x, y⟩ : Atom) ≠ ⟨.r, x, y⟩ := by intro h; cases h
  rw [countAtom, if_neg hne, countAtom, if_pos heq]
  omega

theorem excess_cons_miss (q : Rel) (u v x y : Nat) (t : List Atom) (h : ¬ (u = x ∧ v = y)) :
    excess (⟨q, u, v⟩ :: t) x y = excess t x y := by
  unfold excess
  have hner : (⟨q, u, v⟩ : Atom) ≠ ⟨.r, x, y⟩ := by
    intro he
    cases q with
    | r =>
      cases he
      exact h ⟨rfl, rfl⟩
    | s =>
      cases he
  have hnes : (⟨q, u, v⟩ : Atom) ≠ ⟨.s, x, y⟩ := by
    intro he
    cases q with
    | r =>
      cases he
    | s =>
      cases he
      exact h ⟨rfl, rfl⟩
  rw [countAtom, if_neg hner, countAtom, if_neg hnes]
  omega

/-- Layer: formal distinction. Exchanging the two relations negates every excess.
Filled marks are not touched. This is not the cost, and it is not told-iff. -/
theorem excess_swap (A : List Atom) (x y : Nat) :
    excess (A.map swapAtom) x y = - excess A x y := by
  induction A with
  | nil =>
    simp [List.map_nil, excess, countAtom, Int.neg_zero]
  | cons a t ih =>
    cases a with
    | mk q u v =>
      rw [List.map_cons]
      cases q with
      | r =>
        by_cases h : u = x ∧ v = y
        · obtain ⟨hu, hv⟩ := h
          rw [hu, hv]
          rw [show swapAtom ⟨.r, x, y⟩ = ⟨.s, x, y⟩ from rfl,
            excess_cons_match_s, excess_cons_match_r, ih]
          omega
        · rw [show swapAtom ⟨.r, u, v⟩ = ⟨.s, u, v⟩ from rfl,
            excess_cons_miss .s u v x y (t.map swapAtom) h,
            excess_cons_miss .r u v x y t h, ih]
      | s =>
        by_cases h : u = x ∧ v = y
        · obtain ⟨hu, hv⟩ := h
          rw [hu, hv]
          rw [show swapAtom ⟨.s, x, y⟩ = ⟨.r, x, y⟩ from rfl,
            excess_cons_match_r, excess_cons_match_s, ih]
          omega
        · rw [show swapAtom ⟨.s, u, v⟩ = ⟨.r, u, v⟩ from rfl,
            excess_cons_miss .r u v x y (t.map swapAtom) h,
            excess_cons_miss .s u v x y t h, ih]

def Balances (n : Nat) (A : List Atom) (F : Nat → Bool) (x : Nat) : Prop :=
  x < n ∧ F x = true ∧ excess A x x = 0

/-- Layer: formal distinction. The exchange keeps which filled terms have zero loop excess. -/
theorem balances_swap {n A F x} :
    Balances n (A.map swapAtom) F x ↔ Balances n A F x := by
  constructor
  · rintro ⟨hx, hF, he⟩
    refine ⟨hx, hF, ?_⟩
    have := excess_swap A x x
    omega
  · rintro ⟨hx, hF, he⟩
    refine ⟨hx, hF, ?_⟩
    rw [excess_swap, he]
    rfl

/-- The right-hand pattern of DER-148's told-iff. Transport only; the characterization is not restated. -/
def ToldPattern (n : Nat) (A : List Atom) (F : Nat → Bool) : Prop :=
  ∃ x, x < n ∧ F x = true ∧ excess A x x ≠ 0

/-- Layer: formal distinction. The exchange preserves that pattern. -/
theorem toldPattern_swap {n A F} :
    ToldPattern n (A.map swapAtom) F ↔ ToldPattern n A F := by
  constructor
  · rintro ⟨x, hx, hF, he⟩
    refine ⟨x, hx, hF, ?_⟩
    intro hz
    have := excess_swap A x x
    omega
  · rintro ⟨x, hx, hF, he⟩
    refine ⟨x, hx, hF, ?_⟩
    rw [excess_swap]
    intro hz
    omega

def IsRw (n : Nat) (f g : Nat → Nat) : Prop :=
  (∀ x, x < n → f x < n ∧ g (f x) = x) ∧ (∀ y, y < n → g y < n ∧ f (g y) = y)

theorem IsRw.inj {n f g} (hr : IsRw n f g) {x y : Nat} (hx : x < n) (hy : y < n)
    (h : f x = f y) : x = y := by
  have hx' := (hr.1 x hx).2
  have hy' := (hr.1 y hy).2
  rw [h] at hx'
  exact hx'.symm.trans hy'

theorem excess_rename {n f g} (hr : IsRw n f g) (A : List Atom)
    (hw : ∀ a ∈ A, a.x < n ∧ a.y < n) {x y : Nat} (hx : x < n) (hy : y < n) :
    excess (A.map (Atom.mapT f)) (f x) (f y) = excess A x y := by
  induction A with
  | nil =>
    rw [List.map_nil, excess_nil, excess_nil]
  | cons a t ih =>
    have ht : ∀ b ∈ t, b.x < n ∧ b.y < n := fun b hb => hw b (List.mem_cons_of_mem a hb)
    have ha := hw a List.mem_cons_self
    have ih' := ih ht
    cases a with
    | mk q u v =>
      have hu := ha.1
      have hv := ha.2
      rw [List.map_cons]
      by_cases hxy : u = x ∧ v = y
      · obtain ⟨huEq, hvEq⟩ := hxy
        rw [huEq, hvEq]
        cases q with
        | r =>
          rw [show Atom.mapT f ⟨.r, x, y⟩ = ⟨.r, f x, f y⟩ from rfl,
            excess_cons_match_r, excess_cons_match_r, ih']
        | s =>
          rw [show Atom.mapT f ⟨.s, x, y⟩ = ⟨.s, f x, f y⟩ from rfl,
            excess_cons_match_s, excess_cons_match_s, ih']
      · have hmiss : ¬ (f u = f x ∧ f v = f y) := by
          intro hp
          exact hxy ⟨hr.inj hu hx hp.1, hr.inj hv hy hp.2⟩
        cases q with
        | r =>
          rw [show Atom.mapT f ⟨.r, u, v⟩ = ⟨.r, f u, f v⟩ from rfl,
            excess_cons_miss .r (f u) (f v) (f x) (f y) (t.map (Atom.mapT f)) hmiss,
            excess_cons_miss .r u v x y t hxy, ih']
        | s =>
          rw [show Atom.mapT f ⟨.s, u, v⟩ = ⟨.s, f u, f v⟩ from rfl,
            excess_cons_miss .s (f u) (f v) (f x) (f y) (t.map (Atom.mapT f)) hmiss,
            excess_cons_miss .s u v x y t hxy, ih']

def renameFill (n : Nat) (g : Nat → Nat) (F : Nat → Bool) (x : Nat) : Bool :=
  decide (x < n) && F (g x)

/-- Layer: formal distinction. A rewriting carries each filled term onto the term it writes. -/
theorem renameFill_apply {n f g F x} (hr : IsRw n f g) (hx : x < n) :
    renameFill n g F (f x) = F x := by
  have hfx : f x < n := (hr.1 x hx).1
  have hgf : g (f x) = x := (hr.1 x hx).2
  have hd : decide (f x < n) = true := decide_eq_true_iff.mpr hfx
  rw [renameFill, hd, Bool.true_and, hgf]

def belowOr : Nat → (Nat → Bool) → Bool
  | 0, _ => false
  | i + 1, p => belowOr i p || p i

theorem belowOr_iff (n : Nat) (p : Nat → Bool) :
    belowOr n p = true ↔ ∃ i, i < n ∧ p i = true := by
  induction n with
  | zero =>
    constructor
    · intro h
      cases h
    · intro ⟨i, hi, _⟩
      omega
  | succ n ih =>
    rw [belowOr]
    constructor
    · intro h
      cases hOr : belowOr n p
      · rw [hOr, Bool.false_or] at h
        exact ⟨n, Nat.lt_succ_self n, h⟩
      · obtain ⟨i, hi, hp⟩ := ih.mp hOr
        exact ⟨i, Nat.lt_succ_of_lt hi, hp⟩
    · intro ⟨i, hi, hp⟩
      by_cases hie : i = n
      · subst hie
        rw [Bool.or_eq_true]
        exact Or.inr hp
      · have hi' : i < n := by omega
        have hb := ih.mpr ⟨i, hi', hp⟩
        rw [hb, Bool.true_or]

def anyFilled (n : Nat) (F : Nat → Bool) : Bool := belowOr n F

structure Mark24 where
  n : Nat
  atoms : List Atom
  fill : Nat → Bool

def embed24 (n : Nat) (atoms : List Atom) : Mark24 := ⟨n, atoms, fun _ => false⟩

def readBack24 (X : Mark24) : Option (Nat × List Atom) :=
  if anyFilled X.n X.fill = true then none else some (X.n, X.atoms)

theorem anyFilled_false (n : Nat) : anyFilled n (fun _ => false) = false := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [anyFilled, belowOr, ← anyFilled, ih]
    rfl

/-- Layer: formal distinction. The twenty-third state, read with nothing filled, maps back to itself. -/
theorem readBack24_embed (n : Nat) (atoms : List Atom) :
    readBack24 (embed24 n atoms) = some (n, atoms) := by
  simp [readBack24, embed24, anyFilled_false]

/-- Layer: formal distinction. The map back answers none exactly when a present term is filled. -/
theorem readBack24_none_iff (X : Mark24) :
    readBack24 X = none ↔ anyFilled X.n X.fill = true := by
  unfold readBack24
  by_cases h : anyFilled X.n X.fill = true
  · rw [if_pos h]
    exact ⟨fun _ => h, fun _ => rfl⟩
  · rw [if_neg h]
    constructor
    · intro hem
      cases hem
    · intro ht
      exact absurd ht h

def oneFilled24 : Mark24 := ⟨1, [], fun x => decide (x = 0)⟩

def bareOne24 : Mark24 := embed24 1 []

/-- Layer: formal distinction. Forgetting filled terms merges a filled term with the bare term. -/
theorem forget24_merges :
    oneFilled24.n = bareOne24.n ∧ oneFilled24.atoms = bareOne24.atoms ∧
      excess oneFilled24.atoms 0 0 = excess bareOne24.atoms 0 0 ∧
      anyFilled oneFilled24.n oneFilled24.fill = true ∧
      anyFilled bareOne24.n bareOne24.fill = false := by
  refine ⟨rfl, rfl, rfl, ?_, anyFilled_false _⟩
  rfl

structure Tri where
  x : Nat
  y : Nat
  z : Nat
  deriving DecidableEq, Repr

def Tri.map (f : Nat → Nat) (t : Tri) : Tri := ⟨f t.x, f t.y, f t.z⟩

def Tri.norm (t : Tri) : Tri :=
  if decide (t.x ≤ t.y) && decide (t.x ≤ t.z) then t
  else if decide (t.y ≤ t.z) then ⟨t.y, t.z, t.x⟩
  else ⟨t.z, t.x, t.y⟩

def Tri.rename (f : Nat → Nat) (t : Tri) : Tri := (t.map f).norm

structure Mark25 where
  n : Nat
  atoms : List Atom
  triples : List Tri

def embed25 (n : Nat) (atoms : List Atom) : Mark25 := ⟨n, atoms, []⟩

def readBack25 (X : Mark25) : Option (Nat × List Atom) :=
  match X.triples with
  | [] => some (X.n, X.atoms)
  | _ :: _ => none

/-- Layer: formal distinction. With no filled triple, the map back returns the twenty-third state. -/
theorem readBack25_embed (n : Nat) (atoms : List Atom) :
    readBack25 (embed25 n atoms) = some (n, atoms) := rfl

def oneTriple25 : Mark25 := ⟨3, [], [⟨0, 1, 2⟩]⟩

/-- Layer: formal distinction. Forgetting filled triples identifies a filled triple with the bare state. -/
theorem forget25_loses :
    oneTriple25.n = (embed25 3 []).n ∧ oneTriple25.atoms = (embed25 3 []).atoms ∧
      readBack25 oneTriple25 = none ∧ readBack25 (embed25 3 []) = some (3, []) ∧
      oneTriple25.triples ≠ [] := by
  refine ⟨rfl, rfl, rfl, rfl, ?_⟩
  intro h
  cases h

def swap12 : Nat → Nat
  | 0 => 0
  | 1 => 2
  | 2 => 1
  | n + 3 => n + 3

theorem swap12_rw : IsRw 3 swap12 swap12 := by
  refine ⟨?_, ?_⟩
  · intro x hx
    match x with
    | 0 => exact ⟨by decide, rfl⟩
    | 1 => exact ⟨by decide, rfl⟩
    | 2 => exact ⟨by decide, rfl⟩
    | n + 3 => omega
  · intro y hy
    match y with
    | 0 => exact ⟨by decide, rfl⟩
    | 1 => exact ⟨by decide, rfl⟩
    | 2 => exact ⟨by decide, rfl⟩
    | n + 3 => omega

/-- Layer: formal distinction. The two orientations of one triple on three terms are one writing. -/
theorem orientations_one_writing : Tri.rename swap12 ⟨0, 1, 2⟩ = ⟨0, 2, 1⟩ := rfl

/-! ## Record: the twenty-third's counts show whether the list is empty, not which terms keep it -/

def loopA : List Atom := [⟨.r, 0, 0⟩]
def arbA : List Atom := [⟨.r, 0, 1⟩]
def loopAsb : List Atom := [⟨.r, 0, 0⟩, ⟨.s, 0, 1⟩]
def arcThree : List Atom := [⟨.r, 0, 1⟩, ⟨.s, 1, 0⟩]
def wLoop : List Atom := [⟨.r, 0, 0⟩, ⟨.s, 1, 1⟩]
def wPair : List Atom := [⟨.r, 0, 1⟩, ⟨.s, 1, 2⟩]

theorem forall_lt (n : Nat) {p : Nat → Prop} (h : ∀ x, x < n → p x) : ∀ x, x < n → p x := h

theorem of_lt2 {p : Nat → Prop} (h0 : p 0) (h1 : p 1) {x : Nat} (hx : x < 2) : p x := by
  cases x with
  | zero => exact h0
  | succ x =>
    cases x with
    | zero => exact h1
    | succ x =>
      exact False.elim (Nat.not_lt_zero x (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hx)))

theorem of_lt3 {p : Nat → Prop} (h0 : p 0) (h1 : p 1) (h2 : p 2) {x : Nat} (hx : x < 3) : p x := by
  cases x with
  | zero => exact h0
  | succ x =>
    cases x with
    | zero => exact h1
    | succ x =>
      cases x with
      | zero => exact h2
      | succ x =>
        exact False.elim (Nat.not_lt_zero x
          (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hx))))

/-- Layer: formal distinction. One record, two keeping patterns: a loop, or only a pair. -/
theorem record24_does_not_show_which :
    recordOf 2 loopA = (2, 1, 0) ∧ recordOf 2 arbA = (2, 1, 0) ∧
      excess loopA 0 0 = 1 ∧
      (∀ x, x < 2 → excess arbA x x = 0) ∧
      excess arbA 0 1 + excess arbA 1 0 = 1 := by
  refine ⟨rfl, rfl, rfl, ?_, rfl⟩
  intro x hx
  exact of_lt2 (p := fun x => excess arbA x x = 0) rfl rfl hx

/-- Layer: formal distinction. One three-term record. One state is kept by a loop.
The other has every loop and every two-way sum zero, and a nonzero sum around. -/
theorem record24_does_not_show_which_three :
    recordOf 3 loopAsb = (3, 1, 1) ∧ recordOf 3 arcThree = (3, 1, 1) ∧
      excess loopAsb 0 0 = 1 ∧
      (∀ x, x < 3 → excess arcThree x x = 0) ∧
      (∀ x y, x < 3 → y < 3 → excess arcThree x y + excess arcThree y x = 0) ∧
      excess arcThree 0 1 + excess arcThree 1 2 + excess arcThree 2 0 = 1 := by
  refine ⟨rfl, rfl, rfl, ?_, ?_, rfl⟩
  · intro x hx
    exact of_lt3 (p := fun x => excess arcThree x x = 0) rfl rfl rfl hx
  · intro x y hx hy
    revert y
    refine of_lt3 (p := fun x => ∀ y, y < 3 →
        excess arcThree x y + excess arcThree y x = 0) ?_ ?_ ?_ hx
    · intro y hy
      exact of_lt3 (p := fun y => excess arcThree 0 y + excess arcThree y 0 = 0) rfl rfl rfl hy
    · intro y hy
      exact of_lt3 (p := fun y => excess arcThree 1 y + excess arcThree y 1 = 0) rfl rfl rfl hy
    · intro y hy
      exact of_lt3 (p := fun y => excess arcThree 2 y + excess arcThree y 2 = 0) rfl rfl rfl hy

/-- Layer: formal distinction. One record `(3, 1, 1)` and three keeping patterns:
a loop, a two-way sum, and only a sum around three terms. -/
theorem record25_does_not_show_which_terms :
    recordOf 3 wLoop = (3, 1, 1) ∧ recordOf 3 wPair = (3, 1, 1) ∧ recordOf 3 arcThree = (3, 1, 1) ∧
      excess wLoop 0 0 = 1 ∧
      (∀ x, x < 3 → excess wPair x x = 0) ∧
      excess wPair 0 1 + excess wPair 1 0 = 1 ∧
      (∀ x, x < 3 → excess arcThree x x = 0) ∧
      (∀ x y, x < 3 → y < 3 → excess arcThree x y + excess arcThree y x = 0) ∧
      excess arcThree 0 1 + excess arcThree 1 2 + excess arcThree 2 0 = 1 := by
  refine ⟨rfl, rfl, rfl, rfl, ?_, rfl, ?_, ?_, rfl⟩
  · intro x hx
    exact of_lt3 (p := fun x => excess wPair x x = 0) rfl rfl rfl hx
  · intro x hx
    exact of_lt3 (p := fun x => excess arcThree x x = 0) rfl rfl rfl hx
  · intro x y hx hy
    revert y
    refine of_lt3 (p := fun x => ∀ y, y < 3 →
        excess arcThree x y + excess arcThree y x = 0) ?_ ?_ ?_ hx
    · intro y hy
      exact of_lt3 (p := fun y => excess arcThree 0 y + excess arcThree y 0 = 0) rfl rfl rfl hy
    · intro y hy
      exact of_lt3 (p := fun y => excess arcThree 1 y + excess arcThree y 1 = 0) rfl rfl rfl hy
    · intro y hy
      exact of_lt3 (p := fun y => excess arcThree 2 y + excess arcThree y 2 = 0) rfl rfl rfl hy

/-! ## Reading C-I3

`glue` is the term map of an identification, as in `PairExcessCost.glue`: `v` is written
onto `u`, then the last term is written into the freed place. C-I1 fills the merged term
when either preimage was filled. C-I2 fills it when every preimage was filled. C-I3 never
fills it. A term other than the two that were identified keeps its mark under all three.
-/

def glue (n u v w : Nat) : Nat :=
  if (if w = v then u else w) = n - 1 then v else if w = v then u else w

theorem glue_ne {n u v w : Nat} (hwv : w ≠ v) (hwn : w ≠ n - 1) : glue n u v w = w := by
  unfold glue
  rw [if_neg hwv, if_neg hwn]

theorem glue_v {n u v : Nat} (hu : u ≠ n - 1) : glue n u v v = u := by
  unfold glue
  rw [if_pos rfl, if_neg hu]

theorem glue_last {n u v w : Nat} (hw : w = n - 1) (hwv : w ≠ v) : glue n u v w = v := by
  unfold glue
  rw [if_neg hwv, if_pos hw]

theorem glue_lt {n u v w : Nat} (hu : u < n) (hv : v < n) (hne : u ≠ v) (hw : w < n) :
    glue n u v w < n - 1 := by
  unfold glue
  by_cases h1 : w = v
  · rw [if_pos h1]
    by_cases h2 : u = n - 1
    · rw [if_pos h2]
      omega
    · rw [if_neg h2]
      omega
  · rw [if_neg h1]
    by_cases h2 : w = n - 1
    · rw [if_pos h2]
      omega
    · rw [if_neg h2]
      omega

theorem glue_both {n u v : Nat} (hu : u < n) (hv : v < n) (hne : u ≠ v) :
    glue n u v u = glue n u v v := by
  by_cases huL : u = n - 1
  · have hgu : glue n u v u = v := glue_last huL hne
    have hgv : glue n u v v = v := by
      unfold glue
      rw [if_pos rfl, if_pos huL]
    rw [hgu, hgv]
  · have hgu : glue n u v u = u := glue_ne hne huL
    have hgv : glue n u v v = u := glue_v huL
    rw [hgu, hgv]

/-- Only the two identified terms land on the merged term. -/
theorem glue_preimage {n u v w : Nat} (hu : u < n) (hv : v < n) (hne : u ≠ v) (hw : w < n)
    (h : glue n u v w = glue n u v u) : w = u ∨ w = v := by
  by_cases huL : u = n - 1
  · have hgu : glue n u v u = v := glue_last huL hne
    by_cases hwv : w = v
    · exact Or.inr hwv
    · by_cases hwu : w = u
      · exact Or.inl hwu
      · have hgw : glue n u v w = w := glue_ne hwv (by rw [← huL]; exact hwu)
        rw [hgu, hgw] at h
        exact absurd h hwv
  · by_cases hvL : v = n - 1
    · have hgu : glue n u v u = u := glue_ne hne huL
      by_cases hwv : w = v
      · exact Or.inr hwv
      · by_cases hwu : w = u
        · exact Or.inl hwu
        · have hwn : w ≠ n - 1 := by rw [← hvL]; exact hwv
          have hgw : glue n u v w = w := glue_ne hwv hwn
          rw [hgu, hgw] at h
          exact absurd h hwu
    · have hgu : glue n u v u = u := glue_ne hne huL
      by_cases hwu : w = u
      · exact Or.inl hwu
      · by_cases hwv : w = v
        · exact Or.inr hwv
        · by_cases hwn : w = n - 1
          · have hgw : glue n u v w = v := glue_last hwn hwv
            rw [hgu, hgw] at h
            exact absurd h hne.symm
          · have hgw : glue n u v w = w := glue_ne hwv hwn
            rw [hgu, hgw] at h
            exact absurd h hwu

def idNever (n u v : Nat) (F : Nat → Bool) (w : Nat) : Bool :=
  decide (w < n - 1) && belowOr n (fun w' =>
    F w' && decide (w' ≠ u) && decide (w' ≠ v) && decide (glue n u v w' = w))

def idEither (n u v : Nat) (F : Nat → Bool) (w : Nat) : Bool :=
  decide (w < n - 1) && belowOr n (fun w' => F w' && decide (glue n u v w' = w))

def belowAnd : Nat → (Nat → Bool) → Bool
  | 0, _ => true
  | i + 1, p => belowAnd i p && p i

def idBoth (n u v : Nat) (F : Nat → Bool) (w : Nat) : Bool :=
  decide (w < n - 1) && belowAnd n (fun w' => !decide (glue n u v w' = w) || F w')

theorem belowAnd_iff (n : Nat) (p : Nat → Bool) :
    belowAnd n p = true ↔ ∀ i, i < n → p i = true := by
  induction n with
  | zero =>
    constructor
    · intro _ i hi
      exact False.elim (Nat.not_lt_zero i hi)
    · intro _
      rfl
  | succ n ih =>
    rw [belowAnd, Bool.and_eq_true, ih]
    constructor
    · rintro ⟨hall, hp⟩ i hi
      by_cases hie : i = n
      · subst hie
        exact hp
      · exact hall i (by omega)
    · intro hall
      exact ⟨fun i hi => hall i (Nat.lt_succ_of_lt hi), hall n (Nat.lt_succ_self n)⟩

theorem and4_true {a b c d : Bool} :
    ((a && b) && c) && d = true ↔ a = true ∧ b = true ∧ c = true ∧ d = true := by
  cases a <;> cases b <;> cases c <;> cases d <;> simp

theorem idNever_iff {n u v w : Nat} {F : Nat → Bool} :
    idNever n u v F w = true ↔
      w < n - 1 ∧ ∃ w', w' < n ∧ F w' = true ∧ w' ≠ u ∧ w' ≠ v ∧ glue n u v w' = w := by
  unfold idNever
  rw [Bool.and_eq_true, decide_eq_true_eq, belowOr_iff]
  constructor
  · rintro ⟨hw, w', hw', hp⟩
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hp
    obtain ⟨⟨⟨hF, hu⟩, hv⟩, hg⟩ := hp
    exact ⟨hw, w', hw', hF, hu, hv, hg⟩
  · rintro ⟨hw, w', hw', hF, hu, hv, hg⟩
    refine ⟨hw, w', hw', ?_⟩
    simp [hF, hu, hv, hg]

theorem idEither_iff {n u v w : Nat} {F : Nat → Bool} :
    idEither n u v F w = true ↔
      w < n - 1 ∧ ∃ w', w' < n ∧ F w' = true ∧ glue n u v w' = w := by
  unfold idEither
  rw [Bool.and_eq_true, decide_eq_true_eq, belowOr_iff]
  constructor
  · rintro ⟨hw, w', hw', hp⟩
    rw [Bool.and_eq_true, decide_eq_true_eq] at hp
    exact ⟨hw, w', hw', hp.1, hp.2⟩
  · rintro ⟨hw, w', hw', hF, hg⟩
    exact ⟨hw, w', hw', by simp [hF, hg]⟩

theorem idBoth_iff {n u v w : Nat} {F : Nat → Bool} :
    idBoth n u v F w = true ↔
      w < n - 1 ∧ ∀ w', w' < n → glue n u v w' = w → F w' = true := by
  unfold idBoth
  rw [Bool.and_eq_true, decide_eq_true_eq, belowAnd_iff]
  constructor
  · rintro ⟨hw, hall⟩
    refine ⟨hw, fun w' hw' hg => ?_⟩
    have hp := hall w' hw'
    rw [Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at hp
    exact Or.elim hp (fun hn => absurd hg hn) id
  · rintro ⟨hw, hall⟩
    refine ⟨hw, fun w' hw' => ?_⟩
    by_cases hg : glue n u v w' = w
    · rw [decide_eq_true_iff.mpr hg]
      exact hall w' hw' hg
    · rw [decide_eq_false_iff_not.mpr hg]
      rfl

/-- Layer: formal distinction. C-I3 leaves the merged term unfilled, whatever the marks were. -/
theorem cI3_merged_unfilled {n u v : Nat} (F : Nat → Bool) (hu : u < n) (hv : v < n)
    (hne : u ≠ v) : idNever n u v F (glue n u v u) = false := by
  cases h : idNever n u v F (glue n u v u) with
  | false => rfl
  | true =>
    obtain ⟨_, w', hw', _, hu', hv', hg⟩ := idNever_iff.mp h
    have := glue_preimage hu hv hne hw' hg
    cases this with
    | inl e => exact absurd e hu'
    | inr e => exact absurd e hv'

/-- Layer: formal distinction. C-I1 fills the merged term exactly when either identified term was filled. -/
theorem cI1_merge_iff {n u v : Nat} {F : Nat → Bool} (hu : u < n) (hv : v < n) (hne : u ≠ v) :
    idEither n u v F (glue n u v u) = true ↔ F u = true ∨ F v = true := by
  rw [idEither_iff]
  constructor
  · rintro ⟨_, w', hw', hF, hg⟩
    have := glue_preimage hu hv hne hw' hg
    cases this with
    | inl e =>
      subst e
      exact Or.inl hF
    | inr e =>
      subst e
      exact Or.inr hF
  · intro hF
    refine ⟨glue_lt hu hv hne hu, ?_⟩
    cases hF with
    | inl hFu => exact ⟨u, hu, hFu, rfl⟩
    | inr hFv => exact ⟨v, hv, hFv, (glue_both hu hv hne).symm⟩

/-- Layer: formal distinction. C-I2 fills the merged term exactly when both identified terms were filled. -/
theorem cI2_merge_iff {n u v : Nat} {F : Nat → Bool} (hu : u < n) (hv : v < n) (hne : u ≠ v) :
    idBoth n u v F (glue n u v u) = true ↔ F u = true ∧ F v = true := by
  rw [idBoth_iff]
  constructor
  · rintro ⟨_, hall⟩
    exact ⟨hall u hu rfl, hall v hv (glue_both hu hv hne).symm⟩
  · rintro ⟨hFu, hFv⟩
    refine ⟨glue_lt hu hv hne hu, fun w' hw' hg => ?_⟩
    have := glue_preimage hu hv hne hw' hg
    cases this with
    | inl e => subst e; exact hFu
    | inr e => subst e; exact hFv

/-- Layer: formal distinction. A filled term that was not identified stays filled under C-I3. -/
theorem cI3_keeps_bystander {n u v w' : Nat} {F : Nat → Bool} (hu : u < n) (hv : v < n)
    (hne : u ≠ v) (hw' : w' < n) (hu' : w' ≠ u) (hv' : w' ≠ v) (hF : F w' = true) :
    idNever n u v F (glue n u v w') = true := by
  exact idNever_iff.mpr ⟨glue_lt hu hv hne hw', w', hw', hF, hu', hv', rfl⟩

def bothFilled (x : Nat) : Bool := decide (x = 0) || decide (x = 1)

def oneFilledMark (x : Nat) : Bool := decide (x = 0)

def bystander (x : Nat) : Bool := decide (x = 2)

/-- Layer: formal distinction. Both terms filled: C-I1 and C-I2 keep the mark, C-I3 clears it.
Exactly one term filled: only C-I1 keeps it. C-I3 is not the witness already given for C-I2. -/
theorem cI3_differs_on_two_terms :
    idEither 2 0 1 bothFilled (glue 2 0 1 0) = true ∧
      idBoth 2 0 1 bothFilled (glue 2 0 1 0) = true ∧
      idNever 2 0 1 bothFilled (glue 2 0 1 0) = false ∧
      idEither 2 0 1 oneFilledMark (glue 2 0 1 0) = true ∧
      idBoth 2 0 1 oneFilledMark (glue 2 0 1 0) = false ∧
      idNever 2 0 1 oneFilledMark (glue 2 0 1 0) = false ∧
      idNever 3 0 1 bystander (glue 3 0 1 2) = true ∧
      idNever 3 0 1 bystander (glue 3 0 1 0) = false := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ## Rank on zero-loop antisymmetric tables

An entry table is built from upper values `c x y` (`x < y`), with a zero diagonal and
`entry y x = - entry x y`. Gradients are `g x - g y`. On this class the around-sums vanish
on gradients, and they are integer combinations of the `C(n − 1, 2)` cone sums
`around c 0 x y`. Those cone values are free coordinates of the quotient by gradients.
A family decides when it forces every cone coordinate to zero. That is the equality of its
rank with `C(n − 1, 2)`.
-/

def entry (c : Nat → Nat → Int) (x y : Nat) : Int :=
  if x = y then 0 else if x < y then c x y else - c y x

def around (c : Nat → Nat → Int) (x y z : Nat) : Int :=
  entry c x y + entry c y z + entry c z x

theorem entry_zero (c : Nat → Nat → Int) (x : Nat) : entry c x x = 0 := by
  unfold entry
  rw [if_pos rfl]

theorem entry_swap (c : Nat → Nat → Int) (x y : Nat) : entry c y x = - entry c x y := by
  unfold entry
  by_cases h : x = y
  · subst h
    rw [if_pos rfl]
    exact Int.neg_zero.symm
  · by_cases hxy : x < y
    · have hyx : ¬ y < x := by omega
      rw [if_neg (Ne.symm h), if_neg hyx, if_neg h, if_pos hxy]
    · have hyx : y < x := by omega
      rw [if_neg (Ne.symm h), if_pos hyx, if_neg h, if_neg hxy]
      rw [Int.neg_neg]

theorem twoWay_zero (c : Nat → Nat → Int) (x y : Nat) : entry c x y + entry c y x = 0 := by
  rw [entry_swap]
  exact Int.add_left_neg _

/-- Layer: structural obstruction. Every around-sum is an integer combination of the three
cone sums through term `0`. The around-space therefore has rank at most the number of those cones. -/
theorem around_as_cone (c : Nat → Nat → Int) (x y z : Nat) :
    around c x y z = around c 0 x y + around c 0 y z + around c 0 z x := by
  unfold around
  have h1 := twoWay_zero c 0 x
  have h2 := twoWay_zero c 0 y
  have h3 := twoWay_zero c 0 z
  omega

def IsGradient (n : Nat) (c : Nat → Nat → Int) : Prop :=
  ∃ g : Nat → Int, ∀ x y, x < n → y < n → entry c x y = g x - g y

/-- Layer: structural obstruction. On this class, gradients are exactly the tables whose cone sums vanish. -/
theorem isGradient_iff_cone (n : Nat) (c : Nat → Nat → Int) :
    IsGradient n c ↔ ∀ x y, 0 < x → x < y → y < n → around c 0 x y = 0 := by
  constructor
  · rintro ⟨g, hg⟩ x y hx hxy hy
    have h0 : (0 : Nat) < n := by omega
    have e0 := hg 0 x h0 (by omega)
    have ex := hg x y (by omega) hy
    have ey := hg y 0 hy h0
    unfold around
    rw [e0, ex, ey]
    omega
  · intro h
    refine ⟨fun i => entry c i 0, ?_⟩
    intro x y hx hy
    change entry c x y = entry c x 0 - entry c y 0
    by_cases hxy : x = y
    · subst hxy
      rw [entry_zero]
      omega
    · by_cases hx0 : x = 0
      · subst hx0
        rw [entry_zero, Int.zero_sub]
        have hs : entry c y 0 = - entry c 0 y := entry_swap c 0 y
        rw [hs, Int.neg_neg]
      · by_cases hy0 : y = 0
        · subst hy0
          rw [entry_zero, Int.sub_zero]
        · by_cases hlt : x < y
          · have hcone := h x y (by omega) hlt hy
            unfold around at hcone
            have h0x : entry c 0 x = - entry c x 0 := by
              have hs : entry c x 0 = - entry c 0 x := entry_swap c 0 x
              calc
                entry c 0 x = - - entry c 0 x := (Int.neg_neg _).symm
                _ = - entry c x 0 := by rw [← hs]
            rw [h0x] at hcone
            omega
          · have hlt' : y < x := by omega
            have hcone := h y x (by omega) hlt' hx
            unfold around at hcone
            have hyx : entry c y x = - entry c x y := by
              have hs : entry c x y = - entry c y x := entry_swap c y x
              calc
                entry c y x = - - entry c y x := (Int.neg_neg _).symm
                _ = - entry c x y := by rw [← hs]
            have h0y : entry c 0 y = - entry c y 0 := by
              have hs : entry c y 0 = - entry c 0 y := entry_swap c 0 y
              calc
                entry c 0 y = - - entry c 0 y := (Int.neg_neg _).symm
                _ = - entry c y 0 := by rw [← hs]
            rw [hyx, h0y] at hcone
            omega

def realize (v : Nat → Nat → Int) : Nat → Nat → Int :=
  fun x y => if 0 < x ∧ x < y then v x y else 0

theorem realize_star (v : Nat → Nat → Int) (x : Nat) : realize v 0 x = 0 := by
  unfold realize
  rw [if_neg (fun h => absurd h.1 (by decide : ¬ (0 : Nat) < 0))]

theorem entry_realize_from0 (v : Nat → Nat → Int) {x : Nat} (hx : 0 < x) :
    entry (realize v) 0 x = 0 := by
  unfold entry
  have hne : (0 : Nat) ≠ x := by omega
  rw [if_neg hne, if_pos hx, realize_star]

theorem entry_realize_to0 (v : Nat → Nat → Int) {y : Nat} (hy : 0 < y) :
    entry (realize v) y 0 = 0 := by
  unfold entry
  have hne : y ≠ 0 := by omega
  have hlt : ¬ y < 0 := by omega
  simp [if_neg hne, if_neg hlt, realize_star]

theorem entry_realize_pair (v : Nat → Nat → Int) {x y : Nat} (hxy : x < y) :
    entry (realize v) x y = if 0 < x then v x y else 0 := by
  unfold entry
  have hne : x ≠ y := by omega
  rw [if_neg hne, if_pos hxy]
  unfold realize
  by_cases hx : 0 < x
  · rw [if_pos (And.intro hx hxy), if_pos hx]
  · rw [if_neg (fun h => hx h.1), if_neg hx]

/-- Layer: structural obstruction. Cone sums may be prescribed independently. They are free coordinates. -/
theorem around_realize (v : Nat → Nat → Int) {x y : Nat} (hx : 0 < x) (hxy : x < y) :
    around (realize v) 0 x y = v x y := by
  unfold around
  rw [entry_realize_from0 v hx, entry_realize_to0 v (by omega : 0 < y), entry_realize_pair v hxy,
    if_pos hx]
  simp [Int.zero_add, Int.add_zero]

def InCone (n x y z : Nat) : Prop :=
  x = 0 ∧ 0 < y ∧ y < z ∧ z < n

def ConeExcept (a b n x y z : Nat) : Prop :=
  InCone n x y z ∧ (y ≠ a ∨ z ≠ b)

def Decides (n : Nat) (holds : Nat → Nat → Nat → Prop) : Prop :=
  ∀ c, (∀ x y z, x < n → y < n → z < n → x ≠ y → y ≠ z → x ≠ z →
      holds x y z → around c x y z = 0) → IsGradient n c

/-- Full rank: the around-sums force every cone coordinate. There are `rankTarget n` of them. -/
def FullRank (n : Nat) (holds : Nat → Nat → Nat → Prop) : Prop :=
  ∀ c, (∀ x y z, x < n → y < n → z < n → x ≠ y → y ≠ z → x ≠ z →
      holds x y z → around c x y z = 0) →
    ∀ x y, 0 < x → x < y → y < n → around c 0 x y = 0

def rankTarget (n : Nat) : Nat := choose2 (n - 1)

/-- Layer: structural obstruction. `rankTarget n = C(n − 1, 2) = (n − 1) · (n − 2) / 2`. -/
theorem rankTarget_binom (n : Nat) : 2 * rankTarget n = (n - 1) * (n - 2) := by
  unfold rankTarget
  have h := choose2_double (n - 1)
  have : (n - 1) - 1 = n - 2 := by omega
  rwa [this] at h

/-- Layer: structural obstruction. The quotient has `C(n − 1, 2)` coordinates, counted by `pairCount`. -/
theorem rankTarget_eq_pairCount (n : Nat) : rankTarget n = pairCount n := by
  unfold rankTarget
  exact (pairCount_eq n).symm

/-- Layer: structural obstruction. Deciding is having rank `C(n − 1, 2)`: forcing every cone coordinate. -/
theorem decides_iff_fullRank (n : Nat) (holds : Nat → Nat → Nat → Prop) :
    Decides n holds ↔ FullRank n holds := by
  constructor
  · intro h c hk x y hx hxy hy
    exact (isGradient_iff_cone n c).mp (h c hk) x y hx hxy hy
  · intro h c hk
    exact (isGradient_iff_cone n c).mpr (h c hk)

/-- Layer: structural obstruction. The cone through term `0` has full rank, so it decides. -/
theorem cone_fullRank (n : Nat) : FullRank n (InCone n) := by
  intro c hk x y hx hxy hy
  exact hk 0 x y (by omega) (by omega) hy (by omega) (by omega) (by omega) ⟨rfl, hx, hxy, hy⟩

theorem cone_decides (n : Nat) : Decides n (InCone n) :=
  (decides_iff_fullRank n _).mpr (cone_fullRank n)

def spike (a b x y : Nat) : Int :=
  if x = a ∧ y = b then 1 else 0

/-- Layer: structural obstruction. Removing one cone triple drops the rank: that family does not decide. -/
theorem cone_drop_not_fullRank {a b n : Nat} (ha : 0 < a) (hab : a < b) (hb : b < n) :
    ¬ FullRank n (ConeExcept a b n) := by
  intro h
  let c := realize (spike a b)
  have hone : around c 0 a b = 1 := by
    rw [around_realize (spike a b) ha hab, spike, if_pos (And.intro rfl rfl)]
  have hzero : around c 0 a b = 0 := by
    refine h c ?_ a b ha hab hb
    intro x y z _ _ _ _ _ _ hex
    obtain ⟨rfl, hy0, hyz, _⟩ := hex.1
    have hdiff : y ≠ a ∨ z ≠ b := hex.2
    rw [around_realize (spike a b) hy0 hyz]
    by_cases hp : y = a ∧ z = b
    · rcases hp with ⟨rfl, rfl⟩
      cases hdiff with
      | inl hya => exact absurd rfl hya
      | inr hzb => exact absurd rfl hzb
    · rw [spike, if_neg hp]
  omega

/-- Layer: structural obstruction. Minimum rank of a deciding family.

Task: tell an exact gradient from the other zero-loop antisymmetric tables on `n` terms,
using sums around triples. Comparison class: families of ordered triples of distinct terms
below `n`. Cost: how many of the `rankTarget n` cone coordinates the family forces; full
rank means all of them. Value: `C(n − 1, 2)`. The cone attains it. Each one-triple deletion
of the cone is a family whose cost is short of the minimum, and it does not decide.
Fence: `FullRank`/`rankTarget` are cone-coordinate notions. This file defines no
matrix/linear-map rank and proves no minimum-cardinality deciding family.
-/
theorem rank_is_minimum (n : Nat) :
    Decides n (InCone n) ∧ FullRank n (InCone n) ∧
      rankTarget n = pairCount n ∧ 2 * rankTarget n = (n - 1) * (n - 2) ∧
      ∀ a b, 0 < a → a < b → b < n → ¬ Decides n (ConeExcept a b n) := by
  refine ⟨cone_decides n, cone_fullRank n, rankTarget_eq_pairCount n, rankTarget_binom n, ?_⟩
  intro a b ha hab hb hdec
  exact cone_drop_not_fullRank ha hab hb ((decides_iff_fullRank n _).mp hdec)

end WitnessedDifference.H3SeedTwentyfourthFifth
