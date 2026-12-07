import Init.Data.Rat.Lemmas

namespace RationalChshGluing

abbrev Strategy := Bool × Bool × Bool × Bool
abbrev Cell := Bool × Bool × Bool × Bool
abbrev Table := Cell → Rat
abbrev Weights := List (Rat × Strategy)

def cells : List Cell :=
  [false, true].flatMap fun x => [false, true].flatMap fun y =>
    [false, true].flatMap fun a => [false, true].map fun b => (x, y, a, b)

def wins (c : Cell) : Bool :=
  Bool.xor c.2.2.1 c.2.2.2 == (c.1 && c.2.1)

def coefficient (c : Cell) : Rat := if wins c then 1 else -1

def sumOn {α : Type} (f : α → Rat) : List α → Rat
  | [] => 0
  | e :: es => f e + sumOn f es

def score (table : Table) : Rat := sumOn (fun c => coefficient c * table c) cells

def distance (p q : Table) : Rat := sumOn (fun c => (p c - q c).abs) cells

def deterministic (s : Strategy) (c : Cell) : Rat :=
  let (a0, a1, b0, b1) := s
  let (x, y, a, b) := c
  if (if x then a1 else a0) == a && (if y then b1 else b0) == b then 1 else 0

def marginal (weights : Weights) (c : Cell) : Rat :=
  sumOn (fun entry => entry.1 * deterministic entry.2 c) weights

def mass (weights : Weights) : Rat := sumOn Prod.fst weights

def Nonnegative (weights : Weights) : Prop := ∀ entry ∈ weights, 0 ≤ entry.1

def Local (table : Table) : Prop :=
  ∃ weights, Nonnegative weights ∧ mass weights = 1 ∧ table = marginal weights

def ValidRows (table : Table) : Prop :=
  (∀ c, 0 ≤ table c) ∧ ∀ x y,
    table (x, y, false, false) + table (x, y, false, true) +
      table (x, y, true, false) + table (x, y, true, true) = 1

def UniformSingles (table : Table) : Prop :=
  ∀ x y a b, table (x, y, a, false) + table (x, y, a, true) = 1/2 ∧
    table (x, y, false, b) + table (x, y, true, b) = 1/2

def Decomposition (table : Table) (localMass : Rat) : Prop :=
  ∃ localTable residual, Local localTable ∧ ValidRows residual ∧ 0 ≤ localMass ∧
    localMass ≤ 1 ∧ table = fun c => localMass * localTable c + (1 - localMass) * residual c

def Subdecomposition (table : Table) (localMass : Rat) : Prop :=
  ∃ weights residual, Nonnegative weights ∧ mass weights = localMass ∧ ValidRows residual ∧
    localMass ≤ 1 ∧ table = fun c => marginal weights c + (1 - localMass) * residual c

private theorem sum_add {α : Type} (f g : α → Rat) (es : List α) :
    sumOn (fun e => f e + g e) es = sumOn f es + sumOn g es := by
  induction es with
  | nil => simp [sumOn, Rat.add_zero]
  | cons e es ih => simp only [sumOn, ih]; grind

private theorem sum_scale {α : Type} (k : Rat) (f : α → Rat) (es : List α) :
    sumOn (fun e => k * f e) es = k * sumOn f es := by
  induction es with
  | nil => simp [sumOn]
  | cons e es ih => simp only [sumOn, ih, Rat.mul_add]

private theorem sum_mono {α : Type} (f g : α → Rat) (es : List α)
    (bounded : ∀ e ∈ es, f e ≤ g e) : sumOn f es ≤ sumOn g es := by
  induction es with
  | nil => exact Rat.le_refl
  | cons e es ih =>
    have head := bounded e List.mem_cons_self
    have tail := ih (fun t ht => bounded t (List.mem_cons_of_mem e ht))
    exact Rat.le_trans (Rat.add_le_add_right.mpr head) (Rat.add_le_add_left.mpr tail)

private theorem score_add (p q : Table) :
    score (fun c => p c + q c) = score p + score q := by
  simp only [score, Rat.mul_add, sum_add]

private theorem score_scale (k : Rat) (p : Table) :
    score (fun c => k * p c) = k * score p := by
  unfold score
  rw [show (fun c => coefficient c * (k * p c)) = (fun c => k * (coefficient c * p c)) by
    funext c
    rw [← Rat.mul_assoc, Rat.mul_comm (coefficient c) k, Rat.mul_assoc], sum_scale]

theorem deterministic_score (s : Strategy) :
    score (deterministic s) = 2 ∨ score (deterministic s) = -2 := by
  obtain ⟨a0, a1, b0, b1⟩ := s
  cases a0 <;> cases a1 <;> cases b0 <;> cases b1 <;> decide +kernel

private theorem score_marginal (weights : Weights) :
    score (marginal weights) = sumOn (fun e => e.1 * score (deterministic e.2)) weights := by
  induction weights with
  | nil => decide +kernel
  | cons e es ih =>
    change score (fun c => e.1 * deterministic e.2 c + marginal es c) = _
    rw [score_add, score_scale, ih]
    rfl

private theorem weighted_score_bound (weights : Weights) (nonnegative : Nonnegative weights) :
    score (marginal weights) ≤ 2 * mass weights := by
  rw [score_marginal]
  have bound := sum_mono (fun e : Rat × Strategy => e.1 * score (deterministic e.2))
      (fun e => 2 * e.1) weights (by
    intro entry member
    have nonneg := nonnegative entry member
    rcases deterministic_score entry.2 with two | negTwo
    · rw [two, Rat.mul_comm]
      exact Rat.le_refl
    · rw [negTwo, Rat.mul_comm entry.1]
      exact Rat.mul_le_mul_of_nonneg_right (by decide) nonneg)
  rw [sum_scale] at bound
  exact bound

theorem local_score_bound (p : Table) (locality : Local p) : score p ≤ 2 := by
  rcases locality with ⟨weights, nonnegative, normalized, rfl⟩
  simpa only [normalized, Rat.mul_one] using weighted_score_bound weights nonnegative

private theorem le_abs (v : Rat) : v ≤ v.abs := by
  rcases (Rat.le_total : 0 ≤ v ∨ v ≤ 0) with pos | neg
  · rw [Rat.abs_of_nonneg pos]
    exact Rat.le_refl
  · exact Rat.le_trans neg Rat.abs_nonneg

theorem score_gap_le_distance (p q : Table) : score p - score q ≤ distance p q := by
  have identity : score (fun c => p c - q c) = score p - score q := by
    simp only [Rat.sub_eq_add_neg]
    rw [score_add, show (fun c => -q c) = (fun c => (-1 : Rat) * q c) by
      funext c; rw [Rat.neg_mul, Rat.one_mul], score_scale, Rat.neg_mul, Rat.one_mul]
  rw [← identity]
  apply sum_mono
  intro c _
  unfold coefficient
  cases wins c <;> simp only [Bool.false_eq_true, ↓reduceIte, Rat.neg_mul, Rat.one_mul]
  · simpa only [Rat.abs_neg] using le_abs (-(p c - q c))
  · exact le_abs _

theorem repair_lower_bound (p q : Table) (locality : Local q) :
    score p - 2 ≤ distance p q := by
  have localBound := local_score_bound q locality
  have gap := score_gap_le_distance p q
  grind

theorem normalized_score_bound (p : Table) (valid : ValidRows p) : score p ≤ 4 := by
  have bound := sum_mono (fun c => coefficient c * p c) p cells (fun c _ => by
    unfold coefficient
    cases wins c <;> simp only [Bool.false_eq_true, ↓reduceIte, Rat.neg_mul, Rat.one_mul]
    · have nonnegative := valid.1 c
      grind
    · exact Rat.le_refl)
  have row00 := valid.2 false false
  have row01 := valid.2 false true
  have row10 := valid.2 true false
  have row11 := valid.2 true true
  change score p ≤ sumOn p cells at bound
  have total : sumOn p cells = 4 := by
    simp [cells, sumOn, Rat.add_zero]
    grind
  rwa [total] at bound

theorem decomposition_score_bound (p : Table) (weight : Rat)
    (mixed : Decomposition p weight) : score p ≤ 4 - 2 * weight := by
  obtain ⟨q, r, locality, valid, nonneg, atMostOne, rfl⟩ := mixed
  rw [score_add, score_scale, score_scale]
  have remainder : 0 ≤ 1 - weight := (Rat.le_iff_sub_nonneg _ _).mp atMostOne
  have boundedLocal := Rat.mul_le_mul_of_nonneg_left (local_score_bound q locality) nonneg
  have boundedResidual := Rat.mul_le_mul_of_nonneg_left (normalized_score_bound r valid) remainder
  grind

def fromLoss (loss : Bool → Bool → Rat) (c : Cell) : Rat :=
  if wins c then (1 - loss c.1 c.2.1) / 2 else loss c.1 c.2.1 / 2

def isotropic : Table := fromLoss (fun _ _ => 3 / 20)
def asymmetric : Table := fromLoss (fun x y => if x && y then 81 / 250 else 1 / 10)
def prTable : Table := fromLoss (fun _ _ => 0)

-- The paired strategies for each sole failing setting pair (00, 01, 10, 11).
def pairedWeights (w00 w01 w10 w11 : Rat) : Weights :=
  [(w00, false,true,true,false), (w00, true,false,false,true),
   (w01, false,false,false,true), (w01, true,true,true,false),
   (w10, false,true,false,false), (w10, true,false,true,true),
   (w11, false,false,false,false), (w11, true,true,true,true)]

def byContext (v00 v01 v10 v11 : Rat) (x y : Bool) : Rat :=
  if x then (if y then v11 else v10) else (if y then v01 else v00)

theorem paired_marginal (v00 v01 v10 v11 : Rat) (c : Cell) :
    marginal (pairedWeights v00 v01 v10 v11) c =
      if wins c then v00 + v01 + v10 + v11 - byContext v00 v01 v10 v11 c.1 c.2.1
      else byContext v00 v01 v10 v11 c.1 c.2.1 := by
  obtain ⟨x, y, a, b⟩ := c
  cases x <;> cases y <;> cases a <;> cases b <;>
    simp [marginal, pairedWeights, sumOn, deterministic, byContext, wins, Rat.mul_one,
      Rat.mul_zero, Rat.add_zero, Rat.zero_add] <;> grind

def isotropicRepair : Weights := pairedWeights (1/8) (1/8) (1/8) (1/8)
def asymmetricRepair : Weights := pairedWeights (1/20) (1/20) (1/20) (7/20)
def asymmetricLocalPart : Weights := pairedWeights (25/312) (25/312) (25/312) (27/104)

private theorem paired_nonnegative (a b c d : Rat)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) :
    Nonnegative (pairedWeights a b c d) := by
  intro entry member
  simp only [pairedWeights, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with e | e | e | e | e | e | e | e <;> rw [e] <;> assumption

private theorem valid_pr : ValidRows prTable := by
  constructor
  · rintro ⟨x, y, a, b⟩
    cases x <;> cases y <;> cases a <;> cases b <;> decide +kernel
  · intro x y
    cases x <;> cases y <;> decide +kernel

def symmetricRows (a b c d : Rat) (cell : Cell) : Rat :=
  let lose := byContext a b c d cell.1 cell.2.1
  if wins cell then 1/2 - lose else lose

theorem symmetric_rows_score (a b c d : Rat) :
    score (symmetricRows a b c d) = 4 - 4 * (a + b + c + d) := by
  simp [score, cells, sumOn, symmetricRows, byContext, wins, coefficient, Rat.neg_mul,
    Rat.one_mul, Rat.add_zero]
  grind

theorem symmetric_rows_submixture (a b c d : Rat) :
    symmetricRows a b c d = fun cell =>
      marginal (pairedWeights a b c d) cell + (1 - 2 * (a + b + c + d)) * prTable cell := by
  funext cell
  rw [paired_marginal]
  unfold symmetricRows prTable fromLoss
  cases wins cell <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> grind

theorem symmetric_rows_maximum_local_mass (a b c d : Rat)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (budget : a + b + c + d ≤ 1/2) :
    (∀ weight, Subdecomposition (symmetricRows a b c d) weight → weight ≤ 2 * (a + b + c + d)) ∧
    Subdecomposition (symmetricRows a b c d) (2 * (a + b + c + d)) := by
  constructor
  · rintro weight ⟨weights, residual, nonneg, weightEq, valid, weightLe, split⟩
    have boundedLocal := weighted_score_bound weights nonneg
    have remainder := (Rat.le_iff_sub_nonneg _ _).mp weightLe
    have boundedResidual := Rat.mul_le_mul_of_nonneg_left (normalized_score_bound residual valid) remainder
    have observed := symmetric_rows_score a b c d
    rw [split, score_add, score_scale] at observed
    grind
  · refine ⟨pairedWeights a b c d, prTable, paired_nonnegative _ _ _ _ ha hb hc hd, ?_, valid_pr,
      by grind, symmetric_rows_submixture a b c d⟩
    simp [mass, pairedWeights, sumOn, Rat.add_zero]
    grind

theorem symmetric_rows_minimum_distance (a b c d : Rat)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (budget : a + b + c + d ≤ 1/2) :
    (∀ q, Local q → 2 - 4 * (a + b + c + d) ≤ distance (symmetricRows a b c d) q) ∧
    ∃ q, Local q ∧ distance (symmetricRows a b c d) q = 2 - 4 * (a + b + c + d) := by
  constructor
  · intro q locality
    have bound := repair_lower_bound (symmetricRows a b c d) q locality
    rw [symmetric_rows_score] at bound
    grind
  · let extra : Rat := 1/2 - (a + b + c + d)
    have extraNonnegative : 0 ≤ extra := (Rat.le_iff_sub_nonneg _ _).mp budget
    have lastNonnegative := Rat.add_nonneg hd extraNonnegative
    let weights := pairedWeights a b c (d + extra)
    refine ⟨marginal weights, ⟨weights, paired_nonnegative _ _ _ _ ha hb hc lastNonnegative, ?_, rfl⟩, ?_⟩
    · simp [weights, mass, pairedWeights, sumOn, extra, Rat.add_zero]
      grind
    · have entryDistance (cell : Cell) :
          ((symmetricRows a b c d) cell - marginal weights cell).abs =
            if cell.1 && cell.2.1 then extra else 0 := by
        dsimp only [weights]
        rw [paired_marginal]
        obtain ⟨x, y, u, v⟩ := cell
        have half : a + b + c + (d + extra) = 1/2 := by dsimp [extra]; grind
        rw [half]
        cases x <;> cases y <;> cases u <;> cases v <;>
          simp [symmetricRows, byContext, wins, Rat.sub_eq_add_neg] <;>
          (first
            | conv => rhs; rw [← Rat.abs_zero]
              congr 1 <;> grind
            | conv => rhs; rw [← Rat.abs_of_nonneg extraNonnegative]
              congr 1 <;> grind
            | conv => rhs; rw [← Rat.abs_of_nonneg extraNonnegative, ← Rat.abs_neg (x := extra)]
              congr 1 <;> grind)
      unfold distance
      simp [entryDistance, cells, sumOn, Rat.add_zero, Rat.zero_add, extra]
      grind

theorem archived_scores : score isotropic = 14/5 ∧ score asymmetric = 344/125 := by
  decide +kernel

theorem archived_full_support : (∀ c, 0 < isotropic c) ∧ (∀ c, 0 < asymmetric c) := by
  constructor <;> rintro ⟨x, y, a, b⟩ <;>
    cases x <;> cases y <;> cases a <;> cases b <;> decide +kernel

theorem archived_uniform_singles :
    UniformSingles isotropic ∧ UniformSingles asymmetric ∧ UniformSingles prTable := by
  refine ⟨?_, ?_, ?_⟩ <;> intro x y a b <;>
    cases x <;> cases y <;> cases a <;> cases b <;> decide +kernel

theorem isotropic_boundary_table :
    marginal isotropicRepair = fromLoss (fun _ _ => 1/4) := by
  funext ⟨x, y, a, b⟩
  cases x <;> cases y <;> cases a <;> cases b <;> decide +kernel

theorem three_zero_parities_force_constant (s : Strategy)
    (first : Bool.xor s.1 s.2.2.1 = false)
    (second : Bool.xor s.1 s.2.2.2 = false)
    (third : Bool.xor s.2.1 s.2.2.1 = false) :
    s = (false, false, false, false) ∨ s = (true, true, true, true) := by
  obtain ⟨a0, a1, b0, b1⟩ := s
  cases a0 <;> cases a1 <;> cases b0 <;> cases b1 <;> simp_all

theorem isotropic_minimum_distance :
    (∀ q, Local q → 4/5 ≤ distance isotropic q) ∧
      ∃ q, Local q ∧ distance isotropic q = 4/5 := by
  constructor
  · intro q locality
    have bound := repair_lower_bound isotropic q locality
    rw [archived_scores.1, show (14/5 : Rat) - 2 = 4/5 by decide +kernel] at bound
    exact bound
  · exact ⟨marginal isotropicRepair,
      ⟨isotropicRepair, paired_nonnegative _ _ _ _ (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide +kernel),
      by decide +kernel, rfl⟩, by decide +kernel⟩

theorem asymmetric_minimum_distance :
    (∀ q, Local q → 94/125 ≤ distance asymmetric q) ∧
      ∃ q, Local q ∧ distance asymmetric q = 94/125 := by
  constructor
  · intro q locality
    have bound := repair_lower_bound asymmetric q locality
    rw [archived_scores.2, show (344/125 : Rat) - 2 = 94/125 by decide +kernel] at bound
    exact bound
  · exact ⟨marginal asymmetricRepair,
      ⟨asymmetricRepair, paired_nonnegative _ _ _ _ (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide +kernel),
      by decide +kernel, rfl⟩, by decide +kernel⟩

theorem isotropic_maximum_local_mass :
    (∀ weight, Decomposition isotropic weight → weight ≤ 3/5) ∧ Decomposition isotropic (3/5) := by
  constructor
  · intro weight mixed
    have bound := decomposition_score_bound isotropic weight mixed
    rw [archived_scores.1] at bound
    grind
  · refine ⟨marginal isotropicRepair, prTable,
      ⟨isotropicRepair, paired_nonnegative _ _ _ _ (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide +kernel),
      by decide +kernel, rfl⟩, valid_pr, by decide +kernel, by decide +kernel, ?_⟩
    funext ⟨x, y, a, b⟩
    cases x <;> cases y <;> cases a <;> cases b <;> decide +kernel

theorem asymmetric_maximum_local_mass :
    (∀ weight, Decomposition asymmetric weight → weight ≤ 78/125) ∧ Decomposition asymmetric (78/125) := by
  constructor
  · intro weight mixed
    have bound := decomposition_score_bound asymmetric weight mixed
    rw [archived_scores.2] at bound
    grind
  · refine ⟨marginal asymmetricLocalPart, prTable,
      ⟨asymmetricLocalPart, paired_nonnegative _ _ _ _ (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide +kernel),
      by decide +kernel, rfl⟩, valid_pr, by decide +kernel, by decide +kernel, ?_⟩
    funext ⟨x, y, a, b⟩
    cases x <;> cases y <;> cases a <;> cases b <;> decide +kernel

#print axioms deterministic_score
#print axioms local_score_bound
#print axioms score_gap_le_distance
#print axioms repair_lower_bound
#print axioms normalized_score_bound
#print axioms decomposition_score_bound
#print axioms archived_scores
#print axioms paired_marginal
#print axioms symmetric_rows_score
#print axioms symmetric_rows_submixture
#print axioms symmetric_rows_maximum_local_mass
#print axioms symmetric_rows_minimum_distance
#print axioms archived_full_support
#print axioms archived_uniform_singles
#print axioms isotropic_boundary_table
#print axioms three_zero_parities_force_constant
#print axioms isotropic_minimum_distance
#print axioms asymmetric_minimum_distance
#print axioms isotropic_maximum_local_mass
#print axioms asymmetric_maximum_local_mass

end RationalChshGluing

namespace OddCycleRepair

open RationalChshGluing (sumOn)

abbrev Word := Nat → Bool
abbrev Table := Nat → Bool → Bool → Rat
abbrev Weights := List (Rat × Word)

def parity (bits : Word) : Nat → Bool
  | 0 => false
  | n + 1 => Bool.xor (parity bits n) (bits n)

def observed (n : Nat) (word : Word) (i : Nat) : Bool :=
  Bool.xor (word i) (word (if i + 1 = n then 0 else i + 1))

def flip (bits : Word) (edge : Nat) : Word :=
  fun i => if i = edge then !bits i else bits i

def realize (bits : Word) (start : Bool) : Word :=
  fun i => Bool.xor start (parity bits i)

private theorem parity_congr (a b : Word) (n : Nat) (same : ∀ i < n, a i = b i) :
    parity a n = parity b n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [parity, parity, ih (fun i hi => same i (by omega)), same n (by omega)]

private theorem prefix_cancel (a b c : Bool) :
    Bool.xor (Bool.xor a b) (Bool.xor b c) = Bool.xor a c := by
  cases a <;> cases b <;> cases c <;> decide

private theorem prefix_observed (n : Nat) (word : Word) (k : Nat) (before : k < n) :
    parity (observed n word) k = Bool.xor (word 0) (word k) := by
  induction k with
  | zero => cases word 0 <;> rfl
  | succ k ih =>
    rw [parity, ih (by omega)]
    simp only [observed, show k + 1 ≠ n by omega, ite_false, prefix_cancel]

theorem cycle_parity (n : Nat) (word : Word) : parity (observed n word) n = false := by
  cases n with
  | zero => rfl
  | succ k =>
    rw [parity, prefix_observed (k + 1) word k (by omega)]
    simp only [observed, ite_true, prefix_cancel, Bool.xor_self]

theorem odd_has_loss (n : Nat) (target word : Word) (odd : parity target n = true) :
    ∃ i < n, observed n word i ≠ target i := by
  classical
  apply Classical.byContradiction
  intro none
  have same i (hi : i < n) : observed n word i = target i := by
    apply Classical.byContradiction
    intro ne
    exact none ⟨i, hi, ne⟩
  have result := (parity_congr _ _ _ same).symm.trans (cycle_parity n word)
  rw [odd] at result
  contradiction

private theorem parity_flip (n : Nat) (bits : Word) (j : Nat) (inside : j < n) :
    parity (flip bits j) n = !parity bits n := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [parity, parity]
    by_cases edge : j = n
    · subst j
      have prior := parity_congr (flip bits n) bits n (fun i hi => by
        simp [flip, show i ≠ n by omega])
      rw [prior]
      simp only [flip, ite_true]
      cases parity bits n <;> cases bits n <;> rfl
    · rw [ih (by omega)]
      simp only [flip, Ne.symm edge, ite_false]
      cases parity bits n <;> cases bits n <;> rfl

private theorem realize_even (n : Nat) (bits : Word) (start : Bool) (even : parity bits n = false)
    (i : Nat) : observed n (realize bits start) i = bits i := by
  have unwrap (a b c : Bool) : Bool.xor (Bool.xor a b) (Bool.xor a (Bool.xor b c)) = c := by
    cases a <;> cases b <;> cases c <;> rfl
  unfold observed
  split
  · rename_i last
    have closes : Bool.xor (parity bits i) (bits i) = false := by
      change parity bits (i + 1) = false
      rwa [last]
    have stop : realize bits start 0 = realize bits start (i + 1) := by
      change Bool.xor start false = Bool.xor start (Bool.xor (parity bits i) (bits i))
      rw [closes]
    rw [stop]
    exact unwrap start (parity bits i) (bits i)
  · exact unwrap start (parity bits i) (bits i)

theorem sole_loss (n : Nat) (target : Word) (odd : parity target n = true)
    {j i : Nat} (inside : j < n) (start : Bool) :
    observed n (realize (flip target j) start) i = flip target j i := by
  apply realize_even n _ start _ i
  rw [parity_flip _ _ _ inside, odd]
  rfl

def total (n : Nat) (f : Nat → Rat) : Rat := sumOn f (List.range n)

private theorem sum_append {A : Type} (f : A → Rat) (xs ys : List A) :
    sumOn f (xs ++ ys) = sumOn f xs + sumOn f ys := by
  induction xs with
  | nil => simp [sumOn, Rat.zero_add]
  | cons x xs ih => simp only [List.cons_append, sumOn, ih, Rat.add_assoc]

private theorem total_succ (n : Nat) (f : Nat → Rat) :
    total (n + 1) f = total n f + f n := by
  rw [total, List.range_succ, sum_append]
  simp [sumOn, total, Rat.add_zero]

private theorem sum_congr {A : Type} {l : List A} {f g : A → Rat}
    (same : ∀ a ∈ l, f a = g a) : sumOn f l = sumOn g l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [sumOn, sumOn, same a List.mem_cons_self, ih (fun b h => same b (List.mem_cons_of_mem a h))]

private theorem sum_const_zero {A : Type} (l : List A) : sumOn (fun _ => 0) l = 0 := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [sumOn, ih, Rat.zero_add]

private theorem total_at (n j : Nat) (w : Rat) (inside : j < n) :
    total n (fun i => if i = j then w else 0) = w := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [total_succ]
    by_cases last : n = j
    · have zero : total n (fun i => if i = j then w else 0) = 0 := by
        calc
          _ = sumOn (fun _ => 0) (List.range n) := sum_congr (fun i hi => by
            have ne : i ≠ j := by have := List.mem_range.mp hi; omega
            simp only [ne, ite_false])
          _ = _ := sum_const_zero _
      rw [zero]
      simp only [last, ite_true, Rat.zero_add]
    · simp [last, ih (by omega), Rat.add_zero]

def lossBit (n : Nat) (target word : Word) (i : Nat) : Bool :=
  observed n word i != target i

def deterministic (n : Nat) (target word : Word) (i : Nat) (bad first : Bool) : Rat :=
  if lossBit n target word i = bad ∧ word i = first then 1 else 0

def marginal (n : Nat) (target : Word) (weights : Weights) : Table :=
  fun i bad first => sumOn (fun w => w.1 * deterministic n target w.2 i bad first) weights

def mass (weights : Weights) : Rat := sumOn Prod.fst weights

def Nonnegative (weights : Weights) : Prop := ∀ w ∈ weights, 0 ≤ w.1

def Local (n : Nat) (target : Word) (q : Table) : Prop :=
  ∃ w, Nonnegative w ∧ mass w = 1 ∧ q = marginal n target w

def fromLoss (loss : Nat → Rat) : Table :=
  fun i bad _ => if bad then loss i / 2 else (1 - loss i) / 2

def losing (q : Table) (i : Nat) : Rat := q i true false + q i true true

def rowMass (q : Table) (i : Nat) : Rat :=
  losing q i + (q i false false + q i false true)

def rowDistance (p q : Table) (i : Nat) : Rat :=
  (q i true false - p i true false).abs + (q i true true - p i true true).abs +
    ((q i false false - p i false false).abs + (q i false true - p i false true).abs)

def distance (n : Nat) (price : Nat → Rat) (p q : Table) : Rat :=
  total n (fun i => price i * rowDistance p q i)

private theorem det_losing (n : Nat) (target word : Word) (i : Nat) :
    losing (deterministic n target word) i = if lossBit n target word i then 1 else 0 := by
  unfold losing deterministic
  cases lossBit n target word i <;> cases word i <;> decide +kernel

private theorem det_mass (n : Nat) (target word : Word) (i : Nat) :
    rowMass (deterministic n target word) i = 1 := by
  unfold rowMass losing deterministic
  cases lossBit n target word i <;> cases word i <;> decide +kernel

private theorem losing_marginal (n : Nat) (target : Word) (w : Weights) (i : Nat) :
    losing (marginal n target w) i =
      sumOn (fun e => e.1 * losing (deterministic n target e.2) i) w := by
  induction w with
  | nil => simp [losing, marginal, sumOn, Rat.zero_add]
  | cons a w ih =>
    simp only [losing, marginal, sumOn, Rat.mul_add] at *
    grind

private theorem marginal_row_mass (n : Nat) (target : Word) (w : Weights) (i : Nat) :
    rowMass (marginal n target w) i = mass w := by
  induction w with
  | nil => simp [rowMass, losing, marginal, mass, sumOn, Rat.zero_add]
  | cons a w ih =>
    have head := det_mass n target a.2 i
    have part := congrArg (a.1 * ·) head
    simp only [rowMass, losing, marginal, mass, sumOn, Rat.mul_add, Rat.mul_one] at *
    grind

theorem local_losing (n : Nat) (target : Word) (odd : parity target n = true)
    {q : Table} (locality : Local n target q) : 1 ≤ total n (losing q) := by
  have detMin (word : Word) : 1 ≤ total n (losing (deterministic n target word)) := by
    obtain ⟨j, inside, mismatch⟩ := odd_has_loss n target word odd
    rw [← total_at n j 1 inside]
    apply RationalChshGluing.sum_mono
    intro i _
    rw [det_losing]
    by_cases equal : i = j
    · subst i
      simp [lossBit, mismatch]
    · cases lossBit n target word i <;> simp [equal] <;> decide
  obtain ⟨w, positive, normalized, rfl⟩ := locality
  have lower (entries : Weights) (nonnegative : Nonnegative entries) :
      mass entries ≤ total n (losing (marginal n target entries)) := by
    induction entries with
    | nil =>
      unfold mass total
      rw [sumOn, ← sum_const_zero (List.range n)]
      apply RationalChshGluing.sum_mono
      intro i _
      simp [losing_marginal, sumOn]
    | cons a w ih =>
      have tail := ih (fun e h => nonnegative e (List.mem_cons_of_mem a h))
      have first := Rat.mul_le_mul_of_nonneg_left (detMin a.2) (nonnegative a List.mem_cons_self)
      rw [Rat.mul_one] at first
      unfold total at *
      rw [show (losing (marginal n target (a :: w))) =
        (fun i => a.1 * losing (deterministic n target a.2) i + losing (marginal n target w) i) by
          funext i
          simp only [losing_marginal, sumOn],
        RationalChshGluing.sum_add, RationalChshGluing.sum_scale]
      exact Rat.le_trans (Rat.add_le_add_right.mpr first) (Rat.add_le_add_left.mpr tail)
  exact normalized ▸ lower w positive

private theorem row_gap (loss : Nat → Rat) (q : Table) (i : Nat) (unit : rowMass q i = 1) :
    2 * (losing q i - loss i) ≤ rowDistance (fromLoss loss) q i := by
  let a := q i true false - loss i / 2
  let b := q i true true - loss i / 2
  let c := q i false false - (1 - loss i) / 2
  let d := q i false true - (1 - loss i) / 2
  have first := RationalChshGluing.le_abs a
  have second := RationalChshGluing.le_abs b
  have third : -c ≤ c.abs := by rw [← Rat.abs_neg]; exact RationalChshGluing.le_abs (-c)
  have fourth : -d ≤ d.abs := by rw [← Rat.abs_neg]; exact RationalChshGluing.le_abs (-d)
  change 2 * (losing q i - loss i) ≤ a.abs + b.abs + (c.abs + d.abs)
  dsimp [a, b, c, d, rowMass, losing] at *
  grind

theorem priced_bound (n : Nat) (target : Word) (odd : parity target n = true)
    (price loss : Nat → Rat) (floor : Rat) (floorNonnegative : 0 ≤ floor)
    (cheaper : ∀ i < n, floor ≤ price i) {q : Table} (locality : Local n target q) :
    2 * floor * (1 - total n loss) ≤ distance n price (fromLoss loss) q := by
  have losingBound := local_losing n target odd locality
  obtain ⟨w, _, norm, rfl⟩ := locality
  have perEdge (i : Nat) (inside : i < n) :
      floor * (2 * (losing (marginal n target w) i - loss i)) ≤
        price i * rowDistance (fromLoss loss) (marginal n target w) i := by
    have unit := (marginal_row_mass n target w i).trans norm
    have gap := row_gap loss (marginal n target w) i unit
    have costNonnegative : 0 ≤ rowDistance (fromLoss loss) (marginal n target w) i := by
      unfold rowDistance
      exact Rat.add_nonneg (Rat.add_nonneg Rat.abs_nonneg Rat.abs_nonneg)
        (Rat.add_nonneg Rat.abs_nonneg Rat.abs_nonneg)
    exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_left gap floorNonnegative)
      (Rat.mul_le_mul_of_nonneg_right (cheaper i inside) costNonnegative)
  have weighted := RationalChshGluing.sum_mono _ _ (List.range n)
    (fun i hi => perEdge i (List.mem_range.mp hi))
  rw [RationalChshGluing.sum_scale, RationalChshGluing.sum_scale] at weighted
  have difference : total n (fun i => losing (marginal n target w) i - loss i) =
      total n (losing (marginal n target w)) - total n loss := by
    simp only [total, Rat.sub_eq_add_neg, RationalChshGluing.sum_add]
    rw [show (fun i => -(loss i)) = (fun i => (-1 : Rat) * loss i) by
      funext i; rw [Rat.neg_mul, Rat.one_mul], RationalChshGluing.sum_scale, Rat.neg_mul, Rat.one_mul]
  have gap : 1 - total n loss ≤ total n (losing (marginal n target w)) - total n loss := by
    simp only [Rat.sub_eq_add_neg]
    exact Rat.add_le_add_right.mpr losingBound
  have scaled := Rat.mul_le_mul_of_nonneg_left gap
    (Rat.mul_nonneg (by decide : (0 : Rat) ≤ 2) floorNonnegative)
  rw [← difference] at scaled
  calc
    _ ≤ (2 * floor) * total n (fun i => losing (marginal n target w) i - loss i) := scaled
    _ = floor * (2 * sumOn (fun i => losing (marginal n target w) i - loss i) (List.range n)) := by
      rw [Rat.mul_comm 2 floor, Rat.mul_assoc]
      rfl
    _ ≤ _ := weighted

def pairs (target : Word) (weights : Nat → Rat) (es : List Nat) : Weights :=
  es.flatMap fun j => [(weights j / 2, realize (flip target j) false),
                      (weights j / 2, realize (flip target j) true)]

private theorem pairs_sum (target : Word) (weights : Nat → Rat) (es : List Nat)
    (f : Rat × Word → Rat) :
    sumOn f (pairs target weights es) =
      sumOn (fun j => f (weights j / 2, realize (flip target j) false) +
        f (weights j / 2, realize (flip target j) true)) es := by
  induction es with
  | nil => rfl
  | cons j es ih =>
    rw [pairs, List.flatMap_cons, sum_append]
    simp only [sumOn, Rat.add_zero]
    exact congrArg (_ + ·) ih

private theorem pairs_nonnegative (target : Word) (weights : Nat → Rat) (es : List Nat)
    (nonnegative : ∀ j ∈ es, 0 ≤ weights j) : Nonnegative (pairs target weights es) := by
  intro w member
  obtain ⟨j, hj, belongs⟩ := List.mem_flatMap.mp member
  have half : 0 ≤ weights j / 2 := by
    apply Rat.le_of_mul_le_mul_right _ (by decide : (0 : Rat) < 2)
    simpa only [Rat.zero_mul, Rat.div_mul_cancel (by decide : (2 : Rat) ≠ 0)] using nonnegative j hj
  simp only [List.mem_cons, List.not_mem_nil, or_false] at belongs
  rcases belongs with h | h <;> simpa [h] using half

private theorem pairs_mass (target : Word) (weights : Nat → Rat) (es : List Nat) :
    mass (pairs target weights es) = sumOn weights es := by
  rw [mass, pairs_sum]
  apply sum_congr
  intro j _
  have h := Rat.div_mul_cancel (a := weights j) (by decide : (2 : Rat) ≠ 0)
  change weights j / 2 + weights j / 2 = weights j
  grind

private theorem pair_at (n : Nat) (target : Word) (odd : parity target n = true)
    (j i : Nat) (hj : j < n) (bad first : Bool) (w : Rat) :
    w * deterministic n target (realize (flip target j) false) i bad first +
      w * deterministic n target (realize (flip target j) true) i bad first =
      if (decide (i = j) : Bool) = bad then w else 0 := by
  have actual (start) : lossBit n target (realize (flip target j) start) i = decide (i = j) := by
    unfold lossBit
    rw [sole_loss n target odd hj start]
    by_cases equal : i = j
    · subst j
      cases h : target i <;> simp [flip, h]
    · cases h : target i <;> simp [flip, equal, h]
  simp only [deterministic, actual, realize]
  by_cases loses : (decide (i = j) : Bool) = bad
  · cases first <;> cases parity (flip target j) i <;>
      simp [loses, Rat.mul_one, Rat.mul_zero, Rat.zero_add, Rat.add_zero]
  · simp [loses, Rat.mul_zero, Rat.zero_add]

theorem paired_rows (n : Nat) (target : Word) (odd : parity target n = true)
    (weights : Nat → Rat) (unit : total n weights = 1) (i : Nat) (inside : i < n)
    (bad first : Bool) :
    marginal n target (pairs target weights (List.range n)) i bad first = fromLoss weights i bad first := by
  unfold marginal
  rw [pairs_sum]
  have sums : sumOn (fun j => weights j / 2 * deterministic n target (realize (flip target j) false)
      i bad first + weights j / 2 * deterministic n target (realize (flip target j) true) i bad first)
      (List.range n) = total n (fun j => if (decide (i = j) : Bool) = bad then weights j / 2 else 0) :=
    sum_congr (fun j hj => pair_at n target odd j i (List.mem_range.mp hj) bad first _)
  rw [sums]
  have hit : total n (fun j => if i = j then weights j / 2 else 0) = weights i / 2 := by
    rw [show total n (fun j => if i = j then weights j / 2 else 0) =
      total n (fun j => if j = i then weights i / 2 else 0) by
        apply sum_congr; intro j _
        by_cases h : j = i
        · subst j; rfl
        · simp [h, Ne.symm h]]
    exact total_at n i _ inside
  cases bad with
  | true => simpa only [decide_eq_true_eq, fromLoss, ite_true] using hit
  | false =>
    have half : total n (fun j => weights j / 2) = 1 / 2 := by
      simp only [total, Rat.div_def] at *
      rw [show (fun j => weights j * (2 : Rat)⁻¹) =
          (fun j => (2 : Rat)⁻¹ * weights j) by funext j; rw [Rat.mul_comm],
        RationalChshGluing.sum_scale, unit, Rat.mul_one, Rat.one_mul]
    have split : total n (fun j => if (decide (i = j) : Bool) = false then weights j / 2 else 0) +
        total n (fun j => if i = j then weights j / 2 else 0) = 1 / 2 := by
      rw [total, total, ← RationalChshGluing.sum_add, ← half]
      exact sum_congr (fun j _ => by by_cases h : i = j <;> simp [h, Rat.zero_add, Rat.add_zero])
    rw [hit] at split
    simp only [fromLoss, Bool.false_eq_true, ite_false]
    grind

theorem priced_minimum (n : Nat) (target : Word) (odd : parity target n = true)
    (price loss : Nat → Rat) (j : Nat) (inside : j < n)
    (nonnegative : ∀ i < n, 0 ≤ loss i) (cheapNonnegative : 0 ≤ price j)
    (cheap : ∀ i < n, price j ≤ price i) (budget : total n loss ≤ 1) :
    (∀ q, Local n target q → 2 * price j * (1 - total n loss) ≤ distance n price (fromLoss loss) q) ∧
    ∃ q, Local n target q ∧
      distance n price (fromLoss loss) q = 2 * price j * (1 - total n loss) := by
  refine ⟨fun q locality => priced_bound n target odd price loss _ cheapNonnegative cheap locality, ?_⟩
  let extra := 1 - total n loss
  have extraNonnegative : 0 ≤ extra := (Rat.le_iff_sub_nonneg _ _).mp budget
  let weights := fun i => loss i + if i = j then extra else 0
  have unit : total n weights = 1 := by
    have bump := total_at n j extra inside
    unfold total weights at *
    rw [RationalChshGluing.sum_add, bump]
    change total n loss + extra = 1
    dsimp [extra]
    grind
  refine ⟨marginal n target (pairs target weights (List.range n)),
    ⟨_, pairs_nonnegative _ _ _ (fun i hi => ?_), (pairs_mass _ _ _).trans unit, rfl⟩, ?_⟩
  · apply Rat.add_nonneg (nonnegative i (List.mem_range.mp hi))
    split
    · exact extraNonnegative
    · exact Rat.le_refl
  · have rows (i : Nat) (hi : i < n) :
        price i * rowDistance (fromLoss loss) (marginal n target (pairs target weights (List.range n))) i =
          if i = j then 2 * price j * extra else 0 := by
      simp only [rowDistance, paired_rows n target odd weights unit i hi]
      by_cases h : i = j
      · subst i
        have up : weights j / 2 - loss j / 2 = extra / 2 := by simp [weights]; grind
        have down : (1 - weights j) / 2 - (1 - loss j) / 2 = -(extra / 2) := by
          simp [weights]; grind
        have halfNonnegative : 0 ≤ extra / 2 := by grind
        simp only [fromLoss, ite_true, Bool.false_eq_true, ite_false, up, down, Rat.abs_neg,
          Rat.abs_of_nonneg halfNonnegative]
        have four : extra / 2 + extra / 2 + (extra / 2 + extra / 2) = 2 * extra := by grind
        rw [four, ← Rat.mul_assoc, Rat.mul_comm (price j) 2]
      · simp [fromLoss, weights, h, Rat.add_zero, Rat.mul_zero,
          Rat.sub_eq_add_neg, Rat.add_neg_cancel]
    calc
      _ = total n (fun i => if i = j then 2 * price j * extra else 0) :=
        sum_congr (fun i hi => rows i (List.mem_range.mp hi))
      _ = _ := total_at n j _ inside

#print axioms cycle_parity
#print axioms odd_has_loss
#print axioms sole_loss
#print axioms local_losing
#print axioms priced_bound
#print axioms paired_rows
#print axioms priced_minimum

def chshScope (setting : Bool × Bool) : List Nat :=
  [if setting.1 then 2 else 0, if setting.2 then 3 else 1]

theorem chsh_overlap_count :
    ∀ a b : Bool × Bool,
      ((chshScope a).filter fun m => decide (m ∈ chshScope b)).length =
        (if a = b then 2 else if a.1 = b.1 ∨ a.2 = b.2 then 1 else 0) := by
  rintro ⟨x, y⟩ ⟨u, v⟩
  cases x <;> cases y <;> cases u <;> cases v <;> decide +kernel

theorem chsh_no_triples :
    ∀ a b c : Bool × Bool, a ≠ b → a ≠ c → b ≠ c →
      (chshScope a).filter (fun m => decide (m ∈ chshScope b ∧ m ∈ chshScope c)) = [] := by
  rintro ⟨x, y⟩ ⟨u, v⟩ ⟨s, t⟩
  cases x <;> cases y <;> cases u <;> cases v <;> cases s <;> cases t <;> decide +kernel

#print axioms chsh_overlap_count
#print axioms chsh_no_triples

end OddCycleRepair
