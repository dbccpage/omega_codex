import Std

/-!
Support counting for §5.10.4.

A one-site or two-site interaction contributes `κ` times its support size to
the row of its own sites, and zero outside that support. That contribution is
at most twice the incident strength. Twice a uniform incident bound `g` is the
arithmetic input `4g` to a series whose velocity is twice its row bound.

The walk series remains `LocalityLean.LocalGenerators.sum_siteMatrix_le` and
`BoundedGeometry.v = 2 * M`. This file does not import LocalityLean.
AuthorityEffect: None.
-/

namespace IncidentNormBridge

inductive Support where
  | one (u : Nat)
  | two (u v : Nat)

def Support.card : Support → Nat
  | .one _ => 1
  | .two u v => if u = v then 1 else 2

def Support.contains (s : Support) (x : Nat) : Bool :=
  match s with
  | .one u => x == u
  | .two u v => x == u || x == v

theorem Support.card_le_two (s : Support) : s.card ≤ 2 := by
  cases s with
  | one _ => simp [Support.card]
  | two u v =>
      by_cases h : u = v
      · simp [Support.card, h]
      · simp [Support.card, h]

def entry (s : Support) (kappa u v : Nat) : Nat :=
  if s.contains u && s.contains v then kappa else 0

theorem entry_outside (s : Support) (kappa u v : Nat)
    (hv : s.contains v = false) : entry s kappa u v = 0 := by
  simp [entry, hv]

theorem one_row (u kappa a : Nat) :
    entry (.one u) kappa a u =
      if Support.contains (.one u) a then kappa * Support.card (.one u) else 0 := by
  simp [entry, Support.contains, Support.card, beq_iff_eq]

theorem two_row (u v kappa a : Nat) (huv : u ≠ v) :
    entry (.two u v) kappa a u + entry (.two u v) kappa a v =
      if Support.contains (.two u v) a then kappa * Support.card (.two u v) else 0 := by
  have htwice : kappa + kappa = kappa * 2 := by
    rw [Nat.mul_comm]
    exact (Nat.two_mul kappa).symm
  by_cases ha : a = u
  · subst ha
    simp [entry, Support.contains, Support.card, huv, htwice]
  · by_cases hb : a = v
    · subst hb
      simp [entry, Support.contains, Support.card, huv, htwice]
    · simp [entry, Support.contains, ha, hb]

structure Term where
  support : Support
  kappa : Nat

def incident (t : Term) (u : Nat) : Nat :=
  if t.support.contains u then t.kappa else 0

def rowOnSupport (t : Term) (u : Nat) : Nat :=
  if t.support.contains u then t.kappa * t.support.card else 0

theorem rowOnSupport_le_two_incident (t : Term) (u : Nat) :
    rowOnSupport t u ≤ 2 * incident t u := by
  cases t with
  | mk support kappa =>
      have hc := Support.card_le_two support
      by_cases h : support.contains u = true
      · have hmul : kappa * support.card ≤ kappa * 2 := Nat.mul_le_mul_left kappa hc
        simp only [rowOnSupport, incident, h]
        exact Nat.le_trans hmul (Nat.le_of_eq (Nat.mul_comm kappa 2))
      · have hf : support.contains u = false := by
          cases h' : support.contains u
          · rfl
          · exact absurd h' h
        simp [rowOnSupport, incident, hf]

def incidentSum : List Term → Nat → Nat
  | [], _ => 0
  | t :: rest, u => incident t u + incidentSum rest u

def rowSum : List Term → Nat → Nat
  | [], _ => 0
  | t :: rest, u => rowOnSupport t u + rowSum rest u

theorem rowSum_le_two_incident (terms : List Term) (u : Nat) :
    rowSum terms u ≤ 2 * incidentSum terms u := by
  induction terms with
  | nil => simp [rowSum, incidentSum]
  | cons t rest ih =>
      have ht := rowOnSupport_le_two_incident t u
      simp only [rowSum, incidentSum]
      omega

theorem rowSum_le_two_g (terms : List Term) (g u : Nat)
    (hg : incidentSum terms u ≤ g) : rowSum terms u ≤ 2 * g :=
  Nat.le_trans (rowSum_le_two_incident terms u) (Nat.mul_le_mul_left 2 hg)

theorem four_g (g : Nat) : 2 * (2 * g) = 4 * g := by
  rw [← Nat.mul_assoc]

end IncidentNormBridge

/-!
Incident-norm bridge, on `Nat` and `Rat`.

If every interaction touches at most two sites and the incident strength
at `u` is at most `g`, the site-matrix row sum at `u` is at most `2 * g`.
The propagation rate `4 * g` is `2 * (2 * g)`. The factorial shape

  `2 ‖O‖ |∂Y| * (4 g τ)^r / r! * decay(4 g τ)`

is conditional on disjointness, finite range, and the prefactor. `decay`
is a named function of those arguments, not `Real.exp`.
-/

namespace PO000.IncidentNormBridge

/-- `support` is aligned with the column index: bit `j` is true when site
`j` lies in `S_i`. -/
structure Interaction where
  strength : Nat
  support : List Bool

def bitAt : List Bool → Nat → Bool
  | [], _ => false
  | b :: _, 0 => b
  | _ :: bs, n + 1 => bitAt bs n

def natOfBool : Bool → Nat
  | true => 1
  | false => 0

def scaleBool (b : Bool) (n : Nat) : Nat :=
  match b with
  | true => n
  | false => 0

def cardUpTo : List Bool → Nat → Nat
  | _, 0 => 0
  | [], _ + 1 => 0
  | b :: bs, n + 1 => natOfBool b + cardUpTo bs n

/-- `K_uv = Σ_{i : u ∈ S_i ∧ v ∈ S_i} κ_i`. -/
def siteMatrix : List Interaction → Nat → Nat → Nat
  | [], _, _ => 0
  | i :: rest, u, v =>
      scaleBool (bitAt i.support u && bitAt i.support v) i.strength
        + siteMatrix rest u v

/-- Row sum `Σ_{v < width} K_uv`. -/
def rowSum : List Interaction → Nat → Nat → Nat
  | _, _, 0 => 0
  | is, u, n + 1 => siteMatrix is u n + rowSum is u n

def incidentStrength : List Interaction → Nat → Nat
  | [], _ => 0
  | i :: rest, u =>
      scaleBool (bitAt i.support u) i.strength + incidentStrength rest u

def weightedRow : List Interaction → Nat → Nat → Nat
  | [], _, _ => 0
  | i :: rest, u, width =>
      scaleBool (bitAt i.support u) (cardUpTo i.support width * i.strength)
        + weightedRow rest u width

/-- Every interaction has `|S_i ∩ {0, …, width - 1}| ≤ 2`. -/
inductive TwoLocal : List Interaction → Nat → Prop where
  | nil (width : Nat) : TwoLocal [] width
  | cons (i : Interaction) (rest : List Interaction) (width : Nat)
      (hcard : cardUpTo i.support width ≤ 2) (hrest : TwoLocal rest width) :
      TwoLocal (i :: rest) width

theorem cardUpTo_nil (n : Nat) : cardUpTo [] n = 0 := by
  cases n <;> rfl

theorem cardUpTo_succ (s : List Bool) (n : Nat) :
    cardUpTo s (n + 1) = natOfBool (bitAt s n) + cardUpTo s n := by
  induction n generalizing s with
  | zero =>
    cases s with
    | nil => rfl
    | cons b bs => cases b <;> simp [cardUpTo, bitAt, natOfBool]
  | succ n ih =>
    cases s with
    | nil =>
      rw [cardUpTo_nil, cardUpTo_nil, bitAt]
      rfl
    | cons b bs =>
      rw [cardUpTo, bitAt, cardUpTo, ih bs]
      cases b <;> cases bitAt bs n <;> omega

theorem rowSum_nil (u width : Nat) : rowSum [] u width = 0 := by
  induction width with
  | zero => rfl
  | succ width ih => rw [rowSum, siteMatrix, ih]

theorem rowSum_single (i : Interaction) (u width : Nat) :
    rowSum [i] u width =
      scaleBool (bitAt i.support u) (cardUpTo i.support width * i.strength) := by
  induction width with
  | zero =>
    rw [rowSum, cardUpTo]
    cases bitAt i.support u with
    | false => rfl
    | true => rw [scaleBool, Nat.zero_mul]
  | succ width ih =>
    rw [rowSum, cardUpTo_succ, ih, siteMatrix, siteMatrix]
    cases hu : bitAt i.support u <;> cases hv : bitAt i.support width <;>
      simp [scaleBool, natOfBool, Bool.and, Nat.zero_add, Nat.add_zero,
        Nat.one_mul, Nat.add_mul]

theorem rowSum_cons (i : Interaction) (rest : List Interaction) (u width : Nat) :
    rowSum (i :: rest) u width = rowSum [i] u width + rowSum rest u width := by
  induction width with
  | zero => rfl
  | succ width ih =>
    rw [rowSum, rowSum, rowSum, siteMatrix, ih, siteMatrix, siteMatrix]
    omega

theorem rowSum_eq_weighted (is : List Interaction) (u width : Nat) :
    rowSum is u width = weightedRow is u width := by
  induction is with
  | nil => rw [weightedRow, rowSum_nil]
  | cons i rest ih =>
    rw [rowSum_cons, rowSum_single, ih]
    rfl

theorem weightedRow_le_two_incident {is : List Interaction} {u width : Nat}
    (h : TwoLocal is width) :
    weightedRow is u width ≤ 2 * incidentStrength is u := by
  induction h with
  | nil _ => exact Nat.zero_le _
  | cons i rest w hcard hrest ih =>
    cases hu : bitAt i.support u with
    | false =>
      rw [weightedRow, incidentStrength, hu]
      simp only [scaleBool, Nat.zero_add]
      exact ih
    | true =>
      rw [weightedRow, incidentStrength, hu]
      simp only [scaleBool]
      rw [Nat.mul_add]
      exact Nat.add_le_add (Nat.mul_le_mul_right i.strength hcard) ih

/-- Site-matrix row sum: one- and two-local interactions with incident
strength at most `g` contribute at most `2 * g`. -/
theorem siteMatrix_rowSum_le_two_mul {is : List Interaction} {u width g : Nat}
    (hTwo : TwoLocal is width) (hInc : incidentStrength is u ≤ g) :
    rowSum is u width ≤ 2 * g := by
  have hrow : rowSum is u width ≤ 2 * incidentStrength is u := by
    rw [rowSum_eq_weighted]
    exact weightedRow_le_two_incident hTwo
  exact Nat.le_trans hrow (Nat.mul_le_mul_left 2 hInc)

/-- The series rate `2 * ‖K‖_∞` with `‖K‖_∞ ≤ 2 g` is `4 g`. -/
theorem propagation_rate (g : Nat) : 2 * (2 * g) = 4 * g := by
  omega

theorem two_mul_row_le_rate (row g τ : Nat) (h : row ≤ 2 * g) :
    2 * row * τ ≤ 4 * g * τ := by
  have hrow : 2 * row ≤ 2 * (2 * g) := Nat.mul_le_mul_left 2 h
  rw [propagation_rate] at hrow
  exact Nat.mul_le_mul_right τ hrow

def factorial : Nat → Nat
  | 0 => 1
  | n + 1 => factorial n * (n + 1)

theorem factorial_pos : ∀ n, 0 < factorial n
  | 0 => Nat.zero_lt_one
  | n + 1 => Nat.mul_pos (factorial_pos n) (Nat.succ_pos n)

/-- `(base ^ r) / r!` on `Rat`. -/
def monomial (base r : Nat) : Rat :=
  ((base : Rat) ^ r) / ((factorial r : Rat))

/-- Named exponential factor. Not `Real.exp`. -/
def expSeries (decay : Rat → Rat) (x : Nat) : Rat :=
  decay (x : Rat)

def factorialShape (prefactor base : Nat) (decay : Rat → Rat) (r : Nat) : Rat :=
  (prefactor : Rat) * monomial base r * expSeries decay base

theorem monomial_nonneg (base r : Nat) : 0 ≤ monomial base r := by
  unfold monomial
  rw [Rat.div_def]
  exact Rat.mul_nonneg (Rat.pow_nonneg Rat.natCast_nonneg)
    (Rat.le_of_lt ((Rat.inv_pos).2 ((Rat.natCast_pos).2 (factorial_pos r))))

theorem monomial_le (a b r : Nat) (h : a ≤ b) : monomial a r ≤ monomial b r := by
  unfold monomial
  rw [Rat.div_def, Rat.div_def]
  have hpow : (a : Rat) ^ r ≤ (b : Rat) ^ r := by
    rw [← Rat.natCast_pow, ← Rat.natCast_pow]
    exact (Rat.natCast_le_natCast).2 (Nat.pow_le_pow_left h r)
  exact Rat.mul_le_mul_of_nonneg_right hpow
    (Rat.le_of_lt ((Rat.inv_pos).2 ((Rat.natCast_pos).2 (factorial_pos r))))

theorem shape_mono_base (prefactor a b : Nat) (decay : Rat → Rat) (r : Nat)
    (hBase : a ≤ b)
    (hDecayMono : ∀ x y : Rat, x ≤ y → decay x ≤ decay y)
    (hDecayNonneg : ∀ x : Rat, 0 ≤ x → 0 ≤ decay x) :
    factorialShape prefactor a decay r ≤ factorialShape prefactor b decay r := by
  unfold factorialShape expSeries
  have hpref : 0 ≤ (prefactor : Rat) := Rat.natCast_nonneg
  have hdec : decay (a : Rat) ≤ decay (b : Rat) :=
    hDecayMono _ _ ((Rat.natCast_le_natCast).2 hBase)
  have h1 : (prefactor : Rat) * monomial a r ≤ (prefactor : Rat) * monomial b r :=
    Rat.mul_le_mul_of_nonneg_left (monomial_le a b r hBase) hpref
  have h2 : ((prefactor : Rat) * monomial a r) * decay (a : Rat) ≤
      ((prefactor : Rat) * monomial b r) * decay (a : Rat) :=
    Rat.mul_le_mul_of_nonneg_right h1
      (hDecayNonneg _ Rat.natCast_nonneg)
  have h3 : ((prefactor : Rat) * monomial b r) * decay (a : Rat) ≤
      ((prefactor : Rat) * monomial b r) * decay (b : Rat) :=
    Rat.mul_le_mul_of_nonneg_left hdec
      (Rat.mul_nonneg hpref (monomial_nonneg b r))
  exact Rat.le_trans h2 h3

/-- Factorial locality bound.

`disjoint` and `rangeHyp` are the disjointness and finite-range
hypotheses; they are not discharged. `prefactor` is the
`2 ‖O‖ |∂Y|` coefficient. The walk hypothesis is the series at rate
`2 * (row sum) * τ`. Two-locality upgrades that rate to `4 g τ`. -/
theorem factorial_locality_bound
    (disjoint rangeHyp : Prop) (hDisj : disjoint) (r : Nat) (hRange : rangeHyp)
    (opNorm boundary prefactor : Nat)
    (hPref : prefactor = 2 * opNorm * boundary)
    (is : List Interaction) (u width g τ : Nat)
    (hTwo : TwoLocal is width) (hInc : incidentStrength is u ≤ g)
    (decay : Rat → Rat)
    (hDecayMono : ∀ x y : Rat, x ≤ y → decay x ≤ decay y)
    (hDecayNonneg : ∀ x : Rat, 0 ≤ x → 0 ≤ decay x)
    (residual : Rat)
    (hSeries : disjoint → rangeHyp →
      residual ≤ factorialShape prefactor (2 * rowSum is u width * τ) decay r) :
    residual ≤ ((2 * opNorm * boundary : Nat) : Rat) * monomial (4 * g * τ) r *
      decay ((4 * g * τ : Nat) : Rat) := by
  have hBase : 2 * rowSum is u width * τ ≤ 4 * g * τ :=
    two_mul_row_le_rate (rowSum is u width) g τ
      (siteMatrix_rowSum_le_two_mul hTwo hInc)
  have hUp := shape_mono_base prefactor (2 * rowSum is u width * τ) (4 * g * τ)
    decay r hBase hDecayMono hDecayNonneg
  have hRes := Rat.le_trans (hSeries hDisj hRange) hUp
  unfold factorialShape expSeries at hRes
  rw [hPref] at hRes
  exact hRes

#print axioms siteMatrix_rowSum_le_two_mul
#print axioms propagation_rate
#print axioms factorial_locality_bound

end PO000.IncidentNormBridge
