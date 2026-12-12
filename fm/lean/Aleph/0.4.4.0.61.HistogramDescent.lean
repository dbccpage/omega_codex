/-!
# Aleph.«0.4.4.0.61.HistogramDescent»

AuthorityEffect: None.

Restates `fm/lean/AnomalonCosmos/U1/19L57G1/HistogramDescent.lean`.
Each declaration keeps that source statement and that source name.
Terms are the hypotheses of each declaration.
This module does not support an inference the source does not prove.
One example in the source stays one example.
The reading address is a filing address. It is not a parent, not a value of S(n), and not a dimension.
-/
/-!
# A readout that descends to the cyclotomic host and not to a finite field (DER-12201)

Milestone 2, second slice of the maps test (`dag/derivations/08_spine/milestones/
top_ten_milestones.md`, sub-derivations 1 and 2; OWE-10200). It states PR #293's
`finite_field_breaks_the_histogram_converse` as a descent question.

## Terms (supplied, never derived here)

* A histogram: integer counts `c j` for the phases `j < p`, `0 < p`.
* The readout `Flat p c`: every count equals the first.
* The characteristic-zero report: the normal form `nf p c j = c j - c (p - 1)` of
  `Σ c j x^j` modulo `Φ = 1 + x + ... + x^(p-1)`, the degree reduction that subtracts
  `c (p - 1) · Φ`. That this is the presentation `Z[x]/(Φ)` (equal to `Z[ζ_p]` for prime
  `p`) is the reading of the term; no ring structure is built here.
* The finite-field report: `ev p z c mod l`, evaluation at `z` modulo `l`, with the
  root relation `Φ(z) ≡ 0 mod l` stated where used.

## Derived

* `flat_descends_nf`: `Flat` descends along the characteristic-zero report.
* `ev_sub_const`, `ev_factors_through_nf`: given `l ∣ Φ(z)`, the finite-field report
  factors through the characteristic-zero one (the reduction `x ↦ z` is a map of reports).
* `root_of_factors`, `ev_factors_iff_root`: the report modulo `l` factors through `nf` on
  every histogram iff `l ∣ Φ(z)`.
* `phi_five_at_three`: `Φ_5(3) = 121 = 11 · 11`, so `x ↦ 3` reduces `Z[ζ_5]` to `F_11`.
* `flat_not_descends_f11`: `(0,0,0,2,3)` and `0` have equal `F_11` reports, different
  characteristic-zero reports, and different `Flat` readouts: the readout descends along
  the first map and not along the composite.

## Not claimed

Galois maps, `Z[√2]`, `Q` and the dyadic tower (OWE-10200 keeps them), any statement
about all primes `l`, or a verdict on the working hypothesis.
-/

namespace OmegaCodex.HistogramDescent

/-- Every count below `p` equals the first. -/
def Flat (p : Nat) (c : Nat → Int) : Prop := ∀ i, i < p → c i = c 0

instance (p : Nat) (c : Nat → Int) : Decidable (Flat p c) :=
  inferInstanceAs (Decidable (∀ i, i < p → c i = c 0))

/-- Characteristic-zero normal form modulo `1 + x + ... + x^(p-1)`. -/
def nf (p : Nat) (c : Nat → Int) (j : Nat) : Int := c j - c (p - 1)

/-- Equal normal forms below `p` force equal `Flat` readouts. -/
theorem flat_descends_nf (p : Nat) (hp : 0 < p) (c c' : Nat → Int)
    (h : ∀ j, j < p → nf p c j = nf p c' j) : Flat p c ↔ Flat p c' := by
  have h0 := h 0 hp
  unfold nf at h h0
  constructor
  · intro hc i hi
    have := h i hi
    have := hc i hi
    omega
  · intro hc i hi
    have := h i hi
    have := hc i hi
    omega

def sumTo : Nat → (Nat → Int) → Int
  | 0, _ => 0
  | n + 1, f => sumTo n f + f n

/-- `Σ_{j<p} c j * z^j`. -/
def ev (p : Nat) (z : Int) (c : Nat → Int) : Int := sumTo p (fun j => c j * z ^ j)

/-- `Φ(z) = Σ_{j<p} z^j`. -/
def phi (p : Nat) (z : Int) : Int := sumTo p (fun j => z ^ j)

theorem ev_sub_const (p : Nat) (z k : Int) (c : Nat → Int) :
    ev p z (fun j => c j - k) = ev p z c - k * phi p z := by
  unfold ev phi
  induction p with
  | zero => simp [sumTo]
  | succ n ih =>
    simp only [sumTo]
    rw [ih, Int.sub_mul, Int.mul_add]
    omega

/-- With the root relation `l ∣ Φ(z)`, the report modulo `l` factors through `nf`. -/
theorem ev_factors_through_nf (p : Nat) (z l : Int) (c : Nat → Int) (hroot : l ∣ phi p z) :
    ev p z (nf p c) % l = ev p z c % l := by
  obtain ⟨t, ht⟩ := hroot
  show ev p z (fun j => c j - c (p - 1)) % l = _
  rw [ev_sub_const, ht]
  have : ev p z c - c (p - 1) * (l * t) = ev p z c + l * (-(c (p - 1) * t)) := by
    rw [Int.mul_neg, Int.mul_left_comm]
    omega
  rw [this, Int.add_mul_emod_self_left]

theorem sumTo_zero (n : Nat) : sumTo n (fun _ => (0 : Int)) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [sumTo, ih, Int.add_zero]

theorem ev_zero (p : Nat) (z : Int) : ev p z (fun _ => 0) = 0 := by
  unfold ev
  simp only [Int.zero_mul]
  exact sumTo_zero p

/-- Conversely, if the report modulo `l` factors through `nf` on every histogram, the root
relation holds: the constant histogram `1` and `0` have the same normal form. Found from
run 003, where every factorization without the root relation failed. -/
theorem root_of_factors (p : Nat) (z l : Int)
    (h : ∀ c c' : Nat → Int, (∀ j, j < p → nf p c j = nf p c' j) → ev p z c % l = ev p z c' % l) :
    l ∣ phi p z := by
  have hc := h (fun _ => 1) (fun _ => 0) (fun j _ => by simp [nf])
  have h0 : ev p z (fun _ => 0) = 0 := ev_zero p z
  have h1 : ev p z (fun _ => 1) = phi p z := by
    unfold ev phi
    simp
  rw [h0, h1, Int.zero_emod] at hc
  exact Int.dvd_of_emod_eq_zero hc

theorem ev_factors_iff_root (p : Nat) (z l : Int) :
    (∀ c c' : Nat → Int, (∀ j, j < p → nf p c j = nf p c' j) → ev p z c % l = ev p z c' % l) ↔
    l ∣ phi p z := by
  constructor
  · exact root_of_factors p z l
  · intro hroot c c' h
    rw [← ev_factors_through_nf p z l c hroot, ← ev_factors_through_nf p z l c' hroot]
    have : ev p z (nf p c) = ev p z (nf p c') := by
      unfold ev
      suffices ∀ n, n ≤ p → sumTo n (fun j => nf p c j * z ^ j) = sumTo n (fun j => nf p c' j * z ^ j) from
        this p (Nat.le_refl p)
      intro n hn
      induction n with
      | zero => rfl
      | succ k ih =>
        simp only [sumTo]
        rw [ih (Nat.le_of_succ_le hn), h k hn]
    rw [this]

theorem phi_five_at_three : phi 5 3 = 11 * 11 := by decide

/-- The pair of PR #293: `(0,0,0,2,3)` against the zero histogram. -/
def bump : Nat → Int := fun j => if j = 3 then 2 else if j = 4 then 3 else 0

def zero : Nat → Int := fun _ => 0

theorem flat_not_descends_f11 :
    ev 5 3 bump % 11 = ev 5 3 zero % 11 ∧
    nf 5 bump 3 ≠ nf 5 zero 3 ∧
    ¬ Flat 5 bump ∧ Flat 5 zero := by
  refine ⟨by decide, by decide, ?_, ?_⟩
  · intro h
    have := h 3 (by decide)
    simp [bump] at this
  · intro i _
    rfl

/-- The same counts, read in characteristic zero: equal `F_11` reports do not come from
equal normal forms, so the reduction to `F_11` is where the readout stops descending. -/
theorem reduction_loses_the_fibre :
    (11 : Int) ∣ phi 5 3 ∧
    (∃ c c' : Nat → Int, ev 5 3 c % 11 = ev 5 3 c' % 11 ∧ ¬ (Flat 5 c ↔ Flat 5 c')) ∧
    (∀ c c' : Nat → Int, (∀ j, j < 5 → nf 5 c j = nf 5 c' j) → (Flat 5 c ↔ Flat 5 c')) := by
  refine ⟨⟨11, phi_five_at_three⟩, ⟨bump, zero, flat_not_descends_f11.1, ?_⟩,
    fun c c' h => flat_descends_nf 5 (by decide) c c' h⟩
  intro hiff
  exact flat_not_descends_f11.2.2.1 (hiff.mpr flat_not_descends_f11.2.2.2)

end OmegaCodex.HistogramDescent
