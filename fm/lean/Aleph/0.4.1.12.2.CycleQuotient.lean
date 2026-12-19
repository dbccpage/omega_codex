/-!
# Cycle circulation and the weighted quotient

Source: `atlas/papers/003_projection_obstruction/040_so_k_invariant_gauge_classification`,
Lemmas S5–S6 and `gs002_l003_03_weighted_cycle_quotient`. The paper states an
`IsGLB` for a real norm on a finite edge set. This module states the integer
reading: the greatest lower bound of the absolute-mass cost is the absolute
value of the total circulation, and placing it on a single edge attains the
bound. With natural-number weights the bound is the minimum weight times that
absolute value.
The real `IsGLB` form is
`ProjectionObstruction.GaugeClassificationMathlib.normalized_cycle_quotient`
and `weighted_cycle_quotient`. This file does not import that module.

AuthorityEffect: None.

Terms: the edge index is `Fin n`, the cochain takes values in `Int`, and the
weights are natural numbers.
-/

namespace Aleph.CycleQuotient

def finSum : {n : Nat} → (Fin n → Int) → Int
  | 0, _ => 0
  | _ + 1, f => f 0 + finSum (fun i => f i.succ)

def finSumNat : {n : Nat} → (Fin n → Nat) → Nat
  | 0, _ => 0
  | _ + 1, f => f 0 + finSumNat (fun i => f i.succ)

theorem finSum_zero {n : Nat} : finSum (fun _ : Fin n => (0 : Int)) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [finSum, ih]
    rfl

theorem finSum_sub {n : Nat} (f g : Fin n → Int) :
    finSum (fun i => f i - g i) = finSum f - finSum g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [finSum]
    rw [ih]
    omega

def singleEdge {n : Nat} (e0 : Fin n) (S : Int) : Fin n → Int :=
  fun e => if e = e0 then S else 0

theorem finSum_singleEdge {n : Nat} (e0 : Fin n) (S : Int) :
    finSum (singleEdge e0 S) = S := by
  induction n with
  | zero => exact e0.elim0
  | succ n ih =>
    cases e0 using Fin.cases with
    | zero =>
      have h0 : singleEdge (0 : Fin (n + 1)) S 0 = S := by simp [singleEdge]
      have htail : finSum (fun i : Fin n => singleEdge (0 : Fin (n + 1)) S i.succ) = 0 := by
        have hz : (fun i : Fin n => singleEdge (0 : Fin (n + 1)) S i.succ) = fun _ => 0 := by
          funext i
          simp [singleEdge, Fin.succ_ne_zero]
        rw [hz, finSum_zero]
      rw [finSum, h0, htail]
      omega
    | succ e =>
      have h0 : singleEdge e.succ S (0 : Fin (n + 1)) = 0 := by
        simp [singleEdge, Ne.symm (Fin.succ_ne_zero e)]
      have htail : (fun i : Fin n => singleEdge e.succ S i.succ) = singleEdge e S := by
        funext i
        by_cases hi : i = e
        · subst hi
          simp [singleEdge]
        · have hne : i.succ ≠ e.succ := by
            intro h
            apply hi
            exact Fin.ext (by
              have hv := congrArg Fin.val h
              simp [Fin.val_succ] at hv
              omega)
          simp [singleEdge, hi, hne]
      rw [finSum, h0, htail, ih]
      omega

def singleNat {n : Nat} (e0 : Fin n) (c : Nat) : Fin n → Nat :=
  fun e => if e = e0 then c else 0

theorem finSumNat_zero {n : Nat} : finSumNat (fun _ : Fin n => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [finSumNat, ih]

theorem finSumNat_singleEdge {n : Nat} (e0 : Fin n) (c : Nat) :
    finSumNat (singleNat e0 c) = c := by
  induction n with
  | zero => exact e0.elim0
  | succ n ih =>
    cases e0 using Fin.cases with
    | zero =>
      have h0 : singleNat (0 : Fin (n + 1)) c 0 = c := by simp [singleNat]
      have htail : finSumNat (fun i : Fin n => singleNat (0 : Fin (n + 1)) c i.succ) = 0 := by
        have hz : (fun i : Fin n => singleNat (0 : Fin (n + 1)) c i.succ) = fun _ => 0 := by
          funext i
          simp [singleNat, Fin.succ_ne_zero]
        rw [hz, finSumNat_zero]
      rw [finSumNat, h0, htail]
      exact Nat.add_zero c
    | succ e =>
      have h0 : singleNat e.succ c (0 : Fin (n + 1)) = 0 := by
        simp [singleNat, Ne.symm (Fin.succ_ne_zero e)]
      have htail : (fun i : Fin n => singleNat e.succ c i.succ) = singleNat e c := by
        funext i
        by_cases hi : i = e
        · subst hi
          simp [singleNat]
        · have hne : i.succ ≠ e.succ := by
            intro h
            apply hi
            exact Fin.ext (by
              have hv := congrArg Fin.val h
              simp [Fin.val_succ] at hv
              omega)
          simp [singleNat, hi, hne]
      rw [finSumNat, h0, htail, ih]
      exact Nat.zero_add c

theorem same_cycle_circulation_iff_zero_difference {n : Nat} (η θ : Fin n → Int) :
    finSum η = finSum θ ↔ finSum (fun e => η e - θ e) = 0 := by
  rw [finSum_sub]
  constructor
  · intro h
    omega
  · intro h
    omega

theorem natAbs_finSum_le {n : Nat} (f : Fin n → Int) :
    (finSum f).natAbs ≤ finSumNat (fun i => (f i).natAbs) := by
  induction n with
  | zero =>
    simp [finSum, finSumNat]
  | succ n ih =>
    simp only [finSum, finSumNat]
    exact Nat.le_trans (Int.natAbs_add_le _ _)
      (Nat.add_le_add (Nat.le_refl _) (ih (fun i => f i.succ)))

def l1Cost {n : Nat} (η : Fin n → Int) : Nat :=
  finSumNat (fun e => (η e).natAbs)

theorem l1Cost_singleEdge {n : Nat} (e0 : Fin n) (S : Int) :
    l1Cost (singleEdge e0 S) = S.natAbs := by
  rw [l1Cost]
  have hsum : finSumNat (fun e => (singleEdge e0 S e).natAbs) =
      finSumNat (singleNat e0 S.natAbs) := by
    apply congrArg
    funext e
    by_cases h : e = e0
    · subst h
      simp [singleEdge, singleNat]
    · simp [singleEdge, singleNat, h]
  rw [hsum]
  exact finSumNat_singleEdge e0 S.natAbs

theorem normalized_cycle_quotient {n : Nat} (e0 : Fin n) (S : Int) :
    (∀ η : Fin n → Int, finSum η = S → S.natAbs ≤ l1Cost η) ∧
      finSum (singleEdge e0 S) = S ∧
      l1Cost (singleEdge e0 S) = S.natAbs := by
  refine ⟨?_, finSum_singleEdge e0 S, l1Cost_singleEdge e0 S⟩
  intro η hη
  rw [← hη]
  exact natAbs_finSum_le η

def weightedCost {n : Nat} (w : Fin n → Nat) (η : Fin n → Int) : Nat :=
  finSumNat (fun e => w e * (η e).natAbs)

theorem finSumNat_mul (c : Nat) {n : Nat} (f : Fin n → Nat) :
    c * finSumNat f = finSumNat (fun i => c * f i) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [finSumNat]
    rw [Nat.mul_add, ih]

theorem finSumNat_le {n : Nat} {f g : Fin n → Nat} (h : ∀ i, f i ≤ g i) :
    finSumNat f ≤ finSumNat g := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    simp only [finSumNat]
    exact Nat.add_le_add (h 0) (ih (fun i => h i.succ))

theorem weighted_cycle_lower_bound {n : Nat}
    (w : Fin n → Nat) (eMin : Fin n) (η : Fin n → Int)
    (hmin : ∀ e, w eMin ≤ w e) :
    w eMin * (finSum η).natAbs ≤ weightedCost w η := by
  have h1 : w eMin * (finSum η).natAbs ≤ w eMin * l1Cost η :=
    Nat.mul_le_mul_left _ (natAbs_finSum_le η)
  have h2 : w eMin * l1Cost η = finSumNat (fun e => w eMin * (η e).natAbs) := by
    simp [l1Cost, finSumNat_mul]
  have h3 : finSumNat (fun e => w eMin * (η e).natAbs) ≤ weightedCost w η := by
    refine finSumNat_le ?_
    intro e
    exact Nat.mul_le_mul_right _ (hmin e)
  omega

theorem weightedCost_singleEdge {n : Nat} (w : Fin n → Nat) (e0 : Fin n) (S : Int) :
    weightedCost w (singleEdge e0 S) = w e0 * S.natAbs := by
  rw [weightedCost]
  have hsum : finSumNat (fun e => w e * (singleEdge e0 S e).natAbs) =
      finSumNat (singleNat e0 (w e0 * S.natAbs)) := by
    apply congrArg
    funext e
    by_cases h : e = e0
    · subst h
      simp [singleEdge, singleNat]
    · simp [singleEdge, singleNat, h]
  rw [hsum]
  exact finSumNat_singleEdge e0 (w e0 * S.natAbs)

theorem weighted_cycle_quotient {n : Nat}
    (w : Fin n → Nat) (eMin : Fin n) (S : Int)
    (hmin : ∀ e, w eMin ≤ w e) :
    (∀ η : Fin n → Int, finSum η = S → w eMin * S.natAbs ≤ weightedCost w η) ∧
      finSum (singleEdge eMin S) = S ∧
      weightedCost w (singleEdge eMin S) = w eMin * S.natAbs := by
  refine ⟨?_, finSum_singleEdge eMin S, weightedCost_singleEdge w eMin S⟩
  intro η hη
  rw [← hη]
  exact weighted_cycle_lower_bound w eMin η hmin


/-! ## Wave 2 (paper 040): cycle quotient boundary cases

AuthorityEffect: None.  The weighted quotient formula
`weighted_cycle_quotient` is a greatest-lower-bound statement; its
faithfulness reading needs a positive minimum weight and a nonempty
cycle.  Both hypotheses are load-bearing, by the countermodels
below.  Circulation itself remains the complete invariant of the
anchored coset (`0.4.1.12.5.AnchoredCycle`). -/

/-- Strengthened zero-weight collapse (PR #1531 repair): the
weights need not all vanish. For arbitrary nonnegative weights
`w : Fin n → Nat` (nonnegativity is the type) with a single zero
edge `w e0 = 0`, every circulation value `S` is attained at
weighted cost `0`, by concentrating the whole circulation on
`e0`. Hence the weighted quotient value is `0` for every `S`,
not merely unfaithful at one nonzero `S`: one zero edge, however
expensive the remaining edges are, collapses the quotient gauge.
Positivity of every weight (equivalently, of the minimum weight
in `weighted_cycle_quotient`) is therefore load-bearing, not a
normalization. -/
theorem weighted_cycle_zero_edge_collapses_quotient {n : Nat}
    (w : Fin n → Nat) (e0 : Fin n) (hw : w e0 = 0) :
    ∀ S : Int, ∃ η : Fin n → Int,
      finSum η = S ∧ weightedCost w η = 0 ∧ η = singleEdge e0 S := by
  intro S
  refine ⟨singleEdge e0 S, finSum_singleEdge e0 S, ?_, rfl⟩
  rw [weightedCost_singleEdge, hw]; simp

/-- Corollary, the original all-zero-weights statement: zero
minimum weight collapses the quotient cost, a nonzero
circulation is attained at cost `0`, so the quotient gauge is
not faithful without positivity of the weights (040 Lemma 5.1 /
weighted refinement hypotheses). This is the specialization of
`weighted_cycle_zero_edge_collapses_quotient` to `w = fun _ => 0`,
retained under its original name and statement. -/
theorem weighted_cycle_zero_weight_not_faithful {n : Nat} (e0 : Fin n)
    (S : Int) (hS : S ≠ 0) :
    finSum (singleEdge e0 S) = S ∧
    weightedCost (fun _ => 0) (singleEdge e0 S) = 0 ∧ S ≠ 0 := by
  obtain ⟨η, hη, hcost, rfl⟩ :=
    weighted_cycle_zero_edge_collapses_quotient (fun _ => 0) e0 rfl S
  exact ⟨hη, hcost, hS⟩

/-- Empty cycle: the only circulation is `0`; a nonzero circulation
class is unattainable, so `normalized_cycle_quotient` needs its
`e0 : Fin n` (nonemptiness) hypothesis. -/
theorem empty_cycle_circulation_zero (η : Fin 0 → Int) :
    finSum η = 0 ∧ ¬ finSum η = 1 :=
  ⟨rfl, by simp [finSum]⟩

/-- Positivity is necessary for faithfulness of the weighted
quotient value: if `w eMin * |S|` is positive for some nonzero
circulation `S`, then the minimum weight is positive. -/
theorem weighted_quotient_faithful_needs_positive {n : Nat}
    (w : Fin n → Nat) (eMin : Fin n) (S : Int) (hS : S ≠ 0)
    (hpos : 0 < w eMin * S.natAbs) : 0 < w eMin := by
  cases hw : w eMin with
  | zero => simp [hw] at hpos
  | succ k => exact Nat.succ_pos k

#print axioms weighted_cycle_zero_edge_collapses_quotient
#print axioms weighted_cycle_zero_weight_not_faithful
#print axioms empty_cycle_circulation_zero
#print axioms weighted_quotient_faithful_needs_positive

#print axioms finSum_singleEdge
#print axioms same_cycle_circulation_iff_zero_difference
#print axioms normalized_cycle_quotient
#print axioms weighted_cycle_quotient

end Aleph.CycleQuotient
