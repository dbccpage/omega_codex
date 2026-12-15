import Aleph.«0.4.1.11.4.MCompatibleGauge»

/-!
# Proved finite gaps for GS-000 and GS-001

These theorems restate ledger rows whose pieces already elaborate, as one
statement per row. No `sorry`. Real Hahn-Banach, Haar measure, and `SO(k)`
stay imported hypotheses, as in the ledgers.

AuthorityEffect: None.
-/

namespace Aleph.Discovery

open Aleph.Discovery.GaugeCountermodels
open Aleph.Discovery.MCompatibleGauge

/-- GS-000 C12a. Four concrete failures: disjoint additivity, coordinate
symmetry, edge locality, and edge uniformity. -/
theorem gs000_c12a_counterexamples :
    (¬ SepAdd maxGauge) ∧
    (¬ Sym weightedGauge) ∧
    (¬ ∃ u v : Int → Int, ∀ a b, coupledGauge a b = u a + v b) ∧
    (¬ ScalarL1 weightedGauge) :=
  ⟨maxGauge_not_sepAdd, weightedGauge_not_sym, coupledGauge_not_edge_local,
    weightedGauge_not_scalarL1⟩

/-- GS-001 claim 1. Unit values agree under a norming hypothesis, and one
positive orbit weight collapses the two-edge absolute sum to scalar `ℓ¹`. -/
theorem gs001_claim1_finite
    {V Endo : Type}
    (norm j : V → Nat)
    (apply : Endo → V → V)
    (opNorm : Endo → Nat)
    (h_compat : ∀ (T : Endo) (x : V), j (apply T x) ≤ opNorm T * j x)
    (h_norming : ∀ u v : V, norm u = 1 → norm v = 1 →
      ∃ T : Endo, opNorm T ≤ 1 ∧ apply T u = v)
    {w : Bool → Int} (hw : ∀ e, 0 < w e)
    (horbit : ∀ e₁ e₂, w e₁ = w e₂)
    (a b : Int) :
    (∀ u v : V, norm u = 1 → norm v = 1 → j u = j v) ∧
      (w false * iabs a + w true * iabs b =
        w false * (iabs a + iabs b) ∧ 0 < w false) :=
  ⟨direction_independence_bridge norm j apply opNorm h_compat h_norming,
    prop71_two_edge hw horbit a b⟩

/-- GS-001 claim 12, forward direction. Positive diagonal contractions of
size at most 1 do not raise a coordinatewise monotone gauge. -/
def PosDiagCompat (ν : Gauge2) : Prop :=
  ∀ s t a b, 0 ≤ s → s ≤ 1 → 0 ≤ t → t ≤ 1 → ν (s * a) (t * b) ≤ ν a b

theorem gs001_claim12_posDiag_of_mono {ν : Gauge2} (h : CoordMono ν) :
    PosDiagCompat ν := by
  intro s t a b hs0 hs1 ht0 ht1
  apply h
  · rw [iabs_mul, iabs_of_nonneg hs0]
    calc
      s * iabs a ≤ 1 * iabs a :=
        Int.mul_le_mul_of_nonneg_right hs1 (iabs_nonneg a)
      _ = iabs a := Int.one_mul _
  · rw [iabs_mul, iabs_of_nonneg ht0]
    calc
      t * iabs b ≤ 1 * iabs b :=
        Int.mul_le_mul_of_nonneg_right ht1 (iabs_nonneg b)
      _ = iabs b := Int.one_mul _

/-- GS-001 claim 18. Lengths `5` and `1` from the squares `25` and `1`.
Weights `2` and `3` give `13`. Unit weights give `6`. -/
theorem gs001_claim18_13_vs_6 :
    ((3 : Int) * 3 + 4 * 4 = 5 * 5) ∧
    ((1 : Int) * 1 + 0 * 0 = 1 * 1) ∧
    (2 * 5 + 3 * 1 = 13) ∧
    (5 + 1 = 6) := by
  decide

/-- GS-001 claim 19. Dropping any one of P1, P2, P3, or P4 leaves a witness. -/
theorem gs001_claim19_necessity :
    (Homog maxGauge ∧ Subadd maxGauge ∧ Sym maxGauge ∧ ¬ SepAdd maxGauge) ∧
    (SepAdd (fun _ _ => (0 : Int)) ∧ Homog (fun _ _ => (0 : Int)) ∧
      Subadd (fun _ _ => (0 : Int)) ∧
      ¬ (∀ a b, (0 : Int) = 0 ↔ a = 0 ∧ b = 0)) ∧
    (SepAdd weightedGauge ∧ Homog weightedGauge ∧ Subadd weightedGauge ∧
      ¬ (weightedGauge 0 1 ≤ 1 * weightedGauge 1 0)) ∧
    (SepAdd weightedGauge ∧ ¬ ScalarL1 weightedGauge) :=
  ⟨p1_necessity, p2_necessity, p3_necessity, p4_necessity⟩

/-- GS-001 claim 21. A sum of squares is not the square of the sum, so a
cross-edge square aggregate is not the additive edge sum. -/
theorem gs001_claim21_square_not_edge_additive :
    (1 : Int) ^ 2 + (1 : Int) ^ 2 ≠ ((1 : Int) + (1 : Int)) ^ 2 := by
  decide

/-- GS-001 claim 17. The two-edge absolute sum is the weighted form, and a
single positive orbit weight collapses it. -/
theorem gs001_claim17_weighted_endpoint
    {w : Bool → Int} (hw : ∀ e, 0 < w e)
    (horbit : ∀ e₁ e₂, w e₁ = w e₂) (a b : Int) :
    w false * iabs a + w true * iabs b =
      w false * (iabs a + iabs b) ∧ 0 < w false :=
  prop71_two_edge hw horbit a b

#print axioms gs000_c12a_counterexamples
#print axioms gs001_claim1_finite
#print axioms gs001_claim12_posDiag_of_mono
#print axioms gs001_claim18_13_vs_6
#print axioms gs001_claim19_necessity
#print axioms gs001_claim21_square_not_edge_additive
#print axioms gs001_claim17_weighted_endpoint

end Aleph.Discovery
