import Aleph.«0.0.0.0.4.FiberObstruction»
import Aleph.«0.4.0.0.0.CyclePeriod»

/-!
# Finite projection visibility

Source: `atlas/papers/003_projection_obstruction/010_projection_obstruction`
(PO-000 E8, D8, C4, H5, H6, and H9).

The integer defect transfer is the reverse-triangle step of the projection
transfer lemma, stated for `Int` and `natAbs`. The three-edge cycle separates
a positive raw tally from exactness: `d0 bump` is exact with positive raw
tally, and `twistedOneCochain` is not exact. The loop sum therefore does not
decode the raw tally.

The three-patch reading uses three coordinate axes and deletes the axis named
by the observer. At scale `lam` every observer sum is zero and the six edge
tallies add to `6 * lam`. Every candidate bound `M` is exceeded by a larger
scale. This is the natural-number form of the three-patch witness. It does
not use real seminorms or contractive maps on Banach spaces.

The chart-slope gap `fiberCoeff * (slope1 - slope0)` is zero for every pair of
slopes when the fiber coefficient is zero. That is the finite reading of the
refusal of unqualified C4. It is not a manifold theorem.

The two-edge repair `ω = (1, -1)` against the diagonal coboundary
`(-α, -α)` has absolute mass at least 2, attained at `α = 0`.

AuthorityEffect: None.

Terms: the map `P`, the cycle cochains, the scale `lam`, and the repair `α`
are supplied.
-/

namespace Aleph.ProjectionVisibility

open Aleph.CyclePeriod
open Aleph.Obstruction

def defect (P : Int → Int) (x : Int) : Nat :=
  (x - P x).natAbs

/-- PO-000 E8 on `Int`. If `ρ` and `σ` differ by at most `ε` and `P` moves
them by at most `L * ε`, the defect at `σ` is at most the defect at `ρ` plus
`(1 + L) * ε`. -/
theorem defect_transfer (P : Int → Int) {ρ σ : Int} {ε L : Nat}
    (h1 : (ρ - σ).natAbs ≤ ε) (h2 : (P ρ - P σ).natAbs ≤ L * ε) :
    defect P σ ≤ defect P ρ + (1 + L) * ε := by
  have hsplit : σ - P σ = (ρ - P ρ) + ((P ρ - P σ) - (ρ - σ)) := by omega
  have hsub : ((P ρ - P σ) - (ρ - σ)).natAbs ≤ (P ρ - P σ).natAbs + (ρ - σ).natAbs := by
    have heq : (P ρ - P σ) - (ρ - σ) = (P ρ - P σ) + -(ρ - σ) := by omega
    rw [heq]
    have h := Int.natAbs_add_le (P ρ - P σ) (-(ρ - σ))
    rwa [Int.natAbs_neg] at h
  have hstep : (σ - P σ).natAbs ≤
      (ρ - P ρ).natAbs + ((P ρ - P σ).natAbs + (ρ - σ).natAbs) := by
    calc
      (σ - P σ).natAbs = ((ρ - P ρ) + ((P ρ - P σ) - (ρ - σ))).natAbs := by rw [hsplit]
      _ ≤ (ρ - P ρ).natAbs + ((P ρ - P σ) - (ρ - σ)).natAbs := Int.natAbs_add_le _ _
      _ ≤ (ρ - P ρ).natAbs + ((P ρ - P σ).natAbs + (ρ - σ).natAbs) := by
        exact Nat.add_le_add_left hsub _
  have hmul : L * ε + ε = (1 + L) * ε := by
    have hleft : ε + L * ε = 1 * ε + L * ε :=
      congrArg (fun z => z + L * ε) (Nat.one_mul ε).symm
    rw [Nat.add_comm (L * ε) ε, hleft, ← Nat.add_mul]
  have hbound : (ρ - P ρ).natAbs + ((P ρ - P σ).natAbs + (ρ - σ).natAbs) ≤
      defect P ρ + (1 + L) * ε := by
    have hsum := Nat.add_le_add h2 h1
    rw [← hmul]
    exact Nat.add_le_add_left hsum _
  exact Nat.le_trans hstep hbound

def rawL1 (g : C1) : Nat :=
  (g ⟨0, by decide⟩).natAbs + (g ⟨1, by decide⟩).natAbs + (g ⟨2, by decide⟩).natAbs

def bump : C0 :=
  fun v => if (v : Nat) = 0 then 0 else 1

theorem bump_raw_pos : 0 < rawL1 (d0 bump) := by
  simp [rawL1, d0, bump, src, tgt]

theorem twisted_raw_pos : 0 < rawL1 twistedOneCochain := by
  simp [rawL1, twistedOneCochain]

/-- PO-000 D8. A positive raw tally occurs both for an exact cochain and for a
cochain that is not exact. -/
theorem positive_raw_does_not_decide_exactness :
    (0 < rawL1 (d0 bump) ∧ IsExact (d0 bump)) ∧
      (0 < rawL1 twistedOneCochain ∧ ¬ IsExact twistedOneCochain) := by
  refine ⟨⟨bump_raw_pos, (exact_iff_period_zero (d0 bump)).mpr (period_comp_d0_zero bump)⟩,
    ⟨twisted_raw_pos, nonzero_period_not_exact.2⟩⟩

/-- The loop sum agrees on `d0 bump` and the zero cochain. The raw tallies do not. -/
theorem period_does_not_decode_raw :
    O period rawL1 (d0 bump) (fun _ => 0) := by
  refine ⟨?_, ?_⟩
  · rw [period_comp_d0_zero]
    simp [period]
  · have hzero : rawL1 (fun _ => 0) = 0 := by simp [rawL1]
    rw [hzero]
    exact Nat.ne_of_gt bump_raw_pos

theorem period_does_not_factor_raw :
    ¬ Factors period rawL1 :=
  O_blocks_factors period rawL1 period_does_not_decode_raw

def single (i : Fin 3) (lam : Nat) : Fin 3 → Nat :=
  fun j => if j = i then lam else 0

def l1Fib (v : Fin 3 → Nat) : Nat :=
  v ⟨0, by decide⟩ + v ⟨1, by decide⟩ + v ⟨2, by decide⟩

/-- Sum of the coordinates other than `a`. -/
def otherSum (a : Fin 3) (v : Fin 3 → Nat) : Nat :=
  if (a : Nat) = 0 then v ⟨1, by decide⟩ + v ⟨2, by decide⟩
  else if (a : Nat) = 1 then v ⟨0, by decide⟩ + v ⟨2, by decide⟩
  else v ⟨0, by decide⟩ + v ⟨1, by decide⟩

theorem otherSum_le_l1 (a : Fin 3) (v : Fin 3 → Nat) : otherSum a v ≤ l1Fib v := by
  have h : (a : Nat) = 0 ∨ (a : Nat) = 1 ∨ (a : Nat) = 2 := by omega
  rcases h with h | h | h
  · simp [otherSum, l1Fib, h]
  · simp [otherSum, l1Fib, h]
  · simp [otherSum, l1Fib, h]

theorem l1_single (a : Fin 3) (lam : Nat) : l1Fib (single a lam) = lam := by
  have h : (a : Nat) = 0 ∨ (a : Nat) = 1 ∨ (a : Nat) = 2 := by omega
  rcases h with h | h | h
  · have ha : a = ⟨0, by decide⟩ := Fin.ext h
    simp [l1Fib, single, ha, Fin.ext_iff]
  · have ha : a = ⟨1, by decide⟩ := Fin.ext h
    simp [l1Fib, single, ha, Fin.ext_iff]
  · have ha : a = ⟨2, by decide⟩ := Fin.ext h
    simp [l1Fib, single, ha, Fin.ext_iff]

theorem otherSum_single (a : Fin 3) (lam : Nat) : otherSum a (single a lam) = 0 := by
  have h : (a : Nat) = 0 ∨ (a : Nat) = 1 ∨ (a : Nat) = 2 := by omega
  rcases h with h | h | h
  · have ha : a = ⟨0, by decide⟩ := Fin.ext h
    simp [otherSum, single, ha, Fin.ext_iff]
  · have ha : a = ⟨1, by decide⟩ := Fin.ext h
    simp [otherSum, single, ha, Fin.ext_iff]
  · have ha : a = ⟨2, by decide⟩ := Fin.ext h
    simp [otherSum, single, ha, Fin.ext_iff]

/-- Six edge readings: two copies of each of the three axis vectors. -/
def rawScaled (lam : Nat) : Nat :=
  2 * (l1Fib (single ⟨0, by decide⟩ lam) + l1Fib (single ⟨1, by decide⟩ lam) +
    l1Fib (single ⟨2, by decide⟩ lam))

/-- PO-000 H5 on `Nat`: every observer sum is zero and the raw total is `6 * lam`. -/
theorem three_patch_nat (lam : Nat) :
    (∀ a : Fin 3, otherSum a (single a lam) = 0) ∧ rawScaled lam = 6 * lam := by
  refine ⟨fun a => otherSum_single a lam, ?_⟩
  simp [rawScaled, l1_single]
  omega

/-- PO-000 H6 on `Nat`: every bound `M` is exceeded by an all-zero observer family. -/
theorem no_nat_recovery_modulus (M : Nat) :
    ∃ lam : Nat, (∀ a : Fin 3, otherSum a (single a lam) = 0) ∧ M < rawScaled lam := by
  refine ⟨M + 1, (three_patch_nat (M + 1)).1, ?_⟩
  have hraw := (three_patch_nat (M + 1)).2
  omega

def chartSlopeGap (fiberCoeff slope0 slope1 : Int) : Int :=
  fiberCoeff * (slope1 - slope0)

/-- A zero fiber coefficient leaves the chart-slope gap at zero for every slope pair. -/
theorem vertical_kernel_keeps_chart_slope (slope0 slope1 : Int) :
    chartSlopeGap 0 slope0 slope1 = 0 := by
  simp [chartSlopeGap]

/-- PO-000 C4 refusal, finite reading. The graph slopes differ and the chart gap is zero. -/
theorem unqualified_chart_nonlinearity_fails :
    chartSlopeGap 0 0 2 = 0 ∧ (0 : Int) ≠ 2 := by
  decide

theorem nonzero_fiber_moves_chart_slope : chartSlopeGap 1 0 2 = 2 := by
  decide

def repairMass (alpha : Int) : Nat :=
  (1 + alpha).natAbs + ((-1) - (-alpha)).natAbs

/-- PO-000 H9 on `Int`: every diagonal repair of `(1, -1)` has absolute mass at least 2. -/
theorem repair_mass_ge_two (alpha : Int) : 2 ≤ repairMass alpha := by
  have hflip : ((-1) - (-alpha)).natAbs = (1 - alpha).natAbs := by
    have : (-1) - (-alpha) = -(1 - alpha) := by omega
    rw [this, Int.natAbs_neg]
  rw [repairMass, hflip]
  omega

theorem repair_mass_attained : repairMass 0 = 2 := by
  decide

theorem omega_not_exact (alpha : Int) : ¬ ((-alpha) = 1 ∧ (-alpha) = -1) := by
  intro h
  omega

#print axioms defect_transfer
#print axioms positive_raw_does_not_decide_exactness
#print axioms period_does_not_factor_raw
#print axioms three_patch_nat
#print axioms no_nat_recovery_modulus
#print axioms repair_mass_ge_two
#print axioms unqualified_chart_nonlinearity_fails

end Aleph.ProjectionVisibility
