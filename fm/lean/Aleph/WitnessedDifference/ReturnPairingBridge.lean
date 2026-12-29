import WitnessedDifference.PairedPartnerReturn
import Aleph.«1.1.0.0.161.ShadowPhaseBlindDescent»

/-!
# Ordered return and repair pairing

The return step and sector comparison are declared. A return row records four
samples on the same staging coordinates. Signed charge scaling specifies
exactly which part of the staging remains visible.
-/

namespace WitnessedDifference.ReturnPairingBridge

open OmegaCodex.Core OmegaCodex.Recovery
open CycleRepairWeightBlocks (Sector)
open SignedCycleWeightBlocks (cycleCharge)
open FourReturnRepair
open ResolvedRepairCapacity (scaleClaims resolved_capacity_is_diagonal)
open PairedCycleRepair (self_matched_minimum_is_capacity
  polarized_capacity_is_difference_of_attained_minima)

/-- The signed charge readout after an integer stage scales the sector claims. -/
def stagedCharge {n : Nat} (sectors : Fin n → Sector) (stage : Staging (Fin n)) :
    Staging (Fin n) := fun i => stage i * cycleCharge (sectors i)

theorem stagedCharge_is_scaled_claim_charge {n : Nat} (sectors : Fin n → Sector)
    (stage : Staging (Fin n)) (i : Fin n) :
    stagedCharge sectors stage i = cycleCharge (scaleClaims (sectors i) (stage i)) := by
  unfold stagedCharge cycleCharge scaleClaims CycleL1Minimum.hol
  rw [CycleL1Minimum.sumOver_const_mul, Int.mul_left_comm]

/-- The readout identifies two stages precisely when they agree on nonzero base charges. -/
theorem stagedCharge_eq_iff_active_agreement {n : Nat} (sectors : Fin n → Sector)
    (u v : Staging (Fin n)) :
    stagedCharge sectors u = stagedCharge sectors v ↔
      ∀ i, cycleCharge (sectors i) ≠ 0 → u i = v i := by
  constructor
  · intro same i active
    exact Int.eq_of_mul_eq_mul_right active (congrFun same i)
  · intro same
    funext i
    unfold stagedCharge
    by_cases active : cycleCharge (sectors i) = 0
    · simp [active]
    · rw [same i active]

theorem stagedCharge_zero_iff_active_zero {n : Nat} (sectors : Fin n → Sector)
    (u : Staging (Fin n)) :
    stagedCharge sectors u = vzero ↔ ∀ i, cycleCharge (sectors i) ≠ 0 → u i = 0 := by
  have zero : stagedCharge sectors vzero = vzero := by
    funext i
    simp [stagedCharge, vzero]
  rw [← zero, stagedCharge_eq_iff_active_agreement]
  rfl

/-- The attained paired minima and resolved diagonal capacity use the same stages. -/
theorem shared_staging_polarizations {n : Nat} (sectors : Fin n → Sector)
    (u v : Staging (Fin n)) :
    pol (pairedReadout sectors) u v =
        pol (fun w => SectorCapacity.diagonal
          (fun i => cycleCharge (sectors i) * cycleCharge (sectors i)) w) u v ∧
    pol (pairedReadout sectors) u v =
        4 * SectorCapacity.weightedDot (fun _ => 1)
          (stagedCharge sectors u) (stagedCharge sectors v) := by
  constructor
  · have equal (w : Staging (Fin n)) :
        pairedReadout sectors w = SectorCapacity.diagonal
          (fun i => cycleCharge (sectors i) * cycleCharge (sectors i)) w :=
      (self_matched_minimum_is_capacity _).trans (resolved_capacity_is_diagonal sectors w)
    unfold pol
    rw [equal, equal]
  · exact polarized_capacity_is_difference_of_attained_minima sectors u v

open ReturnOrbit (advance advance_add)

/-- Reverse the three non-anchor orbit positions so one step gives DER-9145's turn. -/
def returnRow {X Y : Type} (next : X → X) (readout : X → Y) (x : X) : ReturnRow Y :=
  ⟨readout x, readout (advance next 3 x), readout (advance next 2 x), readout (next x)⟩

theorem returnRow_advances_by_turn {X Y : Type} (next : X → X) (readout : X → Y) (x : X)
    (closes : advance next 4 x = x) :
    returnRow next readout (next x) = turn (returnRow next readout x) := by
  have shift (k : Nat) : advance next k (next x) = advance next (k+1) x :=
    (advance_add next k 1 x).symm
  unfold returnRow turn
  rw [shift 3, shift 2, closes]
  rfl

open PairedPartnerReturn (combined Involution Free combined_injective minimum_eight)
open GaussianIntQuantumReadout (GaussianInt gaussian_ext gmul gconj gi)

/-- The attained eight-position partner orbit supplies an ordered row for every staged readout. -/
theorem attained_partner_order_carries_repair_pairing {n : Nat}
    (sectors : Fin n → Sector) :
    ∃ (a b : Fin 8 → Fin 8) (x : Fin 8),
      Involution a ∧ Involution b ∧ Free a ∧ Free b ∧
      let step := combined a b
      Function.Injective (ReturnOrbit.orbit step x) ∧
      ∀ readout : Fin 8 → Staging (Fin n),
        let row := returnRow step readout x
        let cap := pairedReadout sectors
        returnRow step readout (step x) = turn row ∧
        (4 * (cap row.first + cap row.second + cap row.third + cap row.fourth) =
          cap (total row) + cap (alternating row) + 2 * (cap (oddFirst row) + cap (oddSecond row))) ∧
        ∀ i, oddCharge sectors (returnRow step readout (step x)) i =
          gmul gi (oddCharge sectors row i) := by
  obtain ⟨a, b, x, ha, hb, fa, fb, closes, retains⟩ := minimum_eight.1
  refine ⟨a, b, x, ha, hb, fa, fb,
    ReturnOrbit.orbit_has_exactly_four_distinct_labels _ (combined_injective a b ha hb) x closes retains,
    fun readout => ?_⟩
  have rotates := returnRow_advances_by_turn (combined a b) readout x closes
  refine ⟨rotates, paired_cycle_minima_obey_four_return_parseval sectors _, fun i => ?_⟩
  rw [rotates]
  exact odd_charge_turn_is_multiplication_by_i sectors _ i

private theorem common_quarter_turn_preserves_product (z w : GaussianInt) :
    gmul (gconj (gmul gi z)) (gmul gi w) = gmul (gconj z) w := by
  apply gaussian_ext <;> simp [gmul, gconj, gi, Int.neg_mul, Int.mul_neg] <;> omega

theorem common_anchor_shift_preserves_pairing {n : Nat} (sectors : Fin n → Sector)
    (r s : ReturnRow (Staging (Fin n))) :
    oddPairing sectors (turn r) (turn s) = oddPairing sectors r s := by
  rw [odd_pairing_is_scaled_conjugate_dot, odd_pairing_is_scaled_conjugate_dot]
  simp only [odd_charge_turn_is_multiplication_by_i, common_quarter_turn_preserves_product]

theorem shifting_both_return_seeds_preserves_pairing {n : Nat} {X : Type}
    (sectors : Fin n → Sector) (step : X → X)
    (u v : X → Staging (Fin n)) (x y : X)
    (closesX : advance step 4 x = x) (closesY : advance step 4 y = y) :
    oddPairing sectors (returnRow step u (step x)) (returnRow step v (step y)) =
      oddPairing sectors (returnRow step u x) (returnRow step v y) := by
  rw [returnRow_advances_by_turn step u x closesX, returnRow_advances_by_turn step v y closesY]
  exact common_anchor_shift_preserves_pairing sectors _ _

private def unitSector : Sector where
  size := 2
  claims e := if e = 0 then 1 else 0
  price _ := 1
  light := ⟨0, by decide⟩
  lightest _ := Nat.le_refl _

private def singleOdd : ReturnRow (Staging (Fin 1)) :=
  ⟨fun _ => 1, fun _ => 0, fun _ => 0, fun _ => 0⟩

/-- An anchor shift of the second row alone changes a real self-pairing to an imaginary value. -/
theorem independent_anchor_shift_can_change_pairing :
    oddPairing (fun _ : Fin 1 => unitSector) singleOdd singleOdd = ⟨4, 0⟩ ∧
      oddPairing (fun _ : Fin 1 => unitSector) singleOdd (turn singleOdd) = ⟨0, 4⟩ := by
  decide +kernel

section GaussianRational

open AmplitudeBridge (GaussRat int_mul_pos)
open ClassicalCorner (GaussInt)
open ShadowPhaseBlindDescent (RowSparseG mvG descendsG_iff_rowSparseG
  fsum fsum_congr fsum_mul_right norm_sum_of_sparse)

/-- A finite Gaussian-rational family over a common positive denominator. -/
structure Cleared (I : Type) where
  numerator : I → GaussInt
  denominator : Int
  positive : 0 < denominator

def Cleared.entry {I : Type} (u : Cleared I) (i : I) : GaussRat :=
  ⟨(u.numerator i).re, (u.numerator i).im, u.denominator, u.positive⟩

/-- An explicit finite cover suffices to put separately recorded entries over one denominator. -/
theorem finite_entries_admit_common_denominator {I : Type} [DecidableEq I]
    (indices : List I) (input : I → GaussRat) :
    ∃ common : Cleared I, ∀ i ∈ indices, GaussRat.eqRat (common.entry i) (input i) := by
  induction indices with
  | nil =>
    exact ⟨⟨fun _ => ⟨0, 0⟩, 1, by decide⟩, by simp⟩
  | cons head tail ih =>
    obtain ⟨previous, represents⟩ := ih
    let first := input head
    let common : Cleared I := ⟨fun i =>
      if i = head then ⟨first.re * previous.denominator, first.im * previous.denominator⟩
      else ⟨(previous.numerator i).re * first.den, (previous.numerator i).im * first.den⟩,
      first.den * previous.denominator, int_mul_pos first.den_pos previous.positive⟩
    refine ⟨common, fun i member => ?_⟩
    by_cases equal : i = head
    · subst i
      constructor
      · change ((if head = head then _ else _ : GaussInt).re) * first.den =
          first.re * (first.den * previous.denominator)
        rw [if_pos (rfl : head = head)]
        ac_rfl
      · change ((if head = head then _ else _ : GaussInt).im) * first.den =
          first.im * (first.den * previous.denominator)
        rw [if_pos (rfl : head = head)]
        ac_rfl
    · have rest : i ∈ tail := (List.mem_cons.mp member).resolve_left equal
      have same := represents i rest
      unfold GaussRat.eqRat Cleared.entry at same ⊢
      constructor
      · change ((if i = head then _ else _ : GaussInt).re) * (input i).den =
          (input i).re * (first.den * previous.denominator)
        simp only [if_neg equal]
        calc
          (previous.numerator i).re * first.den * (input i).den =
              ((previous.numerator i).re * (input i).den) * first.den := by ac_rfl
          _ = ((input i).re * previous.denominator) * first.den := by rw [same.1]
          _ = _ := by ac_rfl
      · change ((if i = head then _ else _ : GaussInt).im) * (input i).den =
          (input i).im * (first.den * previous.denominator)
        simp only [if_neg equal]
        calc
          (previous.numerator i).im * first.den * (input i).den =
              ((previous.numerator i).im * (input i).den) * first.den := by ac_rfl
          _ = ((input i).im * previous.denominator) * first.den := by rw [same.2]
          _ = _ := by ac_rfl

def rationalMatrixNumerator {m n : Nat} (M : Cleared (Fin m × Fin n)) :
    Fin m → Fin n → GaussInt := fun i j => M.numerator (i, j)

def rationalMatrixAction {m n : Nat} (M : Cleared (Fin m × Fin n))
    (u : Cleared (Fin n)) : Cleared (Fin m) :=
  ⟨mvG (rationalMatrixNumerator M) u.numerator, M.denominator * u.denominator,
    int_mul_pos M.positive u.positive⟩

/-- Equality of the coordinate squared norms, compared by exact cross multiplication. -/
def RationalNormsEqual {n : Nat} (u v : Cleared (Fin n)) : Prop :=
  ∀ j, GaussInt.norm (u.numerator j) * (v.denominator * v.denominator) =
    GaussInt.norm (v.numerator j) * (u.denominator * u.denominator)

def RationalDescends {m n : Nat} (M : Cleared (Fin m × Fin n)) : Prop :=
  ∀ u v, RationalNormsEqual u v →
    RationalNormsEqual (rationalMatrixAction M u) (rationalMatrixAction M v)

/-- The entries with nonzero numerator norm are exactly the nonzero rational entries. -/
theorem rational_norm_descent_iff_row_sparse {m n : Nat} (M : Cleared (Fin m × Fin n)) :
    RationalDescends M ↔ RowSparseG (rationalMatrixNumerator M) := by
  let matrix := rationalMatrixNumerator M
  constructor
  · intro h
    apply (descendsG_iff_rowSparseG matrix).mp
    intro u v same i
    let U : Cleared (Fin n) := ⟨u, 1, by decide⟩
    let V : Cleared (Fin n) := ⟨v, 1, by decide⟩
    have reports : RationalNormsEqual U V := fun j => by simpa [U, V] using same j
    have outputs := h U V reports i
    have cleared :
        GaussInt.norm (mvG matrix u i) * (M.denominator * M.denominator) =
          GaussInt.norm (mvG matrix v i) * (M.denominator * M.denominator) := by
      simpa [U, V, rationalMatrixAction, matrix] using outputs
    exact Int.eq_of_mul_eq_mul_right (Int.ne_of_gt (int_mul_pos M.positive M.positive)) cleared
  · intro sparse u v same i
    let rowNorm (j : Fin n) := GaussInt.norm (matrix i j)
    let D := M.denominator
    have clear (p q : Cleared (Fin n)) :
        GaussInt.norm (mvG matrix p.numerator i) * ((D * q.denominator) * (D * q.denominator)) =
          (D * D) * fsum n (fun j => rowNorm j *
            (GaussInt.norm (p.numerator j) * (q.denominator * q.denominator))) := by
      have factor :
          fsum n (fun j => rowNorm j *
              (GaussInt.norm (p.numerator j) * (q.denominator * q.denominator))) =
            fsum n (fun j => rowNorm j * GaussInt.norm (p.numerator j)) *
              (q.denominator * q.denominator) := by
        rw [← fsum_mul_right]
        exact fsum_congr (fun _ => (Int.mul_assoc _ _ _).symm)
      have sparseFormula : GaussInt.norm (mvG matrix p.numerator i) =
          fsum n (fun j => rowNorm j * GaussInt.norm (p.numerator j)) :=
        norm_sum_of_sparse n (matrix i) p.numerator (sparse i)
      rw [sparseFormula, factor]
      ac_rfl
    change GaussInt.norm (mvG matrix u.numerator i) *
        ((D * v.denominator) * (D * v.denominator)) =
      GaussInt.norm (mvG matrix v.numerator i) *
        ((D * u.denominator) * (D * u.denominator))
    rw [clear u v, clear v u]
    exact congrArg ((D * D) * ·) (fsum_congr (fun j => congrArg (rowNorm j * ·) (same j)))

end GaussianRational

end WitnessedDifference.ReturnPairingBridge

#print axioms WitnessedDifference.ReturnPairingBridge.stagedCharge_is_scaled_claim_charge
#print axioms WitnessedDifference.ReturnPairingBridge.stagedCharge_eq_iff_active_agreement
#print axioms WitnessedDifference.ReturnPairingBridge.stagedCharge_zero_iff_active_zero
#print axioms WitnessedDifference.ReturnPairingBridge.shared_staging_polarizations
#print axioms WitnessedDifference.ReturnPairingBridge.returnRow_advances_by_turn
#print axioms WitnessedDifference.ReturnPairingBridge.attained_partner_order_carries_repair_pairing
#print axioms WitnessedDifference.ReturnPairingBridge.common_anchor_shift_preserves_pairing
#print axioms WitnessedDifference.ReturnPairingBridge.shifting_both_return_seeds_preserves_pairing
#print axioms WitnessedDifference.ReturnPairingBridge.independent_anchor_shift_can_change_pairing
#print axioms WitnessedDifference.ReturnPairingBridge.finite_entries_admit_common_denominator
#print axioms WitnessedDifference.ReturnPairingBridge.rational_norm_descent_iff_row_sparse
