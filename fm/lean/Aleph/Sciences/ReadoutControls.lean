/-
Recomposed into Aleph (Slice C, AuthorityEffect: None; not pushed).
Origin: fm/lean/Sciences/Physics/Quantum/Majorana/ReadoutControls.lean at dbccpage/omega_codex pin 5eb6fab6adefea30ec142e2a336baf157911a226.
Mechanical changes only: this banner and import rewriting to Aleph.Sciences.* where applicable.
-/
/-!
# Condensed Majorana Finite Readout Controls

AuthorityEffect: None.

Condenses the five standalone finite integer/GF(2) control modules into distinct
namespaces inside a single Core Lean 4.33.0 file (zero Mathlib):
1. `MajoranaCosetWeightImport`: 2x4 GF(2) coset weight witness (`MAJ-IMPORT-COSET-WEIGHT-NP-HARD`).
2. `MajoranaLegacyCarrierRetraction`: trivial identity coboundary control (`MAJ-LEGACY-CARRIER-RETRACTION`).
3. `MajoranaOpenEvidenceAdequacy`: integer coordinate kernel separation on `(1, 0)` vs `(1, 1)`.
4. `MajoranaOpenLindbladTransferEnvelope`: open-system cubic envelope check (`4 + T^3` vs `3 T^2`).
5. `TetronFourModeCounts`: integer Euler/Betti count check (`modeCount = 4`, `channelCount = 4`, `islandCount = 1`).
-/

namespace MajoranaCosetWeightImport

def bit (n i : Nat) : Nat := n / (2 ^ i) % 2
def row1 (n : Nat) : Nat := (bit n 0 + bit n 1) % 2
def row2 (n : Nat) : Nat := (bit n 1 + bit n 2 + bit n 3) % 2

def dot4 (a b c d n : Nat) : Nat :=
  (a * bit n 0 + b * bit n 1 + c * bit n 2 + d * bit n 3) % 2

def inCoset (n : Nat) : Bool := row1 n == 1 && row2 n == 0
def inKernel (n : Nat) : Bool := row1 n == 0 && row2 n == 0
def wt (n : Nat) : Nat := bit n 0 + bit n 1 + bit n 2 + bit n 3
def weight1 (n : Nat) : Bool := wt n == 1
def coset : List Nat := (List.range 16).filter inCoset
def kernel : List Nat := (List.range 16).filter inKernel

theorem length_sixteen : (List.range 16).length = 16 := by decide
theorem row1_matches : (List.range 16).all (fun n => row1 n == dot4 1 1 0 0 n) = true := by decide
theorem row2_matches : (List.range 16).all (fun n => row2 n == dot4 0 1 1 1 n) = true := by decide
theorem coset_is : coset = [1, 6, 10, 13] := by decide
theorem coset_weights : coset.map wt = [1, 2, 2, 3] := by decide
theorem min_weight_one : coset.foldl Nat.min 4 = 1 := by decide
theorem weight_one_labels : coset.filter weight1 = [1] := by decide
theorem label_one_coordinates : bit 1 0 = 1 ∧ bit 1 1 = 0 ∧ bit 1 2 = 0 ∧ bit 1 3 = 0 := by decide
theorem kernel_is : kernel = [0, 7, 11, 12] := by decide

end MajoranaCosetWeightImport

namespace MajoranaLegacyCarrierRetraction

abbrev V (t : Nat) := Fin t → Bool

def zero1 : V 1 := fun _ => false
def d0 {t : Nat} (a : V t) : V t := a
def d1 {t : Nat} (_w : V t) : V 1 := zero1
def isExact {t : Nat} (w : V t) : Prop := ∃ a : V t, d0 a = w
def isCocycle {t : Nat} (w : V t) : Prop := d1 w = zero1
def isClosed {t : Nat} (w : V t) : Prop := isCocycle w ∧ ¬ isExact w

theorem d0_id {t : Nat} (a : V t) : d0 a = a := rfl
theorem nilpotent {t : Nat} (a : V t) : d1 (d0 a) = zero1 := rfl
theorem all_cocycle {t : Nat} (w : V t) : isCocycle w := rfl
theorem all_exact {t : Nat} (w : V t) : isExact w := ⟨w, rfl⟩

theorem no_closed {t : Nat} (w : V t) : ¬ isClosed w := by
  intro h
  exact h.2 (all_exact w)

theorem window_no_closed :
    (∀ w : V 1, ¬ isClosed w) ∧
    (∀ w : V 2, ¬ isClosed w) ∧
    (∀ w : V 3, ¬ isClosed w) ∧
    (∀ w : V 4, ¬ isClosed w) :=
  ⟨fun w => no_closed w, fun w => no_closed w, fun w => no_closed w, fun w => no_closed w⟩

end MajoranaLegacyCarrierRetraction

namespace MajoranaOpenEvidenceAdequacy

def topo : Int × Int := (1, 0)
def andreev : Int × Int := (1, 1)
def readingDiff : Int × Int := (topo.1 - andreev.1, topo.2 - andreev.2)
def firstCoord (v : Int × Int) : Int := v.1
def secondCoord (v : Int × Int) : Int := v.2

theorem diff_is_zero_neg_one : readingDiff = (0, -1) := by decide

theorem first_coord_kernel :
    firstCoord readingDiff = 0 ∧ firstCoord topo = 1 ∧ firstCoord andreev = 1 := by decide

theorem second_coord_separates :
    secondCoord readingDiff = -1 ∧ secondCoord topo = 0 ∧ secondCoord andreev = 1 ∧
      secondCoord topo ≠ secondCoord andreev := by decide

end MajoranaOpenEvidenceAdequacy

namespace MajoranaOpenLindbladTransferEnvelope

def f (T : Nat) : Nat := 4 + T * T * T
def comparison (T : Nat) : Nat := 3 * T * T

theorem envelope_at_one : f 1 = 5 ∧ comparison 1 = 3 ∧ f 1 > comparison 1 := by decide
theorem envelope_at_two : f 2 = 12 ∧ comparison 2 = 12 ∧ f 2 = comparison 2 := by decide
theorem envelope_at_three : f 3 = 31 ∧ comparison 3 = 27 ∧ f 3 > comparison 3 := by decide
theorem envelope_positive : f 2 = 12 ∧ 12 > 0 := by decide
theorem defect_zero_below_envelope : (0 : Nat) < f 2 := by decide

end MajoranaOpenLindbladTransferEnvelope

namespace TetronFourModeCounts

def modeCount : Nat := 4
def channelCount : Nat := 4
def islandCount : Nat := 1

theorem counts : modeCount = 4 ∧ channelCount = 4 ∧ islandCount = 1 := by decide
theorem eulerChar : (modeCount : Int) - channelCount + islandCount = 1 := by decide
theorem bettiArithmetic : ((channelCount : Int) - islandCount) - ((modeCount : Int) - 1) = 0 := by decide
theorem cornerParity : (1 + 1) % 2 = 0 ∧ modeCount * 2 = 8 ∧ 8 % 2 = 0 := by decide
theorem fourNeTwo : modeCount ≠ 2 := by decide

end TetronFourModeCounts

