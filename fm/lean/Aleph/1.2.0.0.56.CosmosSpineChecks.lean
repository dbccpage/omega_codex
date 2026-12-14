import Aleph.«1.2.0.0.15.TriangleSpineChecks»
import Aleph.«1.2.0.0.10.BoundaryReceipt»
import Aleph.«1.1.0.0.143.ReceiptAdmission»
import WitnessedDifference.Descent
import WitnessedDifference.CechContextCohomology

/-!
Remainder of `AnomalonCosmos.CosmosSpineChecks`.
The ten shared triangle declarations stay in `Aleph.«1.2.0.0.15.TriangleSpineChecks»`.
-/

namespace AnomalonCosmos.CosmosSpineChecks

/-- Exact malformed frame `[0x3C, 0x3F]` (`"<?"`) refused by both Lean and Rust. -/
def malformedFrame : List UInt8 := [0x3C, 0x3F]

theorem pregenesis_frame_parity :
    WitnessedDifference.BoundaryReceipt.receive WitnessedDifference.BoundaryReceipt.markBytes = some .mark ∧
    WitnessedDifference.BoundaryReceipt.receive malformedFrame = none ∧
    WitnessedDifference.ReceiptAdmission.acceptsIndexed
      WitnessedDifference.BoundaryReceipt.markBytes 0 (some (0, [false, true])) = true ∧
    WitnessedDifference.ReceiptAdmission.acceptsIndexed
      malformedFrame 0 (some (0, [false, true])) = false ∧
    WitnessedDifference.ReceiptAdmission.acceptsIndexed
      WitnessedDifference.BoundaryReceipt.markBytes 0 (some (0, [false])) = false := by
  decide

theorem wdp_running_pair_and_lift_refusal :
    d0Triangle cochainX = (0, 0, 0) ∧
    d0Triangle cochainY = (0, 0, 0) ∧
    d0Triangle cochainX = d0Triangle cochainY ∧
    d1Triangle (d0Triangle cochainX) = 0 ∧
    valueAtZero cochainX ≠ valueAtZero cochainY ∧
    ¬ WitnessedDifference.Descent.FactorsThrough d0Triangle valueAtZero ∧
    d1Triangle nonClosedEdge = 1 ∧
    dualDot dualWitnessOnes nonClosedEdge = 1 ∧
    (∀ v : Int × Int × Int, dualDot dualWitnessOnes (d0Triangle v) = 0) := by
  refine ⟨rfl, rfl, rfl, rfl, by decide, ?_, rfl, rfl, ?_⟩
  · rintro ⟨F, hF⟩
    have hx := hF cochainX
    have hy := hF cochainY
    have hxy : d0Triangle cochainX = d0Triangle cochainY := rfl
    rw [hxy] at hx
    have heq : valueAtZero cochainX = valueAtZero cochainY := hx.symm.trans hy
    exact absurd heq (by decide)
  · intro v
    rcases v with ⟨v0, v1, v2⟩
    unfold dualDot dualWitnessOnes d0Triangle
    dsimp only
    omega

/-- `DER-52` 3-window overlap frustration parity target `(false, false, true)` vs
consistent control `(false, false, false)` (matching Rust `presheaf::solve_observer_descent`). -/
theorem der52_three_window_parity_parity :
    WitnessedDifference.CechContextCohomology.classZ2
      WitnessedDifference.CechContextCohomology.speckerSys
      WitnessedDifference.CechContextCohomology.speckerTarget ≠
    WitnessedDifference.CechContextCohomology.zeroClassZ2
      WitnessedDifference.CechContextCohomology.speckerSys ∧
    (∃ x, WitnessedDifference.CechContextCohomology.speckerSys.d0Mod2 x =
      (fun _ : Fin 3 => false)) := by
  refine ⟨WitnessedDifference.CechContextCohomology.speckerParity_class_nonzero, ⟨fun _ => false, ?_⟩⟩
  funext c
  revert c
  decide

end AnomalonCosmos.CosmosSpineChecks
