import Aleph.«0.0.2.1.1.ZeroEquivalence»
import Aleph.«1.2.0.0.8.ObsDescent»
import Aleph.«0.1.3.1.0.GrammarMinimum»
import Aleph.«0.1.4.0.0.SeparationProgress»
import Aleph.«0.0.2.1.0.PrimitiveDifference»
import Aleph.«0.0.2.1.3.PositiveApartness»
import Aleph.«0.2.4.0.22.U0Beginning»
import Aleph.«0.3.5.0.3.KeepEndorsement»
import Aleph.«0.2.4.0.20.ThreePointMapInvalidation»
import Aleph.«0.2.5.0.0.BypassContact»
import Aleph.«0.2.5.0.3.ContextProgram»
import Aleph.«1.1.0.0.29.FirstThings»
import Aleph.«1.1.0.0.125.OccurrenceChartGluing»
import Aleph.«1.1.0.0.143.ReceiptAdmission»
import WitnessedDifference.Descent
import WitnessedDifference.CechContextCohomology
import Aleph.«1.1.3.0.1.ExecutableReasoning»

/-!
# Anomalon Cosmos Spine Verification & Cross-Language Parity Checks

Collects the core spine declarations (`<>` -> `U0` -> `U1` -> `Genesis` -> `WDP`),
concrete `(x, y)` discriminating examples (`R(x) = R(y)` and `A(x) ≠ A(y)`),
explicit refusal inputs matching Rust (`engine_wdp` / `pregenesis_owe05_slice.rs` /
`wdp_discriminating_e2e.rs` / SPEC §3.3(2)), `d1 ∘ d0 = 0` cochain composite witness,
and `#print axioms` / `#eval` outputs.

Init-only (`v4.33.0`, zero Mathlib, zero `sorry`, zero custom axioms).
-/

namespace AnomalonCosmos.CosmosSpineChecks

/-! ## 1. Running Discriminating Pair `(x, y)` and Concrete Refusals (§3.3(2)) -/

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

/-- Concrete `C^0` -> `C^1` coboundary `d0` matching Rust `triangle_d0_matrix`
(`(v0,v1), (v1,v2), (v2,v0)` on `[v0, v1, v2]`). -/
def d0Triangle (v : Int × Int × Int) : Int × Int × Int :=
  (v.2.1 - v.1, v.2.2 - v.2.1, v.1 - v.2.2)

/-- Concrete `C^1` -> `C^2` coboundary `d1 = [1, 1, 1]`. -/
def d1Triangle (e : Int × Int × Int) : Int :=
  e.1 + e.2.1 + e.2.2

/-- Exact dual pairing `<w, e>` for `DualWitnessCertificate`. -/
def dualDot (w e : Int × Int × Int) : Int :=
  w.1 * e.1 + w.2.1 * e.2.1 + w.2.2 * e.2.2

/-- Universal composite witness: `d1 ∘ d0 = 0` on every `C^0` cochain over the triangle. -/
theorem d1_comp_d0_eq_zero (v : Int × Int × Int) : d1Triangle (d0Triangle v) = 0 := by
  rcases v with ⟨v0, v1, v2⟩
  unfold d1Triangle d0Triangle
  dsimp only
  omega

/-- Running WDP discriminating pair `(x, y)` on `C^0`:
`x = (0, 0, 0)` (`valueAtZero = 0`) vs `y = (1, 1, 1)` (`valueAtZero = 1`)
have identical unanchored `d0` edges `(0, 0, 0)` and `d1 = 0`, yet `valueAtZero` separates them.
Unanchored descent through `d0Triangle` is blocked (`¬ FactorsThrough`), while anchoring at `v0`
separates them. Meanwhile `nonClosed = (0, 0, 1)` fails `d1 = 0` with dual witness `(1, 1, 1)`. -/
def cochainX : Int × Int × Int := (0, 0, 0)
def cochainY : Int × Int × Int := (1, 1, 1)
def nonClosedEdge : Int × Int × Int := (0, 0, 1)
def dualWitnessOnes : Int × Int × Int := (1, 1, 1)

def valueAtZero (v : Int × Int × Int) : Int := v.1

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

/-- `U0 -> U1` running discriminating example (`BypassContact.live` vs `BypassContact.servo`):
same original grip reading, opposite `Answered` future, separated by bypass flag. -/
theorem u1_bypass_running_pair (q : OmegaCodex.U1.BypassContact.Query) :
    (OmegaCodex.U1.BypassContact.servo q).original = (OmegaCodex.U1.BypassContact.live q).original ∧
    OmegaCodex.U1.BypassContact.Answered q (OmegaCodex.U1.BypassContact.live q) ∧
    ¬ OmegaCodex.U1.BypassContact.Answered q (OmegaCodex.U1.BypassContact.servo q) ∧
    OmegaCodex.U1.BypassContact.flag (OmegaCodex.U1.BypassContact.live q) = false ∧
    OmegaCodex.U1.BypassContact.flag (OmegaCodex.U1.BypassContact.servo q) = true := by
  refine ⟨?_, Or.inl rfl, ?_, rfl, rfl⟩
  · rcases q with ⟨p, t, c⟩
    cases p <;> cases t <;> cases c <;> rfl
  · simp [OmegaCodex.U1.BypassContact.Answered, OmegaCodex.U1.BypassContact.servo,
      OmegaCodex.U1.BypassContact.motor, OmegaCodex.U1.BypassContact.requested]

#eval ("pregenesis_mark", WitnessedDifference.BoundaryReceipt.receive [0x3C, 0x3E] == some .mark)
#eval ("pregenesis_malformed_0x3C_0x3F", WitnessedDifference.BoundaryReceipt.receive [0x3C, 0x3F] == none)
#eval ("acceptsIndexed_valid_bool", WitnessedDifference.ReceiptAdmission.acceptsIndexed [0x3C, 0x3E] 0 (some (0, [false, true])))
#eval ("acceptsIndexed_malformed_0x3C_0x3F", WitnessedDifference.ReceiptAdmission.acceptsIndexed [0x3C, 0x3F] 0 (some (0, [false, true])))
#eval ("acceptsIndexed_singleton_y", WitnessedDifference.ReceiptAdmission.acceptsIndexed [0x3C, 0x3E] 0 (some (0, [false])))
#eval ("wdp_d0_x", d0Triangle cochainX)
#eval ("wdp_d0_y", d0Triangle cochainY)
#eval ("wdp_d1_d0_x", d1Triangle (d0Triangle cochainX))
#eval ("wdp_d1_nonclosed", d1Triangle nonClosedEdge)
#eval ("wdp_dual_dot_nonclosed", dualDot dualWitnessOnes nonClosedEdge)

end AnomalonCosmos.CosmosSpineChecks

/-! ## 2. Axiom Census (`#print axioms`) Across Core Spine -/

-- D, Z, Quotient Descent & 3-Point Transitivity Failure
#print axioms OmegaCodex.ZeroEquivalence.unary_descends_iff
#print axioms OmegaCodex.ZeroEquivalence.isolatedEdge_not_equivalence_complement
#print axioms ObsDescent.obsQuotient_mk_eq_iff
#print axioms ObsDescent.descend_exists_iff
#print axioms ObsDescent.descend_blocked_of_witness
#print axioms ObsDescent.collapseAllObs_no_view_descend
#print axioms WitnessedDifference.Descent.obstruction_empty_iff_factors

-- Cut, Pointing, Retention, Distinctness, U0 -> U1
#print axioms PrimDiff.irrefl_witness_ne
#print axioms OmegaCodex.PrimitiveDifference.irrefl_witness_ne
#print axioms WitnessedDifference.PointingFloor.own_ends_a_o
#print axioms WitnessedDifference.PointingFloor.k2_padoa
#print axioms WitnessedDifference.PointingFloor.k5_padoa
#print axioms WitnessedDifference.Beginning.oneOcc_initial
#print axioms WitnessedDifference.Beginning.oneOcc_iso_d2
#print axioms WitnessedDifference.Beginning.ne_forced
#print axioms WitnessedDifference.Beginning.beginning_embeds
#print axioms WitnessedDifference.Beginning.twoOcc_not_initial
#print axioms U0.KeepEndorsement.filed_preserves_history
#print axioms U0.KeepEndorsement.withdrawal_requires_current_keep
#print axioms Apartness.indist_equivalence
#print axioms Apartness.symm_without_cotrans_breaks_trans
#print axioms Apartness.orientations_same_apartness
#print axioms OmegaCodex.U1.BypassContact.minimum_at_live
#print axioms OmegaCodex.U1.BypassContact.replay_and_servo
#print axioms OmegaCodex.U1.Genesis.compiled_same_iff

-- Pre-Genesis Receipt, Chart Gluing, Cech Cohomology, WdpReasoning & MinimalSeparation
#print axioms WitnessedDifference.FirstThings.inscription_underdetermines_floor
#print axioms WitnessedDifference.ReceiptAdmission.licensed_has_unique_occurrence
#print axioms WitnessedDifference.OccurrenceChartGluing.no_indexed_observation_license
#print axioms WitnessedDifference.LocalCompatibility.three_window_frustrated_parity_obstruction
#print axioms WitnessedDifference.CechContextCohomology.glues_iff_class_zero
#print axioms WitnessedDifference.CechContextCohomology.speckerParity_class_nonzero
#print axioms OmegaCodex.MinimalSeparation.collapsed4_equivalence
#print axioms Derivation.no_insts_no_separation
#print axioms WitnessedReasoning.derivable_iff_entailed
#print axioms WitnessedReasoning.Executable.checkProof_sound
#print axioms WitnessedReasoning.Executable.checkCountermodel_sound

-- Parity & Running Pair Theorems in CosmosSpineChecks
#print axioms AnomalonCosmos.CosmosSpineChecks.pregenesis_frame_parity
#print axioms AnomalonCosmos.CosmosSpineChecks.d1_comp_d0_eq_zero
#print axioms AnomalonCosmos.CosmosSpineChecks.wdp_running_pair_and_lift_refusal
#print axioms AnomalonCosmos.CosmosSpineChecks.der52_three_window_parity_parity
#print axioms AnomalonCosmos.CosmosSpineChecks.u1_bypass_running_pair
