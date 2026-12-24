# OWE-05 · What does position zero name?

**Rank 14.** An accepted frame has exactly two byte positions. Position 0 reads `3C` and position 1 reads `3E`. Even on a fixed two-occupant carrier, the same raw bytes, receipt, presentation event, matching scope and accepted bit list are compatible with opposite assignments of occupants to those positions. Both assignments pass DER-9149's binding, coverage and licence checks. [Seven Lean theorems](../../../lean4/WitnessedDifference/MarkBytePositions.lean)

## Trace from the frame to the report

| Step | Terms supplied | What the owner returns |
| --- | --- | --- |
| DER-9148, `receive_exact` | A framed list of bytes and successful `receive` | Equality with `markBytes`. The new `accepted_byte_trace` checks length 2, the two readings, absence at position 2 and the resulting event. `byte_positions_apart` proves the two readings differ and the two positions exhaust the frame. [BoundaryReceipt](../../../lean4/WitnessedDifference/BoundaryReceipt.lean) |
| DER-9148 to DER-33, `receiveEvent` | The receipt `.mark` | `receiptEvent` produces one `.supply "<>"`. DER-33's `presentedStep` returns the supplied state at a supply event. The exact frame can be recovered from successful recognition. The event carries a string. [Event constructor and consumer](../../../fm/lean/Derivations/Studies/AdmissionReplay.lean) |
| DER-9149, `acceptsIndexed` | Frame, receipt scope and a separately offered scope and list of bits | The checker verifies one occupant per bit on the offered list's **own indices**. Offering no report returns `false`. As a test convention we label an octet `true` exactly when it equals `3E`. Mapping this rule over the accepted frame gives `[false,true]`, which the checker accepts under any matching scope. [Checker](../../../lean4/WitnessedDifference/ReceiptAdmission.lean) · [Test convention and comparison](../../../lean4/WitnessedDifference/MarkBytePositions.lean) |
| From positions to the intended carrier | An interpretation `index : Fin 2 → X` and a total `report : X → Bool` | DER-9149 assigns the scope binding and exhaustiveness to the host. Under pointwise agreement with the offered table, `bound_license_iff_coverage` proves that the licence on `X` is equivalent to coverage by `index`. [Owner's terms](../01_pregenesis/owe_05_der_9149_receipt_admission.md) · [Coverage theorem](chart_gluing.md) |

## The same handoff, two named interpretations

Fix `X = Bool`, so its two occupants already have names. Hold the frame, the actual receipt, the actual event, both scope labels and the offered bit list fixed.

| Interpretation | Occupant at byte 0 | Occupant at byte 1 | Report on named occupants `false, true` | Indexed readings |
| --- | --- | --- | --- | --- |
| A | false | true | false, true | false, true |
| B | true | false | true, false | false, true |

`rivals_meet_terms` verifies coverage, agreement with both offered bits, and the actual licence in each row. `handoff_cannot_name_first` applies any proposed decoder to the common handoff. Correctness on A forces the answer `false` and correctness on B forces `true`. Revealing the report of a **named** occupant would distinguish these rows. The indexed reports alone coincide. [Rivals and decoder obstruction](../../../lean4/WitnessedDifference/MarkBytePositions.lean)

**Exact cost in this class.** The task is to name the first occupant, given all the handoff fields above. Compare every binding of the two positions to the named Boolean carrier with a total report that agrees with the table. Count additional binary answers from the parties. Zero answers fail on A and B. One answer specifying the occupant at byte 0 suffices. In fact `bound_pair_from_position_zero` reconstructs the entire index and report from that answer. This one-bit bound assumes the named two-occupant carrier and the report-binding terms. It does not pay for establishing them on an arbitrary carrier. [Reconstruction theorem](../../../lean4/WitnessedDifference/MarkBytePositions.lean)

`separate_transfer_terms` drops each transfer term in turn. Reading every occupant as false still covers `Bool` and disagrees at byte 1. Keeping the bound reports and adjoining `none` as an unseen occupant preserves agreement at both byte positions and loses coverage. **OWE-05 remains open** at the act that attaches those byte positions to the intended occupants under a complete report. [Control proofs](../../../lean4/WitnessedDifference/MarkBytePositions.lean)

## Replay

Source revision `34910544298f5798ba48bbb7c90ab14c186c427c`. With the pinned Lean 4.33.0 toolchain, build the dependency and check the slice from the repository root.

```sh
lake build +WitnessedDifference.OccurrenceChartGluing:olean
lake env lean fm/lean/WitnessedDifference/MarkBytePositions.lean
```

`accepted_byte_trace`, `byte_positions_apart` and `bound_pair_from_position_zero` report `propext`. The other four declarations also report `Quot.sound`. [Dependency reports](../../../lean4/WitnessedDifference/MarkBytePositions.lean)
