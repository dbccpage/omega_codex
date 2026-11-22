# Six original Regulate ratio and guard signatures

In the scoped Lean 4.33.0 build, each original proposition and its public proof use exactly `[propext, Quot.sound]`. All six use native `Rat`, the archived controller definitions and every original hypothesis. On the stock release all twelve audits also report `Classical.choice`. [Three-stage transcript](axioms.txt) · [Historical receipt](../agent3_grade_one_fixtures/OriginalRationalGates.json)

| Obligation and source | Gate rule on the stated terms | Proof with the core repair alone | Repaired proposition and proof |
| --- | --- | --- | --- |
| [OWE-4649 · collapsed_pair_passes](../../../../lean4/DerivationSources/integration/recovered_sources/papers_lean_recovery/018_constraint_level_regulation_via_multi_channel_obstruction_diagnostics/lean4/Regulate.lean#L137) | A positive cap admits zero geometry and zero curvature. | Uses choice | [Both pass](axioms.txt#L55) |
| [OWE-4650 · deletion_shaped_passes](../../../../lean4/DerivationSources/integration/recovered_sources/papers_lean_recovery/018_constraint_level_regulation_via_multi_channel_obstruction_diagnostics/lean4/Regulate.lean#L174) | Descent from three to zero and zero curvature pass with a positive cap. | Uses choice | [Both pass](axioms.txt#L57) |
| [OWE-4659 · ratio_infinite_rejects](../../../../lean4/DerivationSources/integration/recovered_sources/papers_lean_recovery/018_constraint_level_regulation_via_multi_channel_obstruction_diagnostics/lean4/Regulate.lean#L129) | Zero geometry and strictly positive curvature refuse for every positive cap. | Uses choice | [Both pass](axioms.txt#L59) |
| [OWE-4660 · ratio_positive_admits](../../../../lean4/DerivationSources/integration/recovered_sources/papers_lean_recovery/018_constraint_level_regulation_via_multi_channel_obstruction_diagnostics/lean4/Regulate.lean#L153) | Positive geometry with nonnegative curvature passes at or below the product bound. | Uses choice | [Both pass](axioms.txt#L61) |
| [OWE-4661 · ratio_positive_rejects](../../../../lean4/DerivationSources/integration/recovered_sources/papers_lean_recovery/018_constraint_level_regulation_via_multi_channel_obstruction_diagnostics/lean4/Regulate.lean#L143) | Positive geometry with nonnegative curvature refuses above the product bound. | Uses choice | [Both pass](axioms.txt#L63) |
| [OWE-4662 · tearing_after_descent](../../../../lean4/DerivationSources/integration/recovered_sources/papers_lean_recovery/018_constraint_level_regulation_via_multi_channel_obstruction_diagnostics/lean4/Regulate.lean#L167) | A refused ratio still refuses after a successful descent. | Pass | [Both pass](axioms.txt#L65) |

## Multiplication and agreement

Native `Rat.mul` cancels two cross-gcds before multiplying the remaining numerators and denominators. Its reducedness proof converted exact division to truncating division. That conversion reaches `Nat.right_eq_add` and a proof using `Classical.choice`. For an integer numerator `n` exactly divisible by a positive natural `g`, the new proof takes absolute values of `(n / g) * g = n` and cancels `g` in the naturals. This proves exactly the equality of absolute values needed by the existing coprimality argument. Both executable IR files for `Init.Data.Rat.Basic` match the release byte for byte. [Core patch](rat-mul.patch)

The separate `mul_fields` theorem identifies both fields of multiplication for every pair of original rational inputs, including zero and negative numerators. Its proposition and proof also print the allowlist. The cumulative profile includes the earlier subtraction repair. The original exact-to-truncating-division lemma continues to print choice as a control. [Signature and agreement audit](../../../../lean4/Reasoning/GradeOne/OriginalRegulateMul/Audit.lean) · [Earlier subtraction repair](../original_lifts_sub/README.md)

With the core repair alone, the six propositions and the original tearing-after-descent proof pass. The other five historical proofs inherit classical contradiction from `grind`. Their repaired terms use the order predicates, the sign of the original numerator and decisions on closed rationals. The audit checks the zero cap, failed descent, the nonintegral equality boundary and a curvature just above it. [Proof patch](regulate-proofs.patch)

## Replay

From the repository root, use the pinned Lean 4.33.0 distribution including its shipped sources, and Git.

```sh
lean --run lean4/Reasoning/GradeOne/OriginalLiftsSub/Replay.lean --regulate
```

The replay checks the archived source and receipt blobs, the derivation owner, receipt and named declaration on each of the six worksheet rows, each original proposition against an independently written type, and the actual axiom output at each stage. The first two stages must refuse the forbidden axiom as their sole kernel diagnostic. An empty kernel rechecked 17 roots from 1,131 declarations in the final stage. Appending a Lean file to the command type-checks that file as a caller of the repaired `Regulate` module. The default Lifts replay still verifies its own original transcript. [Shared driver](../../../../lean4/Reasoning/GradeOne/OriginalLiftsSub/Replay.lean) · [Kernel roots](../../../../lean4/Reasoning/GradeOne/OriginalRegulateMul/KernelReplay.lean)
