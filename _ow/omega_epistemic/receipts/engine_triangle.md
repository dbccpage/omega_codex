# Triangle: three locally consistent XOR commitments with no joint model

**Domain:** logic (incompatible commitments)
**Provider:** offline replay provider (scripted, seeded, no model calls) (2 calls)

## Phases

- Present: 3 contexts (c12, c23, c13) + global c123; diagonal mixture over argument supports: entropy 2.5850 bits (diagnostic); coherent lift (real amplitudes, raw support mass 6, normalized): purity 1.0000
- Densify: shared-structure question predictions: mixture 0.1667 vs coherent lift 0.6667 (interference from overlapping supports; real amplitudes only, no invented phases)
- Obstruct: pairwise consistent, jointly inconsistent; SAT core [0, 1, 2, 3, 4, 5]; F2 certificate [0, 1, 2] (verified 0=1 witness: true)
- Obstruct: sheaf gluing: no global section over contexts [0, 1, 2] (local sections exist)
- Renorm: coarse-graining (forget x2) REFUSED: XOR12 and XOR23 are relevant (witness pairs recorded); XOR13 preserved exactly (defect bitwise zero). All three distinctions retained; the renormalized prompt must carry all variables.
- Next-question: policy = expected live branches (answer entropy is 1 bit for every binary question here and cannot discriminate; committing any single variable leaves the system inconsistent: the obstruction lives in the commitment structure, not the valuations). Selected `relax.which` (expected live branches 2.0). Table: commit.x1: 0.000, commit.x2: 0.000, commit.x3: 0.000, relax.which: 2.000, rederive.weights: 0.000
- Ask: `relax.which` -> `relax-c23`; answer raises live branches from 0 (dead-end) to 2 per outcome: the best question here INCREASES represented complexity by exposing the repair structure
- Update: constraint c2 relaxed; 2 live assignments; verified assignment [1, 0, 0]
- Update: x1 = 1; unique verified assignment [1, 0, 0]
- Renorm (post-resolution): the flow terminates at the point-mass assignment; step distances [0.0, 0.0] (all distinctions irrelevant at the fixed point)

## Exact verdicts

- [VERIFIED] SAT unsatisfiable: verified core clause indices [0, 1, 2, 3, 4, 5]
- [VERIFIED] F2 affine system inconsistent: equations [0, 1, 2] XOR to 0 = 1
- [VERIFIED] no global section over contexts [0, 1, 2] (local sections exist)
- [VERIFIED] bitwise-exact zero residual: renormalization defect for XOR13 under marginalizing x2
- [VERIFIED] SAT satisfied: assignment [1, 0, 0]
- [VERIFIED] SAT satisfied: assignment [1, 0, 0]
- [VERIFIED] bitwise-exact zero residual: renormalization flow terminates: point-mass fixed point of abstraction, residual exactly zero

## Unresolved obligations

- lift obligation: restore the x2 register to answer protected query XOR12 (witness states 0 vs 2)
- lift obligation: restore the x2 register to answer protected query XOR23 (witness states 0 vs 2)

## Retained alternatives

- alternative assignment [0, 1, 1] (branch kept unresolved; prior weight preserved)
- counterfactual branch: x1 = 0 would yield the mirrored assignment (kept as unresolved alternative)

## Receipts digest

`2be96253f5317429`
