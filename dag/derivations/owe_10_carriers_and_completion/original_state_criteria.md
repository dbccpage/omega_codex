# OWE-10 · Finding a state in the original carrier

## Rank 1 · A constructive finite search

For a fixed thread t, supply a finite list covering its actual depth-N fibre and evidence that every finite prefix of t occurs. The additional input is a comparison on each listed state. It gives either agreement at every coordinate or a specific index j where its readout differs. The parties providing the readout must authorize that comparison. A routine that tests the next finite coordinate supplies only one direction of it. [Earlier classical proof and integer escape](../../../fm/lean/Math/FiniteToContinuum/SourceRealizationBoundary.lean) · [New kernel proof](../../../fm/lean/Math/FiniteToContinuum/OriginalStateCriteria.lean)

`listedSurvivor` returns an element of X carrying proofs of list membership and equality of its readout to t. It scans at most the length of the list, counting one supplied comparison per visited entry. The cost of obtaining a comparison is extra. If all entries report a mismatch, their maximum reported depth together with N contradicts finite realizability. In the two-candidate replay the first state differs at depth 1 and the result reduces to the second state by `rfl`. On the integer readout, every finite prefix fibre escapes every proposed finite list, including the fibres of the inverse-of-three thread.

## Rank 6 · The identity query on X

PC-1 extends a protected query to the completion of its presentation image when the answer space is complete and nearby presentations control nearby answers. Taking the query to be the identity sets the answer space to the original X. The archived Mathlib theorem takes `CompleteSpace Y` explicitly. The mainline Lean-core `imageQuery_agrees` covers the realized image with a supplied selector and integer-valued distances. The new module proves the sequential identity-query argument directly in the pinned Lean-core build. [PC-1 owner](https://github.com/dbccpage/omega_codex/blob/6b0eac9d41624dc0a56243e5530582d90eedd016/atlas/archive/070_witnessed_difference_programme/docs/01_substantiated/cs_q_presentation_completion.md#L17-L41) · [Archived extension theorem](https://github.com/dbccpage/omega_codex/blob/6b0eac9d41624dc0a56243e5530582d90eedd016/atlas/archive/070_witnessed_difference_programme/lean4/WitnessedDifference/PresentationCompletion.lean#L99-L124) · [Mainline owner](../../../fm/lean/Math/WitnessedDifference/PresentationCompletion.lean)

| Term on X | Where it enters | What the cited sources supply |
| --- | --- | --- |
| Uniformly shrinking occupied prefix fibres | For each state tolerance k, a single depth n makes every two states with the same depth-n reading close. A stream tending to t in readings is then Cauchy in the state metric. | The inherited prefix distance gives such a bound on a separating presentation. A state decoder with uniform error tending to zero is another sufficient input. [Shrinking-fibre criterion and decoder](https://github.com/dbccpage/omega_codex/blob/6b0eac9d41624dc0a56243e5530582d90eedd016/experiments/finite_to_continuum/paper.md#L158-L169) |
| Completeness in the original state metric | Obtain a limit x **in X** for that stream. | The archived compactness theorem applies to the full dyadic inverse limit. Completeness of an independently supplied X still needs a source. [Compactness on its named carrier](https://github.com/dbccpage/omega_codex/blob/6b0eac9d41624dc0a56243e5530582d90eedd016/atlas/archive/070_witnessed_difference_programme/docs/01_substantiated/dyadic_refinement_and_duality.md#L82-L91) |
| Continuity of each finite reading at each state | In a sufficiently small ball about x, the j-th reading is constant. A late enough member of the stream reads tⱼ and belongs to that ball, so x reads tⱼ. | A coordinate map on the prefix tower has clopen fibres. On another state metric the parties must verify continuity of their own readout. [Application to original-state recovery](https://github.com/dbccpage/omega_codex/blob/6b0eac9d41624dc0a56243e5530582d90eedd016/experiments/finite_to_continuum/paper.md#L122-L144) |

`identity_query_stream` proves existence for a supplied approximating stream. `identity_query_metric` takes the actual distance and a countable sequence of radii as parameters. Open balls of radius 2⁻ᵏ suffice for a real metric. Metric separation then gives uniqueness of the original state. The module proves the result for countable ball tests, so callers can use the ordinary real-valued metric without importing Mathlib into this target. `identity_query_prefixes` starts with prefix existence in Prop and uses classical choice to assemble a stream for this thread. Global surjectivity would additionally require finite realizability for every thread.

| Same integer states and residue readings | Verified outcome |
| --- | --- |
| Prefix metric, with balls given by agreement modulo 2ᵏ | Readings are continuous and fibres shrink. The representatives of the inverse of three are Cauchy. An integer limit m would force 3m = 1, so completeness fails. |
| Discrete metric | Cauchy streams are eventually constant and the readings are continuous. At each depth n the states 0 and 2ⁿ give the same reading at distance one, so shrinking fails. |

**OWE-10 remains open.** Its finite-stage congruences leave the actual source metric, its completeness and an operational comparison or reconstruction rule unspecified. Neither branch establishes the permitted growth of the carrier or the selection of the tower. [OWE-10 source and terms](../08_finite_to_continuum/owe_10_n23_n26_profile_preorder_and_continuum_admission.md) · [Integer controls](../../../fm/lean/Math/FiniteToContinuum/OriginalStateCriteria.lean)

## Replay

With the pinned Lean 4.33.0 and its cached imports, the following command passed. It checked the two-candidate reduction and all seven reported declarations.

```sh
lake env lean ../../../fm/lean/Math/FiniteToContinuum/OriginalStateCriteria.lean
```

`cauchy_from_readings` has no axiom dependencies. `listedSurvivor`, `identity_query_stream`, `identity_query_metric` and both integer controls use `propext` and `Quot.sound`. Only `identity_query_prefixes` also uses `Classical.choice`. [Declarations and axiom reports](../../../fm/lean/Math/FiniteToContinuum/OriginalStateCriteria.lean)
