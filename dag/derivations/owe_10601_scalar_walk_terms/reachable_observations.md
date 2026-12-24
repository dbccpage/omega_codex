# OWE-10601 · Which states can the walk prepare and tell apart?

**Target 5.** The silent second component disappears when the model is restricted to reachable states. On that sector the scalar and doubled models also identify exactly the same pairs of states under all allowed future site readings.

**Target 9.** The phase-flipped return state lies outside the orbit of the declared five-site point preparation at **every** elapsed time. This also holds for arbitrary sequences of the fixed walk and its exact inverse. The proposed intervention changes a conserved quantity from 1 to 1201/625. The original return and the flipped return have different next readings, but only the original return has a preparation in this experiment. [Lean proofs](../../../fm/lean/Math/WitnessedDifference/WalkReachableObservations.lean)

## 5 · Reachable states and observations

Start with a set `P` of scalar preparations and an alphabet of permitted operations `a`. A scalar state `f` assigns a Gaussian rational to each site. Its doubled preparation is `J(f)(i) = (f(i),0)`. Each doubled operation applies the corresponding scalar operation independently to each component. Each operation must fix the zero field. An observer can read the sum of the two squared component norms at a named site after any word, including the empty word. [Preparation, action and readout owner](../../../fm/lean/Math/WitnessedDifference/ScalarWalkIdentification.lean)

1. **Compute the sector.** Every word from `J(f)` ends at `J(g)`, where the scalar word starting at `f` ends at `g`. Conversely, the same word realizes `J(g)` from `J(f)`. Thus the doubled reachable sector equals the embedded scalar reachable sector for the actual `P`. If every scalar field is preparable, the doubled sector consists of precisely those fields whose second component is zero at every site. The empty word realizes each such state from its first component. These are `reachable_double_iff` and `all_preps_zero_sector`.
2. **Compare observations.** The first-component projection is inverse to `J` on that sector. For scalar states `f, g`, every future word and site produces the same reading for `f, g` exactly when every doubled word and site does so for `J(f), J(g)`. Consequently their partitions of reachable states by observable behavior correspond in both directions. This is `embedded_indistinguishable_iff`. Which scalar states are observationally equivalent still depends on the actual operations.
3. **Compute one such partition explicitly.** For words of shifts with unit phases, two states are indistinguishable exactly when their initial squared norms agree site by site. The empty word checks necessity. Each allowed update carries the old squared norm to the specified site, giving sufficiency by induction on the word. This pointwise statement also allows a nonbijective site map. With one site, the different preparable amplitudes `1` and `i` are therefore in the same class for every such control alphabet. These are `phase_shift_observations_iff` and `constant_phase_control`.

The zero-field and diagonal-operation terms matter. Swapping the two components would send the reachable preparation (1,0) to (0,1). That control lies outside this spectator comparison. Restricting preparations can also shrink the reachable sector inside the zero-second-component fields. For example, only zero is reachable from the single zero preparation under zero-preserving operations. [Lean statements](../../../fm/lean/Math/WitnessedDifference/WalkReachableObservations.lean)

## 9 · Why the proposed return flip cannot be prepared

Use the DER-14702 walk itself. Start at `deltaSpinor 5`, component zero at the origin of the period-five lattice. A forward step applies the same rational coin at each site and shifts its output components in opposite directions. The recorded two-step experiment supplies this preparation and repeated forward steps. The proof also tests an enlarged alphabet containing the owner's exact adjoint. The number of letters is arbitrary and each letter may be chosen separately. [Coin, shifts, adjoint and preparation](../../../fm/lean/Math/WitnessedDifference/ScalarWalkStepCohomology.lean) · [Five-site experiment](campaign.md)

Let (U,D) be the two Gaussian-rational component amplitudes summed over the five sites. Define `Z = |U|² + |D|²`. This is a mathematical test for reachability. The declared observer only reads site masses. Each shift permutes its five summands, and the coin distributes over addition. Thus one forward step acts on the two totals by the same coin.

`(U,D) ↦ ((3U+4D)/5, (−4U+3D)/5)`

The owner's coin-norm theorem preserves Z. Periodicity and its right-inverse theorem transfer the invariant to each backward step. Induction gives conservation for every word. These are `totals_walk`, `zero_mode_walk` and `coin_words_conserve`.

| State | Component totals (U,D) | Z | Site-1 mass after one further forward step |
| --- | --- | ---: | ---: |
| Declared preparation | (1,0) | 1 | 9/25 |
| Return after two forward steps | (−7/25,−24/25) | 1 | 10512/15625 |
| Flip the first return amplitude at the origin | (1,−24/25) | 1201/625 | 1296/15625 |

The flip negates the upper return amplitude −16/25 at site 0 and leaves every other amplitude fixed. All current site readings agree. One subsequent **forward** step distinguishes the pair exactly. No word of forward and backward steps prepares the flipped state from the declared point preparation, and no such word implements this flip even just on the reachable return. These are `flipped_same_current_readings`, `flipped_witness`, `flipped_unreachable`, `forward_probe`, `local_flip_not_generated` and `return_totals`. The displayed preparation of the original return costs two forward steps. A local flip has no finite implementation using the fixed walk and its inverse. [Exact Lean computations](../../../fm/lean/Math/WitnessedDifference/WalkReachableObservations.lean) · [Independent existing Rust comparison](../../../code/rust/checks/checks_g02/tests/test_scalar_walk_identification.rs)

OWE-10601 remains open. The site-dependent phase operation would suffice if licensed as an extra control. The provenance of that control remains open. The earlier construction selecting carriers, controls, preparations, metrics and readouts remains outstanding. [Upstream route audit](../integration/grade5_directed_search/campaign_evidence/source_routes.md)

## Replay

Source base `6b0eac9d41624dc0a56243e5530582d90eedd016`, Lean 4.33.0. All fourteen printed declarations report only `propext` and `Quot.sound`. Numerical identities are reduced by the kernel on the owner's rational arithmetic.

```sh
lake env lean fm/lean/Math/WitnessedDifference/WalkReachableObservations.lean
```
