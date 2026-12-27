# Floor pieces and the L1/L2 joints: receipt table (2026-11-17)

An outside audit listed five pieces missing between `<>` / `Unpointed` and a located, many-object
description, and four joints where L1 and L2 meet. Every file, theorem and node it named was
checked against main `18386537`; all exist under the names given. For each item the table says
whether it is settled by a checked negative (the receipt cannot be dropped), newly derived here,
or owned by another line of work.

A checked negative counts as landed: it says what the result is booked against and that no
cheaper booking exists inside Lean core.

## The five floor pieces

| Item | Nodes | Verdict | Checked where |
|---|---|---|---|
| 1. One undivided mark to two ends | OWE-05, OWE-203, DER-401 | Settled negative. Over a one-point carrier every construction stays one-point, and carrying an irreflexive pair is the same as an injective `Bool → X`. Two-ness is a receipt of the host (OWE-01). | `TwonessSupply.lean`: `floor_supply_iff_bool_embeds`, `interp_atMostOne`; `BridgeObligationReductions.lean`: `indexed_unit_relation_and_profile_irrefl_obstruction` |
| 2. Choosing an end; located readouts | OWE-202, DER-800, DER-802, DER-400 | Settled. Equivariant maps between `Unpointed` orbits come in swapped pairs; uniform extraction of an ordered pair is equivalent to `BinarySelection` (OWE-202 discharged); the local pointed bill is equivalent to `Nonempty (DecidableEq H)`. The metatheoretic separation of `BinarySelection` from `UniqueChoice` stays with OWE-200. | `UnnamedStructure.lean`: `raw_maps_not_unique`; `Rebuild.lean`: `oriented_local_iff_decidable_eq`; DER-800 `extraction_iff_binary_selection` |
| 3. A third place | OWE-04, DER-333 | Settled independence. The floor bill neither forces nor excludes a third point or a second pair. Going past two is the choice OWE-04 names (multiplicity, indexed family, or steps). | `Rebuild.lean`: `bill_leaves_open_from_pair` |
| 4. A next step and retained memory | OWE-03, OWE-07, OWE-250, DER-86 | Settled negative for the floor alone. A fixed point repeats its observation, a two-state carrier repeats by step two, and passive scheduling stays at the start; the four-event minimum to reach two-ness is checked once a step function is supplied. That a next step occurs is a receipt (OWE-07), as are the store (OWE-03) and the host indexing (OWE-250). | `TwoNessFloor.lean`: `twoness_needs_four`, `twoness_floor_attained`; DER-56 `internal_fixed_point_cannot_acquire_witness`, `two_state_autonomous_orbit_exhausted_by_step_two`, `self_triggering_guard_invocation_vs_passive_idle_obstruction` |
| 5a. Shift count to `Phi_1` | OWE-37 | **Derived here (DER-11300).** At each shift `g`, for every table, the shift sum is the loop sum plus the `K_n` objective at `g` for `e(x, y)` plus the `K_n` objective at `g` for `-e(y, x)`; this does not pass to least values (`swapState_least_gap`). On antisymmetric tables the shift sum at each `g` is exactly twice the `K_n` objective at `g`, hence the least shift sum is `2 · Phi_1` on `K_n`, with the same minimisers, which discharges OWE-37 for that class; for other tables the relation between least values stays open (OWE-9301); the loop and two-way parts bound it from below and no shift moves them; and it differs from `Phi_1` on the path `0 − 1 − 2` already on three terms. | `ShiftSumPhiOne.lean` |
| 5b. Weight ratios across orbits | OWE-09 | Settled negative. Symmetry fixes weights inside an orbit; a symmetry that does not join two orbits keeps every positive ratio and the L1 repair minimiser flips with it. Two independent cycle costs fix the ratio; that calibration is the receipt. | `BridgeObligationReductions.lean` (DER-56): `non_transitive_orbit_ratio_flips_l1_repair_minimizer`, `two_orbit_cycle_calibration_uniquely_fixes_weights`; orbit constancy in `LocalGlobalObstruction.lean` (DER-14, DER-27) |
| 5c. Identity with automorphisms kept | OWE-350 | Settled negative inside Lean: a Lean equality has at most one proof, so the untruncated form holds only at rigid presentations. A positive form needs a univalent host (Cubical Agda track, not in this repository's homes). | DER-701: `xorObs_aut_not_from_host_eq` |

## The four joints

| Joint | Verdict |
|---|---|
| A. L2 projection equals L1 repair iff cactus (G1, G2) | Owned by the foundations thread (OWE-3464, draft PR #274). Not touched here. |
| B. QM: `CapacityConservation`, `Reciprocity`, the `sqrt 2` embedding | Settled negatives on main. Bare counting violates the capacity law (`countCapacity_violates_law`), probe independence is not symmetric (DER-78), and both Galois readouts of `Z[sqrt 2]` normalise and conserve while reversing order (`conjugate_state_divergence`, `conjugate_readout_reverses_order`). OWE-14, OWE-15 and OWE-16 are the receipts. Multi-outcome Born, CPTP and continuum completions stay IMAGINED (IMG-03, IMG-04). |
| C. Tally ladder `c_N` toward `1/sqrt 2` | Owned by the c-cap thread (DER-11100 and its higher rungs). Not touched here. |
| D. GR (reading, no theorem): deficit as a map, not a cochain | **Derived here (DER-11301).** Loops around a corner are taken counterclockwise seen from outside. A frame carried around a cube corner comes back turned by `qx`, one quarter turn about the face normal in the positive sense, matching the deficit of one quarter turn (the match, sign included, is a reading); the loops around all four corners of one face give the same turn `qx`, at every corner the loop gives the positive quarter turn about its starting normal, and the same corner traversed clockwise gives the inverse turn `qx³`; crossing a fold out and back gives the identity; the fold rule sends every fold crossing to one of the six quarter turns; products of the six quarter turns that fix the normal `e_x` of the face `x = 1` are powers of `qx` and commute; two hinges along different lines do not commute, and the product of their turns turns about a third axis. With the vertex counts supplied, the quarter-turn deficits sum to `4 chi`. Dynamical lengths (IMG-08, OWE-46) stay open. |

## Nodes added

* [DER-11300](der_11300_shift_sum_phi_one.md): least shift sum and `Phi_1`, discharging OWE-37 for antisymmetric tables; the least-value relation for other tables stays open as OWE-9301.
* [DER-11301](der_11301_corner_holonomy.md): curvature as a frame that comes back turned.

[Review after merge and what is kept](review_2026-11-17.md): three attack and fix rounds, and the receipt behind each kept claim.

Block reserved for this work: DER-11300..11399, OWE-9300..9399.
