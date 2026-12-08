# Carrying-map converse on the frozen second seed

AuthorityEffect: None.

- Status: **open**
- Derived: no
- Review: `experiments/0_u0_u1_genesis_results/0_jeremys_insanity/genesis_original/07_review_mub_and_frozen.md`

The witnessed direction on the arb edge `(0,1)` is reuseable as a frozen headline. The only-if carrying map, the general merge, and the unrestated helper lemmas are not.

Task: return the directed edge `(0,1)` to its start by renaming, and, separately, produce a carrying map from every pin-permitted reach. Comparison class: 0, 1, and 2 applications of `swap01` on that edge, against reaches that include a general merge. Cost measure: number of renames on the witnessed edge. Lower bound on that edge: one rename does not return, so at least two renames are required to return. That bound does not discharge the converse. The second seed remains partial, and the freeze stays recorded.

- **Boundary & Open Status Note:** Kept **OPEN** (`Status: **open**`, `Derived: no`). Connects to [DER-87](../01_pregenesis/der_87_identification_obstruction.md) (merge obstruction) and [DER-102](../01_pregenesis/der_102_pointed_initiality.md) pointed arrows, and stays distinct from M1's conditional `OWE-05` bridge under [OWE-05 license](../owe_05_occurrence_license/README.md) (`dag/derivations/owe_05_occurrence_license/pregenesis_bridge.md`).

countermodel: While returning directed edge `(0, 1)` under `swap01` takes at least 2 renames, general merges collapse edge distinctions irreversibly (`merge_makes_loop` in `DER-87`/`DER-333`), failing to support an arbitrary carrying converse.

obstructs: Forward rename step bounds on an isolated edge `(0, 1)` cannot establish a general converse carrying map over merge-admitting reaches (`carrying_converse` stays OPEN).
