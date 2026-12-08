# MUB leaf justification beyond the recorded verdict

AuthorityEffect: None.

- Status: **open**
- Derived: no
- Review: `experiments/0_u0_u1_genesis_results/0_jeremys_insanity/genesis_original/07_review_mub_and_frozen.md`

On seed 2312 the recorded binary verdict factors through address bit 3. Leaves `0010` and `0011` share that bit and carry disjoint classified keys. Halving the radius keeps the address and drops containment.

Task: justify one named classified pattern on its cell and branch. Comparison class: the four-bit verdict on this seed, against a check that uses the enclosure, the branch inequality, and the pattern key. Cost measure: those missing certificates. The verdict bit does not supply them. This target does not state a count of mutually unbiased bases.

- **Boundary & Open Status Note:** Kept **OPEN** (`Status: **open**`, `Derived: no`). Distinct from [DER-94](../03_finite_obstruction/der_94_eschaton_shared_table.md) finite parity tables and distinct from M1's conditional `OWE-05` bridge under [OWE-05 license](../owe_05_occurrence_license/README.md) (`dag/derivations/owe_05_occurrence_license/pregenesis_bridge.md`).

countermodel: On seed 2312, leaves `0010` and `0011` share address bit 3 and binary verdict while carrying disjoint classified keys, and halving radius keeps the address while dropping containment.

obstructs: A single coarse 4-bit address verdict cannot certify a named classified pattern on a cell without enclosure, branch-inequality, and pattern-key certificates (`mub_leaf_justification` stays OPEN).
