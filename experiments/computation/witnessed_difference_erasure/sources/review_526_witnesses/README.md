# Review companion for Omega Codex PR 526

Reviewed commit `759656e04e1d39041c62c7a1b85d7e614434380c`.

Run `python check_526.py` from the extracted folder for the standalone finite witnesses. From the Omega Codex repository root at the reviewed commit, build `lake build Computation.LocalReplacementObstructions` and run `lake env lean /path/to/Review526.lean` with the repository's Lean 4.33.0 toolchain.

## Counting and arity

Take three distinct boundary ports and an empty outside context. The two printed equations in paper §§1.3 and 3.2 predict 40 and 8. The observed counts are 10 for punctured Fano and 2 for double-punctured AG(2,3). The actual Lean statements filter the three ambient bits by equality. Identifying names while continuing to count three independent bits introduces a factor of four.

The Python check uses three disjoint copies of the ten-report patch, one per boundary coordinate. Each copy has one completion per pole. Ports 1, 2, 3 and 6 agree with port 0. Ports 4, 5, 7 and 8 disagree. For each forbidden antipodal pair, choose its representative starting with 0 and add one NAE row through the corresponding signed copy of each coordinate. That row excludes exactly the representative and its complement. Different added rows use fresh ports, so they preserve strict linearity. Exact enumeration checks all sixteen masks. Construction size is 27 vertices and 30 to 34 triples.

## The defect needed to change a readout

Join ten-report patches at equal-value ports. Take two distinct exposed equal-value ports as the observed boundary. Every satisfying boundary assignment has one completion. Hold a comparison occurrence fixed if the two endpoint readings are to be named entirely by agreement or disagreement. For each sequence of full readings changing one occurrence per step, count the violated NAE reports at each reading. Minimize the largest count over all sequences between the satisfying reading and its complement on the assembly.

* Chain of t copies. Identify port 1 of each copy with port 0 of the next. Flip the first entry and sweep the copies in the order recorded in `chain_route`. The last flip of a block is already the first flip of the next. All other blocks satisfy their reports, and the active block has at most two violations. This proves a peak at most 2 for every positive t.
* Star of t copies. Identify port 0 across all copies. Every path reversing the satisfying reading must flip that hub. In every incident block the two readings immediately before and after that step have at least two violations between them. Summing over the disjoint report sets gives at least 2t. One of those two readings therefore has at least t violations. The bound holds even for paths that revisit states.

Both assemblies have 8t + 1 ports, 10t reports, and the same exact two-port equality table. The Lean companion checks the local routes in both directions, every possible hub context, the sum and maximum bounds for lists of arbitrary length, and the empty-context count regressions. The all-length chain gluing argument above is mathematical prose. The Python file additionally checks assembled chains through 25 copies at the listed sizes.

The next conjecture concerns the same gap with a uniform bound on the number of reports containing each occurrence. A candidate construction uses a bounded-degree expander as the graph of blocks, assigning a distinct equal-value port to each incident edge. Two adjacent satisfied blocks must agree. A proof would have to show that every one-occurrence path reverses through a linear-sized set of violated blocks. Its cost measure is simultaneous violated reports.
