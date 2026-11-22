# BOOKED-PHASE ROUND 2: comparisons (2026-11-16)

Lean file `lean/Compare.lean`, core Lean 4.33.0. Axioms ⊆ {propext, Quot.sound} for all 14 checked
declarations (`report/lean_output_compare.txt`). Finite checks are in `python/width_check.py`
(`report/width_check.json`).

Scope: "k" means the size of a booked **coordinate prefix** accepted by the syntactic check
`bookedAQ`. Python's min_k minimises over coordinate permutations. Affine changes of variables are
not included in any minimum here. No novelty is claimed.

| Compared with | Task / class / cost measure | Relation | Kind |
|---|---|---|---|
| Cubic monomial hitting set | Validity of a booked prefix; Clifford+CCZ phases (deg ≤ 1 any coefficient, deg 2 even, deg 3 ≡ 2 mod 4); measure k | `ccz_class_iff`: bookedAQ k P ↔ every cubic term has an index < k. Outside the class: hitting is not sufficient (`quartic_hit_not_enough`: hit, still invalid; `cs_needs_booking`: no cubic term, k = 1 needed) and not necessary for syntactic cubics with coefficient ≡ 0 mod 4 (`zero_cubic_needs_no_hit`, Astra's witness) | THEOREM + counterexamples |
| Stabilizer rank (as an AQ-sum count for one amplitude) | Write amp P exactly as a sum of AQ sums; measure = number of summands | Upper bound 2^k (`branch_decomposition`, `bookedAQ_sound`). Not tight: `twoCCZ` needs k = 2 (4 branches), yet amp = 36 = 32 + 4 is two AQ sums (`twoCCZ_two_AQ`) | THEOREM (bound) + counterexample (tightness) |
| Tensor-network width (treewidth of the primal graph) | Exact amplitude; measure treewidth vs k | Incomparable as families. K_n of CZs: k = 0 for every n (`czGraph_isAQ`) with treewidth n−1 (standard graph fact; checked at n = 6). t disjoint CCZs: treewidth 2, and k = t over coordinate permutations (`ccz_class_iff` plus the elementary fact that t disjoint triples need t hits; checked at t = 2) | Lean theorem + standard facts + finite checks |
| Phase-graph rank-width | Graph-state (CZ-only) phases | k = 0 for every CZ graph (`czGraph_isAQ`), so k does not see rank-width at all. Unbounded rank-width of 2D cluster graphs is IMPORTED (Van den Nest-Dür-Vidal-Briegel 2006), not checked | THEOREM + imported |
| Holant-style tractable families | Boolean phase sums with affine support | k = 0 presentations are AQ on affine support, which corresponds to the Cai-Lu-Xia affine class 𝒜 only up to a scalar convention (𝒜 allows arbitrary global scalars; IMPORTED, not formalised). The certificate is support-blind: `cczEq_support_blind` has k = 1 syntactically, while on its support it has the same amplitude as an AQ phase (`amp` equality is proved; pointwise equality on the support is not stated). No dichotomy or hardness statement is made | Counterexample (support-blindness) + imported |

## Notes
* `ccz_class_iff` is the expected "booking = cubic hitting set" statement for Clifford+CCZ. Both
  Round-0 referees already flagged it as known.
* The stabilizer-rank row compares an amplitude-level count, not the stabilizer rank of a state.
  The state-level relation is not stated.
* The treewidth claims for n = 6 are finite and computed by brute force over elimination orders.
  "Unbounded" families are stated only at the sizes checked.

## Referee
One Astra (gpt-6-astra) pass on this table (`referees/astra_r2_report.md`). Its corrections are applied:
* the hitting-set row now notes the reverse witness, added as a Lean fixture;
* the treewidth row separates the Lean theorem, standard graph facts and the finite checks;
* the Holant row adds the scalar convention;
* the support-blind row states that only amplitude equality is proved.
It found rows 2 and 4 correct as scoped. Fable was not run this round.
