# Sixteen grade-one derivations

The second Agent 4 batch closes sixteen rows. Twelve theorems are registered in one scoped Lean module. Four more rows match earlier registered proofs and have independent statements that check the numerical values or hypotheses cited by the intake. The table gives the owner, theorem names and receipt path for each row. [Registration table](results.tsv) · [New proofs](../../../../fm/lean/Derivations/Reasoning/FiniteRecoveryChecks.lean) · [Existing-proof matches](../../../../lean4/DerivationSources/Integration/GradeOneAgent4/Matches.lean)

| Targets | Checked result and source |
| --- | --- |
| OWE-4861, OWE-4865 | The May table gives 9 at index five and its formula gives 10. A different increment schedule agrees with the printed sequence through index four and then gives 8 where the printed sequence gives 9. Both computations start at 2. [May source and table](../source_reviews/2026-11-06-original-mss-tower-findings.md) · [Earlier schedule](../source_reviews/2026-11-06-tower-zeta-recovery.md) |
| OWE-4862, OWE-4863 | The identity on the rational line fixes every vector and has kernel zero. In the displayed existential/universal prefix, the five alternating quantifiers form five blocks with four switches. [Fixed-point claim](../source_reviews/2026-11-06-original-mss-tower-findings.md) · [Displayed prefix](../recovered_sources/2026-11-06-original-mss-tower/36_mss8_and_beyond.md) |
| OWE-4864 | The task is to distinguish all three pairs of three marks. Any valid tag takes three distinct values. Three tags suffice, one Boolean coordinate fails, and the codes 00, 01 and 10 suffice using two coordinates. [E10 recovery](../source_reviews/2026-11-06-sn-mss-recovery-target.md) |
| OWE-4910, OWE-4911 | For natural numbers, positive denominator q rules out p² = 2q² for every p. On a pair of opposite one-arrow graphs, symmetrized adjacency gives the same bit in both graphs. Reading directed adjacency certifies each directed step on any finite window. [Source proofs](../../../../fm/lean/Math/Tfqm/PregenesisWdpBridgeObligations.lean) |
| OWE-4951 | For weights 1, 2, 3, 4 and selected indices 0 and 2, retained mass is 2/5. The conditional shares are 1/4 and 3/4, sum to one, and every singleton conditions to one. The checker compares exact fractions by cross multiplication and requires positive denominators. [Source notebook](../../../../education/9_omega_engine_documentation/004_oepfp/curriculum/100_novices/system_integration/02_token_frontier.ipynb) |
| OWE-4959 | In the specified three-element model, every resolving subset of the pair equals the pair. A singleton resolves, and every resolving subset has cardinality at least one. [Source example, §6.1](../../../../education/9_omega_engine_documentation/004_oepfp/math/06_math_extension_descent_and_lift_contracts.md) |
| OWE-4982 | One solved task, zero failures and 99 refusals yield 100% among attempted tasks and 1% among assigned tasks. [Assigned-outcome rule](../legacy_2026-11-10/units/PFP-07.map.json) |
| OWE-6308, OWE-6320 | For a step commuting with the action, induction on the step count preserves any initially fixed symmetry. Simultaneous Boolean negation fixes none of the four ordered pairs. [Iteration claim](../legacy_2026-11-09/units/L57-research-23.map.json) · [Boolean pair claim](../legacy_2026-11-09/units/L57-textbook-00.map.json) |
| OWE-6015, OWE-6023 | The two triangle diagnostics both start at 1 and translate to 2 and 0. The other two cochains both have squared aggregate 2 and have signed coboundaries 0 and 2. [Registered readouts](../../../../lean4/Reasoning/FiniteReadoutLaws.lean) |
| OWE-6311 | In the three-valued algebra, half joined with its negation is half. This supplies an explicit value below one for excluded middle. [Registered truth tables](../../../../fm/lean/Math/Reasoning/ThreeValuedSemantics.lean) |
| OWE-6337 | Every internal trace fixes the four graph stores. On a live well-formed state with a present parent, a supplied attachment adds one entry to each store. [Registered passage results](../../../../fm/lean/Derivations/Reasoning/PresentationObligations.lean) |

## Verification

Run these commands from the repository root with the pinned Lean and Rust toolchains.

```sh
cargo run --offline --manifest-path code/rust/Cargo.toml -p checks_g02 --bin check_primitive_difference -- --module Reasoning.FiniteRecoveryChecks --verify-receipt dag/derivations/integration/grade_one_agent_4/FiniteRecoveryChecks.json
lake build Reasoning.FiniteReadoutLaws Reasoning.ThreeValuedSemantics Reasoning.PresentationObligations
lake env lean fm/lean/ProofChecks/DerivationSources/Integration/GradeOneAgent4/Matches.lean
```

The twelve new theorem declarations use only the kernel dependencies listed per name in the receipt. Among the four matches, translation uses `propext`, the two direct numerical and truth-table matches use no axioms, and the graph result uses `propext` and `Quot.sound`. [Source-bound receipt and dependency census](FiniteRecoveryChecks.json)
