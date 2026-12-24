# OWE-6131 on total column typing

The source accepts the two-atom join even after all its column types are removed. [DER-26131](../README.md#owe-6131) records that counterexample. DER-36131 registers the corrected contract. A variable or constant binding on column `c` now requires a supplied type `t` with `typed(c,t)`. Unreferenced columns carry no new requirement.

The [corrected compiler](spec.py) appends two relational existence checks to the pinned PFP compiler. All original clauses run through the same engine. After translation succeeds, its evaluator recomputes the set-semantics join, checks the answer tuples and refuses duplicate answers. The [historical verdicts](../legacy-fixtures.json) record the original checker.

The [Lean proof](../../../../../fm/lean/Derivations/GradeTwo/TypedQuery.lean) checks the finite typing relations. Take any occurrence of a bound variable. Totality gives a type at that column. Compatibility transports it to every occurrence of that variable, and column functionality identifies every competing type with it. For a constant, totality supplies the type to which the original membership check applies. Four declarations were checked with Lean 4.33.0. Each uses `propext` and `Quot.sound`. [Receipt](receipt.json)

The source fixture has edges (a,b) and (b,c) and asks for x such that edge(x,y) and edge(y,c). Its only answer is a. The [replay](replay.py) exercises all six source fixtures and checks both verifiers on the following controls.

| Query input | Historical verifier | Corrected verifier |
| --- | --- | --- |
| Typed join | Accepts a | Accepts a |
| Same join with both type tuples removed | Accepts a | Refuses both binding checks before evaluating answers |
| Column used only for constants has no type | Accepts a | Refuses the constant binding |
| Column used only for variables has no type | Accepts a | Refuses the variable binding |
| Typed join claiming b | Refuses the answer | Refuses the answer |
| Independent variables bound to differently typed columns | Accepts a | Accepts a |
| Shared variable spanning columns of conflicting types | Refuses type compatibility | Refuses type compatibility |
| Two types on each bound column | Refuses column functionality | Refuses column functionality |

The two single-column controls use the same rows and answer, with the first occurrence of y replaced by b. The split-binding positive control checks that change on its own. The last three controls introduce a second type containing all three values, so the compatibility and functionality refusals can be distinguished from failed membership. [Pinned source fixture](https://github.com/dbccpage/proposal_fidelity_protocol_pfp/blob/8050c66900899771766f33e8f5fdd200b7dd9120/pfp/infrastructure/tower_evidence/level_engine/v1/payload/typed_queries/instance.json)

From the repository root, pass local checkouts of [PFP at 8050c669](https://github.com/dbccpage/proposal_fidelity_protocol_pfp/tree/8050c66900899771766f33e8f5fdd200b7dd9120) and [19L57G1 at b368f28c](https://github.com/dbccpage/19L57G1/tree/b368f28c39ec85798ddc5c1bb2dfe3106770bc72) to the replay. The latter is the vendor pinned by PFP.

```text
python -B dag/derivations/integration/grade2_agent2/typed_query/replay.py PATH_TO_PFP PATH_TO_19L57G1
cargo run --offline --locked --manifest-path code/rust/Cargo.toml -p checks_g02 --bin check_primitive_difference -- --module GradeTwo.TypedQuery --verify-receipt
```
