# Equivariant rules on bounded glyph inscriptions

Agent 2 worksheet rows OWE-3698 (Grade 2), OWE-3699 (Grade 3) and OWE-3700 (Grade 2) share one action. An inscription is a word between brackets over `a`, `b` and the divider `|`. Empty regions count. Relabelling exchanges the two letters. Reflection reverses the whole word, including the order of its regions. The two operations commute and are involutions. There are four named renamings including the identity and their composite. [Pinned definitions](https://github.com/dbccpage/19L57G1/blob/217130a61a1c591d42f746f7508ffa27b6f7b03b/research/symmetry_floor/carrier.py) · [Original claims and algorithms](https://github.com/dbccpage/19L57G1/blob/217130a61a1c591d42f746f7508ffa27b6f7b03b/research/symmetry_floor/floor.py)

| Target | Terms and checked result |
| --- | --- |
| OWE-3698 | There exists an equivariant endofunction sending a specified source to a specified target exactly when every renaming fixing the source fixes the target. On all 30,625 ordered pairs of the 175 inscriptions with at most two dividers and three letters, the constructive and containment tests agreed. Exactly 25,245 pairs admit a rule. |
| OWE-3699 | With at most one divider and one letter, there are eight inscriptions. Direct commutation tests on all 16,777,216 endofunctions admit exactly 128. Independently, multiplying the number of allowed target choices for one representative of each orbit gives 128. |
| OWE-3700 | At a source fixed by every renaming, compare all invariant sets of offered successors on the 175-inscription carrier. Cost is the number of distinct successors. The least cost to move at least one member under a specified nonidentity renaming is two for each of the three. To move some member under each of the three costs four. Different members may witness different moves. |

For OWE-3698, Lean constructs the rule on any carrier with decidable equality and the supplied four-renaming action. On the source orbit it sends each renamed source to the same renaming of the target. Containment makes this assignment independent of the choice of renaming. Outside that orbit it uses the identity. In the other direction any equivariant rule takes each fixed input to a fixed output. The necessity theorem has no axiom dependencies. The equivalence uses `propext` and `Quot.sound`. [Lean proof](../../../../lean4/Reasoning/GlyphRenamingExtension.lean) · [Declaration-by-declaration receipt](GlyphRenamingExtension.json)

For example, `<a>` and `<b>` have the same stabilizer. Relabelling carries the first to the second, while the identity fixes both. In the opposite direction, asking an equivariant rule to carry `<>` to `<a>` fails because relabelling fixes the source and moves the target.

The Rust checker builds the two bounded carriers from the glyph grammar. For the small carrier it encodes a function by eight base-eight digits and compares both orders of composition for each nonidentity renaming. For the large carrier it installs the four prescribed orbit images and tests the resulting total function. For offer prices it examines all orbit-union possibilities by retaining the least cardinality at each of eight masks of broken renamings. Adding an orbit unions its mask and adds its cardinality. Keeping or omitting each orbit exhausts the invariant sets. The price and map count concern only the stated finite carriers. [Rust reconstruction](../../../../code/rust/src/checks/checks_g05/src/bin/check_glyph_renamings.rs)

The Python routines from the pinned source independently returned 25,245 constructible pairs, zero disagreements, 128 maps under both counts, individual prices 2 and joint price 4. [Source test cases](https://github.com/dbccpage/19L57G1/blob/217130a61a1c591d42f746f7508ffa27b6f7b03b/research/symmetry_floor/test_symmetry_floor.py#L74)

Review uncovered a reporting error that could pass the pairwise test. Altering the counter to increment for every pair printed 30,625 successes and exited successfully. The checker now asserts the independently replayed 25,245 successes. It rejected that mutation, reversed containment, omission of reflection, and substituting “any” for “every” in the joint price. Lean also rejected an extension that returned the target on unrelated orbits.

Run from the Omega root with its pinned toolchain.

```sh
cargo run --locked --offline --manifest-path code/rust/Cargo.toml -p checks_g05 --bin check_glyph_renamings
cargo run --locked --offline --manifest-path code/rust/Cargo.toml -p checks_g02 --bin check_primitive_difference -- --module Reasoning.GlyphRenamingExtension --verify-receipt
```

After reconciling the three obligation rows, DER-33698, its five edges and its module inventory with the target DAG, rebuild the two correspondence reports first. The test-gap generator reads the correspondence audit. Both commands write a JSON file and a Markdown file under `dag/`.

```sh
cargo run --locked --offline --manifest-path code/rust/Cargo.toml -p checks_g04 --bin generate_tripartite_correspondence_audit
cargo run --locked --offline --manifest-path code/rust/Cargo.toml -p checks_g05 --bin generate_test_gap_catalog
```
