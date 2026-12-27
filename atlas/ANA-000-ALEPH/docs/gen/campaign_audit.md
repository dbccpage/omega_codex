# What could two parties recover from the same report?

Start with the four marks **1, i, −1, −i** on a circle. One partner walks a quarter turn at a time. The other sees the square of the mark and knows which circle is being used. Before uncovering the last row, predict whether that partner can reconstruct every reading.

| Turns | 0 | 1 | 2 | 3 | 4 |
| --- | ---: | ---: | ---: | ---: | ---: |
| Mark z | 1 | i | −1 | −i | 1 |
| Visible square z² | 1 | −1 | 1 | −1 | 1 |
| Reading \|1+z\|² | 4 | 2 | 0 | 2 | 4 |

At turns 0 and 2 the partner receives exactly the same report. Any decoder must give the same answer both times. The required answers are 4 and 0. Now hand over one extra bit identifying the sheet. The decoder returns 2 for visible square −1. For visible square 1 it returns 4 on the first sheet and 0 on the second. Lean proves this decoder works for every state in the supplied two-star model, including the flat star where traversal leaves the state in place. The minimum is **one bit** for this readout, with the star and projected vector already given, among extra tags consisting of a fixed number of Boolean coordinates. Proof and decoder (`../../../../lean4/WitnessedDifference/JointLorentzianCausalSpinor.lean`, historical path, not in current tree) · [Compiler record](../../../../dag/derivations/08_spine/evidence/lean_receipts/wdp_joint_lorentzian_causal_spinor_verification.json)

The compiler lists no axioms for the four-traversal identity or the general collision argument. It lists `propext` and `Quot.sound` for the concrete readouts, the collision and both Boolean-width bounds. The [receipt](../../../../dag/derivations/08_spine/evidence/lean_receipts/wdp_joint_lorentzian_causal_spinor_verification.json) gives the list for each declaration.

Try the same question with two words, `a` and `ab`. Suppose `a` is an old letter and `b` is new. Erasing new letters sends both words to `a`. Asking instead “can I recover the entire word in the old alphabet?” succeeds on `a` and refuses `ab`. The archived proof characterizes refusal exactly as being outside the embedding's image. This is a source reading with a runnable example. The ledger records its historical revision separately from the compiled spin proof. Archived WordRecovery (`../../../../atlas/papers/000_genesis/lean4/GenesisAtlas/Ch01_GroundAndDiff.lean`, historical path, not in current tree)

## The little DAG

Arrows below express what you can infer **given the terms written on the arrow**. The branches begin at different mathematical inputs. They express no physical chronology.

```mermaid
flowchart TD
    R["A supplied related pair"] -->|"The relation forbids self-loops"| D["Its ends differ"]
    Q["A report map and a requested reading"] -->|"Reading agrees throughout each report class"| F["Reading factors on the report image"]
    Q -->|"Equal reports, different readings"| O["Every decoder from that report fails"]
    O -->|"In the spin model, retain the sheet bit"| S["A decoder for the enriched report"]
    C["Null cone on the rational plane"] -->|"Dilation by two"| I["Same cone, squared interval multiplied by four"]
    P["Compatible residues in the dyadic tower"] -->|"Inverse of three at every level"| G["Every finite prefix has an integer representative"]
    P -->|"Require one integer to represent the entire inverse-of-three thread"| H["No such integer exists"]
```

The first branch tells you what it takes to call two ends distinct. The middle branches let two parties test which differences their reports retain. For a physical account of “I witness you, and you witness me,” the next missing connection is a model of reciprocal registration, with a record each party can recover. For the crossover question one also needs a map from physical histories to those reports and a specified metric observable. A collision in that map would settle a recoverability claim. The sources leave the existence of an unwitnessed world open. Primitive witness (`primitives__omega_codex_eschaton__primitive_witness.md`, historical path, not in current tree) · Quotient lesson (`primitives__omega_codex_eschaton__genesis_reconstruction.md`, historical path, not in current tree) · Crossover questions (`primitives__omega_codex_eschaton__crossover_questions.md`, historical path, not in current tree)

## Which sources were checked?

| Population | What the audit can reproduce |
| --- | --- |
| 19L57G1 sealed Lean | 77 files at `f7bc4af9`. Of 75 under `Derivation/`, 70 have named declaration-family rows. Five more have explicit parked-probe readings. The other two files are the umbrellas. |
| 19L57G1 research | All 483 Lean paths have a pinned source anchor across 102 projects. Another 25 directories contain support files only. Six files sit at the research root. The complete research tree contains 2,915 tracked files. |
| Requested Omega sources | At `bf95a156` the source index lists 558 WitnessedDifference, 42 ProjectionObstruction and three named Computation files. At campaign pin `369cd568` their original 603 blobs still match. The additional file is the spin model taught above. Together with the Genesis sources this gives **1,164 distinct repository/path pairs** across the two pinned corpora. |
| Other campaign material | The coverage ledger inventories the named archive, DAG, education and maintained subtrees. Its declaration rows specify which results received a closer reading. A file census alone cannot establish every theorem or interpret every declaration. |

The [original file index](cosmology_source_index.tsv) stays at its own revision. Run the ledger checker (`primitives__omega_codex_eschaton__audit_coverage.py`, historical path, not in current tree) using the command in the packet guide (`primitives__omega_codex_eschaton__README.md`, historical path, not in current tree) to compare both source populations and the exact additional blob. The coverage ledger (`primitives__omega_codex_eschaton__coverage_ledger.json`, historical path, not in current tree) preserves the distinction between a source listing, a declaration review and a compiler receipt.

## Which archived sources does Lake actually use?

Open the root Lake configuration and look up `RecoveryRegime`. There are three different collections here.

| Collection at the campaign pin | Files | What the comparison establishes |
| --- | ---: | --- |
| Historical `Derivation/` archive | 75 | Its Git tree is identical to the upstream directory, including filenames and original file bytes. |
| Recovered source directory used by Lake | 75 | Every file yields the upstream Git blob after CRLF is normalized to LF. This accounts for all 75 differing raw blob IDs. |
| Registered roots of `RecoveryRegime` | 48 | All local imports of those roots stay within the same 48. The other 27 are outside this target. |

For example, `Derivation.ObsDescent` belongs to the 48. `Derivation.InterpreterBoundary` is among the 27 and has a separate Eschaton bridge and compiler evidence in S5.3. A source can be preserved, used in a theorem, and compiled by a different target. To check a particular result, follow its registration and receipt. [Lake configuration](../../../../lakefile.toml) · Historical source (`../../../../atlas/papers/000_genesis/lean4/GenesisAtlas/Ch02_FibersAndU1.lean`, historical path, not in current tree) · Interpreter lesson (`primitives__omega_codex_eschaton__interpreter_limits.md`, historical path, not in current tree)

## What the sky-map papers ask

Imagine two people holding the same microwave sky map. One counts sets of concentric rings with unusually low temperature variance, then repeats the count after twisting the sky coordinates. The other measures how temperature changes with radius across an annulus around a candidate hot spot. They can agree on every pixel and still be answering different questions. The first procedure comes from Gurzadyan and Penrose. The second comes from An and colleagues, who also compare the measured slopes with simulated maps. Each team proposes a CCC interpretation of its statistic. Inferring a previous aeon requires an observational model connecting that statistic to its proposed cause. The finite Lean examples specify how to test recoverability once such a model is supplied. [Circle analysis, Fig. 4](https://arxiv.org/pdf/1302.5162v1) · [Hawking-point analysis, pp. 5–6](https://arxiv.org/pdf/1808.01740v5) · Three crossover papers (`primitives__omega_codex_eschaton__crossover_questions.md`, historical path, not in current tree)

## Review the slices in order

| Saga | Pull requests in story order |
| --- | --- |
| 0 · Seed and replay | [S0.1–S0.6 · original campaign baseline](https://github.com/dbccpage/omega_codex/pull/610) |
| 1 · What survives a report | [S1.1](https://github.com/dbccpage/omega_codex/pull/616) · [S1.1 native correspondence](https://github.com/dbccpage/omega_codex/pull/618) · [S1.2](https://github.com/dbccpage/omega_codex/pull/621) · [S1.3](https://github.com/dbccpage/omega_codex/pull/623) · [S1.4](https://github.com/dbccpage/omega_codex/pull/626) |
| 2 · Witness, occurrence, refusal | [S2.1](https://github.com/dbccpage/omega_codex/pull/629) · [S2.2](https://github.com/dbccpage/omega_codex/pull/630) · [S2.3](https://github.com/dbccpage/omega_codex/pull/632) |
| 3 · Refinement and fidelity | [S3.1](https://github.com/dbccpage/omega_codex/pull/633) · [S3.2](https://github.com/dbccpage/omega_codex/pull/634) · [S3.3](https://github.com/dbccpage/omega_codex/pull/635) |
| 4 · Supply, demand, capacity | [S4.1](https://github.com/dbccpage/omega_codex/pull/636) · [S4.2](https://github.com/dbccpage/omega_codex/pull/637) · [S4.3](https://github.com/dbccpage/omega_codex/pull/638) |
| 5 · Graphs, weights, interpreters | [S5.1](https://github.com/dbccpage/omega_codex/pull/639) · [S5.2](https://github.com/dbccpage/omega_codex/pull/640) · [S5.3](https://github.com/dbccpage/omega_codex/pull/642) |
| 6 · Research experiments and computation | [S6.1](https://github.com/dbccpage/omega_codex/pull/645) · [S6.2](https://github.com/dbccpage/omega_codex/pull/647) · [S6.3](https://github.com/dbccpage/omega_codex/pull/648) · [S6.4](https://github.com/dbccpage/omega_codex/pull/649) · [S6.5](https://github.com/dbccpage/omega_codex/pull/650) |
| 7 · Clock, quantum, crossover and audit | [S7.1](https://github.com/dbccpage/omega_codex/pull/651) · [S7.2](https://github.com/dbccpage/omega_codex/pull/652) · [S7.3](https://github.com/dbccpage/omega_codex/pull/653) · [S7.4](https://github.com/dbccpage/omega_codex/pull/655) |

## Offline archive scope

Jeremy settled the intake question for this review. In his words, “There is no archive worth reviewing at this point.” The coverage ledger (`primitives__omega_codex_eschaton__coverage_ledger.json`, historical path, not in current tree) records his decision. The 1,164 repository/path pairs above count the two pinned online sources. The size and contents of any offline collection remain unknown.

## What remains before sign-off?

- Three repository-wide checks report existing failures. `build_dag --check` encounters the retired WDP receipt path, `validate_derivation_dag` encounters the DER-52 Rust path, and `migrate_dag_to_rust_checks --check` encounters the absent DER-9704 Rust binding. The PR records the runs and its post-commit Atlas evidence.
- Jeremy retains campaign sign-off. The story map (`primitives__omega_codex_eschaton__epic_omega_codex_eschaton.md`, historical path, not in current tree) and finite quantum lesson (`primitives__omega_codex_eschaton__finite_quantum_fixtures.md`, historical path, not in current tree) retain the open research questions, including the passage from residuals to physical weights in TFQ-0355.
