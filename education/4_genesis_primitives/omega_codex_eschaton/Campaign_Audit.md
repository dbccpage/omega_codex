# What could two parties recover from the same report?

Start with the four marks **1, i, −1, −i** on a circle. One partner walks a quarter turn at a time. The other sees the square of the mark and knows which circle is being used. Before uncovering the last row, predict whether that partner can reconstruct every reading.

| Turns | 0 | 1 | 2 | 3 | 4 |
| --- | ---: | ---: | ---: | ---: | ---: |
| Mark z | 1 | i | −1 | −i | 1 |
| Visible square z² | 1 | −1 | 1 | −1 | 1 |
| Reading \|1+z\|² | 4 | 2 | 0 | 2 | 4 |

At turns 0 and 2 the partner receives exactly the same report. Any decoder must give the same answer both times. The required answers are 4 and 0. Now hand over one extra bit identifying the sheet. The decoder returns 2 for visible square −1. For visible square 1 it returns 4 on the first sheet and 0 on the second. Lean proves this decoder works for every state in the supplied two-star model, including the flat star where traversal leaves the state in place. The minimum is **one bit** for this readout, with the star and projected vector already given, among extra tags consisting of a fixed number of Boolean coordinates. [Proof and decoder](../../../lean4/WitnessedDifference/JointLorentzianCausalSpinor.lean) · [Compiler record](../../../dag/derivations/08_spine/evidence/lean_receipts/wdp_joint_lorentzian_causal_spinor_verification.json)

The compiler lists no axioms for the four-traversal identity or the general collision argument. It lists `propext` and `Quot.sound` for the concrete readouts, the collision and both Boolean-width bounds. The [receipt](../../../dag/derivations/08_spine/evidence/lean_receipts/wdp_joint_lorentzian_causal_spinor_verification.json) gives the list for each declaration.

Try the same question with two words, `a` and `ab`. Suppose `a` is an old letter and `b` is new. Erasing new letters sends both words to `a`. Asking instead “can I recover the entire word in the old alphabet?” succeeds on `a` and refuses `ab`. The archived proof characterizes refusal exactly as being outside the embedding's image. This is a source reading with a runnable example. The ledger records its historical revision separately from the compiled spin proof. [Archived WordRecovery](../../../atlas/archive/010_pregenesis_to_minimal_symbol_systems/lean4/WordRecovery.lean)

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

The first branch tells you what it takes to call two ends distinct. The middle branches let two parties test which differences their reports retain. For a physical account of “I witness you, and you witness me,” the next missing connection is a model of reciprocal registration, with a record each party can recover. For the crossover question one also needs a map from physical histories to those reports and a specified metric observable. A collision in that map would settle a recoverability claim. The sources leave the existence of an unwitnessed world open. [Primitive witness](Primitive_Witness.md) · [Quotient lesson](Genesis_Reconstruction.md) · [Crossover questions](Crossover_Questions.md)

## Which sources were checked?

| Population | What the audit can reproduce |
| --- | --- |
| 19L57G1 sealed Lean | 77 files at `f7bc4af9`. Of 75 under `Derivation/`, 70 have named declaration-family rows. Five more have explicit parked-probe readings. The other two files are the umbrellas. |
| 19L57G1 research | All 483 Lean paths have a pinned source anchor across 102 projects. Another 25 directories contain support files only. Six files sit at the research root. The complete research tree contains 2,915 tracked files. |
| Requested Omega sources | At `bf95a156` the source index lists 558 WitnessedDifference, 42 ProjectionObstruction and three named Computation files. At campaign pin `369cd568` their original 603 blobs still match. The additional file is the spin model taught above. Together with the Genesis sources this gives **1,164 distinct repository/path pairs** across the two pinned corpora. |
| Other campaign material | The coverage ledger inventories the named archive, DAG, education and maintained subtrees. Its declaration rows specify which results received a closer reading. A file census alone cannot establish every theorem or interpret every declaration. |

The [original file index](../cosmology/source-index.tsv) stays at its own revision. Run the [ledger checker](audit_coverage.py) using the command in the [packet guide](README.md) to compare both source populations and the exact additional blob. The [coverage ledger](coverage_ledger.json) preserves the distinction between a source listing, a declaration review and a compiler receipt.

## What remains before sign-off?

- The offline archive row awaits a location or attachment and provenance from Jeremy. Its population and contents are unknown. The published file totals above have explicit online denominators.
- Three repository-wide checks report existing failures. `build_dag --check` encounters the retired WDP receipt path, `validate_derivation_dag` encounters the DER-52 Rust path, and `migrate_dag_to_rust_checks --check` encounters the absent DER-9704 Rust binding. The PR records the runs and its post-commit Atlas evidence.
- Jeremy retains campaign sign-off. The [story map](EPIC_OMEGA_CODEX_ESCHATON.md) and [finite quantum lesson](Finite_Quantum_Fixtures.md) retain the open research questions, including the passage from residuals to physical weights in TFQ-0355.
