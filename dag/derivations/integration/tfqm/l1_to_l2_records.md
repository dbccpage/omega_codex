# Stage 08 from repair to a Hilbert carrier

The stage asks what finite repair and sector weights give an observer and which additional terms supply a Hilbert carrier. The packet preserves TFQM’s 40 registry records, 48 graph nodes and all 65 routes incident on these nodes. It names the 28 route endpoints outside the stage. TFQ-0293 has a status discrepancy in the pinned source. Its page says `GAP` and the registry says `PROVED_LEAN`. The extract records both. [Stage extract and source-file map](l1_to_l2_records.json) · [Seven-term lift](conditional_hilbert_lift.md)

One two-state example explains why equal population reports can obstruct a dynamical update. The vectors (3,4)/5 and (3,−4)/5 both give populations (9/25,16/25). The same real rotation sends them to (1,0) and (−7,−24)/25. Their first populations after rotation are 1 and 49/625. A function of the input populations would have to return two different outputs for the same input. The conclusion uses this supplied rotation and this squared-coordinate report. [Stage synthesis](../../08_l1_to_l2/repair_to_hilbert.md) · [Exact rational Rust test](../../../../code/rust/tests/tfqm_finite_hilbert/tests/population_update.rs)

From the repository root, run the example with one Cargo job.

```text
cargo test --locked --offline -j 1 --manifest-path code/rust/tests/tfqm_finite_hilbert/Cargo.toml --test population_update
```

The source map covers all 47 record pages, papers and supporting YAML files. It gives the original and destination blob IDs and records changed links. Of 219 changed citations, 146 have verified destinations and 73 retain their labels as plain text. The latter include 63 digest or declaration references, three references TFQM marks absent and seven former file paths. The map records their prior targets. Local machine paths are represented relative to the TFQM checkout. The original checker paths and score files are indexed at the TFQM revision. The conditional-lift checker has its own native replay. The [eight native import checks](stage_08_import_checks.md) accompany the seven GP records and the modulo-seven selector.
