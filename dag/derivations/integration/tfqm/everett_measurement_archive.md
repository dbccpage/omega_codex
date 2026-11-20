# Everett measurement archive

The two-route classroom sheets show three preparations: leave the paths unmarked, create a path record, and coherently reverse the recording before measuring the exit. The associated papers spell out the amplitudes, measurement rule and control of the records each calculation requires. The archive also preserves its reviews and replies. The double-slit research receipt mentions a separate PDF version of the public note. That PDF is absent from the pinned tree. Its Markdown text and the separate illustrated PDF are included. [Classroom sheets](../../../../atlas/archive/education/hamilton_noether_sources/everett/two_sheets.pdf) · [Papers and reviews](../../../../atlas/archive/everett_mw/README.md)

TFQM is pinned at `be848a5c3858ec1babe9201464bfc3cb66a2413a`. The transfer preserves all twelve Everett Markdown files and the five non-Python files in the classroom packet, plus the preceding Hamilton–Noether sheets referenced by the lesson. Two README files have updated navigation and replay instructions. The other sixteen files retain their original bytes. The source index records both blob IDs for every transferred file, the eight archived reference scripts, the teaching renderer and the verified repository links. [Source index](everett_measurement_archive.json)

The original eight scripts ran on a byte-verified export. The run included the optional SciPy linear program, seven measurement regressions, thirteen post-counter regressions and the original draft-text counters. The checks concern the recorded finite examples and document contents. The papers' external literature and experimental claims retain their historical review dates.

The native Rust suite checks forty combinations of path priors, marker overlaps and phases with a 65-point fringe scan per combination. At priors 9/10 and 1/10, identical records give visibility 3/5. The rational dephasing dilation agrees with the two Kraus operators on all four matrix units. Fresh environments reduce the off-diagonal entry from 1/2 to 3/10, 9/50 and 27/250. With one, three or five ideal record bits, reversing every record restores the original coherence; discarding and resetting the records leaves the reduced state diagonal. The final scalar check uses Omega's exact ordered quadratic field to verify that Galois-conjugate weights are nonnegative, normalized and distinct from the Born weights in the supplied example. [Native tests](../../../../code/rust/tests/tfqm_everett/measurement.rs)

```text
cargo test --offline --locked --jobs 1 --manifest-path code/rust/tests/tfqm_everett/Cargo.toml -- --test-threads=1
```

The quadratic-field dependency's historical contract check runs in warning mode. It classified one of four files as boilerplate and reported three failed files. The finite checks leave the interpretation of the records open.

The [formal source guide](everett_proof_sources.md) locates the cited declarations, the six foundation manuscripts and their DAG records.
