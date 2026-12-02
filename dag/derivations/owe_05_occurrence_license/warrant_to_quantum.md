# From a local verdict to a quantum readout

## 1. Which names can the speaker rule out?

**Statement.** Fix a speaker and scope. Ask whether the name on this trial's tag belongs to the arriving person. On a realized view, the speaker can refute this claim exactly when the display shows the speaker's own name, or a clear crossing shows a mismatch. A blind crossing with either possible arrival name leaves both the claim and its negation unwarranted.

**Holds On (Terms).** Both speakers use their own views. The roster is supplied, the speaker stays in place, the other two people are identified at the start, and their current crossing ends at the specified seat. Either movement is possible in the blind spot. An unobserved crossing is compatible with both histories for the same tag.

**Discharges / Extends.** The positive result comes from [the occasion binding theorem](../../../fm/lean/OccasionNameBinding.lean). The executable three-way reader adds negative warrant and identifies when each voice must withhold both verdicts. Each speaker has 12 trials, with 2 confirmed, 6 refuted and 4 unresolved. Counting distinct local views gives 2, 5 and 2. The semantic licence in OWE-05 and the performance claim at B_RECIPROCAL stay open.

**Counterexamples / Excluded Scope.** countermodel: Display the arriving partner's name in both histories and hide the crossing. Going straight and exchanging lanes yield the same view and different bearers. Showing the speaker's own name instead gives a refutation in both histories. The existing replayed clear sighting and exchanged starting roster test the boundary of the restricted family.

obstructs: A withheld positive verdict cannot in general distinguish a justified refutation from an unresolved case. A clear sighting transferred to the wrong occasion also loses its warrant.

**Lean / Rust / Receipt Pointers.** [OccasionNameVerdict](../../../fm/lean/OccasionNameVerdict.lean) proves the two warrant equivalences, the characterization of unresolved records, three realized examples and both counts. [Verification and axiom reports](../../../fm/lean/checkpoint_verification.json) bind each slice to the checked sources. The PostgreSQL OWE-05 packet at `53ca07233` labels the root obligation open. The source dossier was inspected at `25eaa78bc`; its historical backbone edition is `b22e001fd`.

The eligible Genesis inventory contains 75 initial, 483 research, 191 ongoing and 4,569 Omega Codex Lean files. To reproduce this selection, intersect the four folders of `_genesis_lean_files` with live paths in `_genesis_lean/dags/lean_file_dag.json`. The 5,318 paths have digest `e1fde4690a3f9324a116ed35771292bda7dacc71bd4e47edd7a48f17a7233be4`. Sort the relative paths from the Genesis root by Unicode code point. For each path hash its UTF-8 slash spelling, a NUL, the raw 32-byte SHA-256 of the file, and a newline into the cumulative SHA-256. External sources and reparse points are excluded.
