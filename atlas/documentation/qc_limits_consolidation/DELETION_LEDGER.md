# Deletion ledger — QC limits consolidation (2026-12-27)

**AuthorityEffect:** None. Base: live main `968a382ac2a66842ee9093cc1d916f2376f00362` ("consol-atlas-8 (#1743)"). Every entry below is **abort-if-differ**: execute the deletion only if the file at the landing head still has the base blob SHA recorded here; if it differs, stop and re-census. These deletions land in the same PR as the consolidation, after the staged replacements are in place. Nothing in this ledger was executed by the staging pass.

## Entry 1 — hypothesis register (delete after coverage)

- **Path:** `atlas/qc_limits_hypothesis_register.md`
- **Base blob SHA:** `22aac5091c1ebfe3f8dc21dc4dbee23298e661ee` (37,555 bytes)
- **Coverage:** Complete. Every register unit is carried verbatim into `atlas/qc_limits_and_classical_solvers_dag.md` under "Hypothesis register (consolidated)" and, for the structured units, into the JSON 1.4.0 fields. Unit-by-unit mapping is the coverage ledger at the end of the consolidated DAG .md: preamble; §1 H1/H2/H3a/H3b tables (5 fields each) plus the post-H1 Anderson/ABS paragraph; §2 paragraphs 1–7; §3 blocks 1–8; §4 decision matrix (3×3, all Open); §5 intro plus all 16 node rows; §6 commands and closing custody lines. No hypothesis status was promoted or edited; register-vs-DAG conflicts are flagged as CF-1…CF-5 in the consolidated .md and in the JSON `conflicts` field, not resolved.

## Entry 2 — DAG JSON old path (move: delete after copy verified)

- **Path:** `atlas/qc_limits_and_classical_solvers_dag.json`
- **Base blob SHA:** `4f254f46751b263dd5efcf33ea5307847f6d5d67` (13,051 bytes)
- **Landed copy:** `atlas/ANA-302-QM-COMPUTATION/dag/qc_limits_and_classical_solvers_dag.json` — the updated schema-1.4.0 JSON (filename unchanged; `atlas/ANA-302-QM-COMPUTATION/` had no `dag/` subfolder at base, so it is created by this move).
- **Landed copy verification:** 57,819 bytes; SHA-256 `08f58d5fa02334f70919ad143d4dfd2656d1e73c8c4e70d4e26bc18e798f2efa`; git blob `48a790b99286994d381f627c6e765a9a848b6465`. The landed copy is an update, not a byte copy: all 16 nodes and 21 `depends_on` edges of the base JSON are carried over, plus the register data (see the file's `schema_note`). Delete the old path only after the landed copy in the PR matches the SHA-256 above.

## Not deleted

- `atlas/qc_limits_and_classical_solvers_dag.md` stays in place (updated in place; consolidated git blob `ea919999a423032e17a1154d600b202faaedd645`, 51,826 bytes).
- `atlas/documentation/long_horizon_v4_pilot/m0/source_manifest_scoped.tsv` lines 45–47 record the three source files' blob SHAs as a dated 2026-12-24 custody manifest. It was **not** rewired: editing it would falsify the manifest. It is listed here so the stale pointers are named, not silent.
