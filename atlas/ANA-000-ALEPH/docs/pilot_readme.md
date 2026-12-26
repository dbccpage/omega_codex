# Aleph IR and normal-form pilot

Read Aleph_IR_NF.md first. The intended input is the root Lean 4.33.0 view of the 39 files listed in sources.json. Each filename is relative to fm/lean and paired with its Git blob ID. Use a trusted checkout of dbccpage/omega_codex at 0b2f2e2077885c0dc55cee1cf08f9abe7404b680. Source files and compiler objects are not redistributed.

Run on Linux or WSL with Python 3.12 and Lean 4.33.0 on PATH. Use a fresh output directory, with no pre-existing out/ tree. Supply absolute paths.

```sh
mkdir pilot-run
cd pilot-run
lean --version
python3 /path/to/AlephPilot/replay.py /path/to/omega_codex
```

The script verifies source hashes, compiles the slice in dependency order with lean -o, and exports the local .olean records with Export.lean. The source reader assumes these pinned headers and module roots. Use only trusted, same-version compiler artifacts. The prototype handles this slice, with public definitions and theorem statements, no proof-body matching, and no automatic cross-toolchain comparison.

- decl.jsonl rows have six fields in order. They record the object path, qualified name, declaration kind, universe parameter count, type tree, and definition body or null. Metadata and binder spelling are intentionally omitted. Qualified constants keep component boundaries.
- detect.py joins the two source groups by the exact serialized type key and records five candidate theorem shapes. It handles syntactically visible conclusions. It does not unfold arbitrary definitions, prove its role assignments or enumerate all normal forms.
- check.py intentionally tries all 29 pairs in Trial.lean. Its expected failed attempts go to trial.log. Only the separate successful compile of Checked.lean supplies positive reflexivity evidence. The generator is limited to the sample's simple declaration names and zero or three universe parameters.
- Bridge.lean contains independently written checks and the transfer rule. reconcile.py attaches the two manually selected results to the reflexivity table. A failed test by itself leaves the relation open.
- verify.py compares the outputs to evidence/ including the compiled theorem source, axiom output and tabular results. A changed receipt signals a mismatch. The row IDs only identify this pinned run.

Use evidence/adjudicated.tsv for the final decisions, evidence/results.tsv for the raw reflexivity pass and evidence/laws.tsv for the rule hits. A direct equality licenses a claim about those expressions in the tested environment. It does not authorize deleting a source, changing owners, or replacing a proof with one using different dependencies.

The recorded pilot used Linux x86-64 Lean 4.33.0, commit d8b18978322de05a8f3dba51ef03cf5461676c17. The full Math package, its Mathlib dependencies, and a production incremental index are outside this test.
