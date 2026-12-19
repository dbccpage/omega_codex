# Lean

`CecWitnesses.lean` is the experiment's Lean formalization. It GENUINELY
IMPORTS nine Aleph owner modules and adds new bridge theorems (namespaced
`Cec.Bridge`) — see the import list in the file header. It compiles against
an assembled closure of the repository's pinned toolchain:

```sh
lean experiments/005_cognition_evidence_curriculum/lean/CecWitnesses.lean
# with LEAN_PATH at an assembled root holding the compiled owners
# (leanprover/lean4:v4.33.0; see ../paper_change_log.md for the receipts)
```

It carries an embedded `#print axioms` audit and finite executable witnesses.
Previously this directory recorded: "No Lean formalization was part of this
manuscript consolidation." See `../paper_change_log.md` (2026-12-17) for the
recovery report.
