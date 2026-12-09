# Derivation folder and file convention

<!-- markdownlint-configure-file { "MD013": false } -->

The layout register lists every top-level folder with one role, a readable title and exact counts. It also records the root files, recursive folder and file counts, types and a digest of the sorted relative names. The counting boundary is the Git tree under `dag/derivations`. Its own root directory, empty directories, and ignored build files do not enter the count. [Layout register](derivations_layout.json) · [Start reading a derivation](derivations/README.md)

## Folders

| Role | Name for a new top-level folder | Contents |
| --- | --- | --- |
| Stage | `NN_topic` with an unused two-digit number | Current derivation topics and their evidence |
| Obligation | `owe_<decimal_id>_<subject>`, or the corresponding `der_` or `img_` identifier | A single named dossier |
| Support | `lower_snake_case` | Shared integration, tests, and evidence used by multiple claims |
| Review | `lower_snake_case` | Review notes and scoped audits |
| Archive | `lower_snake_case` | Retained source editions and historical packets |

Name new subfolders in lower snake case too. Use `evidence/` in a new claim bundle, with directories such as `evidence/lean_receipts/` and `evidence/runs/` when the bundle needs them. Give each register row a title a reader can recognize. The existing stage-number families, such as the four stage 08 topics, retain their published paths. Their full paths distinguish them.

## Files

- Put new material in its topic or dossier. Use `README.md` as its entry and `CLAIM_LEDGER.md` for a ledger. Use an ASCII lower snake case stem and a lowercase recognized extension for other new files.
- Name a claim page `der_<decimal_id>_<subject>.md`, `owe_<decimal_id>_<subject>.md`, or `img_<decimal_id>_<subject>.md`. Use `tfq_<decimal_id>_<subject>.md` for a TFQ claim page. Keep the canonical claim ID in the heading and graph regardless of the folder or subject slug. Use the five-field claim section on an active result. Keep one current owner for a claim and use citations elsewhere.
- Keep runnable Lean modules in their maintained formal source home. Keep statements, checks, receipts, transcripts and examples in their respective roles even when they mention the same claim. A receipt filename such as `primitive_difference_verification.json` states what it records. A supplied raw file keeps its content type and edition.
- Preserve registered source paths inside a sealed historical package. The validator recognizes existing naming exceptions only by exact path at the pinned legacy revision. A new sibling in a legacy folder follows the current convention. The relocation ledger binds a genuine move to the old Git blob. [Relocation ledger](derivation_layout.tsv)

## Verify the layout

For an intentional folder addition or retirement, update the folder rows in the layout register and review its role. Stage a verified move before refreshing the count. A rename is a layout change even when both the file count and content stay the same.

```sh
python -B -m anomalon.omega_engine_operations.operations.dag.derivation_layout refresh
python -B -m anomalon.omega_engine_operations.operations.dag.derivation_layout check
python -B -m anomalon.omega_engine_operations.operations.dag.derivation_layout check --revision HEAD
```

The required local gate runs this check for changes to the derivation tree, register or checker. A prospective change updates the register in the same PR. The manifest checks names and counts. Claim statements and evidence receipts retain their own validators and hashes. [Local gates](../anomalon/omega_engine_operations/operations/cicd/gates.toml)

## Search identity

Store repository, revision, relative path, Git blob, byte digest, source role, file type and line span with each searchable source. Link a canonical DAG ID when its record supplies the link. Inspectors can then distinguish a current claim from a teaching example, an imported source record or a run receipt even when they share a basename or printed ID.

Keep a citation for each occurrence. Reuse an embedding for equal normalized text under the same model and settings. A move can change a citation without changing the text hash. Search rank does not change a source's evidence status. [Genesis intake example](../atlas/papers/000_genesis/docs/provenance_crosswalk.md)
