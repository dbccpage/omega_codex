# Preexisting Lean and Rust

Searched `lean4/` and `code/rust/` in `C:\Users\a343o\source\repos\omega_codex_wt_snf_retire` with rg for names that correspond to `C:\Users\a343o\source\repos\simplex-normal-forms`: Lean modules `SimplexNf`, `SimplexNf.Axioms`, `SimplexNf.BqnfSlice`, and `SimplexNf.ExternalBqnf`; namespaces `Atlas.Bqnf` and `ResearchPrograms.NormalForms.BQNF`; the Rust crate `simplex_nf`; `BQNF` and `Boundary-Quotient`; and the `nf.<domain>.<form>` contract ids.

No file under those two roots implements a simplex-normal-forms source claim. `hit_count` is 0.

## Paths

- `code/rust/src/tools/verify_source_review.rs` — the string `simplex_normal_forms/review.json` names one historical review package. The file checks review-record shape. It does not state a simplex normal form, BQNF, or `nf.` claim. No DAG id is cited in the file, and `dag/derivation_dag.json` does not cite this path. no node
- `code/rust/autop_s2/README.md` — cites Anomalon `omega_engine/crates_rs/auto_p/src/compiler/sql_normal_form.rs` as a read-only design reference. That compiler is not in this tree, and the README does not cite an `nf.` module or a DAG id. no node

Smith normal form, rewriting normal forms, LGGR defect-class normal forms, and linear-programming or geometric simplex code in these trees do not use the simplex-normal-forms module names and are not counted.
