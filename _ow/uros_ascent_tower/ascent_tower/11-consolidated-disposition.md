# Consolidated disposition

Disposition: accept the eleven reports as a first-pass audit.
Do not close the archive investigation.

The v0.0.0 ratings in
`_ow/omega_engine_archive-main/v0.0.0_review/`
cover 1,204 Python and Rust files in that version.
They stay as recorded.
They do not extend to v0.0.1, v0.0.2, v0.1.0, or the UROS tower.

`00-archive-extract.md` records 18,254 extracted files and 0 failures.
This note does not re-count that extract.
No archive file was modified.
No historical crate was compiled.

## What a hash can settle

Report 10 compared later trees by directory names and file counts.
This note compares bytes.
The hash is SHA-256 after turning CR LF and bare CR into LF.
A match is the same text.
It is not a reading of the mathematics.

v0.0.1 `src/` and v0.1.0 `omega_core/src/` match on these trees:

- `compiler`: 34 files, 34 identical
- `auto_p`: 14 files, 14 identical
- `auto_p_db`: 15 files, 15 identical
- `ascent`: 1,587 files, 1,587 identical
- of which `ascent/algebra` is 1,333
- of which `ascent/theory` is 188
- of which `ascent/engine` is 44

One copy of that tree is enough to read.
The other is the same text.
The 1,333 algebra files are still unread.

`obstruction_engine/topological_compiler/` is not that copy.
It has 159 files.
Eighteen Rust names also sit in `src/compiler/`.
All eighteen differ under the same hash.
The topological tree adds `auto_p_ast.rs`, `pi_parser.rs`,
`module_dependency_graph.rs`, ANTLR grammars, and an EBNF set.
`src/compiler/` keeps sixteen files the topological tree does not
have at its `autop/` root, including `tqc.rs`, `heyting_check.rs`,
`egraph.rs`, and `tower_placer.rs`.

## The grammar is on disk, and it is unread

`src/compiler/mod.rs` calls itself an AutoP frontend:
lexer, recursive-descent parser, boundary check, lifetime analysis,
Python codegen, and a proof-carrying IR.
The header says Diamond.
That word is not a performed check.

The EBNF is
`obstruction_engine/topological_compiler/autop/textbook/grammar/atp_grammar.ebnf`.
Its header says the grammar was extracted from `lexer.rs` and `parser.rs`.
That sentence was not checked against those Rust files.
The EBNF marks some keywords as implemented and some as reserved.
Those marks were not checked either.

`.canon/.code/autop/` has 27 `.atp` files.
`paper_000.atp` opens with three acts:
`proof` toward Lean, `certify` toward a finite Rust check,
`observe` toward a Python experiment.
It declares `functional DefectI : L1Norm` and
`presheaf PresheafCoboundary`.
`unified_specification.atp` is 3,229 lines.
Only the opening of `paper_000.atp` was read for this note.
The other specifications were counted, not interpreted.
Nothing here was parsed, type-checked, or run.

The open questions stay the ones in the assessment:
whether the grammar was parsed,
whether an expression has a semantics,
whether the compiler emits an artifact,
and whether that artifact keeps the `proof` / `certify` / `observe` split.

## How later notes have to judge a file

Three corrections bind the next pass.

A written test is a comparison the author asked for.
A receipt is a run of that comparison.
Report 05 says Cargo was not run, and also calls some unread
assertions receipts.
This note keeps the first sentence.
The Kan, identity, and associativity tests remain specifications
until a run produces a result.

Mathematical substance, implementation correctness, verification
status, and research value are four judgments.
Missing terms or a missing receipt can refuse an action.
It does not by itself retire a construction Aleph might investigate.

A shared directory name, or a shared file count, is not sameness.
Sameness here means the normalized hash above.
v0.0.2 `legacy_oe` was not hashed in this pass.
The four changed UROS documents named in report 10 were not re-read.

## What the eleven reports may be used for

- `00-archive-extract`: accept. The extract and the version counts.
- `01-root-doctrine`: accept. The autopoietic hypothesis, as history.
- `02-ascent-tower`: accept with the report's own limit.
  Predetermined Lambda numbers do not pick out one construction.
- `03-lambda-engine`: accept as a sample.
  Procedures and prompts stay separate.
- `04-omega-py`: accept.
  The Python and Rust call boundary is broken in the ways the report names.
- `05-rust-catkit`: recovery source for the finite algorithms.
  Do not promote its unrun tests to receipts.
- `06-rust-engines-ascent`: recovery source for the finite calculations
  under the Tower names.
- `07-rust-prompt-kernel`: the failure-driven loop.
  Rust builds constraints and the Python `evolve` methods call `evolve`
  with an empty constraint list (`07-rust-prompt-kernel.md`).
- `08-python-application`: accept.
  Most of that shell does not need to return.
- `09-python-services-and-agents`: accept.
  Keep the operational checks the report marks, not the shell.
- `10-archive-versions`: the map of what is still unread.
  The hash section above settles only the v0.0.1 / v0.1.0 `src` copy.

The next reading is report 07's loop and report 10's unread bodies,
starting with the compiler, the topological compiler, and the `.atp` files.
Do not rate all 18,254 files.

## Still open, in that order

These rows are targets.
They are not descriptions of code that this note has read.

- P0. `src/compiler/`. One copy. Aleph IR.
- P0. `obstruction_engine/topological_compiler/`. Different bytes. Aleph.
- P0. `.canon/.code/autop/*.atp`. Counted. Not interpreted.
- P0. `src/ascent/algebra/`. 1,333 files, same text in both versions, unread.
- P0. `src/ascent/theory/`. 188 files, same text, unread.
- P0. `l108/` under `ascent/algebra/lambdas/`. Named, not opened.
- P0. RG healing in `tower_projection_and_rg_healing.md`.
  The block-spin formula is a sketch until the Rust is read and run.
  The question to keep is whether `Q = Q-hat` composed with `R`,
  or whether the coarse step erased the obstruction.
  A gauge flip preserves a cycle sign.
  A block spin need not.
- P0. Courage traces and compost. Recover inputs and outputs.
  Do not recover Diamond, Coal, or Compost as if those labels were checks.
- P1. `obstruction_engine/solvers/` (56 files) and `contracts/` (211).
- P1. `.intelligence/.hardened_lambdas/`. Report 10 leaves the hardened flag.
- P1. The four UROS documents report 10 found different after newline normalization.

`obstruction_engine/` is larger than the nine directories named in the
assessment. Counted tops include `types` 131, `validation` 166,
`algebra` 183, `observables` 50, and `.intelligence` 121,
beside `solvers` 56 and `topological_compiler` 159.

## The hypothesis, left open

The version story in the assessment is a synthesis.
It is not an equivalence between UROS, Courage, AutoP, and Aleph.

The chain to investigate, not a theorem:

- An obstruction may require a lift.
- A lift may expose a symmetry.
- A symmetry may permit forgetting.
- Forgetting may compress the language.
- The compressed language permits further investigation.

The v0.0.0 copies under `code/rust/historical/omega_engine_v0/`
were removed. The finite pieces that were borrowed live in
`src/omega_engine_v0`. They are not this compiler, and they are not
the 1,333 algebra files.

The file inventory and this review set are matched in
`12-v0-file-review-match.md`.
On the flattened tree, 721 Python and Rust files are the same text
as the archive inventory, and 483 inventory paths are archive-only.
