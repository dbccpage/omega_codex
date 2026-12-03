# Checked Lean definitions in Rust

## Index declarations at a Git revision

Build the CLI from the repository root. Run it from any directory in the same
checkout and give it a repository-relative path. The following commands save
the canonical Fermat index and check that a second scan produces identical bytes.

```sh
cargo build --offline --locked --manifest-path code/rust/Cargo.toml -p checks_g02 --bin lean_math
cli="${CARGO_TARGET_DIR:-code/rust/target}/debug/lean_math"
rev=30f151150780ac0669f06fff0af41d65627da3ae
src=fm/lean/Math/NumberTheory/FermatPrimes.lean
"$cli" scan --revision "$rev" --path "$src" > fermat-index.json
"$cli" scan --revision "$rev" --path "$src" --check fermat-index.json
python3 code/rust/checks/checks_g02/lean_math/test_scan.py "$cli"
```

The CLI resolves the commit once and reads the file from its Git tree. The
`lean_math.declaration_index.v1` JSON document covers one source blob. Every
declaration row shares its enclosing source and compiler records. These give
the commit, repository path, Git blob ID, SHA-256, ordered explicit import
names, implicit `Init` flag, nearest package toolchain pin, root compiler pin,
observed Lean version and compiler Git commit. Each row gives a qualified
source name, parser kind, explicit keyword and enclosing section modifiers,
one-based lines and a half-open UTF-8 byte span in the original blob.

The stock Lean parser indexes named source commands, including named instances
and declarations inside `mutual`. In `command₁ in command₂`, it examines both
commands in source order and carries the first command’s scope into the second.
A `partial` result carries the parser error
count, up to five sample diagnostics, and positions for unindexed commands.
Zero rows can accompany a partial parse. A complete syntax scan can still
contain declarations that require elaboration or have no Rust translation.
For an unreviewed blob, the scanner reads the import commands without loading
the named modules or elaborating the source.
`--check` exits unsuccessfully if any byte of the saved index differs.

If multiple registered paths coexist, the index records `ambiguous_paths`.
For a unique, completely parsed source with the reviewed digest, the CLI
runs the generator's compiler, equation exporter, Rust renderer and kernel
sample checks before marking a symbol `supported`. It probes the remaining
ordinary definitions in that module with the same equation exporter. Rows
record `unsupported` with a reason for a rejected definition, modifier or
declaration kind. A `proof` row identifies theorem syntax. Its elaboration and
axioms require a separate check. A definition awaiting a reviewed mapping
has status `unreviewed`. At the revision above the index
contains 86 theorems, 16 definitions and one named instance. Two definitions
have checked Rust mappings. The exporter rejects 13 definitions and accepts
the equations for `fact`, which has no registered mapping.

## Generate checked Rust

`lean_math generate` reads a reviewed math source from a Git commit and compiles
those bytes in a fresh module directory using the root `lean-toolchain` and
only `Init`. The translation receipt records both the compiler actually used
and the source package’s `lean-toolchain` at the requested revision when that file is present.
The current source package is `fm/lean/Math`. Older revisions use `fm/lean/math`.
For the first edition these are Lean 4.33.0 and 4.34.1, respectively. The
exporter checks each declaration's module, type, safety, equations and axiom
dependencies before emitting Rust. It accepts raw natural literals and the
standard Lean Nat dictionaries for numerals, addition, multiplication and
exponentiation. It also accepts the corresponding direct Nat operations.
The fragment supports one natural-number input, literals through `u32::MAX`,
calls to earlier registered definitions, and structural recursion on the
immediate predecessor.

The first group evaluates `fermatNum n = 2^(2^n) + 1` and
`fermatProd 0 = 1`, `fermatProd (n+1) = fermatProd n * fermatNum n`.
Both Lean definitions have type `Nat → Nat` and an empty axiom list.
The Rust functions take a `u32` index and a caller-supplied bit limit.
They return an exact `BigUint` or a `NatLimitError`. Multiplication
and exponentiation check lower bounds on result size before allocating
a large product or power.

From the repository, with the pinned Lean compiler on PATH, write the
three generated files to a fresh directory.

```sh
cargo run --offline --locked --manifest-path code/rust/Cargo.toml -p checks_g02 --bin lean_math -- \
  generate --revision HEAD --decl OmegaCodex.NumberTheory.FermatPrimes.fermatProd --out target/lean-math-fermat
```

The generator emits the registered definitions in dependency order through
the requested declaration. `values.tsv` contains the input, Fermat number
and prefix product for each index from 0 through 11 when generating the
whole group. Before recording each value, the generator asks the Lean kernel
to check definitional equality between the source application and its compiled
numerical result. This runtime comparison covers those twelve inputs for
each declaration. `translation.json` binds the source path and SHA-256, Git
revision, Lean compiler, elaborated equations, output bytes and sample data.

The Rust unit tests compare both functions against the 24 Lean evaluations
and check the exact bit thresholds through index 14 against independent bit shifts.
The compiler replay checks both translation receipts at their recorded Git revisions.
Both revisions produce the same Rust source and the same twelve rows of reference values.
The two source commits must be available in the checkout.

```sh
cargo test --offline --locked --manifest-path code/rust/Cargo.toml -p engine_number_theory --lib fermat_tests
cargo test --offline --locked --manifest-path code/rust/Cargo.toml -p checks_g02 --bin lean_math -- --include-ignored
```

The exporter and bounded arithmetic adapt the generator prototype at
`12dc27d70cc8b210c75d0b3f26a78f5042226d59`. The receipt and reference
values come from the pinned source used for this edition. The sample
comparison covers indices 0–11. A theorem relating evaluation of the Rust
implementation to Lean for all representable inputs remains open.
[Generated Rust](../../../math/number_theory/fermat.rs) · [First translation](../../../math/number_theory/fermat_translation.json) · [Math package translation](../../../math/number_theory/fermat_translation_v2.json)
