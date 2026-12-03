# Checked Lean definitions in Rust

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
