# Projection Obstruction v6.9.26: corrected Rust reproduction instructions

PR #245 review, 15 November 2026. AuthorityEffect: None.

The frozen paper package and its selected release ZIP retain their original bytes. Use this guide for the Rust build commands: the archived `projection_obstruction_paper/code/rust/README.md` truncates the entropy program digest by one character and places the library wildcard inside quotes, so the shell passes a literal `*.rlib` path to rustc.

The complete SHA-256 of `code/rust/entropy_taylor.rs` is `e9c4749bf0a0a1b8a0982b64ef86b156a881797bac3fc23f1edb6a7dedb22be1`. The DAG checkpoint and package manifests already carry the correct digest.

## Corrected POSIX shell recipe

Start in `projection_obstruction_paper`. Set `ANOMALON_CRATES_TOML` to the sibling Anomalon workspace Cargo.toml and `TMP_TARGET` to a dedicated scratch target directory outside the archive. Use the recorded Anomalon revision `a3303b18e23ca76ee95bdb864c8292b19657eda5`; its `hermitian_eigen.rs` digest must be `b5a6ee9d3c125eeac4780294020d6e5808eae0f64355f238f0064cc329b05b6b`.

```sh
set -eu
: "${ANOMALON_CRATES_TOML:?Set the Anomalon workspace manifest}"
: "${TMP_TARGET:?Set a dedicated scratch target directory}"
cargo build --manifest-path "$ANOMALON_CRATES_TOML" --locked --offline -p linear_algebra --lib --target-dir "$TMP_TARGET"
set -- "$TMP_TARGET"/debug/deps/liblinear_algebra-*.rlib
if [ "$#" -ne 1 ] || [ ! -f "$1" ]; then
    printf '%s\n' 'Expected exactly one linear_algebra rlib in the dedicated target directory' >&2
    exit 1
fi
LINEAR_ALGEBRA_RLIB=$1
rustc --edition 2021 -O code/rust/entropy_taylor.rs --extern "linear_algebra=$LINEAR_ALGEBRA_RLIB" -L "dependency=$TMP_TARGET/debug/deps" -o "$TMP_TARGET/entropy_taylor"
rustc --edition 2021 -O code/rust/graph_state_timing.rs --extern "linear_algebra=$LINEAR_ALGEBRA_RLIB" -L "dependency=$TMP_TARGET/debug/deps" -o "$TMP_TARGET/graph_state_timing"
"$TMP_TARGET/entropy_taylor" > "$TMP_TARGET/entropy_sweep.csv"
"$TMP_TARGET/graph_state_timing" > "$TMP_TARGET/graph_state_timing.csv"
diff -u docs/republication_evidence/entropy_sweep.csv "$TMP_TARGET/entropy_sweep.csv"
diff -u docs/republication_evidence/graph_state_timing.csv "$TMP_TARGET/graph_state_timing.csv"
```

The wildcard is expanded by the shell before assigning the exact library filename. Zero or multiple matches are refused. This is a POSIX-shell recipe, not PowerShell syntax. Large sweep replay remains optional; it was not repeated for this review.

## Review evidence

On PR head `0ce2983acd85ea408adb225d02f9ef9e4b40d8e1`:

- Both payload manifests matched (244 payload files).
- The selected ZIP and sidecar passed integrity validation (245 pinned files); 25 historical Lean files passed source scanning only.
- The republication regression, signed-cut purity, and verifier mutation suites passed: **299 tests**.
- The Atlas checker matched all 626 DAG nodes and verified change-log links.
- DAG validation passed: 626 nodes, 2,040 edges, and 767 admission edges.

These are scoped local checks. The historical full-suite and Lean compilation receipts remain historical. No GitHub Actions, live QPU submission, large Brev sweep, or whole-workspace build was run for this review. The PR changes do not touch the root Rust/Lean build-gate paths. The pre-existing hardcoded DAG-count test failures reported in the PR body are outside this archive repair.
