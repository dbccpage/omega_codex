# Cargo-boundary checkpoint custody

AuthorityEffect: None. Windows-only, offline and source-specific.

- Cleanup 3101042d666165894e52eca078833256428a84b9: 187 library tests, 11 Python tests and all-target Clippy passed. This is an affected replay, not whole-package closure.
- Boundary 7e104d0834badebc45d649119bf501bc78d70cb7: 231 native tests executed, 230 passed; the nine-unregistered-declaration gate remains failed. Ten Python tests and all-target Clippy passed.
- The actual direct-package guard was bypassed in an isolated worktree. Its table-alias negative failed by assertion, not setup. Byte-identical restoration passed all ten boundary tests.
- The refreshed full-input audit is STATIC_INCOMPLETE: 21 reviewed bindings, 1,395 unbound of 1,416 Rust sources. No finding targets a reviewed source/document. Static coverage is not runtime authority.

The migration retires three duplicate/lexical test nodes and adds ten Cargo-aware nodes. No historical raw output is overwritten. The earlier Born survivor remains in born_native_001.

Other metadata-predicate bypass experiments and all remaining campaign acceptance remain open. No transitive import, actor licensing, native workload, Linux, live-provider or campaign-completion claim is made here.
