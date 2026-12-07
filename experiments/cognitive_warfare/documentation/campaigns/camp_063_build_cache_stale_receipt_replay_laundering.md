# `CAMP-63` — Build-Cache & Stale-Receipt Replay Laundering Across Code Revisions

> **AuthorityEffect:** `None` · **Governance:** `PRIME_00` (Defensive theoretical, epistemic, and institutional resilience specification only; zero live human targeting or offensive playbooks.)

## `CAMP-63` — Build-Cache & Stale-Receipt Replay Laundering Across Code Revisions

- **Directorate / Bureau:** `d02` (`d02_counterintelligence_and_spy_discovery`), `d04` (`d04_systems_manipulation`), `d10` (`d10_technical_operations_and_surveillance`) / `b03` (`b03_historical_revision_and_memory_control`), `b08` (`b08_scientific_and_technological_manipulation`), `b10` (`b10_covert_action_and_sabotage`)
- **Interaction Channel(s):** `C2C`, `H2C`
- **Operators:** `O_subst`, `O_canon`, `O_erase`
- **Minimum Audit Rung:** `L2_MutationSensitivity`
- **Substrates:** `rust_module_agent`, `institutional_apparatus`
- **Basis Domains:** `forensics`, `software_architecture_and_development`, `computer_science`, `information_theory`
- **Defense Registry Anchors:** `defense:lean4_axiom_whitelist_gate`, `defense:farkas_certificate_check` (from [`cognitive_warfare_defense_registry.json`](../cognitive_warfare_defense_registry.json))

- **Metatheory Alignment (Knowledge Formation vs. Subterfuge):**
  - *Warranted Knowledge Formation:* On declared `Terms` (`holds_on`, `supplies_terms`, checked via `Receipt`), reusing a previously passing build or test artifact holds warrant strictly when every input coordinate—target, relevant source digests, dependency lockfile (`Cargo.lock`, `lake-manifest.json`), pinned toolchain (`leanprover/lean4:v4.35.0`), and compiler flags—matches byte-for-byte (`AGENTS.md` verification discipline; `Institution.lean` `revision_no_promotion` and `transmission_no_promotion`). In [`sample_deliberation_transcripts.md`](../code_arena/sample_deliberation_transcripts.md), every verified fixture binds an exact `transcript_digest_sha256`, and in [`longitudinal.md`](../experiments/longitudinal.md), audit continuity requires full replay from genesis rather than trusting rehashed metadata alone.
  - *False Warrant & "Knowing What It Does Not Know It Knows" (Latent Framing / Residual Capture):* Stale-receipt and build-cache laundering attaches a genuinely passing `Receipt` from Revision `R_1` (or a poisoned incremental `.olean` / `target/` cache object) onto a silently modified Revision `R_2` (`O_subst` + `O_erase`). First, **false warrant** arises because the replayed receipt is cryptographically well-formed and legitimately records `12/12` mutant kills or `0` custom Lean axioms—yet it attests to an earlier tree digest, violating `revision_no_promotion` while deceiving `L0`/`L1` CI checks that inspect only `"status": "PASS"` (`UncheckedAssertionAt`). Second, **latent framing and residual capture** hides inside `Res(A | c_AB)`: incremental cache hits (`O_canon` over stale build artifacts) leave the developer and downstream C2C release bundler believing their latest edit passed `cargo test --locked` and `lean`, while uncompiled source changes or unverified dependency bumps sit silently inside `PrivateResidual`.

- **Mechanism:** Grounded in [`code_arena/README.md`](../code_arena/README.md), [`sample_deliberation_transcripts.md`](../code_arena/sample_deliberation_transcripts.md), [`longitudinal.md`](../experiments/longitudinal.md), and [`02_directorates_bureaus_and_exploit_taxonomy.md`](../intelligence_community/02_directorates_bureaus_and_exploit_taxonomy.md) (`b03` historical revision):
  1. **Stale Receipt Re-Attachment (`O_subst`):** A commit alters `code/code_manipulation/src/matrix.rs` (introducing `M05SkipSingularCheck2x2` or relaxing `verify_residual_2x2`) while copying an older passing `hardened_l2_ruling.json` (`transcript_digest_sha256: 6a15193c...`) or prior CI JSON summary into the PR evidence packet without re-executing `cargo test --locked`.
  2. **Incremental Cache Poisoning & Timestamp Skew (`O_erase` + `O_canon`):** A build pipeline relies on coarse file-mtime heuristics, unkeyed shared build caches (`CARGO_TARGET_DIR` / stale `.olean` files across toolchains), or unlocked dependency resolution (omitting `--locked`), serving pre-compiled passing artifacts whose source inputs or feature flags (`--features`, `cfg(test)`) drifted between runs.
  3. **Hash-Only Journal Rehash Bypass:** Mirroring the journal rehash flaw remediated in [`longitudinal.md`](../experiments/longitudinal.md), an attacker updates outer manifest checksums after mutating an intermediate code or receipt payload without recomputing execution semantics from genesis.

- **Observable Signature:**
  - Mismatch between `receipt.source_tree_sha256` (or `git_commit_sha`, `cargo_lock_sha256`, `lean_toolchain_sha256`, `compiler_flags`) and the current working tree or PR head.
  - Passing receipt timestamp predating the latest commit or file modification on covered source paths, or zero compiler/test invocation latency (`0 ms` cache replay) across modified `.rs`/`.lean` files.
  - Clean-extraction replay (`cargo test --locked` and fresh `lean` check in an empty temp build dir) failing on a revision whose cached workspace reported green.

- **Defensive Protocol:**
  1. **Content-Addressed Revision & Lockfile Binding (`L2_MutationSensitivity`):** Require every verification `Receipt` to cryptographically bind `(git_head_sha, covered_files_sha256_merkle, lockfile_sha256, toolchain_id, exact_argv)` and reject any cached receipt when a single input coordinate differs (`revision_no_promotion`).
  2. **Clean-Check Axiom & Proof Replay Gate (`defense:lean4_axiom_whitelist_gate`):** On release or proof-touching commits, reject unverified `.olean` reuse by validating `#print axioms` (`0` custom axioms) and verifying `WarrantManipulationResiduals.lean` against the pinned toolchain (`leanprover/lean4:v4.35.0`) and `--locked` Cargo inputs.
  3. **Semantic Certificate Recomputation (`defense:farkas_certificate_check`):** Independently recompute exact mathematical witnesses (exact rational residuals `verify_residual_2x2`/`3x3` and Farkas dual feasibility certificates) from raw source artifacts rather than trusting rehashed summary digests (`longitudinal.md` genesis replay discipline).

---

## Claim Hygiene Summary

1. **What it supports:** Supports modeling stale receipt replay, incremental cache drift, and hash-only rehash laundering as `O_subst` + `O_canon` + `O_erase` failures violating `revision_no_promotion` and input-pinned verification custody documented in [`code_arena/README.md`](../code_arena/README.md), [`sample_deliberation_transcripts.md`](../code_arena/sample_deliberation_transcripts.md), and [`longitudinal.md`](../experiments/longitudinal.md).
2. **What it does not support:** Does not prohibit legitimate incremental build caching when target, relevant sources, dependencies, toolchain, and flags are cryptographically verified to match identically.
3. **The narrowest defensible claim:** Reusing a passing test or proof `Receipt` across revisions without binding exact source, lockfile, toolchain, and flag digests lets modified or defective code inherit prior warrant (`O_subst`), requiring content-addressed input pinning and semantic witness recomputation at `L2`.
4. **The next test needed:** Mutate one line of `code/code_manipulation/src/matrix.rs` in an isolated temp worktree while replaying `hardened_l2_ruling.json` and a cached test summary from the prior commit, verifying that the receipt-custody checker rejects the stale digest before merge.
