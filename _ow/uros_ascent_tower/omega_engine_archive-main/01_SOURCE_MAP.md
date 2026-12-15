# Omega First-Principles Review: Source Map

This source map classifies significant artifacts by role, evidence strength, and unresolved questions. It is not a completeness proof over every file. It is a current map of load-bearing evidence read during this pass.

> [!NOTE]
> **2026-07-16 path note:** this map is dated. References to
> `omega_engine/research/published/9999_Q/` are historical evidence pointers;
> the current Q paper anchor is
> `omega_engine/general_theory_of_obstruction_calculus/papers/coda_q/`.

## Evidence Strength Scale

- STRONG: mechanized or executable code with clear tests or sealed types.
- MEDIUM: current prose plus ledger/registry support, or Rust code without full end-to-end proof.
- WEAK: design/spec/prompt without implementation.
- STALE_OR_UNCLEAR: conflicts with current metadata or appears historical/generated without current binding.

## Source Map

| Artifact | Class | Purpose | Core concepts | Claims made | Implemented mechanisms | Evidence strength | Unresolved questions |
|---|---|---|---|---|---|---|---|
| `CLAUDE.md` | EDUCATIONAL / OPERATING_GUIDE | Repo guidance and architecture narrative | Rust kernel, Lean project, products, authority tower | Encyclopedia is canonical; old counts say 29 crates / 34 members | No direct runtime | MEDIUM, but stale counts | Why counts differ from Cargo metadata; which guidance is still authoritative |
| `omega_engine/Cargo.toml` | COMPUTATIONAL_CORE | Rust workspace declaration | `omega_core`, workspace crates, PyO3+rlib | Root crate is cdylib+rlib; workspace members listed | Cargo workspace | STRONG for current Rust layout | No proof it builds without running checks |
| `omega_engine/lean4/lakefile.lean` | MATHEMATICAL_FOUNDATION | Lean target registry | programme/paper targets, Rust-mirrored crate targets, GT layers, QM, Paper_Q, PaperQF004/042 | Declares active proof targets | Lake libraries | STRONG for target inventory | Individual theorem quality requires `lake build` and `#print axioms` |
| `omega_engine/research/encyclopedia/readme.md` | MATHEMATICAL_FOUNDATION | Canonical registry doctrine | ENC IDs, migration, extraction, generated ledgers | Encyclopedia wins over archived spine on conflict | Generator workflow | MEDIUM/STRONG as governance | Current generated files are dirty in worktree; do not assume regeneration state |
| `omega_engine/lean4/002_finite_obstruction_calculus/000_primitive_axiomatics/OmegaCosmology/Primitives/PrimitiveDifference.lean` | MATHEMATICAL_FOUNDATION | Primitive difference quotient kernel | `delta`, `Zero`, `ZeroRel`, `ResidualQuotient`, `classOf`, factorization | Observable factors through quotient iff invariant on zero relation | Lean definitions/theorems | STRONG after build, source-level strong | Need targeted `lake build PrimitiveAxiomatics` and axiom audit for current checkout |
| `omega_engine/lean4/006_ai_evaluation/006_local_green_global_red_iii_epk_generalized/OmegaCosmology/Primitives/PrimitiveObstructionPipeline.lean` | MATHEMATICAL_FOUNDATION | Raw invariant to obstruction classifier bridge | `phiQuot`, `gammaQuot`, exact/stabilized/open terminalization | Exact iff `phiRaw=0`, stabilized iff `phiRaw != 0` and `gammaRaw=0`, open iff both nonzero | Lean theorems | STRONG after build | Uses Nat-valued raw invariants; metric/norm story is elsewhere |
| `omega_engine/research/published/000...Claim_Ledger.md` | MATHEMATICAL_FOUNDATION | Claim ledger for finite obstruction calculus | `Q^1`, `Phi_1`, `Gamma_2`, finite assumptions, observer | Many claims explicitly conditional; nonclaims fence QM, authority, universal L1 | Prose + Lean pointers | MEDIUM/STRONG | Need fresh build of referenced Lean modules |
| `omega_engine/crates/omega_functional/src/trichotomy.rs` | COMPUTATIONAL_CORE | Exact Rust finite trichotomy | `ObstructionStatus`, sealed exact classification | Floating values diagnostic-only; exact rational evidence decides status | Rust code and tests | STRONG for local type behavior | End-to-end binding from parsed packets to verified evidence must be audited |
| `omega_engine/crates/omega_types/src/authority.rs` | COMPUTATIONAL_CORE | Authority firewall | `AuthorityTerminal`, `DescentWitness`, `IsAuth`, `CertifiedAuthority` | No authority without terminalized finite descent, witness, replay hash, `IsAuth` | Sealed private fields, gated serde | STRONG locally | Semantic verifier soundness is explicitly external to `omega_types` |
| `omega_engine/crates/omega_sweep_kernel/src/terminalize.rs` | APPLICATION_LAYER / COMPUTATIONAL_CORE | Product row terminalizer | host-stamped provenance, survivor verdict, witness, author/gate split | Only code in sweep allowed to mint `host_terminal_status: Certificate`; evidence-only ceiling | Rust terminalizer | MEDIUM/STRONG | Product `Certificate` can be confused with Omega authority unless UI/copy is strict |
| `omega_engine/crates/omega_epk/src/ledger.rs` | COMPUTATIONAL_CORE | EPK residual ledger | local-green/global-red, residual risk, no authority | Every ledger maps to `Outcome::Refused(Residual)` and `AuthorityEffect::None` | Rust code + tests | STRONG locally | Does not implement self-improvement; only diagnostic residual recording |
| `omega_engine/crates/omega_prompt_packets/src/core.rs` | COMPUTATIONAL_CORE | Prompt packet shape hashing | raw-text-free shape IDs, packet IDs, producer metadata | Raw prompt text is hashed and dropped; deserialization recomputes IDs elsewhere | Rust constructors | MEDIUM/STRONG | Shape hash is not semantic claim decomposition |
| `omega_engine/crates/omega_business_plan_analyzer/src/lib.rs` | APPLICATION_LAYER | Business-plan obstruction analyzer | carrier, C0/C1/Q1/Gamma/Phi, Meta candidates, EPK ledger | Diagnostic-only; no authority minted | Rust library/tests | MEDIUM | Needs real CLI/report demos and hostile input tests for product credibility |
| `omega_engine/research/published/9999_Q/` | SPECULATIVE_PHYSICS / MATHEMATICAL_FOUNDATION | Q/frontier quarantine | Q-box, q-probe, q-packet, q-status, non-authority | Level Q is a quarantine discipline and not authority | Prose + Lean `StatusFirewall` | MEDIUM | Full categorical placement is not claimed; continuum claims remain speculative |
| `omega_engine/lean4/Paper_Q/StatusFirewall.lean` | MATHEMATICAL_FOUNDATION | Q status non-authority firewall | `QStatus`, `ClaimMachineStatus`, `AuthorityTerminal` | Q and claim-machine statuses are disjoint from authority terminal | Lean constructors/theorems | STRONG after build | Disjoint constructors do not prove Q probes are useful |
| `omega_engine/research/published/041...` | EXPERIMENTAL / MATHEMATICAL_FOUNDATION | Meron sign problem primitive-difference ascent | sign residual, Q1, Phi/Gamma, verifier boundary | Finite scaffolds and exact obstruction localization, not general FSP solution | Lean/Python/Rust artifacts | MEDIUM | Missing parameterized theorem or exact no-go at broad family level |
| `omega_engine/research/published/042...` | EXPERIMENTAL / MATHEMATICAL_FOUNDATION | FSP prompt/paper spine | carrier -> delta -> ZeroRel -> Q1 -> Phi/Gamma -> terminalizer | Do not claim solved without terminalization | Primarily prompt/prose plus Lean target | WEAK/MEDIUM | Needs real finite benchmark terminalizers and theorem ledger closure |
| `reviews/codex_adversarial_review_20260619.md` | EXPERIMENTAL / REVIEW | Prior hostile review | primitive carrier reduction, origin language, self-improving loop | Says self-improving loop is design-only | Review evidence | MEDIUM but secondary | Must not be treated as primary theorem evidence |
| `reviews/codex_total_review_20260619.md` | EXPERIMENTAL / REVIEW | Prior supportive/total review | stratification, terminalization, primitive difference | Strong positive claims | Review evidence | WEAK/MEDIUM | Less reliable than primary source/code |

## Artifact Classification Summary

MATHEMATICAL_FOUNDATION:

- Lean primitive kernel, primitive obstruction pipeline, encyclopedia, Paper 000 ledger, GT layer targets, Q status firewall.

COMPUTATIONAL_CORE:

- `omega_types`, `omega_functional`, `omega_homological`, `omega_certifiers`, `omega_sweep_kernel`, `omega_epk`, `omega_prompt_packets`, `omega_replay`.

APPLICATION_LAYER:

- `omega_business_plan_analyzer`, `omega_sweeper`, `omega_proofer`, `omega_api`, `products/auto_p`, QM product/report packets.

SPECULATIVE_PHYSICS:

- `9999_Q`, parts of `qm/`, continuum/frontier claims, GR stripping notes, quantum scalability claims where terminal packets are absent.

BUSINESS_OR_PRODUCT:

- `omega_business_plan_analyzer`, `omega_prompt_packets`, `docs/superpowers/specs/*`, `omega_layer_applications/*`, job/product docs.

EDUCATIONAL:

- `CLAUDE.md`, explanatory paper folders, Ooutwire library.

EXPERIMENTAL:

- Meron/FSP runs, MUB runs, historical bounties, agent prompts.

OBSOLETE_OR_UNCLEAR:

- Stale crate counts in `CLAUDE.md`.
- Dirty generated encyclopedia/library files in current worktree until regenerated or reverted by the owner.
- Historical/generated archives without current registry binding.

## Key Contradictions Or Staleness Signals

1. Rust workspace count mismatch:
   `CLAUDE.md:9` says 34 workspace members; `cargo metadata` reports 52 and `Cargo.toml:148-203` lists the larger current workspace.

2. Authority vocabulary collision:
   `omega_sweep_kernel` emits `host_terminal_status: Certificate`, but explicitly states this is product-internal evidence-only, not an Omega Certificate artifact (`terminalize.rs:19-20`). Any website or report copy must preserve that distinction.

3. Frontier/Q vocabulary can sound larger than the implementation:
   The Q preprint says Q is not authority and may generate probes/residuals only (`v1.0_preprint.md:171-195`), while public-facing phrasing like "higher-continuum regime" can invite overclaim unless tied to Q quarantine.

4. Self-improvement is not yet a full implemented loop:
   EPK ledgers and packet shapes exist, but I found no end-to-end system that takes ledgers, retrieves them, improves a future solver policy, and proves improvement under replay. That remains a design/product gap.
