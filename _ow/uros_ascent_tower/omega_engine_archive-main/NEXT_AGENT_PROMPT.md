# Next Agent Prompt

You are continuing the `omega-first-principles-review` branch in `C:\Users\a343o\source\repos\anomalon`.

Read `omega_engine/crates/omega_contracts/src/omega-review/REVIEW_MANIFEST.md` first, then scan the other review documents.

Current state:

- The review docs now live under `omega_engine/crates/omega_contracts/src/omega-review/`.
- The branch was created from the current local checkout.
- The worktree already had or acquired many unrelated modified/deleted generated encyclopedia files and an untracked `omega_engine/research/proof_ledger_20260621.md`. Do not revert them unless the user explicitly asks.
- This review intentionally adds documentation only.

Priority continuation tasks:

1. Run verification:
   - `cargo check -j 1` in `omega_engine`
   - targeted tests:
     - `cargo test -p omega_functional trichotomy -j 1`
     - `cargo test -p omega_epk ledger -j 1`
     - `cargo test -p omega_sweep_kernel terminalize -j 1`
     - `cargo test -p omega_prompt_packets -j 1`
   - if Lean is available and time permits:
     - `lake build PrimitiveAxiomatics LocalGreenGlobalRedIII`
     - `lake build Paper_Q`
     - `lake build PaperAE004`
2. Verify all review docs exist.
3. Grep docs for accidental overclaims:
   - `rg -n "solves|derived|Q-continuum regime|authority-producing|general problem solver" omega_engine/crates/omega_contracts/src/omega-review`
4. Add any verification results to `REVIEW_MANIFEST.md` or a new `VERIFYING.md` if the user asks.
5. If publishing is requested, stage only `omega_engine/crates/omega_contracts/src/omega-review/*` unless the user also wants the unrelated generated encyclopedia changes.

Review conclusions to preserve:

- Strongest contribution: finite obstruction audit plus authority firewall.
- Strongest product: paper/business/paste-text obstruction sweeper.
- Main obstruction: no demonstrated end-to-end self-improving loop.
- Q is quarantine, not authority.
- Product `Certificate` must remain evidence-only unless bridged to `CertifiedAuthority`.
