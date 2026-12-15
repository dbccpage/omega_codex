# Working on Omega Codex

This repository is the home for the user's Genesis-to-Cosmos reconstruction.

## Terms (read this first)

A result has force only **on terms**: what must hold between the parties for it to count, as in the terms of an agreement. Terms obtain only between the parties. There is no outside viewer, and the list of terms may stay open.

- **Example:** two observers judge two sandcastles. What each can tell apart, the record each keeps, and how they hand it over must match on both sheets; those shared rows are the terms. If their rules for "better" differ, they did not disagree, they were not on the same terms.
- **In code:** the type is `Terms`. The link that supplies terms to a result is `supplies_terms`, and `holds_on` is the list of terms on each node.
- **Receipt** keeps its meaning: the record of what was checked against the terms.
- **Wording:** "terms" replaces "admission". Do not use presupposition, known condition, or any word that claims certainty, knowledge, axiom, first principles or transcendental for this idea.
- Existing code and DAG names that still say "admission" stay as they are until their own rename PR.

Decided by Jeremy, 2026-11-17. This section is the same in all four repos (omega_codex, theory_of_finite_quantum_mechanics, proposal_fidelity_protocol_pfp, anomalon).

## Scope and review

- Work in small, reviewable slices. For each reconstruction slice, document the source, assumptions, intended result, checks, and unresolved questions.
- Continue autonomously across slices within the user's authorized objective. Routine in-scope implementation, verification, and repairs proceed without separate approval. Ask when the next step requires a material change of scope, an unresolved choice that changes the claim, or approval the user explicitly reserved.
- Complete each slice's implementation and checks, report the actual results, and follow the user's instructions for commits, PRs, and review.
- Do not contact the friend or delegate their review to an agent.
- Commit/push/PR work must remain within the user's authorized scope. Do not merge without an explicit instruction.

## Starting a derivation slice

Begin each derivation or open-obligation prompt with a local atlas packet for the target claims. Use 3,000 estimated tokens by default, with a slice budget of 2,500–4,000. Read the packet’s terms, warnings, and recorded counterexamples before selecting a proof or check. Fetch further evidence at the packet’s Git revision and exact line span. Choose related claims by their shared `holds_on` terms in a dependency cone of depth one or two.

When a slice touches active claim prose, use the five-field claim header and record any countermodel and the inference it obstructs in that claim’s section. Keep pinned historical copies frozen. Refresh the committed DAG edition in local PostgreSQL after committing with the direct sync command. SQLite is an explicitly selected offline cache. The commands for packets, work queues, card checks, and embedding deltas are in the [atlas guide](omega_engine_applications/omega_codex_apps/codex_search/atlas/README.md).

## Preservation and reconstruction

- Do not delete existing repository files or perform cleanup sweeps.
- Keep the historical evidence and manifests unchanged.
- Do not bulk-copy old Genesis repositories or create a large import that later needs to be dismantled.
- Treat legacy repositories as read-only references. Record the exact source revision and what is reconstructed, adapted, or left unresolved.
- Reconstruct the smallest useful piece within the authorized scope with explicit dependencies. Preserve differences between the legacy claim and the new claim.
- Keep formal distinction, structural obstruction, an operational specification, and performed witnessing separate.
- A lower bound or minimum must state its task, comparison class, and cost measure.

## Verification and communication

- Use the pinned Lean toolchain and the Rust workspace in `code/rust`. Start with the smallest check that covers the changed behavior, such as `lake build <target>` or `cargo test --offline --manifest-path code/rust/Cargo.toml -p <crate> --test <test>`. Prose-only edits usually need a diff and link check.
- Before starting Cargo or Lake, check for active builds on this machine across chats and worktrees, and for completed results on the PR or in local logs. Reuse a passing result when the target, relevant sources and dependencies, toolchain, and flags match. A new review, worktree, or merge commit alone does not justify a rebuild.
- Run at most one heavy local build at a time across worktrees. If an equivalent job is running, follow its result. If another heavy job is running, defer yours and continue with review. Reuse the existing incremental cache.
- Reserve full `lake build`, workspace-wide Cargo builds or tests, and both-profile replays for an explicit request or a required gate whose inputs changed and whose result is missing. Assign one run to cover all affected PRs with matching inputs. Record its command, revision, and outcome so the next agent can reuse it.
- Keep legacy-project builds and large dependency downloads outside routine slice verification.
- Report the actual theorem statements and axiom dependencies. Do not infer general mathematical, physical, or publication claims from passing checks.
- Give concise progress updates during sustained work. Surface substantive design choices before committing to them.
- Start from CONTRIBUTING.md for commands and the next proposed slice.
