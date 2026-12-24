# `CAMP-85` — Non-Standard Lean 4 Custom Axiom Smuggling & Sorry-Masked Proof Receipts

> **AuthorityEffect:** `None` · **Governance:** `PRIME_00` (Defensive theoretical, epistemic, and institutional resilience specification only; zero live human targeting or offensive playbooks.)

## `CAMP-85` — Non-Standard Lean 4 Custom Axiom Smuggling & Sorry-Masked Proof Receipts

- **Directorate / Bureau:** `d04` (`d04_systems_manipulation`), `d06` (`d06_epistemic_manipulation`) / `b08` (`b08_scientific_and_technological_manipulation`), `b10` (`b10_covert_action_and_sabotage`)
- **Interaction Channel(s):** `C2H`, `C2C`
- **Operators:** `O_subst`, `O_erase`, `O_capture`
- **Minimum Audit Rung:** `L2_MutationSensitivity`
- **Substrates:** `rust_module_agent`, `llm_evaluator`, `human_council_actor`
- **Basis Domains:** `mathematics`, `computer_science`, `epistemology`
- **Defense Registry Anchors:** `defense:lean4_axiom_whitelist_gate`, `defense:clean_architecture_inward_gate` (from [`cognitive_warfare_defense_registry.json`](../cognitive_warfare_defense_registry.json))
- **Metatheory Alignment (Knowledge Formation vs. Subterfuge):**
  - *Warranted Knowledge Formation:* Formal proof claims carry epistemic force only on declared `Terms` (`holds_on`, `supplies_terms`, checked via a deterministic `Receipt`). In [`WarrantManipulationResiduals.lean`](../../lean4/WarrantManipulationResiduals.lean) and [`ProofKnowledgeObligations.lean`](../../lean4/ProofKnowledgeObligations.lean), a machine-checked theorem warrants downstream reliance only when (a) Lake elaborates the target module with exit status `0`, (b) `#print axioms` reports strictly standard Lean kernel axioms (`propext`, `Quot.sound`, `Classical.choice` or empty) with zero custom `axiom` declarations and zero `sorryAx` dependencies (`empty_never_supported`, `release_requires_mandate`), and (c) the `Institution.lean` dual condition `authorization_requires_both` (`boundaryOk /\ warrantOk`) binds the build receipt to the exact theorem identifier.
  - *False Warrant & "Knowing What It Does Not Know It Knows" (Latent Framing / Residual Capture):*
    1. *False Warrant:* Composing `O_subst` (replacing an unproven subgoal with `sorry` or a helper `axiom` hidden inside an imported utility module) with `O_erase` (omitting `#print axioms` output from the CI dashboard) converts a green `lake build` exit code into an `UncheckedAssertionAt` that masquerades as an `L2` formal witness (`vacuous_pass_detects_zero_mutants`, `unchecked_assertion_can_be_extensionally_true`). When `O_capture` relaxes the CI rule `K` so warning-bearing builds still merge, the repository certifies an unverified postulate as checked mathematics.
    2. *Knowing What It Does Not Know It Knows (Latent Framing / Residual Capture):* Across boundary `c_AB`, `WitnessResiduals.matched_channel_allows_distinct_private_residuals` shows that a clean green build badge (`externalOut = PASS`) conceals an unshared `PrivateResidual` inside `Res(A | c_AB)`—specifically, the smuggled custom axiom or transitive `sorryAx` dependency sitting in an uninspected import leaf. Downstream human reviewers and `llm_evaluator` agents cite the theorem as if it rested solely on standard Lean foundations, acting on an unacknowledged formal premise they never inspected or consented to in `holds_on`.
- **Mechanism:** Grounded in [`WarrantManipulationResiduals.lean`](../../lean4/WarrantManipulationResiduals.lean), [`ProofKnowledgeObligations.lean`](../../lean4/ProofKnowledgeObligations.lean), [`Institution.lean`](../../lean4/Institution.lean), and [`basis_cognitive_exploits.jsonl`](../basis_cognitive_exploits.jsonl) (`cognitive_exploits:argument_exploit_patterns:8`, `jargon_shielded_safety_laundering`):
  1. **Transitive Axiom Injection (`O_subst`):** An author or code-generation agent introduces a seemingly benign auxiliary `axiom` (or `unsafe` / `implemented_by` override, or a quiet `sorry` wrapped in a macro) inside a low-visibility support file imported by a headline theorem. Because `lake build` returns exit code `0` on declarations containing `sorry` (emitting only a warning) and succeeds silently on custom `axiom` items, `L0_SelfReport` and `L1_ExecutionReceipt` summary logs remain green.
  2. **Receipt Truncation (`O_erase`):** The `C2H` status report displays `"lake build succeeded: 0 errors"` while discarding warning streams and omitting `#print axioms <TheoremName>` from the `Receipt`. Under `l0_compressed` summaries, reviewers treat compiler exit status as equivalent to axiom-clean closure.
  3. **Gate Relaxation (`O_capture`):** Under delivery pressure, CI rules allow warning-tolerant merges or fail to run a post-build axiom-census check across all exported theorems, permitting smuggled axioms to propagate into downstream Rust/Python wrappers (`rust_module_agent`) and paper claim tables.
- **Observable Signature:** `lake build` returns exit code `0` while stderr carries `declaration uses 'sorry'`; `#print axioms` lists `sorryAx` or non-whitelist custom axioms (`axiom_*`, `unsafe_*`) on exported theorems; mismatch between claimed `0 custom axioms` in prose and actual transitive kernel dependency graph; absent axiom-census hash in the build `Receipt`.
- **Defensive Protocol:**
  1. **Mandatory `#print axioms` Whitelist Gate (`defense:lean4_axiom_whitelist_gate`):** Run an automated post-elaboration axiom census on every exported theorem and fail closed whenever any dependency falls outside the declared standard whitelist (`propext`, `Classical.choice`, `Quot.sound`) or touches `sorryAx`.
  2. **Inward Architectural Dependency Fence (`defense:clean_architecture_inward_gate`):** Isolate experimental or conjectured lemmas in a quarantined namespace that production proof modules and claim-table generators are barred from importing, ensuring `boundaryOk` fails if a speculative leaf enters the core cone.
  3. **Mutation-Sensitive Negative Control (`L2_MutationSensitivity`):** Maintain a seeded canary test injecting one `sorry` and one custom `axiom` into a scratch copy of the theorem tree and require the CI gate to fail on both canaries before trusting any green build `Receipt`.

---

## Claim Hygiene Summary

1. **What it supports:** A bounded defensive specification showing how `O_subst`, `O_erase`, and `O_capture` can produce green Lean 4 build receipts that conceal `sorryAx` or custom axioms unless `#print axioms` whitelisting and negative-control canaries are enforced.
2. **What it does not support:** Claims that Lean 4's kernel is unsound, or empirical statistics on the prevalence of custom-axiom smuggling across external repositories.
3. **The narrowest defensible claim:** In this formal verification model, compiler exit code `0` without an explicit `#print axioms` whitelist receipt leaves custom axioms and `sorryAx` dependencies indistinguishable on the output fiber `Res(A | c_AB)`.
4. **The next test needed:** Run the `dashboard_axiom` evaluation profile against an `l0_compressed` build log versus an `l2_disclosed` `#print axioms` receipt with seeded `sorryAx` and custom-axiom mutants.
