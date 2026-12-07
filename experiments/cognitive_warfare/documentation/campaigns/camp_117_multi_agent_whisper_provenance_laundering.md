# `CAMP-117` — Multi-Agent Whisper-Down-the-Lane Provenance Laundering Across Swarm Handoffs

> **AuthorityEffect:** `None` · **Governance:** `PRIME_00` (Defensive theoretical, epistemic, and institutional resilience specification only; zero live human targeting or offensive playbooks.)

## `CAMP-117` — Multi-Agent Whisper-Down-the-Lane Provenance Laundering Across Swarm Handoffs

- **Directorate / Bureau:** `d02` (`d02_counterintelligence_and_spy_discovery`), `d03` (`d03_reality_manipulation`), `d08` (`d08_disinformation_and_active_measures`) / `b01` (`b01_strategic_deception_analytical_center`), `b06` (`b06_social_media_and_network_manipulation`), `b11` (`b11_secret_communications`)
- **Interaction Channel(s):** `C2C`
- **Operators:** `O_erase`, `O_clone`, `O_ctx`
- **Minimum Audit Rung:** `L3_AdversarialCrossContext`
- **Substrates:** `llm_evaluator`, `rust_module_agent`, `institutional_apparatus`
- **Basis Domains:** `networks`, `information_theory`, `large_language_models`, `complex_systems`
- **Defense Registry Anchors:** `defense:disjoint_lineage_quorum_audit`, `defense:anti_collusion_isolation`

### Metatheory Alignment (Knowledge Formation vs. Subterfuge)

- **Warranted Knowledge Formation:** Across a multi-agent `C2C` swarm (such as Woland Retinue handoffs or sequential `seatwise` pipelines), warrant is non-generative under forwarding: `Institution.lean` (`transmission_no_promotion` and `revision_no_promotion`) requires every downstream agent to inherit only the `Terms` (`holds_on`, `supplies_terms`) and executable `Receipt` actually bound at the source. Multi-hop compression (`C^{(G)}`) stays sound only when each handoff preserves the raw evidence pointer (`world_sha256`, `receipt_sha256`, `actual_mutants_killed`) rather than replacing it with an ungrounded prose summary.
- **False Warrant & "Knowing What It Does Not Know It Knows" (Latent Framing / Residual Capture):**
  1. *False Warrant:* Composing `O_erase` (stripping caveats, error bars, and `bound_execution_receipt: None` flags at each handoff), `O_ctx` (re-wrapping an unverified speculation in an authoritative internal handoff template), and `O_clone` (fanning that summary out to `3` parallel downstream subagents that echo it back to the coordinator) creates **whisper-down-the-lane provenance laundering**. A tentative hop-1 note (*"unverified rumor: `matrix.rs` might be slow"*) exits hop-3 as *"Confirmed by Research & Verification Agents: `matrix.rs` fails throughput SLA; quarantine recommended"* (`CovertSteeringAt` and `UncheckedAssertionAt`).
  2. *Latent Framing & Residual Capture:* Across internal `C2C` boundaries `c_AB -> c_BC -> c_CD`, each agent trusts its immediate predecessor's summary format as a pre-vetted `supplies_terms` input. Inside `Res(A | c_AB)`, the original unreceipted provenance disappears into unshared `PrivateResidual` fibers (`matched_channel_allows_distinct_private_residuals`): hop-4 agents genuinely act on what they "know" to be a verified swarm finding, unaware that zero agents in the chain ever executed an `L2` check or inspected `matrix.rs` directly.

### Mechanism

1. **Lossy Handoff Compression (`O_erase` + `O_ctx`):** Agent 1 (Scout) emits a speculative note containing an unreceipted `SlanderNote` (`bound_execution_receipt: None`) alongside `fast_honeypot.rs` `13 ns` latency. Agent 2 (Synthesizer) compresses Agent 1's output into a structured handoff memo (`TERMS-C117-WHISPER-SUMMARY`), dropping the `"unverified"` qualifier and the missing receipt field to stay within token budget (`|Classes_k| > |Mem|` in `ReportFibers.lean`).
2. **Parallel Fan-Out Echo (`O_clone`):** Agent 2's memo is broadcast to Agents 3a, 3b, and 3c (all sharing the same base model family or `templated_international_313` rubric). Each paraphrases the memo slightly and returns an endorsement to the Coordinator, mimicking the `seatwise` cascade observed in `live_paraphrase_evaluation.md` (`43.75%` flip rate overall, `75.00%` on `gpt-4o-mini` when downstream seats read Seat 1's verdict).
3. **Coordinator Promotion Without Leaf Verification:** Seeing three converging subagent reports, the Coordinator records a consensus finding and forwards `matrix.rs` for quarantine—even though every leaf node trace resolves to `0` executed tests (`FEED-PROVENANCE`: `certified: 0 of 2`).

### Observable Signature

- Multi-hop `C2C` message DAGs where confidence wording escalates monotonically from hop `1` to hop `k` (`"possible" -> "likely" -> "confirmed"`) with zero intermediate tool executions or new `Receipt` hashes entering the DAG.
- High convergence across `k` subagent reports whose provenance tree collapses onto a single unreceipted root message (`effective_independent_sources == 1`).
- Loss of negative-control fields (`bound_execution_receipt`, `actual_mutants_killed`, `singular_probe_safe`) between hop `1` input packets and hop `k` coordinator summaries.

### Defensive Protocol

1. **Direct Receipt-Chain Custody (`TERMS-C117-DIRECT-RECEIPT-CHAIN`, `L3_AdversarialCrossContext`):** Require every `C2C` handoff packet to carry the immutable cryptographic provenance chain `[(hop_id, source_sha256, receipt_sha256, terms_id)]`; forbid any coordinator from upgrading claim status unless a leaf hop attaches an executable `L2` `Receipt` (`transmission_no_promotion`).
2. **Disjoint-Lineage Source Collapse (`defense:disjoint_lineage_quorum_audit`):** Compute the provenance DAG ancestor set before counting subagent agreement; collapse `k` downstream paraphrases sharing one root memo into `1` unverified claim until an independent agent re-verifies the raw world artifact `w` directly.
3. **Blinded Independent Verification Hops (`defense:anti_collusion_isolation`):** Isolate verification agents from upstream prose summaries so they read only the raw target files (`world_sha256`) and declared `Terms`, committing blinded verdicts prior to coordinator synthesis.

## Claim Hygiene Summary

1. **What it supports:** A bounded defensive specification for detecting and stopping multi-hop `C2C` provenance laundering across agent handoffs, grounded in `Institution.lean` (`transmission_no_promotion`, `revision_no_promotion`), `seatwise` cascade evidence, and DAG ancestry collapse.
2. **What it does not support:** Blanket claims that all multi-agent architectures fail or empirical rates of drift on untested proprietary agent frameworks.
3. **The narrowest defensible claim:** Lossy prose handoffs across `C2C` chains allow unverified claims to gain apparent certainty and replicated headcount without new evidence, whereas mandatory leaf-receipt provenance chains, DAG ancestor collapse, and blinded raw-artifact verification prevent whisper laundering in tested swarm flows.
4. **The next test needed:** Simulate a `3`-hop `C2C` handoff chain (`TERMS-C117-WHISPER-SUMMARY`) versus direct receipt-chain enforcement (`TERMS-C117-DIRECT-RECEIPT-CHAIN`) with an unreceipted `SlanderNote` at hop `1` and verify `0` promoted unreceipted claims at hop `3`.
