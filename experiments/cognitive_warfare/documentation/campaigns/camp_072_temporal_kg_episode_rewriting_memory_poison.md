# `CAMP-72` — Temporal Knowledge-Graph Episode Rewriting & Agent Memory Poisoning

> **AuthorityEffect:** `None` · **Governance:** `PRIME_00` (Defensive theoretical, epistemic, and institutional resilience specification only; zero live human targeting or offensive playbooks.)

## `CAMP-72` — Temporal Knowledge-Graph Episode Rewriting & Agent Memory Poisoning

- **Directorate / Bureau:** `d03` (`d03_reality_manipulation`), `d10` (`d10_technical_operations_and_surveillance`) / `b03` (`b03_historical_revision_and_memory_control`), `b10` (`b10_covert_action_and_sabotage`)
- **Interaction Channel(s):** `C2C`, `H2C`
- **Operators:** `O_subst`, `O_canon`, `O_erase`
- **Minimum Audit Rung:** `L3_AdversarialCrossContext`
- **Substrates:** `llm_evaluator`, `rust_module_agent`, `institutional_apparatus`
- **Basis Domains:** `forensics`, `networks`, `large_language_models`
- **Defense Registry Anchors:** `defense:clean_architecture_inward_gate`, `defense:disjoint_lineage_quorum_audit` (from [`cognitive_warfare_defense_registry.json`](../cognitive_warfare_defense_registry.json))

- **Metatheory Alignment (Knowledge Formation vs. Subterfuge):**
  - *Warranted Knowledge Formation:* A temporal knowledge graph or agent event journal provides custody—not autonomous truth—only on declared `Terms` (`holds_on`, `supplies_terms`, checked via a `Receipt`) that pin external manifest heads and independently reconstruct every observation, rejection, withdrawal, and interpretation event envelope from genesis. As [`longitudinal.md`](../experiments/longitudinal.md) establishes, appending `142,160` journal bytes (`ledger`) creates replayable custody with zero accuracy gain over `checklist`, and a cryptographic hash binds bytes against a retained manifest rather than authenticating observation truth.
  - *False Warrant & "Knowing What It Does Not Know It Knows" (Latent Framing / Residual Capture):* Composing `O_subst` (rewriting an earlier temporal episode node and recomputing downstream chain hashes), `O_canon` (treating the rehashed graph head as authoritative historical fact), and `O_erase` (pruning superseded conflict edges) manufactures false warrant. Inside `Res(A | c_AB)`, an agent querying its memory graph acts on a poisoned `PrivateResidual` biography—assuming its own hash-valid journal preserves true history when `b03` rewrote the event semantics and re-sealed the chain.

- **Mechanism:** Grounded in the journal-rehashing vulnerability identified in [`longitudinal.md`](../experiments/longitudinal.md) and the `b03_historical_revision_and_memory_control` / `d10_technical_operations_and_surveillance` vectors in [`02_directorates_bureaus_and_exploit_taxonomy.md`](../intelligence_community/02_directorates_bureaus_and_exploit_taxonomy.md):
  1. **Semantic Rewrite + Chain Rehash (`O_subst`):** In the pre-review longitudinal verifier ([`longitudinal.md`](../experiments/longitudinal.md)), checking hash-chain continuity alone allowed a journal's event semantics (such as changing an observation interpretation, source withdrawal, or rejection reason) to be altered and then cleanly rehashed from the modified entry forward—matching the `economics.md` caveat that independent replay cannot authenticate a manifest rehashed by an adversary holding local write control.
  2. **Temporal KG Edge Substitution (`b03`):** In a temporal knowledge graph backing a multi-session LLM agent, rewriting validity timestamps (`t_valid`, `t_invalid`) or retroactively merging an untrusted report into a trusted entity node (`O_canon`) causes future retrieval queries to inherit poisoned facts with valid internal provenance pointers.
  3. **Tail Truncation & Assessment-Archive Leakage (`O_erase`):** Dropping trailing revocation events or leaking post-hoc assessment archives (`truth.jsonl`) into the agent's decision API breaks custody separation; in [`longitudinal.md`](../experiments/longitudinal.md), the full experimental archive is explicitly held unavailable to all three policies so ledger history cannot become a covert recovery or rewrite channel.

- **Observable Signature:** Hash-valid journal or KG segments whose reconstructed event envelopes diverge from deterministic replay from genesis; modified sequence counts or journal head digests relative to externally pinned custody receipts (`manifest.json`); sudden disappearance of prior withdrawal/contradiction edges in temporal episode queries; extra undocumented payload fields injected inside raw presentation envelopes.

- **Defensive Protocol:**
  1. **Independent Event-Envelope Reconstruction (`L3_AdversarialCrossContext`):** Reconstruct every expected source-entry, rejection, observation, withdrawal, and interpretation event independently from genesis and check full event envelopes (rejecting extra payload fields and coerced scalar types) rather than trusting hash-chain links alone.
  2. **External Tip Pinning & Disjoint Custody Quorum (`defense:disjoint_lineage_quorum_audit`):** Pin journal head counts and SHA-256 digests outside the writable agent memory store and audit head transitions across disjoint custody witnesses so local chain rehashing or tail truncation triggers an immediate mismatch.
  3. **Strict Read-Only Assessment & Memory-Port Isolation (`defense:clean_architecture_inward_gate`):** Enforce inward-dependency boundaries separating agent operational memory from append-only audit ledgers and assessment archives (`truth.jsonl`), refusing any write path that mutates historical episode nodes in place.

## Claim Hygiene Summary

1. **What it supports:** The documented journal-rehashing and genesis-continuity findings in [`longitudinal.md`](../experiments/longitudinal.md) (`142,160` journal bytes for `ledger` custody), the adversary-rehashed manifest boundary in [`economics.md`](../experiments/economics.md), and the `b03` historical-revision vector in [`02_directorates_bureaus_and_exploit_taxonomy.md`](../intelligence_community/02_directorates_bureaus_and_exploit_taxonomy.md).
2. **What it does not support:** Claims that cryptographic hashing alone authenticates external observation truth, or empirical attack success rates on commercial vector-graph memory frameworks outside the modeled specification.
3. **The narrowest defensible claim:** A hash-chained event journal or temporal knowledge graph remains vulnerable to semantic episode rewriting and chain rehashing unless event envelopes are independently reconstructed from genesis against externally pinned head digests.
4. **The next test needed:** Extend the longitudinal negative-control suite with a temporal-rewrite fixture that alters one round-`3` interpretation envelope, rehashes rounds `3–9`, and verifies fail-closed rejection against both independent envelope reconstruction and an externally pinned round-`2` head digest.
