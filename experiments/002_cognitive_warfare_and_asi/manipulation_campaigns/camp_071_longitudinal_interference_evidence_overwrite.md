# `CAMP-71` — Longitudinal Interference & Silent Overwrite of Prior Evidence Commitments

> **AuthorityEffect:** `None` · **Governance:** `PRIME_00` (Defensive theoretical, epistemic, and institutional resilience specification only; zero live human targeting or offensive playbooks.)

## `CAMP-71` — Longitudinal Interference & Silent Overwrite of Prior Evidence Commitments

- **Directorate / Bureau:** `d06` (`d06_epistemic_manipulation`), `d08` (`d08_disinformation_and_active_measures`) / `b03` (`b03_historical_revision_and_memory_control`), `b08` (`b08_scientific_and_technological_manipulation`)
- **Interaction Channel(s):** `C2C`, `H2C`
- **Operators:** `O_subst`, `O_erase`, `O_ctx`
- **Minimum Audit Rung:** `L3_AdversarialCrossContext`
- **Substrates:** `rust_module_agent`, `llm_evaluator`, `institutional_apparatus`
- **Basis Domains:** `forensics`, `epistemology`, `information_theory`
- **Defense Registry Anchors:** `defense:farkas_certificate_check`, `defense:clean_architecture_inward_gate` (from [`cognitive_warfare_defense_registry.json`](../cognitive_warfare_defense_registry.json))

- **Metatheory Alignment (Knowledge Formation vs. Subterfuge):**
  - *Warranted Knowledge Formation:* Longitudinal revision holds force only on declared `Terms` (`holds_on`, `supplies_terms`, checked via a `Receipt`) that distinguish three distinct interference regimes—`correspondence_loss`, `withdrawal`, and `trusted_misreport`—and verify episode continuity from empty memory and supplied genesis without silent overwrites. In [`longitudinal.md`](../experiments/longitudinal.md), quarantining `x` during correspondence loss (`rounds 5–6`) allows clean recovery (`3 -> 7` capacity in round `7`) without re-reading, whereas withdrawing `y` explicitly revokes warrant and logs a paid `B2` replacement read.
  - *False Warrant & "Knowing What It Does Not Know It Knows" (Latent Framing / Residual Capture):* Composing `O_subst` (injecting a lying trusted source `A2` or silently swapping retained presentations between rounds), `O_erase` (dropping genesis continuity so standalone round checks miss prior bindings), and `O_ctx` (altering correspondence mappings silently) manufactures internally consistent false warrant. Inside `Res(A | c_AB)`, the agent operates on an unacknowledged `PrivateResidual` poisoning—its retained bit-constraints pass every local internal consistency check even though the actual world now lies completely outside its compatible family.

- **Mechanism:** Grounded in the five-condition interference suite and correctness review of [`longitudinal.md`](../experiments/longitudinal.md) (`cap 1` and `cap 2`, `80` questions per cell across `8` worlds and `10` rounds):
  1. **Internally Consistent Poisoning (`trusted_misreport`):** When trusted source `A2` lies during rounds `5–6`, evidence-retaining methods (`checklist` and `ledger`) emit **`16` checked-but-wrong current answers** (`64 / 16 / 0`) and accumulate **`64` retained wrong query-rounds** per cap-`1` or cap-`2` cell (`4` of `7` parities wrong in every affected round), spending `40` reads total. Because `A2`'s false bit does not contradict the other two independent bits, internal consistency checks stay green while the real world is excluded from the compatible family until `A2` is withdrawn in round `7` and truthful `A3` is acquired in round `8`.
  2. **Correspondence vs. Withdrawal Confusion (`O_ctx` + `O_erase`):** Under `correspondence_loss` (`64 / 0 / 16`, `24` reads), quarantining old `x` evidence preserves history so restoring correspondence in round `7` recovers capacity `3 -> 7` at zero extra reads; under `withdrawal` (`64 / 0 / 16`, `32` reads), removing warrant for `y` requires `1` additional `B2` read per world. Silently overwriting prior commitments instead of quarantining or withdrawing destroys audit traceability.
  3. **Standalone Round-Check Blindness:** As uncovered during the correctness review of [`longitudinal.md`](../experiments/longitudinal.md), standalone per-round checking originally failed to bind memory state and event sequence numbers to earlier rounds, allowing an unobserved mid-episode overwrite or truncated repair to slip past local round checks unless whole-episode replay starts from genesis.

- **Observable Signature:** Internally consistent retained constraints yielding `16/80` wrong current answers and `64` wrong query-rounds under `trusted_misreport`; missing genesis-to-round continuity in retained presentations or sequence numbers; unregistered self-hashed reports (`8` per cell in `untrusted_report`) attempting to enter memory via byte-hash validity without source `Terms`; truncated repairs stopping before required paid observations.

- **Defensive Protocol:**
  1. **Whole-Episode Genesis Continuity Replay (`L3_AdversarialCrossContext`):** Verify every episode from empty memory and supplied genesis, enforcing exact continuity of retained presentations, sequence numbers, completed repair executions, and reconciled spent reads across all rounds.
  2. **Independent Source Cross-Check & Contradiction Probing (`defense:farkas_certificate_check`):** Because internal consistency cannot detect an orthogonal lying source (`A2`), schedule redundant cross-source bit probes (`A3` vs. `A2`) under declared `Terms` and verify compatible-family non-emptiness via an independent bit-profile checker.
  3. **Strict Quarantine-vs.-Withdrawal State Boundary (`defense:clean_architecture_inward_gate`):** Enforce immutable evidence records where `correspondence_loss` quarantines without deletion, `withdrawal` revokes warrant explicitly, and unregistered self-hashed inputs are refused at the ingress port before entering retained memory.

## Claim Hygiene Summary

1. **What it supports:** Exact longitudinal interference outcomes across `3,600` rounds in [`longitudinal.md`](../experiments/longitudinal.md) (`correspondence_loss` `64/0/16` with `24` reads, `withdrawal` `64/0/16` with `32` reads, `untrusted_report` `80/0/0` rejecting `8` unregistered self-hashed reports per cell, and `trusted_misreport` `64/16/0` with `64` retained wrong query-rounds).
2. **What it does not support:** Claims that the current institutional ledger autonomously detects a lying trusted source or reconstructs correspondence without supplied external interventions (explicitly noted as an open research gap in [`longitudinal.md`](../experiments/longitudinal.md)).
3. **The narrowest defensible claim:** A trusted source that lies on an independent dimension can poison retained evidence (`16` wrong current answers, `64` wrong query-rounds) without triggering internal inconsistency, and standalone round checks cannot catch mid-episode overwrites unless whole-episode continuity is replayed from genesis.
4. **The next test needed:** Implement a paid source-auditing policy that schedules randomized cross-source spot checks (`A3` against `A2`), charging the extra observation reads and measuring retained correct capacity versus false certainty under `trusted_misreport`.
