# Omega First-Principles Review: Repair Plan

## 1. Stop Saying / Weaken These Claims

1. Stop saying "Q-continuum regime." Say "Q quarantine/frontier-probe protocol" until schemas and examples exist.
2. Stop saying or implying QM is derived. Say "finite realization spine with explicit nonclaims."
3. Stop saying self-improving problem solver. Say "ledger-assisted obstruction audit prototype."
4. Stop using product `Certificate` without an authority ceiling. Use `ProductCertificate` or `ScopedSurvivor`.
5. Stop treating clean diagnostics as authority. EPK explicitly refuses authority (`omega_epk/src/ledger.rs:75-88`).
6. Stop treating finite Meron/FSP scaffolds as general solutions.

## 2. Keep Saying / Defensible Claims

1. The repo has a finite primitive-difference quotient kernel.
2. The repo has exact finite trichotomy code.
3. The repo has a serious authority firewall.
4. The repo can produce obstruction ledgers.
5. EPK is a diagnostic for local-green/global-red verifier failure.
6. Q is a disciplined quarantine for frontier probes.
7. The best product wedge is obstruction audits for papers/plans/technical claims.

## 3. Define Next

1. Define `ClaimPacket`.
2. Define `ObstructionLedgerEntry`.
3. Define `RepairCandidate`.
4. Define `AuthorityCeiling`.
5. Define `ProductCertificate` distinct from `CertifiedAuthority`.
6. Define `QPacket` and `QReceipt`.

## 4. Implement Next

1. Add a report schema under `omega_engine/crates/omega_business_plan_analyzer`.
2. Add a paper-audit CLI skeleton that emits claim table, evidence spans, and obstruction rows.
3. Add a status vocabulary map across crates.
4. Add manifest emission: input hash, code version, command, output hash, authority ceiling.
5. Add ledger retrieval interface behind a feature flag.

## 5. Test Next

1. `cargo test -p omega_functional trichotomy`
2. `cargo test -p omega_epk ledger`
3. `cargo test -p omega_sweep_kernel terminalize`
4. `cargo test -p omega_prompt_packets`
5. Negative test: product certificate cannot become `CertifiedAuthority`.
6. Fixture: business plan with missing citations produces expected obstruction rows.
7. Fixture: repaired business plan reduces obstruction count.

## 6. Document Next

1. `omega_engine/crates/omega_contracts/src/omega-review` should become a maintained review set or be archived as dated.
2. Add `docs/status-vocabulary.md`.
3. Add `docs/product-nonclaims.md`.
4. Add `docs/q-quarantine.md`.
5. Add `docs/report-schema.md`.

## 7. Publish Next

1. Publish a narrow "Obstruction Audit" demo.
2. Publish one real sample report.
3. Publish one adversarial fake-certificate report.
4. Publish nonclaim page before product page.
5. Do not publish Q-continuum language as a product promise.

## 8. Experiments Needed

1. Ledger retrieval A/B experiment.
2. Paper sweeper claim extraction benchmark.
3. Business-plan repair benchmark.
4. Product certificate laundering tests.
5. Replay determinism tests.
6. User study for report usefulness.

## 9. Minimal Formalization Path

1. Build `PrimitiveAxiomatics`, `LocalGreenGlobalRedIII`, `Paper_Q`, `PaperAE004`, `PaperER003`, `PaperQF004`, `PaperQF005`.
2. Run `#print axioms` on primitive kernel, Q firewall, EPK nonpromotion, and PaperER003 terminalization.
3. Bind Rust report schema to Lean terms only where actual correspondence exists.
4. Record every theorem receipt in a manifest.
5. Downgrade any unbuilt theorem to `NEEDS_FORMALIZATION`.

## 10. Minimal Product Path

1. Product: Paste Text -> Obstruction Audit.
2. Inputs: Markdown only.
3. Outputs: claim table, evidence table, obstruction ledger, repair plan, nonclaim box, manifest.
4. Statuses: supported, missing evidence, underdefined, speculative, refused, scoped success.
5. Authority: always `diagnostic_only` until a real `CertifiedAuthority` bridge exists.

## 11. 7-Day Plan

1. Reconcile `CLAUDE.md` crate/member counts with Cargo metadata.
2. Rename/fence product `Certificate` language in docs.
3. Add `ObstructionLedgerEntry` JSON schema.
4. Add one paper-audit sample report.
5. Add one business-plan sample report.
6. Run targeted Rust tests for `omega_functional`, `omega_epk`, `omega_sweep_kernel`, and `omega_prompt_packets`.
7. Run targeted Lean builds for `PrimitiveAxiomatics`, `LocalGreenGlobalRedIII`, `Paper_Q`, and `PaperAE004`.

## 12. 30-Day Plan

1. Build a corpus of 25 paper/business-plan fixtures.
2. Implement report manifest emission.
3. Implement status vocabulary map and tests.
4. Add product-certificate laundering negative tests.
5. Implement ledger retrieval baseline.
6. Run A/B experiment with and without retrieval.
7. Publish a narrow demo and sample reports.

## 13. 90-Day Plan

1. Maintain 100-fixture benchmark corpus.
2. Produce reproducible improvement study for ledger-assisted audits.
3. Create a stable CLI and JSON schema.
4. Add web UI only after CLI reports are useful.
5. Tie selected report claims to Lean/Rust receipts.
6. Publish a technical paper on obstruction-audit products, not a grand theory.
7. Revisit Q only after q-packet schemas and three q-probe examples exist.
