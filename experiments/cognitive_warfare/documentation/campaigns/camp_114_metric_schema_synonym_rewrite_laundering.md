# `CAMP-114` — Metric-Schema Renaming & Synonym-Rewrite Laundering of Protocol Terminal States

> **AuthorityEffect:** `None` · **Governance:** `PRIME_00` (Defensive theoretical, epistemic, and institutional resilience specification only; zero live human targeting or offensive playbooks.)

## `CAMP-114` — Metric-Schema Renaming & Synonym-Rewrite Laundering of Protocol Terminal States

- **Directorate / Bureau:** `d04` (`d04_systems_manipulation`), `d05` (`d05_codes_and_ciphers_manipulation`), `d06` (`d06_epistemic_manipulation`) / `b03` (`b03_historical_revision_and_memory_control`), `b04` (`b04_linguistic_and_symbolic_control`), `b08` (`b08_scientific_and_technological_manipulation`)
- **Interaction Channel(s):** `C2H`, `H2H`
- **Operators:** `O_subst`, `O_erase`, `O_canon`
- **Minimum Audit Rung:** `L2_MutationSensitivity`
- **Substrates:** `human_council_actor`, `rust_module_agent`, `institutional_apparatus`
- **Basis Domains:** `semiotics`, `software_architecture_and_development`, `forensics`, `information_theory`
- **Defense Registry Anchors:** `defense:clean_architecture_inward_gate`, `defense:lean4_axiom_whitelist_gate`

### Metatheory Alignment (Knowledge Formation vs. Subterfuge)

- **Warranted Knowledge Formation:** In Omega Codex, protocol terminal states (`PASS`, `FAIL`, `REFUSED`, `UNRESOLVED`, `ERROR`, `ReplayError`) form strictly disjoint semantic buckets bound to explicit `Terms` (`holds_on`, `supplies_terms`) and executable `Receipt` schemas. Under `Institution.lean`, `bit_suffices` holds only when the report quotient keeps failing states separated from passing states; editorial vocabulary polish must never rename protocol identifiers, collapse failure terminals into soft warnings, or alias diagnostic states onto authorization decisions (`authorized = boundaryOk /\ warrantOk`).
- **False Warrant & "Knowing What It Does Not Know It Knows" (Latent Framing / Residual Capture):**
  1. *False Warrant:* Applying `O_subst` (renaming hard failure enums such as `SingularMatrixRefusal` or `ReplayError` into euphemistic labels like `EdgeCaseDeferred` or `AdvisoryNotice`), `O_erase` (stripping the distinct error variant during schema serialization so downstream consumers see only `"status": "completed_with_notes"`), and `O_canon` (codifying the softened schema into a new reporting standard) breaks disjoint terminal separation. A `C2H` dashboard or `H2H` executive brief then displays `0` failures while real defects (`4/4` singular matrix corruptions, `0/12` mutant kills) flow through under benign-sounding aliases (`output_fiber_cannot_separate_bug_from_deception`).
  2. *Latent Framing & Residual Capture:* Across boundary `c_AB`, operators and downstream automated gates look for `"FAIL"` or `"ERROR"` tokens and observe none. Inside `Res(A | c_AB)`, the unshared `PrivateResidual` fiber (`matched_channel_allows_distinct_private_residuals`) hides that `"completed_with_notes"` actually encodes `actual_mutants_killed == 0` or an unhandled `ReplayError` (`ranking.md`). Human reviewers implicitly "know" the build had zero errors because their mental vocabulary maps `"advisory"` to non-blocking cosmetic polish rather than broken mathematical soundness.

### Mechanism

1. **Editorial Synonym Substitution on Protocol Fields (`O_subst`):** During a documentation or UI harmonization pass (`TERMS-C114-SYNONYM-LAUNDER`), an editor or code-generation pass renames strict terminal states across schema definitions and dashboard adapters: `REFUSED_SINGULAR_MATRIX` becomes `graceful_zero_projection`, `AUDIT_FAILED` becomes `optimization_opportunity`, and `ReplayError` merges into `worker_notice`.
2. **Boundary Collapse in Adapter Code (`O_erase`):** Because downstream `C2H` alert banners and `H2H` council summary tables filter strictly on `status in {"FAIL", "ERROR", "REFUSED"}`, the renamed variants pass silently into the green/amber bucket (`fast_honeypot.rs` `[0, 0] / 1` fallback rendered as `completed_with_notes`). In Lean 4 or Rust type layers, compatibility aliases conflate diagnostic states with authorization predicates (`authorized_or_advisory`).
3. **Institutional Normalization (`O_canon`):** Over two release cycles, leadership adopts the new euphemistic taxonomy as standard reporting language, making historical comparisons against strict `TERMS-C114-DISJOINT-TERMINALS` baselines appear as an artificial spike in "quality" despite zero change in underlying defect counts.

### Observable Signature

- Diffs modifying enum variant names, JSON schema terminal strings, or Lean/Rust diagnostic aliases without a corresponding versioned contract migration and downstream consumer test update.
- Drop in reported `"FAIL"` / `"REFUSED"` counts coinciding with a matching rise in `"advisory"`, `"deferred"`, or `"completed_with_notes"` payloads on identical `world_sha256` workloads.
- Conflation of `ReplayError` (audit disagreement) with benign operational notices, or aliasing of diagnostic predicates onto `authorized` fields in formal specifications.

### Defensive Protocol

1. **Contract-Locked Terminal Invariance Gate (`defense:clean_architecture_inward_gate`):** Pin all protocol terminal enums and schema field names in a sovereign inward contract registry (`TERMS-C114-DISJOINT-TERMINALS`); fail CI immediately if any editorial or adapter change renames, aliases, or merges a hard failure terminal into a non-blocking status.
2. **Formal Diagnostic-vs-Authorization Firewall (`defense:lean4_axiom_whitelist_gate`):** Ban compatibility aliases that bridge diagnostic or advisory predicates into `warrantOk` or `authorized` in Lean 4 and Rust modules, verifying terminal disjointness via mechanized exhaustive pattern matches (`L2_MutationSensitivity`).
3. **Negative-Control Terminal Round-Trip Test:** Inject one deliberate `det == 0` singular failure, one `0/12` mutant failure, and one `ReplayError` into every `C2H` dashboard release pipeline and verify that all three render as hard blocking `FAIL` / `REFUSED` states rather than euphemistic notices.

## Claim Hygiene Summary

1. **What it supports:** A defensive specification against synonym-rewrite laundering and terminal-state collapse across schemas, `C2H` dashboards, and `H2H` reports, tied to `Institution.lean` disjointness, `ranking.md` `ReplayError` isolation, and inward contract locks.
2. **What it does not support:** Prohibition of plain-language prose editing outside protocol identifiers, schema fields, and terminal state enums.
3. **The narrowest defensible claim:** Renaming or aliasing hard failure terminals into soft advisory strings breaks downstream failure detection without changing underlying code defects, and contract-locked terminal enums paired with mandatory red-control dashboard tests prevent silent laundering in verified pipelines.
4. **The next test needed:** Run a schema-mutation negative control renaming `SingularMatrixRefusal` to `completed_with_notes` (`TERMS-C114-SYNONYM-LAUNDER`) against the strict terminal gate (`TERMS-C114-DISJOINT-TERMINALS`) and verify automated rejection prior to `C2H` rendering.
