# 010: DAG Sprint 4 — S4.3 completion: the four-node pilot

*Completes S4.3, whose intermediate result (declarations without bindings) was delivered in 009 / PR #2042 and reviewed GREEN-for-merge with the completion gate explicitly not passed. This record is the completion: nodes created, dependencies verified from the paper, bindings added, strict gate passed. AuthorityEffect: None. Both legacy ledgers preserved; the bridge folder is untouched.*

## 1. The nodes created

Four canonical v2 nodes, registered from the PO-000 paper and its claim ledger — the first paper-to-DAG registrations in the estate. Each carries a precise statement with hypotheses explicit, evidence artifacts with content hashes, revision 1, and its content hash. New identifiers DER-45001–45004 were allocated above the previous maximum (DER-44992).

| Node | Claim | Status carried | Evidence |
| --- | --- | --- | --- |
| DER-45001 | Q-DUAL — Theorem 5.10.C duality | `WRITTEN_PROOF_UNMECHANIZED` (new value, see §4) | paper §5.10.5 (content-pinned), ledger row |
| DER-45002 | Q-WITNESS — witness attains \|sin(2Jt)\| | `PYTHON_CHECKED` (new value) | paper §6.1, ledger row, `code/tests/test_optimal_observable.py` (content-pinned) |
| DER-45003 | Q-SAT — integral equals the error on the window | `PYTHON_CHECKED` | paper §6.1, ledger row, same test |
| DER-45004 | Q-PATH — two-edge path coefficients | `PYTHON_CHECKED` | paper §6.1.1, ledger row, same test |

Statements record their own limits in-line: Q-DUAL is a written proof, not mechanized, and mechanization is named in the statement as an outstanding obligation; the three computations are numerical checks (floating-point diagonalization), not exact-arithmetic certificates. Spine placement: DER-45001 → `B-GEO` (duality certificates), DER-45002–45004 → `B-PHYS`; layer `4_LOCAL_GLOBAL_AND_L1_GEOMETRY` for all four.

## 2. Dependencies, verified from the paper

Four `derives` edges, each grounded in the paper's text rather than in ordering:

- DER-45001 → DER-45002: §6.1 concludes via Theorem 5.10.C ("Theorem 5.10.C gives q₁₂(…)").
- DER-45002 → DER-45003: the saturation identity integrates the leakage rate against DER-45002's coefficient.
- DER-45002 → DER-45004: the path's first-edge coefficient is DER-45002's witness value.
- DER-45003 → DER-45004: §6.1.1 extends DER-45003's equality to the path ("the resulting integral is again 1 − cos(2Jt)… and it equals the error").

## 3. Gate and controls

- **Strict parser: exit 0.** All four claims `BOUND_VALIDATED`, evidence RECORDED for every binding (Q-DUAL's evidence reference is this record; the computations point at the test file), zero invalid bindings, zero unresolved pilot bindings, zero diagnostics, zero orphans.
- **Negative controls** (`sprint4_s43_controls.py`, exit 0, 7/7 PASS): wrong node identity rejected; stale revision rejected; modified claim statement rejected; incorrect content hash rejected; unsupported role rejected; baseline accepted. The sixth review item — keyword resemblance without correspondence — is handled at the layer where it actually operates: a binding to DER-155 with DER-155's true pins *passes* binding integrity (integrity is not correspondence), and DER-155's rejection, with its reason, is preserved in the search receipt. The control asserts both halves, so the boundary is demonstrated, not hidden.
- **Search receipt** (`sprint4_s43_search_receipt.json`): the PR #2042 negative search is now reproducible — revision, the thirteen query groups with candidate counts, eight examined candidates with rejection reasons, and the scope fence (pilot cluster only; no estate-wide absence is claimed).

## 4. Vocabulary note

Two `status_detail` values are new — `WRITTEN_PROOF_UNMECHANIZED` and `PYTHON_CHECKED`. The existing vocabulary (Lean/Rust verification values, obligation values, `ARCHIVED_UNREPLAYED_PAPER`) contains no honest value for a written unmechanized proof or a numerical Python check, and reusing a verification value would have asserted evidence these nodes do not have. The new values are deliberately weaker than every verification value in the estate. `gate_status` remains `LEGACY_UNATTESTED` on all four nodes and all four edges: no gate has attested them.

## 5. Known limits carried forward (from the #2042 review)

- Q-DUAL's span covers theorem, proof and closing paragraph (statement identity vs evidence identity remain undistinguished in the span rule) — accepted for the pilot, recorded in 009.
- The legacy reconciliation of 009 §4 remains prose; making it machine-readable belongs to S4.4's deterministic projection, which is now unblocked: four declared claims, four validated bindings, explicit evidence custody, verified dependency edges.
- The estate now counts 4,806 nodes and 11,235 edges (+4/+4 against the S4.1 census pin; the census figures in 007 remain correct at their stated revision).

## 6. Corrective pass (per the AMBER review of PR #2045)

- **DER-45003 wording (P1, sustained):** the statement no longer says the product state is fixed by the dynamics. It now states that the *projected product trajectory* is stationary, explicitly distinguishing it from the exact Hamiltonian evolution (cos(Jt)|00⟩ − i sin(Jt)|11⟩, not a product state). Revision 2; statement hash and paper binding regenerated.
- **DER-45001 cluster condition (P1, sustained):** the annihilator condition is now stated unambiguously as the reduction onto each site: Tr_{V\{i\}}(n) = 0 for every site i (tracing out all sites except i leaves zero), consistent with the paper's "partial trace on every individual site". Revision 2; hashes and binding regenerated.
- **Edge DER-45002 → DER-45004 note (P2):** now distinguishes the signed Y⊗X expansion coefficient +sin(2Jt) from the nonnegative optimal coefficient |sin(2Jt)|. Note hash regenerated.
- **status_detail compatibility (P1, verified):** the schema model (`apps/omega_codex_apps/codex_search/atlas/domain/models/claims.py`) carries `status_detail` as a free string; no validator enumerates its values. The one classifying consumer keys on derived `effective_status` and receipt presence, not on the status string: for these nodes it emits exactly the accurate warning that a DERIVED node has neither a verified Lean 4 receipt nor a current Rust execution receipt. Neither new value matches any verification test, so neither confers mechanized authority.
- **Artifact hashes (P1, verified):** all eleven artifact content hashes across the four nodes recomputed against the final committed bytes — all match. No circularity: the paper's hash covers the bind lines; node statement hashes do not cover the paper; bind pins cover node statement hashes only. No hash depends on itself. (A future paper edit will stale the paper pins — by design, as a finding.)
- **Spine audit (P1, verified):** semantic diff of `codex_spine.json` against the base revision: rungs, bands, schema and basis identical; assignments 3,401 → 3,405 with exactly the four intended additions, zero removed, zero changed.
- **Search receipt (P2):** now carries an explicit `nature` field — a documented negative search, not an exhaustive semantic absence certificate; unexamined keyword matches were not individually adjudicated.
- **Re-verification after corrections:** strict parser exit 0 (four BOUND_VALIDATED, evidence RECORDED); controls 7/7 PASS (the controls fixture now reads DER-45001's revision dynamically, so the stale-revision control survives future bumps).

## 7. Final corrective pass (per the L4 adversarial review of PR #2045)

- **DER-45003 (CE-2045-001, sustained):** the earlier wording implied the exact state cos(Jt)|00⟩ − i sin(Jt)|11⟩ is not a product state. It is a product state exactly when sin(2Jt) = 0 (counterexamples Jt = 0 and Jt = π/2) and otherwise entangled; the statement now says so. Revision 3; statement hash, paper binding (rev=3) and artifact pins regenerated. The saturation window was **not** expanded: the review's observation that the identity in fact holds on 0 ≤ 2|J|t ≤ π is recorded here as an unregistered observation only; the paper's stated window stands.
- **Search conclusion (sustained):** the receipt's conclusion now reads "No statement-level counterpart was identified for the four pilot claims in the documented search. Exhaustive semantic absence has not been established." Query counts, candidate reasons and scope are unchanged; no estate-wide semantic search was undertaken.
- **Edge semantics (clarified in the records):** each of the four edge notes now ends with the explicit clause that the edge records a documented derivation dependency and does not by itself establish standalone logical implication (Q-DUAL alone does not imply Q-WITNESS; the Pauli algebra and the witness calculation are additional premises). `gate_status` remains `LEGACY_UNATTESTED` on all four edges. S4.4 must not convert these edges into certified deductive routes on the strength of `is_deductive: true`.
- **Taxonomy semantics (determined, no correction):** across the estate, `taxonomy_review.status` is `CURRENT` on 4,795 of 4,806 nodes, coexists with empty `subjects` on 38 pre-existing nodes, and functions as the reviewed-statement linkage (the stale marker is `NEEDS_RE_REVIEW`); 101 CURRENT nodes carry reviewed hashes that no longer match their statements. The pilot nodes' usage — CURRENT with reviewed hash equal to the current statement hash and subjects honestly empty — matches the established contract and is stricter than those 101 records. Nothing misrepresents the contract, so nothing was changed.
- **Re-verification:** strict parser exit 0 (four BOUND_VALIDATED, no diagnostics); controls 7/7 PASS; all eleven artifact hashes recomputed against final bytes, all match. The T01–T16 adversarial control set is accepted as S4.4 scope, not S4.3 expansion, per the review.
