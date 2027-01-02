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
