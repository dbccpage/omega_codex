# 009: DAG Sprint 4 — S4.3: the connected PO-000 pilot package

*Stage S4.3 of the Sprint 4 sequence authorized 2027-01-01 (five owner rulings adopted). Instruments: `sprint4_census.py` (S4.1), `sprint4_binding_parser.py` (S4.2, corrected). Contract: Plan v3.2 (006) §3–§4. AuthorityEffect: None. The only existing file modified is the pilot paper itself, by four added declaration lines; no mathematical content was changed.*

## 1. The pilot package

The small, connected PO-000 claim package selected under ruling 3 is the **§5.10.5 optimal-coefficient cluster**:

| Claim | Site in `paper.md` | What it states |
| --- | --- | --- |
| Q-DUAL | Theorem 5.10.C, §5.10.5 | the trace-norm duality for the optimal two-site coefficient `q_uw(A)`, with attainment on both sides |
| Q-WITNESS | §6.1, the two-qubit example | the witness `n = (Y⊗X)/‖Y⊗X‖₁` attains the duality: `q₁₂(τ_t(Z⊗I)) = \|sin(2Jt)\|` |
| Q-SAT | §6.1, following paragraph | the observable-specific integral equals the exact error `1 − cos(2Jt)` on the stated window |
| Q-PATH | §6.1.1, two edges of the same bond | the path extension: coefficients `\|sin(2Jt)\|` and `0`, the integral again equals the error |

Connectedness is the paper's own: §6.1 applies Theorem 5.10.C by name ("Theorem 5.10.C gives `q₁₂(...)`"), Q-SAT integrates Q-WITNESS's coefficient, and §6.1.1 extends the same computation to the second edge. All four claims are declared in `paper.md` at those sites with span hashes computed by the S4.2 parser's canonicalization. (Span note: under the contract's span rule, Q-DUAL's span runs from its declaration to the next heading — the file places §5.10.3 after §5.10.5 — and therefore covers the theorem, its proof, and the closing paragraph. That is the rule applied as specified, recorded here so the span is auditable.)

## 2. The pilot's finding: the binding targets do not exist

Before any binding was attempted, the v2 DAG was searched for statement-level counterparts to these claims — and to the EP-* and Q-LEAN claims as alternatives — by statement text (partial trace, trace norm, two-site, sin(2Jt), sign product, endpoint, incident, short-time, leakage). **No v2 node's statement is any of these paper claims.** Keyword-adjacent nodes exist (recovered OWED claims about short-time bounds and endpoint material; DER-155's signed-graph reconstruction), but none states Q-DUAL's duality, the sin(2Jt) witness computation, or the saturation identity.

A binding asserts that a named node carries a named claim under a named role. Asserting one here — in particular dressing a keyword-adjacent node as `direct` or `context` — would fabricate exactly the correspondence the contract exists to check. The pilot therefore binds nothing, and reports the gap as its result:

- **The paper and the v2 DAG are parallel records of the same research programme that were never node-aligned.** PO-000's proved and checked results (§5.10.5, §6.1) live in the paper, its ledgers, and its test files; the DAG's 2,096 DERIVED nodes record other slices of the estate.
- Creating the four missing nodes is derivation-slice work under this repository's slice process (statement, evidence, review), not binding work. It is named here as the pilot's successor task, not performed in this stage.

## 3. Gate results

`python3 dag/documentation/sprint4_binding_parser.py . atlas/ANA-021-PROJ-OBS/000_projection_obstruction/paper.md` (inventory mode):

| Claim | Paper hash | Condition |
| --- | --- | --- |
| Q-DUAL | valid | DECLARED_UNBOUND |
| Q-WITNESS | valid | DECLARED_UNBOUND |
| Q-SAT | valid | DECLARED_UNBOUND |
| Q-PATH | valid | DECLARED_UNBOUND |

Inventory: **ESTABLISHED** — the first established claim inventory in the estate. Diagnostics: none. Strict mode (`--strict`) exits 1, correctly: the S4.3 gate cannot pass until binding targets exist. Both results are the honest state of the pilot; neither is dressed as the other.

## 4. Lossless reconciliation for the pilot's legacy records (006 §4.3)

| Legacy record | Location | Disposition |
| --- | --- | --- |
| Q-DUAL row | `paper_claim_ledger.md` | carried-unresolved — declared in the paper at §5.10.5; no v2 counterpart; binding awaits node creation |
| Q-WITNESS row | `paper_claim_ledger.md` | carried-unresolved — declared at §6.1; same reason |
| Q-SAT row | `paper_claim_ledger.md` | carried-unresolved — declared at §6.1; same reason |
| Q-PATH row | `paper_claim_ledger.md` | carried-unresolved — declared at §6.1.1; same reason |
| (YAML ledger) | `paper_claim_ledger.yaml` | no records for these four claims exist in the YAML ledger — itself recorded here; the cluster is among the Markdown-only identifiers found by the Sprint 3 census |

Every legacy record for the pilot claims has exactly one disposition; nothing was deleted, merged, or retired. The legacy ledgers remain in place, unmodified, per ruling 4 (the bridge retires only after demonstrated parity, and parity is not yet demonstrated for any claim).

## 5. What S4.3 establishes and does not

Establishes: the declaration machinery works on the real paper, end to end — declarations placed, hashes valid, inventory established, gate behaviour correct in both modes; the pilot cluster's reconciliation is complete and lossless; the estate's central gap is now measured and named rather than assumed away. Does not establish: any binding, any projection, any parity with the bridge folder, or any judgement about the mathematical content of the four claims (their paper-side statuses — PROVED for Q-DUAL, CHECKED for the computations — are the paper's own and are untouched).

**Successor work, in order:** (i) derivation slices creating DAG nodes for the Q-cluster claims, with the paper and its tests as evidence; (ii) bindings under §3 once those nodes exist, gated by strict mode; (iii) S4.4's deterministic projection, which now has a real declared inventory to project. No step here authorizes retiring `atlas/000-ATLAS-DAG`.
