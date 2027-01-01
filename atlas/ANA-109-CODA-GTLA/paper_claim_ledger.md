# Claim Ledger: CODA-GTLA (six jobs, not one machine)

> **Local kernel.** The precise GTLA-T1–T10 statements are mapped in `docs/lean_claim_map.md`. `lean4/A.lean` is vendored. Other companion results are citations, not proofs supplied by GTLA. Python checks apply to declared finite inputs only.

**Ledger Version:** `3.2.1`

**Governing Standard:** `RULE[user_global]` (Narrow claims, zero un-scoped hype verbs, typed status)

---

## 1. Summary of Typed Status Codes

- `DEFINITION / IMPLEMENTATION`: named data or finite operations, without a general categorical theorem.
- `PROVED-LEAN`: the exact named declaration and its stated hypotheses; current replay results belong in the verification receipt.
- `PROVED-PROSE`: a written argument for the stated result, not an executable example.
- `CITED`: an external companion statement; its proof and build are not supplied by this package.
- `HISTORICAL`: a dated reference or provenance report, not a new verification result.
- `POLICY`: a declared evaluation or authorization rule.
- `CHECKED-FINITE`: finite computational evidence only; the exact command and revision belong in the verification receipt.
- `OPEN`: an unproved construction or unsupported stronger interpretation.

### External implementation citation policy

The former `apps/coda/tests/` prefix in the historical rows below refers to
`omega_engine_atlas/coda_atlas/omega_engine_coda/tests/` at commit
`0e1e7d5f16887317a93c42622b91b47add54e2ef`. Its source blobs are:

| File | Git blob |
|---|---|
| `test_coda_firewall.py` | `4bf7ca3091ed816b89e9c04cb75f5673c915c532` |
| `test_high_dim_stress.py` | `2409e77ca5bb64898503962e2294c937c1b85561` |
| `test_triad_and_foundations.py` | `1c7d9a1f2c9ff9a694c410d69c3b82ad5331c06c` |

A future citation must name a complete commit, source blob, exact test node,
covered inputs, and a fresh execution result. All relevant regression
counterexamples must pass without expected-failure markers before the
citation is admitted. Record the result as `CHECKED-FINITE`, and distinguish
the app's firewall checks from FDA's named guards. A passing app check
cannot replace a missing proof or a package-local certificate.

The historical adversarial review at the same source revision identifies the
following regression groups. Their previous status does not establish a fresh
pass for a future citation.

| Claim | Break IDs to clear |
|---|---|
| GTLA-06, CODA-22 | FW-17, FW-18, REG-10..14, CLI-01 |
| GTLA-07, CODA-23 | FOC-01..14, FOC-24..26, EXA-01..06, EXA-12..14, PIPE-01..05, PIPE-09 |
| GTLA-08, CODA-21 | FW-01..12, REG-15..17, TRI-01..04, AUD-01, AUD-02, DOC-01, DOC-06 |
| GTLA-09, OR-T10, CODA-24 | TRI-08..13, DOC-03, DOC-04 |
| GTLA-10, A-T8, CODA-25 | PIPE-22, PIPE-23, REG-01..09, DOC-05 |
| GTLA-11, CODA-26 | FW-13..16, FW-20, FW-21, AUD-01, DOC-06 |
| OR-T4 | FOC-17 |
| OR-T9 | TRI-01, TRI-02 |


---

## 2. The 39 Scoped Claim Summaries

| ID | Title / Scope | Statement & Bound | Status | Evidence / Verification |
|---|---|---|---|---|
| **GTLA-01** | Sequential evaluation | The named five-stage Python procedure evaluates a finite input in order. The Lean evaluator reads a smaller record of declared flags and natural distances. No category or five-functor theorem is asserted. | DEFINITION / IMPLEMENTATION | §§2–5; `code/coda_gtla_core.py::execute_master_normal_form`; GTLA-T1–T10 below. |
| **GTLA-02** | Local terminal separation | The declared evaluator returns one of three disjoint constructors. Zero defect with no declared licence is a refusal; a positive closed residual is a residual. These model facts do not authenticate external grants. | PROVED-LEAN / POLICY | §3; GTLA-T8–T10; `docs/lean_claim_map.md`; finite regressions in `code/tests/test_review_regressions.py`. |
| **GTLA-03** | Repair and remaining obligations | The finite LP routine returns an exact repair or a positive residual certificate. It constructs no extended carrier and enumerates no tied minimizers. The historical repair-or-extension programme remains external. | IMPLEMENTATION / OPEN | §5; `execute_two_rule_repair_loop`; external historical `Completion.rule1_repair_or_extension` at `3100c4ed5ce70d2b6cff6d2ccd3b0251cf918d0a`, not replayed here. |
| **GTLA-04** | Declared source boundary | The sealed derivation is cited at an immutable historical revision; this package does not certify a live isolation or source-audit process. | HISTORICAL | External `dbccpage/19L57G1`, commit `3100c4ed5ce70d2b6cff6d2ccd3b0251cf918d0a`. No local diagram or build is asserted as evidence. |
| **GTLA-05** | Historical bibliography | Historical record identifiers are retained as bibliographic pointers. Their appearance here does not assert that a new deposit has been published or that all relations have been independently verified. | HISTORICAL | `docs/references.md`; release metadata; external resolver verification belongs in the release receipt. |
| **FDN-01** | Inhabited Distinction | An irreflexive relation with supplied related pair witnesses non-vacuous difference; irreflexivity is declared rather than entailed. | CITED | External sealed derivation `dbccpage/19L57G1` at `3100c4ed5ce70d2b6cff6d2ccd3b0251cf918d0a`; exact statement replay is outside this package. No local cost or record theorem is evidence for this entire statement. |
| **FDN-02** | Image Descent & Collision Obstruction | For maps $p : X \to P$ and $q : X \to Y$, a factorizer on $\mathrm{im}(p)$ exists if and only if $q$ is constant on the fibers of $p$. Observational collisions obstruct factorization. | CITED | External sealed derivation `dbccpage/19L57G1` at `3100c4ed5ce70d2b6cff6d2ccd3b0251cf918d0a`; exact statement replay is outside this package. No local cost or record theorem is evidence for this entire statement. |
| **FDN-03** | Scope of Exhaustion & Tied Comparison | Incomplete search cannot obstruct; sub-menu exhaustion requires declared candidate boundaries; non-isomorphic minimal candidates are retained as ties. | CITED | External sealed derivation `dbccpage/19L57G1` at `3100c4ed5ce70d2b6cff6d2ccd3b0251cf918d0a`; exact statement replay is outside this package. No local cost or record theorem is evidence for this entire statement. |
| **FOC-01** | Repair Quotient Space | Over a field and vector space, declared linear repairs define an equivalence relation with quotient $Q^1 = C^1 / \mathrm{im}(d_0)$. | CITED | External FOC companion, cited in §1 and References; exact source is outside this package. No local cost or record theorem is evidence for this entire statement. |
| **FOC-02** | Dual annihilator separation | For finite-dimensional vector spaces over an ordered field, a vector outside a linear repair image has an annihilator with positive pairing after rescaling. Over an arbitrary field the conclusion is a nonzero pairing. | CITED | FOC companion, dual-separation statement; local rational witnesses: `validate_dual_witness`. |
| **FOC-03** | Exactness Implies Closure | In a two-stage complex with $d_1 \circ d_0 = 0$, exact repairs at stage 1 automatically satisfy closure under $d_1$. | CITED | External FOC companion, cited in §1 and References; exact source is outside this package. No local cost or record theorem is evidence for this entire statement. |
| **FOC-04** | Attained positive weighted minimum | On finite-dimensional real coordinates with strictly positive weights, the weighted L1 distance attains its minimum on a nonempty closed affine repair subspace. Convexity alone is insufficient. | CITED | FOC companion, quotient-distance theorem; exact rational finite LP implementation in `code/cochain_presentation.py`. |
| **FOC-05** | Repair-Preserving Transport | Compatible linear maps between cochain complexes induce Lipschitz bounds on quotient distances across representations. | CITED | External FOC companion, cited in §1 and References; exact source is outside this package. No local cost or record theorem is evidence for this entire statement. |
| **FDA-01** | Recorded execution | A mathematical execution trace records the selected evaluation path. Durable append-only storage and immutability are separate implementation requirements. | CITED / POLICY | FDA companion, declared pipeline trace; no persistent history store is implemented here. |
| **FDA-02** | Conditional standing soundness | Acceptance supports a truth predicate only under verifier soundness; a recorded grant supports standing only under the separate grant-legitimacy assumptions. | CITED | FDA companion, soundness theorem. Local licence flags and AuthorityToken records assume their validity; no signature verification is implemented. |
| **FDA-03** | Conditional replay | Replay of the same declared data preserves the finite model result. External standing transfers only when the authorization policy explicitly permits it. | CITED / POLICY | FDA companion, replay hypotheses; current full-input digest supports byte-level integrity, not institutional entitlement. |
| **FDA-04** | Countermodels to Self-Justifying Records | Exhibits explicit countermodel regimes where verifier reports succeed on invalid states, showing that verification cannot self-authorize. | CITED | External FDA companion, cited in §1 and References; exact source is outside this package. No local cost or record theorem is evidence for this entire statement. |
| **MUR-01** | Composition of Transport Certificates | Transport certificates between representations with commuting observation squares compose associatively. | CITED | External MUR companion, cited in §1 and References; exact source is outside this package. No local cost or record theorem is evidence for this entire statement. |
| **MUR-02** | Transported Collisions & Irreversible Forgetting | Observational collisions in source representations are preserved or coarsened under commuting transport, demonstrating irreversible information loss. | CITED | External MUR companion, cited in §1 and References; exact source is outside this package. No local cost or record theorem is evidence for this entire statement. |
| **OR-01** | Span Gluing Criterion & Uniqueness | Pairs in $A \times B$ and $B \times C$ glue if and only if their common $B$ coordinate coincides; failure emits a typed refusal. | CITED | External OR companion, cited in §1 and References; exact source is outside this package. No local cost or record theorem is evidence for this entire statement. |
| **CS-01** | Observation refinement | If coarse observation factors through fine observation, every query descending through the coarse observation also descends through the fine observation. The converse can fail. | CITED | CS companion, refinement theorem; example: fine observation is identity, coarse observation is constant, query is identity. |
| **CS-02** | Family Observation Equality | Extensional equality across an indexed observation family corresponds to componentwise coordinate equality across the entire parameter index. | CITED | External CS companion, cited in §1 and References; exact source is outside this package. No local cost or record theorem is evidence for this entire statement. |
| **CS-03** | Finite Shadow Obstruction | In a 4-state Boolean model, query variation on coarse fibers obstructs exact factorization through finite observational shadows. | CITED | External CS companion, cited in §1 and References; exact source is outside this package. No local cost or record theorem is evidence for this entire statement. |
| **CSQ-01** | Image criterion and total extension | A query has a unique factor on the realized observation image iff it is constant on fibers (classically). Extending to the whole ambient profile codomain additionally requires a target value when there are unrealized profiles; an inhabited target suffices. | CITED | CS–Q companion, image-factor theorem and empty-target boundary. |
| **CSQ-02** | Collision Error & Lipschitz Access | Under Lipschitz query access, collision fiber diameter bounds the minimal approximation error achievable by any decoder. | CITED | External CSQ companion, cited in §1 and References; exact source is outside this package. No local cost or record theorem is evidence for this entire statement. |
| **CSQ-03** | Sample-Midpoint Collision Witness | Discrete endpoint observations of real functions cannot recover the midpoint evaluation without declared smoothness bounds (witness: $t(1-t)$). | CITED | External CSQ companion, cited in §1 and References; exact source is outside this package. No local cost or record theorem is evidence for this entire statement. |
| **Q-01** | Complete Metric Extension | Rational metric spaces embed isometrically into their standard metric completion. | CITED | External Q companion, cited in §1 and References; exact source is outside this package. No local cost or record theorem is evidence for this entire statement. |
| **Q-02** | Rational Completion Real-Line Model | The Cauchy completion of $\mathbb{Q}$ under standard metric yields a faithful real-line model with dense rational image. | CITED | External Q companion, cited in §1 and References; exact source is outside this package. No local cost or record theorem is evidence for this entire statement. |
| **Q-03** | Uniform Extension & Uniqueness | Uniformly continuous maps into complete metric targets admit unique continuous extensions agreeing on the dense rational domain. | CITED | External Q companion, cited in §1 and References; exact source is outside this package. No local cost or record theorem is evidence for this entire statement. |
| **Q-04** | Enclosure Step & Midpoint Error | Exact rational interval step comparison bracketing $\sqrt{2}$ halves interval width at each step with certified midpoint error. | CITED | External Q companion, cited in §1 and References; exact source is outside this package. No local cost or record theorem is evidence for this entire statement. |
| **A-01** | Residual zero, kernel and idempotence | For an additive idempotent projection C, residual zero is equivalent to Cx=x; the residual lies in ker(C) and is idempotent. The range equals the fixed set. | PROVED-LEAN (vendored) | `Coda.A.residual_zero_iff`, `residual_in_kernel`, `residual_idempotent`, `range_fixed_iff` in `lean4/A.lean`. |
| **A-02** | Residual transport | Additive intertwiners carry residuals to residuals; idempotence is not needed for this commuting identity. | PROVED-LEAN (vendored) | `lean4/A.lean`; `Algebra.lean` wrappers. |
| **A-03** | Quotient factorization | An additive map respecting the declared residual quotient relation factors uniquely through that quotient. | PROVED-LEAN (vendored) | `lean4/A.lean`; quotient hypotheses and factorization declarations, not a general category theorem. |
| **GTLA-06** | Role Non-Impersonation Program (Paper 004) | A proposal does not constitute authority: $p \in \mathcal{P} \not\Rightarrow \mathsf{Auth}(p)$. Tower positions ($\partial, \mathbb{A}, \chi, \mathfrak{O}, \kappa, \Lambda\Omega$) cannot impersonate each other; rubber-stamping is prohibited. | ~~THEOREM / POLICY~~ POLICY; CHECKED-FINITE (retyped 2026-09-23) | Paper 004 (`AF-005`); `test_review_regressions.py::test_declared_token_schema` and `test_coda_gtla.py::test_authority_firewall_rejects_forged_receipt_with_invalid_semantics` (in the declared model a token carries a seal field whose validity is an assumption; no external signature verification is implemented — monograph §5.1; former external citation: commit `0e1e7d5` `apps/coda/tests/test_coda_firewall.py` node `test_authority_token_cannot_be_internally_minted`) |
| **GTLA-07** | The Authority Gap & Exactness Fraud (Paper 005) | A vanishing quotient defect does not imply semantic correctness ($\Phi_1 = 0 \not\Rightarrow \text{Truth}$). Observers erase defects (Lemma O1); zero defect without license routes to $\mathbb{F}_{\mathrm{term}}$ (REFUSED) per GTLA-T9, not $\mathbb{T}_{\mathrm{auth}}$. | ~~THEOREM / POLICY~~ SCOPE FENCE + POLICY; CHECKED-FINITE (retyped 2026-09-23) | Paper 005 (`AF-031`); `test_coda_gtla.py::test_non_promotion_firewall_zero_defect_unlicensed` (former external citation: commit `0e1e7d5` `apps/coda/tests/test_high_dim_stress.py` node `test_high_dim_firewall_unlicensed_routes_to_closed_residual`) |
| **GTLA-08** | Coproduct Separation Theorem (Paper 027) | The verifier certificate type splits as a coproduct $\mathbb{T} = \mathbb{T}_{\mathsf{auth}} \oplus (\mathbb{T}_{\mathrm{res}} + \mathbb{F}_{\mathrm{res}})$. Residual outcomes cannot inhabit the authority summand in the declared sum type. ~~The historical assertion about $\operatorname{Nat}(\Omega_{\Lambda\Omega}, \mathsf{Auth})$ is OPEN: the required categories, functors and naturality argument are not supplied.~~ WITHDRAWN 2026-09-28: the categorical no-map claim is false in general (countermodel: constant singleton functors admit a natural transformation while coproduct injections remain distinct). Constructor disjointness is retained; promotion restrictions are interface policy. | ~~THEOREM / POLICY~~ PROPOSITION (retyped 2026-09-23; categorical claim WITHDRAWN 2026-09-28): constructor disjointness proved in Lean as GTLA-T8 locally and FDA-C1 externally; categorical no-map withdrawn | Paper 027 (`AF-001`); Lean `CodaGtla.auth_disjoint_refused`, `CodaGtla.auth_disjoint_anomalon`, and external `GTFDA.refusal_non_creation` (CODA-FDA FDA-C1). The categorical no-map claim is withdrawn. `test_coda_gtla.py::test_terminal_outcome_post_init_invariants` and `test_certificate_boundaries.py::test_terminal_constructors_and_dual_validation_reject_inconsistent_data` (CHECKED-FINITE; former external citation: commit `0e1e7d5` `apps/coda/tests/test_coda_firewall.py` node `test_audit_authority_firewall_suite`) |
| **GTLA-09** | Non-Terminal Computation Halting (Paper 028) | Reasoning authority is not generated; it is terminalized. Exhausting a declared time or step budget, or an empty candidate sieve, forces typed refusal into $\mathbb{F}_{\mathrm{term}}$. ~~Budget exhaustion (> 3.0s), infinite proposal loops~~ WITHDRAWN 2026-09-23: the figure was one app configuration; loops are covered only through the budget. | ~~THEOREM / POLICY~~ POLICY; CHECKED-FINITE (retyped 2026-09-23) | Paper 028 (`AF-003`); `test_coda_gtla.py::test_master_normal_form_refusal_empty_sieve` (empty sieve halts with typed refusal; former external citation: commit `0e1e7d5` `apps/coda/tests/test_high_dim_stress.py` node `test_budget_exhaustion_inside_layer_one_refuses`). ~~The former citation, the 1,000-vertex runtime test~~ WITHDRAWN 2026-09-23: it asserted CLOSED_RESIDUAL, not refusal. |
| **GTLA-10** | The Anomalon Boundary Invariant (Paper 029) | $\mathrm{Real}_0 = \text{Primitive Difference} \cup \text{Structure}$ (a declared commitment). With $C$ idempotent and $\mathrm{im}(C) = \mathrm{im}(d_0)$, a class with $\Phi_1 > 0$ has non-zero leftover $x - Cx$, and no repair from $\mathrm{im}(d_0)$ changes it (CODA-A A-T9, restated). Persistent append-only registration is an external app requirement; the historical test citation below is not a current persistence proof. ~~Non-zero coherent residuals ($\Phi_1 > 0, \Gamma_2 = 0$) are irreducible in $V / \mathrm{im}(C)$ and locked into the Anomalon register.~~ WITHDRAWN 2026-09-23: $C$ and $d_0$ were unrelated (counterexample in CODA-A A-T9). | ~~THEOREM / ONTOLOGICAL INVARIANT~~ DECLARED COMMITMENT + THEOREM (CODA-A A-T9) + CHECKED-FINITE register (retyped 2026-09-23) | Paper 029 (`FOC-002`); CODA-A `code/tests/test_a_t9_retention.py`; `test_coda_gtla.py::test_master_normal_form_closed_residual_anomalon` (anomalon closed residual; former external citation: commit `0e1e7d5` `apps/coda/tests/test_high_dim_stress.py` node `test_surviving_residual_is_read_back_from_the_register`). ~~The former citation, the end-to-end anomalon pipeline test~~ WITHDRAWN 2026-09-23: it never read the register. |
| **GTLA-11** | Verification Limits & Authority Typing (Paper 030) | Elaboration is not auditing; verifiers cannot certify their own license (C4 trust root). Authority is strictly typed: ContractAuthority, VerifierScopedAuthority; SemanticAuthority is UNAVAILABLE. | SCOPE FENCE | Paper 030 (`OE-018`); `test_review_regressions.py::test_model_license_is_scoped` and `test_coda_gtla.py::test_authority_firewall_rejects_forged_receipt_with_invalid_semantics` (CHECKED-FINITE: a self-referential envelope refuses; former external citation: commit `0e1e7d5` `apps/coda/tests/test_triad_and_foundations.py` node `test_verification_limits_firewall`). ~~`apps/coda/tests/test_coda_firewall.py` (the module as a whole)~~ |

---

## 3. Claim Hygiene Ledger Verification

- This table has 39 summaries. The ten active paper theorems GTLA-T1–T10 have the separate exact statement map below.
- A passing finite test is not a proof of a universal result. No categorical proof is inferred from a cost identity.
- Public note: leftover class is not standing; local Lean is span/trace/firewall.

## 4. Exact local theorem map

See [the statement-level Lean map](docs/lean_claim_map.md) for GTLA-T1–T10. The cycle-quotient Python examples have no corresponding local Lean spectral-sequence theorem.

## 5. Finite companion evidence

| ID | Scope | Python evidence | Formal boundary |
|---|---|---|---|
| CD-12 | Regular action of a supplied validated finite groupoid on its incoming arrows; identities, composition and injection are checked | `test_review_regressions.py::test_regular_action_handles_noncyclic_groups_and_arrow_renaming` | No local Lean faithful-functor theorem |
| MUR-03 | Finite relation comparisons under reassociation and relabeling | `test_hott_higher_category_adversarial.py` | No Lean bicategory or HoTT theorem; finite examples do not prove general coherence |
| MUR-04 | Section 5.2's bounded two-row E2 cycle quotient, with valid representative changes and one nonzero example | `test_spectral_sequence_nerve.py::test_nonzero_d2_uses_cycle_quotient_while_total_class_is_zero` | No general spectral-sequence implementation or Lean theorem; the former positive canonical-triangle claim is withdrawn |
