# Claim ledger — CODA

**Version:** 2.0.1

**Date:** 2026-09-28


This is the active ledger for [paper.md](paper.md). The archived design ledger,
foundational ledger, and discipline ledger remain source records. Their
claim IDs are reconciled individually below. No historical theorem label or
build report is silently promoted into current local evidence.

One ledger for the whole CODA stack, one part per former paper. Claim IDs are unchanged. Where two parts list the same ID, one of the rows is a mapping from a historical ID.

## Contents

- [Overview](#overview)
- [Primitive axiomatics](#part-prim)
- [FOC](#part-foc)
- [CODA-MUR](#part-mur)
- [CODA-CS](#part-cs)
- [CODA-CS-Q](#part-csq)
- [CODA-Q](#part-q)
- [CODA-A](#part-a)
- [CODA-OR](#part-or)
- [CODA-FDA](#part-fda)
- [CODA-GTLA](#part-gtla)

<a id="overview"></a>

## Status meanings

| Status | Meaning |
|---|---|
| `PROVED_LOCAL` | The stated scoped result has a prose proof and named local Lean evidence. |
| `PROVED_PROSE` | The statement has a proof in the manuscript; the general statement is not mechanized locally. |
| `FINITE_COMPUTATION` | The supplied finite instance is independently executable; it does not establish unbounded generality. |
| `DECLARED_POLICY` | An adopted rule or organizational choice; any formal result proves only properties of the declared model. |
| `HISTORICAL_REPORT` | A dated source assertion, with no present replay or status refresh implied. |
| `CITED_BOUNDARY` | A fixed external source is identified; the local build does not audit or import it. |
| `OPEN` | A construction or claim remains unestablished in this package. |

`PROVED_LOCAL` does not mean that every interpretive sentence surrounding a
lemma is mechanized. The formal coverage and exact axiom dependencies below
are part of each claim's scope. Current claims are CODA-01 through CODA-26.

## Current claims

| ID | Status | Statement and assumptions | Evidence and practical limit |
|---|---|---|---|
| [CODA-01](paper.md) | PROVED_LOCAL | A supplied related pair under an irreflexive relation is distinct. A detector bridge additionally supplies a zero diagonal and an actual nonzero pair. | `witnessed_distinct`, `detector_pair_distinct`. No observer, orientation, algebra, or finiteness is derived. Reconstructs FDN-01. |
| [CODA-02](paper.md) | PROVED_LOCAL | For maps p:X→P and q:X→Y, an image factor exists exactly when q is constant on p-fibers; it is unique on the image. | Six declarations in the formal map below; `factor_or_collision` checks a declared finite domain. The general construction uses classical choice. No total inverse or unique off-image extension is asserted. |
| [CODA-03](paper.md) | PROVED_LOCAL | A query-separating observation collision persists under coarsening; any observation supporting the same query must separate that pair. | `coarsening_preserves_collision`, `augmentation_must_separate`, and the collision lemma under CODA-02. Separating one pair does not prove absence of all collisions. |
| [CODA-04](paper.md) | PROVED_LOCAL | Exhaustion is relative to a declared menu; restriction preserves exhaustion; its converse fails; equal costs transfer an attained minimum. | Four local declarations. `evaluate_menu` retains every tied rational minimizer only after the full finite menu is checked. Empty-menu exhaustion is explicitly vacuous. No extension-existence theorem. |
| [CODA-05](paper.md) | PROVED_PROSE | For finite-dimensional real linear packets with d1d0=0, full linear repair subspaces, and strictly positive weights, quotient minima are attained and give the stated trichotomy. | Theorem 4.1 and its compactness/closedness proof. Python exercises only d0(t)=(t,0,0), d1(a,b,c)=c, a2=0. General optimization and norm arguments are not in local Lean. |
| [CODA-06](paper.md) | PROVED_PROSE | A feasible primal repair and an annihilating coordinate-bounded dual covector attaining the same value certify the optimum. | Proposition 4.2; `coordinate_packet` and the independent `verify_coordinate_certificate`, with forged-certificate tests in `test_coda_core.py::test_linear_certificate_and_independent_repair_bounds` and `test_coda_core.py::test_forged_dual_primal_value_and_grade_are_rejected`. No general solver or certificate-existence theorem is supplied. |
| [CODA-07](paper.md) | PROVED_LOCAL | A commuting observation square and a target query factor induce the displayed source factor. | `transport_factor`. The general FOC compatibility equations are definitions/prose consequences, not a local proof of norm preservation or authority transfer. |
| [CODA-08](paper.md) | PROVED_LOCAL | The three stated Boolean/parity edge constraints are individually solvable but jointly inconsistent. | `triangle_no_global_section`, `triangle_each_edge_satisfiable`; `parity_sections` enumerates the eight assignments (`test_coda_core.py::test_triangle_local_sections_do_not_glue`). This is not a counterexample with an already compatible sheaf matching family. |
| [CODA-09](paper.md) | PROVED_PROSE | Finite point samples on a nondegenerate real interval do not determine integrals of arbitrary continuous functions. | Proposition 6.1. Exact polynomial example at nodes 0,5,10 has area difference 1/84, replayed by `sample_collision` (`test_coda_core.py::test_sample_collision_has_exact_positive_area_difference`). Analytic positivity/integration are not mechanized here. |
| [CODA-10](paper.md) | PROVED_PROSE | For f(x)=x on [0,10] and integer N≥1, left/right sums are 50∓50/N and the trapezoid sum is 50. | Proposition 6.2; `affine_quadrature` computes exact rational sums and tests compare closed forms (`test_coda_core.py::test_quadrature_against_closed_form`). Does not infer a continuum from finite samples. |
| [CODA-11](paper.md) | DECLARED_POLICY | Standing(E,G) is defined as E∧G. In this model standing requires G and E alone is insufficient. | `standing_requires_grant`, `evidence_does_not_supply_grant`; Boolean `standing`. This is a logical policy example, not an operational or cryptographic authorization system. |
| [CODA-12](paper.md) | FINITE_COMPUTATION | The preserved point-span construction collapses distinct Z2 arrows, although its key-count checker reports faithfulness. | Proposition 9.1; `audit_legacy_embedding.py` executes the actual preserved Python source, verified by `test_coda_discipline.py::test_cd12_faithful_groupoid_embedding_and_two_level_cost`. `constant_map_not_injective` proves the abstract two-element pattern, not the full source implementation. The candidate is refuted; the broader target is OPEN. |
| [CODA-13](paper.md) | DECLARED_POLICY | Eight component responsibilities are organized under GTLA's authority architecture. | §8.2, derived editorially from S-DES/S-FDN and the recovery notes. Component names do not prove necessity, uniqueness, or exhaustive coverage of mathematics. |
| [CODA-14](paper.md) | DECLARED_POLICY | The supply/declaration/evaluation/grant/admission/replay sequence defines the proposed interface and its records. | §8.3. No implemented scheduler, universal solver theorem, verified chronology, or self-hosting witness is claimed. |
| [CODA-15](paper.md) | HISTORICAL_REPORT | The externally pinned recovery notes report a dated census and scratch builds. | The scanner and scan output have immutable external retrieval pointers in `source_manifest.json`. Six ignored logs and the scratch sources are unavailable; their previously reported outcomes are not present compiler evidence or a fresh replay. |
| [CODA-16](paper.md) | CITED_BOUNDARY | The sealed source is cited at sealed-derivation-v1, commit 3100c4ed5ce70d2b6cff6d2ccd3b0251cf918d0a, for its stated boundary. | §10.2 and repository instructions. No sealed derivation, gate implementation, global interpretation verdict, or refreshed post-tag research claim is imported. |
| [CODA-17](paper.md) | OPEN | Construct the proposed presentation/trace categories and a faithful functor with the required transport and cost properties. | §9; CD-12 source target. The preserved implementation fails; cost identities do not prove injectivity, identity, associativity, or functoriality. |
| [CODA-18](paper.md) | OPEN | Proof restoration, self-hosting, endogenous inputs, multiple-observer research, limits, and foundational interpretations require further stated evidence. | §10.3; externally pinned S-DES §§7–8 retain all N1–N10/D1–D9 proposals and historical pins. A finite example in this paper does not complete those research rungs. |
| [CODA-19](paper.md) | DECLARED_POLICY | CODA's expansion is the author-fixed Obstruction, Descent, and Authority; primitive difference, residual, and defect have separate types here. | §1 and §2; S-DIS CD-01/02 and recovery conflict records. No foundation-wide claim that ambient equality has been derived. |
| [CODA-20](paper.md) | FINITE_COMPUTATION | Seventeen historical files are locally preserved and verified by byte count, SHA-256, and pinned Git blob; twenty-two other tracked inputs are externally pinned. | `source_manifest.json` and `code/verify_package.py` (`test_package_consistency.py::test_source_custody_rejects_tampering`). The three discipline source transcripts are separate from maintained runtime/proof derivatives. Six ignored logs are unavailable. Byte identity does not validate historical mathematics. |
| [CODA-21](paper.md) | DECLARED_POLICY | Evidence and authority terminals are separated into coproduct T = T_auth + T_res + F_term with branch-specific halt guards. | §8.4; Policy 8.3; Paper 027. For T_auth admission, all seven FDA guards (including g₃ zero_residual_mass and g₇ no_refusal) are required; T_res and F_term record positive residual or refusal without asserting zero residual mass; no implementation enforcement proof is claimed. |
| [CODA-22](paper.md) | DECLARED_POLICY | Categories P, E, and A have disjoint morphism classes; proposers and evaluators cannot issue authority grants. | §8.4; Policy 8.4; Paper 004. Role non-impersonation is a design requirement; no implementation enforcement proof is claimed here. |
| [CODA-23](paper.md) | DECLARED_POLICY | Epistemic verification does not entail normative authorization: eval(x) = valid does not imply grant(x) = authorized. | §8.4; Policy 8.5; Paper 005. Authority gap invariant. |
| [CODA-24](paper.md) | DECLARED_POLICY | Reasoning cycles cannot generate authority tokens under domain preservation; bounded budgets enforce non-terminal computation limits. | §8.4; Policy 8.6; Paper 028. Reasoning authority non-generation invariant. |
| [CODA-25](paper.md) | DECLARED_POLICY | Primitive ontology is strictly partitioned into Real_0 = Diff union Struct; surviving cokernel defects are typed anomalons, retained in an append-only register (policy; not immutable). | §8.4; Policy 8.7; Paper 029. Anomalon boundary invariant. See change log regarding withdrawal of immutable register claims. |
| [CODA-26](paper.md) | DECLARED_POLICY | Undecidable or self-referential authorization envelopes without admitted carrier or stratified fixed point halt closed into F_term(refusal). | §8.4; Policy 8.8; Paper 030. Refusal is required when envelope-derived evidence identifies the scope limitation; self-reference alone does not establish undecidability without diagonal obstruction; this is not a general decision procedure. |

## Formal statement map and axiom dependencies

All declarations below are in namespace `Coda`. Axiom names are copied from
the current [compiler audit](lean4/axiom_report.txt), not inherited from
the old foundational ledger. The library uses Lean 4.33.0 and `Std`; it
does not import Mathlib or any sealed source. There are no project axioms,
`sorry`, `admit`, or `native_decide` in this local proof root.

| Claim | Declarations | Actual dependencies |
|---|---|---|
| CODA-01 | `witnessed_distinct`, `detector_pair_distinct` | none |
| CODA-02 | `observation_equivalence`, `factor_implies_constant`, `collision_obstructs_factor`, `image_factor_spec`, `image_factor_iff`, `image_factor_unique` | none (observation/factor/collision); `Classical.choice` (spec/iff); `Quot.sound` (unique) |
| CODA-03 | `coarsening_preserves_collision`, `augmentation_must_separate` | none |
| CODA-04 | `witness_refutes_exhaustion`, `exhausted_submenu`, `truncated_search_countermodel`, `tied_minima` | none |
| CODA-07 | `transport_factor` | none |
| CODA-08 | `triangle_no_global_section`, `triangle_each_edge_satisfiable` | none |
| CODA-11 | `standing_requires_grant`, `evidence_does_not_supply_grant` | none; properties of the declared policy |
| CODA-12 | `constant_map_not_injective` | none; abstract constant-map counterexample only |

Sources: [Foundations.lean](lean4/Coda/Base/Foundations.lean),
[Boundaries.lean](lean4/Coda/Base/Boundaries.lean), and
[AxiomAudit.lean](lean4/Coda/Base/).

## Disposition of every source-ledger identifier

This table covers all 48 entries across the three incoming ledgers:
31 DES identifiers, three FDN identifiers, and fourteen CD identifiers
(CD-05a and CD-05b are separate). A source entry is retained as history
even if its present scope is narrowed or its candidate construction fails.
“Historical” below makes no claim that the old assertion is false or that
later work has not changed its status.

### Foundational ledger: three entries

Source: Historical foundational claim ledger (FDN-01..03).

| Legacy ID | Current destination | Disposition |
|---|---|---|
| FDN-01 | CODA-01 | Reproved locally, including the detector-pair implication. |
| FDN-02 | CODA-02, CODA-03 | Reproved locally with image-only uniqueness and explicit choice dependency; finite constructor supplied. |
| FDN-03 | CODA-04 | Reproved locally; the new truncated-search proof reports no axioms, replacing the inherited propext report for that declaration. |

The old references to `claims.json`, legacy record counts, and executable
test names without local implementations are replaced by the present
source manifest, full disposition table, and actual local theorem/test map.

### Design ledger: thirty-one entries

Source: Historical design claim ledger (DES-01..31).

| Legacy ID | Current destination | Disposition |
|---|---|---|
| DES-01 | CODA-01, CODA-02 | Retain the two-signature distinction; reprove the local detector and image bridges under stated assumptions. |
| DES-02 | CODA-15 | Historical primer build report; the new image theorem is independently written and does not replay this old module. |
| DES-03 | CODA-15, CODA-16 | Historical 102-name firewall census; not rerun and not a new isolation certificate. |
| DES-04 | CODA-19 | Retain the documented terminology conflict; do not assert a new census of later component revisions. |
| DES-05 | CODA-16 | Preserve exact sealed references as historical citations; no local reproduction of the sealed necessity theorems. |
| DES-06 | CODA-04, CODA-16 | Keep the sealed theorem's specific hypotheses in history; do not generalize repair failure into extension existence. |
| DES-07 | CODA-04, CODA-16 | Preserve the sealed tie theorem as citation; the local tied-cost lemma has its own weaker signature. |
| DES-08 | CODA-11, CODA-14 | Preserve the narrowed symmetric-regime citation; handed authorization remains declared policy, not the uniquely possible bypass. |
| DES-09 | CODA-14, CODA-16 | Supply/admission behavior is a proposed local interface and a historical sealed-grammar citation. |
| DES-10 | CODA-11, CODA-15 | Historical non-bypass/flag theorems are not rebuilt; the explicit conjunction countermodel is independently scoped. |
| DES-11 | CODA-13, CODA-14 | Replace existing-runtime claims with an organizational table and required records. |
| DES-12 | CODA-14 | Verification-time scheduling remains a design choice; no scheduler implementation is asserted. |
| DES-13 | CODA-14, CODA-18 | Narrow “no clock at any level” to the event-order interface; chronology and intrinsic-clock questions remain open. |
| DES-14 | CODA-14 | Re-express the ten design laws as scoped interface obligations; no blanket theorem or enforcement claim. |
| DES-15 | CODA-15 | Retain the exact census as a dated report only. |
| DES-16 | CODA-15 | Retain the dated report with an explicit custody limit: six ignored logs and scratch-source copies are unavailable; the scanner and report are externally pinned. |
| DES-17 | CODA-15, CODA-18 | Preserve the dated missing-content findings; no current “lost everywhere” claim. |
| DES-18 | CODA-15 | Preserve the placeholder/stub warning as historical source evidence. |
| DES-19 | CODA-16, CODA-18 | Retain the non-inference to quantum theory; no refreshed ranking or supersession claim about paper 122. |
| DES-20 | CODA-16 | Historical exact-tag verification of twelve names is not counted as this package's new replay. |
| DES-21 | CODA-18 | Self-hosting witness remains open. |
| DES-22 | CODA-13, CODA-18 | Every-solver language remains programme ambition; not a proved quantification. |
| DES-23 | CODA-11, CODA-19 | Keep residual, defect, observation, terminal, and grant distinct; neither records nor Booleans self-authenticate. |
| DES-24 | CODA-01..12, CODA-18 | Supersede the old “proves nothing” description: this edition includes elementary proofs, while claiming no new physical derivation or global closure. |
| DES-25 | CODA-15, CODA-18 | Preserve ten dated limitations in archived §7.1; do not present them as refreshed sibling-repository status. |
| DES-26 | CODA-18 | Preserve N1–N10 and their prompt-custody gaps; none is declared completed by this paper. |
| DES-27 | CODA-18 | Preserve D1–D9 as desired targets with historical blockers. |
| DES-28 | CODA-18 | Retain proposed notation in archived §8.1; it is not imposed on the new exposition or external repositories. |
| DES-29 | CODA-15, CODA-16, CODA-18 | Preserve the ladder's finite and conditional scope; no new global self-interpretation impossibility. |
| DES-30 | CODA-17, CODA-18 | Preserve refusal of foundation subsumption; replace analogy-as-proof language with explicit construction obligations. |
| DES-31 | CODA-16 | Preserve post-tag commit pins inside the original ledger; no refreshed PR or integration status is claimed. |

### Discipline ledger: fourteen entries

Source: Historical discipline claim ledger (CD-01..13).

| Legacy ID | Current destination | Disposition |
|---|---|---|
| CD-01 | CODA-19 | Retain the author-fixed name and FOC's separate object-theory role. |
| CD-02 | CODA-19 | Retain withdrawn aliases in the historical record. |
| CD-03 | CODA-01, CODA-02, CODA-18 | Research programme, narrowed: the local observational equivalence does not derive all ambient equality. |
| CD-04 | CODA-15, CODA-16 | External exemplar results remain historical reports with their custody limits; not freshly mechanized here. |
| CD-05a | CODA-15, CODA-18 | Proposed normal-form correspondence remains pin/verification pending in the source. |
| CD-05b | CODA-15, CODA-16 | Source-isolation and finite checks remain historical reports; this consolidation does not certify independence. |
| CD-06 | CODA-17, CODA-18 | Preserve withdrawal of subsumption and limit the relationship to a research target. |
| CD-07 | CODA-01, CODA-18 | Identity inversion remains programme positioning, not a foundation theorem. |
| CD-08 | CODA-13, CODA-18 | Finite scope is a model restriction; no claim that the ambient formal system has no universes. |
| CD-09 | CODA-05, CODA-17 | The explicit cochain law is retained; a general comparison with nonabelian higher structure is not proved here. |
| CD-10 | CODA-07, CODA-17 | Priced transport is stated with its own laws, with no equivalence to univalence. |
| CD-11 | CODA-19 | Preserve the source's withdrawal of its false comparison; no cross-foundation axiom-count ranking is asserted. |
| CD-12 | CODA-12, CODA-17 | Target remains OPEN. The shipped point-span candidate fails faithfulness; key uniqueness and cost lemmas are insufficient. |
| CD-13 | CODA-11, CODA-18 | Retain the authority and global-completion boundaries while allowing this edition's finite proofs and package completion. |

## Withdrawal and promotion rules

The source text “a count of one is a choice already spent upstream” is not
adopted as a general theorem: a singleton may follow from a proved constraint.
The source's identification-cost conjecture is not called a theorem here.
The historical permission diagram's unqualified “neither can select” is
replaced by the stated model and policy, without extending a symmetry
theorem beyond its regime. A post-search norm error is not automatically a
surviving obstruction, and a faithful-functor label is withdrawn for the
specific point-span candidate.

A later promotion must name the exact changed statement, assumptions,
source, proof or experiment, and remaining scope. It must update the paper,
this ledger, the machine index, and the changelog together. Old claims remain
recoverable through their original files and manifest hashes.

<a id="part-prim"></a>

## Primitive axiomatics (was ANA-110)

## Primitive Axiomatics of Finite Obstruction Calculus — Claim Ledger

**Paper Key:** `001_finite_obstruction_calculus/006_primitive_axiomatics`  
**Retired Paper Identity:** `FOC-000`  <!-- Retired 2026-08-18. Stamped from lean_identity_map.yaml, which describes the pre-rename tree, and restamped to the Paper Key above. Kept so an old citation to this code meets an explanation rather than nothing. -->

This file catalogs every substantive claim in Paper 000 with an exact claim type,
its governing hypotheses, and its proof location. It is the standalone companion to
the inline `### CLAIM-TYPE LEDGER` table in §2.4 of the paper. Where the two differ,
the paper is canonical; this file adds the per-claim hypothesis list and proof pointer.

Because the v2.2–v2.5 changelog already executed this rubric in place (Related Work,
falsifiability, worked example, NOT-CLAIMED box, inline claim tags, the S1–S7 open-lemma
list), the v2.5.1 pass was primarily **verification + ledger generation**. The v2.5.2
pass adds no new theorem: it front-loads the primitive-difference contract and revises
the finite degree-1 core upward to the public status already supported by the compiled
PaperFOC000 Lean targets.

Claim types (project standard, `paper_hygiene_standard.md` Part B):
`[PROVEN]`, `[PROVEN, CONDITIONAL + H1…Hn]`, `[STANDARD + citation]`,
`[CONJECTURE]`, `[INTERPRETIVE]`, `[OPEN]`, plus the corpus refinements
`[DEFINITION]`, `[WORKED EXAMPLE]`, `[SCOPE FENCE]`, and `[FRAMEWORK]`
(an engineering layer built on the diagnostics, not a foundational axiom).

---

### A. Front-matter, abstract, and scope (front matter; Abstract; §0.0–§0.2)

| # | Claim (location) | Type | Hypotheses / proof location |
|---|---|---|---|
| A1 | Main claim: obstruction is quotient residual; closure failure is its $d_1$-charge; measured magnitude is observer-selected (front matter; Abstract; §0.2) | `[PROVEN, CONDITIONAL + A0–A9]` | Aggregate of the exact sequence (§1.3), Theorem E (§1.3), and primal–dual duality (§1.6), each under its declared finite/separated hypotheses. Not a single theorem; a positioning of the degree-1 results. |
| A2 | "NOT CLAIMED" box: no universal $\ell^1$, no quantum mechanics, no Born rule, no Lorentz/physical gauge groups/coupling constants, no SO(k)/trace-norm/CPTP branches as primitive axioms, no authority from $(\Phi_1,\Gamma_2,R_{cl})$ alone, no $N(P)\!=\!\mathsf{DK}$ identity, no transport/role-coordination, no $Q^2/H^2$ composition theory, no reflective completion without H1–H5, no lift authority from mass alone (front matter; §0.2; §2.4 NOT CLAIMED) | `[SCOPE FENCE]` (non-claim) | Cross-checked against the body: no theorem in the paper asserts any fenced item. Reinforced by §0.1 gap-disposition table. |
| A3 | Related-work positioning: six nearest neighbors (classical cohomology/obstruction theory [Hatcher; Mac Lane]; convex duality / finite LP [Rockafellar]; functional-equation aggregation [Aczél]; sheaf-theoretic contextuality [Abramsky & Brandenburger]; persistent homology/TDA [Edelsbrunner & Harer]; matroid rank [Oxley]) with explicit "how this differs" (§0.0) | `[INTERPRETIVE / POSITIONING]` | Background anchors, "not claims of direct dependence unless explicitly stated" (§0.0 preamble). |
| A4 | Canonical gap disposition for Papers 000–020: seven cross-paper gaps placed in/out of scope (§0.1) | `[SCOPE / INTERPRETIVE]` | Narrow claim stated as a code block: finite carrier + cochain boundary + separated quotient + observer gauge ⇒ degree-1 residual + closure-charge diagnostics. |
| A5 | Falsifiability criterion: an application fails if it cannot specify a finite carrier, declared $d_0,d_1$ with $d_1d_0=0$, a scalar gauge / separated quotient norm, and a replayable $(\Phi_1,\Gamma_2,R_{cl})$; two implementations on the same declared carrier+gauge must return the same signature (§0.1) | `[FALSIFIABILITY CRITERION]` | Replay-determinism condition; instantiated by the §1.6 worked example, namespace `TriangleReplay` of [8.1.CodaPrimitiveAxiomatics.lean](lean4/Coda/Prim/Axiomatics.lean), and `code/prim/test_l000_replay.py`. |
| A6 | Standing Assumptions A0–A9 (finite carrier; declared ring; 2-truncated carrier; $d_1d_0=0$; separated $Q^1$; declared gauge $J$; fixed $\ell^1$ on $C^2$; attainment only when proved; observer = repair-compatible quotient; no authority) (§0.2) | `[DEFINITION / SCOPE]` | Each assumption established where cited; consolidated near the front, introducing no new commitment. |
| A7 | Primitive Difference Contract: Observed $\delta$ is distinguished from the repair generator $d_0$; typed local comparison under declared carrier, orientation/comparison, codomain/stalk, repair class, closure witness, observer gauge, and terminalizer boundary (§0.2; §1.0) | `[DEFINITION / SCOPE FENCE]` | Blocks type drift: primitive difference is not metric magnitude, ontology, or authority without the declared observer/terminalizer structure. |
| A8 | Formal-core certification boundary: the finite degree-1 core is EMBED-strength and Lean-backed; no derived-category, ISO/EQUIV/ADJOINT, higher-cohomology, Gromov-seminorm, cup-product, transport-coherence, or authority upgrade is claimed (§0.2; §2.4) | `[CERTIFICATION SUMMARY / SCOPE FENCE]` | Based on compiled package-local Lean 4 modules ([8.1.CodaPrimitiveAxiomatics.lean](lean4/Coda/Prim/Axiomatics.lean)) and exact Python replay (`code/prim/test_l000_replay.py`); records scope, not a new theorem. |

### B. Carrier-general defect system (§1.0)

| # | Claim (location) | Type | Hypotheses / proof location |
|---|---|---|---|
| B1 | Carrier-General Defect System: carrier $K$, stalks $\mathcal F(v)$, comparisons $r_{b,a}$, edge defect $\delta_e$, faithful scalar gauge $j_e:D_e\to\mathbb R_{\ge0}$ (§1.0) | `[DEFINITION]` | Scalar-valued **measurement** is the standing restriction; without it $\Phi_1$ is undefined (explicit Correction note). |
| B2 | Scalar specialization: stalks $=\mathbb R$, $r_{b,a}=\mathrm{id}$ recover $D(x,y)=y-x$ with antisymmetry/linearity/faithfulness (§1.0 Proposition) | `[PROVEN, CONDITIONAL]` — model instantiation | H: scalar stalks, identity comparison maps. Proof §1.0 (properties of subtraction on $\mathbb R$). Demoted from "theorem" to Proposition in v2.3. |

### C. Trace instrumentation bridge (§1.1)

| # | Claim (location) | Type | Hypotheses / proof location |
|---|---|---|---|
| C1 | Finite trace extraction + instrumentation map $\mathcal L_{\text{trace}}(\tau)=(P_\tau,\omega_\tau)$; cost signal is an injected boundary relation, outside the derived geometry (§1.1) | `[DEFINITION]` | — |
| C2 | Positive Residual Lemma: a finite trace with a closed loop whose costs are non-exact ($\omega_\tau\notin\operatorname{im}(d_0)$) in a faithful separated quotient forces $\Phi_1(P_\tau,\omega_\tau)>0$ (§1.1) | `[PROVEN, CONDITIONAL]` | H: faithful/separated quotient; $\omega_\tau\notin\operatorname{im}(d_0)$. The core linear-algebra fact is open-lemma **S2** (easy), already discharged inline by the lemma's proof. |
| C3 | Trace Instrumentation Bridge / "Lawvere shadow" reading (§1.1) | `[INTERPRETIVE]` | Naming analogy, **not** a derivation of metric obstruction from categorical undecidability (explicit). "(Lawvere Shadow)" removed from the heading in v2.5; the naming now lives only in this interpretive note. |

### D. Evaluation preorder and simplicial bridge (§1.2)

| # | Claim (location) | Type | Hypotheses / proof location |
|---|---|---|---|
| D1 | Evaluation Preorder construction: local directed comparability $\Rightarrow$ reflexive-transitive preorder $P=(V,E)$ (§1.2 Proposition) | `[STANDARD; proved for self-containment]` | Proof §1.2 (reflexive-transitive closure of $R$). |
| D2 | Simplicial bridge / 2-truncation: $P\to N(P)\to R[N(P)]\to$ normalized chains $\to$ dual cochains $\to$ 2-truncation gives $C^0=\mathbb R^V,C^1=\mathbb R^E,C^2=\mathbb R^{S_2}$ (§1.2) | `[STANDARD + MODEL CHOICE]` | H: chosen nerve/thickening, coefficient ring, truncation. Explicit non-claim: $N(P)$ is **not** directly identified with a Dold-Kan module (the comparison applies to the degree-reversed chain complex). |

### E. Cohomological split and the $\Phi\Gamma R$ signature (§1.3)

| # | Claim (location) | Type | Hypotheses / proof location |
|---|---|---|---|
| E1 | Coboundary $d_0$ (generates admissible exact repairs/local reference changes, distinguished from observed primitive difference $\delta$); $d_1$ on $C^1\to C^2$ (§1.3) | `[DEFINITION]` | $d_0$ is local typed comparison/repair boundary data, not a metric or authority signal by itself. |
| E2 | $d_1\circ d_0=0$ (§1.3) | `[PROVEN, CONDITIONAL]` | Automatic in the simplicial route ($\partial^2=0$ + antisymmetry of $D$); a **required certificate** for an arbitrary hand-chosen carrier (v2.5 scope clarification). |
| E3 | Quotient magnitude $\Phi_1:=\inf_f\lVert\delta-d_0f\rVert_J$; residual $h_1=\delta-d_0f^*$ when attained (§1.3) | `[DEFINITION]` | Induced by the prior choice of observer gauge $J$; $\Phi_1$ is not primitive. Attainment asserted only in finite dim / under proven closedness. |
| E4 | $Q^1=C^1/\operatorname{im}(d_0)$; descended closure map $\kappa^1([h])=d_1h$ is well-defined (§1.3) | `[PROVEN]` | Well-definedness: $h'=h+d_0\alpha\Rightarrow d_1h'=d_1h$ (uses E2). Lean: [KappaWellDefined.lean](lean4/Coda/Prim/Axiomatics.lean) (sorry-free). |
| E5 | Exact sequence $0\to H^1(P)\to Q^1(P)\xrightarrow{\kappa^1}\operatorname{im}(d_1)\to0$; extension, not canonical direct sum (§1.3) | `[PROVEN]` by construction ($H^1:=\ker\kappa^1$) | Proof §1.3. Splitting requires a chosen section (explicitly non-canonical). Lean: [ExactSequence.lean](lean4/Coda/Prim/Axiomatics.lean) (sorry-free). |
| E6 | **Theorem E** — $\Phi\Gamma$ obstruction signature bounds (6 points: non-negativity; $\Phi_1=0\!\iff\![h]=0$; $\Gamma_2=0\!\iff\![h]\in H^1$; $\Gamma_2\le\lVert d_1\rVert_{J\to1}\Phi_1$; no universal positive lower bound when $H^1\neq0$; $\Gamma_2$ norm-equivalent to dist-to-$H^1$ on $Q^1/H^1$) (§1.3) | `[PROVEN, CONDITIONAL + finite/separated quotient, faithful norm, bounded $d_1$]` | Proof §1.3 (six itemized parts). |
| E7 | Closure Ratio Bound $0\le R_{cl}([h])\le\lVert d_1\rVert_{J\to1}$ (§1.3 Corollary of Theorem E) | `[PROVEN, CONDITIONAL]` — corollary of Theorem E | Proof §1.3 (divide the Theorem-E bound by $\Phi_1>0$). Lean: [ClosureRatioBound.lean](lean4/Coda/Prim/Axiomatics.lean) supports the $\ell^1 \to \ell^1$ specialization only (sorry-free). |
| E8 | Normalized ratio $r_{cl}=R_{cl}/\lVert d_1\rVert_{J\to1}$ with explicit $d_1=0$ degeneracy guard (§1.3) | `[DEFINITION + guard]` | Defined only when $\lVert d_1\rVert_{J\to1}>0$; if $d_1=0$ all residuals are closed and $r_{cl}$ is degenerate ($0/0$). Guard added in v2.5. |
| E9 | $R_{cl}$-guarded repair policy: accepted transition sequence, lexicographic $\Phi\Gamma R$ rule, adaptive damage budget (§1.3) | `[FRAMEWORK]` (engineering layer, **not** a foundational axiom) | Banner-flagged "framework, not foundational axiom"; nothing in §1.0–§1.2 or the degree-1 diagnostics depends on it. |
| E10 | **Theorem — $R_{cl}$ Guarded Descent** ($\Phi_t$ strictly decreasing; $\Gamma_t\le R_{\max}\Phi_t$ for $t \ge 1$ or under $R_0 \le R_{\max}$; $\Phi_t\to0\Rightarrow\Gamma_t\to0$ for infinite runs; no infinite run drives $\Phi\to0$ with closure rupture bounded below) (§1.3) | `[PROVEN, CONDITIONAL]` | Proof §1.3. Per-step bound holds for finite or infinite sequences with initial condition $R_0 \le R_{\max}$; **limit clause holds for infinite sequences only** (v2.2 correction). |

### F. Conditional $\ell^1$ aggregation and observer taxonomy (§1.4)

| # | Claim (location) | Type | Hypotheses / proof location |
|---|---|---|---|
| F1 | Aczél-type representation $J_E(x)=g^{-1}(\sum_e g(j_e(x_e)))$; RE + standard regularity forces $g$ linear (§1.4) | `[STANDARD + citation]` (Aczél 1966) | Used only to **type when** additive $\ell^1$ is justified, never to claim $\ell^1$ universally. |
| F2 | Observer triple $\mathcal O=(\mathcal A,\mathcal M,\mathcal J)$; total observation $\mathrm{Obs}_{\mathcal O}(\delta)=\mathcal A(\{j_e(\delta_e)\})$; Replica-Extensive iff $N$-replica $=N\times$ (§1.4) | `[DEFINITION]` | — |
| F3 | **Theorem 003-A** — conditional $\ell^1$ aggregation: edge-decomposability + permutation invariance + positive homogeneity/convexity + arbitrary disjoint-component additivity + nondegeneracy $A_{\{e\}}(1) > 0 \Rightarrow\mathcal A(\{a_e\}) = c \sum_e a_e, c > 0$; unweighted $\sum_e a_e$ only after singleton normalization (§1.4) | `[PROVEN, CONDITIONAL]` (finite case); Aczél step is `[STANDARD + citation]` | Proof §1.4 (singleton partition + homogeneity + permutation + nondegeneracy + normalization). Without nondegeneracy, $c=0$ is admitted; without decomposability/homogeneity/convexity, non-linear Orlicz/$\ell^p$ aggregators survive. |
| F4 | Observer Class Taxonomy table ($\mathcal O_{\text{RE}}$ additive YES; max/mean/capped/correlated/sub-additive $\ell^p$ NO) (§1.4) | `[DEFINITION / CLASSIFICATION]` | Scalar $\ell^1$ appears only for the replica-extensive, maximal-symmetry, scalar-stalk observer. |
| F5 | **Theorem F** — disjoint additivity characterization (§1.4) | forward `[PROVEN]`; converse `[PROVEN, CONDITIONAL ON Component-Independence Axiom, Range Richness & Aczél (1966, §5.1.1)]` | Proof §1.4. Forward: additivity $\Rightarrow$ RE. Converse: RE $\Rightarrow$ arbitrary disjoint additivity isolated to the Component-Independence Axiom, dense/rich range of $J$, and Aczél's general associativity theorem (1966, §5.1.1, Theorems 1 and 2, pp. 236–243). PL-000-2 discharged as conditional on these declared literature axioms. |
| F6 | Companion dependency: §1.4's $\ell^1$-selection generalized in Paper 002 (Thm 4.2) and Paper 004 (Thm 1), both load-bearing (§1.4) | `[COMPANION POINTER]` | §1.4 states the finite scalar case only. |

### G. $M$-compatible classification — canonicalized to Paper 002 (§1.5)

| # | Claim (location) | Type | Hypotheses / proof location |
|---|---|---|---|
| G1 | $M$-compatible gauge definition (faithful, absolutely homogeneous, subadditive, $M$-contractive); global diagnostic $J_M(\delta)=\sum_e j_e(\delta_e)$; antitone classification (larger $M\Rightarrow$ fewer gauges) (§1.5) | `[DEFINITION]` + `[FRAMEWORK]` | Framework/classification layer, **not** a foundational axiom of the degree-1 calculus. |
| G2 | Provenance table: former Theorems A, B, C, D-1, D-2, D-3 (order reversal; max-symmetry $\Rightarrow\ell^1$; edge-transitive uniform $\ell^1$; orbit-weighted $\ell^1$; signed-permutation unconditional norms; diagonal-contraction monotone gauges) (§1.5) | `[PROVEN]` in **Paper 002** (provenance pointer) | Canonical proofs: Paper 002 §2.4 Cor 1, §2.4 Cor 2 / Thm 4.2, Prop 7.1, §5–6, §3.2, §3.3. Moved (not deleted) in v2.5 — Paper 000 stops duplicating Paper 002. Supporting Lemma **S1** (diagonal-contraction scaling) migrated to Paper 002 §3.3 with the D-3 canonicalization. |

### H. Dual observability and the worked example (§1.6)

| # | Claim (location) | Type | Hypotheses / proof location |
|---|---|---|---|
| H1 | **Theorem (Dual Observability) / (Primal–Dual Cohomological Duality)** — $\Phi([\delta])=\inf_f\lVert\delta-d_0f\rVert_1=\max_\psi\{\langle\psi,\delta\rangle:\lVert\psi\rVert_\infty\le1,\ d_0^*\psi=0\}$ (§1.6) | `[STANDARD]` Fenchel/LP; `[PROVEN]` finite application | Proof §1.6 by Fenchel strong duality on the finite-dimensional cochain complex. (Sign correction in Fenchel conjugate applied). Heading tag added v2.5.1. |
| H2 | Continuum boundary: replace $Q^1$ by the separated quotient $X/\overline{\operatorname{im}(d_0)}$; dual becomes a supremum over $\ker(d_0^*)\subset X^*$, not necessarily attained; continuum certificates are declared $\varepsilon$-approximate witnesses (§1.6) | `[SCOPE]` | Exact dual witnesses are finite-carrier certificates unless compactness/reflexivity/attainment is separately proved. |
| H3 | Worked Example — filled triangle, $\delta=(1,1,0)$: $\Gamma_2=2$ (closure charge), $\Phi_1=2$ (primal $f=(0,1,0)$ + dual witness $\varphi=(1,1,-1)$), $R_{cl}=1$, saturating $R_{cl}\le\lVert d_1\rVert_{1\to1}=1$; inline Python replay (Worked Example) | `[WORKED EXAMPLE]` — reproducible | Smallest non-closing triangle with a positive, dually-certified obstruction at maximal closure ratio. Mechanized by [TriangleReplay.lean](lean4/Coda/Prim/Axiomatics.lean) (sorry-free, `#print axioms`-audited) and verified by exact Python replay in [test_l000_replay.py](code/prim/test_l000_replay.py). Supports **S7**. |

### I. Observer passivity and epistemic quotients (§1.7)

| # | Claim (location) | Type | Hypotheses / proof location |
|---|---|---|---|
| I1 | Observer $=$ finite, deterministic, repair-compatible quotient map $\mathcal O:Q^1\to Q^1_{\mathcal O}$; finite family $\mathfrak O$ (§1.7) | `[DEFINITION]` | — |
| I2 | **Lemma O1** — observer passivity / no-creation: $\Phi_{\mathcal O}(\mathcal O(q))\le\Phi(q)$; observers cannot create obstruction (§1.7) | `[PROVEN, CONDITIONAL]` | Proof §1.7 (infimum of the fiber). Corollary: exact classes stay exact. Lean: [ObserverPassivity.lean](lean4/Coda/Prim/Axiomatics.lean) packages the passivity inequality and contrapositive non-creation condition (sorry-free). |
| I3 | **Lemma O2** — witness erasure bounds: $\mathcal O(q_w)=0\Rightarrow w$ is not a context witness relative to $\mathcal O$ (§1.7) | `[PROVEN, CONDITIONAL]` | Proof §1.7 (linearity of $\mathcal O$ + $p(x)=p(y)$). |
| I4 | **Proposition O3** — observer reconciliation / pullback: reports core-compatible iff $\exists q\in P(q_A,q_B)$ with $\Phi(q)>0$; **unique** shared core event only when the positive fiber is a singleton (§1.7) | `[PROVEN, CONDITIONAL]` | Proof §1.7. v2.4 correction: positive shared preimage establishes core-compatibility, not automatic uniqueness. |
| I5 | **Theorem O4** — observer poset / resolution bound: the **declared finite family** $\mathfrak O$, modulo equal kernels, is a finite poset with unique finest/coarsest when present (§1.7) | `[PROVEN, CONDITIONAL]` — declared **finite** family only | Proof §1.7. Explicit caveat: the set of **all** observer quotients over finite-dim $Q^1$ is generally infinite (v2.2 correction → open-lemma **S4**, easy). Lean: [ObserverFamilyPoset.lean](lean4/Coda/Prim/Axiomatics.lean) formalizes kernel preorder and kernel equivalence (sorry-free). |
| I6 | **Lemma O5** — no finer repair-compatible quotient observer: no observer exceeds the resolution of the core $Q^1$ (§1.7) | `[PROVEN, CONDITIONAL / DEFINITIONAL]` | Proof §1.7. Renamed "No Omniscient Observer"→present title in v2.5 and scoped to quotient observers of $Q^1$ (raw-data agents are out of scope). |
| I7 | **Proposition O6** — grammar cardinality / observer resolution bound: $\lvert Q^1_{\mathcal G}\rvert\le\lvert\operatorname{im}(r)\rvert\le\lvert\mathcal G\rvert$; bounded-length reports $\Rightarrow\le\sum_{\ell\le L}\lvert\Sigma\rvert^\ell$ (§1.7) | `[PROVEN]` by pigeonhole | Proof §1.7. Lean: [GrammarBound.lean](lean4/Coda/Prim/Axiomatics.lean) (sorry-free). |

### J. Contextual congruence, witness-rank, homotopy (§1.8)

| # | Claim (location) | Type | Hypotheses / proof location |
|---|---|---|---|
| J1 | Contextual congruence $x\sim y\iff p(x)=p(y)$; critical context witness $w=(x,y,c)$ with $x\sim y$ but $\rho(c)x\not\sim\rho(c)y$ as the lift trigger (§1.8) | `[DEFINITION]` | Boxed principle: obstruction mass alone does not force lift; context-visible non-congruence does. |
| J2 | **Theorem — Witness-Rank Invariance**: $\mathrm{wrank}(S)=\operatorname{rank}\mathcal M_{\mathsf{Wit}}(S)$ invariant under quotient-coordinate change and admissible isomorphism (§1.8) | `[PROVEN, CONDITIONAL]` on functoriality into $Q^1$ | Proof §1.8 (linear isomorphism preserves independence). Heading tag added v2.5.1. |
| J3 | Homotopy obstruction $\Theta(x;a,b)=p(\rho(a)x)-p(\rho(b)x)\in Q^1$ (§1.8.1) | `[DEFINITION]` | Fillers are licensed extensions, not assumed automatically. |
| J4 | **Proposition — Homotopy Path Defect Classification**: $\Theta$ closed non-exact $\iff\Theta\in\ker\kappa^1\setminus\{0\}=H^1\setminus\{0\}$; open $\iff\kappa^1(\Theta)\neq0$ (§1.8.1) | `[PROVEN, CONDITIONAL / DEFINITIONAL]` | Proof §1.8.1. Corrected to $Q^1$-consistent language and demoted to Proposition in v2.3; markdown artifact repaired in v2.5 → open-lemma **S3** (easy, definitional), discharged inline. |

### K. Reflective completion, descent, lift contracts (§1.9–§1.10)

| # | Claim (location) | Type | Hypotheses / proof location |
|---|---|---|---|
| K1 | Admissibility hypotheses H1–H5 (finite witness enumeration; finite generator class; termination; deterministic minimality; preservation discipline) (§1.9) | `[DEFINITION / AXIOM]` | The reflection exists only on $\mathsf{Raw}^{adm}$. |
| K2 | **Conditional Reflection**: under H1–H5 (stable under morphisms), $I:\mathsf{Cong}^{adm}\hookrightarrow\mathsf{Raw}^{adm}$ admits a left adjoint $F^{\mathrm{ref}}\dashv I$ (§1.9) | `[CONJECTURE, CONDITIONAL]` bounded by confluent constructor subcategories | Proof sketch §1.9. Step 6 assumes increment initiality (Lemma S6 / PL-000-1). Algorithmic morphism search (`code/prim/search_s6_countermodel.py`) shows that naive candidate increment maps $\eta$ fail the $\operatorname{Raw}^{\mathrm{adm}}$ morphism condition, so that unconditional initiality remains an open conjecture (Lemma S6 / PL-000-1). Formalized in Lean 4 [ConstructorIncrement.lean](lean4/Coda/Prim/Axiomatics.lean): `confluent_increment_initiality` and `confluent_system_hom_factorization` prove reflection holds under explicit surjectivity/congruence hypotheses, while `unconstrained_initiality_fails` proves unconstrained initiality fails. |
| K3 | Idempotent closure monad $T=I\circ F^{\mathrm{ref}}$, $T\circ T\cong T$; fixed points are congruence-complete systems (§1.9) | `[CONJECTURE, CONDITIONAL]` (on the reflection, hence on S6) | Conditional on K2; a failed budgeted run is a typed non-certification, not a disproof. |
| K4a | **Theorem (Finite-Budget Stopping)**: bounded budgets halt after at most $B$ admitted steps (§1.9.1) | `[PROVEN, CONDITIONAL]` | Proof §1.9.1. |
| K4b | **Theorem (Strict-Descent Termination)**: strict-descent on finite posets terminates (§1.9.1) | `[PROVEN, CONDITIONAL]` | Proof §1.9.1 (well-founded descent of the signature $\mu$ on a finite poset). Instantiates H3. |
| K4c | **Theorem (Terminal-Routing Exhaustiveness)**: stopped runs return exactly one value from the closed type `GtlaTerminal` (§1.9.1) | `[PROVEN, CONDITIONAL]` | Proof §1.9.1. |
| K5 | Lift contract $\Lambda=(w,E,m,F,U,\iota,\pi)$ with validity conditions V1–V6 (§1.10) | `[DEFINITION]` | — |
| K6 | **Lemma — Lift Contract Soundness**: a valid lift contract returns exactly one of {Resolved, Refined, Refused}, each carrying a tag-specific proof object; it cannot silently leave a witnessed non-congruence unresolved (§1.10) | `[PROVEN, CONDITIONAL / DEFINITIONAL]` (tag and proof-object exhaustiveness, not full lift soundness) | Proof §1.10 (terminal-tag partition + replayability + proof objects). |

### L. Extended Cohomology of Finite Simplicial and Cell Complexes (§2.0)

| # | Claim (location) | Type | Hypotheses / proof location |
|---|---|---|---|
| L1 | Finite abstract simplicial complex $K=(V,\Sigma)$ with ordered vertices, chain space $C_k(K;R)$, and dual cochain space $C^k(K;R)$ with coboundary $\delta^k$ (§2.0) | `[DEFINITION]` | Finite vertex set $V$, closed under non-empty subsets; free $R$-module generated by $\Sigma_k$. |
| L2 | **Theorem — Boundary and Coboundary Nilpotency**: $\partial_{k-1}\circ\partial_k=0$ and $\delta^k\circ\delta^{k-1}=0$ for all $k\ge1$ (§2.0) | `[PROVEN]` | Proof §2.0 by sign-alternating index cancellation of omitting pairs $(j,i)$ and algebraic adjoint duality. |
| L3 | Degree-$k$ quotient residual space $Q^k(K;R)=C^k(K;R)/\operatorname{im}(\delta^{k-1})$ and descended closure map $\kappa^k([h])=\delta^k h$ (§2.0) | `[PROVEN]` | Proof §2.0: well-definedness verified via $\delta^k\circ\delta^{k-1}=0$. |
| L4 | **Theorem — Degree-$k$ Exact Sequence**: $0\to H^k(K;R)\xrightarrow{\iota} Q^k(K;R)\xrightarrow{\kappa^k}\operatorname{im}(\delta^k)\to 0$ (§2.0) | `[PROVEN]` by construction | Proof §2.0: kernel-image exactness at $Q^k$ ($H^k:=\ker\kappa^k$) and canonical surjectivity onto $\operatorname{im}(\delta^k)$. |
| L5 | **Theorem — Generalized Theorem E (Degree-$k$ Signature Bounds)**: $\Phi_k=0\iff[h]=0$; $\Gamma_{k+1}=0\iff[h]\in H^k$; $\Gamma_{k+1}\le\|\delta^k\|_{1\to1}\Phi_k$; $0\le R_{cl}^{(k)}\le\|\delta^k\|_{1\to1}$ (§2.0) | `[PROVEN, CONDITIONAL]` on finite-dimensional carrier & faithful norm | Proof §2.0: linear operator norm on finite cochain spaces and infimum over $\operatorname{im}(\delta^{k-1})$. |
| L6 | **Theorem — Finite $\mathbb{Z}_p$ Torsion Coefficients & Bockstein Homomorphism**: Universal Coefficient Theorem split exact sequence, Bockstein connecting homomorphism $\beta:H^k(K;\mathbb{Z}_p)\to H^{k+1}(K;\mathbb{Z}_p)$, and non-orientable $\mathbb{R}P^2$ discrete torsion witness ($H^2(\mathbb{R}P^2;\mathbb{Z}_2)\cong\mathbb{Z}_2$) (§2.0) | `[STANDARD / PROVEN]` | Proof §2.0: standard homological algebra on finite complexes (Mac Lane 1995 §V.3). Non-zero mod-2 class generator has an integral lift whose coboundary is twice an integral 2-cochain; reduction of that half-coboundary is the non-zero Bockstein, while the lift is not a rational cocycle and rational cohomology contains no corresponding degree-1 class. Concrete 6-vertex $\mathbb{R}P^2$ triangulation witness mechanized by `compute_rp2_torsion_witness()` in `code/prim/l000_replay.py`. |
| L7 | **Theorem — Discrete Holonomy and Combinatorial Curvature**: connection $U\in C^1(K;G)$, holonomy $H(\sigma)=\prod_{e\in\partial\sigma}U(e)$, curvature 2-cochain $F=(\delta^1 A)\pmod{2\pi}$, and flat connection characterization $F\equiv0\iff[A]\in H^1(K;\mathbb{R}/2\pi\mathbb{Z})$ (§2.0) | `[DEFINITION / PROVEN]` | Proof §2.0: cyclic face boundary product; descended closure map $\kappa^1([A])=F$ identifies closure failure with field strength curvature. |

### M. Discrete Mathematical Physics and Combinatorial Conservation Laws (§2.1)

| # | Claim (location) | Type | Hypotheses / proof location |
|---|---|---|---|
| M1 | **Theorem — Discrete Gauge Orbits as Quotient Moduli**: local gauge transformations $\lambda\in C^0(K;\mathbb{R})$, configuration orbit moduli $\mathcal{M}_{\text{gauge}}=C^1(K;\mathbb{R})/\operatorname{im}(d_0)\equiv Q^1(K)$, Wilson loop invariance $W_\gamma(A+d_0\lambda)=W_\gamma(A)$, and gauge invariance of closure charge $\Gamma_2([A])$ (§2.1) | `[PROVEN, CONDITIONAL]` on finite cochain spaces | Proof §2.1: affine cosets modulo $d_0$ boundary shifts; 1-cycle pairing $\langle d_0\lambda,\gamma\rangle=\langle\lambda,\partial_1\gamma\rangle=0$. |
| M2 | Discrete divergence operator $d_0^*:C^1(K)\to C^0(K)$ and discrete Gauss law constraint $d_0^* E = \rho$ (§2.1) | `[DEFINITION]` | Inner product adjoint $\langle d_0^* E, f\rangle_0 = \langle E, d_0 f\rangle_1$. |
| M3 | **Theorem — Combinatorial Charge Conservation via $d_0\mathbf{1}=0$**: constant potential satisfies $d_0\mathbf{1}=\mathbf{0}$, forcing $\sum_{v\in V}\rho(v)=\langle\mathbf{1},d_0^* E\rangle=0$ on closed finite complexes; dual witness feasibility corresponds to sourceless electric flux fields $d_0^*\psi=0$ (§2.1) | `[PROVEN]` exact algebraic identity | Proof §2.1: $(d_0\mathbf{1})(e)=1-1=0$, yielding $\langle d_0\mathbf{1},E\rangle=0$ identically. |
| M4 | **Theorem — Discrete Bianchi Identity & Monopole Absence**: $d_2 F = d_2(d_1 A)\equiv 0$ in $C^3(K)$; net magnetic flux through the boundary of any 3-cell vanishes identically $\sum_{i=0}^3 (-1)^i F(\sigma_i)=0$ (§2.1) | `[PROVEN]` via $d_2\circ d_1=0$ | Proof §2.1: coboundary nilpotency applied to 3-complexes; establishes zero discrete magnetic monopoles in exact cochain calculus. |
| M5 | **Theorem — Combinatorial Continuity Equation and Discrete Noether Laws**: discrete continuity $\rho_{t+1}-\rho_t+d_0^* J_t=0$ conserves total mass $M_{t+1}=M_t$ across all clock steps $t\in\mathbb{Z}$ without continuum limits; simplicial automorphism group $\operatorname{Aut}(K)$ yields invariant cochain projectors commuting with $H$-equivariant discrete updates ($P_H \circ T = T \circ P_H$) (§2.1) | `[PROVEN]` | Proof §2.1: vertex summation eliminates divergence via $d_0\mathbf{1}=0$; commuting projector algebra for symmetry subgroup $H\le\operatorname{Aut}(K)$; exact vector conservation holds when $P_H \circ T = P_H$. |

### N. Finite Quantum Obstruction Calculus and Non-Commutative ℓ¹ Structure (§2.2)

| # | Claim (location) | Type | Hypotheses / proof location |
|---|---|---|---|
| N1 | Local matrix algebras $\mathcal{A}_v=\mathcal{B}(\mathcal{H}_v)=M_{d_v}(\mathbb{C})$, density state spaces $\mathcal{S}(\mathcal{H}_v)$, and directed CPTP quantum channels $\mathcal{E}_e$ (§2.2) | `[DEFINITION]` | Finite-dimensional complex Hilbert spaces $d_v<\infty$; completely positive trace-preserving maps. |
| N2 | **Theorem — Quantum Phase 2-Cocycles and Klein-4 Pauli Obstruction**: projective unitary representations $U(g)U(h)=\omega(g,h)U(gh)$, 2-cocycle identity $\omega\in Z^2(G;U(1))$, phase re-gauging coboundary $\delta^1\lambda$, quantum phase obstruction $[\omega]\in H^2(G;U(1))$, and non-trivial finite witness on $\mathbb{C}^2$ via Pauli matrices ($[\omega]\ne0\in H^2(\mathbb{Z}_2\times\mathbb{Z}_2;U(1))\cong\mathbb{Z}_2$) (§2.2) | `[PROVEN, CONDITIONAL]` on finite projective representations | Proof §2.2: operator associativity forces 2-cocycle equation; Pauli anticommutation $\sigma_x\sigma_z=-\sigma_z\sigma_x$ certifies non-trivial obstruction class. |
| N3 | **Theorem — Schatten-1 Trace-Norm Oblique Projections & Dual Witness Certificates**: Schatten-1 norm $\|A\|_1=\operatorname{Tr}\lvert A\rvert$, trace-norm projection set $P_V^{\|\cdot\|_1}(L)=\arg\min_{X\in V}\|X-L\|_1$ on a closed linear subspace $V \subset M_d(\mathbb{C})$, non-strict convexity and set-valued argmin, optimal dual witness certificate $W\in\partial\|\cdot\|_1(Q)$ with $\|W\|_\infty\le1$, and non-commutative Fenchel strong duality $\Phi_1([L])=\max_{W \in V^\perp, \|W\|_\infty \le 1}\operatorname{Re}\operatorname{Tr}(W^\dagger L)$ (§2.2) | `[PROVEN, CONDITIONAL]` on finite matrix dimensions & closed linear subspaces | Proof §2.2: Fenchel-Rockafellar strong duality on $M_d(\mathbb{C})$ with real pairing $\operatorname{Re}\operatorname{Tr}$; subdifferential evaluation on singular value decomposition $Q=U\Sigma V^\dagger$. |
| N4 | **Theorem — Quantum Observer Passivity (Ruskai Trace-Distance Contractivity)**: for any CPTP channel $\mathcal{E}$ and density matrices $\rho,\sigma\in\mathcal{S}(\mathcal{H})$, $\|\mathcal{E}(\rho)-\mathcal{E}(\sigma)\|_1\le\|\rho-\sigma\|_1$; non-commutative realization of Lemma O1 (§2.2) | `[PROVEN]` | Proof §2.2: Jordan-Hahn spectral decomposition $\Delta=P-Q$ ($P,Q\ge0,PQ=0$), complete positivity, trace preservation, and triangle inequality. |

### P. Adversarial Boundary Adjudication Protocol (§2.3)

| # | Claim (location) | Type | Hypotheses / proof location |
|---|---|---|---|
| P1 | Four-tier boundary architecture: candidate generation, adversarial counter-analysis, scope delimitation verdicts, formal verification (§2.3) | `[FRAMEWORK]` | Operational protocol governed by formal boundary contract and adjudicated in Section 2.3 matrix. |
| P2 | Bout 1 Adjudication Receipt: Simplicial Generalization & Torsion Traps (rejects infinite manifolds; restricts to finite simplicial complexes over fields/$\mathbb{Z}_p$; approves Theorems L1–L7) (§2.3) | `[ADJUDICATION RECEIPT]` PASS_WITH_RESTRICTIONS | Adjudication Table §2.3: counter-analysis exposes $\mathbb{R}P^2$ mod 2 torsion trap; verdicts strip continuous de Rham hype. |
| P3 | Bout 2 Adjudication Receipt: Discrete Gauge Physics vs Continuum Field Hype (excises continuous Maxwell/Lorentz claims; approves Theorems M1–M5 under combinatorial boundary identities) (§2.3) | `[ADJUDICATION RECEIPT]` REJECT_AND_STRIP_HYPE | Adjudication Table §2.3: counter-analysis exposes boundary current leakage; verdicts enforce exact combinatorial identities $d_0\mathbf{1}=0$. |
| P4 | Bout 3 & 4 Adjudication Receipt: Quantum Phase Cocycles / Trace Norm Projections & S6 Audit (quarantines Born rule; approves Theorems N1–N4; preserves S6 OPEN status) (§2.3) | `[ADJUDICATION RECEIPT]` REJECT_FATAL_OVERREACH / PASS_RESTRICTED | Adjudication Table §2.3: counter-analysis exposes Gleason topological failure; verdicts fence Born rule into NOT CLAIMED box and preserve Conjecture K2 status. |

### Q. Withdrawn Claims Register

In accordance with Epistemic Integrity and Claim Discipline (R1), assertions or formulations withdrawn during refinement are recorded below with explicit rationale:

| # | Prior Formulation / Claim | Disposition | Rationale |
|---|---|---|---|
| W1 | Unconstrained categorical reflection $F^{\mathrm{ref}} \dashv I$ on the unconstrained category $\mathsf{Raw}^{adm}$ | `[WITHDRAWN, OPEN / UNPROVED]` | Unconstrained reflection is withdrawn; naive candidate increments fail $\operatorname{Raw}^{\mathrm{adm}}$ morphisms in `code/prim/search_s6_countermodel.py` (search inconclusive; no empirical support claimed), and unconstrained initiality fails in abstract model `ConstructorIncrement.lean`. S6 remains an open research obligation (PL-000-1). Replaced by conditional subcategory reflection K2. |
| W2 | Trace Lawvere Shadow as a formal derivation of metric obstruction from categorical undecidability | `[WITHDRAWN as mathematical derivation]` | Retained solely as an interpretive naming analogy (Claim C3) in v2.5; metric obstruction is established independently via convex optimization. |
| W3 | Theatrical Bulgakov adjudicator dialogues as primary mathematical text in §2.3 | `[WITHDRAWN from normative body]` | Quarantined in v2.8 and superseded by formal boundary adjudication table in §2.3. |

---

### Formalization and replay map

The claim types above are the paper's. This table says how much of each claim the Lean
and Python actually check; where the Lean is weaker than the claim type, the claim
outside the Lean rests on the prose proof. All Lean declarations are in
[8.1.CodaPrimitiveAxiomatics.lean](lean4/Coda/Prim/Axiomatics.lean), namespace `Aleph.Models.CodaAxiomatics`.
It compiles with Lean 4.35.0 and its `#print axioms` output names only `propext`,
`Quot.sound` and `Classical.choice`. Python tests are in
[test_l000_replay.py](code/prim/test_l000_replay.py).

| Claim | What is checked | Lean declaration(s) | Python test |
|---|---|---|---|
| A1 | covers the kernel/range step only | `kernel_range_exact_by_construction` | `test_primal_evaluation_and_suboptimality` |
| A5 | worked-triangle certificate | `triangle_replay_certificate` | `test_duality_gap_zero_and_signature` |
| A8 | the list below | `triangle_replay_certificate`, `kappa_well_defined`, `kernel_range_exact_by_construction`, `closure_ratio_bound`, `observer_passivity`, `observer_kernel_preorder`, `pigeonhole_resolution_limit`, `confluent_increment_initiality` | `test_duality_gap_zero_and_signature` |
| E2 | `MECHANIZED` for the worked triangle only | `triangle_d1_d0_eq_zero` | `test_d1_d0_nilpotency_arbitrary_potentials` |
| E4 | `MECHANIZED` | `kappa_well_defined` | `test_duality_holds_for_scaled_defects` |
| E5 | `CONDITIONAL LEMMA`: kernel/range exactness by construction, not the full cochain sequence | `kernel_range_exact_by_construction` | `test_primal_evaluation_and_suboptimality` |
| E7 | `ILLUSTRATIVE MODEL`: natural-number division bound, not the operator-norm statement | `closure_ratio_bound` | `test_duality_gap_zero_and_signature` |
| H1 | `MECHANIZED` for the worked triangle only; the general duality is prose/standard | `triangle_replay_certificate` | `test_duality_gap_zero_and_signature` |
| H3 | `MECHANIZED` (finite worked example) | `triangle_rcl_eq_one` | `test_dual_witness_validity` |
| I2 | `CONDITIONAL LEMMA`: takes the contraction premise as a hypothesis | `observer_passivity` | `test_cptp_channel_evolution_and_observer_passivity` |
| I5 | `CONDITIONAL LEMMA`: kernel preorder and equivalence only | `observer_kernel_preorder` | — |
| I7 | `MECHANIZED` | `pigeonhole_resolution_limit` | — |
| K2 (S6) | `CONDITIONAL LEMMA` on the restricted subcategory; the countermodel search is inconclusive; S6 stays OPEN | `confluent_increment_initiality` | `test_countermodel_search_execution` |

Claims with no row have no Lean or Python check: they are prose, standard, definition or
scope statements as typed above.

---

### Boundary fences

These restate and extend row A2.

- No spacetime relativity, Lorentz symmetry, Riemannian curvature, Einstein equations or
  Yang-Mills theory is derived. $\Gamma_2$ is a *closure charge*, not a curvature. The
  holonomy cochain of row L7 is a combinatorial object on a finite complex.
- Quantum state spaces and the Born rule are not derived from $\Phi_1$. Rows N1–N4 take
  finite-dimensional matrix algebras and channels as given.
- $N(P)$ is not identified with a Dold-Kan module without the choices listed in row D2.
- A signature or terminal routing confers no authority.
- Obstruction mass alone never forces a lift; a context witness is required (row J1).
- The reflection $F^{\mathrm{ref}} \dashv I$ and its monad are conjectural while S6 is open.
  They must not be cited as proved.

---

### Summary of open / upgrade obligations (cross-ref to global proof ledger)

The genuinely open items — those that would close a gap or upgrade a conditional claim —
are registered in the dated global ledger
`omega_engine/research/proof_ledger_20260609.md` under the new **Paper 000 (proper)** section.
The compiled finite-core anchors are recorded separately below as formalized support, not future work.

| S-label | Obligation | Strengthens | Status | Global ledger ID |
|---|---|---|---|---|
| S6 | Initiality-to-reflection (the key obligation) | Conditional Reflection (§1.9): `[CONJECTURE, CONDITIONAL]` | OPEN [CONJECTURE, CONDITIONAL]; naive candidate increment search is inconclusive (0 valid morphisms generated in naive family; 0 tested); minimal open lemma stated with full precision; K2 strictly preserved as `[CONJECTURE, CONDITIONAL]` | **PL-000-1** (canonical home; cross-ref PL-002-3, PL-003-B) |
| S5 | Component-independence for Theorem F | Converse of Theorem F (§1.4) | DISCHARGED CONDITIONALLY — Component-Independence Axiom formalized with Aczél (1966, §5.1.1) citation isolation | **PL-000-2** |
| S7 | Reproducibility certificate for the worked triangle | Links the §1.6 worked example to a checked artifact | DISCHARGED — namespace `TriangleReplay` of [8.1.CodaPrimitiveAxiomatics.lean](lean4/Coda/Prim/Axiomatics.lean) and `code/prim/test_l000_replay.py` | **PL-000-3** (discharged) |
| S1 | Diagonal-contraction scaling | former Theorem D-3 (now Paper 002 §3.3) | MIGRATED to Paper 002 with the D-3 canonicalization | (Paper 002 territory; see §1.5 / G2) |
| S2 | Positive finite-trace residual | §1.1 trace lemma (C2) | Discharged inline; optional Lean hardening only | (not open) |
| S3 | Quotient homotopy classification | §1.8.1 homotopy proposition (J4) | Discharged inline (v2.3); definitional | (not open) |
| S4 | Finite observer-family poset | Theorem O4 (I5) | Discharged inline (v2.3); mechanized by Lean namespace `ObserverFamilyPoset` of [8.1.CodaPrimitiveAxiomatics.lean](lean4/Coda/Prim/Axiomatics.lean) | (not open) |

**Definition-as-theorem audit result:** the nine remaining bare `Theorem` headings were
examined — Theorem 003-A conditional $\ell^1$ aggregation (§1.4), Theorem F disjoint additivity
(§1.4), Dual Observability / Primal–Dual Duality (§1.6), $R_{cl}$ Guarded Descent (§1.3),
Witness-Rank Invariance (§1.8), Finite-Budget Stopping (§1.9.1), Strict-Descent Termination (§1.9.1),
Terminal-Routing Exhaustiveness (§1.9.1). **PASS:** each is a genuine
universally-quantified statement with a present proof, not a definition relabeled. This pass
added heading-level type tags to them for consistency with the §2.4 ledger (v2.5.1). Prior
passes had already demoted the genuine over-claims (Carrier-General Defect → Proposition;
Trace "Lawvere Shadow" split into a `[PROVEN, CONDITIONAL]` Lemma + an `[INTERPRETIVE]` note;
Closure Ratio → Corollary; O5 → Lemma; Lift Contract Soundness → Lemma; Conditional Reflection
→ `[CONJECTURE, CONDITIONAL]`). **No definition is presented as a theorem in Paper 000.**

<a id="part-foc"></a>

## FOC (was ANA-108)

## Claim Ledger — Finite Obstruction Calculus: Exact quotient diagnostics, dual witnesses, two-stage coherence, and transport (CODA-FOC)

**Paper Key:** `000_coda/foc`  
**Paper Identity:** `CODA-FOC` (`paper.md`, version: `3.2.1`)  
**Date:** 2026-09-28  

This ledger catalogs all mathematical definitions, theorems, corollaries, propositions, and scope fences in `paper.md`. All claims are framed strictly under exact finite-dimensional cochain complexes, discrete polyhedral geometry, and exact rational linear programming duality.

The finite conformance evidence for FOC-T2 and FOC-C1 includes
`code/foc/tests/test_foc_conformance.py`: seven exact quotient cases and a
regression showing that one feasible left-kernel vector can miss an
obstruction. These examples supplement the stated proofs; the tests do
not establish the universal theorems.

Reproducible local test nodes are `test_foc_conformance.py::test_exact_quotient_conformance` and `test_foc_conformance.py::test_one_feasible_kernel_vector_can_miss_an_obstruction`. They attest to the finite cases only.

---

### 1. Algebraic & Discrete Cochain Foundation

The mathematical substrate is a finite cochain complex of finite-dimensional real spaces (with exact rational representations in software):
$$C^0 \xrightarrow{d_0} C^1 \xrightarrow{d_1} C^2 \quad \text{with} \quad d_1 \circ d_0 = 0,$$
augmented by an auxiliary stage-2 linear repair space $U^2 \xrightarrow{a_2} C^2$, and strictly positive observer coordinate weight vectors $w_1 \in \mathbb{R}_{>0}^{\dim C^1}$ and $w_2 \in \mathbb{R}_{>0}^{\dim C^2}$.

Linear repair subspaces are defined by exact linear images:
$$M_1 := \operatorname{im}(d_0) \subseteq C^1, \qquad M_2 := \operatorname{im}(a_2) \subseteq C^2.$$
Quotient spaces and weighted $\ell_1$ quotient seminorms:
$$Q^1 := C^1 / M_1, \qquad Q^2 := C^2 / M_2,$$
$$\Phi_1([x]) := \min_{f \in C^0} \|x + d_0 f\|_{1, w_1}, \qquad \Gamma_2([d_1 x]) := \min_{u \in U^2} \|d_1 x + a_2 u\|_{1, w_2}.$$

The stage-2 defect evaluation is invariant under all stage-1 repairs: $d_1(x + d_0 f) = d_1 x$ since $d_1 d_0 = 0$.

---

### 2. Claim-by-Claim Mathematical Matrix

| ID | Claim Statement | Type | Discrete Complex Structure | Explicit Hypotheses | Proof Mechanism | Precise Bounds | Verification Evidence |
|---|---|---|---|---|---|---|---|
| **FOC-D1** | Valid finite obstruction packet contract | DEFINITION | Finite real spaces $C^0, C^1, C^2, U^2$ and linear maps $d_0, d_1, a_2$ | $\dim C^i < \infty$, all matrix entries finite, $d_1 d_0 = 0$ exactly, $w_1 > 0, w_2 > 0$ strictly | Definitional contract and input validation | Dimensions match; entries finite; $w_{k, i} > 0$ strictly | Python `FiniteObstructionPacket.validate`; `test_invalid_packets_and_dimensions_are_refused` |
| **FOC-T1** | Quotient values are attained norms on $Q^1$ and $Q^2$ | THEOREM | Quotient vector spaces $Q^1 = C^1/M_1$, $Q^2 = C^2/M_2$ with weighted $\ell_1$ norm | $M \subseteq C$ linear subspace, $w \in \mathbb{R}_{>0}^{\dim C}$ | Finite-dimensional polyhedral coercivity; compactness of sublevel sets $M \cap \{m : \|m\|_{1, w} \le 2 \|x\|_{1, w}\}$ | Minimum attained: $\exists f^*, \Phi_1([x]) = \|x + d_0 f^*\|_{1, w_1} \ge 0$; $\Phi_1([x]) = 0 \iff x \in M_1$ | Analytic proof in §2; Python LP solver; exact rational `LinearRepairProblem` |
| **FOC-T2** | Full-subspace strong LP duality equality | THEOREM (Python certificate; Lean duality open) | Dual linear program over polyhedral polar cone | Repair matrix $A$ spanning full subspace $M = \operatorname{im}(A)$, strictly positive weights $w > 0$ | Strong duality of linear programming over closed convex polyhedra, **certified here by exact rational Python**, not by a Lean simplex/duality development | $\min_y \|x + Ay\|_{1, w} = \max_z \{ z^T x : A^T z = 0, \vert z_i \vert \le w_i \}$; duality gap $= 0$ on the Python certificate | §2 LP proof; Python exact primal/dual solver; `test_l1_l2_counterexample`, `test_generator_closure_counterexample`. Lean polyhedral duality remains an open formalization target. |
| **FOC-C1** | Exact dual separation of nonzero quotient classes | COROLLARY | Dual pairing between $Q^1$ and annihilator subspace $(M_1)^\circ$ | Finite dimension, $x \notin M_1$ | Farkas lemma / Hahn-Banach separation for polyhedra combined with FOC-T2 | $[x] \neq 0 \iff \exists z \in \mathbb{R}^{\dim C_1}: A^T z = 0, \vert z_i \vert \le w_i, z^T x > 0$ | §2 corollary; Lean 4 `Algebra.lean` (`Coda.FOC.separator_exists` in `FOC.lean`, within `{propext, Classical.choice, Quot.sound}`). Full polyhedral dual box bounds certified by Python. |
| **FOC-D2** | Hash-bound primal/dual certificate contract | DEFINITION | Cryptographic & algebraic witness record $(y, r, z, \text{val}, h_{\text{in}})$ | Primal feasibility $r = x + Ay$, dual feasibility $A^T z = 0, \vert z_i \vert \le w_i$, objective equality $w^T \vert r \vert = z^T x$ | Algorithmic certificate verification | Duality gap $\vert w^T \vert r \vert - z^T x \vert = 0$; hash digest $h_{\text{in}} = \operatorname{SHA256}(\text{packet}, x)$ | Python `quotient_certificate`; `LinearRepairProblem` rational witness verification |
| **FOC-T3** | Exhaustive and mutually exclusive diagnostic trichotomy | THEOREM | Partition of state space $C^1$ into 3 disjoint diagnostic sectors | Valid packet (FOC-D1), vector $x \in C^1$, $d_1 d_0 = 0$ | Disjoint case analysis on $[0, \infty) \times [0, \infty)$: $\Phi_1 = 0 \implies \Gamma_2 = 0$ | Exactly one outcome holds: `ExactRepair` ($\Phi_1 = 0$), `CoherentResidual` ($\Phi_1 > 0, \Gamma_2 = 0$), `NonclosedDefect` ($\Phi_1 > 0, \Gamma_2 > 0$) | Lean 4 `TerminalCompleteness.lean` mechanizes the abstract decidable partition; `L20AKernel.lean` formalizes zero/positive separation conditional on declared primitives; Python `test_total_trichotomy` |
| **FOC-P1** | Observer positivity preserves quotient nullity | PROPOSITION | Conformal weight variation $w \mapsto w'$ with $w, w' \in \mathbb{R}_{>0}^{\dim C}$ | Strictly positive weight vectors $w, w' > 0$ | Equivalence of norms in finite dimensions and strict positivity of coordinate weights | $\Phi_{1, w}([x]) = 0 \iff [x] = 0 \iff \Phi_{1, w'}([x]) = 0$; values may vary, nullity invariant | §3 proof; Python `test_zero_and_negative_weight_is_refused` |
| **FOC-T4** | Additive direct-sum composition law | THEOREM | Direct sum of cochain complexes $P \oplus P'$ | Packets $P, P'$ valid; block-diagonal maps $d_k \oplus d_k'$, concatenated weights $(w, w')$ | Block-diagonal separability of linear constraints and $\ell_1$ norm additivity | $\Phi_{1, P \oplus P'}([x, x']) = \Phi_{1, P}([x]) + \Phi_{1, P'}([x'])$; $\Gamma_{2, P \oplus P'} = \Gamma_{2, P} + \Gamma_{2, P'}$ | §4 proof; Python `test_direct_sum_additivity` |
| **FOC-T5** | Compatible chain transport quotient Lipschitz bounds | THEOREM | Morphism of cochain complexes $T: P \to P'$ with commute squares | $T_1 d_0 = d_0' T_0$, $T_2 d_1 = d_1' T_1$, $T_2 a_2 = a_2' S_2$, bounded operator norms $\|T_i\|_{1, w \to w'} \le L_i$ | Functorial descent to quotient spaces and submultiplicativity of operator seminorms | $\Phi_1'([T_1 x]) \le L_1 \Phi_1([x])$; $\Gamma_2'([T_2 d_1 x]) \le L_2 \Gamma_2([d_1 x])$ | §5 proof; Python `test_identity_transport_and_norm`, `test_transport_reports_broken_square` |
| **FOC-NC1** | Diagnostic does not infer terminal stabilization or authority | SCOPE FENCE | Operational boundary between diagnosis and sovereign admission | All packets and outcomes | Definitional separation and firewall enforcement | unconditionally; finite stabilization requires complete concrete-registry replay; external authority is not established | §6 prose; Python `test_terminal_firewall` |

---

### 3. Detailed Specifications with Hypotheses and Bounds

#### 3.1 Mathematical Complex & Boundary Bounds

##### FOC-D1: Valid Packet Contract

- **Hypotheses:** Real vector spaces $C^0, C^1, C^2, U^2$ with finite integer dimensions $n_0, n_1, n_2, m_2 \ge 0$. Matrices $d_0 \in \mathbb{R}^{n_1 \times n_0}$, $d_1 \in \mathbb{R}^{n_2 \times n_1}$, $a_2 \in \mathbb{R}^{n_2 \times m_2}$. Weight vectors $w_1 \in \mathbb{R}^{n_1}$, $w_2 \in \mathbb{R}^{n_2}$.
- **Conditions:**
  1. Dimension compatibility: $\operatorname{cols}(d_0) = n_0$, $\operatorname{rows}(d_0) = n_1 = \operatorname{cols}(d_1)$, $\operatorname{rows}(d_1) = n_2 = \operatorname{rows}(a_2)$, $\operatorname{cols}(a_2) = m_2$.
  2. Coboundary nilpotence: $\|d_1 d_0\|_\infty = 0$ (exact algebraic zero).
  3. Weight strict positivity: $\min_i w_{1, i} > 0$ and $\min_j w_{2, j} > 0$.
- **Refusal Behavior:** Any packet failing these conditions is rejected with `ValueError` or `TypeError` prior to optimization.

##### FOC-T1 & FOC-T2: Quotient Norm Attainment and LP Duality

- **Hypotheses:** Subspace $M = \operatorname{im}(A)$ where $A \in \mathbb{R}^{n \times m}$, weight vector $w \in \mathbb{R}_{>0}^n$, input vector $x \in \mathbb{R}^n$.
- **Primal Problem:** $\min_{y \in \mathbb{R}^m, r^+, r^- \ge 0} \sum_{i=1}^n w_i (r_i^+ + r_i^-)$ subject to $x + A y = r^+ - r^-$.
- **Dual Problem:** $\max_{z \in \mathbb{R}^n} z^T x$ subject to $A^T z = 0$ and $-w_i \le z_i \le w_i$ for all $i \in \{1, \dots, n\}$.
- **Bounds:**
  - Primal objective $\|x + A y\|_{1, w} \ge 0$.
  - Dual box constraint: $|z_i| \le w_i$ for every $i \in \{1, \dots, n\}$, equivalently $\max_i \frac{|z_i|}{w_i} \le 1$.
  - Exact zero duality gap: $\sum_{i=1}^n w_i \vert r_i^* \vert - z^{*T} x = 0$.
- **Full-Subspace Requirement:** Annihilation $A^T z = 0$ applies to the full span $\operatorname{im}(A)$, not a proper generating subset.

##### FOC-T3: Exhaustive Diagnostic Trichotomy

- **Hypotheses:** Valid packet $P$, defect vector $x \in C^1$.
- **Partition:**
  1. `ExactRepair`: $\Phi_1([x]) = 0$. Implies $x \in \operatorname{im}(d_0)$, whence $d_1 x = 0 \in \operatorname{im}(a_2)$, so $\Gamma_2([d_1 x]) = 0$.
  2. `CoherentResidual`: $\Phi_1([x]) > 0$ and $\Gamma_2([d_1 x]) = 0$. The defect is non-exact at stage 1, but its boundary defect vanishes in the stage-2 quotient.
  3. `NonclosedDefect`: $\Phi_1([x]) > 0$ and $\Gamma_2([d_1 x]) > 0$. The defect is obstructed at both stage 1 and stage 2.
- **Exclusivity & Totality:** Disjoint union $\mathbb{R}^{n_1} = \mathcal{S}_1 \sqcup \mathcal{S}_2 \sqcup \mathcal{S}_3$. The Lean sources mechanize the abstract decidable partition and a separation kernel conditional on primitives P1–P4. The numerical quotient construction and its trichotomy are proved in prose and exercised by exact Python examples.

##### FOC-T4: Direct-Sum Additivity

- **Hypotheses:** Packets $P = (C, d, a, w)$ and $P' = (C', d', a', w')$. Direct sum packet $P \oplus P'$ with block maps:
  $$d_0^{\oplus} = \begin{pmatrix} d_0 & 0 \\ 0 & d_0' \end{pmatrix}, \quad d_1^{\oplus} = \begin{pmatrix} d_1 & 0 \\ 0 & d_1' \end{pmatrix}, \quad a_2^{\oplus} = \begin{pmatrix} a_2 & 0 \\ 0 & a_2' \end{pmatrix}, \quad w_1^{\oplus} = (w_1, w_1').$$
- **Additivity Bound:**
  $$\Phi_{1, P \oplus P'}\left(\begin{bmatrix} x \\ x' \end{bmatrix}\right) = \Phi_{1, P}([x]) + \Phi_{1, P'}([x']).$$

##### FOC-T5: Quotient Lipschitz Bounds under Transport

- **Hypotheses:** Packets $P, P'$ and linear maps $T_0: C^0 \to C'^0$, $T_1: C^1 \to C'^1$, $T_2: C^2 \to C'^2$, $S_2: U^2 \to U'^2$ satisfying:
  $$T_1 d_0 = d_0' T_0, \qquad T_2 d_1 = d_1' T_1, \qquad T_2 a_2 = a_2' S_2.$$
- **Operator Norms:**
  $$L_1 := \|T_1\|_{1, w_1 \to w_1'} = \max_{j} \frac{1}{w_{1, j}} \sum_{i} w_{1, i}' \vert (T_1)_{i, j} \vert, \qquad L_2 := \|T_2\|_{1, w_2 \to w_2'}.$$
- **Precise Bounds:**
  $$\Phi_1'([T_1 x]) \le L_1 \Phi_1([x]), \qquad \Gamma_2'([T_2 d_1 x]) \le L_2 \Gamma_2([d_1 x]).$$

---

#### 3.2 Adversarial Fault Injection & Mutation Verification Matrix

Each test enforces a mathematical invariant via intentional fault injection, verifying that invalid configurations strictly flip diagnostic sectors or raise typed refusals:

| Target Invariant | Injected Fault / Mutation | Expected Outcome & Refusal | Verifying Test Name |
|---|---|---|---|
| Total Trichotomy (Exact Repair) | Coherent packet with repairable defect $[3, 0]^T$ | `Diagnostic.EXACT_REPAIR` | `test_total_trichotomy` |
| Total Trichotomy (Coherent Residual) | Coherent packet with unrepairable closed defect $[0, 4]^T$ | `Diagnostic.COHERENT_RESIDUAL` | `test_total_trichotomy` |
| Total Trichotomy (Nonclosed Defect) | Packet with nonclosed defect $[0, 4]^T$ ($d_1 x \neq 0$) | `Diagnostic.NONCLOSED_DEFECT` | `test_total_trichotomy` |
| Zero Floats Invariant | Float in matrix: `[[1.0]]` (IEEE 754 float) | Strictly raises `TypeError: Floating-point values forbidden` | `test_edge_cases_and_type_guards`, `test_float_rejection_negative_paths` |
| Zero Floats Invariant | Float in vector: `[1.0]` | Strictly raises `TypeError: Floating-point values forbidden` | `test_edge_cases_and_type_guards`, `test_numpy_scalar_floats_are_rejected` |
| Zero Floats Invariant | Boolean in vector: `[True]` | Strictly raises `TypeError: rejects bool` | `test_edge_cases_and_type_guards` |
| Zero Floats Invariant | Floating tolerance passed: `tolerance=1e-5` | Strictly raises `TypeError: Floating-point tolerance forbidden` | `test_edge_cases_and_type_guards` |
| Full Subspace vs Generator | Testing generator-only vs full repair subspace | Full subspace annihilator fails generator-only | `test_generator_closure_counterexample` |
| $L_1$ vs $L_2$ Separation | $L_1$ quotient distance on $(0, 0, 10)$ vs least-squares repair | Optimal $\ell^1$ value 10, versus $\ell^1$ value 40/3 at the least-squares repair | `test_l1_l2_counterexample` |
| Non-positive Weights | Coordinate weight $w_i \le 0$ | Strictly raises `ValueError: strictly positive` | `test_zero_and_negative_weight_is_refused` |
| Dimension Mismatch | Dimension mismatch between differential and defect | Strictly raises `ValueError: does not inhabit` | `test_invalid_packets_and_dimensions_are_refused` |
| Cochain Invalidity | Coboundary failure: $d_1 d_0 \neq 0$ | Strictly raises `ValueError: cochain` | `test_invalid_packets_and_dimensions_are_refused` |
| Inconsistent Duals | Inconsistent dual vector supplied to certificate | Strictly raises `RuntimeError` for failed dual invariants | `test_quotient_certificate_refuses_inconsistent_duals` |

---

### 4. Open Obligations and Verification State

1. **Computational evidence:** Exact arithmetic, certificate mutation, independent conformance, finite-registry replay, and figure-generation tests are in `code/foc/tests/`. Test results and line/branch coverage belong to the current validation run; historical counts do not certify this revision. Vertex enumeration targets small finite instances.
2. **Lean 4 Mechanization Status:**
   - Abstract decidable trichotomy partition (Theorem FOC-T3) in `TerminalCompleteness.lean` (0 axioms); logical $\Phi$–$\Gamma$ separation kernel in `L20AKernel.lean` (0 axioms from declared primitives P1–P4); dual separator existence (Corollary FOC-C1) in `Algebra.lean` / `FOC.lean` under `{propext, Classical.choice, Quot.sound}`; EPK quotient factorization in `PrimitiveDifference.lean` under `{propext, Quot.sound}` and `EpkPrimitiveDifference.lean` under `{Quot.sound}`.
   - Lean 4 formalizes the abstract partition and conditional logical/algebraic kernels; Python exact rational certificates from `LinearRepairProblem` verify individual rational problem instances (establishing optimality for the instances checked rather than the universal theorem); and the general numerical LP duality theorem is established by the manuscript's mathematical proof. Complete formalization of the simplex algorithm / polyhedral duality in Lean 4 remains an open formalization target.
3. **Nonlinear & Infinite Carriers:**
   - Nonlinear repair varieties and infinite-dimensional Banach cochains are excluded from this calculus.
4. **Authority Effect:**
   - Strictly `None`. No row grants authority or publication standing.

---

### 5. Vocabulary Fence & Scope Boundaries

#### 5.1 Terminology & Posture Fences

| Term / Posture | Preferred Framing | Prohibited Overclaim |
|---|---|---|
| Diagnostic | Mathematical partition into disjoint sectors (`ExactRepair`, `CoherentResidual`, `NonclosedDefect`) | Action selection or remediation command |
| Dual Witness | Exact bounded functional annihilating repair subspace with zero duality gap | Infinite-dimensional functional or continuous oracle |
| Quotient Seminorm | Attained polyhedral distance $\Phi_1([x]) = \min_f \|x + d_0 f\|_{1, w}$ | Least-squares or heuristic surrogate |
| Coherent Residual | Boundary defect vanishing in second stage ($d_1 x \in \operatorname{im} a_2$) | Terminal stabilization or survivor promotion |

#### 5.2 What CODA-FOC Does Not Support

1. **Does Not Support $L_2$ Least-Squares Surrogates:** Euclidean projections yield distinct repair points and fail polyhedral polar cone box bounds.
2. **Simplex LP Duality Not Mechanized in Lean:** Polyhedral duality on raw matrices is a Python computational certificate, not a Lean formal proof.
3. **Does Not Mint Operational Authority:** Defect diagnosis classifies mathematical obstruction; it confers no sovereign authority, execution grant, or publication standing.
4. **Does Not Conflate Diagnosis with Stabilization:** A `CoherentResidual` diagnosis does not constitute stabilization. Promotion to `StabilizedSurvivor` requires a complete external certificate matching registry, observer, budget, moves, and evaluation digests.

#### 5.3 Narrowest Defensible Claim

For any finite cochain complex $C^0 \xrightarrow{d_0} C^1 \xrightarrow{d_1} C^2$ with $d_1 d_0 = 0$ and strictly positive coordinate weights, the state space $C^1$ admits an exhaustive and mutually exclusive 3-way partition into `ExactRepair`, `CoherentResidual`, and `NonclosedDefect`. When the differentials $d_0, d_1, a_2$, weights $w_1, w_2$, and defect vectors $x$ have rational coordinates in $\mathbb{Q}$, the quotient distances, optimal repairs, and dual certificates are decided with exact zero duality gap over exact rational arithmetic.

<a id="part-mur"></a>

## CODA-MUR (was ANA-106)

## Claim Ledger — CODA-MUR: Certified Representation Transport, Composition, and Irreversible Forgetting

**Paper Identity:** `CODA-MUR` (`paper.md`, canonical version: `v3.1.1`, date: `2026-09-28`)  

This ledger catalogs every definition (MUR-D1–D3) and theorem (MUR-T1–T8) in `CODA-MUR` with exact hypotheses, formal Lean symbols, computational Python symbols and tests, verified status, and explicit non-claims. Legacy overclaims (bicategory theorems, cochain $d_1 d_0 = 0$ classification, and authority increase bounds) have been purged in alignment with the manuscript.

---

### 1. Definitional Foundations (MUR-D1 – MUR-D3)

| ID | Exact Paper Statement | Governing Hypotheses | Lean Symbol & Module | Python Symbol & Test | Status | Explicit Non-Claims |
|:---|:---|:---|:---|:---|:---|:---|
| **MUR-D1** | A transport from $p: X \to A$ to $q: Y \to B$ is a record with $\mathrm{states}: X \to Y$, $\mathrm{observations}: A \to B$, and $\mathrm{commutes}: \forall x,\ q(\mathrm{states}(x)) = \mathrm{observations}(p(x))$. | Types $X, A, Y, B$, looks $p: X \to A, q: Y \to B$. Ordinary types (finiteness not required). | `Coda.MUR.Transport` , in `lean4/Coda/Mur/Algebra.lean` | `DescentSquareCertificate` , (finite verification model with `verify()` in `coda_mur_core.py`) | DEFINITION / LEAN-PROVED | Does not claim target standing or that the move is invertible. Compatibility with observation only. |
| **MUR-D2** | A descent-square certificate $\chi_F$ is the equality $D_B(F(x)) = \bar{F}(D_A(x))$ for all $x$, with typed morphism kinds (`exact`, `embedding`, `quotient`, `approximation`, `unmeasured`). | Representation map $F: \mathsf{Rep}_A \to \mathsf{Rep}_B$, core action $\bar{F}: \mathcal{C}_A \to \mathcal{C}_B$, descent maps $D_A, D_B$. | `DescentSquareCertificate` , in `lean4/Coda/Mur/D01D02D03Records.lean` | `DescentSquareCertificate` , `code/mur/tests/test_coda_mur.py::test_finite_verification_evaluates_square` | DEFINITION / LEAN-PROVED | Kind label is metadata, not a proof of commutation. Commutation must be verified across carrier. |
| **MUR-D3** | Paper/Python: four Boolean bits plus nonnegative rational mass; Lean: four bits only | Declared common mass units and exact rational values | `CODA_MUR.LossLedger` in `lean4/Coda/Mur/D01D02D03Records.lean` has no mass field | `code/mur/tests/test_coda_mur.py::test_kind_to_ledger_dimension_obligations` and `test_loss_algebra_monoid_laws` | BOOLEAN DEFINITION MECHANIZED; RATIONAL EXTENSION PAPER/PYTHON | No claim that the full five-field Python record is formalized |

---

### 2. Core Theorems (MUR-T1 – MUR-T8)

| ID | Exact Paper Statement | Governing Hypotheses | Lean Symbol & Module | Python Symbol & Test | Status | Explicit Non-Claims |
|:---|:---|:---|:---|:---|:---|:---|
| **MUR-T1** | For composable transports $f$ and $g$, the composite commutes: $r(g.\mathrm{states}(f.\mathrm{states}(x))) = g.\mathrm{observations}(f.\mathrm{observations}(p(x)))$. | Transports $f: p \to q$ and $g: q \to r$. | `Coda.MUR.composite_commutes` , in `lean4/Coda/Mur/Algebra.lean` | `code/mur/tests/test_mur_finite_contract.py::test_pasting_evaluates_composite_maps_on_carrier` | LEAN-PROVED / PYTHON-TESTED INSTANCE | Does not prove or construct a bicategory of regimes; associators, unitors, and interchange are not supplied. |
| **MUR-T2** | If $\chi_F$ certifies $D_B \circ F = \bar{F} \circ D_A$ and $\chi_G$ certifies $D_C \circ G = \bar{G} \circ D_B$, then descent squares paste: $D_C \circ (G \circ F) = (\bar{G} \circ \bar{F}) \circ D_A$. | Certified descent squares $\chi_F, \chi_G$ matching at intermediate regime $B$. Both legs independently valid. | `descentSquareCertificate_paste` , in `lean4/Coda/Mur/T01CertificatePasting.lean` | `paste_certificates` , `code/mur/tests/test_coda_mur.py::test_certificate_pasting_law` | LEAN-PROVED / PYTHON-TESTED INSTANCE | Pasting composite 2-cells does not imply global regime coherence or canonical factorization. |
| **MUR-T3** | If $f$ is a transport from $p$ to $q$ and $p(x) = p(y)$, then $q(f.\mathrm{states}(x)) = q(f.\mathrm{states}(y))$ (collisions transport). | Transport $f: p \to q$, states $x, y \in X$ with $p(x) = p(y)$. | `Coda.MUR.collision_transports` , in `lean4/Coda/Mur/Algebra.lean` | `code/mur/tests/test_mur_finite_contract.py::test_finite_collision_transport_and_nonrecoverability` | LEAN-PROVED / PYTHON-TESTED INSTANCE | Does not imply collisions are preserved in reverse or that non-colliding states remain distinct. |
| **MUR-T4** | If $p(x) = p(y)$ and $f: A \to B$, then $f(p(x)) = f(p(y))$ (post-processing preserves collisions). | Observation map $p: X \to A$, post-processing function $f: A \to B$, states with $p(x) = p(y)$. | `Coda.MUR.postprocess_preserves_collision` , in `lean4/Coda/Mur/Algebra.lean` | `code/mur/tests/test_mur_finite_contract.py::test_finite_collision_transport_and_nonrecoverability` | LEAN-PROVED / PYTHON-TESTED INSTANCE | Forward congruence only; does not claim post-processing preserves injectivity or information. |
| **MUR-T5** | There does not exist a recovery map $\mathrm{recover}: \mathbf{1} \to \mathbf{2}$ such that $\mathrm{recover}(\mathrm{collapse}(b)) = b$ for every bit $b$ (non-recoverability after non-injective collapse). | Types $\mathbf{2} = \mathrm{Bool}$, $\mathbf{1} = \mathrm{Unit}$, collapse map $\mathrm{collapse}: \mathbf{2} \to \mathbf{1}$. | `Coda.MUR.loss_is_not_recoverable` , in `lean4/Coda/Mur/Algebra.lean` | `code/mur/tests/test_mur_finite_contract.py::test_finite_collision_transport_and_nonrecoverability` | LEAN-PROVED / PYTHON-TESTED INSTANCE | Proves non-existence of a left inverse recovering every source value; right inverses (sections) do exist. |
| **MUR-T6** | It is not the case that for every target regime, every coarser state $y$, and every commuting square $\chi$, $\chi \implies \mathsf{Standing}_B(y)$. | Target regime with terminalizer and halt guards. Concrete countermodel `noTerminalRegime`. | `CODA_MUR.concrete_commuting_square_uninhabited_standing` , `chi_alone_does_not_imply_target_authority` , in `lean4/Coda/Mur/L02TerminalNonBypass.lean` | `evaluate_transport_authority` , `test_terminal_non_bypass_firewall` , `code/mur/tests/test_coda_mur.py::test_terminal_non_bypass_firewall` | LEAN-PROVED / PYTHON-TESTED INSTANCE | Demonstrates that compatibility certificates are distinct from target standing; does not claim target standing is unachievable. |
| **MUR-T7** | If a morphism is of a lossy kind and the loss ledger is missing or empty, the move is not loss-accounting admissible. | Morphism with lossy kind (`quotient`, `approximation`, `unmeasured`). | `loss_accounting_admissible_necessity` , in `lean4/Coda/Mur/T03T04T05LossNoCreation.lean` | `test_loss_ledger_necessity_for_lossy_morphisms` , `code/mur/tests/test_coda_mur.py::test_loss_ledger_necessity_for_lossy_morphisms` | LEAN-PROVED / PYTHON-TESTED INSTANCE | Policy-level accounting gate; does not prove semantic conservation of underlying mathematical information. |
| **MUR-T8** | Ledger sum is associative with empty unit | Four bits under OR; rational mass under addition in common units | `loss_sum_assoc`, `loss_sum_left_unit`, `loss_sum_right_unit` prove the four-bit instance only | `code/mur/tests/test_coda_mur.py::test_loss_algebra_monoid_laws` | BOOLEAN PART LEAN-PROVED; RATIONAL PART PAPER PROOF / PYTHON INSTANCE | The abstract `LossAlgebra` record assumes laws and is not a concrete rational instance |

---

### 3. Verification Invariants & Defect Policy

1. **Zero Floats Invariant & Exact Rational Domain:** All numerical scalars and defect masses are strictly exact rational numbers (`sympy.Rational` or `fractions.Fraction`). Floats, floating-point approximations, square roots (`sqrt(2)`), and unconstrained algebraic symbols strictly fail validation with `TypeError` or `ValueError` across `coda_mur_core.py` and `cochain_presentation.py`.
2. **Strict Boolean & Callback Typing:** All certificate flags (`commutes`, `chi_certified`) and ledger dimensions (`e`, `i`, `a`, `u`) require `type(v) is bool`. Strings (e.g. `"False"`) and integers are rejected with `TypeError`. Target callback `target_regime.is_auth()` must return strict Python `bool`, and `target_regime.terminalize()` must return `Optional[str]`.
3. **Finite Verification Completeness:** `DescentSquareCertificate.verify()` requires the full carrier and all four maps (`carrier`, `state_map`, `observation_map`, `source_look`, `target_look`) to verify the square. Partial constructions return `False` and are rejected by `is_valid()` rather than falling back to unverified Boolean attestation.
4. **Source Carrier & Commutation Binding:** Requested source IDs must belong to the verified carrier of the certificate, or have dynamic commutation explicitly verified across the square. Requests failing commutation yield `R_notransport`.
5. **Provenance Exception Safety & Action Agreement:** Swallowing of exceptions in provenance evaluation is eliminated; square evaluation errors yield `R_notransport` and action evaluation errors yield `R_substituted_artifact`. When both `FiniteCoreAction` and `certificate.state_map` are supplied, their outputs on the requested source must strictly agree.
6. **5×5 Kind Monoid & Exact Loss-Free Invariant:** Morphism kinds compose via a closed associative total-order monoid: $\mathsf{EXACT} < \mathsf{EMBEDDING} < \mathsf{QUOTIENT} < \mathsf{APPROXIMATION} < \mathsf{UNMEASURED}$. Morphisms of kind `EXACT` or `EMBEDDING` must declare zero loss mass; non-empty loss renders `is_valid() == False`.
7. **Pasting Hygiene, Intermediate Preservation, & Leaf Receipts:** Pasting requires both input legs to be individually valid, verifies agreement of intermediate observation/look maps, verifies intermediate carrier coverage, and retains all leaf leg receipts in `leg_ledgers` associatively across composition. Incompatible defect vector shapes strictly raise `ValueError`.
8. **Context-Bound Quotient Distance Certificates & Snapshots:** `QuotientDistanceCertificate.verify()` enforces 1-column cochain shapes `(m, 1)` and exact rational scalar entries. In `evaluate_transport_authority`, the certificate's cochain and repair map are strictly bound to `certificate.defect_vector` and `certificate.repair_map` (`R_malformed_quotient` / `R_obstruction`). The returned `TransportResult` stores an immutable snapshot of the certificate, isolating it from caller mutations.
9. **Policy Diagnostics:** Residual codes (`DIAGNOSTIC_NO_TRANSPORT = 1`, `DIAGNOSTIC_UNPRICED_LOSS = 3/4`, `DIAGNOSTIC_NO_TERMINAL = 1/2`, `DIAGNOSTIC_TARGET_UNAUTH = 1/4`) are explicit policy diagnostics, not derived mathematical defect bounds.

---

### 4. Reproduction and evidence receipts

Run `python -m pip install ".[test,notebooks]"`, then `python -m pytest code/mur/tests`
from the detached package. The tests exercise finite certificate evaluation,
artifact binding, loss policies, exact solver certificates and immutable snapshots.
`verification/replay_notebooks.py` runs each notebook in a separate host process
with an explicit current-interpreter kernel and package working directory; pytest
performs static notebook validation only. The independent release receipt records
collected counts, pass/fail, coverage, notebook results and Lean build outcomes.
Old 31/50-test counts and timed pass assertions are withdrawn.

### 5. Explicit Non-Claims & Theoretical Boundaries

1. **Finite scope:** A commit, test pass, or green gate in this repository does not confer real-world physical authority or establish external operational safety. The gate verifies internal finite consistency only.
2. **Induced Action (L01) Non-Constructive Boundary:** The mathematical construction in `coda_mur_l01_finite_core_action.lean` connects induced action existence to descent-fiber invariance and totality using classical choice (`Classical.choose`) over unrestricted types. It is not an algorithmic finite enumeration procedure. The Python runtime class `FiniteCoreAction` is a lightweight callable check, not an executable realization of the L01 classical construction.
3. **Bicategory Files as Scaffolding:** `coda_mur_t02_t07_instances.lean` is an open `Unit` research placeholder, and `coda_mur_t02_t07_kernel.lean` is an open 3-field record. Neither constitutes a completed proof of a bicategory of regimes or full coherence (associators, unitors, pentagon identity).
4. **Finite Loss Algebra Scoping:** The formal loss theorems establish the four-bit Boolean operation only. Rational addition is the separate paper/Python extension. They do not prove conservation or classify all continuum, topological, or measure-theoretic loss.
5. **No-Third-Source Hypothesis:** Theorem `lossy_no_creation` relies on an explicitly stated hypothesis in `NoCreationContext` (`noThirdAuthoritySource`); it does not mathematically derive exhaustiveness of authority sources from information loss alone.
6. **Certificate Validity vs Relevance:** A mathematically valid quotient distance certificate proves distance for its specific cochain; it is relevant to transport only when both its cochain and repair matrix are bound to the declared transport model.



### 6. Statement-level correspondence

| Aspect | Lean | Python |
|---|---|---|
| Commutation | Equality for every source term | Pointwise evaluation on a nonempty declared finite carrier and the requested source |
| Loss data | `e,i,a,u : Bool` | Same bits and `loss_mass` an exact nonnegative rational |
| Sum | Bitwise OR | Bitwise OR and rational addition |
| MUR-T7 | Abstract `lossDefined : Prop`; necessity follows from an implication | Defined nonempty ledger, kind-specific bits, exact/embedding empty ledger |
| Quotient evidence | No bridge proof supplied | Verified immutable primal/dual certificate bound to cochain and repair map |

<a id="part-cs"></a>

## CODA-CS (was ANA-104)

## Claim Ledger — The Continuum Shadow (CODA-CS)

**Paper Key:** `coda_atlas/F005_coda/cs`  
**Paper Identity:** `CODA-CS` (`paper.md`, canonical version: `v1.2`)  

This ledger catalogs the active mathematical claims and definitions of `CODA-CS` v1.2. Each claim is typed, with explicit governing hypotheses, paper section references, packaged Lean 4 formalization declarations, and Python verification tests.

---

### 1. Active Claim-by-Claim Matrix (CODA-CS v1.2)

| ID | Claim | Type | Hypotheses | Paper Section | Formal Proof (Lean 4) | Executable Test (Python) | Status |
| --- | --- | --- | --- | --- | --- | --- | --- |
| **CS-D1** | Fibre constancy: $\mathsf{FiberConstant}(p,q) :\iff \forall x,y.\ p(x)=p(y) \implies q(x)=q(y)$. | DEFINITION | Maps $p:X\to P$, $q:X\to Y$ | §1 | `Coda.FiberConstant` (`Algebra.lean`) | `test_coda_cs.py::test_bridge_admissibility_gates` | Mechanized |
| **CS-D2** | Factorization: $\mathsf{Factors}(p,q) :\iff \exists g:P\to Y.\ \forall x.\ g(p(x))=q(x)$. | DEFINITION | Maps $p:X\to P$, $q:X\to Y$ | §1 | `Coda.Factors` (`Algebra.lean`) | `test_coda_cs.py::test_bridge_admissibility_gates` | Mechanized |
| **CS-D3** | Refinement: $p = \mathrm{forget} \circ \mathrm{fine}$ for fine observation and forgetful map. | DEFINITION | Fine look $\mathrm{fine}:X\to B$, $\mathrm{forget}:B\to A$ | §1 | Embedded in `Coda.CS.refinement_preserves_descent` | `test_coda_cs.py::test_cs_d3_refinement_composite_identity` | Mechanized |
| **CS-L1** | Factorization implies fibre constancy: $\mathsf{Factors}(p,q) \implies \mathsf{FiberConstant}(p,q)$. | LEMMA | $q$ factors through $p$ | §1 | `Coda.factor_implies_constant` (`Algebra.lean`) | `test_coda_cs.py::test_worked_example_reproduction` | Mechanized (0 axioms) |
| **CS-T1** | Refinement preserves descent: if $q$ is fibre-constant for $\mathrm{forget}\circ\mathrm{fine}$, it is fibre-constant for $\mathrm{fine}$. | THEOREM | $q$ fibre-constant on coarse composite | §2 | `Coda.CS.refinement_preserves_descent` (`Algebra.lean`) | `test_coda_cs.py::test_cs03_factors_fst_snd_is_false_on_bool_pair` | Mechanized (0 axioms) |
| **CS-T2** | Family observation equality is pointwise: $(i \mapsto \mathrm{observe}_i(x)) = (i \mapsto \mathrm{observe}_i(y)) \iff \forall i.\ \mathrm{observe}_i(x) = \mathrm{observe}_i(y)$. | THEOREM | Family of observations indexed by $I$ | §3 | `Coda.CS.family_observation` (`Algebra.lean`) | `test_coda_cs.py::test_cs_t2_family_observation_equality` | Mechanized (`Quot.sound`) |
| **CS-T3** | First coordinate collision obstructs second coordinate factorization: $\neg\mathsf{Factors}(x \mapsto x.1, x \mapsto x.2)$ on $\mathbf{2}\times\mathbf{2}$. | THEOREM | States $\mathbf{2}\times\mathbf{2}$, first-coordinate projection | §4 | `Coda.CS.finite_shadow_collision` (`Algebra.lean`) | `test_coda_cs.py::test_cs03_factors_fst_snd_is_false_on_bool_pair` | Mechanized (0 axioms) |
| **CS-T4** | Strict refinement countermodel: the fine look can factor when the coarse look cannot ($\mathsf{Factors}(\mathrm{id}, x.2) \land \neg\mathsf{Factors}(x.1, x.2)$). | THEOREM | States $\mathbf{2}\times\mathbf{2}$, identity vs first-coordinate looks | §4 | `Coda.CS.refinement_strict_countermodel` (`Algebra.lean`) | `test_coda_cs.py::test_cs03_factors_fst_snd_is_false_on_bool_pair` | Mechanized (0 axioms) |
| **CS-T5** | Missing terminalizer blocks query authority: $\forall X, q, b,\ b.\mathrm{has\_local\_terminalizer} = \mathsf{false} \implies \neg\mathsf{HasQueryAuthority}(X, q, b)$. | THEOREM | Declared 8-flag bridge record $b$ with false terminalizer | §5 | `CodaCs.terminalizer_absence_blocks_query_authority` (`L01ContinuumNonCreation.lean`) | `test_coda_cs.py::test_continuum_non_creation_firewall` | Mechanized (0 axioms) |

---

### 2. Mathematical Scoping & Non-Claims

1. **CS-T5 is an Authority Refusal, not Analytic Nondetermination**:
   The constant-zero query $q(X) = 0$ has a uniquely determined value that factors through every profile. When $b.\mathrm{has\_local\_terminalizer} = \mathsf{false}$, `HasQueryAuthority X q b` fails strictly because an authorization flag is missing. CS-T5 establishes that limit notation does not mint authority; it does not claim mathematical nondetermination of values (which is governed by the fibre collision in CS-T3).
2. **Total Factorization Converse Qualification**:
   As noted after CS-L1, if $p$ is not surjective, a function factoring through the image $p(X)\subseteq P$ can be extended to $P$ only if $Y$ is nonempty and a default choice is made off the image. Fibre constancy is sufficient for image factorization, not for a canonical total decoder.
3. **Obstruction vs Converse Equivalence**:
   `collision_obstructs_factor` provides the contrapositive obstruction:
   $$\neg\mathsf{FiberConstant}(p, q) \implies \neg\mathsf{Factors}(p, q)$$
   It does not assert the converse implication $\mathsf{FiberConstant}(p, q) \implies \mathsf{Factors}(p, q)$ without classical extension choices.
4. **Standalone Self-Containment**:
   All Lean formalizations compile under `lake build` without external dependencies. All Python tests execute under `python -m pytest` with zero external repo imports.

---

### 3. Historical Claim Ledger (Superseded GTTC / BRIDGE Identifiers)

*The entries below are preserved for audit lineage and represent superseded pre-v1.1 identifiers.*

| Legacy ID | Superseded Title | Mapping to v1.1 | Status |
| --- | --- | --- | --- |
| `GTTC-01` | Cofinal shadow query authority | Mapped to `CS-T5` and 8-step admission gate | Re-scoped to 8-step boolean authority |
| `GTTC-02` | Continuum Non-Creation Firewall | Mapped to `CS-T5` (`continuum_limit_does_not_create_authority`) | Pointwise authority refusal |
| `GTTC-03` | Query-relative scope | Mapped to `CS-T5` / `BridgeAdmissible8` | Conjunction of 8 declared flags |
| `GTTC-04` | Shallow authority vs reflected split | Withdrawn from compact theorem paper | Excluded |
| `GTTC-05` | Authorized gluing bridge | Withdrawn from compact theorem paper | Declared OPEN (H3'' obstruction) |
| `BRIDGE-001` | Shadow conservativity & Q-factorization | Mapped to `CS-L1` (forward) and `CS-T3` (collision obstruction) | Forward proved; converse qualified |
| `BRIDGE-002` | Higher query families | Withdrawn from compact theorem paper | Excluded from v1.1 deposit |
| `BRIDGE-003` | 14-Tuple Bridge Packet | Mapped to `BridgeAdmissible8` in `code/cs/` and `lean4/` | 8-step gate preserved in companion |
| `BRIDGE-004` | Translation semigroup adapter | Withdrawn from compact theorem paper | Excluded from v1.1 deposit |
| `BRIDGE-005` | Hamilton-Jacobi infinitesimal generator | Withdrawn from compact theorem paper | Excluded from v1.1 deposit |

<a id="part-csq"></a>

## CODA-CS-Q (was ANA-103)

## Claim Ledger: Finite Profile Factorization and Sampling Limits (CODA-CS-Q)

**Paper:** `paper.md` / `coda_cs_q_bridge.tex`
**Programme Root:** `omega_engine_atlas/coda_atlas/F005_coda/cs_q`
**Version:** `3.0.1`
**Date:** `2026-09-28`
**Status:** CLAIM SCOPES RECONCILED; current build/test receipts are separate evidence

---

### 1. Primary Paper Theorems (CSQ-T1 through CSQ-T5)

| Claim ID | Paper Section | Mathematical Statement | Lean 4 Mechanization | Python Evidence | Status |
|---|---|---|---|---|---|
| CSQ-T1 | §1 | **Exact on Realized Image:** A query $q: X \to Y$ factors through profile map $\operatorname{Prof}: X \to P$ on the realized image $\operatorname{im}(\operatorname{Prof})$ if and only if $q$ is fibre-constant. Total reverse on all $P$ requires section or choice. | `Coda.CSQ.exact_on_image`, `CodaCsQ.factorization_iff_fiber_constancy_on_image` | `ProfileFactorizationSolver.solve_factorization()` in `coda_cs_q_bridge_core.py`, restricted to the copied finite observation snapshot Prof(D); tested in `test_coda_cs_q.py::test_bridge_001_forward_and_image_reverse` | `VERIFIED` |
| CSQ-T2 | §2 | **Approximate Collision Bound:** If decoder $g: P \to Y$ achieves uniform error $\varepsilon$ ($\mathrm{dist}(q(x), g(p(x))) \le \varepsilon$), then profile collisions satisfy $\mathrm{dist}(q(x), q(y)) \le 2\varepsilon$. | `Coda.CSQ.approximate_collision_bound` | Parity replay with $\varepsilon=1, 2\varepsilon=2$ in `test_coda_cs_q.py::test_bridge_001_forward_and_image_reverse` | `VERIFIED` |
| CSQ-T2-COR | §2 | **Metric Separation Corollary:** If target satisfies metric separation axiom ($\mathrm{dist}(a,b)=0 \implies a=b$), then zero decoder error ($\varepsilon=0$) implies $q(x)=q(y)$ on every fibre. | `Coda.CSQ.metric_zero_error_implies_equality` | Exact equality on metric targets in `test_coda_cs_q.py::test_pseudometric_zero_error_countermodel_b1` | `VERIFIED` |
| CSQ-T2-CNT | §2 | **Indiscrete Pseudometric Countermodel:** In an indiscrete pseudometric space, $\varepsilon=0$ does not imply value equality $q(x)=q(y)$ without separation axiom. | `Coda.CSQ.pseudometric_zero_error_does_not_imply_equality` | `test_coda_cs_q.py::test_pseudometric_zero_error_countermodel_b1` | `VERIFIED` |
| CSQ-T3 | §3 | **Lipschitz Access:** If $q$ is $K$-Lipschitz and $\mathrm{dist}(x, a) \le \varepsilon$, then $\mathrm{dist}(q(x), q(a)) \le K\varepsilon$. | `Coda.CSQ.lipschitz_access`: abstract monotone-scale schema; no real-metric instance | Linear signal $q(t)=2t$ on $\mathbb{Q}$ with $K=2$ in `test_coda_cs_q.py::test_transition_cochain_quotient_solver` | `PROSE SPECIALIZATION / ABSTRACT LEAN SCHEMA` |
| CSQ-T4 | §4 | **Endpoint Sampling Limit:** Sampling real curves at endpoints $\{0, 1\}$ does not determine the midpoint value at $1/2$. Witnesses: $f(t)=0$ and $g(t)=t(1-t)$ share profile $(0,0)$ but have midpoint values $0 \ne 1/4$. | `Coda.CSQ.samples_not_query`: Boolean Point3 analogue only | `test_cs_q_injected_mutations.py::test_mutant_endpoints_determine_midpoint_killed` | `REAL PROSE PROOF / BOOLEAN LEAN ANALOGUE / RATIONAL CHECKS` |
| CSQ-T5 | §5 | **Extension Obstruction:** Fibre constancy on $\operatorname{Empty}$ does not produce a total factor into an empty codomain without extension data. Inhabited targets admit total extension via Classical choice. | `Coda.CSQ.whole_codomain_needs_extension`, `Coda.CSQ.total_factor_of_inhabited` | Refusal on unreachable profiles in `test_coda_cs_q.py::test_bridge_001_forward_and_image_reverse` | `VERIFIED` |

---

### 2. Operational Schema and Apparatus Claims

| Claim ID | Scope | Mathematical & Operational Content | Formal / Code Binding | Status |
|---|---|---|---|---|
| CSQ-SCH-01 | 14-Field Schema & 8-Step Admission | Lean records 14 named schema slots; Python audits 8 finite-domain admission steps: FinitePacketValidity, TowerCoherence, CompletionWitness, QHeldDebts, ProfileFactorization, RouteIndependence, ReflectionDescent, TerminalAgreement. | `T02BridgeAdmissibility.lean`, `BridgePacketCore` in `coda_cs_q_bridge_core.py`, verified in `test_coda_cs_q.py::test_bridge_003_14_schema_and_8_step_admission` | `DECLARED SCHEMA / FINITE CHECKLIST` |
| CSQ-TRM-01 | Named Terminal Agreement | Pointwise agreement of named terminalizers $\tau_q = \tau_{\mathrm{CS}}$ evaluates step 8. Agreement does not follow from boolean flags alone. | `T03NamedTerminalizers.lean`, `terminals_agree` in `coda_cs_q_bridge_core.py`, verified in `test_coda_cs_q.py::test_bridge_006_named_terminalizer_agreement` | `VERIFIED` |
| CSQ-TAX-01 | Residual Taxonomy | 7-class typed diagnostic residual taxonomy: $R_{\mathrm{domain}}$, $R_{\mathrm{factor}}$, $R_{\mathrm{trans}}$, $R_{\mathrm{cons}}$, $R_{\mathrm{route}}$, $R_{\mathrm{parse}}$, $R_{\mathrm{overclaim}}$. | `BridgeResidualTaxonomy.classify_residual` in `coda_cs_q_bridge_core.py`, verified in `test_coda_cs_q.py::test_bridge_007_residual_taxonomy` | `VERIFIED` |
| CSQ-AUT-01 | Non-Authority Protocol | Declared diagnostic scope: finite equality carrier only; no physical or continuum promotion. | No operational authority is conferred across all files | `SCOPE DECLARATION` |

---

### 3. Bijection Table: Legacy BRIDGE-001..008 to Canonical CSQ Claims

| Legacy Claim ID | Canonical Claim ID | Relationship / Disposition |
|---|---|---|
| `BRIDGE-001` | `CSQ-T1` | Exactly corresponds to CSQ-T1 (factorization on realized image iff fiber constancy). |
| `BRIDGE-002` | `CSQ-T1-FAM` | Family degree-bounded factorization corollary of CSQ-T1 (`query_family_factorization_implies_fiber_constant`). |
| `BRIDGE-003` | `CSQ-SCH-01` | 14-slot schema and 8-step admission audit. |
| `BRIDGE-004` | Retired / Advisory | Prop definition only for discrete translation steps; not a theorem of the paper. |
| `BRIDGE-005` | Retired / Advisory | Prop definition only for discrete action steps; not a theorem of the paper. |
| `BRIDGE-006` | `CSQ-TRM-01` | Named terminalizer agreement and independence from bare flags. |
| `BRIDGE-007` | `CSQ-TAX-01` | 7-class typed residual taxonomy. |
| `BRIDGE-008` | `CSQ-AUT-01` | Strict non-authority protocol (No operational authority is conferred). |

### Formal boundary and runtime repair notes

- `Coda.CSQ.image_factor_unique` proves equality of two factors satisfying recovery and equal-value invariance on the explicit-witness image carrier.
- Python domain/state/profile mutations are checked afresh on each solve. A successful lookup certifies the observed finite pairs only; callables must be deterministic and non-mutating for use as mathematical maps.
- `ImagePoint` requires a bound profile map and revalidates its witness; `evaluate_factored` requires a supplied factor and checks agreement at that witness.
- All four admission flags require actual booleans. Empty evaluation domains are refused by runtime policy even though empty-domain mathematical implications can be vacuous.
- BRIDGE-004/005 remain predicate definitions and discrete convenience adapters. They do not establish exponential or Hamilton–Jacobi generator theorems.

<a id="part-q"></a>

## CODA-Q (was ANA-102)

## Claim Ledger — Metric completion and midpoint enclosure (CODA-Q)

**Paper Key:** `coda_atlas/F005_coda/q`
**Paper Identity:** `CODA-Q` (`paper.md`, canonical version: `3.1.1`, preprint dated 2026-09-28)

This ledger catalogs the active mathematical claims and definitions of `CODA-Q`. Each claim is typed, with explicit governing hypotheses, paper section references, packaged Lean 4 formalization declarations, and Python verification tests.

---

### 1. Active Claim-by-Claim Matrix (CODA-Q)

| ID | Claim | Type | Hypotheses | Paper Section | Formal Proof (Lean 4) | Executable Test (Python) | Status |
| --- | --- | --- | --- | --- | --- | --- | --- |
| Q-T1 | Metric completion $\widehat{X}$ is complete, the canonical map $i:X\to\widehat{X}$ is an isometry, and $i(X)$ is dense in $\widehat{X}$. | THEOREM | Metric space $(X, d)$ | §1 | `Coda.Q.completion_complete`, `Coda.Q.completion_isometry`, `Coda.Q.completion_dense` (`Algebra.lean`) | Not applicable: Python API smoke tests do not verify this theorem | Mechanized; `propext`, `Classical.choice`, `Quot.sound` |
| Q-T2 | Rational completion $\widehat{\mathbb{Q}}$ maps isometrically onto $\mathbb{R}$ via extension $F:\widehat{\mathbb{Q}}\to\mathbb{R}$; $F$ is an isometry, agrees with the canonical embedding on $\mathbb{Q}$, and is bijective. | THEOREM | Rational metric space $(\mathbb{Q}, \lvert\cdot\rvert)$ and real line $(\mathbb{R}, \lvert\cdot\rvert)$ | §2 | `Coda.Q.rational_completion_coe`, `Coda.Q.rational_completion_isometry`, `Coda.Q.rational_completion_surjective`, `Coda.Q.rational_completion_bijective` (`Algebra.lean`) | Not applicable: Python API smoke tests do not verify this theorem | Mechanized; `propext`, `Classical.choice`, `Quot.sound` |
| Q-T3 | Unique uniformly continuous extension: any uniformly continuous map $f:X\to Y$ into a complete metric space extends uniquely to a uniformly continuous map $\widehat{f}:\widehat{X}\to Y$. | THEOREM | Metric space $X$, complete metric space $Y$, uniformly continuous $f:X\to Y$ | §3 | `Coda.Q.extension_agrees`, `Coda.Q.extension_uniformly_continuous`, `Coda.Q.extension_unique` (`Algebra.lean`) | Not applicable: Python API smoke tests do not verify this theorem | Mechanized; `propext`, `Classical.choice`, `Quot.sound` |
| Q-D1 | Rational bisection step for $\sqrt{2}$: given $0\le lo\le hi$, let $m=(lo+hi)/2$. Replace with $(m, hi)$ if $m^2\le 2$, and $(lo, m)$ otherwise. | DEFINITION | Nonnegative rational bounds $0\le lo\le hi$ | §4 | `Coda.Q.sqrtStep` (real bounds), `coda_q_core.sqrt_step` (rational bounds) | `test_coda_q.py::test_sqrt_step_and_nested_enclosures` | Mechanized |
| Q-T4 | Midpoint enclosure error bound: for any $lo\le x\le hi$, $\lvert x - (lo+hi)/2\rvert \le (hi-lo)/2$.  | THEOREM | Real bounds, $lo\le x\le hi$ | §4 | `Coda.Q.enclosure_error` (`Algebra.lean`) | `test_coda_q.py::test_midpoint_and_error_bound_on_ordered_rationals` | Mechanized; `propext`, `Classical.choice`, `Quot.sound` |
| Q-T5 | Bisection enclosure preservation: if $0\le lo\le\sqrt{2}\le hi$, the step of Definition Q-D1 produces nonnegative bounds containing $\sqrt{2}$ and halves interval width. | THEOREM | $0\le lo\le\sqrt{2}\le hi$ | §4 | `Coda.Q.sqrt_step_enclosure` (`Algebra.lean`) | `test_coda_q.py::test_sqrt_step_and_nested_enclosures` | Mechanized; `propext`, `Classical.choice`, `Quot.sound` |
| Q-OB1 | Sample collision obstruction: a finite list of samples does not determine an arbitrary continuum query; signals agreeing on sample profiles can disagree off-sample. | OBSTRUCTION | Sample set $S \subset X$, query $q:X\to Y$ | §5 | `CodaQ.observed_profile_determines_target_iff_profile_fiber_invariance`, `CodaQ.primitive_impossibility_blocks_profile_factorization` (`Core.lean`) | `test_coda_q.py::test_two_signal_sample_collision` | Mechanized; no axioms |
| Q-AUTH1 | In the declared local sum type, a Q-status constructor is distinct from an authority constructor. In the declared guard record, the authorized flag is equivalent to conjunction of its seven fields. | DECLARED MODEL / LOCAL THEOREMS | Explicit local inductive type and guard definition; no metric-completion or institutional-authorization premise | Scope boundary after §5 | `CodaQ.q_terminal_not_authority_terminal`, `CodaQ.halt_guards_is_auth_iff_all_seven` (`Core.lean`) | Not applicable: API smoke coverage is not evidence for authority | Formalized local schema only; no theorem that completion algorithms authenticate grants |

---

### 2. Mathematical Scoping & Epistemic Boundaries

1. **Completion is not Compactness or Computable Selection**:
   The existence of $\widehat{X}$ adds formal limit points of Cauchy sequences. It does not render an arbitrary metric space compact, nor does it provide a mechanical decision procedure for equality of arbitrary Cauchy representations without a modulus of convergence.
2. **Enclosure is an Inequality, not an Identification**:
   Enclosure bounds of the form $|x - m| \le \delta$ assert containment within a ball/interval. A returned midpoint $m = (lo+hi)/2$ is an approximation candidate, not the point $x$ itself. In particular, for $\sqrt{2}$, $(m)^2 \neq 2$ for all rational $m$.
3. **Continuum Queries Require Modulus of Continuity or Fibre Invariance**:
   A finite sample vector $p(x) = (f_1(x), \dots, f_k(x))$ determines the target value on every realized profile if and only if $q$ is constant on every fibre of $p$ ($p(x) = p(y) \implies q(x) = q(y)$). This is a realized-fibre statement; constructing a total factor on an ambient profile type needs a value for unrealized profiles (an inhabited target suffices classically). Off-profile variation permits non-trivial query divergence (demonstrated by $t \mapsto t(t-1)$ colliding on $\{0, 1\}$ while differing at $1/2$).
4. **Concrete mathlib proofs and computational scope**:
   The completion and enclosure declarations in `lean4/Coda/Q/Algebra.lean`
   use mathlib's metric completion and real numbers. Their printed axiom
   dependencies must be checked per declaration; no zero-axiom claim is made.
   Python examples check finite rational calculations and do not prove
   completion, density, surjectivity, or uniform extension theorems.

### 3. Source custody and historical ledger

The concrete proof source is recovered from CODA commit
`8a744161057e5d2d2a2ca9663ef7908e3c12d04d`, path
`lean4/coda_research/000_coda/reconstruction/CodaReconstruction/Q.lean`.
The unused `CodaReconstruction.Foundations` import is removed and declaration
axiom reports are appended. The pinned mathlib revision is declared directly.

The PR's earlier replacement took completion, density, bijectivity and enclosure
bounds as structure fields or hypotheses. That implementation is withdrawn as
evidence for Q-T1 through Q-T5. An empty axiom report did not establish those
claims, because the conclusions had already been assumed.

The full prior ledger is retained in
[the historical ledger](docs/q/coda_q_legacy_ledger.md). Its old proof-source
and status labels remain historical records, not current certification.

<a id="part-a"></a>

## CODA-A (was ANA-101)

## Claim Ledger — CODA-A: Residuals of Projections, Kernels, and Cokernels

**Paper Title:** `CODA-A: Residuals of Projections, Kernels, and Cokernels — The Anomalon as a Typed Leftover`
**Paper Key:** `omega_engine_atlas/coda_atlas/F005_coda/a`
**Paper Identity:** `CODA-A` (`paper.md`, version: `v0.1.0`)
**Date:** `2026-09-28`

This ledger records of all definitions, theorems, scope fences, and computational procedures in `CODA-A` with their governing hypotheses, formal proof locations, mechanization status, and non-claims.

---

1. Claim-by-Claim Matrix

| ID | Claim | Type | Hypotheses | Proof / support | Mechanization | Status | Non-claims |
| --- | --- | --- | --- | --- | --- | --- | --- |
| A-D1 | Residual of an endomorphism: residual(C, x) := x - C x, satisfying identity x = C x + residual(C, x). | DEFINITION | Endomorphism C on additive commutative group V | §1, Definition A-D1 | `Coda.A.residual`, `Coda.A.decomposition` in `lean4/Coda/Shared/A.lean`; `test_coda_a.py::test_decomposition_identity` | DEFINITION | Not an origin story; not an unproved decision record |
| A-D2 | Projection endomorphism: an endomorphism C : V -> V satisfying idempotence C ∘ C = C. | DEFINITION | Endomorphism C on additive commutative group V | §2, Definition A-D2 | `coda_a_core.is_projection` in `code/a/coda_a_core.py`; `test_coda_a.py::test_decomposition_identity` | DEFINITION | Does not imply self-adjointness or orthogonal projection |
| A-T1 | Leftover zero if and only if fixed: residual(C, x) = 0 <=> C x = x. | THEOREM | Endomorphism C on additive commutative group V | §1, Theorem A-T1 | `Coda.A.residual_zero_iff` in `lean4/Coda/Shared/A.lean`; `test_coda_a.py::test_at1_bidirectional_exact_examples` | LEAN-PROVED | Does not compare C x with 0; only compares C x with x |
| A-T2 | A projection eats the leftover: C(residual(C, x)) = 0. | THEOREM | Endomorphism C with C ∘ C = C | §2, Theorem A-T2 | `Coda.A.residual_in_kernel` in `lean4/Coda/Shared/A.lean`; `test_coda_a.py::test_at2_projection_eats_leftover` | LEAN-PROVED | Fails when C is not a projection (e.g. nilpotent N) |
| A-T3 | Leftover of a leftover: residual(C, residual(C, x)) = residual(C, x). | THEOREM | Endomorphism C with C ∘ C = C | §2, Theorem A-T3 | `Coda.A.residual_idempotent` in `lean4/Coda/Shared/A.lean`; `test_coda_a.py::test_at3_leftover_of_leftover` | LEAN-PROVED | Requires idempotence; fails for general linear corrections |
| A-T4a | Image of a projection is the fixed set: x in im(C) <=> C x = x. | THEOREM | Endomorphism C with C ∘ C = C | §2, Theorem A-T4 | `Coda.A.range_fixed_iff` in `lean4/Coda/Shared/A.lean`; `test_coda_a.py::test_at4_range_equals_fixed_set` | LEAN-PROVED | Does not claim inner product or metric structure |
| A-T4b | Direct-sum splitting: V = im(C) ⊕ ker(C) for any idempotent endomorphism. | THEOREM | Endomorphism C with C ∘ C = C | §2, Theorem A-T4 | `Coda.A.direct_sum_decomposition`, `Coda.A.direct_sum_unique` in `lean4/Coda/Shared/A.lean`; `test_coda_a.py::test_at4_range_equals_fixed_set` | LEAN-PROVED | Direct sum is internal algebraic splitting, not orthogonal decomposition |
| A-T5 | A commuting map transports leftovers: T ∘ C = D ∘ T => T(residual(C, x)) = residual(D, T x). | THEOREM | Additive maps with intertwining condition T ∘ C = D ∘ T | §3, Theorem A-T5 | `Coda.A.residual_transport` in `lean4/Coda/Shared/A.lean`; `test_coda_a.py::test_at5_commuting_transport` | LEAN-PROVED | Leftovers are not transported by non-commuting linear maps |
| A-T6 | Leftover classes match the cokernel: x - y in im(C) <=> residual(C, x) = residual(C, y). Induced section s : V/im(C) -> V. | THEOREM | Endomorphism C with C ∘ C = C | §4, Theorem A-T6 | `Coda.A.quotient_residual_iff`, `Coda.A.quotient_section` in `lean4/Coda/Shared/A.lean`; `test_coda_a.py::test_at6_leftover_classes_match_cokernel` | LEAN-PROVED | Does not construct an abstract cofiber category |
| A-T7 | Unique induced map on the quotient: R ⊆ ker(f) => unique factorization g ∘ π = f through V/R. | THEOREM | Additive map f : V -> W with subgroup R ⊆ ker(f) | §4, Theorem A-T7 | `Coda.A.quotient_universal` in `lean4/Coda/Shared/A.lean`; `test_coda_a.py::test_at7_quotient_universal_factorization` | LEAN-PROVED | Lean proves the unique underlying function on a set quotient, with no scalar-linear quotient structure; scalar linearity is proved in prose and rational matrix instances |
| A-T8 | Real_0 = Primitive Difference ∪ Structure. | DECLARED COMMITMENT | Project vocabulary | §5.1 | No Lean declaration or implementation evidence | NOT A THEOREM | Supplies no mathematical hypotheses or proof |
| A-T9 | Positive quotient distance iff nonzero projection residual; declared-image repairs preserve both residual and distance. | THEOREM | V=Q^n, W=Q^m for finite n,m, coordinate l1 norm, C²=C, im(C)=im(d0) | §5.1 rational linear-program attainment and A-T4/A-T6; prior missing-hypothesis counterexample retained | No single Lean declaration; `test_a_t9_retention.py::test_retention_on_the_running_example` | PROSE PROOF / FINITE CHECKS | No arbitrary-optimizer invariance or register-policy conclusion |
| A-S1 | Residual data are not decision or provenance data: residual(C, x) does not inhabit a decision record and supplies no origin of x. | SCOPE FENCE | Type discipline on module categories | §5, Scope fence A-S1 | Type disjointness in `lean4/Coda/A/D01D02Records.lean`; `test_coda_a.py::test_scope_fence_as1_terminal_disjointness` | INTERPRETIVE SCOPE FENCE | Residue is posterior to correction; not an act or origin |
| COMP-01 | Exact rational linear algebra procedures: residual, is_projection, maps_commute, difference_in_image. | COMPUTATIONAL | Exact rational matrices over Q | §6, `code/a/coda_a_core.py` | `test_coda_a.py::test_reproduce_worked_example` | PYTHON-TESTED INSTANCE | Finite-dimensional rational instances; zero floats |
| COMP-02 | Finite cochain 5-case residual classifier with exact L1 quotient solving and complex validation. | COMPUTATIONAL | Cochain complex d1 ∘ d0 = 0 and exact cochains | §6, `code/a/coda_a_core.py` | `test_coda_a.py::test_5_case_classification_suite` | PYTHON-TESTED INSTANCE | Discrete diagnosis; not an authority constructor; sentinels eliminated |

---

1. Axiom & Verification Audit

- **Lean scope:** A-T1–A-T6, internal splitting, quotient section, and the underlying unique-function part of A-T7 are formalized over additive groups. Scalar linearity of the quotient factor is a prose argument, with rational matrix checks. A-T8 is a historical commitment retired from the active account; A-T9 is a finite rational l1 theorem with prose proof and finite tests. The projection representative is not the minimum-norm residual.
- **Axiom evidence:** `lean4/axiom_report.txt` is a historical selected-declaration transcript. It reports standard kernel dependencies, including `propext` and `Quot.sound`; replay the pinned toolchain entrypoint queries for current evidence. It is not a cryptographic attestation or an exhaustive audit of every definition.
- **Toy Witness Status:** The pure-residual object in `lean4/Coda/A/T03ToyAnomalonWitness.lean` (`toy_anomalon_exists`) is constructible within the declared finite taxonomy. It does not claim an independently constructed cofiber or physical particle.

<a id="part-or"></a>

## CODA-OR (was ANA-105)

## Claim Ledger — CODA-OR: Omniversal Re-Presentation — Re-Presentations Transport Rules

**Paper Key:** `000_coda/or/000_coda_or`  
**Paper Identity:** `CODA-OR` (`paper.md`, canonical version: `v1.0.1 Pre-Print`, status: `first public preprint`)  
**Authority:** None.

This ledger catalogs every definition, theorem, and scope fence in the canonical CODA-OR preprint (`paper.md`). Claims are organized around the actual manuscript statements (Definitions **OR-D1–OR-D4** and Theorems **OR-T1–OR-T8**). A historical mapping appendix preserves legacy GTOR identifiers and documents out-of-scope research obligations.

---

### 1. Primary Active Claim Matrix (OR-D1–OR-D4 & OR-T1–OR-T8)

| ID | Manuscript Statement | Claim Type | Governing Hypotheses | Mathematical Mechanism & Defect Bounds | Edge Cases & Refusal Triggers | Verification & Evidence Status |
| :--- | :--- | :--- | :--- | :--- | :--- | :--- |
| OR-D1 | **Pair Compatibility:** Pairs $\mathrm{left}\in A\times B$ and $\mathrm{right}\in B\times C$ are compatible when $\mathrm{left}.2 = \mathrm{right}.1$. | DEFINITION | Product types $A\times B$ and $B\times C$ over shared boundary type $B$. | Equality check on shared projection: $\pi_2(\mathrm{left}) = \pi_1(\mathrm{right})$. | Non-matching boundary values; mismatched boundary types. | Lean `Coda.OR in lean4/Coda/Or/Algebra.lean` (`pair_gluing`) + Python `000_two_pairs_need_to_agree.ipynb`. Status: DEFINITION / MECHANIZED. |
| OR-D2 | **Square Defect Status:** Ordered 4-case classification of defect $\delta \in C_1$ under enriched complex $(C_0, C_1, C_2, d_0, d_1)$: StrictCommute ($\delta = 0$), WeakCommuteCertified ($\delta = d_0 \alpha$), H^1DiagramTear ($\delta$ non-exact, $d_1\delta = 0$), OpenDiagramObstruction ($d_1\delta \neq 0$). | DEFINITION | Finite complex with exact matrices over $\mathbb{Q}$ satisfying $d_1 d_0 = 0$. | Quotient distance $\Phi_1([\delta]) = \inf_{\alpha} \|\delta - d_0 \alpha\|_1$ via `LinearRepairProblem`. Defect bound: $\Phi_1 = 0$ for strict/exact; $\Phi_1 > 0$ for closed/open tears. | Non-closed complex ($d_1 d_0 \neq 0$); floats/booleans/symbols in matrices strictly raise `TypeError`. Indeterminate closure raises `ValueError`. | Lean `CodaOr.HasSquareStatus` (`T01SquareClassification.lean`) + Python `classify_diagram_square`. Status: DEFINITION / MECHANIZED. |
| OR-D3 | **Standing of Comparison Object:** Standing of $X$ requires non-empty support sieve $\operatorname{Supp}_{\mathsf{Auth}}(X)$, local terminalizer flag, and descent-triplet flag. Arrow/sieve targets must strictly bind to $X$. | DEFINITION | Comparison object $X \in \operatorname{Comp}_W(\mathbf{Reg}_\chi)$. | Invariants: $\text{sieve.target} = X.\text{id}$ and $\forall u \in \text{arrows}, u.\text{target} = X.\text{id}$. Defect bound: residual mass $= 1/1$ for empty support, $1/2$ for missing terminalizer, $0/1$ for certified. | Cross-target support; uncredentialed source; missing certificate; missing $(D, V, \tau)$. | Lean `CodaOr.ComparisonObject`, `CodaOr.HasAuthority` (`D01D02Records.lean`) + Python `evaluate_comparison_authority`. Status: DEFINITION / MECHANIZED. |
| OR-D4 | **Limit Candidate Standing:** Limit candidate $L$ has cone legs and declared terminalizer. Valid leg requires authorized component and projection certificate. Limit standing: every leg valid and terminalizer true. | DEFINITION | Diagram $J \to \mathbf{Reg}_\chi$, cone legs into $L$. | Conjunctive predicate over all cone legs plus declared local terminalizer $\tau_L$. Defect bound: residual mass $= 3/4$ on unsupported component. | Empty leg list without terminalizer; any leg failing validity; uncertified projection. | Lean `CodaOr.LimitCandidate`, `LimitCandidate.hasLimitAuthority` (`T02LimitAuthority.lean`) + Python `evaluate_comparison_authority(require_all_sources=True)`. Status: DEFINITION / MECHANIZED. |
| OR-T1 | **Compatible Pairs Glue Uniquely:** If pairs are compatible, there exists a unique triple $t \in A\times B\times C$ whose projections recover the pairs: $t = (\mathrm{left}.1, \mathrm{left}.2, \mathrm{right}.2)$. | THEOREM | Compatible pairs $\mathrm{left}, \mathrm{right}$ with $\mathrm{left}.2 = \mathrm{right}.1$. | Componentwise uniqueness from projections: $\pi_{1,2}(t) = \mathrm{left}$ and $\pi_{2,3}(t) = \mathrm{right}$. Defect bound: exact identity. | Boundary disagreement. | Lean `Coda.OR.pair_gluing` (via `Algebra.lean`) + Python `000_two_pairs_need_to_agree.ipynb`. Status: THEOREM / MECHANIZED. |
| OR-T2 | **Glue Requires Overlap:** If some triple recovers both pairs, the pairs are compatible. | THEOREM | Triple $t \in A\times B\times C$ recovering $\mathrm{left}$ and $\mathrm{right}$. | Transitivity of equality on shared projection slot $B$. | Mismatched overlap slot. | Lean `Coda.OR.gluing_requires_overlap` (via `Algebra.lean`) + Python `000_two_pairs_need_to_agree.ipynb`. Status: THEOREM / MECHANIZED. |
| OR-T3 | **Incompatible Countermodel:** No triple of type $\mathbf{1}\times\mathsf{Bool}\times\mathbf{1}$ recovers $(*,\\mathsf{false})$ and $(\mathsf{true},*)$. | THEOREM / COUNTERMODEL | Left ends in `false`, right starts in `true`. | Boolean distinctness: $\mathsf{false} \neq \mathsf{true}$ contradicts compatibility requirement of OR-T2. | Attempting to glue disjoint regimes without boundary consensus. | Lean `Coda.OR.incompatible_countermodel` (via `Algebra.lean`) + Python `000_two_pairs_need_to_agree.ipynb`. Status: THEOREM / MECHANIZED. |
| OR-T4 | **Exact Repairs are Closed:** If $\delta = d_0 \alpha$, then $d_1 \delta = 0$. | THEOREM | Enriched complex with $d_1 d_0 = 0$, $\delta \in \operatorname{im}(d_0)$. | Nilpotence substitution: $d_1(d_0 \alpha) = (d_1 d_0)\alpha = 0 \cdot \alpha = 0$. Defect bound: boundary norm $\|d_1 \delta\| = 0$. | Complex non-nilpotence ($d_1 d_0 \neq 0$); non-exact defects. Implementer note (2026-09-23): $\Gamma_2$ means something only after $d_1 d_0 = 0$ has been checked on the declared data; an implementation must reject a non-complex, not score it. | Lean `CodaOr.exact_repair_is_closed`, `CodaOr.exact_implies_closed` (`T01SquareClassification.lean`) + Python `reproduce_section_6a_worked_example`. Status: THEOREM / MECHANIZED. |
| OR-T5 | **Empty Support Implies No Standing:** If the support sieve of $X$ is empty, $X$ has no standing ($\mathsf{Auth}(X) = \emptyset$). | THEOREM / FIREWALL | Comparison object $X$ with $\operatorname{Supp}_{\mathsf{Auth}}(X) = \emptyset$. | Constructive firewall: `HasAuthority X` stores a proof that $\operatorname{Supp}(X)$ is non-empty. Python returns `R_empty_support` with residual $1/1$. | Adjoined nodes without inbound certified arrows; consensus laundering. | Lean `CodaOr.empty_support_sieve_implies_zero_authority` (`L02SupportSieve.lean`) + Python `test_coda_or.py::test_gtor_04_support_sieve_necessity`. Status: THEOREM / MECHANIZED. |
| OR-T6 | **Envelope Membership is Not Standing:** There exists a comparison object $X \in \operatorname{Comp}_W(\mathbf{Reg}_\chi)$ that has no standing. | THEOREM / SCOPE FENCE | Comparison envelope object $X$. | Pointwise countermodel witness (`uncredentialed_comparison_object`). Absence of terminalizer or descent triplet blocks standing. | Assuming diagram completion mints standing; uncredentialed nodes. | Lean `CodaOr.completion_reflector_does_not_create_authority`, `CodaOr.completion_membership_not_implies_authority` (`L01NonCreation.lean`) + Python `test_coda_or.py::test_gtor_02_non_creation_firewall`. Status: THEOREM / MECHANIZED. |
| OR-T7 | **Missing Terminalizer / Invalid Leg Blocks Limit Standing:** If declared-terminalizer flag is false or any cone leg lacks standing/certificate, limit standing fails. | THEOREM | Limit candidate $L$. | Conjunctive standing condition: missing terminalizer or invalid leg yields refutation. Defect bound: residual mass $1/2$ or $3/4$. | Limit cones missing terminalization; unverified projection arrows. | Lean `CodaOr.limit_missing_terminalizer_lacks_authority`, `CodaOr.limit_invalid_leg_lacks_authority` (`T02LimitAuthority.lean`) + Python `test_coda_or.py::test_or_edge_cases_and_uncovered_branches`. Status: THEOREM / MECHANIZED. |
| OR-T8 | **Omniversal Object Not Assumed:** The proposition “a global omniversal comparison object is assumed” is definitionally false. | SCOPE FENCE | Category of comparison systems. | Constructive negative scope fence: `GlobalOmniversalObjectAssumed` is defined as `False`. Refusal to assume, not a proof of non-existence. | Assuming a global universal terminal observer. | Lean `CodaOr.omniversal_not_assumed` (`T02LimitAuthority.lean`). Status: SCOPE FENCE / MECHANIZED. |
| OR-T9 | **Reasoning Authority Non-Generation Fence (Paper 028):** Proposal generation depth or trace volume acquires zero authority. Reasoning authority is not generated; it is terminalized. | SCOPE FENCE | Proposal trace $\tau \in \operatorname{Traces}(\mathcal{P})$ | Proposal trajectories lacking authorized terminalizer path | Generation depth $\not\Rightarrow$ authority | Paper 028 (`AF-003`). Prior external test reference withdrawn 2026-09-23: that test checked empty-sieve refusal, a different property. Status: SCOPE FENCE (no mechanized evidence). |
| OR-T10 | Nonterminal computation must obey its declared resource policy | DECLARED POLICY | An external application supplies a budget and enforces it | This package has no budget scheduler or timeout theorem | Empty support is covered separately by OR-T5 | No package-local proof or runtime test of budget enforcement; former app-specific timeout values and evidence pointers remain withdrawn |

---

### 2. Appendix: Historical GTOR Mapping & Research Obligations

This appendix documents legacy claims (GTOR-01 through GTOR-21) from earlier drafting cycles. Items outside the scope of the finite manuscript (`paper.md`) are explicitly recorded as unmechanized research obligations with No operational authority is conferred.

| Legacy ID | Mapping to OR Claim | Scope / Status in Supplied Package | Explicit Obligation / Boundary Note |
| :--- | :--- | :--- | :--- |
| GTOR-01 | Maps to **OR-D3** (Comparison Object) | Subsumed by finite `ComparisonObject` record. The claimed "bicategory of all regimes" and "fully faithful 2-functor bicompletion" are **DISCLAIMED** in manuscript `Introduction & `6. | Finite records only; no bicategorical colimit claimed. |
| GTOR-02 | Maps to **OR-T6** (Non-Creation Firewall) | Mechanized pointwise via `uncredentialed_comparison_object`. The claimed "categorical adjunction" is **NOT CLAIMED** in current manuscript. | Adjunction overclaim withdrawn; pointwise countermodel retained. |
| GTOR-03 | Maps to **OR-D3** (Support Sieve) | Mechanized via `SupportSieve` with explicit target binding. | Sieve target and arrow targets must strictly bind to object ID. |
| GTOR-04 | Maps to **OR-T5** (Empty Support Refusal) | Mechanized via `empty_support_sieve_implies_zero_authority` and Python `R_empty_support`. | Hard refusal on empty support sieve. |
| GTOR-05 | Maps to **OR-D2** / **OR-T4** (Square Defect) | Mechanized via `HasSquareStatus` and Python `classify_diagram_square`. | Four-case ordered partition under exact rational cochain solver. |
| GTOR-06 | Maps to **OR-D4** / **OR-T7** (Limit Authority) | Mechanized via `LimitCandidate` and `limit_missing_terminalizer_lacks_authority`. | Cones require local terminalizer and valid legs. |
| GTOR-07 | Out of Scope / Research Obligation | **NOT IMPLEMENTED** in supplied package. Colimit loss ledgering remains an open research design obligation. | No operational authority is conferred. No colimit authority mechanization claimed. |
| GTOR-08 | Maps to **OR-T8** (Omniversal Non-Assumption) | Mechanized via `omniversal_not_assumed`. | Scope fence: omniversal object is not assumed. |
| GTOR-09 | Maps to **OR-T1** (Pair Gluing Uniqueness) | Subsumed by finite pair gluing (`pair_gluing`). | General 2-cell comparison is not claimed. |
| GTOR-10 | Maps to **OR-D2** / **OR-T4** (Square Classification) | Subsumed by OR-D2 and OR-T4. | Four labels via exact $\ell^1$ quotient distance. |
| GTOR-11 | Out of Scope / Research Obligation | **NOT IMPLEMENTED**. General weight functors $W: J^{\text{op}} \to \mathbf{Cat}$ are not formalized in Lean or Python. | Declared string weight classes only. |
| GTOR-12 | Out of Scope / Research Obligation | **NOT IMPLEMENTED**. Adjoint reflector construction is not formalized. | Pointwise deletion lemma only. |
| GTOR-14 | Maps to **OR-D2** (Square Status) | Subsumed by OR-D2. | Total ordered classification. |
| GTOR-15 | Maps to **OR-D3** (Weight Class Declaration) | Subsumed by `ComparisonObject.weight_class`. | Non-empty string required. |
| GTOR-16 | Maps to **OR-T5** (Empty Support Refusal) | Subsumed by OR-T5. | Duplicate of GTOR-04. |
| GTOR-17 | Out of Scope / Research Obligation | **NOT IMPLEMENTED**. Bounded LLM/evaluator test schemas are not mathematical proofs. | Empirical interpretation fence. |
| GTOR-18 | Out of Scope / Research Obligation | **NOT IMPLEMENTED**. Disagreement residual handoff to CODA-CS/CODA-A remains typed external protocol. | No operational authority is conferred. |
| GTOR-19 | Out of Scope / Research Obligation | **NOT IMPLEMENTED**. Monodromy loop cocycles are not in supplied manuscript or Lean files. | Open research obligation. |
| GTOR-20 | Enriched Environment Nilpotence | Implemented in Python `EnrichedEnvironment` ($d_1 d_0 = 0$). Matrix entries verified as exact rationals. | Zero-float enforcement on cochain differentials. |
| GTOR-21 | Out of Scope / Conditional | **OPEN / CONDITIONAL**. Global gluing of every cover remains conditional on authorized-glue hypothesis ($H3''$). | Not discharged in this package. |

---

### 3. Edge Cases, Exact Rational Arithmetic & Invariants

1. **Zero Floats Invariant:**
   All numerical scalars, matrix entries in differentials $d_0, d_1$, raw defect vectors, and quotient distances are represented strictly as exact rational numbers (`sympy.Rational` / `fractions.Fraction`). Floats, booleans, and symbolic variables in matrix positions strictly raise `TypeError` (enforced via `_validate_exact_rational` in `coda_or_core.py`).
2. **Target Binding Invariants:**
   - $\text{sieve.target} = \text{object.id}$
   - $\forall u \in \text{sieve.arrows},\quad u.\text{target} = \text{sieve.target}$
   Mismatches between arrow target and sieve target, or sieve target and object ID, strictly raise `ValueError` at construction.
3. **Defensive Immutability:**
   - `EnrichedEnvironment.d0` and `d1` store immutable snapshots (`sympy.ImmutableMatrix`), preventing post-construction mutation of differential matrices or complex nilpotence.
   - `DiagramDefectResult` stores immutable matrix copies of `raw_defect`, `boundary_image`, and `repair_2cell`. Modifying the caller's input after classification does not alter the stored result.
4. **Indeterminate Closure Defense:**
   In `classify_diagram_square`, if $d_1 \delta$ cannot be determined to be zero or non-zero (`d1_delta.is_zero_matrix is None`), the function raises `ValueError` rather than defaulting to an open defect.
5. **Protected Skeleton Discipline:**
   `ProtectedSkeleton.elements` is normalized to an immutable tuple of non-empty strings. Unledgered mutation or mutation with an empty string `loss_ledger=""` raises `SilentMutationRefusal`.
6. **Standing Policy Refinement:**
   - Lean `HasAuthority`: requires at least one supporting arrow, local terminalizer, descent triplet, and object/sieve/all-arrow target binding.
   - Python default evaluator: additionally enforces `require_all_sources=True` (every listed arrow must carry standing). For well-formed nonblank names and weight declarations, `require_all_sources=False` uses the same support, local flags, and target-binding conditions. No full Python/Lean equivalence theorem is claimed.
7. **Scope:**
   No operational authority is conferred unconditionally across all code, tests, and documentation.

Target-binding regressions: `CodaOr.old_flags_admit_mismatched_targets`, `CodaOr.mismatched_targets_have_no_authority`, and `CodaOr.bound_target_example_has_authority` in `lean4/Coda/Or/L02SupportSieve.lean`.

<a id="part-fda"></a>

## CODA-FDA (was ANA-107)

## Claim Ledger — CODA-FDA: Finite Descent Authority

**Paper Key:** `000_coda/fda`  
**Paper Identity:** `CODA-FDA` (`paper.md`, version: `v0.1.1`)  
**Date:** 2026-09-28  

This ledger catalogs all mathematical definitions, theorems, corollaries, and propositions in `paper.md`. All claims are framed strictly under finite operational authorization, type-theoretic dependent pairs, and exact rational arithmetic. The linear programming quotient solver is an external scalar calculator for guard $g_3$; it is not an authority-origin theorem.

Current finite checks include `test_coda_fda.py::test_valid_packet_and_guards_inhabits_authority`, `test_coda_fda.py::test_g5_candidate_identifier_binding`, and `test_review_regressions.py::test_g5_requires_matching_candidate_ids_for_declared_packet`. These test the declared packet model and candidate-ID binding; they do not establish external semantic verifier soundness.

---

### 1. Operational Standing & Attestation Framework

Standing in CODA-FDA is defined as an internal dependent pair:
$$\mathsf{Standing}(p) := \Sigma(t:\mathbb{T}) \bigl( \Pi^\sharp(\text{packet}, p) = \mathsf{inl}(t) \wedge \mathsf{IsAuth}(t) \bigr).$$

Standing requires both an exact terminal-branch pipeline execution path and seven derived halt guards. This operational record is definitionally distinct from the regime model predicate $\mathsf{Standing}_R(g, p)$ of Section 7. Soundness (FDA-T7) is proved strictly within the regime model under explicit verifier-soundness and grant-soundness hypotheses; operational standing (FDA-D2) is not connected to regime soundness without a declared regime embedding $R_\Pi$. The policy core consumes caller attestations. The separate execution harness records and checks all finite candidate certificates, stage-boundary skeleton snapshots, declared lift IDs and two-run replay. Neither proves external semantic soundness.

An external linear cochain repair operator $d_0: V_0 \to V_1$ with defect $x \in V_1$ and exact rational $L_1$ quotient distance $\Phi_1([x]) = \min_f \|x + d_0 f\|_{1, w}$ optionally provides a rational scalar to guard $g_3$ (`zero_residual_mass`). That solver measures leftover mass; it does not construct an authority cochain or prove an origin of standing.

---

### 2. Claim-by-Claim Mathematical Matrix

| ID | Paper Title & Statement | Type | Formal Symbol / Mechanism | Explicit Hypotheses | Status | Verification Evidence |
|---|---|---|---|---|---|---|
| **FDA-D1** | Five-field descent packet structure $(K, E, V, \tau, \Lambda)$ | DEFINITION | `GTFDA.DescentPacket`, `coda_fda_core.DescentPacket` | Declared carrier $K$, candidate family $E$, local verifier $V$, terminalizer $\tau$, continuation discipline $\Lambda$ | DEFINITION | Lean 4 `GtfdaAuthorityCore.lean`; Python `test_incomplete_packet_fields_refuse` |
| **FDA-D2** | Dependent operational standing pair $\mathsf{Standing}(p)$ | DEFINITION | `GTFDA.Authority`, `coda_fda_core.AuthorizationResult` | Proposal $p$, declared packet, pipeline returning $\mathsf{inl}(t)$, and $\mathsf{IsAuth}(t)$ | DEFINITION | Lean 4 `GtfdaAuthorityCore.lean`; Python `test_valid_packet_and_guards_inhabits_authority` |
| **FDA-D3** | Seven halt guards derived from evidence/attestations | DEFINITION | `GTFDA.HaltGuards`, `GTFDA.IsAuth`, `coda_fda_core.derive_guards` | Conjunction $g_1 \wedge \cdots \wedge g_7$ over pipeline acceptance, replay, zero residual mass, skeleton preservation, exhaustive candidate check, zero pending lifts, zero active refusal | DEFINITION | Lean 4 `GtfdaAuthorityCore.lean`; Python `test_mutation_single_guard_failure_kills_authority` |
| **FDA-T1** | One failed guard kills standing ($\neg\mathsf{IsAuth} \implies \text{no standing}$) | THEOREM | `GTFDA.failed_guard_non_creation` | Terminal $t$ with $\neg\mathsf{IsAuth}(\text{guards}(t))$ | PROVED in Lean 4 (0 axioms) | Lean 4 `GtfdaAuthorityCore.lean`; Python `test_mutation_single_guard_failure_kills_authority` |
| **FDA-T2** | No supplied packet implies no supplied standing | THEOREM | `GTFDA.missing_supplied_packet_non_creation` | `input = none` in `Option (DescentPacket Terminal)` | PROVED in Lean 4 (0 axioms) | Lean 4 `GtfdaAuthorityCore.lean`; Python `test_missing_packet_refuses_even_with_high_confidence` |
| **FDA-T3** | No terminal path, no standing ($\forall t, \Pi^\sharp \ne \mathsf{inl}(t) \implies \text{empty}$) | THEOREM | `GTFDA.authority_non_construction` | Proposal $p$ where $\Pi^\sharp(\text{packet}, p) \ne \mathsf{inl}(t)$ for all $t$ | PROVED in Lean 4 (0 axioms) | Lean 4 `GtfdaAuthorityCore.lean`; Python `test_incomplete_packet_fields_refuse` |
| **FDA-C1** | A refusal is not standing ($\Pi^\sharp = \mathsf{inr}(r) \implies \text{empty}$) | COROLLARY | `GTFDA.refusal_non_creation` | Refusal outcome $\Pi^\sharp(\text{packet}, p) = \mathsf{inr}(r)$ | PROVED in Lean 4 (0 axioms) | Lean 4 `GtfdaAuthorityCore.lean`; Python `test_refusal_codes_and_residual_mass_branches` |
| **FDA-T4** | A generated candidate is not standing | THEOREM | `GTFDA.authority_non_generation` | Generated candidate $c$ lacking terminalizer path | PROVED in Lean 4 (0 axioms) | Lean 4 `GtfdaAuthorityCore.lean`; Python `test_compat_evaluate_authority_with_prederived_guards` |
| **FDA-P1** | Leftover solver is not an origin theorem | PROPOSITION / SCOPE FENCE | `compute_cochain_residual_quotient` feeds $g_3$ scalar only | Defect $x$, repair matrix $d_0$, weights $w > 0$ | SCOPE FENCE (no authority cochain proved) | Python `test_cochain_quotient_bridge_zero_residual`, `test_cochain_quotient_bridge_nonzero_residual` |
| **FDA-T5** | A terminal has an execution history | THEOREM | `Coda.FDA.terminal_has_history` | Staged pipeline $\mathrm{run}(p) = \mathsf{ok}(t)$ | PROVED in Lean 4 (`{propext}`) | `FDA.lean`, `Algebra.lean` |
| **FDA-T6** | Routing refusal persists through later stages | THEOREM | `Coda.FDA.routing_refusal_persists` | Stage pipeline with $\mathrm{route}(p) = \mathsf{error}(f)$ | PROVED in Lean 4 (`{propext}`) | `FDA.lean`, `Algebra.lean` |
| **FDA-T7** | Standing is sound under two extra hypotheses in regime model | THEOREM | `Coda.FDA.standing_sound` | Verifier soundness $\forall p, e. R.V(p, e) \implies R.\mathrm{truth}(p)$ and grant soundness $\forall g, p. R.G(g, p) \implies R.\mathrm{entitled}(g, p)$ within regime $R$; applies to operational FDA-D2 only under declared embedding $R_\Pi$ | PROVED in Lean 4 (0 axioms) | `FDA.lean`, `Algebra.lean` |
| **FDA-T8** | Untrusted verifier countermodel | THEOREM | `Coda.FDA.untrusted_verifier_countermodel` | Trivial unit regime with unsound verifier | PROVED in Lean 4 (0 axioms) | `FDA.lean`, `Algebra.lean` |
| **FDA-T9** | Residual outcomes require an explicit promotion rule | POLICY | FDA-C1 proves refusal-branch exclusion only | Declared standing constructor and interface | The categorical no-map clause is WITHDRAWN 2026-09-27 as false; constant singleton functors are a countermodel | FDA-C1; manuscript FDA-T9 countermodel. No categorical mechanization claimed |
| **FDA-T10** | Role separation | POLICY / SCOPE FENCE | No dedicated Lean declaration | Declared interface and model scope | No semantic or institutional authority theorem claimed | FDA-T4 for missing paths; FDA-T7 and FDA-T8 for conditional soundness. External application tests are not package evidence |
| **FDA-T11** | Zero quotient distance does not establish semantic truth | POLICY / SCOPE FENCE | No dedicated Lean declaration | Declared interface and model scope | No semantic or institutional authority theorem claimed | FDA-T4 for missing paths; FDA-T7 and FDA-T8 for conditional soundness. External application tests are not package evidence |
| **FDA-T12** | Conditional verifier scope | POLICY / SCOPE FENCE | No dedicated Lean declaration | Declared interface and model scope | No semantic or institutional authority theorem claimed | FDA-T4 for missing paths; FDA-T7 and FDA-T8 for conditional soundness. External application tests are not package evidence |

---

### 3. Seven Derived Halt Guard Specifications

#### 3.1 Derived Halt Guard Definitions & Exact Boundaries

Guards are evaluated from `GuardEvidence` (aliased as `GuardAttestations`) using exact rational comparisons:

| Guard | Identifier | Derivation Rule | Exact Boundary Bound | Python Test Coverage |
|---|---|---|---|---|
| $g_1$ | `accepted` | `pipeline_accepted == True` | Strict boolean `type(val) is bool` | `test_valid_packet_and_guards_inhabits_authority`, `test_strict_bool_type_enforcement` |
| $g_2$ | `deterministic` | `replay_deterministic == True` | Strict boolean `type(val) is bool` | `test_mutation_single_guard_failure_kills_authority`, `test_strict_bool_type_enforcement` |
| $g_3$ | `zero_residual_mass` | `residual_mass == 0` | Exact rational vanishing ($0$ tolerance) | `test_cochain_quotient_bridge_zero_residual`, `test_cochain_quotient_bridge_nonzero_residual` |
| $g_4$ | `skeleton_preserving` | `skeleton_preserved == True` | Strict boolean `type(val) is bool` | `test_mutation_single_guard_failure_kills_authority`, `test_strict_bool_type_enforcement` |
| $g_5$ | `exhaustive` | Candidate IDs in $E$ verified | Exact candidate identifier set match | `test_g5_candidate_identifier_binding`, `test_zero_declared_candidates_not_exhaustive` |
| $g_6$ | `no_pending_lift` | `pending_lifts == 0` | Non-negative integer count $\equiv 0$ | `test_unauth_guard_branches_coverage`, `test_derive_guards_negative_validation_errors` |
| $g_7$ | `no_refusal` | `not active_refusal` | Strict boolean `type(val) is bool` | `test_unauth_guard_branches_coverage`, `test_strict_bool_type_enforcement` |

#### 3.2 Adversarial Fault Injection & Mutation Verification Matrix

Each test enforces a specific invariant via intentional fault injection, verifying that any invalidation strictly flips the outcome into refusal or raises an explicit exception:

| Target Invariant | Injected Fault / Mutation | Expected Outcome & Refusal Code | Verifying Test Name |
|---|---|---|---|
| Inhabited Standing | None (all nominal) | `inhabited = True`, `refusal_code = None` | `test_valid_packet_and_guards_inhabits_authority` |
| Packet Completeness | `carrier_k = ""` | `inhabited = False`, `refusal_code = "R_nopacket"` | `test_incomplete_packet_fields_refuse` |
| Fluency Independence | `packet = None`, `confidence = 0.999` | `inhabited = False`, `refusal_code = "R_nopacket"` | `test_missing_packet_refuses_even_with_high_confidence` |
| Guard Conjunction ($g_1$) | `pipeline_accepted = False` | `inhabited = False`, `refusal_code = "R_candidate"` | `test_mutation_single_guard_failure_kills_authority` |
| Guard Conjunction ($g_2$) | `replay_deterministic = False` | `inhabited = False`, `refusal_code = "R_unreplayable"` | `test_mutation_single_guard_failure_kills_authority` |
| Guard Conjunction ($g_3$) | `residual_mass = 1` | `inhabited = False`, `refusal_code = "R_candidate"` | `test_mutation_single_guard_failure_kills_authority` |
| Guard Conjunction ($g_4$) | `skeleton_preserved = False` | `inhabited = False`, `refusal_code = "R_candidate"` | `test_mutation_single_guard_failure_kills_authority` |
| Guard Conjunction ($g_5$) | Candidate IDs not matching $E$ / incomplete coverage | `inhabited = False`, `refusal_code = "R_candidate"` | `test_g5_candidate_identifier_binding`, `test_derive_guards_exhaustive_requires_full_coverage` |
| Guard Conjunction ($g_6$) | `pending_lifts = 1` | `inhabited = False`, `refusal_code = "R_candidate"` | `test_mutation_single_guard_failure_kills_authority` |
| Guard Conjunction ($g_7$) | `active_refusal = True` | `inhabited = False`, `refusal_code = "R_candidate"` | `test_mutation_single_guard_failure_kills_authority` |
| Zero Floats Invariant | `residual_mass = 0.0` (IEEE 754 float) | Strictly raises `TypeError: floats strictly forbidden` | `test_strict_float_rejection` |
| Zero Floats Invariant | `residual_mass = np.float64(0.0)` | Strictly raises `TypeError: floats strictly forbidden` | `test_strict_float_rejection` |
| Strict Boolean Type | `pipeline_accepted = "False"` (string) | Strictly raises `TypeError` | `test_strict_bool_type_enforcement`, `test_evaluate_authority_validates_certificate_and_distance` |
| Certificate Consistency | Certificate distance $\ne$ evidence residual | `inhabited = False`, `refusal_code = "R_contradictory_evidence"` | `test_residual_certificate_validation_and_mismatch_refusal`, `test_evaluate_authority_validates_certificate_and_distance` |
| Exactness Float Firewall | `Matrix([Float(2**60, 15)])` for $N=2^{60}$ | `cert.verify() is False` | `test_exactness_certificate_rejects_float_and_sympy_float` |
| Candidate ID Binding ($g_5$) | Omitted or mismatched IDs for declared packet | `exhaustive = False`, `refusal_code = "R_candidate"` | `test_g5_requires_matching_candidate_ids_for_declared_packet` |
| Import Order Independence | `import pipeline; from core import SealedPipeline` | Returns 0, `SealedPipeline is not None` | `test_import_order_independence` |
| Exact Homology Bridge | $\omega \in \operatorname{im}(d_0)$ (exact cycle) | `cert.distance = 0`, `inhabited = True` | `test_cochain_quotient_bridge_zero_residual` |
| Exact Homology Bridge | $\omega \notin \operatorname{im}(d_0)$ (obstruction) | `cert.distance = 2`, `refusal_code = "R_candidate"` | `test_cochain_quotient_bridge_nonzero_residual` |

---

### 4. Refusal Taxonomy

The Python companion implements the formal `RefusalCode` enum:

- `RefusalCode.R_nopacket`: Missing or invalid five-field packet (evaluated before guard inspection).
- `RefusalCode.R_candidate`: Terminal failed one or more deterministic halt guards (e.g. $g_1$, $g_3$, $g_4$, $g_5$, $g_6$, $g_7$).
- `RefusalCode.R_unreplayable`: Replay determinism guard $g_2$ failed.
- `RefusalCode.R_contradictory_evidence`: Supplied residual certificate failed verification or distance mismatched evidence residual.
- `RefusalCode.R_obstruction`: Nonzero quotient obstruction.

---

### 5. Vocabulary Fence & Scope Boundaries

#### 5.1 Terminology & Posture Fences

| Term / Posture | Preferred Framing | Prohibited Overclaim |
|---|---|---|
| Standing | Operational witness pair under declared packet and pipeline | Legal, institutional, or cosmic authority |
| Authorization | Stepwise policy evaluation over caller attestations | Autonomous real-world proof of pipeline run |
| Quotient Solver | External scalar calculator measuring leftover mass | Origin-of-standing theorem |
| Verifier | Local check producing evidence or failing into refusal | Inherently sound oracle for real-world truth |

#### 5.2 What CODA-FDA Does Not Support

1. **Does Not Prove Universal Operational Authority:** CODA-FDA defines a finite standing constructor under a declared context $S$. It does not establish authority outside this declared finite setting.
2. **Does Not Promote Fluency to Proof:** High logit confidence, benchmark scores, or LLM output fluency cannot satisfy the 5-field packet requirement or the 7 halt guards.
3. **Does Not Mint Global Authority:** No authority tokens, release gates, or external credentials are minted by this package.
4. **Does Not Claim Continuum Verifier Soundness:** Lean 4 formalization models the discrete definitional firewall; it does not claim infinite-dimensional or empirical verifier soundness.

#### 5.3 Narrowest Defensible Claim

In any finite evaluation setting $S$ with a declared 5-field descent packet $(K, E, V, \tau, \Lambda)$ and sealed pipeline $\Pi_S^\sharp$, operational standing (`AuthStanding`) is an inhabited dependent pair type if and only if all 7 derived halt guards hold simultaneously and the pipeline yields a terminal outcome in $\operatorname{inl}(\mathbb{T}_S)$.

---

### 6. Open Obligations and Verification State

1. **Lean 4 Mechanization Status:**
   - Core firewalls (FDA-T1–T4, FDA-C1) and reconstruction theorems (FDA-T5–T8, observation firewall, replay standing) elaborate under `lake build` with zero `sorry` stubs and zero non-kernel axioms (only standard `{propext}` for `Except` matching).
   - Carrier and candidate types in Lean are unrestricted `Type u`; finite carrier enumeration in Lean remains open.
2. **Computational verification scope:**
   - `code/fda/tests/test_coda_fda.py` and `test_fda_injected_mutations.py` test the attestation policy.
   - `test_fda_pipeline_integration.py` tests mixed candidates, per-candidate binding, all-stage refusals, observed skeleton/lifts, replay, trace integrity and immutability.
   - `test_exact_solver_contract.py` tests exact domain boundaries, primal-dual certificates and corruption refusals.
   - Counts, pass/fail status, coverage and interpreter versions belong to the release verification receipt; this ledger does not substitute old counts for a fresh run.
3. **Open Research Obligations:**
   - Integration of the full GTOC discrete differential apparatus with higher cocycle condition $d_1 d_0 = 0$ across multi-simplex graphs (retained as proposed research, not a current release requirement).
4. **Authority Effect:**
   - Strictly `None`. No row grants authority, admission, or publication standing.

### 7. Statement-level correspondence and operational limits

- FDA-T2 now concerns absence of a supplied optional input. The historical
  `uniform_non_creation` premise is impossible because an `Empty`-carrier packet
  exists. Neither theorem encodes Python's nonblank-field and unique-ID validation.
- Lean FDA-T5/T6 model one descent and verification. The Python harness enumerates
  a declared candidate tuple and requires every bound certificate to have zero
  distance; this finite extension is tested, not proved by those Lean theorems.
- The execution trace stores canonical immutable values. Skeleton equality is
  measured at stage boundaries under a declared projection; registry completeness
  and callback semantic adequacy remain model assumptions.
- The solver implementation is unweighted exact L1. General positive weights
  in the mathematical notation are not a supported API argument.

<a id="part-gtla"></a>

## CODA-GTLA (was ANA-109)

## Claim Ledger: CODA-GTLA (six jobs, not one machine)

> **Local kernel.** The precise GTLA-T1–T10 statements are listed in the rows below. `lean4/Coda/Shared/A.lean` is vendored. Other companion results are citations, not proofs supplied by GTLA. Python checks apply to declared finite inputs only.

**Ledger Version:** `3.2.1`

**Governing Standard:** `RULE[user_global]` (Narrow claims, zero un-scoped hype verbs, typed status)

---

### 1. Summary of Typed Status Codes

- `DEFINITION / IMPLEMENTATION`: named data or finite operations, without a general categorical theorem.
- `PROVED-LEAN`: the exact named declaration and its stated hypotheses; current replay results belong in the verification receipt.
- `PROVED-PROSE`: a written argument for the stated result, not an executable example.
- `CITED`: an external companion statement; its proof and build are not supplied by this package.
- `HISTORICAL`: a dated reference or provenance report, not a new verification result.
- `POLICY`: a declared evaluation or authorization rule.
- `CHECKED-FINITE`: finite computational evidence only; the exact command and revision belong in the verification receipt.
- `OPEN`: an unproved construction or unsupported stronger interpretation.

#### External implementation citation policy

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

### 2. The 39 Scoped Claim Summaries

| ID | Title / Scope | Statement & Bound | Status | Evidence / Verification |
|---|---|---|---|---|
| **GTLA-01** | Sequential evaluation | The named five-stage Python procedure evaluates a finite input in order. The Lean evaluator reads a smaller record of declared flags and natural distances. No category or five-functor theorem is asserted. | DEFINITION / IMPLEMENTATION | §§2–5; `code/gtla/coda_gtla_core.py::execute_master_normal_form`; GTLA-T1–T10 below. |
| **GTLA-02** | Local terminal separation | The declared evaluator returns one of three disjoint constructors. Zero defect with no declared licence is a refusal; a positive closed residual is a residual. These model facts do not authenticate external grants. | PROVED-LEAN / POLICY | §3; GTLA-T8–T10; `docs/lean_claim_map.md`; finite regressions in `code/gtla/tests/test_review_regressions.py`. |
| **GTLA-03** | Repair and remaining obligations | The finite LP routine returns an exact repair or a positive residual certificate. It constructs no extended carrier and enumerates no tied minimizers. The historical repair-or-extension programme remains external. | IMPLEMENTATION / OPEN | §5; `execute_two_rule_repair_loop`; external historical `Completion.rule1_repair_or_extension` at `3100c4ed5ce70d2b6cff6d2ccd3b0251cf918d0a`, not replayed here. |
| **GTLA-04** | Declared source boundary | The sealed derivation is cited at an immutable historical revision; this package does not certify a live isolation or source-audit process. | HISTORICAL | External `dbccpage/19L57G1`, commit `3100c4ed5ce70d2b6cff6d2ccd3b0251cf918d0a`. No local diagram or build is asserted as evidence. |
| **GTLA-05** | Historical bibliography | Historical record identifiers are retained as bibliographic pointers. Their appearance here does not assert that a new deposit has been published or that all relations have been independently verified. | HISTORICAL | `docs/references.md`; release metadata; external resolver verification belongs in the release receipt. |
| **FDN-01** | Inhabited Distinction | An irreflexive relation with supplied related pair witnesses non-vacuous difference; irreflexivity is declared rather than entailed. | CITED | External sealed derivation `dbccpage/19L57G1` at `3100c4ed5ce70d2b6cff6d2ccd3b0251cf918d0a`; exact statement replay is outside this package. No local cost or record theorem is evidence for this entire statement. |
| **FDN-02** | Image Descent & Collision Obstruction | For maps $p : X \to P$ and $q : X \to Y$, a factorizer on $\mathrm{im}(p)$ exists if and only if $q$ is constant on the fibers of $p$. Observational collisions obstruct factorization. | CITED | External sealed derivation `dbccpage/19L57G1` at `3100c4ed5ce70d2b6cff6d2ccd3b0251cf918d0a`; exact statement replay is outside this package. No local cost or record theorem is evidence for this entire statement. |
| **FDN-03** | Scope of Exhaustion & Tied Comparison | Incomplete search cannot obstruct; sub-menu exhaustion requires declared candidate boundaries; non-isomorphic minimal candidates are retained as ties. | CITED | External sealed derivation `dbccpage/19L57G1` at `3100c4ed5ce70d2b6cff6d2ccd3b0251cf918d0a`; exact statement replay is outside this package. No local cost or record theorem is evidence for this entire statement. |
| **FOC-01** | Repair Quotient Space | Over a field and vector space, declared linear repairs define an equivalence relation with quotient $Q^1 = C^1 / \mathrm{im}(d_0)$. | CITED | External FOC companion, cited in §1 and References; exact source is outside this package. No local cost or record theorem is evidence for this entire statement. |
| **FOC-02** | Dual annihilator separation | For finite-dimensional vector spaces over an ordered field, a vector outside a linear repair image has an annihilator with positive pairing after rescaling. Over an arbitrary field the conclusion is a nonzero pairing. | CITED | FOC companion, dual-separation statement; local rational witnesses: `validate_dual_witness`. |
| **FOC-03** | Exactness Implies Closure | In a two-stage complex with $d_1 \circ d_0 = 0$, exact repairs at stage 1 automatically satisfy closure under $d_1$. | CITED | External FOC companion, cited in §1 and References; exact source is outside this package. No local cost or record theorem is evidence for this entire statement. |
| **FOC-04** | Attained positive weighted minimum | On finite-dimensional real coordinates with strictly positive weights, the weighted L1 distance attains its minimum on a nonempty closed affine repair subspace. Convexity alone is insufficient. | CITED | FOC companion, quotient-distance theorem; exact rational finite LP implementation in `code/shared/cochain_presentation.py`. |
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
| **A-01** | Residual zero, kernel and idempotence | For an additive idempotent projection C, residual zero is equivalent to Cx=x; the residual lies in ker(C) and is idempotent. The range equals the fixed set. | PROVED-LEAN (vendored) | `Coda.A.residual_zero_iff`, `residual_in_kernel`, `residual_idempotent`, `range_fixed_iff` in `lean4/Coda/Shared/A.lean`. |
| **A-02** | Residual transport | Additive intertwiners carry residuals to residuals; idempotence is not needed for this commuting identity. | PROVED-LEAN (vendored) | `lean4/Coda/Shared/A.lean`; `Algebra.lean` wrappers. |
| **A-03** | Quotient factorization | An additive map respecting the declared residual quotient relation factors uniquely through that quotient. | PROVED-LEAN (vendored) | `lean4/Coda/Shared/A.lean`; quotient hypotheses and factorization declarations, not a general category theorem. |
| **GTLA-06** | Role Non-Impersonation Program (Paper 004) | A proposal does not constitute authority: $p \in \mathcal{P} \not\Rightarrow \mathsf{Auth}(p)$. Tower positions ($\partial, \mathbb{A}, \chi, \mathfrak{O}, \kappa, \Lambda\Omega$) cannot impersonate each other; rubber-stamping is prohibited. | ~~THEOREM / POLICY~~ POLICY; CHECKED-FINITE (retyped 2026-09-23) | Paper 004 (`AF-005`); `test_review_regressions.py::test_declared_token_schema` and `test_coda_gtla.py::test_authority_firewall_rejects_forged_receipt_with_invalid_semantics` (in the declared model a token carries a seal field whose validity is an assumption; no external signature verification is implemented — monograph §5.1; former external citation: commit `0e1e7d5` `apps/coda/tests/test_coda_firewall.py` node `test_authority_token_cannot_be_internally_minted`) |
| **GTLA-07** | The Authority Gap & Exactness Fraud (Paper 005) | A vanishing quotient defect does not imply semantic correctness ($\Phi_1 = 0 \not\Rightarrow \text{Truth}$). Observers erase defects (Lemma O1); zero defect without license routes to $\mathbb{F}_{\mathrm{term}}$ (REFUSED) per GTLA-T9, not $\mathbb{T}_{\mathrm{auth}}$. | ~~THEOREM / POLICY~~ SCOPE FENCE + POLICY; CHECKED-FINITE (retyped 2026-09-23) | Paper 005 (`AF-031`); `test_coda_gtla.py::test_non_promotion_firewall_zero_defect_unlicensed` (former external citation: commit `0e1e7d5` `apps/coda/tests/test_high_dim_stress.py` node `test_high_dim_firewall_unlicensed_routes_to_closed_residual`) |
| **GTLA-08** | Coproduct Separation Theorem (Paper 027) | The verifier certificate type splits as a coproduct $\mathbb{T} = \mathbb{T}_{\mathsf{auth}} \oplus (\mathbb{T}_{\mathrm{res}} + \mathbb{F}_{\mathrm{res}})$. Residual outcomes cannot inhabit the authority summand in the declared sum type. ~~The historical assertion about $\operatorname{Nat}(\Omega_{\Lambda\Omega}, \mathsf{Auth})$ is OPEN: the required categories, functors and naturality argument are not supplied.~~ WITHDRAWN 2026-09-28: the categorical no-map claim is false in general (countermodel: constant singleton functors admit a natural transformation while coproduct injections remain distinct). Constructor disjointness is retained; promotion restrictions are interface policy. | ~~THEOREM / POLICY~~ PROPOSITION (retyped 2026-09-23; categorical claim WITHDRAWN 2026-09-28): constructor disjointness proved in Lean as GTLA-T8 locally and FDA-C1 externally; categorical no-map withdrawn | Paper 027 (`AF-001`); Lean `CodaGtla.auth_disjoint_refused`, `CodaGtla.auth_disjoint_anomalon`, and external `GTFDA.refusal_non_creation` (CODA-FDA FDA-C1). The categorical no-map claim is withdrawn. `test_coda_gtla.py::test_terminal_outcome_post_init_invariants` and `test_certificate_boundaries.py::test_terminal_constructors_and_dual_validation_reject_inconsistent_data` (CHECKED-FINITE; former external citation: commit `0e1e7d5` `apps/coda/tests/test_coda_firewall.py` node `test_audit_authority_firewall_suite`) |
| **GTLA-09** | Non-Terminal Computation Halting (Paper 028) | Reasoning authority is not generated; it is terminalized. Exhausting a declared time or step budget, or an empty candidate sieve, forces typed refusal into $\mathbb{F}_{\mathrm{term}}$. ~~Budget exhaustion (> 3.0s), infinite proposal loops~~ WITHDRAWN 2026-09-23: the figure was one app configuration; loops are covered only through the budget. | ~~THEOREM / POLICY~~ POLICY; CHECKED-FINITE (retyped 2026-09-23) | Paper 028 (`AF-003`); `test_coda_gtla.py::test_master_normal_form_refusal_empty_sieve` (empty sieve halts with typed refusal; former external citation: commit `0e1e7d5` `apps/coda/tests/test_high_dim_stress.py` node `test_budget_exhaustion_inside_layer_one_refuses`). ~~The former citation, the 1,000-vertex runtime test~~ WITHDRAWN 2026-09-23: it asserted CLOSED_RESIDUAL, not refusal. |
| **GTLA-10** | The Anomalon Boundary Invariant (Paper 029) | $\mathrm{Real}_0 = \text{Primitive Difference} \cup \text{Structure}$ (a declared commitment). With $C$ idempotent and $\mathrm{im}(C) = \mathrm{im}(d_0)$, a class with $\Phi_1 > 0$ has non-zero leftover $x - Cx$, and no repair from $\mathrm{im}(d_0)$ changes it (CODA-A A-T9, restated). Persistent append-only registration is an external app requirement; the historical test citation below is not a current persistence proof. ~~Non-zero coherent residuals ($\Phi_1 > 0, \Gamma_2 = 0$) are irreducible in $V / \mathrm{im}(C)$ and locked into the Anomalon register.~~ WITHDRAWN 2026-09-23: $C$ and $d_0$ were unrelated (counterexample in CODA-A A-T9). | ~~THEOREM / ONTOLOGICAL INVARIANT~~ DECLARED COMMITMENT + THEOREM (CODA-A A-T9) + CHECKED-FINITE register (retyped 2026-09-23) | Paper 029 (`FOC-002`); CODA-A `code/a/tests/test_a_t9_retention.py`; `test_coda_gtla.py::test_master_normal_form_closed_residual_anomalon` (anomalon closed residual; former external citation: commit `0e1e7d5` `apps/coda/tests/test_high_dim_stress.py` node `test_surviving_residual_is_read_back_from_the_register`). ~~The former citation, the end-to-end anomalon pipeline test~~ WITHDRAWN 2026-09-23: it never read the register. |
| **GTLA-11** | Verification Limits & Authority Typing (Paper 030) | Elaboration is not auditing; verifiers cannot certify their own license (C4 trust root). Authority is strictly typed: ContractAuthority, VerifierScopedAuthority; SemanticAuthority is UNAVAILABLE. | SCOPE FENCE | Paper 030 (`OE-018`); `test_review_regressions.py::test_model_license_is_scoped` and `test_coda_gtla.py::test_authority_firewall_rejects_forged_receipt_with_invalid_semantics` (CHECKED-FINITE: a self-referential envelope refuses; former external citation: commit `0e1e7d5` `apps/coda/tests/test_triad_and_foundations.py` node `test_verification_limits_firewall`). ~~`apps/coda/tests/test_coda_firewall.py` (the module as a whole)~~ |

---

### 3. Claim Hygiene Ledger Verification

- This table has 39 summaries. The ten active paper theorems GTLA-T1–T10 have the separate exact statement map below.
- A passing finite test is not a proof of a universal result. No categorical proof is inferred from a cost identity.
- Public note: leftover class is not standing; local Lean is span/trace/firewall.

### 4. Exact local theorem map

The cycle-quotient Python examples have no corresponding local Lean spectral-sequence theorem.

### 5. Finite companion evidence

| ID | Scope | Python evidence | Formal boundary |
|---|---|---|---|
| CD-12 | Regular action of a supplied validated finite groupoid on its incoming arrows; identities, composition and injection are checked | `test_review_regressions.py::test_regular_action_handles_noncyclic_groups_and_arrow_renaming` | No local Lean faithful-functor theorem |
| MUR-03 | Finite relation comparisons under reassociation and relabeling | `test_hott_higher_category_adversarial.py` | No Lean bicategory or HoTT theorem; finite examples do not prove general coherence |
| MUR-04 | Section 5.2's bounded two-row E2 cycle quotient, with valid representative changes and one nonzero example | `test_spectral_sequence_nerve.py::test_nonzero_d2_uses_cycle_quotient_while_total_class_is_zero` | No general spectral-sequence implementation or Lean theorem; the former positive canonical-triangle claim is withdrawn |

---

## TRC — Two Rules consolidation (2027-01-01)

| ID | Claim | Classification | Owner |
|---|---|---|---|
| TRC-C01 | Obstruction removal requires demand preservation on the original terms; a same-carrier demand change creates a new obligation and does not discharge the old one. The arbitrary-carrier `demand_change_keeps_original_obstruction` is a tautology (conclusion = first hypothesis), retained only as a scope fence; no evidence transport across carriers, demands, or legal-operation sets is established | CHECKED FINITE EXAMPLE (TR-017) + scope fence (tautology downgraded, 2027-01-01 review) | `TwoRulesConsolidation.weakened_descent_does_not_discharge`; fence `demand_change_keeps_original_obstruction` |
| TRC-C02 | A certificate/residual does not silently transfer across demand, evaluator, carrier, coverage or evidence version | CORRECTION (custody scope made explicit) | TRC-C01; MUR descent-square machinery (existing) |
| TRC-C03 | Existence of the abstract repair `(p,d)` is not a cost receipt for acquiring the missing distinction | ALREADY ESTABLISHED | `Aleph.Refinement` header fence; this entry |
