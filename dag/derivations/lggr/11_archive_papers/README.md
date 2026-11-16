# Archived papers: ownership and Omega reuse review

## Volume I checkpoint after P3 — 2026-11-15

[Verified migration checkpoint](volume_i/milestone_after_p3.md): 27 completed scoped imports, 6 partial or empirical assessments, and 29 initial mappings among 62 Volume I records. Across all 19 papers, 458 of 491 records have no dedicated claim-level closure. Omega main was checked at `cf7518990996e22d556997f8f269307085471e4f`; P3 and its prerequisites are merged. F3 uses DER-9132, while DER-9127 belongs to F2.

The raw 662-node LGGR DAG retains its original proof/source status categories. Current migration results are separate, source-bound checkpoints. All 941 published archive files are preserved. Seven Volume I edition differences and active consumers prevent deletion; no file is cleared for removal. Earlier dated rows and receipts below remain historical.

Review date: 2026-11-13 (America/New_York). **AuthorityEffect: None.**

The mathematics can largely be consolidated into Omega Codex. The evidence does **not** yet justify eliminating LGGR: no whole-paper subsumption is established, several packages have no same-named Omega manuscript, existing copies differ, and empirical and implementation claims need their own evidence. The published/source packages remain unchanged.

This review pins LGGR to [`5a132051a6ca`](https://github.com/dbccpage/local_green_global_red_lggr/commit/5a132051a6ca5f44eed0d3e72c964d524b04208f) and Omega remote `main` to [`53b5e882f67e`](https://github.com/dbccpage/omega_codex/commit/53b5e882f67eac35121c11d5d64a1ed52d9f3694). Both commits were verified against GitHub. The LGGR checkout matched its source pin; Omega is read through the pinned Git object, not its checkout or uncommitted files. A final remote recheck advanced the initial Omega pin from `4729e960e2ba` to `53b5e882f67e`: all 32 selected nodes, their artifact hashes and the seven matched archive packages were unchanged. The added [OWE-120](https://github.com/dbccpage/omega_codex/blob/53b5e882f67eac35121c11d5d64a1ed52d9f3694/docs/wdp_action_continuum_owed.md) explicitly retains continuum bridges as open obligations. These are snapshot conclusions, not claims about subsequent changes to `main`.

## Paper-by-paper decisions

Each linked review records the source, proposed owner, exact gaps, existing Omega artifacts and individual claim dispositions. Read them in this order; a later paper does not silently discharge an earlier obligation.

| Paper | Does it belong in LGGR? | Preferred mathematical home and current coverage |
|---|---|---|
| [I — Evaluated path kernels](papers/I.md) | Yes: core LGGR. | Omega descent/information and succession. DER-162 reconstructs much of the finite calculus; weighted-kernel adapters and the prospective prediction experiment remain. |
| [II — Organizational gluing](papers/II.md) | Yes: core with an application interpretation. | Omega evaluator gluing; organization/authority/timing fields remain declared application premises. |
| [III — Six-role overlay](papers/III.md) | Yes, mainly a synthesis of I–II. | Reuse their Omega calculus; role semantics and real/probabilistic adapters are additional obligations. |
| [IV — Completion-relative obstruction](papers/IV.md) | Yes: core local/global distinction. | DER-163 reconstructs the integer tower and moving-witness criterion; general inverse limits, 2-adics and Mittag–Leffler are separate. |
| [V — Local green, global red](papers/V.md) | Yes: directly about observer blindness. | DER-110 and DER-212 are substantial but narrower reconstructions. Preserve the stronger archived real/Mathlib statements. |
| [VI — Aggregation and probing](papers/VI.md) | Yes: observation-only blindness. | DER-213 provides integer Gram/probing results; rational/real transport and the SVD bound remain distinct. |
| [VII — Projection residuals and composition](papers/VII.md) | Yes: mathematical consolidation. | Omega already has strong reuse candidates, including rational optimum certificates in DER-164 and constructive packing in DER-201. |
| [VIII — Streaming discovery](papers/VIII.md) | Yes for mathematics; also contains experiments/runtime design. | Reuse DER-153/208 and cochain results; retain benchmark receipts as empirical artifacts with a separately chosen runtime owner. |
| [003 — Representation abundance](papers/003.md) | Partly: blindness and cycle witnesses fit; selection/physical-authority questions are broader. | Omega report fibers and holonomy, particularly DER-05/11/121. Graph/rational and family-selection adapters remain. |
| [004 — Role non-impersonation](papers/004.md) | Not primarily LGGR. | Omega predicate descent/typed refusal. DER-118 directly reconstructs part of C14, without granting operational authority. |
| [009 — Conditional density lift](papers/009.md) | General representation/duality mathematics with obstruction examples. | Omega obstruction and representation geometry. DER-216 carries discrete slackness, not the real projector/Xi/selector construction. |
| [013 — Operator lifts](papers/013.md) | General representation mathematics. | Omega representation fibers and trace geometry. Integer identities do not settle real projective topology or sign selection. |
| [018 — Constraint regulation](papers/018.md) | Adjacent selection policy with a mathematical core. | Omega residual inequality; preserve ranking/penalty choices and implementation contracts as such. |
| [019 — Observer control](papers/019.md) | Partly: coverage/blindness is LGGR; the controller is an application. | DER-151 reconstructs raw weighted norms and a counterexample, not arbitrary real quotient LP control. |
| [026 — Operator proposals](papers/026.md) | Both LGGR and general transformation theory. | Omega behavioral quotients (DER-39), typed paths (DER-31), and graph certificates. |
| [027 — Authority firewall](papers/027.md) | Not primarily LGGR. | Typed evidence/authority research. Coproduct separation, categorical assumptions and artifact-dependent audits must remain separate. |
| [028 — Finite authority/computation](papers/028.md) | Broad computation/authority synthesis. | Omega computation and scoped research. Finite flags do not prove the inherited LLM claims or construct authority objects. |
| [029 — Anomalon boundary](papers/029.md) | Foundational proposal, not an LGGR core paper. | Omega historical foundations/hypotheses. Retain the posited channels, carrier assumptions and open ontological conjecture explicitly. |
| [030 — Verification limits](papers/030.md) | General calibration/security work with an LGGR connection. | DER-119 reconstructs finite calibration; capability protection and host integration require implementation evidence. |

## What was registered

The [claim ledger](../../../atlas/atlas_claim_ledger.md#archived-papers-source-census-and-omega-comparison) and [DAG](../../derivation_dag.json) now contain **491 source assertion records**: all **285 numbered rows** of the 15 current standalone ledgers, named manuscript statements, supplemental assertions from the four papers without current ledgers, inherited claims, definitions and obligations. Historical `_support/history` ledgers were not substituted for the revised papers.

These are source records, not 491 independent theorems. Seventy-four manuscript records explicitly overlap ledger rows, and some rows remain compound. The census does not certify that every prose sentence has been atomized or that every source assertion is true. Original evidence columns, text, line ranges and hashes are preserved. `ARCHIVED_UNREPLAYED` makes no fresh proof claim and does not overwrite the original source status. Existing core proof/test statuses are unchanged.

The [paper inventory](paper_inventory.json) and [Omega snapshot](omega_snapshot.json) distinguish:

- a same-named archive copy;
- an active mathematical reconstruction with stated differences;
- a related result that still needs an adapter;
- a claim whose derivation was not established;
- definitions, policies, implementation claims and empirical observations.

An unsuccessful match is not a proof of non-derivability. Related claims and candidate owners are comparison links, **not asserted DAG dependency edges**. No target proof, Rust port, repository move or retirement is claimed by this review.

## Findings that affect consolidation

**VII has a stronger existing route in Omega.** Local LGGR-C28 checks arithmetic on supplied optima and LGGR-O04 retains the certificate gap. Omega DER-164 includes rational packing and negative-mass certificates and derives the values. Its number system, scale and table encoding must be matched before linking that result as a discharge. DER-201 separately supplies constructive packing. Neither establishes quantum realizability or arbitrary real-valued optimization.

**The diagnostic quotient must be named precisely.** The detailed [Volume I review](volume_i/README.md) corrects the first-pass reading: the source ledger says three classes, but its Lean theorem keys the four absolute local/global verdict pairs. Omega matches that formal source task. The three-kind packet is a different quotient.

**VIII does not close I's predictive hypothesis.** Eight tasks with all-green rates do not test whether pre-terminal historical defect features outperform a local-pass-only baseline on held-out failures. Preserve I F1 as prospective work. Likewise, a monitor's lack of observed collisions does not prove report sufficiency on unseen states.

**Arithmetic carrier changes matter.** Real, rational, integer and doubled/scaled integer statements are separate. V/VI and the density/operator papers retain real proofs not supplied by Omega's discrete reconstructions. The archived Lean may be reusable without re-proving it, but its exact type, imports, toolchain and target build must be checked first.

**A source claim about non-repairability needs correction.** Paper 027 Definition 2.1 restricts certificates to nonzero first-cohomology classes. In fact any nonzero class in the repair quotient already excludes repair, including a closure failure. The distinction in DER-51 gives the appropriate replacement; the archived text is retained.

**Several authority claims are deliberately limited by their own sources.** Retain AF-03's vacuity disclosure; FA-D3A's mismatched eight-tuples; FA-D3C's refusal to promote Boolean gates to a dependent authority object; and the Anomalon paper's open priority conjecture. Copying a type definition does not close these obligations.

## Preservation and retirement boundary

The [preservation manifest](archive_manifest.json) records SHA-256 and size for **all 941 files under `atlas/archive`**, including PDFs, ZIPs, licenses, Lean/Python sources, receipts and historical support material. The check compares both content and the complete path set.

Omega has same-named current manuscripts for I–VI and 009. Six of these manuscripts match byte-for-byte; V differs. At full-package level, only III is entirely identical under the matched directory. Other packages contain differing files; 009 also has seven missing files. Exact paths are recorded in the inventory. The other twelve packages have no exact-basename manuscript match in the pinned tree; equivalent or differently named content may still exist.

The proposed sequence is to complete one paper's adapters and scoped reuse at a time, beginning with I, then record its verified Lean and Rust links in Omega. Preserve a versioned copy of each complete publication package and reconcile differences without overwriting either edition. Any eventual LGGR retirement also needs an owner for its live application, workflows, receipts and existing non-paper claims; this paper review alone does not establish that those functions have been replaced.

## Volume I follow-up

The [claim-by-claim review](volume_i/README.md) adds one Section 6 assertion to the census (491 total), replays source and target Lean evidence, and adds an independent Rust oracle. Its [migration gate](volume_i/migration_gate.json) is closed under the user's [lossless migration contract](migration_contract.md).

## Validation scope

`cargo test --locked --manifest-path code/rust/Cargo.toml` passed: **58 tests**, including five archive-review integrity checks. The archive review tests check preserved bytes, complete numbered-ledger coverage, source excerpts, unique IDs, pinned candidate references and the separation of recorded evidence from active proof statuses. Existing DAG tests also check ledger agreement and acyclicity.

These checks validate the census and evidence links. They do not rebuild the 19 archived Lean packages, run historical Python experiments, rerun live model calls, or replay Omega's full Lean/Rust development. No paper, PDF, ZIP or archived proof was edited.

The Volume I follow-up rechecked remote main at [`88d430a326db`](https://github.com/dbccpage/omega_codex/commit/88d430a326dbea354d28c69294b2ff144a3ec5df). Its source hashes and conclusions remain unchanged; the [detailed review](volume_i/README.md) records relocated receipt paths and the two new, unrelated DAG nodes.

## Historical Omega recovery checkpoints

[Omega recovery evidence](omega_recovery/README.md) preserves the minimax, history, transport and cochain verification records and the final stopping inventory. These dated checkpoints supplement this review; they do not promote source proof statuses or establish current remote completeness.
