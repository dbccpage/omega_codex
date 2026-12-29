# ANA-003-WOLAND: Woland Retinue — The Finished W-RUN Record

- **Level ID:** `ANA-003` (integrated from `ANA-998-WOLAND-RETINUE`; historical claim IDs `ANA998-*` preserved)
- **Status:** `W-RUN` is not a committed-source certificate. The next `wave_id` stays closed. For the broader Project Anomalon status and engine census, see [`paper_foundation.md`](paper_foundation.md) and [`integration_plan.md`](integration_plan.md).
- **Reading order:** This paper follows the Moscow distillation runner. Reading order is not a proof dependency.
- **Canonical owner:** [`fm/lean/OmegaEngine/Moscow/Woland`](../../fm/lean/OmegaEngine/Moscow/Woland/README.md). This paper explains. It does not own a second engine.
- **Shipped runner (historical paths):** `experiments/anomalon/omega_engine_moscow/analyze_routine/matryoshka_distill.py` at `RUNNER_VERSION = "v1.3"`, and `experiments/anomalon/omega_engine_moscow/analyze_routine/woland_live_suite.py` (no longer present at those paths in the current tree).
- **Schedule (historical paths):** `experiments/anomalon/omega_engine_moscow/analyze_routine/WOLAND_RETINUE_DONE.md`; invariants in `experiments/anomalon/omega_engine_moscow/analyze_routine/MATRYOSHKA_PLAN.md` (historical paths, no longer present at those paths in the current tree).
- **AuthorityEffect:** None.

The executable check is [`code/check_retinue_run.py`](code/check_retinue_run.py). It calls the shipped functions. The Lean file [`RetinueRun.lean`](../../fm/lean/OmegaEngine/Moscow/Woland/RetinueRun.lean) records the same decisions on strings.

---

## 1. What W-RUN built

`W-RUN` exercises the distillation runner offline. The ledger records `required_tests_complete = true` and `offline_scope_complete = true` because the registered offline commands passed. That record is not a committed-source W-RUN certificate. The allowed-archive cell for `W-RUN` is `none`. Live mode and archive moves stay unauthorized. Those permissions are not part of offline completion.

The Rust receipt at `src/omega_engine/woland/receipts/w-run-closure.json` records the clean checkout and keeps `w_run_certificate` false. That record is not a committed-source W-RUN certificate. `T-W-RUN-023` stays `blocked` because live mode is not run. `--mode live` returns 2 and does not call a provider. Held-out `woland/002_first_consolidation.md` and `woland/003_kwik_kwio_and_matryoshka_design.md` are not Wave 0 extraction inputs when they are presented. A path that is not presented stays not encountered.

```text
archiveAdmitted completeness stopAfter :=
  completeness = "FULL" ∧ stopAfter = "l4"

liveModeAuthorized mode :=
  mode = "offline"
```

A trailing space on either archive field is a refusal before the authorization message. Exact `FULL` and `l4` still does not authorize a move: the refusal contains `Complete is not Authorized`. A non-empty fallback, including a single space, is a refusal under the same rule as Lean `fallback != ""`. The comparison does not strip the string. An empty `FUGU_BASE_URL` raises `fugu-ultra-v2.0: FUGU_BASE_URL is not set in .env` before a socket. An offline mock bout records HTTP calls as 0.

## 2. Family split

Python `model_family` is the stripped, lowercased prefix before the first `/`. On the recorded free-model list, `meta/muse-ember-1.1:free` and `nvidia/nemotron-3.5-super-vl:free` differ. A pool whose ids are `meta/muse-ember-1.1:free` and `meta/other` has no other family.

Lean `modelFamily` classifies those recorded ids, and `meta/other`, by whole-string equality. It returns `""` for every other id. It does not decode a general UTF-8 prefix. The general split stays in the shipped Python function.

## 3. Kernels on disk that W-RUN does not run

These modules are imported by the Aleph aggregate. Their theorems are not `W-RUN` results.

| Module | What it states | What it does not state |
| --- | --- | --- |
| `AdditiveRepair.lean` | Integer replacement changes the aggregate by `fresh - old` when `old` occurs. | A rounded floating-point repair. |
| `ProjectionCertificate.lean` | A supplied certificate implies the idempotent, image, and class laws it already stores. | Existence of a projection, a basis, a norm, or a canonical map. `certificateCorrect_is_not_existence_claim` restates its hypothesis. |
| `DirectedSystem.lean` | A finite directed index with compatible report and demand maps can carry an obstruction section. | That such a section exists for a Moscow archive. |
| `GradedFactorization.lean` | One depth-indexed obstruction blocks a factor through that report. | An iterated `Joint` across changing codomains. |

## 4. What this paper does not claim

- It does not claim that `W-000` or any later wave passed.
- It does not claim that `_archive/live_remainder_20261213` is a distillation. That custody record says `NOT_A_DISTILLATION`.
- It does not claim that `woland_v013` implements every historical behavior.
- It does not authorize an archive move. `wRunAllowedArchive` is the empty list.
- It does not assign a version after v013.

The near miss is the string `FULL ` beside the string `FULL`, with stop `l4` in both cases. The first is refused. The second is admitted. That comparison is equality of strings. It is not a theorem about the files inside an archive.

---

## 5. RN-011..RN-022 integration (2026-12-25)

Twelve research nuggets (RN-011..RN-022) were integrated in this
pass. Their evidence lives in the Rust crate `src/omega_engine_v0`
(finite constructions checked exhaustively by unit tests) and in
`src/omega_engine_v0_runtime` (template audit). No Lean was added;
the Lean owner named at the head of this paper is unchanged. Each
row of the claim ledger names the backing test. Statuses below are
the earned classes, not the nuggets' original labels.

- **RN-011 — obstruction is not repair (finite form, CHECKED).**
  On the carrier Bool x Bool with a constant report and the
  second-bit demand, the pair (0, 1) is an obstruction certificate.
  The minimal repairs separating that pair are exactly four
  2-class partitions; two of them are incomparable and disagree on
  the uncertified pair (0, 2). Detection is sound — every minimal
  repair separates the certified pair — and does not determine a
  repair. No estate owner stating this separation was located
  (search scope: `DdcOp`, `repair_vs_erasure`, obstruction/repair
  certificate phrases, 2026-12-25); this finite witness is the
  proof of record for the finite form. It does not establish the
  separation for arbitrary carriers or repair notions.
- **RN-012 — reduced is not adequate (finite form, CHECKED).**
  The first-bit representation of Bool x Bool is internally
  reduced: its only strictly coarser partition is the constant
  one, which fails the internal (first-bit) demand. It is
  externally inadequate for the second-bit demand. Internal
  reducedness is a property relative to an internal demand only.
- **RN-013 — Forget, Refine, Lift are separate operations
  (IMPLEMENTED).** `domain::witness` provides three operations
  with different signatures: `forget` merges classes on a fixed
  carrier, `refine_by_retained` splits classes by a key that is a
  function of the retained class only, and `lift` grows the
  carrier. The control enumerates every refinement key on the
  retained carrier of the Bool x Bool instance: no refinement
  re-separates a pair a forget merged. Refining an equivalence on
  an available carrier is not reconstructing destroyed
  information, in exactly this finite sense.
- **RN-014 — result exposure (IMPLEMENTED).**
  `VerificationResult` already carried verified content (claim,
  verdict, status) and provenance (a private provenance marker
  plus checker identity). It carried no dependencies field, no
  unresolved-obligations field, and its failures were a single
  detail string. `ResultExposure` (in `domain::verification`)
  closes that gap: an exposure is built from a result plus
  explicit dependency and unresolved-obligation lists, derives
  provenance from the result's own marker, always carries the
  result's own failure as a localized failure, and renders all
  five sections even when a list is empty (`(none recorded)`).
- **RN-015 — no concealed obligations (IMPLEMENTED).** The
  terminal gate (`domain::gate`) takes an `open_obligation`
  input. Precedence is: effective obstruction, then unresolved
  obligation, then budget exhaustion, then stall, then verdict.
  A host PASS with an open obligation terminates
  `ObligationOpen` with disposition Reject; the decision table
  is exhaustive over the 64-combination input domain. The
  Python gate copies named in the gate module header do not
  have this input; reconciliation there is owed when the shell
  thins, as with the rest of that gate.
- **RN-016 — composition must keep shared bindings (CHECKED).**
  On relations R(x, y) = {(0,0), (0,1)} and S(y, z) = {(0,0),
  (1,0)}, the natural join has two bindings over the shared
  variable y; endpoint composition collapses both to the single
  pair (0, 0). A third relation U(z, y) = {(0,1)} forces y = 1 in
  the full join, while the composed record alone is still
  consistent with the y = 0 binding. Endpoint composition erased
  exactly the binding the repeated occurrence needed.
- **RN-017 — W composes by natural join (DEFINITION, with
  finite-checked laws).** In `domain::witness`, `W` of a
  composite is *defined* as the natural join of the component
  witness relations over their shared support variables. As a
  definition it is not a theorem and is not recorded as
  established mathematics. What is checked: the natural join is
  commutative on all relations over a 2-element carrier with a
  2-variable scheme (256 pairs) and associative on all triples
  over the schemes (x,y), (y,z), (x,z) (4096 triples), and it
  differs from endpoint composition on the RN-016 instance.
- **RN-018 — global incompatibility on a tree (CHECKED).** The
  four-vertex star (centre plus three leaves) with leaf supports
  {0,1}, {1,2}, {2,0} over centre states {0,1,2} is pairwise
  compatible, has cycle rank 0 and no simple cycle, and has no
  global state. This refutes the claim that pairwise
  compatibility plus the absence of cycle obstructions implies
  global compatibility: a test that inspects only closed walks
  or the cycle space finds nothing here. Positive controls: the
  same checker finds the global state after changing the third
  support to {1,2}, and finds rank 1 and one simple cycle on a
  triangle. The witness text is preserved in
  `experiments/research_nuggets.md` until that file's final
  deletion pass.
- **RN-019 — witness memory growth (QUALIFIED).** For the
  family of k independent binary comparison variables, the
  joint witness relation has exactly 2^k rows, checked by
  enumeration for k = 1..=6, and a code dropping one bit has
  2^(k-1) classes and admits no decoder for the joint
  comparison. The general step is the counting argument (the
  joint relation over k independent binary variables has
  exactly 2^k rows for every k, by construction); it is
  recorded as a qualified claim, not a kernel result. The
  correspondence with CSP consistency hierarchies is an open
  investigation. Novelty is unresolved and unclaimed.
- **RN-020 — template audit (IMPLEMENTED).** Two homes, one
  rule: `TemplateAudit` in `domain::template` refuses any
  record missing one of the six fields (operation, input,
  output, preserved distinctions, erased distinctions,
  verification demand); and every runtime seat template in
  `src/omega_engine_v0_runtime/templates/` has a complete
  six-field section in that directory's `TEMPLATE_AUDIT.md`,
  enforced by the runtime test `template_audit.rs`, which also
  refuses audit sections naming templates that do not exist.
- **RN-021 / RN-022 — evaluation ledger (IMPLEMENTED).**
  `domain::evaluation` provides `EvaluationRecord` with
  validity and novelty as independent fields (all four
  quadrants representable; neither axis is derived from the
  other) and a four-class provenance field (imported,
  represented, independently reconstructed, independently
  verified). The verified class is assignable only with a
  checker-run reference; a checker-run reference on any other
  class is refused as decoration. The first rows of the
  ledger kept in this folder are in
  [`evaluation_ledger.md`](evaluation_ledger.md): the twelve
  nuggets of this section, classified by the evidence this
  pass actually produced.

