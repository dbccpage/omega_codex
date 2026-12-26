---
series: Simplex Normal Forms Archive
date: 2026-11-15
authority_effect: None
certified_implies_authorized: false
---

# Studio, the NF-IR stack, and recorded evidence

## Abstract

Simplex-NF Studio is a FastAPI application with four workbenches. The repository records, separately, a historical NF-IR merge, a scoped correctness statement, a distribution check, and a deployment diary for `smplxnf.anomalon.com`. This paper assembles those records and stops where they stop.

## 1. The selected product

`docs/MVP_SELECTION.md` chooses Option E, Simplex-NF Studio, as the minimum viable product. The flagship is an interactive relational normalizer. Three further workbenches are the streaming BQNF simulator, the NF-IR compiler explorer, and the AI loss-ledger gateway. The same file says its latency and availability sentences are design targets where they exceed `docs/PROJECT_STATUS.md` and `docs/CORRECTNESS_SCOPE.md`. A reconciliation note dated 2026-11-02 records that HTTPS and API smoke checks had passed and that full live browser acceptance was still incomplete.

`web/app.py` implements the surface that the later status notes describe:

| Route | Role |
| --- | --- |
| `GET /healthz` | Health. The status note says the body version `0.1.0` does not identify a Git commit. |
| `GET /` and `GET /studio/` | HTML studio. |
| `GET /api/presets` | Preset catalog. |
| `POST /api/relational/normalize` | Relational synthesis workbench. |
| `POST /api/bqnf/simulate` | Streaming repair simulator. Scope in `CORRECTNESS_SCOPE.md`. |
| `POST /api/compiler/lower` | Lowering explorer. Not an arbitrary operadic DAG. |
| `POST /api/ai/lossledger` | Whitespace-token loss ledger. Not a model tokenizer. |

`web/requirements.txt` is the web extra. `web/test_api_smoke.py` is the local smoke module. Templates are `web/templates/front.html`, `index.html`, and `overview.html`.

## 2. Packaging

`docs/DISTRIBUTION.md` keeps `normal_forms/` as the source owner of YAML, SQL, and JSON. A wheel remaps those files to `normal_forms/resources/`. `normal_forms/contract_paths.py` resolves the installed tree first and the checkout during source development. The isolated smoke command is `scripts/installed_smoke.py`. The document says that smoke validates all 112 contracts, loads JSON fixtures, installs the SQL schema, serves the HTML, JS, and CSS, and exercises the four API workbenches. CI in `.github/workflows/ci.yml` runs the suite on Linux and Windows for Python 3.10 and 3.14, plus an isolated distribution job. The workflow does not deploy. A green build is not live availability and is not general mathematical correctness.

`normal_forms/README.md` assigns AuthorityEffect None to the Python tools. Exact predicates are in `normal_forms.domain`. Adapters are the rest.

## 3. Deployment diary

`docs/DEPLOYMENT.md` and `docs/PROJECT_STATUS.md` record the Render service `smplxnf-live` in Oregon on the Free plan, started with `uvicorn web.app:app`, health check `/healthz`, custom domain `smplxnf.anomalon.com`. The initial successful deploy they name is commit `f9c289cc33f91c2b653f65e6267fde0073c3cd6f` (PR #21), Python 3.14. The blueprint does not pin Python. The health identifier `smplxnf-studio` is not a commit SHA.

The diary is specific about failures that were later corrected: a DNS miss, a 404 on a Render target, a period in which the custom domain served a different application (`smplcache-live`), and then 15 HTTPS checks with certificate validation on both the Render origin and the custom domain, dated 2026-11-02. Compute is described as free, with a disclosed $0.25 per month custom-domain charge that the user approved. The note says billing was not audited.

Browser evidence is layered. Local checks found a lossy-decomposition parser bug: `(A, B), (B, C)` was flattened into one component. PR #21 preserved the two components. `node tests/test_frontend.cjs` is the test named for that handler. On the live domain, the status note says the default relational page displayed a lossless join and that the lossy preset's witness was not inspected before computer control stopped. Full live browser acceptance was incomplete at that writing.

`docs/DEPLOYMENT.md` adds a 3 November 2026 follow-up. An isolated headless pass completed functional checks and found responsive layout defects. The write-up is `docs/verification/2026-11-03-live-browser.md`, with layout fixes in `docs/verification/2026-11-03-layout-fixes.md`. The `docs/verification/` tree also holds JSON HTTP receipts from 2 November and PNG captures at 320, 390, 768, and 1280 pixels for the AI, BQNF, compiler, quickstart, and relational views, in several generations (`headless-browser`, `headless-browser-confirmed`, `headless-browser-final`, `layout-local`, `layout-local-final`). Those images are evidence of a layout pass. They are not figures for the physics contracts.

## 4. Historical plans against current scope

`docs/plans/plan_of_plans.md` records PR #5 through PR #15 and a 44-test run at `dffdb87`. The streaming plans in that list (3-hop and 4-hop pipelines, dyadic buckets, late CDC, the research forum, the AI decorators) are the ancestry of the simulator. `CORRECTNESS_SCOPE.md` is the document that says which of those ideas have a regression test and which bounds the test does not cross. In particular, region deltas are not an extremum certificate, quantile bounds are float bounds compared exactly, and SQLite lowering is not a proof of compiler correctness.

`docs/PROJECT_STATUS.md` also records a premerge figure of 232 tests on Python 3.12 and 3.14, and names hosted CI runs `41529136846` and `41537312875`. Those numbers belong to that note's date. They are not recomputed in this paper.

## Sources

`docs/MVP_SELECTION.md`. `docs/PROJECT_STATUS.md`. `docs/CORRECTNESS_SCOPE.md`. `docs/DEPLOYMENT.md`. `docs/DISTRIBUTION.md`. `docs/plans/plan_of_plans.md`. `docs/verification/`. `web/app.py`. `web/requirements.txt`. `web/test_api_smoke.py`. `normal_forms/README.md`. `normal_forms/contract_paths.py`.

---

# Docs and verification records entered

Intake slice `09-docs` pins prose already written under `docs/`. Local `docs/` is the checkout of https://github.com/dbccpage/simplex-normal-forms/tree/main/docs. Anchors use https://github.com/dbccpage/simplex-normal-forms.git and the SHA-256 of each cited file. These rows are recorded statements. They were not replayed. They are not proof dependencies. The frozen 249-case comparison already in the archive is not restated and is not a node here.

AuthorityEffect: None. certified_implies_authorized: false.

Wiki diagrams are not receipts; PROJECT_STATUS says so.

| Node | What it pins | Primary path |
| --- | --- | --- |
| src.docs.catalog_counts | 112-contract declared counts on 2026-11-02: 24 active, 87 draft, 1 deprecated; 35 executable, 75 absent, 2 missing; 48 established, 42 proposed, 11 experimental, 9 admitted, 2 missing. Counts are declarations. | docs/PROJECT_STATUS.md |
| src.docs.wiki_diagrams_not_receipts | Wiki diagrams and Certified Output are not execution receipts. Certification does not confer authority. | docs/PROJECT_STATUS.md |
| src.docs.correctness_scope | Sales-stream and SQLite lowering bounds. Region deltas are not an extremum certificate. Passing lowering tests are not a general compiler correctness proof. | docs/CORRECTNESS_SCOPE.md |
| src.docs.deploy_https_2026_11_02 | Public-live receipt 2026-11-02T22:54:43.678713+00:00, 15 of 15 HTTP 200 on https://smplxnf.anomalon.com. Does not establish browser acceptance, an SLA, or a commit id from health version 0.1.0. Deployed commit f9c289cc33f91c2b653f65e6267fde0073c3cd6f is named separately. | docs/verification/2026-11-02-public-live-http.json |
| src.docs.historical_domain_mismatch | 2026-11-02T22:25:34.3109598Z health was smplcache-live, app_commit 810fc7cf0d99, passed false. Kept as history. | docs/verification/2026-11-02-domain-service-mismatch.json |
| src.docs.ci_hosted_checks | Recorded hosted runs 41529136846 and 41537312875, plus 232 premerge tests. Not rerun. | docs/PROJECT_STATUS.md |
| src.docs.plans_are_plans | Five plan files. Plans 1–4 say implemented and merged on 2026-11-02. plan_of_plans records Ran 44 tests in 31.448s — OK at dffdb87. Not theorems. | docs/plans/plan_of_plans.md |
| src.docs.research_forum_scope | 01 calls itself an executive whitepaper. 05, October 2026, says deliberations are not formal mathematical proofs. AuthorityEffect None. | docs/research_forum/README.md |
| src.docs.browser_verification_records | Live headless report on 2026-11-03 passed 14 of 19 and failed five 390px layouts; clipping check passed false. Local final passed 29 of 29 on loopback and does not replace the live failures. | docs/verification/2026-11-03-live-browser.md |
| src.docs.distribution_bounds | Smoke check validates 112 contracts. The workflow does not deploy. A green build is not live availability or general mathematical correctness. | docs/DISTRIBUTION.md |
| src.docs.mvp_design_targets | Option E selected. The 2026-11-02 reconciliation calls latency and availability sentences design targets, not measured guarantees. | docs/MVP_SELECTION.md |

PNG files were not opened. Counts by directory: `2026-11-03-headless-browser` 14, `2026-11-03-headless-browser-confirmed` 15, `2026-11-03-headless-browser-final` 19, `2026-11-03-layout-local` 29, `2026-11-03-layout-local-final` 29. Total 106. They are layout captures for those passes, not figures for the physics contracts.

# Studio, overnight, and wiki-guide records entered

Intake text for `atlas/archive/07-studio-ir-and-recorded-evidence.md`. It was not inserted into that paper. AuthorityEffect: None. certified_implies_authorized: false. These records are prose. They are not proof dependencies.

`web/app.py` now distinguishes the single-pane front page from the studio. GET `/` returns `web/templates/front.html`. GET `/studio` redirects to `/studio/` with status 308. GET `/studio/` returns `web/templates/index.html`. Both HTML responses set `Cache-Control: no-cache`. The mounted API routes remain GET `/healthz`, GET `/api/presets`, POST `/api/relational/normalize`, POST `/api/bqnf/simulate`, POST `/api/compiler/lower`, and POST `/api/ai/lossledger`, plus static files at `/static`. Health identifies service `smplxnf-studio` at version `0.1.0`. The studio template is five tabs. Streaming Delta Repair, Constraint Trigger Compiler, and Context Token Budget Audit carry a visible Experimental label. `web/templates/overview.html` is byte-identical to `front.html` and is not returned by a route.

`web/test_api_smoke.py` names ten tests: `test_healthz`, `test_frontend_serving`, `test_relational_presets`, `test_bqnf_simulation`, `test_compiler_lowering`, `test_ai_lossledger`, `test_ddl_topological_order_and_sqlite_fk_execution`, `test_ddl_live_postgresql_validation`, `test_ddl_live_sqlserver_validation`, and `test_live_mongodb_validation`. The module main path calls only the first seven. The three live database tests skip without a client, and they fail closed when `REQUIRE_LIVE_DB_TESTS` is `1` and the client or server is missing. This pass did not re-run them. The row stays prose because a tested Python status in the derivation DAG is reserved for tests named in `code/python/test_replay_bqnf.py` with a passing receipt.

`overnight/LOG.md` is a later diary than the 2026-11-02 status note. It names GitHub Actions run `42168133446`, with `240 passed, 0 skipped` on `ubuntu-latest` for Python 3.10 and 3.14, and `33/33` browser checks. It also names baseline images `overnight/baseline/front_1280x800.png` and `overnight/baseline/front_390x844.png`, after images `overnight/after_front_1280x800.png`, `overnight/after_front_390x844.png`, `overnight/after_studio_1280x800.png`, and `overnight/after_studio_390x844.png`, plus the console, timing, and suite text files. Those checks were not replayed. The PNG files were not opened. The timing file the log calls `824 ms` records `wallClockFirstResultMs` 1538, `loadEventEndMs` 347, and `domInteractiveMs` 345. The baseline suite file records 1 failed and 231 passed. The Not done section says none of the listed unit, 600-seed, frontend, browser, and live database checks remains, and that run `42168133446` passed. That sentence is the log's claim. It does not replace the 2026-11-02 statement, in this paper and in `wiki/Project-Status.md`, that full live browser acceptance was incomplete. This intake does not choose between the two sentences.

`wiki/Home.md` says there are 112 canonical contracts and that diagrams and Certified Output labels are not execution receipts. Its directory lists 112 ids. Its regime table uses three ids that have no contract file: `nf.physics.schlafli_regge`, `nf.physics.wdw`, and `nf.physics.page_wootters`. The contract files and the directory are `nf.physics.schlafli_nf`, `nf.physics.wdwnf`, and `nf.physics.pwnf`. The same directory labels every row Extended Form, including the eleven classical contracts whose `qualifies_as_true_normal_form` flag is true. `nf.change.bqnf` and `nf.change.bqnf_fermion_sign` are stored under `normal_forms/bqnf/`, not as `normal_forms/nf.<id>.yaml`. Home, the app docstring, the studio template, and both status guides say certification does not authorize an environment.

`wiki/Project-Status.md` and `docs/PROJECT_STATUS.md` agree on 24 active, 87 draft, and 1 deprecated, and on 35 executable, 75 absent, and 2 missing. They also agree on the printed theory-status line and on the index side count of 25 active and 87 draft plus a deprecated ACNF entry. Agreement of those sentences is not a recount of the YAML and is not a receipt for every executable label.

## Cross-note for atlas/archive/08-parity-across-implementations.md

This intake does not restate or replay `evidence.frozen_python_rust_v1` or `bqnf.simulator_replay`. The overnight log's GitHub Actions counts, the smoke-test names, and the wiki status totals are separate prose records. They are not the frozen 249-case Python-to-Rust comparison, and they are not the simulator replay. The Home regime-table aliases and the Extended Form column are wording mismatches with the contract files. They are not an implementation parity result.
