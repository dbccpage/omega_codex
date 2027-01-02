---
series: Simplex Normal Forms Archive
date: 2026-11-16
authority_effect: None
certified_implies_authorized: false
sources:
  - wiki/Home.md
  - wiki/Theory-and-Cochain-Substrate.md
  - wiki/Observer-Relative-Ontology.md
  - wiki/Concrete-Examples.md
  - wiki/Relational-Geometrodynamics-and-Physics-Substrate.md
  - wiki/Project-Status.md
  - wiki/_Sidebar.md
  - wiki/_Footer.md
---

# Wiki essays, merged

## Abstract

This note merges the eight files in `wiki/` into one reading. Those files are the home index, the theory essay, the observer essay, the worked examples, the geometrodynamics essay, the 2026-11-02 status note, the sidebar, and the footer. The 112 per-form treatises are not in that folder. Home and the sidebar point at them under `normal_forms/nf.<domain>.<form>.md`, with the matching diagram `normal_forms/nf.<domain>.<form>.svg`. This note records what those eight pages declare. It does not add a theorem, and it does not re-run the engines the physics essay names.

Every page carries `AuthorityEffect: None` and `certified_implies_authorized: false`. The footer repeats that pair next to the count of 112 contracts and the name `CODA_MUR`. Diagrams and tables labeled “Certified Output” are descriptions of intended contract behavior. `wiki/Home.md` and `wiki/Project-Status.md` both say they are not execution receipts.

## 1. What the wiki is

`wiki/Home.md` calls the corpus a boundary-certified catalog of 112 contracts. It sorts them into five regimes and then, in the same page and in `wiki/_Sidebar.md`, into twenty `identity.family` groups. The family partition is not the regime partition. Short names collide: both `nf.physics.lorentzian_cdt` and `nf.relativistic.lightcone` are abbreviated `LCNF`, and both `nf.change.bqnf_fermion_sign` and `nf.physics.bqnf_fsign` are abbreviated `BQNF-FSIGN`. The id is the key.

Home’s nomenclature sentence says legacy references to `CODA_MUR` have been retired, and the next clause says representation transport is governed by `CODA_MUR` at `nf.coda.mur_transport`, with loss-ledger trigger `coda_mur.unmapped_field_drop`. The page does not name a distinct retired token.

Home’s guide list is the other four essays:

1. Theory and cochain substrate: four pillars, Heath, Fagin, Rissanen, the quotient `Q^1 = C^1 / im(d^0)`, and `CODA_MUR`.
2. Observer-relative ontology: table, relation, relvar, and boundary-relvar, plus the freshness poset.
3. Concrete examples: Python modules and the four Simplex-NF Studio endpoints.
4. Relational geometrodynamics: Regge calculus through supersymmetric CDT.

Home calls the ontology a “triad.” The ontology page itself lists four concepts. That is a wording slip on the home page.

## 2. Five regimes

Home’s regime table asks five questions.

| Regime | Question the home page asks | Ids it names |
| --- | --- | --- |
| Data at rest | Does the stored schema eliminate redundancy and reconstruct without loss? | The fourteen `nf.classical.*` contracts, from `0nf` through `6nf`, including `bcnf`, `dknf`, `eknf`, `etnf`, `nf2`, `rfnf`, and `sknf`. |
| Data in motion | Does an insert, update, or delete admit an exact local coboundary repair? | `nf.change.bqnf`, `nf.coda.gbqnf`, `nf.change.bqnf_fermion_sign`, `nf.change.rational_quotient`, `nf.change.sign_switching`, `nf.evidence.cdc`. |
| Data in representation | Do updates commute with a representation map up to declared loss? | `nf.coda.mur_transport`, `nf.representation.gnf`, `nf.compilation.cpnf`, `nf.representation.tbnf`, `nf.representation.dbcnf`, `nf.fsp.bssnf`, `nf.fsp.micnf`. |
| Data under observation | Is a claim fresh, provenance-chained, and distinguishable for observer `O_i`? | `nf.epistemic.authority`, `nf.epistemic.freshness`, `nf.epistemic.observer`, `nf.coda.eqnf`, `nf.epistemic.odnf`, `nf.epistemic.nar_nf`, `nf.ddc.terminal_partition`. |
| Cochain, topology, and physics | Does the discrete complex satisfy a nilpotent boundary, a Hodge split, a zero rational gap, and Bianchi or Regge closure? | `nf.coda.tsnf`, `nf.cochain.dhnf`, `nf.ddc.hodge_canonical`, `nf.runtime.zfnf`, `nf.ddc.dual_witness`, and the physics ids below. |

The physics links in that last row do not match the files. Home writes `nf.physics.schlafli_regge`, `nf.physics.wdw`, and `nf.physics.page_wootters`. The sidebar and the contract files use `nf.physics.schlafli_nf`, `nf.physics.wdwnf`, and `nf.physics.pwnf`. The rest of this note uses the file names.

Home’s directory table marks every row, including `1nf` through `6nf` and `bcnf`, as “Extended Form.” That column is the home page’s label. It is not a fresh reading of `qualifies_as_true_normal_form` in the YAML.

## 3. Four pillars, boundary quotient, and representation transport

`wiki/Theory-and-Cochain-Substrate.md` says a structural specification is a true normal form when four pillars hold. The pillars are taken from `normal_forms/_golden_nfs/standard.yaml` and `normal_forms/_golden_nfs/normal_form_definitions.yaml`.

1. Anomaly exclusion. The page’s examples are repeating groups (`1NF`), partial-key dependence (`2NF`), transitive dependence (`3NF`), a determinant that is not a superkey (`BCNF`), independent multivalued Cartesian bloat (`4NF`), and a join dependency that is not implied by the keys (`5NF`).
2. Lossless reconstruction. Heath (1971): a binary split `R = (XY, XZ)` is lossless under functional dependencies when `X → Y` or `X → Z`. Fagin (1977): the same split is lossless under multivalued dependencies when `X ↠ Y | Z`. Rissanen (1977): an n-ary decomposition is lossless when the join dependency holds. For discrete 1-cochains the page writes `c = d0 p + h + d1* q` over the rationals, naming `nf.cochain.dhnf` and `nf.ddc.hodge_canonical`.
3. Dependency preservation. Bernstein synthesis is the page’s example of a decomposition whose projected dependencies recover the original closure. `BCNF` is the example where a cross-component join may be required.
4. Syntactic decidability from the declared heading and constraint set, not from one accidental table body. Where the constraint family is not decidable, the page names `nf.classical.dknf` and `nf.logic.qanf` and says a bounded evaluator should emit `BudgetUnknown` or `Unsupported` rather than guess.

The same page then separates three regimes of data.

**At rest.** Classical forms, as above.

**In motion.** Over an admitted query boundary `∂Q`, a write induces a defect `ω` in `C^1`. Boundary-quotient normal form, `nf.change.bqnf`, classifies the class of `ω` in `Q^1 = C^1 / im(d^0)`:

| Defect | Route the page names |
| --- | --- |
| `ω = 0` | `Preserve`. An unrelated column outside `∂Q` leaves the view unchanged. |
| `ω = d^0 α`, so the class is zero | `Repair`. A local potential updates the view without a base-table scan. The page says this step is `O(1)`. |
| The class is nonzero and `d^1 ω = 0` | `Recompute` or `Invalidate`. The examples are a destructive `MIN` or `MAX` deletion without a priority-queue cochain, and a quantile drift past tolerance `ε`. |
| `d^1 ω ≠ 0`, or the CDC before-image or after-image is missing | `Invalidate` or `ClosureFailure`. The page says the route fails closed. |

**In representation.** `nf.coda.mur_transport` asks the square `D_target ∘ F = F-bar ∘ D_source ⊕ Loss(F)` to commute. Three clauses follow. A descent witness `χ_F` compares transporting then mutating with mutating then transporting. A sealed loss ledger, `nf.evidence.loss_ledger` and `nf.ddc.loss_ledger`, must record every unmapped attribute or coarsened precision under `coda_mur.unmapped_field_drop`; a drop without that entry routes to `LossLedgerMissing` and then `Refuse`. A transport certificate does not bypass the target verifier; the page names that failure `AuthorityLaundering` and routes it to `Refuse`.

The page’s own quadrant says this supports classification of schemas, CDC coboundary repair, and loss-ledger transport in this model. It does not say an external engine preserves a constraint unless that engine’s verifier runs. The next test it asks for is an end-to-end property test that composes a `3NF` decomposition, `BQNF` maintenance, and a `CODA_MUR` projection.

## 4. Observer-relative ontology

`wiki/Observer-Relative-Ontology.md` separates four objects that data systems often collapse.

| Object | What the page says it is | Mutability | Contracts it names |
| --- | --- | --- | --- |
| Table | A physical bag or sequence of byte rows. Duplicates, NULL markers, and order may be present. | Mutable storage | `nf.classical.0nf`, `nf.operational.schema-totality` |
| Relation | An immutable set of tuples over a typed heading. | Immutable value | `nf.classical.1nf` through `nf.classical.6nf` |
| Relvar | A named variable whose legal states are relations obeying a declared schema `Σ`. | Mutable holder of relation values | `nf.bridge.wir_relvar`, `nf.epistemic.state` |
| Boundary-relvar | An observer-scoped projection `(∂Q, O_i, SLA, Scope)` with a delta repair law and explicit refusal routes. | Stateful boundary contract | `nf.change.bqnf`, `nf.epistemic.observer`, `nf.epistemic.freshness` |

Freshness is observer-relative. The page says a read timestamp is metadata, not authority. An observer is a triple `(id, τ_max, S_auth)`: a lag budget and an authorized scope set. `O_1 ≤ O_2` when `O_1` is the more stringent observer, meaning a smaller or equal lag budget and a subset of scopes. If `O_1` admits a packet as `AuthorizedFresh`, every less stringent observer on the same chain also admits it. The implementation named on the page is `normal_forms/observer_freshness_example.py`. Missing `packet_scope` routes to `Refuse`. A missing or negative `replica_lag_seconds` routes to `ConservativeInvalidate`.

Three further forms sit on that wall:

- `nf.coda.eqnf` requires an observation map to respect a declared epistemic kernel. A leak of sub-quotient coordinates routes to `KernelViolationRefusal`.
- `nf.epistemic.odnf` separates zero pseudometric distance for one observer from ontological identity, so a coarser observer does not collapse a distinction a finer observer still carries.
- `nf.epistemic.authority` and `nf.ddc.terminal_partition` are the page’s statement of the governance wall: `AuthorityEffect: None` and `certified_implies_authorized: false` on every contract evaluation.

The page does not grant access-control privileges. The next test it asks for joins `nf.relativistic.time_sync` with `nf.epistemic.freshness` under multi-region clock skew.

## 5. Family roster

`wiki/_Sidebar.md` and the directory in `wiki/Home.md` list the same 112 ids. Counts below are the sidebar headings. Home adds a full name and a status word to each row; those status words are declarations on the home page. `wiki/Project-Status.md` then gives the catalog-wide totals in section 7. Qualification on every home-page row is the phrase “Extended Form.”

**shape (17).** `nf.classical.0nf` (`0NF`), `1nf`, `2nf`, `3nf`, `4nf`, `5nf`, `6nf`, `bcnf`, `dknf`, `eknf`, `etnf`, `nf2`, `rfnf`, `sknf`; `nf.cochain.dhnf` (`DHNF`); `nf.ddc.hodge_canonical` (`HCNF`); `nf.mssn.mssnf` (`MSSNF`).

**change (6).** `nf.change.bqnf` (`BQNF`), `nf.change.bqnf_fermion_sign` (`BQNF-FSIGN`), `nf.change.rational_quotient`, `nf.change.sign_switching`, `nf.coda.gbqnf` (`GBQNF`), `nf.mssn.bqnf` (`MSSN-BQNF`).

**coda (2).** `nf.coda.mur_transport` (`coda_mur`), `nf.pfp.pfnf` (`PFNF`).

**representation (5).** `nf.fsp.bssnf` (`BSS-NF`), `nf.fsp.micnf` (`MIC-NF`), `nf.physics.bqnf_fsign` (`BQNF-FSIGN`), `nf.representation.dbcnf` (`DBCNF`), `nf.representation.tbnf` (`TBNF`).

**transport (3).** `nf.ddc.lift_ledger` (`LNLF`), `nf.ddc.loss_ledger` (`LLNF`), `nf.representation.gnf` (`GNF`).

**compilation (1).** `nf.compilation.cpnf` (`CpNF`).

**epistemic (15).** `nf.coda.eqnf` (`EQNF`); `nf.epistemic.authority` (`ANF`), `cnf`, `efnf`, `enf`, `freshness` (`FNF`), `location` (`LNF`), `nar_nf` (`NAR-NF`), `observer` (`ObsNF`), `odnf` (`ODNF`), `onf` (`ONF`), `pvnf` (`PvNF`), `replica` (`RNF`), `snnf` (`SnNF`), `state` (`StNF`).

**authority (1).** `nf.ddc.terminal_partition` (`TPNF`).

**evidence (8).** `nf.ddc.dual_witness` (`DWNF`), `nf.ddc.refusal_receipt` (`RRNF`), `nf.evidence.cdc` (`CDCEF`), `nf.evidence.certificate` (`CertF`), `nf.evidence.ddanf` (`DDANF`), `nf.evidence.loss_ledger` (`LLF`), `nf.evidence.provenance` (`ProvF`), `nf.operational.schema-totality` (`SQL-TOTAL`).

**derivation (12).** `nf.derivation.aonf`, `apnf`, `ignf`, `irnf`, `lsnf`, `obnf`, `pdnf`, `rpnf`, `scnf`, `sernf`; `nf.ontology.ainf` (`AINF`); `nf.wdp.wdnf` (`WDNF`).

**topology (2).** `nf.coda.tsnf` (`TSNF`), `nf.ddc.context_boundary` (`CBNF`).

**physics (20).** `nf.physics.bianchi_regge` (`RBNF`), `bqnf_regge` (`BQNF-REGGE`), `cdt_fermion_sign` (`CDT-FSIGN-NF`), `cdt_kd_doubling` (`CDT-KD-DOUBLING-NF`), `cdt_matter_coupling` (`CDT-MATTER-NF`), `cdt_overlap_fermions` (`CDT-OVERLAP-NF`), `cdt_spectral_dimension` (`CDT-SPEC-NF`), `cdt_susy_witten` (`CDT-SUSY-WITTEN-NF`), `cdt_topological_charge` (`CDT-TOPO-CHARGE-NF`), `cdt_wick_mc` (`CDT-WMC-NF`), `cdt_zolotarev_overlap` (`CDT-ZOLOTAREV-NF`), `dfnf` (`DFNF`), `l1_constraint_closure` (`L1CCNF`), `lorentzian_cdt` (`LCNF`), `pachner_lp_scaling` (`L1PSNF`), `pwnf` (`PWNF`), `rcnf` (`RCNF`), `rpcnf` (`RPCNF`), `schlafli_nf` (`SIDNF`), `wdwnf` (`WDWNF`).

**relativistic (2).** `nf.relativistic.lightcone` (`LCNF`), `nf.relativistic.time_sync` (`CSNF`).

**motion (3).** `nf.motion.flow_control` (`FCNF`), `horizon_emission` (`HENF`), `locality_lrb` (`LRBNF`).

**runtime (3).** `nf.ddc.trace_merkle` (`TMNF`), `nf.runtime.mtnf` (`MTNF`), `nf.runtime.zfnf` (`ZFNF`).

**experimental (8).** `nf.ai.ascnf` (`ASCNF`), `nf.cohomology.acnf` (`ACNF`, the one home-page row marked `deprecated`), `nf.experimental.7nf`, `bell_contextuality` (`BellCNF`), `gauge` (`XGauge`), `qm_classical` (`QCNF`), `quantum_observer_ontology` (`QONF`), `nf.logic.qanf` (`QANF`).

**bridge (1).** `nf.bridge.wir_relvar`.

**query (1).** `nf.query.spja` (`SPJA`).

**recursion (1).** `nf.recursion.asrf` (`ASRF`).

**security (1).** `nf.security.efnf` (`EFNF`). Home’s full name for this row is “Epistemic-Fibration Normal Form.” The security heading on the same page says “Endogenous Fidelity & Security Boundary.” `nf.epistemic.efnf` is a different id, “Endogenous Fidelity Normal Form,” in the epistemic family.

The twenty family counts sum to 112.

## 6. Worked examples and the studio

`wiki/Concrete-Examples.md` is a runbook plus seven worked sketches. The commands it prints are:

```bash
pip install -e ".[web,dev]"
python -m normal_forms.catalog
python -m normal_forms.paid_revenue_example
python -m normal_forms.unverified_certificate_example
python -m normal_forms.observer_freshness_example
python -m normal_forms.reconciliation_example
python -m normal_forms.multi_hop_composition
python -m normal_forms.ai
uvicorn web.app:app --host 0.0.0.0 --port 8000
```

The first command validates the 112 YAML contracts against `standard.yaml`. The last launches Simplex-NF Studio. The page also names `IMPORT_GUIDE.md`, `docs/MVP_SELECTION.md`, `docs/CORRECTNESS_SCOPE.md`, and `docs/DISTRIBUTION.md` as the backing notes for the four HTTP studios. This merged note does not check that those four paths still resolve.

**Classical flattening and a 5NF witness.** `NormalFormsEvaluator.normalize_0nf_to_1nf` splits a CSV repeating group, so `(1, "Alice", "Math,Physics")` becomes two rows. `evaluate_5nf_project_join_integrity` takes a three-attribute consulting table. The page calls the check “Shell2 EXCEPT Fill2.” Adding `("Alice", "Acme", "Gadget")` is the row that closes the 3-way cycle in the fixture.

**3NF holds and BCNF fails.** The address schema is `Address(street, city, zip)` with `(street, city) → zip` and `zip → city`. Candidate keys are `(street, city)` and `(street, zip)`. Every attribute is prime, so the page says the schema passes `3NF` and fails `BCNF`, because `zip` determines `city` and `zip` is not a superkey. The split into `(zip, city)` and `(street, zip)` is the page’s lossless `BCNF` decomposition by Heath, and the page says that split need not keep every original functional dependency inside one table. The predicate it names is `street_journal_title_passes_third_and_fails_boyce_codd`.

**Six BQNF cases** on `Orders(order_id, customer_id, status, amount, updated_at)` and the view `SUM(amount)` of paid orders grouped by `customer_id`:

| Case | Event | Route |
| --- | --- | --- |
| Pending to paid, amount 100 to 120 | Exact coboundary | `Repair`, delta revenue `+120` for customer 7 |
| Paid amount 100 to 120 | Exact coboundary | `Repair`, delta `+20` |
| Paid to pending, amount 100 | Exact coboundary | `Repair`, delta `-100` |
| Timestamp only | Zero defect | `Preserve` |
| Before-image or after-image missing `status` and `amount` | Missing evidence | `Invalidate` |
| `MAX(amount)` without an extremum cochain | Limit of the substrate | `Unsupported` |

**Four hops** in `normal_forms/multi_hop_composition.py`. Hop 1 decomposes `Sales(sale_id, customer_id, customer_zip, region, amount, audit_nonce)` by Bernstein `3NF` synthesis and a Tsou-Fischer `BCNF` tree, and checks a lossless join. Hop 2 streams CDC through `bqnf_extrema.py`, `bqnf_repair.py`, and `sales_cochain.py`, with composite group keys, an `O(log K)` extremum cochain or a bounded recompute when that cochain is off, and an `ε` quantile cochain. With `dynamic_buckets=True`, overloaded buckets split down to `min_bucket_width` and under-filled dyadic siblings merge. `verify_quantile_cochain_invariants` checks mass, disjoint order, and point-to-bucket membership. Hop 3 is `CODA_MUR` projection with a sealed loss ledger and the commutation square. Hop 4 evaluates a stringency-ordered observer chain, including the claim that a fresher observer’s admission implies the next observer’s admission, and a watermark: an event inside the horizon can reopen historical quantile buckets, and an event behind the watermark routes to `LateEventExceedsWatermark` then `Invalidate`, or to `WatermarkedQuarantine`.

**AI decorators** in `normal_forms/ai.py`. Stage 0, `evaluate_wdnf_candidate_cut`, checks a support floor of at least two elements, irreflexivity, and a constructive witness, citing `nf.wdp.wdnf` and `nf.derivation.pdnf`. Stage 1, `@coda_mur_projection`, books dropped metadata, truncated token suffixes, and evicted chunks in a SHA-256 Merkle loss ledger and checks `retained + truncated = source`. The page says the token count is the count the decorator uses. `wiki/Project-Status.md` separately says AI token counts use whitespace splitting, not a model tokenizer. Stage 2, `@observer_freshness_gate`, checks the seal, `ASRF` acyclicity (`producer_identity` distinct from `evaluator_identity`), the observer lag bound, and `certified_implies_authorized == False`.

**NF-IR, four layers.** `ir_kernel.py` evaluates `NFKernelSpec(carrier, collapse_fields, protected_law_fields)` and extracts a two-row counterexample. `ir_subsumption.py` encodes `NF_A ⪯ NF_B` and drops a redundant downstream check. `ir_wiring.py` composes sequential, parallel, and guarded passes and tracks a Merkle loss chain. `ir_lowering.py` emits a Python decorator, SQLite `BEFORE INSERT` and `BEFORE UPDATE` triggers, and counterexample fixtures.

**Four studio endpoints** in `web/app.py`, which the page ties to `smplxnf.anomalon.com` and `render.yaml`:

| Endpoint | What the page says it does |
| --- | --- |
| `POST /api/relational/normalize` | `1NF`–`3NF` and `BCNF`, Bernstein and Tsou-Fischer decompositions, a tableau chase for a spurious tuple, SQLite DDL, and a Python snippet. |
| `POST /api/bqnf/simulate` | CDC with extremum cochains and dyadic quantile sketches, and a per-event route of `Repair`, `Preserve`, `Recompute`, or `Invalidate`. |
| `POST /api/compiler/lower` | Lower a functional dependency to `NFKernelSpec`, run dead-check elimination, emit SQLite triggers, and check the carrier. |
| `POST /api/ai/lossledger` | Run the two decorators and check token conservation and the Merkle seal. |

The page’s quadrant limits this to the fixtures and randomized schemas in `tests/`, with `AuthorityEffect: None`. It does not stand in for production concurrency control or distributed consensus. The next test it asks for is concurrent writers against a persistent SQLite WAL.

## 7. Geometrodynamics essay

`wiki/Relational-Geometrodynamics-and-Physics-Substrate.md` is the long physics guide. It presents a tower: a combinatorial complex, then Regge calculus (`RCNF`), the Schläfli identity, `BQNF` under Pachner moves, Wheeler-DeWitt (`WDWNF`), and Page-Wootters (`PWNF`). Later sections add Lorentzian CDT, a Wick-rotated sampler, spectral dimension, an L1 constraint recreation, matter and lattice gauge fields, joint linear programs under Pachner moves, the fermion sign, Kähler-Dirac doubling, overlap fermions, a Zolotarev approximation, topological charge, and a supersymmetric Witten index.

The essay names Python modules, a SQL schema, and Lean declarations as its checks. The paths it repeats are `regge_wdw_evaluator.py`, `databases/regge_wdw_schema.sql`, `fm/lean/Studies/ReggeWdwCore.lean`, `cdt_monte_carlo_sampler.py`, `cdt_spectral_dimension.py`, `cdt_matter_coupling.py`, `pachner_lp_scaling.py`, and one evaluator module per later section (`cdt_fermion_sign_evaluator.py`, `cdt_kd_doubling_evaluator.py`, `cdt_overlap_evaluator.py`, `cdt_zolotarev_evaluator.py`, `cdt_topological_charge_evaluator.py`, `cdt_susy_witten_evaluator.py`). It also names `coda_all_universe/normal_forms`, `coda_atlas/F004_papers/...`, and `1_physics`. Those paths are citations on the wiki page. This note does not re-execute them. Where the page says a Lean file “elaborates cleanly” or a pytest module “passes,” that sentence is the page’s report of a run it already claims, not a new run.

Two physics ids in the home directory have no section of their own in this essay: `nf.physics.dfnf` and `nf.physics.rpcnf`. `nf.physics.cdt_wick_mc` is the sampler in section 10 of the essay, and it is absent from the essay’s list of eleven YAML files in section 8.

The essay’s own test totals do not agree with each other. Section 8 says 67 of 67 tests in `1_physics` and 207 of 207 in a tower suite. Section 12 says 10 tests in `test_gr002_recreation.py` in 0.57s, then 58 of 58 in `1_physics` and 198 of 198 in the tower. Sections 19 and 20 say the `normal_forms` suite passed 111 of 111 and a tower suite passed 382 of 382. `wiki/Project-Status.md`, dated 2026-11-02, says 232 tests passed in premerge Python 3.12 and 3.14 runs. These are successive sentences on the wiki. They are not one receipt.

### 7.1 Regge geometry, Schläfli, and Pachner routing

Squared edge lengths are the configuration variables. A Euclidean `n`-simplex is admitted only when the Cayley-Menger determinant gives a strictly positive squared volume and the triangle inequality holds. The page writes `V_n^2` from that determinant with the sign `(-1)^(n+1) / (2^n (n!)^2)`. A violation is refused under `RCNF` (`nf.physics.rcnf`).

Curvature sits on hinges of dimension `n-2`. In 3D the hinge is an edge and the deficit is `2π` minus the sum of face angles. In 4D the hinge is a triangle and the deficit uses dihedral angles. For a regular tetrahedron of unit edge length the page gives dihedral angle `arccos(1/3)`, about `1.230959417` radians, and a deficit `2π - 3 arccos(1/3)`, about `2.590240974` radians, for the configuration it describes as three tetrahedra per hinge.

The Regge action is the sum of hinge area times deficit, minus `Λ` times simplex volume. The Schläfli identity on the page is `Σ_h A_h dε_h = 0`, so the variation that remains is the discrete Einstein equation relating deficit, area, and volume derivatives along an edge. `nf.physics.schlafli_nf` is the contract. The numerical bar the page states for an interior edge deformation is an absolute sum at most `10^-9`.

Pachner moves on the page are `1↔4` and `2↔3` in the tetrahedron language of section 4, and later `1→5`, `2→4`, and `3→3` in the 4-simplex language of section 14. `nf.physics.bqnf_regge` routes a local gauge displacement of a vertex to an exact repair, a topology or curvature change to a bounded recompute, and a non-manifold vertex, a self-intersection, or a Schläfli violation to refusal.

### 7.2 Wheeler-DeWitt and Page-Wootters

The page states the Wheeler-DeWitt equation as `H-hat |Ψ⟩ = 0`, and therefore a vanishing Schrödinger time derivative on physical states. `nf.physics.wdwnf` admits a state when the residual norm is at most `10^-9`. `nf.physics.pwnf` splits the global space into clock and system. The relative state is the partial inner product with a clock reading, and the page asks that state to step by a unitary on the system. The SQL sketch selects `clock_idx`, `system_idx`, and `amplitude` from `WdwGlobalState`. The three checks named are the kernel residual, a positive entanglement entropy of the system, and the unitary step.

### 7.3 What the page says it recovered from arXiv:1904.01966

The page attributes the source to Neves, de Souza, Fabris, Romero-Rochín, Santos, and Batista, arXiv:1904.01966v1. It states a discrete Riemann tensor `R_αβμν = ρ_p ε_p U_αβ^p U_μν^p`, antisymmetry in each pair, a Ricci contraction, and scalar `R = 2 ρ_p ε_p`. It says `regge_wdw_evaluator.py` and `test_arxiv_1904_01966_riemann_ricci_recovery` match that scalar to within `10^-12`.

The first Bianchi identity is the cyclic sum of the Riemann tensor set to zero. The page names a Lean declaration `discrete_first_bianchi_identity` and a numerical check under `10^-14`. The second identity is bone closure `Σ_p ε_p U^p = 0`, then a discrete divergence set to zero. The Lean name is `discrete_second_bianchi_from_bone_closure`, with a SQL view `DiscreteSecondBianchiView` and a bar of `10^-12`. The vacuum Einstein residual, under the Schläfli condition, is checked by `DiscreteEinsteinResidualView` at the same bar.

### 7.4 Lorentzian CDT

`nf.physics.lorentzian_cdt` types edges by the sign of squared length: spacelike inside one Cauchy slice, timelike between slice `t` and `t+1`. Four-simplices are typed `(4,1)`, `(3,2)`, `(2,3)`, and `(1,4)` by how their vertices split across the two slices. Causal moves that keep the spatial Euler characteristic route to `ExactRepair`. A move that changes that characteristic, or a closed timelike curve, routes to `ClosureFailure`. The Lean names on the page are `lorentzian_cdt_causal_move_routes_to_repair`, `lorentzian_cdt_topology_breach_routes_to_refusal`, and `lorentzian_cdt_ctc_routes_to_refusal`.

### 7.5 Engines named in the first verification block

Section 8 of the essay lists eleven YAML files: `rcnf`, `schlafli_nf`, `bqnf_regge`, `wdwnf`, `pwnf`, `bianchi_regge`, `lorentzian_cdt`, `cdt_spectral_dimension`, `l1_constraint_closure`, `cdt_matter_coupling`, and `pachner_lp_scaling`. It lists the SQL schema above, the Python modules above, and a Lean file that it says elaborates under Lean 4.34.0 with no unproved axioms beyond `{propext, Quot.sound}`. The declarations it names there include triangle inequality, Schläfli variation, BQNF repair and refusal, the Page-Wootters step, Riemann antisymmetry, both Bianchi identities, the three Lorentzian routes, return-probability facts, a dimensional-reduction witness, `U(1)` gauge invariance, nonnegative scalar Dirichlet energy, and three obstruction registers: `QuantumContinuumSpacetimeObstruction`, `SpectralDimensionFiniteVolumeObstruction`, and `MatterBackreactionGeometricCollapseObstruction`.

The claim-hygiene block in that part of the essay says the checks support evaluation of those identities on finite tables, foliation-preserving CDT moves, positive Boltzmann weights after a Wick rotation, a spectral-dimension crossover, gauge invariance to `10^-12`, and preservation of that crossover under moderate matter coupling. It says the same checks do not remove the continuum diffeomorphism obstruction, do not produce a continuum 4D de Sitter phase, do not give unique Einstein solutions on non-convex complexes, do not remove MCMC sampling uncertainty, do not support asymptotic safety, do not derive Standard Model masses, and do not prevent geometric collapse at super-critical coupling. The narrow claim is the finite simplicial and finite-matrix setting, with residuals at most `10^-12` where the page states that bar.

The essay’s closing quadrant, after section 20, is shorter. It supports algebraic and numerical checks inside the declared finite schemas. It is not empirical evidence about quantum gravity in nature or about continuum general relativity beyond those complexes. The narrow claim is that the evaluators classify a configuration as admissible (`Preserve` or `Repair`) or obstructed (`Refuse` or `ClosureFailure`). The next test it asks for is a scaling run of `(2,3)` and `(3,2)` Pachner moves on 4D Lorentzian complexes.

### 7.6 Wick rotation and spectral dimension

`nf.physics.cdt_wick_mc` continues timelike squared lengths to positive Euclidean lengths and samples `exp(-β S_E)` with Metropolis-Hastings. Acausal proposals get acceptance probability 0. The page says the mean Einstein residual scales like `1/sqrt(β)` and the variance like `1/β`. The reported samples are about `9.05` mean and `8.20` variance at `β = 0.1` (`QUANTUM_FLUCTUATION_DOMINATED`), and about `0.10` mean and `0.002` variance at `β = 500` (`CONVERGED_TO_CLASSICAL_EINSTEIN`). The SQL view it names is `ViewCdtSemiclassicalConvergence`.

`nf.physics.cdt_spectral_dimension` diffuses a lazy random walk on the dual graph of 4-simplices so that odd steps on a bipartite dual graph do not force the return probability to zero. Spectral dimension is `-2 d log P / d log τ`, estimated by a central log difference for `τ ≥ 2`. The page’s four regimes are Planckian `τ = 1..3` with `d_s` about `1.8` to `2.4`, a transition, macroscopic `τ = 10..35` with `d_s` about `3.5` to `4.2`, and finite-volume saturation at `τ ≥ 50` where `d_s` falls toward 0 because `P` approaches `1/N`. It cites Ambjørn, Jurkiewicz, and Loll, Phys. Rev. Lett. 95, 171301 (2005), and writes `d_s(τ) = a - b/(c+τ)` with `a` about `4.02`, a Planckian intercept about `1.80`, and `c` about `8`. `ViewCdtSpectralDimensionalReduction` checks `d_s(2)` in `[1.5, 2.5]`, `d_s(25)` in `[3.5, 4.5]`, and a gap of at least `1.5`.

### 7.7 Nine GR-002 findings

Section 12 says nine findings from a GR-002 note were recreated under `nf.physics.l1_constraint_closure`. The page’s numbers, which it presents as exact matches, are:

1. A pure gauge shift `ω = [1, -2, 1]` has quotient cost 0 and a duality gap under `10^-14`. The cycle `ω = [1, 1, 1]` has cost `3`, dual witness `[1, 1, 1]`, and gap `0`.
2. Regular `S^4 = ∂Δ^5` at edge length 1 has dihedral `arccos(1/4)` and deficit `2π - 3 arccos(1/4)`, with `‖d2 ε‖_1 = 0`. One edge at length `1.1` yields `‖d2 ε‖_1` about `1.9565652080`.
3. Regular `S^3` has edge deficit about `2.59030706` and a Hamiltonian residual about `103.61228221`. Encoding that residual as a coboundary hides it (`Φ = 0`). The joint block system keeps the cost.
4. Over the rationals, `ω = [1/1000001]` with difference operator `[-1, 1]` has exact gap `0/1`. The 3-cycle again has cost `3/1` and gap `0/1`.
5. One oriented 2-simplex has Hodge-Dirac Laplacian `3 I_3`, Witten index equal to Euler characteristic `1`, and trace `9`. Two glued triangles have eigenvalues `{2, 2, 4, 4, 4}`, trace `16`, and index `1`.
6. Linear energy `|φ|` fits with `R^2 = 1` against a quartic double well near `0.985563`, with the minimum at the origin. The page says this rules out a Mexican-hat break in that linear `ℓ^1` model.
7. Five triangles on one edge, local update to `-2/3`, increases the curl from `5` to `20/3`. The loss ledger records `0` canceled mass.
8. Ponzano-Regge: spin `j = 1` has semiclassical phase about `11.078635`. A spin perturbation has `|ΔS|` about `1.363496`, under the page’s Schläfli path bound `π`.
9. Five quarantine receipts `GR-QRN-7.1` through `7.5`, all marked `QUARANTINED_FALSIFIED`, covering gauge-group forcing, a Higgs vacuum value, a SUSY scale, a fine-structure wall, and dark matter. The page calls these falsification receipts for speculative climbs. It does not say those physical hypotheses were tested outside the table.

### 7.8 Matter, gauge fields, and Pachner scaling

`nf.physics.cdt_matter_coupling` puts a scalar and compact `U(1)` or `SU(2)` links on the complex. Plaquette phases cancel under local vertex rotations because the boundary of a boundary is zero, and the page’s bar on the Wilson-action change is `10^-12`. Scalar Dirichlet energy is nonnegative and zero only for a uniform field. Moderate coupling (`κ_φ ≤ 1`, `β_g ≥ 0.5`) keeps `d_s(2)` about `2.00` and `d_s(25)` about `3.85`. Super-critical coupling (`κ_φ > 5` or `β_g < 0.1`) is the page’s geometric-collapse regime, with `d_s` about `0.5`.

`nf.physics.pachner_lp_scaling` starts from `∂Δ^5`, six 4-simplices, Euler characteristic `2`, and applies `1→5`, `2→4`, and `3→3` moves that the page says preserve `χ`. The joint unknown is a pair `(p, H_⊥)` with block coboundary `(d0 over 0)`. Primal and dual linear programs are required to meet within `10^-9`, with a dual witness of infinity-norm at most `1`. From `N_4 = 6` through the page’s tiers `12, 24, 48, 96+`, the page reports a solve-time exponent between `0` and `0.5`, mean solves under `10 ms`, and a zero duality gap, audited by `ViewL1PachnerScalingAudit`.

### 7.9 Fermions, doubling, overlap, charge, and supersymmetry

`nf.physics.cdt_fermion_sign` uses an anti-Hermitian hopping operator at zero chemical potential, so the page says the determinant is positive, and a chemical potential or a flux loop to produce a sign. An involution that is an involution, has no fixed point on a nonzero weight, reverses the sign, and preserves the action pairs the ensemble to total weight zero (`ExactCancellation`). Without that involution the page bounds the average sign by one minus the quotient defect over the `ℓ^1` mass, and it says the average decays as `exp(-β V_4 Δf)`. The obstruction name is `FermionSignProblemComplexityObstruction`. The page cites Troyer and Wiese (2005) for the claim that a generic fermion sign problem is NP-hard, and it classifies the gap as `OpenSignObstruction`. The pytest report on the page is 8 of 8 in `test_cdt_fermion_sign.py`.

`nf.physics.cdt_kd_doubling` counts `dim Λ*(R^4) = 16`, four Dirac spinors, and a species factor of `4`. An orientifold and a rank-4 idempotent projector isolate one spinor in flat space. Boundary nilpotence `d_{k+1} ∘ d_k = 0` is the page’s machine-precision check. On a flat simplex the Dirac-Kähler operator commutes with the projector (`MinimalSpinorRecovered`). On a curved CDT complex the commutator exceeds `10^-4`, and the page contrasts Euler characteristic `χ = 2` with a vanishing Â-genus, under the name `KahlerDiracTopologicalSpinObstruction`. The pytest report is 8 of 8 in `test_cdt_kd_doubling.py`.

`nf.physics.cdt_overlap_fermions` replaces naive chiral anticommutation with the Ginsparg-Wilson relation `D γ5 + γ5 D = a D γ5 D`, then Lüscher’s modified chiral variation, which the page says leaves the action invariant to `10^-12`. The overlap operator is `D_ov = (1/a) (I + γ5 sgn(H_w))` with a Wilson term that the page says lifts 15 doublers when the bare mass sits in `(0, 2r/a)`. The index `(1/2) Tr(γ5 a D_ov)` is an integer on a gapped complex. A spectral gap of at least `0.2` routes to `ExactChiralOverlapPreserved`. A closing gap routes to `GinspargWilsonLocalityObstruction`. The pytest report is 8 of 8 in `test_cdt_overlap_fermions.py`.

`nf.physics.cdt_zolotarev_overlap` approximates the sign function by a Zolotarev rational of degree `(2m+1, 2m)` and a multi-shift conjugate gradient, with cost `O(N_iter · nnz(D_w))` against a dense `O(N^3)` diagonalization. At degree `m = 10` and `ε ≥ 0.05` the page says the minimax error is at most `4.99×10^-9` and the Ginsparg-Wilson residual is at most `10^-8`. A vanishing spectral gap is `ZolotarevSpectralStiffeningObstruction`. Deflating modes below a cutoff restores a condition number at most `10` and the verdict `SubcubicZolotarevCertified`. The pytest report is 8 of 8 in `test_cdt_zolotarev_overlap.py`.

`nf.physics.cdt_topological_charge` sets topological charge `Q` to that overlap index and says the trace identity forces `Q` to an integer within `10^-14`. Susceptibility is the variance of `Q` divided by 4-volume. The page says the variance scales extensively (`γ` about `1`) and `χ_t` stays in `(0, 1)`. A smooth instanton keeps the joint Wheeler-DeWitt defect at most `10^-8` (`TopologicalTunnelingWdwCertified`). Violent simplicial tearing leaves a defect above that bar because a coboundary in `C^1` does not screen a scalar curvature kick in `C^0` (`TopologicalSusceptibilityWdwBreachObstruction`). The page also says `GenesisFspBridge.lean` compiles with no `sorry` and no synthetic axioms, and that this supports 16 deductive stages ending at the Troyer-Wiese obstruction. The pytest report is 8 of 8 in `test_cdt_topological_charge.py`.

`nf.physics.cdt_susy_witten` sets `{Q, Q†} = 4 H_SUSY` with `Q^2 = 0`, so the Hamiltonian is nonnegative and a supersymmetric ground state has energy 0. Excited states pair, and the Witten index reduces to `n_B^0 - n_F^0`, independent of `β`. The Nicolai map makes the fermion determinant equal a real Jacobian, so the page says the sign is `+1` on unbroken geometries. The super-Wheeler-DeWitt defect bar is again `10^-8`. A gravitino mass, a boundary mismatch, or a torn hinge is `SusyBreakingSignResurgenceObstruction`, with the average sign falling below 1. The pytest report is 9 of 9 in `test_cdt_susy_witten.py` and 9 of 9 in `test_fsp_cdt_susy_witten.py`.

## 8. Project status on 2026-11-02

`wiki/Project-Status.md` is a dated evidence note, not a plan of further normal-form work. It says the web MVP, correctness fixes, packaging, and a lossy-preset browser fix are merged, and that Simplex-NF Studio is deployed on its own Render service. HTTPS and API checks passed. Full live browser acceptance did not.

| Area | What the page records |
| --- | --- |
| MVP | PR #17 merged at `489f3e1`. |
| Correctness | PR #18 merged at `d59f890`. Tracked-field matching, exact quantile membership, and per-region repair receipts were corrected. |
| Packaging and CI | PR #19 merged at `da498e5`. |
| Tests | 232 tests passed in premerge Python 3.12 and 3.14 runs. Hosted CI on merged main, run `41529136846`, passed. |
| Local HTTP | 15 smoke checks on 2026-11-02, two clients, two repetitions of five API cases. |
| DNS | CNAME `smplxnf` to `smplxnf-live.onrender.com`, seen at resolver `1.1.1.1` at 22:07 UTC, TTL 3600. |
| Browser fix | PR #21 merged at `f9c289c`. Five CI jobs in run `41537312875` passed at `d2e331a`, with the same merge tree. |
| Render | Service `smplxnf-live`, id `srv-dbkh1v3ncjis73bbg3ug`, Oregon, Free compute, deployed `f9c289cc33f91c2b653f65e6267fde0073c3cd6f`. |
| Origins | 15 of 15 HTTPS checks at `https://smplxnf-live.onrender.com` at 22:39 UTC, and at `https://smplxnf.anomalon.com` at 22:54 UTC. |
| Live browser | The default relational result was inspected. The rest of the checklist was stopped at the user’s request. |

The page treats an older handoff of 136 pytest items and 89 unittest methods, and any instruction to merge PR #17, as historical. A Render blueprint is configuration, not evidence that a service exists. At 22:25 UTC a response identified SmplCache rather than Studio. The page says that mismatch was corrected by moving the Simplex domain to its own service, that SmplCache stayed healthy as `smplcache-live` at app and engine commit `810fc7cf0d99`, and that no Studio POST was sent to it during the failed identity check. The user chose Free compute and a disclosed `$0.25` per month custom-domain charge. Billing was not audited. The smoke results do not state a cold-start time, a sustained capacity, or a latency SLA. The health identifier is `smplxnf-studio`, which is not the Render resource name. The page points at a deployment receipt on branch `codex/render-deployment-receipt` under `docs/verification/2026-11-02-deployment.md`.

Catalog totals on the same page: all 112 contracts pass structural catalog checks. Identity metadata says 24 active, 87 draft, and 1 deprecated. Verification status says 35 executable, 75 absent, and 2 missing. Theory status says 48 established, 42 proposed, 11 experimental, 9 admitted, and 2 missing. The catalog index separately lists 25 active and 87 draft entries, and lists deprecated `ACNF` in both the draft list and the deprecated list. The page says these are declared statuses. `verification_status: absent` does not establish an executable result. A claim-word scan does not establish correctness or originality. No metadata status confers operational authority.

The same page limits the streaming API to the bounded model it points at in `docs/CORRECTNESS_SCOPE.md`. The compiler workbench demonstrates functional-dependency lowering and a constructed subsumption comparison, not an arbitrary wiring DAG and not compilation of the whole catalog.

The next work the page lists is unfinished browser acceptance (lossy witness, streaming with the cochain on and off, compiler output, AI output, quickstart links, console, and responsive layout), a fresh HTTPS run after later deploys with a SHA recorded independently of `/healthz`, a fetch of `/api/presets` because older `preset_id` examples do not match, and an audit that replaces generic wiki examples with executable witnesses. It says catalog size does not establish implementation breadth.

## 9. Where the eight pages disagree

These disagreements are inside the wiki folder. This note does not pick a winner.

- Home’s regime-5 links `nf.physics.schlafli_regge`, `nf.physics.wdw`, and `nf.physics.page_wootters` do not match `nf.physics.schlafli_nf`, `nf.physics.wdwnf`, and `nf.physics.pwnf` in the sidebar and in the physics essay.
- Home calls the ontology a triad. The ontology page lists four rows.
- Home’s qualification column says “Extended Form” on every contract, including the classical forms the theory page treats as the true-normal-form examples.
- Home’s security heading and the full name of `nf.security.efnf` do not use the same words, and that id is not `nf.epistemic.efnf`.
- The physics essay’s pytest totals (67, 58, 111, 207, 198, 382) do not match each other or the status page’s 232.
- The physics essay’s “eleven active contracts” are a verification list. Home marks the physics rows `draft`. “Active” in that essay heading is not `identity.status: active`.
- `nf.physics.dfnf` and `nf.physics.rpcnf` are in the roster and have no section in the physics essay.
- Concrete examples describe AI token conservation as exact additive equality. The status page says those counts are whitespace splits, not a model tokenizer.
- The status page’s index count is 25 active plus 87 draft, while the identity-metadata count is 24 active, 87 draft, and 1 deprecated, with `ACNF` appearing in both the draft list and the deprecated list.

## 10. Claim boundary for this note

What this note supports is a single reading of the eight wiki files: the five regimes, the four pillars, the boundary-quotient routes, the representation-transport square, the four-object ontology, the 112-id roster, the worked examples, the physics essay’s declared finite-model checks, and the 2026-11-02 deployment note.

What it does not support is a new proof, a new test run, or operational authority. A sentence in the physics essay that names a Lean declaration or a pytest count remains that page’s report.

The narrowest claim is that the eight files tell one catalog story, with the disagreements in section 9 left visible, and that the per-form pages and diagrams live beside the contracts in `normal_forms/`.

The next test the source pages themselves still ask for, and that this note does not perform, is the composition of a `3NF` decomposition with `BQNF` maintenance and `CODA_MUR` transport, the clock-skew join of time-sync and freshness, concurrent SQLite writers, and the Pachner scaling run on 4D Lorentzian complexes.
