# Slice A inventory / owners — QM & gravity update

AuthorityEffect: None. Repo `dbccpage/omega_codex`, read-only via
`/opt/hatch/bin/github call-read-tool get_file_contents` / `search_code`,
sequential. Inventory walk ref observed `bc514db18c3e89eb996f310830e5a048451e6eeb`;
later `search_code` results at ref `d97c65934daf290738ae4ddc93dacef330dae540`
(main moved during the walk — counts below are the walk's tree, owner
searches are the later tree; do not merge them as one snapshot).
Full walked file list with sizes: `inventory_log.txt` (7,174 lines) in this
directory; derived tables: `analysis.txt`; raw search payloads:
`search_*.json`, fragments in `search_fragments.txt`; README heads:
`titles.txt`.

## Fences (read first)

- `atlas/papers/006_quantum_mechanics_and_gravity/` — recursive walk
  **complete**: 4,804 files, 291 dirs, 179,089,871 bytes.
- `fm/lean/External/` — recursive walk **partial, fenced**: 1,598 files,
  479 dirs, 12,231,262 bytes walked. Root listing (complete) shows exactly
  13 top-level vendored libraries: `AlgoLib-main`, `BosonicLean-main`,
  `FermionicLean-main`, `LeanQuantum-main`, `LinearAQFT-main`,
  `LocalAlgebrasLean-main`, `LocalityLean-main`, `QCALean-main`,
  `QIGame-main`, `bignum-main`, `complexitylib-v1-dev`,
  `cslib-frontier-main`, `physlib-master`. Walk completed the first ten,
  stopped inside `complexitylib-v1-dev` (1,013 files walked, remainder
  unfetched) when a read hit a pending user-confirmation approval card;
  `cslib-frontier-main` and `physlib-master` were **not** recursed
  (known only via `search_code` hits below). No 429 was returned to this
  slice; the stop was the approval gate, not a rate limit. Remainder
  needs a resumed walk (or local checkout) before any External totals
  are quoted.
- Titles below are from README/paper heads actually fetched; module
  contents were not fetched except via search fragments. No Lean was
  compiled; no claim status was verified. Relationship (name/topic
  match) and verification status are recorded separately throughout —
  a name match is not equivalence and not a checked bridge.

## 006_quantum_mechanics_and_gravity (complete)

Extensions: `.lean` 2,507 · `.py` 1,022 · `.rs` 400 · `.md` 344 ·
`.json` 224 · `.pdf` 58 · `.gz` 44 · `.txt` 37 · `.yaml` 17 · `.tex` 16 ·
rest ≤15 each. Root files (3): `qc_limits_and_classical_solvers_dag.json`
(13,051 B), `qc_limits_and_classical_solvers_dag.md` (8,116 B; "Program
Research DAG: Majorana Engineering Limits, Scalable QC Obstructions, and
Classical Solvers / P = NP"), `qc_limits_hypothesis_register.md` (37,555 B).

| Subpaper | Files | Bytes | Lean | Py | Rs | Title (fetched head) |
|---|---:|---:|---:|---:|---:|---|
| 000_general_relativity | 393 | 10,540,937 | 54 | 209 | 45 | "What a Repair Must Preserve" (paper.md); ledger P01–P29 |
| 001_quantum_waves_exactly_from_classical_action | 44 | 1,834,555 | 0 | 5 | 11 | "When does classical action give an exact quantum wave?" ms 0.3, 2026-11-20 |
| 004_sign_problem_fermions | 68 | 846,394 | 11 | 4 | 0 | "Fermion Sign on Finite Graphs", Parts I–VII |
| 005_majorana | 720 | 5,071,259 | 86 | 578 | 9 | "Majorana models and readouts", claims MAJ-C1..C20 + QM-212 |
| 006_mub | 1,936 | 143,355,447 | 1,011 | 173 | 187 | "Mutually unbiased bases and invariant systems" (Erlwein + Carroll Omega extension) |
| 007_quantum_computing | 5 | 40,983 | 0 | 2 | 0 | "Finite checks toward quantum-computation limits" v0.0.0.2 |
| 010_theory_of_finite_quantum_mechanics | 1,635 | 17,341,574 | 1,345 | 51 | 148 | "Theory of Finite Quantum Mechanics" ed. 1.2.0, 2026-12-09 |

Note gaps in numbering as walked: no 002/003/008/009 subdirs present.

### Per-subpaper structure, ledgers, code

- **000_general_relativity** — `code/` 192, `rust/` 66, `lean4/` 57,
  `algebraic_quantization_of_gravity_from_the_null_cone/` 30 (incl.
  `3_paper.md` 266,038 B, `3_paper.pdf` 1,979,526 B, records/claim_dag.json,
  reference_ledger.yaml 95,179 B, typed_claim_reviews.json),
  `090_zero_container_relational_spacetime_and_witness_holonomy/` 18
  (manuscript 26,509 B, claim_ledger.md/.yaml, code/continuum_lorentz_causality.py
  + regge_relational_obstruction.py, each ~45 KB, with adversarial tests).
  Ledgers: `paper_claim_ledger.md` 77,873 B, `constraint_closure_and_the_l1structure_of_physical_law_claim_ledger.md`
  42,373 B, `big_bang_and_the_gtoc_universe_claim_ledger.md`,
  `constraint_closure_l1_toy_model_claim_ledger.md`. Also GR_REVIEW_2026-11-26,
  REGGE_WALK, SOURCE_TRIAGE_2026-11-28, scaling_limits_on_l1_causal_lattice,
  spectral_sequences_growth_filtration. Presheaf/causal Python owner cluster:
  `code/python/domain/presheaf/` (basic_matrix, boundary_filling, causal_set
  5,884 B, decoherence, density, horizon_gluing 62,487 B, quantum_presheaf…)
  + `code/python/quantum_presheaf.py` 47,814 B +
  `application/pipelines/presheaf_lp_coupling.py`; fence
  `domain/fences/causal_regge_cdt.py` + its test.
- **001_quantum_waves…** — paper.md 33,702 B, classical_action_waves.md,
  quantum_waves_from_classical_action.md, paper_claim_ledger.md/.yaml,
  TEST_READY.md, bounded_kernel_followup.md, code/ 25 (5 py, 11 rs),
  source PDF `rspa.2025.0413.pdf` 1,088,169 B. No Lean.
- **004_sign_problem_fermions** — paper.md 371,627 B (largest manuscript
  here), paper_claim_ledger.md 51,766 B, docs/ 46, lean4/ 12 (11 .lean),
  code/ 5 (sign_sql per README).
- **005_majorana** — code/ 608 (578 py), lean4/ 99 (86 .lean; README notes a
  copied FermionicLean library under lean4/), docs/ 5, paper.md 38,969 B,
  paper_claim_ledger.md 36,575 B, majorana_research_dag.md/.json,
  majorana_files_inventory.yaml, consolidation/math audit. Born-named tests:
  test_210_born_rule_postulate_and_state_effect_pairing.py,
  test_born_lift.py, test_born_uniqueness_import_boundary.py,
  test_l2_vs_born_pairing.py, measurement-boundary tests.
- **006_mub** — lean4/ 1,000, code/ 215, kits/ 209, documentation/ 192,
  manuscript/ 101, mub6/ 94, quantitative-gap/ 36, archive/ 32,
  literature/ 20, evidence/ 13, inventory/ 11, _dag/ 4. paper.md 107,513 B,
  paper_claim_ledger.md 75,075 B, mub6/mub6_claim_ledger.md 67,032 B,
  attribution_and_licenses.md 29,143 B. Byte mass is duplicated literature
  PDFs (largest file 5,514,099 B appears under both literature/ and
  documentation/literature/ — same size, identity not re-verified here).
- **007_quantum_computing** — paper.md 7,142 B, paper_claim_ledger.md
  6,496 B, change log, code/ 2 py. Smallest subpaper; no Lean/Rust.
- **010_theory_of_finite_quantum_mechanics** — lean4/ 1,348 (1,345 .lean,
  flat module names), code/ 178 (148 rs, 51 py), docs/ 90, scripts/ 5.
  paper.md 178,352 B, paper_claim_ledger.md 96,601 B,
  docs/finite_quantum_mechanics.md 156,630 B,
  docs/finite_quantum_mechanics_claim_ledger.md 420,304 B (largest ledger
  in 006), paper_math_spine.md 65,565 B, MANIFEST.sha256/SHA256SUMS.
  README fences: does not establish continuum Hilbert/QED/QCD/quantum
  gravity; Born uniqueness, Gleason continuity, CPTP lifting are named
  external Terms. Born/Gleason Lean cluster is the densest in 006:
  Born* modules incl. BornGaussianFiniteModel.lean 462,208 B,
  BornGaussianTomographyReduction.lean 428,003 B, GleasonContinuumDevelopment
  173,991 B, GleasonRealSphere, GleasonBornCompletion, GleasonTheorem
  (2,684 B), Challenge* nonselection/obstruction modules; CausalOrder,
  CausalPriceList, CausalFactorizationImport; Level23SheafDescent.lean
  4,060 B **duplicated** at lean4/ and lean4/Imported/LegacyTopLevel/
  (identical size; byte identity not verified). Docs: finite_carriers_to_born,
  finite_dynamics_and_action, observer_qm_l1_l2_regimes, qm_import_* audits,
  ana_001_to_{double_slit,everettian_qm,finite_qm_wdp} each with own ledger.

## fm/lean/External (partial — see fence)

Walked: 1,579 `.lean` of 1,598 files; essentially vendored Lean libraries
with LICENSE/NOTICE, root module file, and (for the quantum ones) a
`verify/{Challenge,Solution}.lean` pair — the largest walked files are
those verify solutions (BosonicLean Solution 172,450 B, QCA 130,877 B,
Fermionic 110,335 B, Locality 103,871 B, LinearAQFT 100,067 B).

| Library | Files walked | Bytes | Lean | Notes |
|---|---:|---:|---:|---|
| AlgoLib-main | 84 | 656,315 | 83 | graph theory etc. |
| BosonicLean-main | 80 | 1,821,471 | 78 | Fock/Weyl/Gaussian |
| FermionicLean-main | 59 | 846,384 | 57 | cf. copy inside 005_majorana/lean4 (relationship unverified) |
| LeanQuantum-main | 32 | 71,453 | 31 | Quantumlib/ |
| LinearAQFT-main | 54 | 661,020 | 52 | Causal/Basic, Lattice/Causal, Minkowski/Causal |
| LocalAlgebrasLean-main | 28 | 416,689 | 26 | |
| LocalityLean-main | 29 | 492,487 | 27 | |
| QCALean-main | 36 | 898,764 | 34 | qudit chain automaton |
| QIGame-main | 141 | 410,548 | 138 | Game/Levels incl. Measurement/L06_Born |
| bignum-main | 42 | 176,228 | 41 | |
| complexitylib-v1-dev | 1,013+ | 5,779,903+ | 1,012+ | **incomplete** |
| cslib-frontier-main | — | — | — | not recursed; search hits only |
| physlib-master | — | — | — | not recursed; search hits only |

No claim ledgers, papers, Python or Rust in the walked External portion
(1 `.md` total). These are upstream-style vendored estates, not Aleph
owners; importing them would cross the Aleph/Mathlib-independence fence
unless bridged externally (not checked here).

## Owner map (statement-level, search-based)

Search totals (later ref): Aleph — sheaf 11, Born 12, causal 8,
"causal set" 0, Gleason 1, measure 128 (mostly generic). External —
sheaf 0, Born 97, causal 194, "causal set" 0, measure 3,728 (mostly
Mathlib-style measure theory in physlib/cslib). Verification status for
every row: **not compiled / not statement-checked in this slice**;
relationship is from search fragments and filenames only.

### Sheaf / presheaf / gluing
- Aleph canonical-side candidates: `1.2.0.0.54.LocalDifference.lean`
  (defines `Presheaf` on an incidence/cover category, explicitly no global
  carrier/section field), `0.4.1.13.3.Gluing.lean` (finite support
  obstruction; sheaf condition/infinite covers named as not-carried),
  `1.1.0.0.157.SeatCoverGluing.lean` (no general presheaf claimed),
  `1.2.0.0.0.LGGR.lean` (`local_sheaf_consistency_does_not_prove_epk_equivalence`
  — negative finite result), `1.2.0.0.1.LggrNonFactorization.lean`
  (wrapper aliases; explicitly no sheaf/cohomology claim),
  `0.2.3.3.0.RestrictionTransport.lean` (explicitly not a sheaf statement),
  `1.2.0.0.56.CosmosSpineChecks.lean` (Čech Z2 parity target vs Rust
  presheaf descent, by fragment).
- 006-side: 000 presheaf Python cluster (above) and 010
  `Level23SheafDescent.lean` (×2). Relationship to Aleph Presheaf/Gluing:
  **unmapped** — no bridge statement found by these searches.
- External: no sheaf hits at all. Any sheaf owner must come from
  Aleph/006, not External.

### Born rule / Gleason / measure-valued readout
- Aleph: no Born-rule owner theorem found; hits are fences/nonselection:
  `1.1.0.0.3.Boundaries.lean` (bornUniqueness label, "multiplicity
  normalization is not a Born uniqueness proof"),
  `1.1.0.0.182.WdpBatch3.lean` (TFQ-0579 Born-rule **nonselection**
  countermodel family p_λ), `1.1.0.0.180.WdpBatch12.lean`
  (gmat_born_numerator_identity, Gram-trace numerator),
  `1.1.0.0.34.GaussianIntQuantumReadout.lean` (Born frame partition),
  `0.7.3.0.0.NineRayCalibration.lean` (references `BornFinite.*` in a
  "scientific owner" — that owner is outside Aleph by the fragment),
  `1.2.0.0.12.ContextParityCertificates.lean` (explicitly not Born/Gleason;
  sole Gleason hit in Aleph).
- 006-side owner cluster: 010 Born*/Gleason* Lean (above) +
  docs/finite_carriers_to_born.md; 005 Born boundary tests. This is
  where Born/Gleason statements actually live in the walked estate.
- External (vendored, continuum/Mathlib-style): physlib
  `PhyslibAlpha/ProbabilisticTheory/Measurement/BornRule.lean` ("Born rule
  for effect-valued measures"), Measurement/Basic + Postprocessing
  (Born laws), HilbertSpace/OrthonormalMeasurement,
  QuantumMechanics/Foundations/OntologicalModel (Born reproduction),
  QuantumInfo/Measurements/POVM; cslib-frontier POVM Density/
  OutcomeVector/Postprocessing, Foundations/Quantum/Algebra/Measurement
  (`prob_toMeasurement`: POVM vector state = Born rule); QIGame
  Measurement/L06_Born (`born_half`, game-level). Relationship to
  010 finite Born/Gleason: topic match only; carriers differ
  (effect-valued measures / EuclideanSpace ℂ vs finite exact carriers);
  **no equivalence or bridge verified**.

### Causal set / causal order
- "Causal set" as a phrase: **zero hits in Aleph and External** — no
  causal-set owner under that name in either estate (search-bounded).
- Aleph causal: `1.0.0.0.7.GenesisFspBridge.lean` (`CausalFoliation`
  structure, `no_causal_loops`), `1.1.0.0.180.WdpBatch12.lean`
  (causal-diamond price-curl criterion GEN-WDP-42), timelike-junction
  PiShadow terms (srCausalTerms flag). Rest are provenance/history uses.
- 006-side: 000 `presheaf/causal_set.py`, fences/causal_regge_cdt.py,
  continuum_lorentz_causality.py + adversarial tests,
  scaling_limits_on_l1_causal_lattice.md; 010 CausalOrder/CausalPriceList/
  CausalFactorizationImport Lean + causal_order/price_list Rust tests.
- External: LinearAQFT causal indices (Dimock-style region preorder,
  explicitly no spacetime points), Lattice/Causal (ℤ² order),
  Minkowski/Causal (J± futures/pasts); physlib Relativity/Causality/*
  (CausallyFollows, LightCone, CausalRelation, CausalPropagator);
  cslib causal broadcast is distributed-systems, **not** spacetime —
  name match only, exclude.

### Measure
- Aleph measure (128 hits) is predominantly generic finite measure/
  counting/path monotonicity (0.4.4.0.147.Path measure_mono,
  0.4.4.0.27.Counting, H3 account/discharge series) — no probability-
  measure owner identified by this search; statement-level recovery
  would need a narrower query (e.g. probability/valuation).
- External measure (3,728) is Mathlib measure theory via physlib/cslib
  (MeasureTheory/Pi, RegularMeasure, PMF.ToMeasure, ChangeOfMeasure) —
  continuum owners, fence-crossing for Aleph, topic-match only vs
  finite valuation claims in 006/Aleph.

## Open items for parent

1. Resume External recursion for complexitylib remainder +
   cslib-frontier-main + physlib-master (approval-gated reads; expect
   physlib/cslib to be large) before quoting External totals.
2. Re-pin: walk tree bc514db1 vs search tree d97c6593 — re-run counts
   on one ref if exactness matters.
3. Statement-level bridges still owed (none verified here): Aleph
   Presheaf/Gluing ↔ 000 presheaf Python / 010 Level23SheafDescent;
   010 Born/Gleason ↔ physlib BornRule / cslib POVM; Aleph
   CausalFoliation ↔ 010 CausalOrder / 000 causal_set.py; FermionicLean
   External vs 005_majorana/lean4 copy identity.
4. Duplicate-home candidates by size only: 010 Level23SheafDescent ×2;
   006_mub literature PDFs ×2 homes.

The named raw inventory/search logs are historical working files not included in this PR; the tables are reported summaries, not independently reproducible from this package alone.

## Review correction — estimator conventions and evidence
The published Myrheim–Meyer ratio of expectations R/n² has reference values 1/2, 1/4, 4/35, 1/20; the comparable-pair fraction 2R/[n(n−1)] has fixed-size Alexandrov reference values twice those. See S. Surya, *The causal set approach to quantum gravity*, Living Rev. Relativ. 22, 5 (2019), eqs. 14, 17–18, https://doi.org/10.1007/s41114-019-0023-1. For the dimensionless unsmeared 2D BD bracket use N−2H₀+4H₁−2H₂, Hₖ counting intervals with k interior events (e.g. Surya, *Directions in Causal Set Quantum Gravity*, eq. 8). The archived estimator coefficients are not adopted. The previous chain histogram {0:6,1:4,2:1} on four events was impossible (11 pairs > 6); corrected Python computes the actual histogram. The revised Python controls and Lean comment changes are not a fresh full-toolchain receipt. Lean arithmetic does not derive MM or BD, and the uniqueness lemma does not prove descent. No calibrated classifier, causal-set reconstruction, or continuum convergence is established. Existing 000/010 owners and licensing remain open checks before integration; this package remains a scoped review/diagnostic.
