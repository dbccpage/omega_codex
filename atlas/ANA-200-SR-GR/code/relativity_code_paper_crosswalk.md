# ANA-200-SR-GR × `src/physics/relativity` — code/paper crosswalk

**Commission:** Jeremy Carroll, 2027-01-01. **Repo:** dbccpage/omega_codex.
**Pin:** `2137343bb11fb34c401575de9430c2137ffb944f`, tree `src/physics/relativity`.
**Paper:** `atlas/ANA-200-SR-GR` (*What a Repair Must Preserve*), paper.md + paper_claim_ledger.md + dag/derivations.json at the pin.
**Companion deliverable:** `relativity_rust_inventory.json` (same folder) — 93 files, machine-generated; every blob SHA recomputed from file bytes and matched to the GitHub contents listing at the pin.
**Method:** full tree inventory at the pin; paper.md, ledger and derivations.json read/searched at the pin; claim-level mapping by Researcher A (parallel audit, `researcher_a_paper.md`), spot-checked against the sources above; per-file verdicts in the JSON. Relationship and verification status are separate fields throughout. Nothing in `src/physics/relativity` was compiled or run by this audit — see §7 Fences.

---

## 1. Headline

The paper and `src/physics/relativity` are **largely disjoint estates that share two copied subtrees**, not a paper and its implementation.

- The paper's core (P01–P16: weighted ℓ¹ repair quotient, LP-duality certificates, loss cocycle, nonlinear exclusion certificate) has **no counterpart at all** in the src tree. Its implementations live inside the paper folder (`code/python/` package `gr_l1`, `lean4/GR002/`, ledger §8 embedded Python replay).
- The paper **never cites** `src/physics/relativity`: 0 occurrences of `src/physics` in paper.md and in paper_claim_ledger.md at the pin; 0 of the **230 claim rows** in dag/derivations.json cite any path under `src/` (61 rows cite `code/rust/`, 17 cite `code/python/` — all atlas-internal). The designated machine-readable Rust map, `paper_rust_reference_map.yaml`, is **0 bytes (empty)** at the pin.
- Conversely the src tree contains 0 references to ANA-200 or the paper.
- Where the paper does use Rust, it uses its **own copies** under `atlas/ANA-200-SR-GR/code/rust/` — a crate that is itself named `omega_general_relativity`. The src tree is a second, divergent owner of part of that material (§3).

**Answer to "more code or less code?": less.** §6 gives the specific recommendation; the counts reconcile to the JSON inventory (93 files).

## 2. The tree at the pin

| Crate | Files | Lines (all files) | Bytes | Build status at pin |
|---|---:|---:|---:|---|
| `general_relativity/` — crate `omega_general_relativity` | 50 | 14,975 | 525,907 | **Not buildable at the pin** (see below) |
| `null_cone_replay/` — crate `null-cone-replay` 0.2.3 | 43 | 7,600 | 283,359 | Standalone target; **not run** in this audit (§7) |
| **Total** | **93** | **22,575** | **809,266** | 155 `#[test]` functions in Rust files |

**Build wiring, as found:**

- `general_relativity/Cargo.toml` declares a lib (`lib.rs`, 35 modules + `exact_regge/` tree + a `#[cfg(test)]` fence module) and a `[[bin]] regge_4d`. Its path dependencies — `engine_homology`, `engine_holonomy`, `engine_number_theory`, `engine_lie_theory`, `linear_algebra` (package `algebraic_fields`) — point at `../../../../code/rust/math/…`. **There is no `code/` tree in the repository at the pin** (GitHub contents lookup for `code`, `code/rust/math`, and `code/rust/sciences/physics/relativity` at the pin all return not-found). The crate therefore cannot resolve its dependencies at the pin; it is a relocated copy of a crate whose home was `code/rust/src/engine/engine_general_relativity/` (its own lib.rs Origin line), stranded by the move. `autotests = false` and there is no `tests/` directory: its only tests are inline.
- `null_cone_replay/` is self-contained: registry dependencies only, `Cargo.lock` present, lib (12 modules) + default bin (`main.rs`) + 4 integration-test files + 2 examples. One structural defect: five modules — `analytic`, `finite`, `geometry`, `gram`, `source` (plus `analytic_tests` via `#[path]`) — are declared **only as private modules of the bin**, not of the lib. They are unreachable from the lib and from the integration tests; the exact Gram audit the paper's P24 needs lives in that bin-only face (`gram.rs`).
- Nothing else in the repository at the pin wires either crate in: `src/` has no workspace `Cargo.toml` at the pin, and neither crate is a member of any other target found.

## 3. Code-in-paper vs code-not-in-paper vs paper-not-in-code

### 3.1 Code that IS in the paper (via the paper's own copies)

The premise "the paper carries no copy of this code" is **only partly true**. The paper folder's crate `code/rust/` holds copies of the two subtrees the paper actually uses; the src versions are the divergent duplicates. Blob-level comparison at the pin:

| Subtree | Files compared | Byte-identical | Divergent near-copies (same/similar size, different blob) |
|---|---:|---:|---:|
| `exact_regge/` (src GR crate → atlas `code/rust/src/exact_regge/`) | 10 | 3 (`mod.rs`, `orientation.rs`, `permute.rs`) | 7 |
| `null_cone` lib modules (src `null_cone_replay/src/` → atlas `code/rust/src/null_cone/`) | 12 | 2 (`characteristic.rs`, `diamond.rs`) | 10 |
| `null_cone_replay/tests/` → atlas `code/rust/tests/null_cone_*` | 4 | 1 (`rosen_wave.rs`) | 3 |
| `null_cone_replay/examples/` → atlas `code/rust/src/bin/` | 2 | 0 | 2 |
| `general_relativity/bin/regge_4d.rs` → atlas `code/rust/src/bin/regge_4d.rs` | 1 | 0 (17,603 B vs 17,613 B) | 1 |
| `general_relativity/fixtures/regge_4d_receipt.json` → atlas fixture | 1 | 1 | 0 |
| `null_cone_replay/lean/8_proofs.lean` → atlas `docs/8_proofs.lean` | 1 | 1 (blob `e4edf489…`) | 0 |
| **Total duplicate-owner rows in the JSON** | **31** | **8 byte-identical** | **23 divergent** |

Neither tree imports the other. The atlas copies are the operative owners: they are what paper.md links to, what ledger §6.3's replay runs, and what derivations.json cites. Relationship: **duplicate owner (divergent)**. Verification status of the correspondence: **checked at blob level for identity; statement-level equivalence of the divergent copies is UNVERIFIED** (no diff-level or behavioural comparison was run).

### 3.2 Code NOT in the paper (src only)

| Group | Files | What it is |
|---|---:|---|
| GR float faces (`cayley_menger`, `curvature_tensor`, `dec_laplacian`, `dihedral_angles`, `dirac_operator_discrete`, `einstein_hilbert_action`, `field_equation`, `hamiltonian_constraint`, `initial_value_formulation`, `quantum_regge`, `regge_4d`, `regge_action`, `regge_calculus`, `ricci_curvature`, `scalar_curvature`, `schlafli`) | 16 | f64 implementations on paper-adjacent topics (P17–P23/P29 band). The paper carries that band with exact atlas artifacts; lib.rs itself fences the f64 faces as "not the exact proxy". |
| GR self-labelled slop (`bi_crossed_product`, `causal_dynamical_triangulation`, `connection`, `cosmological_constant`, `gauge_transformation`, `holonomy`, `quantum_group_symmetry`, `spectral_triple`, `spin_connection`, `spinor_field`, `tetrad_formalism`) | 11 | Each header reads: `AUTHORING_QUALITY: human_llm_best_effort_slop (best-effort dual-face scaffold; not human-canon math; not PROVED; not GlobalGreen)`. |
| GR exact but uncited (`causal_set`, `certified_dihedral`, `discrete_spacetime`, `loop_quantum_gravity`, `metric_hinge_transport`, `regge_deficit_holonomy`, `simplicial_dynamics`, `spin_foam`) + test-only `certified_authority_fence` + `lib.rs` + `Cargo.toml` | 11 | See per-file verdicts in the JSON. `metric_hinge_transport` (P17 family) and `regge_deficit_holonomy` (P21 ingredient) are the substantive ones; both duplicate constructions whose paper-side owners are atlas Lean/Rust (§5). |
| Null-cone bin-only face (`main.rs`, `analytic.rs`, `analytic_tests.rs`, `finite.rs`, `geometry.rs`, `gram.rs`, `source.rs`) | 7 | **The one genuinely useful un-copied remainder.** `gram.rs` is the exact-rational finite Gram audit = P24's criterion applied to supplied data; `finite.rs` is the finite clock/spectra surrogate that P25/O05 fence. Not copied into the atlas crate (which has a different `null_cone/replay/` instead). |
| Null-cone evidence package (`verification/` ×8, `README.md`, `NATIVE_CALCULATIONS.md`) | 10 | Recorded comparison/mutation/hash results and the calculation guide. Status: **supplied** (recorded by the crate's authors), not rerun. The paper links `NATIVE_CALCULATIONS.md` only through a stale path (§4). |
| Null-cone support (`Cargo.toml`, `Cargo.lock`, `LICENSE`, `src/lib.rs`, `lean/lean-toolchain`, 2 fixtures) | 7 | Crate support. |

(16 + 11 + 11 + 7 + 10 + 7 = 62; plus §3.1's 31 duplicate rows = 93. The JSON's verdict buckets: duplicate-owner candidate 29, byte-identical duplicate 2, keep-with-paper copy candidate 17, useful-but-belongs-elsewhere 6, not useful to ANA-200 19, slop (self-labelled) 11, crate support 9 — total 93.)

### 3.3 Paper NOT in code (no src counterpart)

Claim-level, from Researcher A's mapping (relationship = to `src/physics/relativity` only; verification = src side; paper-side evidence class = ledger's own label, **supplied**):

| Paper content | Relationship | Verification (src) |
|---|---|---|
| P01–P16 (the whole repair/quotient core) | **None — 16 of 16** | — |
| P17 (six-sector star, identity/half-turn return) | Implements the construction family (`metric_hinge_transport.rs`, exact) — exact P17 rows not established | Unchecked |
| P18 (Spin(2) lift) | None for the lift; vector side only | — |
| P19 (Regge action/magnitude/stationarity distinct) | Implements the quantities in f64 + an exact proxy that states it does **not** evaluate paper eq. (21) | Unchecked |
| P20 (∂Δ⁵ scalar-closure counterexample) | None (`regge_deficit_holonomy` fences the same territory, implements no counterexample) | — |
| P21 (ordered transported Bianchi) | Ingredient only (supplied-word cancellation — which the paper says does not establish the identity) | Unchecked |
| P22 (Lorentz magnitude obstruction) | None | — |
| P23 (tetrahedral phase bound) | Ingredient only (f64 Schläfli identity in `schlafli.rs`); the bound itself nowhere in src | Unchecked |
| P24 (Gram residual criterion) | Implements the finite audit form (`gram.rs`, exact, bin-only) | Unchecked (crate's recorded results supplied) |
| P25 (trace ⇒ finite dimension; regulator uniformity) | None as a statement; `finite.rs`/`quantum.rs` compute the fenced surrogates | — |
| P26 (dependency cone) | Adjacent only (`causal_set` posets; no update-rule cone) | Unchecked |
| P27, P28 | None | — |
| P29 (Hodge–Dirac identities) | Ingredient/namesake (`dec_laplacian`, `dirac_operator_discrete`, both f64; neither checks D²=Δ or the index identity) | Unchecked |
| §9.3 two-filling gluing experiment (G−H rank-one) | **None** — src `gluing.rs` is a different, f64 Gaussian operation (namesake, not counterpart). Owner is atlas `code/rust/src/bin/boundary_gluing.rs` | — |
| §9.3 native calculations (focusing clock, spectra, Schwarzschild coefficient, AdS trace, plane wave) | Implements — the `null_cone_replay` crate itself (f64 face; §3.1/§3.2 split) | Unchecked; crate records supplied |
| PO-035 R01–R04 (all REQUIRES_CORRECTION) | None as stated; `regge_deficit_holonomy` actively fences against R03's identity | — |
| GR090-M1–M6 | M2, M6 none; M1/M3/M4/M5 ingredient/namesake only | Unchecked |
| Two Ships rows (92: A/OP/S6/CR/RN/TS-V/TS-C) | **None — 92 of 92** | — |
| Reading route (clock-origin sums, Doppler ticks) | None | — |

## 4. Why the code exists separately, with the paper citing only its own copies

Evidence-backed, with evidence class labelled:

1. **The src GR crate is a relocated engine crate, not paper code.** Its lib.rs carries `Origin: code/rust/src/engine/engine_general_relativity/src/lib.rs` and a claim URN (`urn:omega:crates_rs:omega-general-relativity:lib:l4-production-boundary:v1`). It was built for the `code/rust` engine estate and moved under `src/physics/` without its dependency tree (§2). *(Evidence: file headers + manifest at the pin — recomputed/read directly.)*
2. **The paper was consolidated inside its own folder on 2026-12-31.** The ledger states the layout explicitly: "all Rust is one crate, `code/rust`" (ledger, headnote), and the change log records the consolidation. The consolidation copied in what the paper's claims needed (exact-Regge engine, null-cone lib/tests, the regge_4d producer) and rewired the citations to the atlas copies; the src originals were left in place, uncited. *(Evidence: ledger headnote + change log at the pin — supplied by the paper, consistent with the blob comparison in §3.1, which this audit recomputed.)*
3. **`null_cone_replay` is a standalone reviewers' package with its own provenance.** Its README: the Python checks, Lean file and fixture were "taken from the Omega Codex review at revision cb99e5b2…", the Rust is "an independent implementation", and the package carries its own LICENSE and lockfile for standalone distribution (`publish = false`, `license-file`). It predates/serves the review, not the consolidated paper; the paper describes it in prose as "the earlier Rust replay" (paper §9.3) without ever naming its path. *(Evidence: README at the pin — supplied by the package; paper text — read directly.)*
4. **The one path the paper does give for it is stale.** Paper §9.3 links the calculation guide at `atlas/ANA-200-SR-GR/rust/null_cone_replay/NATIVE_CALCULATIONS.md` (commit `1d31dd7e`); no `rust/` folder exists under ANA-200-SR-GR at the pin. The live document is the src-side file. *(Evidence: paper link vs pin tree listing — recomputed.)*

No stronger motive (e.g. an intention to keep the src tree as a permanent second owner) is evidenced in the tree; none is asserted here.

## 5. Usefulness per file/module to ANA-200

Full per-file verdicts + evidence are in the JSON (`verdict`, `verdict_evidence`, `duplicate_owner_candidate`). Summary by bucket (counts reconcile to 93):

- **Duplicate owner candidate — 29 files** (plus 2 byte-identical duplicates counted separately: the regge receipt fixture and `lean/8_proofs.lean`). The atlas copies are the operative owners; the src copies should not be copied anywhere and should not be treated as independent evidence for any claim.
- **Keep-with-paper copy candidates — 17 files:** the null-cone bin-only face (7: `main.rs`, `analytic.rs`, `analytic_tests.rs`, `finite.rs`, `geometry.rs`, `gram.rs`, `source.rs`), its evidence package (8 `verification/` files), `README.md` and `NATIVE_CALCULATIONS.md`. These are the only src files whose content the paper's §9.3/P24/P25 rows actually depend on and that have **no** atlas copy. Named destination if Jeremy wants the paper self-contained: `atlas/ANA-200-SR-GR/code/rust/src/null_cone/replay/` (the atlas crate already has that folder for related material) + a `verification/` sibling. **Recommendation only — nothing was copied by this audit.**
- **Useful but belongs elsewhere — 6 files:** `metric_hinge_transport` (owner: atlas `lean4/WitnessedDifference/MetricInducedReggeHolonomy.lean`), `regge_deficit_holonomy` and `certified_dihedral` (owners: atlas `lean4/GR002` + `code/rust/src/regge_exact`), `causal_set` (finite causal-set estate, no ANA-200 owner), `discrete_spacetime` (consumer of `engine_homology::simplicial`), `simplicial_dynamics` (TFQM estate).
- **Not useful to ANA-200 — 19 files:** the 16 f64 GR faces (§3.2), `loop_quantum_gravity`, `spin_foam`, `certified_authority_fence`.
- **Slop — 11 files:** self-labelled `human_llm_best_effort_slop` in their own headers (§3.2). The label is the files' own; this audit did not independently grade their contents beyond the header, arithmetic class and test counts in the JSON.
- **Crate support — 9 files:** manifests, lockfile, lib roots, license, toolchain pin, fixtures. (The LICENSE is flagged in the JSON: hold it out of any duplicate-removal — blanket approval does not cover credit/license files.)

## 6. DAG section — what this code can and cannot discharge

The paper's DAG is `dag/derivations.json`: **230 claim rows** (P01–P29, O01–O08, PO-035 R01–R04, GR090-M1–M6, V01–V11/N01 controls, 92 Two Ships rows, cross-paper and legacy disposition rows). At the pin it cites **0** src paths.

**What can be derived from this code, honestly:**

- **Nothing new for the DAG as it stands.** Every src artifact that corresponds to a claim row corresponds through an atlas copy that the DAG already cites (§3.1). Registering the src copies as additional evidence would double-count the same constructions under a second owner.
- **One registration the DAG could legitimately gain** (a mapping decision for Jeremy, not made here): the bin-only `gram.rs` face as the finite-checker record for **P24's audit form** — relationship: *implements the finite audit on supplied data*; verification: **unchecked** (not run; the crate's `verification/rust-results.json` is supplied). Even if run, it would support P24's *finite check* row only; P24's theorem is already PROVED atlas-side (manuscript + `lean4/GR002/GramSchurCompleteness`).

**Owed nodes (O01–O08, all OPEN by the ledger's own labels) — what this code cannot discharge:**

| Obligation | Closest src material | Why it does not discharge |
|---|---|---|
| O01 certified nonlinear Regge solve/exclusion | `field_equation.rs`, `exact_regge/` | No validated Jacobian/remainder enclosure; the ledger's criterion explicitly says user-supplied derivative bounds alone do not close it. f64 face / non-evaluating proxy. |
| O02 transport coupled to spinor dynamics | `spinor_field.rs`, `spin_connection.rs` | Both self-labelled slop scaffolds; no coupled action, no spin lift from the same metric. |
| O03 preparation completeness | `gram.rs` | Computes the residual for a *supplied* family; the ledger's criterion requires exhaustion over the admitted operations or an admissible state outside the span — a sampled residual is explicitly insufficient. |
| O04 continuum/isotropic limit | `causal_set.rs`, refinement in `exact_regge/` | No mesh-family limit theorem, no convergence target; finite residuals are explicitly insufficient per the ledger. |
| O05 limiting clock / finite-dimensionality | `finite.rs`, `quantum.rs`, `clock.rs` | Finite surrogates only; no joint-cutoff control or regulator-uniform estimates — the exact gap O05 names. |
| O06 structural growth/descent | `discrete_spacetime.rs`, `simplicial_dynamics.rs` | No nonsplit-attachment certification; not cited; GR crate unbuildable at the pin. |
| O07 selection of physical terms | — | No src material addresses the bridge; the paper keeps these as explicit inputs. |
| O08 fermion-sign result | `spin_foam.rs` | A negative loop / spin covering calculation alone does not close O08, per the ledger's own criterion. |

**"More code or less code?" — specific recommendation: LESS, by consolidation, in this order (recommendations only; nothing executed):**

1. **Designate the atlas copies canonical** for the 31 duplicate rows and treat the src copies as the duplicate owner in any future dedup pass (deletion is Jeremy's decision; this audit deletes nothing). Net effect if executed: −31 files, −≈340 KB of divergent duplicate Rust/Lean/fixture under `src/physics/relativity`.
2. **Do not copy the GR crate's remaining 19 non-support files anywhere near the paper** (16 f64 faces + `loop_quantum_gravity` + `spin_foam` + `certified_authority_fence`), and do not cite them from the ledger: they add no claim coverage ( §3.3) and the crate cannot build at the pin.
3. **The 11 self-labelled slop modules** are the weakest files in the tree by their own headers; they are candidates for retirement in the same dedup pass, again Jeremy's call.
4. **Keep exactly one thing:** if the paper is to be self-contained, copy the 17 keep-with-paper candidates (§5) into the atlas crate — that is a *move of the operative face*, after which the src `null_cone_replay` remainder (lib/tests/examples, all duplicated atlas-side) can retire with it.
5. **Fix or remove the stale §9.3 link** to `rust/null_cone_replay/NATIVE_CALCULATIONS.md` (paper-side edit — outside this audit's deliverables, flagged for the parallel paper PR).

Reconciliation: 93 files = 31 duplicates + 17 keep-with-paper candidates + 6 useful-elsewhere + 19 not useful + 11 slop + 9 crate support. (Verdict buckets in the JSON split the 31 as 29 duplicate-owner candidates + 2 byte-identical duplicates.)

## 7. Fences — what was not run

- **Cargo: NOT RUN for either crate. No exit codes exist to report.** Two independent reasons:
  1. The only local checkout of the pin available to this audit was a researcher-provided clone that failed an execution-risk check; running builds/tests inside it was not permitted, and no other local checkout was used.
  2. For `general_relativity` a run is moot at the pin: its path dependencies resolve to a `code/rust/math/` tree that does not exist at the pin (§2), so the manifest cannot load. This is a **static finding from the manifest + contents listings**, not a cargo result.
  `null_cone_replay` is the tree's only self-contained buildable target (registry deps + lockfile); its recorded results (`verification/rust-results.json`, `native-results.json`, `mutation-results.txt`, `lean-axioms.txt`) are **supplied, not rerun**, and are labelled as such wherever used.
- **Lean: not run.** `lean/8_proofs.lean` was not compiled; its axiom record is the supplied `verification/lean-axioms.txt`.
- **Python verification scripts: not run** (`verification/compare.py`, `mutations.py` were read as text only, if at all).
- **Statement-level equivalence of the 23 divergent duplicate copies: not established.** Identity claims rest on blob SHAs only; divergent copies are labelled divergent, not equivalent.
- **Paper-side claim statuses** (PROVED/CHECKED/OPEN/…) are the ledger's own labels, quoted as **supplied by the paper**; this audit did not re-verify the paper's mathematics or rerun its atlas-side checks (ledger §6.3's runner is itself recorded in the change log as no longer in the tree).
- **Live-main delta:** live main at audit time was `251758ee` (#1967). Researcher A reports `src/physics/relativity` and the ANA-200 folder unchanged between pin and main; this audit independently confirmed the GR root listing count (41 entries) matches at both revisions. The inventory is a **pin** artifact regardless.
- **Collision note:** at audit time the only open PR was #1964 (AlephIR campaign; no ANA-200 paths). A parallel chat is reported to be preparing a paper PR touching `paper.md` / `paper_claim_ledger.md` / `paper_change_log.md` / `lean4/`. This PR touches **only** the two new files under `atlas/ANA-200-SR-GR/code/` and is safe to merge **before or after** that PR; if the paper PR changes claim rows, this crosswalk's claim mapping should be re-checked against it, but no textual conflict is possible (disjoint paths).

## 8. Provenance of this audit's inputs

- Tree listing, sizes, blob SHAs: GitHub contents API at the pin, with every blob SHA independently recomputed from file bytes (93/93 matched).
- Claim mapping (§3.3, §6): Researcher A's parallel paper-side audit, cross-checked here on the headline counts (230 DAG rows; 0 src citations; P01–P16 null mapping) against paper.md/ledger/derivations.json at the pin.
- Per-file counts (lines, pub items, tests, arithmetic markers): mechanical text counts over the pinned bytes; cross-checked against Researcher B's independent inventory on sampled files (agreement on all samples compared).
