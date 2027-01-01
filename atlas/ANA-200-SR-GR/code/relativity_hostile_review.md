> **Orchestrator addendum (2027-01-01):** This review was written against the Developer's draft in the shared audit folder before PR #1971 was visible to the reviewer; PR #1971 ("ANA-200 audit: relativity Rust inventory + code/paper crosswalk", branch `arlo/ana200-relativity-audit`) is in fact OPEN, and this file was added to it as a follow-up commit by the orchestrator. Where the review text below says the PR is "not yet open", read this addendum instead. Count reconciliation: inventory total = 93 files (all three documents agree). The crosswalk's verdict buckets are usefulness buckets (31 duplicate rows / 17 keep-with-paper candidates / 6 useful-elsewhere / 19 not useful / 11 self-labelled slop / 9 crate support = 93). This review's buckets are body-quality buckets (36 substantive / 47 thin / 10 slop = 93). Researcher B's first-pass buckets covered only the 74 .rs files (60 substantive / 3 thin / 11 self-labelled slop). The hostile body-level grading supersedes the crosswalk's §5 "keep-with-paper" list where they conflict: 13 crosswalk verdicts were downgraded in §5 of this review, including 6 of its 7 "genuinely useful un-copied remainder" files, which have near-identical copies the crosswalk missed under `atlas/ANA-200-SR-GR/code/rust/src/null_cone/replay/`.

---

# Hostile Review — `src/physics/relativity` at the pin (ANA-200-SR-GR audit)

**Role:** hostile reviewer. Every "useful" verdict — mine, the researchers', and the
Developer's crosswalk's — was re-demanded against file bodies: *name the specific paper
claim (P01–P29, §12 GR090 rows) or DAG node served, and the specific check performed.*
Anything not verifiable from bodies is downgraded below.

**Pin:** `2137343bb11fb34c401575de9430c2137ffb944f`, tree `src/physics/relativity`,
paper `atlas/ANA-200-SR-GR` (claims P01–P29; §12 GR090; `dag/derivations.json`, 230 rows).
**Method:** local clone at the pin; every one of the 93 files' bodies read or
diffed (see per-file table). Counts generated mechanically from
`git ls-tree -r --name-only <pin> -- src/physics/relativity`.
**Fence — nothing was compiled or run.** This environment has no Rust toolchain
(`cargo: No such file or directory`). All build/test status below is either
(a) a static finding from the tree itself, or (b) labelled **supplied** (recorded
receipts inside the tree, not rerun). Where I say the GR crate "cannot build",
that is (a): its manifest points at a tree that does not exist at the pin.

---

## 1. Headline findings

1. **The GR crate (50 of 93 files) is dead at the pin.** `general_relativity/Cargo.toml`
   lines 13–18 point every path dependency at `../../../../code/rust/math/…`. There is
   **no `code/` tree anywhere in the repository at the pin** (root listing verified);
   the dependency crates live at `src/math/…`. The crate cannot resolve its manifest,
   so none of its 50 files — including its genuinely good exact modules — compiles,
   and none of its ~120 inline tests can run, in this location. Its own Origin lines
   (`code/rust/src/engine/engine_general_relativity/src/…`) show it is a relocated
   copy stranded by the move.
2. **No paper claim or DAG node cites any of these 93 files.** `grep` counts at the
   pin: `physics/relativity` occurs **0** times in `paper.md`, `paper_claim_ledger.md`,
   `dag/derivations.json`, `docs/2_dag.json`, and `paper_rust_reference_map.yaml`
   (the last is 0 bytes — the designated Rust map is empty). Of the 230 DAG rows,
   0 cite any `src/` path. The word `repair` — the paper's core subject, P01–P16 —
   occurs in **zero** `.rs` files in the tree. Whatever this code is for, ANA-200
   as written does not use it.
3. **38 files are (near-)copies of the atlas crate the paper actually cites.**
   Diffed body-by-body against `atlas/ANA-200-SR-GR/code/rust/`: 28 `.rs` files differ
   by **≤8 lines, all of them import-path rewiring** (`use linear_algebra::regge_exact::…`
   vs `use crate::regge_exact::…`); 6 more are byte-identical (`exact_regge/mod.rs`,
   `orientation.rs`, `permute.rs`, `null_cone/characteristic.rs`, `diamond.rs`,
   `replay/source.rs` — counted inside the 28), plus byte-identical copies of
   `tests/rosen_wave.rs`, `src/analytic_tests.rs` (= atlas `tests/unit/null_cone_analytic.rs`),
   both NCR fixtures, the `regge_4d_receipt.json` fixture, and `lean/8_proofs.lean`
   (= atlas `docs/8_proofs.lean`). Two owners, one body of code; the paper cites the
   other one.
4. **Mass-produced padding.** 25 files contain the *same* generic
   `BoundaryRecord<hash>` block — a capacity check `0 < admitted ≤ capacity` with no
   connection to the host module's mathematics (~470 lines of `BoundaryRecord`/
   `BoundaryError` text). 48 files carry an identical comment
   `Mutation Accounting: killed=6, survived=0, …` — the same six killed mutants,
   verbatim, in 48 different files. A receipt that is identical everywhere is a
   stamp, not a measurement; no mutation run over these files is evidenced in the tree.
5. **11 files self-label as slop** (`AUTHORING_QUALITY: human_llm_best_effort_slop`)
   and the label is accurate for the scaffold half of each: a struct holding
   `degree: usize` + `label: String`, a constructor that stores them, and a test
   (`new_and_fence`) asserting the stored values and that a constant string contains
   `"AuthorityEffect None"` — a test that cannot fail unless the constant is edited.
6. **The f64 band is real numerics but is not the paper's arithmetic.** ~16 GR modules
   implement Regge quantities in `f64` (deficits via `acos`, Cayley–Menger via Gaussian
   elimination). They are mostly honest about it in their headers. But the paper's
   claims in that band (P17–P23) are carried by exact atlas artifacts, and the exact
   src engine states in its own `mod.rs`: *"What this module does not evaluate: the
   classical Regge sum Σ A_h ε_h."* Paper eq. (21) is evaluated nowhere in this tree
   in exact form.

## 2. Worst examples (file + line evidence)

**W1 — A "quantum contextuality bridge" that computes nothing.**
`general_relativity/quantum_regge.rs:218-219` declares
`pub bell_chsh_violation_bound: Option<f64>` and `pub is_contextual: Option<bool>`;
the only constructor, `bridge_regge_to_quantum_cech` (line 224), sets both to `None`
for every input (lines 228–229). The section is headed "Regge–Čech Quantum
Contextuality Bridge (RQ-10)". Its test (lines 529–534) asserts `None` for a flat
*and* a curved input — i.e. it tests that the code does nothing, twice. The same
file's `ZeroModeAnalysis.is_diffeo_invariant` is likewise permanently `None`.
No paper claim is served (Two Ships A-20/A-21 live in the atlas crate), and the
check performed is the identity `None == None`.

**W2 — A "scalar curvature density" that ignores its input.**
`general_relativity/curvature_tensor.rs:134-136`: `scalar_curvature_density()`
returns `2.0 * (deficit_angle / hinge_area)` unconditionally. Its own header
derives `R = (2ε/A)·(½ΣU_μν²)`, which equals `2ε/A` only when the bivector is a
unit simple bivector — but the function never reads `self.bivector`, so it returns
the claimed answer for *any* bivector, including a zero or non-simple one. The
doc-comment claim has no corresponding computation; the test at line 279 checks
the value against the same formula used to produce it.

**W3 — A tautological "certified" trace.**
`general_relativity/cosmological_constant.rs:92-141`: `VacuumLambdaTrace::certify`
first checks entrywise `R_ii = Λ·g_ii` with `g_ii = ±1` (`checked_einstein_term`),
then "certifies" the trace `R = dim·Λ`. The trace is an arithmetic consequence of
the entrywise check (each term contributes `Λ·g_ii·g_ii = Λ`), so the second check
can never fail on an input the first accepted. Two checks, one theorem: counting
multiplication by ±1 twice. The file's other half is a self-labelled slop scaffold
whose test asserts a stored label.

*Runners-up:* `schlafli.rs:23` — `verify_schlafli_identity_2d` "verifies" the
Schläfli identity by checking that a triangle's angles (computed by `acos` of the
cosine law) sum to π: a definitional identity of the angle function, not the
variation identity `Σ V dθ = 0` the header states. `hamiltonian_constraint.rs:122`
— boundary vs interior deficit target (π vs 2π) is decided by the heuristic
`incident_tets >= 3`, which is not a boundary test. `ricci_curvature.rs` — header
defines `ℛ(v) = 2Σ_{h⊃v} A_hε_h`; the code distributes `(2/3)A_hε_h` to each of a
hinge's 3 vertices, so per-vertex densities disagree with the file's own formula
by a factor of 3 (the *total* is preserved; the doc is wrong or the code is).
`null_cone_replay/src/finite.rs:111-116` — replay check 35, "divergent unrestricted
cylinder trace", verifies that `Σ_{n≤N} (1/2)^n · 2^n = N`, i.e. `Σ 1 = N`: the
summand is 1 by construction. `null_cone_replay/tests/replay.rs` — asserts the
replay binary's *self-reported* `passed == true` for all 41 rows; the binary is
the only witness to its own checks.

## 3. Per-file verdicts

Verdict key — **SUBSTANTIVE**: real computation over inputs in arithmetic appropriate
to its stated purpose, with at least one non-tautological check (relevance to ANA-200
noted separately; substantive ≠ cited). **THIN**: real but trivial, wrapper, ingredient,
self-report, recorded-receipt, or duplicate-owner code. **SLOP**: scaffold carriers,
constant/`None` records, tautology-only checks, broken configuration, or pure copies
with no independent role. "Dup" = near-identical atlas copy exists (≤8 diff lines).

### 3.1 `general_relativity/` (50 files) — crate cannot build at the pin (§1.1)

| File | Verdict | Evidence |
|---|---|---|
| Cargo.toml | **SLOP** | Lines 13–18: all path deps → nonexistent `code/rust/math/…`; crate dead as placed. |
| lib.rs | THIN | Module registry + `SimplexEdgeCount` (C(n,2) computed two ways, agreed) + cfg(test) fence mod. Real but trivial envelope; declares the scaffolds without distinction beyond one warning line. |
| bi_crossed_product.rs | SUBSTANTIVE | Genuine finite matched-pair/group-table verifier (closure, identity, action axioms over supplied tables). Slop-labelled header is wrong about the body. Serves **no** ANA-200 claim; it is group theory, not relativity. |
| bin/regge_4d.rs | **SLOP** | Real CLI, but a copy of the atlas bin (2 diff lines) inside an unbuildable crate. Dup. |
| causal_dynamical_triangulation.rs | **SLOP** | Self-labelled slop scaffold + `TriangulationCensus`: checks `2E=3F` among three *supplied integers*; no triangulation object exists in the file. CDT in name only. |
| causal_set.rs | SUBSTANTIVE | Exact posets, interval abundances, Benincasa–Dowker 2D action `N−2N₀+4N₁−2N₂` over `engine_homology` posets. No paper claim cites it (P26 is a different statement). |
| cayley_menger.rs | SUBSTANTIVE | Real f64 Cayley–Menger volumes + squared-edge derivatives used by 5 other modules. f64, honestly fenced; carries a BoundaryRecord block. |
| certified_authority_fence.rs | THIN | Test-only governance module: walks manifests asserting `engine_types` unreachable. Real structural logic, zero physics; its ancestor search for `core/types/authority.rs` is written for the crate's *old* home and cannot succeed from this path. |
| certified_dihedral.rs | SUBSTANTIVE | Exact rational dihedral/deficit enclosures via certified `atan`/`sqrt` intervals (`engine_number_theory::certified_angles`); Sylvester PD checks on Grams. The strongest file in the crate. Uncited by the paper. |
| connection.rs | THIN | Slop scaffold + `FaceHolonomy` envelope (signed edge-sum with shape checks — a real small check). |
| cosmological_constant.rs | **SLOP** | Slop scaffold + tautological trace (W3). |
| curvature_tensor.rs | THIN | Real f64 bivector/Riemann components, but see W2: the headline scalar accessor ignores its bivector. |
| dec_laplacian.rs | SUBSTANTIVE | Real f64 DEC: coboundaries, Hodge stars, Δ₀ with kernel/self-adjointness checks. P29 ingredient at best; checks no D²=Δ/index identity. |
| dihedral_angles.rs | SUBSTANTIVE | Real f64 dihedral formulas (tetrahedron via `sin θ = 3Vℓ/2A₁A₂`, 4D hinge angles). |
| dirac_operator_discrete.rs | SUBSTANTIVE | Real f64 simplicial Dirac operator with SU(2) transport and Hermiticity structure. P29 namesake only. |
| discrete_spacetime.rs | THIN | Wrapper: a `SimplicialComplex` + label, delegating everything to `engine_homology`; + BoundaryRecord block. |
| einstein_hilbert_action.rs | THIN | f64 wrapper delegating to `regge_calculus::regge_action_2d`; scaffold constructor sets `value = degree as f64` (line 29, self-labelled "legacy proxy"); envelope is a checked integer sum. |
| exact_regge/action.rs | THIN | Body is substantive exact BigRational proxy work — and a copy (4 diff lines). Dup; also note: empty defect list ⇒ proxy 0 is a *success* (supplied-zero), fenced in its docs. |
| exact_regge/closure.rs | THIN | Copy (2 diff lines). Dup. |
| exact_regge/connection.rs | THIN | Copy (2 diff lines). Dup. |
| exact_regge/manifold.rs | THIN | Copy (4 diff lines). Dup. |
| exact_regge/mod.rs | THIN | Byte-identical copy; hosts the honest "does not evaluate Σ A_h ε_h" fence. Dup. |
| exact_regge/orientation.rs | THIN | Byte-identical copy. Dup. |
| exact_regge/permute.rs | THIN | Byte-identical copy; small permutation helper. Dup. |
| exact_regge/refinement.rs | THIN | Copy (2 diff lines). Dup. |
| exact_regge/simplicity.rs | THIN | Copy (2 diff lines). Dup. |
| exact_regge/sphere.rs | THIN | Copy (2 diff lines). Dup. |
| field_equation.rs | SUBSTANTIVE | Real f64 Regge field-equation residuals ∂S/∂s_e via Schläfli + CM derivatives over `regge_4d`. O01 territory; no enclosure, discharges nothing. |
| gauge_transformation.rs | **SLOP** | Slop scaffold + BoundaryRecord block; no gauge transformation is computed anywhere in the file. |
| hamiltonian_constraint.rs | SUBSTANTIVE | Real f64 WdW-constraint evaluation; but boundary detection is the `incident_tets >= 3` heuristic (line 122). |
| holonomy.rs | THIN | Slop scaffold + `OrthogonalHolonomy` envelope (quarter-turn lattice loop, twice-area — real small check). |
| initial_value_formulation.rs | SUBSTANTIVE | Real f64 ADM slice/slab construction and volumes. |
| loop_quantum_gravity.rs | SUBSTANTIVE | Exact rational flux-tetrahedron geometry (area vectors, closure defect, volume²). Name flatters: no Hilbert space, no LQG dynamics — its header admits this. |
| metric_hinge_transport.rs | SUBSTANTIVE | Exact SO(4,ℚ) hinge transport over certified enclosures; refuses non-rational rotations. P17 *family*; P17's exact rows are not reproduced by any test found. |
| quantum_group_symmetry.rs | THIN | Slop scaffold + SU(2)_k fusion admissibility envelope (triangle/parity/bound — real small check). |
| quantum_regge.rs | THIN | Sections 1–5, 7 are real f64 numerics (Ponzano–Regge asymptotics, path-integral quadrature); §6 is W1's constant-`None` "bridge"; + BoundaryRecord block. Headline-to-body ratio is the problem. |
| regge_4d.rs | SUBSTANTIVE | Real f64 4D triangulation engine (pentachora, hinges, deficits, action) consumed by ricci/field_equation/hamiltonian modules. |
| regge_action.rs | THIN | One real f64 hinge sum + an exact-rational re-implementation of the same formula + BoundaryRecord block ≈ half the file. |
| regge_calculus.rs | SUBSTANTIVE | The crate's f64 core: edge-length metric, angle sums, deficits, 2D action, 3D edge deficits. Note `deficit_at_vertex` applies 2π at boundary vertices too — tests encode the resulting boundary "deficit mass" rather than a π target. |
| regge_deficit_holonomy.rs | SUBSTANTIVE | Exact ℚ/ℤ declared-turn holonomy with d₂d₁ refusal checks; honestly fences that turns are *supplied, not inferred from lengths*. Actively fences against §12 R03's identity. |
| ricci_curvature.rs | THIN | Real f64 vertex-curvature accumulation, but doc/code factor-3 mismatch on ℛ(v) (§2 runners-up); + BoundaryRecord block. |
| scalar_curvature.rs | THIN | Wrapper over `regge_calculus` deficits + `IntegerGaussBonnet` (checks a supplied numerator sum equals `euler·denom` — input-side identity). |
| schlafli.rs | THIN | Mislabeled check (§2 runners-up): angle-sum = π presented as Schläfli verification; plus a generic finite-difference gradient helper. |
| simplicial_dynamics.rs | SUBSTANTIVE | Exact-rational bivector/triad-flux finite model over `linear_algebra`/`engine_lie_theory`. TFQM estate material; no ANA-200 owner. |
| spectral_triple.rs | THIN | Slop scaffold + entrywise anticommutation check for an integer "Dirac" matrix (real small check; no spectrum is computed in the "spectral triple"). |
| spin_connection.rs | THIN | Slop scaffold + `SkewConnectionWitness` (validates skew-symmetry of a supplied integer matrix — real small check, no connection is transported). |
| spin_foam.rs | SUBSTANTIVE | Exact SU(2)₂ recoupling / quantum Racah coefficients in ℚ(√2). Real; serves no ANA-200 claim (O08 explicitly not closed by it, per the ledger). |
| spinor_field.rs | **SLOP** | Slop scaffold + BoundaryRecord block + `WeylDimension` envelope: computes 2^(n/2) and calls it a Weyl-dimension certificate. |
| tetrad_formalism.rs | THIN | Slop scaffold + `MinkowskiLeg` (checks a supplied norm claim against `t²−x²−y²−z²` — real small check; no tetrad appears). |
| fixtures/regge_4d_receipt.json | **SLOP** | Byte-identical copy of the atlas fixture; a recorded receipt, not recomputed here. Dup. |

GR subtotal: **SUBSTANTIVE 17 · THIN 26 · SLOP 7 = 50.**

### 3.2 `null_cone_replay/` (43 files) — standalone crate, registry deps only

This is the tree's healthier crate: a genuine reviewers' replay of Chandrasekaran,
arXiv:2611.34924v1 (citation verified real). Its defects are duplication, self-report
tests, and recorded-not-rerun receipts — not fabrication.

| File | Verdict | Evidence |
|---|---|---|
| Cargo.toml | THIN | Valid standalone manifest (registry deps only). |
| Cargo.lock | THIN | Lockfile; support. |
| LICENSE | THIN | Support; credit file — hold out of any duplicate removal. |
| README.md | THIN | Documents a reproduction path through `verification/reference/` — **that directory does not exist in this tree**; the documented comparison cannot be run as written from this copy. |
| NATIVE_CALCULATIONS.md | THIN | Real results writeup, but directs readers to run commands from `code/rust/sciences/physics/relativity/null_cone_replay` — a path that does not exist at the pin; values are recorded, not rerun. |
| examples/characteristic_cut.rs | THIN | Real example driver; copy of atlas bin (4 diff lines). Dup. |
| examples/null_cone.rs | THIN | Real example driver; copy of atlas bin (8 diff lines). Dup. |
| fixtures/gram_example.json | **SLOP** | Byte-identical copy of atlas fixture. Dup. |
| fixtures/native_cone.json | **SLOP** | Byte-identical copy of atlas fixture. Dup. |
| lean/8_proofs.lean | **SLOP** | Byte-identical copy of atlas `docs/8_proofs.lean` (the copy the ledger cites); inert here — no lakefile in `lean/`, never compiled in this location. Dup. |
| lean/lean-toolchain | THIN | Support pin. |
| src/lib.rs | THIN | Registry of 12 modules + `finite`/`grid` f64 helpers. Note: 5 of the crate's modules are *not* here (see main.rs). |
| src/main.rs | THIN | Replay driver; declares `analytic/finite/geometry/gram/source` as **bin-private** modules — the exact face (incl. P24's Gram audit) is unreachable from the lib and integration tests. Records `passed` flags computed by the checks themselves. |
| src/ads.rs | SUBSTANTIVE | f64 AdS radial solver with independent Sturm-sequence eigenvalue count vs closed-form frequencies. Near-copy of atlas module (8 diff lines). Dup-flagged. |
| src/amplitudes.rs | SUBSTANTIVE | Real Clausen/dilog evaluation with argument reduction. Near-copy. Dup-flagged. |
| src/analytic.rs | SUBSTANTIVE | Bin-only replay checks with genuinely independent evaluations (Euler-reflection dilog vs direct sums). Near-copy of atlas `replay/analytic.rs` (4 diff lines). Dup-flagged. |
| src/analytic_tests.rs | SUBSTANTIVE | Real tests for the analytic face — and byte-identical to atlas `tests/unit/null_cone_analytic.rs`. Dup. |
| src/characteristic.rs | SUBSTANTIVE | Real characteristic evolution (Raychaudhuri hierarchy). Byte-identical to atlas copy. Dup. |
| src/clock.rs | SUBSTANTIVE | Real f64 clock/constraint computations. Near-copy (2 diff lines). Dup-flagged. |
| src/diamond.rs | SUBSTANTIVE | Small but real projected-ensemble computation (ranks, log-partition, entropy). Byte-identical to atlas copy. Dup. |
| src/finite.rs | THIN | Bin-only exact-rational *fixture identities*: some real (Markov bound, gluing mass identity), some tautological by construction (check 35: Σ(1/2)ⁿ2ⁿ = N; check 12: exp-sum between its own trivial bounds). |
| src/focusing.rs | SUBSTANTIVE | Real Simpson-rule sector assembly for radiative focusing. Near-copy (2 diff lines). Dup-flagged. |
| src/geometry.rs | THIN | Bin-only; JT clock (f64) + DeWitt-metric identities verified by polynomial sampling (9 points/axis — a legitimate finite method, honestly argued). Near-copy (4 diff lines). Dup-flagged. |
| src/gluing.rs | SUBSTANTIVE | Real f64 Gaussian gluing with Cholesky positivity at endpoint resolution. Note: **not** the paper's §9.3 two-filling (5.71) experiment — a namesake; that experiment's owner is atlas `bin/boundary_gluing.rs`. Near-copy (2 diff lines). Dup-flagged. |
| src/gram.rs | SUBSTANTIVE | Exact rational Gram/Schur audit over supplied data — P24's finite audit form, honestly scoped (`complete_for_supplied_…`). Near-copy of atlas `replay/gram.rs` (6 diff lines). Dup-flagged. |
| src/jt.rs | SUBSTANTIVE | Real JT clock/dilaton computations. Near-copy (2 diff lines). Dup-flagged. |
| src/plane_wave.rs | SUBSTANTIVE | Real Rosen-coordinate jet/Ricci propagation for Brinkmann waves. Near-copy (2 diff lines). Dup-flagged. |
| src/quantum.rs | SUBSTANTIVE | Real finite matrix calculus for the ordered quantum clock (Hermiticity-gated diagonalization). Near-copy (2 diff lines). Dup-flagged. |
| src/schwarzschild.rs | SUBSTANTIVE | Exact integer-tensor heat-coefficient traces (Kretschmann contraction verified: 48·(r_h/2r³)² = 12r_h²/r⁶ ✓); corner/area chain thereafter is rational transforms of *supplied* constants, as its header admits. Near-copy (2 diff lines). Dup-flagged. |
| src/shear.rs | SUBSTANTIVE | Real smeared-shear Fourier/variance computations. Near-copy (2 diff lines). Dup-flagged. |
| src/source.rs | THIN | SHA-256 + phrase-presence custody check on the source transcription; honestly scoped as attribution, not mathematics. Byte-identical to atlas copy. Dup. |
| tests/native_calculations.rs | SUBSTANTIVE | 22 tests exercising the lib against independent expectations. Near-copy of atlas test (26 diff lines). Dup-flagged. |
| tests/physical_controls.rs | SUBSTANTIVE | The crate's best tests: independent RK4 evolution controls and a *held-out* Gram fixture fed to the binary. Near-copy (2 diff lines). Dup-flagged. |
| tests/replay.rs | THIN | Asserts the binary's self-reported 41/41 `passed` flags and row count — the producer is the only witness (§2 runners-up). Near-copy (4 diff lines). Dup-flagged. |
| tests/rosen_wave.rs | THIN | Real test, byte-identical copy of the atlas test. Dup. |
| verification/compare.py | SUBSTANTIVE | Independent Python recomputation (scipy quadrature, spence) against native results — a real cross-check *as code*; not run here, and its `verification/reference/` input is absent from this tree. |
| verification/mutations.py | SUBSTANTIVE | Real mutation harness (9 targeted operator mutations). Not run here. |
| verification/mutation-results.txt | THIN | Recorded receipt ("Caught …" ×9). **Supplied**, not rerun. |
| verification/native-results.json | THIN | Recorded values. **Supplied.** |
| verification/rust-results.json | THIN | Recorded values. **Supplied.** |
| verification/reference_hashes.json | THIN | Hashes — an index, not a proof of anything beyond byte identity. |
| verification/lean-axioms.txt | THIN | Recorded `#print axioms` output (propext/Quot.sound only). **Supplied**; the Lean file was not compiled here. |
| verification/requirements.txt | THIN | Support. |

NCR subtotal: **SUBSTANTIVE 19 · THIN 21 · SLOP 3 = 43.**

## 4. Refutations — Researcher A (`researcher_a_paper.md`)

Researcher A's paper-side mapping survives hostile checking on every load-bearing
point I could verify from bodies: P01–P16 null mapping (the word `repair` is indeed
absent from every `.rs` in the tree); the paper cites only atlas copies; the
`paper_rust_reference_map.yaml` is empty; `quantum_regge.rs`'s CHSH field is a
permanent `None` asserted `None` in its test (W1 — A found this first and it is
exactly right). Two corrections, both undercounts by A:

- **A understates the duplication.** A calls the shared subtrees "divergent duplicate
  owners" and reports only 2 of 9 exact_regge modules and 2 of 13 null_cone modules
  byte-identical. Body diffing shows the "divergent" copies differ by **≤8 lines of
  import rewiring** — they are the same code, not divergent implementations.
  A's identity count also misses `exact_regge/mod.rs` (byte-identical) and
  `replay/source.rs` (byte-identical). Downgraded: A's "divergent" framing.
- A's verdict on `metric_hinge_transport` ("implements the construction family",
  P17) stands only at family level: no test in the file reproduces P17's stated
  return rows. Any stronger reading is unverifiable from bodies — downgraded to
  *family-level ingredient*, as A itself half-concedes.

## 5. Refutations — Developer draft (`draft/relativity_code_paper_crosswalk.md` + inventory JSON)

The draft is unusually honest about its fences, and its headline (disjoint estates,
atlas copies operative, GR crate unbuildable) is confirmed from bodies. Its
**per-file usefulness verdicts do not survive** in 13 cases:

**Downgrade set 1 — the "genuinely useful un-copied remainder" is copied (6 files).**
Crosswalk §3.2/§5 calls the bin-only face (`main.rs`, `analytic.rs`,
`analytic_tests.rs`, `finite.rs`, `geometry.rs`, `gram.rs`, `source.rs`) "the one
genuinely useful un-copied remainder" with "no atlas copy", and §6 recommendation 4
proposes copying its 17 keep-with-paper files into the atlas crate. False premise:
the crosswalk's own §3.1 comparison table only compared 12 lib modules and missed
`atlas/ANA-200-SR-GR/code/rust/src/null_cone/replay/`, which contains `analytic.rs`,
`finite.rs`, `geometry.rs`, `gram.rs`, `source.rs` — differing from the src copies
by **4, 2, 4, 6, 0 lines respectively** — and `analytic_tests.rs` is byte-identical
to atlas `tests/unit/null_cone_analytic.rs`. Only `main.rs` (a driver the atlas
crate replaces with its own bins) lacks a counterpart. **6 of the 7 keep verdicts
are downgraded to duplicate-owner**; recommendation 4 (copy them in) would create
*third* copies. Consequently §6's "one registration the DAG could legitimately
gain" (gram.rs for P24) is also downgraded: an atlas `replay/gram.rs` already
exists for the DAG to cite or not — the src copy adds nothing.

**Downgrade set 2 — the "slop (self-labelled)" bucket was not body-checked (7 files).**
The crosswalk concedes it "did not independently grade their contents beyond the
header". Body check: `bi_crossed_product.rs` is a substantive finite-group verifier
(downgrade: slop → substantive body, still irrelevant to ANA-200); `connection.rs`,
`holonomy.rs`, `spin_connection.rs`, `tetrad_formalism.rs`,
`quantum_group_symmetry.rs`, `spectral_triple.rs` each contain a real, if small,
exact envelope check behind the scaffold (downgrade: slop → thin). Confirmed slop
in that bucket: `causal_dynamical_triangulation.rs`, `cosmological_constant.rs`,
`gauge_transformation.rs`, `spinor_field.rs`.

**Framing correction (not a file verdict).** Crosswalk §3.1 labels the 23 non-identical
copies "divergent" with "statement-level equivalence UNVERIFIED (no diff-level
comparison was run)". The diff-level comparison has now been run: ≤8 differing lines
per pair, all import paths. The copies are equivalent at body level; the draft's
caution is downgraded and its duplicate-owner verdicts are, if anything, understated.

**What the draft missed entirely:** the BoundaryRecord boilerplate in 25 files and
the identical 48× "Mutation Accounting: killed=6" stamp (§1.4); W2 (curvature
scalar ignoring its bivector); the ricci doc/code factor-3 mismatch; the schlafli
mislabel; the hamiltonian boundary heuristic; the missing `verification/reference/`
directory behind the NCR README's reproduction instructions; and the stale
`code/rust/sciences/…` path inside `NATIVE_CALCULATIONS.md`.

**Draft-downgrade total: 13 file verdicts** (6 keep-with-paper → duplicate-owner;
7 slop-bucket → substantive/thin), plus 1 framing correction (§3.1 equivalence).

## 6. Final counts (reconcile to the tree total)

**Total files in `src/physics/relativity` at the pin: 93** — source:
`git ls-tree -r --name-only 2137343bb… -- src/physics/relativity` (93 entries;
independently matched by Researcher B's inventory, 93 rows, and the Developer
inventory JSON, `file_count` over 93 rows).

| Verdict | GR crate | null_cone_replay | Total |
|---|---:|---:|---:|
| SUBSTANTIVE | 17 | 19 | **36** |
| THIN | 26 | 21 | **47** |
| SLOP | 7 | 3 | **10** |
| **Total** | **50** | **43** | **93** |

**Slop fraction: 10/93 ≈ 11% strict slop; 57/93 ≈ 61% of the tree is thin-or-slop.**
And the strict fraction flatters the tree, for three reasons stated above: (i) all
50 GR files — including its 17 substantive ones — sit in a crate that cannot build
at the pin, so their substance is inert in this location; (ii) 38 files duplicate
the atlas copies the paper actually cites, so even the substantive NCR/exact-Regge
bodies contribute no independent evidence to ANA-200; (iii) zero of the 93 files
are cited by the paper, the ledger, or the DAG. Measured by *what ANA-200 can
actually use from this tree that it does not already own in cited form*, the
useful remainder is: nothing that is not already in the atlas crate — the single
partial exception being the NCR `verification/` evidence package (recorded,
supplied, not rerun) and `main.rs`'s driver, neither of which discharges any
P-claim or O-obligation.

*No files were edited, moved, or deleted by this review. paper.md and the ledger
were not touched.*
