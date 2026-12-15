# Slice C — Code / License Map: 006 Quantum Mechanics and Gravity

`AuthorityEffect: None`. Read-only examination; nothing pushed, merged, or submitted.
Repo: `dbccpage/omega_codex`, via `/opt/hatch/bin/github`, sequential calls only.

## 0. Access fence (429 hard stop)

- Succeeded: `status` (connected), `list-tools`, root listing of
  `atlas/papers/006_quantum_mechanics_and_gravity/`, first-level listings of its
  7 subdirectories, and one second-level listing
  (`000_general_relativity/090_zero_container_relational_spacetime_and_witness_holonomy/`).
  Raw results staged as `_006_listing.json`, `_006_recursive.json` in this directory.
- **GitHub returned 429** on the next sequential call
  (`000_general_relativity/algebraic_quantization_of_gravity_from_the_null_cone/`).
  Per instructions this is a hard stop: no further GitHub requests were made in
  this slice, through any endpoint or at any lower rate.
- Consequently **not fetched by this slice**: contents of any `code/`, `lean4/`,
  `rust/`, `scripts/`, `tools/` directory under 006; `fm/lean/External/`;
  `_ow/uros_ascent_tower/omega_engine_archive-main/` (including its LICENSE /
  manifests); the 006 `LICENSE` / `LICENSE-CODE` file contents.
- The Lambda-060 Rust-port spec was instead read from the locally staged copy
  `~/workspace/qm_gravity_update/sliceB/doc5.md`
  (`ANA000000001-RUST-PORT-Lambda-060-Causal-Set-Rust-Engine.md`, 18,527 B) and its
  parent solution `sliceB/doc4.md`
  (`ANA000000001-SOLUTION-…Causal Set Theory as Sheaf Extension…`, 24,391 B).
  Provenance: supplied/staged by a parallel slice, **not** re-fetched or
  hash-verified by this slice. All spec claims below are labelled accordingly.

## 1. Existing code under `atlas/papers/006_quantum_mechanics_and_gravity/` (list only, sizes)

Root (10 entries): 7 subdirectories + `qc_limits_and_classical_solvers_dag.json`
(13,051 B), `qc_limits_and_classical_solvers_dag.md` (8,116 B),
`qc_limits_hypothesis_register.md` (37,555 B). No root-level code, LICENSE, or
manifest at 006 level in the listing.

First level of each subdirectory (81 files, 38 dirs, 3,934,100 B seen before the
429; deeper levels mostly unlisted, so this is a floor, not a census):

| Subdirectory | Entries | Code-bearing dirs present (contents unlisted — 429) | Notable files (size) |
|---|---|---|---|
| `000_general_relativity/` | 30 | `code/`, `lean4/`, `rust/`, `docs/`, `evidence/`, `ideas/`, `algebraic_quantization_of_gravity_from_the_null_cone/`, `090_…_witness_holonomy/` (has own `code/`, `scripts/`) | `pyproject.toml` 1,977; `requirements-replay.txt` 210; `090_…/LICENSE` 729; `090_…/pyproject.toml` 845; `090_…/verify_deposit.py` 2,961 |
| `001_quantum_waves_exactly_from_classical_action/` | 16 | `code/`, `tools/`, `docs/` | `TEST_READY.md` 8,036; `rspa.2025.0413.pdf` 1,088,169 |
| `004_sign_problem_fermions/` | 8 | `code/`, `lean4/`, `databases/`, `docs/` | `paper.md` 371,627 |
| `005_majorana/` | 11 | `code/`, `lean4/`, `docs/` | `majorana_files_inventory.yaml` 62,675 |
| `006_mub/` | 21 | `code/`, `lean4/`, `kits/`, `mub6/`, `archive/`, `evidence/`, `inventory/`, `quantitative-gap/` | `attribution_and_licenses.md` 29,143 |
| `007_quantum_computing/` | 4 | `code/` | — |
| `010_theory_of_finite_quantum_mechanics/` | 18 | `code/`, `lean4/`, `scripts/`, `tools/`, `docs/` | `LICENSE` 18,656; `LICENSE-CODE` 4,644; `pyproject.toml` 661; `verify_deposit.py` 25,235; `MANIFEST.sha256` 221,015 |

Reading of the map:

- Every sub-paper already carries its own `code/` (and usually `lean4/`); a new
  causal-set core must first check for an existing owner inside
  `000_general_relativity/{code,rust,lean4}` and
  `010_theory_of_finite_quantum_mechanics/{code,lean4}` before adding a parallel
  implementation. That check is **owed** — contents were fenced by the 429.
- No causal-set / Lambda-060-named entry appears at any listed level of 006.
  (Absence at listed levels only; unlisted deeper levels could contain one.)
- Licensing is per-subdirectory, not uniform across 006: `010_…` splits
  `LICENSE` vs `LICENSE-CODE`; `090_…` has its own small `LICENSE` (729 B);
  `006_mub` carries `attribution_and_licenses.md`; other subdirectories show no
  license file at first level.

## 2. `fm/lean/External/` relevance — UNVERIFIED (429 fence)

Not fetched. Locally staged older trees (`discovery_po/work_rebase/current_main/fm/lean/`,
etc.) contain only `Aleph/` + `Aleph.lean` — no `External/` — so the directory is
either newer than those stages or named differently on current main; this slice
cannot distinguish. Conditional relevance, to settle when access resumes:

1. If `External/` holds vendored/imported Lean (poset, order, category, or
   causal-set material), it is a *reuse candidate* for the finite poset layer
   only, subject to (a) its own license, (b) the Aleph boundary (Aleph stays
   independent of Mathlib directly and transitively; external bridges may import
   both, never the reverse), and (c) core-only / no-`sorry` discipline for any
   declaration promoted into a certificate path.
2. If it is a quarantine/import staging area, the causal-set core should not
   depend on it; it should be std-only Rust or Python exact checks (§5), with
   any Lean formalization as a separate, later owner-checked slice.
3. Either way it does not change the license verdict in §4: archive code is
   reimplemented, not copied, regardless of what `External/` contains.

Owed fetch (when the rate limit clears, sequential): `fm/lean/External/`
listing (names/sizes), then only files whose names indicate poset/causal/order
relevance, plus any LICENSE/manifest there.

## 3. ANA000000001-RUST-PORT spec (Lambda-060) — as staged in sliceB

Source: `sliceB/doc5.md` (Rust port, status "Complete", 2026-02-16) +
`sliceB/doc4.md` (Python parent solution). Archive location per task:
`_ow/uros_ascent_tower/omega_engine_archive-main/` — **not** independently
confirmed by this slice (429). Claimed implementation locations inside the
archive: `anomalon_kernel/core/rust/anomalon_core/src/engines/causal_set.rs`
(~980 lines, PyO3) and Python original
`anomalon_kernel/domain/invariants/catkit/causal_set.py` (~950 lines, 51 tests).
Neither file was read by this slice; only the spec documents.

### 3.1 API surface (spec)

Types: `CausalEvent` (label + coords), `CausalSet` (events + relation map),
`GeometricData` (volume, dimension, curvature, chain_length),
`ManifoldLikenessVerdict` (diagnostics + confidence).
Functions: `myrheim_meyer_dimension`, `benincasa_dowker_action`,
`build_geometric_sheaf`, `minkowski_precedes`, `sprinkle_minkowski`,
`random_poset`, `manifold_likeness_test`; methods `precedes`, `interval`,
`longest_chain`, `size`, `relations_in_interval`.
Internals: Lanczos `gamma`, `mm_fraction_to_dimension` (binary-search inversion),
`comb`, xorshift64 `Rng`. No external math dependencies; PyO3 + serde etc. for
the Python binding layer. 32 Rust tests claimed passing in 0.34 s; Python parity
51 tests / 5.16 s. **These are supplied claims, not recomputed here.**

### 3.2 Mathematics (spec, from doc4)

- Causal set = locally finite poset; interval `I(x,y) = {z : x ≼ z ≼ y}`;
  geometric "sheaf" assigns `(V, d, κ, L)` = (interval cardinality, dimension
  estimate, Benincasa–Dowker action, longest chain) per interval, restriction =
  recompute on sub-interval.
- Dimension: primary chain-volume `d ≈ log n / log L` (Brightwell–Gregory);
  secondary Myrheim–Meyer ordering fraction
  `f_d = Γ(d+1)Γ(d/2) / (4Γ(3d/2))`, table f₁=0.5000, f₂=0.2500, f₃=0.1143,
  f₄=0.0500. Doc4 itself flags MM as distorted for finite rectangular boxes
  (observed 0.6–0.8 in 1+1D vs f₂=0.25).
- Benincasa–Dowker action `S_BD = Σ_x Σ_k c_k n_k(x)`, `n_k(x)` = number of
  k-element inclusive intervals with minimum x; 2D coefficients `(2, −2, 1)`,
  4D `(4/3, −8, 16, −64/3, 32/3)`.
- Signal: `sprinkle_minkowski(n, dim, box, seed)` — uniform points, Minkowski
  order. Noise control: `random_poset(n, p, seed)` — random DAG + transitive
  closure.
- Verdict: `is_manifold_like = sheaf_consistent ∧ dim_coherent ∧ curv_coherent`,
  confidence = min of component scores. Claimed discrimination at n=40,
  seed=137: manifold curvature variance ≈12.3, confidence 0.88; noise
  curvature variance ≈474.7, confidence 0.00. Dimension mean ≈1.53 (manifold,
  finite-size suppressed) vs ≈1.35 (noise). Sheaf gluing passed *vacuously* for
  noise; Kan sandwich width 0.0 for both — i.e. in the reported run the actual
  discriminator is curvature variance alone.
- Rust-port simplifications (doc5 §4.1, §11): sheaf descent replaced by inline
  dimension-consistency check (diff < 2.0); Kan sandwich replaced by local
  dimension-deviation proxy on a 15-event subsample; `causal_category()` and
  `all_maximal_intervals()` not ported; seeds not cross-compatible between
  Python (MT19937) and Rust (xorshift64).

### 3.3 Spec weaknesses the reimplementation must not inherit

1. **Floats throughout** (Lanczos gamma, log-ratio dimension, f64 confidence,
   variance thresholds) — incompatible with exact int/rational certificate
   discipline.
2. **Named-but-absent machinery**: "sheaf descent" and "Kan sandwich" in the
   Rust port are proxies (dimension consistency; local deviation). The verdict
   must not claim sheaf/Kan evidence it did not compute. Doc4 §8 already labels
   the adjunction conjectural and the sheaf unification a novel framing.
3. **Vacuous-pass hazard**: sheaf check passes vacuously on noise/small inputs;
   a pass with no substantive restrictions must be `INDETERMINATE`, not pass.
4. **Unstated thresholds**: coherence cutoffs behind `dim_coherent` /
   `curv_coherent` / confidence are not given in either document; the claimed
   12.3 vs 474.7 separation is a single-seed, single-n supplied value.
5. **Box vs diamond**: sprinkling into a rectangular box while MM assumes a
   causal diamond; dimension suppression (1.53 vs 2) is acknowledged but the
   verdict thresholds apparently absorb it silently.

## 4. License verdict

**Verdict: REIMPLEMENT FROM SPEC — do not copy archive code into 006.**

Grounds, with evidence classes kept separate:

- **Unverified (429 fence):** the `_ow/uros_ascent_tower/omega_engine_archive-main/`
  LICENSE/manifests and the 006 target license contents
  (`010_…/LICENSE` 18,656 B, `010_…/LICENSE-CODE` 4,644 B, `090_…/LICENSE`
  729 B, `006_mub/attribution_and_licenses.md` 29,143 B) were not fetched.
  License identity cannot be inferred from file size; this slice does not guess.
- **Known from prior recorded work (different tree, not transferable):** the
  live Moscow operads / `crates_rs` Rust workspace declares
  `PolyForm-Noncommercial-1.0.0`, while standalone Woland manifests declare
  `MIT OR Apache-2.0` (recorded in MEMORY.md; corroborated locally by
  `~/workspace/woland_retinue/rust_archive_mining/{inventory,REPORT}.md`).
  This establishes that archive-adjacent Rust in this estate *can* be
  PolyForm-Noncommercial; it does not establish the `_ow` archive's license.
- **Task rule:** archive-only / PolyForm ⇒ reimplement, not copy. Since the
  archive license is unverified and the plausible worst case is PolyForm,
  the only safe route is clean-room reimplementation from the mathematical
  spec (published estimators: Myrheim–Meyer, Benincasa–Dowker,
  Brightwell–Gregory — facts/algorithms from the literature, cited in doc4/doc5)
  with original code, original thresholds (pre-registered, §5), and no copied
  structure beyond the generic API shape (poset, interval, chain — standard
  causal-set vocabulary).
- The 006 target license must be read before landing anything: if the chosen
  home is `010_…` (split LICENSE/LICENSE-CODE) or `090_…`, its terms govern
  the new code's header; if the home is a subdirectory with no license file,
  that gap is Jeremy's call, not something to paper over.
- Owed fetches when access resumes (sequential): `_ow/…/LICENSE*`,
  `_ow/…/Cargo.toml` / `pyproject.toml` license fields, the three 006 license
  files above, `006_mub/attribution_and_licenses.md` header. If the archive
  turns out permissive *and* Jeremy directs reuse, this verdict can be revised
  with the fetched texts as evidence; until then it stands.

## 5. Implementable finite causal-set core (std-only Rust or Python, exact)

Design goal: every certificate-path quantity is an integer or exact rational;
floats, if used at all for display, never decide a verdict. Both a std-only
Rust crate (no dependencies, `i128` + a small rational type) and a Python
module (`fractions.Fraction`, stdlib only) can implement this identically;
Python first for the check harness, Rust port only if n-scaling demands it
(the archive's own numbers suggest Python is adequate to n≈60, Rust to n≈1000).

### 5.1 Core data and validation (refusals, not silent coercion)

- `Poset { n: usize, le: Vec<BitSet> }` — reflexive-transitive closure stored
  explicitly; input accepted as edge list or relation matrix, then validated:
  reflexivity, antisymmetry (a cycle `a≼b≼a, a≠b` ⇒ refuse `CYCLE`),
  transitivity (either refuse `NOT_TRANSITIVE` or close explicitly and report
  `closed: true` — never silently). Empty and singleton inputs refuse
  `TOO_SMALL` for verdict purposes.
- Operations: `precedes(a,b)`, `interval(a,b) -> BitSet` (empty if ¬a≼b),
  `interval_size`, `longest_chain(a,b)` (exact DP over topological order),
  `relations_in_interval`, `ordering_fraction = R / C(n,2)` as a reduced
  `Fraction` (R = strict relations), `interval_count_histogram`:
  `n_k = #{(x,y): |I(x,y)| = k}` for k = 1..K — the exact input to BD.

### 5.2 Exact estimators (no gamma, no logs in the decision path)

- **Benincasa–Dowker, exact:** with interior counts H_k, 2D bracket `N - 2H_0 + 4H_1 - 2H_2`;
  4D bracket `N - H_0 + 9H_1 - 16H_2 + 8H_3` (not implemented). Overall physical prefactors are separate Terms.
  Per-interval BD values likewise exact; mean/variance over intervals as
  `Fraction`. This is the primary discriminator, per doc4 §7.3.
- **Myrheim–Meyer, exact table:** for integer d, f_d is rational:
  for the implemented ordering fraction R/binomial(n,2): 1, 1/2, 8/35, 1/10; the source's half-sized constants use R/n² asymptotically.
  Report observed ordering fraction and its exact distances `|f_obs − f_d|`
  for d=1..4; nearest-d is a *diagnostic*, never a verdict input on box
  sprinklings (doc4 §9.2 distortion). No Lanczos, no binary-search inversion.
- **Chain-volume dimension bracket, exact:** instead of `log n / log L`,
  report the integer bracket: largest d with `L^d ≤ n` and smallest d with
  `L^d ≥ n` (integer powers, `i128`/big-int safe at stated n bounds), i.e.
  "log-ratio bracket [d_lo, d_hi], not a certified dimension interval" with the missing prefactor `c_d` named as a
  Term. A bracket that excludes the claimed dimension fails coherence;
  a wide bracket is `INDETERMINATE`, not a pass. For L ≤ 1 refuse the bracket. A finite sample cannot guarantee a dimension interval without a calibrated bound on the prefactor and fluctuations.
- **Restriction consistency (honest name, not "sheaf descent"):** for sampled
  sub-intervals, recomputed `(V, bracket, S_BD, L)` vs the restriction of the
  parent record; substantive only when ≥ K non-trivial restriction pairs were
  actually checked (K pre-registered, e.g. 20), else `INDETERMINATE`.
  Local-deviation spread (the doc5 "Kan proxy") may be reported under that
  name; it is not a Kan extension and must not be labelled one.

### 5.3 Generators (deterministic, exact coordinates)

- PRNG: xorshift64 specified from scratch (algorithm is standard; seeds are
  ours, no archive seed compatibility claimed).
- `sprinkle_minkowski(n, dim, seed)`: integer lattice coordinates in
  `[0, M] × [−M/2, M/2]^{d−1}` with M fixed (e.g. 2^20); Minkowski precedence
  by exact integer arithmetic `(Δt)² ≥ Σ(Δxᵢ)² ∧ Δt ≥ 0`. State plainly:
  lattice sprinkling approximates Poisson sprinkling; the approximation is a
  named Term, and a diamond-shaped region variant should be offered alongside
  the box to control the MM/box distortion.
- `random_poset(n, p = a/b, seed)`: edge iff PRNG draw `< a/b` by integer
  comparison; transitive closure; labelled noise control.
- Structured controls: total order (chain), antichain, 2D grid poset,
  diamond, series-parallel mixes — hand-computable expected values.

### 5.4 Verdict (pre-registered thresholds, three-valued)

`MANIFOLD_LIKE | NOT_MANIFOLD_LIKE | INDETERMINATE`, from exact quantities:
curvature-variance bound, dimension-bracket coherence across ≥K intervals,
restriction-consistency count. Thresholds are fixed *before* the seed sweep
that validates them, recorded in the claim ledger with the sweep that supports
them; confidence-as-float is dropped — report the exact margins instead
(e.g. `curv_var = 37/3` vs bound `100`, margin ratio as a Fraction).
Single-seed separation (doc4's 12.3 vs 474.7) is a hypothesis to test across
seeds and n ∈ {20, 40, 80, 160}, not a threshold source.

### 5.5 Controls that can fail + positive detection

Positive detection (must pass):
1. 2D Minkowski sprinkling, n=80, several fixed seeds ⇒ `MANIFOLD_LIKE`,
   dimension bracket contains 2, BD variance under bound.
2. Hand-computed BD/MM/chain values on chain, diamond, antichain, grid —
   exact equality (arithmetic witness, independent of generator).

Negative / falsifying controls (must fail or refuse):
3. `random_poset(n=80, p=3/10)` ⇒ `NOT_MANIFOLD_LIKE` (curvature variance
   over bound) across the seed sweep — if any seed passes, the discriminator
   claim is falsified at that n and must be reported as such.
4. Total order ⇒ dimension bracket = [1,1], not manifold-like-2D;
   antichain ⇒ zero relations, verdict refused/`INDETERMINATE`, never pass.
5. Cyclic input ⇒ refuse `CYCLE`; non-transitive input ⇒ refuse or explicit
   closure flag; empty/singleton ⇒ `TOO_SMALL`.
6. Vacuity control: n small enough that restriction pairs < K ⇒
   `INDETERMINATE` even for a true sprinkling (kills the doc4 vacuous pass).
7. Invariance controls: relabelling events, and transitive reduction vs
   closure of the same poset, leave every exact output bit-identical.
8. Sensitivity: verdict stability reported across the full seed sweep and
   n ladder; a threshold that only works at n=40/seed=137 fails review.
9. Near-miss: sprinkling with a fraction of relations randomly rewired
   (graded corruption 1/20, 1/10, 1/5) — verdict should degrade
   monotonically; non-monotonicity flags a broken discriminator.

Evidence classes, kept separate in the ledger: hand-computed small-poset
values = arithmetic witnesses; seed sweeps = finite empirical checks;
nothing here is a theorem about manifold-likeness, sheaf descent, or the
Hauptvermutung, and the core must not claim otherwise (doc4 §8 calibration
is adopted, its §10 "iff" headline is not).

## 6. Mapping summary (archive spec → finite core)

| Lambda-060 spec item | Finite-core disposition |
|---|---|
| `CausalSet`, `precedes`, `interval`, `longest_chain`, `relations_in_interval` | Reimplement exact, bitsets + validation/refusals (§5.1) |
| `benincasa_dowker_action` (2D/4D) | Reimplement exact rational from interval histogram (§5.2) — primary discriminator |
| `myrheim_meyer_dimension` (hybrid, gamma inversion) | Replace: exact f_d table + distances; diagnostic only (§5.2) |
| Chain-volume `log n / log L` | Replace: exact integer dimension bracket, prefactor as Term (§5.2) |
| `build_geometric_sheaf` / sheaf descent | Rename restriction consistency; vacuity ⇒ `INDETERMINATE` (§5.2) |
| Kan sandwich (proxy in Rust port) | Drop as Kan claim; optional local-deviation diagnostic under its own name |
| `sprinkle_minkowski`, `random_poset` | Reimplement, integer coordinates/PRNG, box + diamond variants (§5.3) |
| `manifold_likeness_test` + float confidence | Replace: three-valued verdict, pre-registered exact thresholds, exact margins (§5.4) |
| PyO3 binding, OmegaEngine routing, `causal_category()` | Out of scope for the core; revisit only after core controls pass |
| Lanczos gamma, float variance | Deleted from decision path |

## 7. Open / owed

1. GitHub 429: re-fetch (sequential, after limit clears) — contents of
   `000_general_relativity/{code,rust,lean4}` and
   `010_theory_of_finite_quantum_mechanics/{code,lean4}` (existing-owner
   check), `fm/lean/External/` listing, `_ow/…` LICENSE/manifests, 006
   license file contents. Until then: license verdict = reimplement (§4),
   `External/` relevance = unverified (§2), 006 code census = floor (§1).
2. Home decision for the new core (which 006 subdirectory / new one) and its
   governing license — Jeremy's call.
3. Threshold pre-registration + seed/n sweep design before any verdict claim.

## Review correction — estimator conventions and evidence
The published Myrheim–Meyer ratio of expectations R/n² has reference values 1/2, 1/4, 4/35, 1/20; the comparable-pair fraction 2R/[n(n−1)] has fixed-size Alexandrov reference values twice those. See S. Surya, *The causal set approach to quantum gravity*, Living Rev. Relativ. 22, 5 (2019), eqs. 14, 17–18, https://doi.org/10.1007/s41114-019-0023-1. For the dimensionless unsmeared 2D BD bracket use N−2H₀+4H₁−2H₂, Hₖ counting intervals with k interior events (e.g. Surya, *Directions in Causal Set Quantum Gravity*, eq. 8). The archived estimator coefficients are not adopted. The previous chain histogram {0:6,1:4,2:1} on four events was impossible (11 pairs > 6); corrected Python computes the actual histogram. The revised Python controls and Lean comment changes are not a fresh full-toolchain receipt. Lean arithmetic does not derive MM or BD, and the uniqueness lemma does not prove descent. No calibrated classifier, causal-set reconstruction, or continuum convergence is established. Existing 000/010 owners and licensing remain open checks before integration; this package remains a scoped review/diagnostic.
