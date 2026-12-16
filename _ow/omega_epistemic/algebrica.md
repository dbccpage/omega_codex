# Execution Prompt: Clean-Room Rust Math Crates from `code/rust/math/algebrica` Topic Syllabus

> **Status:** Draft for review — **do not execute until approved.**  
> **AuthorityEffect:** None.

---

## Copy-Ready Prompt

```markdown
# Objective

Implement clean-room, production-grade Rust libraries and comprehensive test suites in `code/rust/math/` covering the textbook mathematical topics indexed by `code/rust/math/algebrica/` (`315` English entries across `26` directories: `310` substantive mathematical topics across `24` directories, excluding `2` personal essays in `introduction/`, `3` overview pages in `category/`, `103` Italian translations in `IT/`, and `375` SVG illustrations).

Use exact arithmetic (`BigInt`, `BigRational`, exact finite structures) where the mathematics is discrete/algebraic, and explicit real/complex floating-point arithmetic (`f64`, `num_complex::Complex64`, `nalgebra`, `libm`) where the mathematics requires real/analytic computation (calculus, limits, series, differential equations, analytic geometry, continuous probability/statistics).

---

## 1. Worktree & Environment Setup

1. Create a dedicated Git worktree and branch from `main` (e.g., `git worktree add ../omega_codex_algebrica_math -b feat/math-crates-from-textbook-syllabus main`), or if you are already inside an authorized dedicated worktree for this task, verify with `git status` and `git worktree list` that the worktree is clean and isolated from `main`.
2. Before running any `cargo` command, check for active `cargo`/`rustc`/`lake`/`lean` processes across worktrees so at most one heavy build runs on this machine at a time.
3. Work strictly **offline** using only dependencies already present in `code/rust/Cargo.lock`:
   - Runtime deps available offline: `std`, `num-bigint`, `num-rational`, `num-integer`, `num-traits`, `num-complex`, `nalgebra`, `libm`, `thiserror`, `serde`.
   - Dev deps available offline: `proptest`, `approx`, `serde_json`.
   - Do **not** add any crate requiring network download.

---

## 2. Clean-Room & Licensing Boundary (Non-Negotiable)

`code/rust/math/algebrica/` is a third-party CC BY-NC 4.0 Markdown/SVG knowledge base containing prose exposition and zero Rust code.

1. Treat `code/rust/math/algebrica/` **strictly as a read-only topic syllabus** (the list of mathematical concepts, theorem names, and standard textbook operations to cover).
2. **Zero copied expression:** Do **not** copy, translate, or paraphrase prose sentences, worked-example wording, narrative comments, or SVGs from `code/rust/math/algebrica/` into any `.rs` file, docstring, README, or test fixture.
3. Author 100% original Rust APIs, original docstrings, and original mathematically constructed test cases derived from standard textbook definitions and theorems.
4. License every newly promoted crate under the repository's standard math-crate license (`PolyForm-Noncommercial-1.0.0`, matching `code/rust/math/{combinatorics,linear_algebra,number_theory}/Cargo.toml`) unless the user specifies otherwise.
5. Keep `code/rust/math/algebrica/` and `code/rust/_licenses/algebrica/` untouched during this task (do not delete them unless explicitly authorized in a separate instruction).

---

## 3. Architecture, Numeric Separation & Anti-Duplication Rules

Follow `code/rust/ARCHITECTURE.md` and `code/rust/governance/clippy.toml`:

1. **8-Tier Inward Dependency Rule:**
   - All math crates belong to `Tier 1a` (base math) or `Tier 1b` (derived math).
   - `Tier 1a` crates may depend only on `Tier 0` (`core/`) and earlier `Tier 1a` crates (never `Tier 1b+`).
   - `Tier 1b` crates may depend only on `Tier 0`, `Tier 1a`, and earlier `Tier 1b` crates (never `Tier 2+` such as `solvers/`, `functional/`, `sciences/`, `domains/`, `runtime/`).
   - Zero cross-crate `#[path]` or `include!` smuggling.
2. **Exact-vs-Real Isolation:**
   - **Never add `f64` conversions or floating-point tolerances** to existing strictly-exact crates (`engine_number_theory`, `engine_combinatorics`, `engine_finite_probability`, and exact modules of `linear_algebra`).
   - Place all `f64` / `Complex64` real-number math cleanly in dedicated real-math crates (`engine_analysis`, `engine_geometry`, `engine_probability`) or explicitly isolated `real` submodules.
   - Every real-valued API must validate finiteness (`!x.is_finite()` -> typed `Err`) and mathematical domain preconditions (division by zero, negative log/even-root, out-of-range inverse trig, singular matrices, non-positive distribution parameters) via `Result<T, E>`.
   - Every iterative numerical algorithm (root-finding, adaptive quadrature, ODE integration, limit/series estimation, eigen-iteration) must take an explicit tolerance and iteration/step budget and return a structured result carrying its achieved residual/error estimate and iteration count (or a typed `BudgetExceeded` / `NonConvergent` error).
3. **Anti-Duplication Audit First:**
   - Before writing new code, inspect existing modules in `code/rust/math/{combinatorics,number_theory,linear_algebra,finite_probability}/` (e.g., `polynomial.rs`, `polynomial_factorization.rs`, `integer_factorization.rs`, `residue.rs`, `power_series.rs`, `rational.rs`, `exact_field/`, `determinant.rs`, `image_kernel.rs`, `change_basis.rs`, `linear_map.rs`, `similarity.rs`, `hermitian_eigen.rs`, `enumeration.rs`, `cartesian_words.rs`).
   - Reuse and extend existing canonical primitives; do **not** redefine `Rational`, `ExactRat`, `BasicMatrix`, `Polynomial`, `gcd`, or `rref`.
4. **Crate Hygiene & Lints:**
   - Every new `Cargo.toml` must include:
     - `edition = "2021"`, `autoexamples = false`, `autobins = false`, `autotests = false`
     - `[lib] path = "lib.rs"` and `doctest = false`
     - `[lints] workspace = true` (enforcing `non_snake_case`, `non_camel_case_types`, `non_upper_case_globals` = `"deny"`)
   - `#![forbid(unsafe_code)]` at crate root.
   - Zero `unwrap()`, `expect()`, or `panic!()` in non-test library code (use `thiserror` typed errors).
   - Stay within `code/rust/governance/clippy.toml` (`cognitive-complexity-threshold = 15`, `excessive-nesting-threshold = 3`).
   - Declare `AuthorityEffect: None` in crate-level docs (executable math libraries, not formal proofs or authorization gates).

---

## 4. Target Crate Layout & Complete Topic Mapping (310 Substantive Topics)

Promote existing 1-line Lean-mirror placeholder directories in `code/rust/math/` into workspace crates and extend existing canonical crates where topics already belong.

### Existing Crates to Audit & Extend (Only Missing Gaps)

| Target Crate | Directory | Tier | Numeric Regime | Syllabus Folders & Topics Covered |
|---|---|---|---|---|
| `engine_number_theory` | `code/rust/math/number_theory/` | Tier 1a | **Strictly Exact** (`BigInt`/`BigRational`, zero floats) | **`numbers` (exact subset, 11):** `natural-numbers`, `integers`, `rational-numbers`, `types-of-numbers`, `euclidean-division`, `modulo-operator`, `greatest-common-divisor`, `fundamental-theorem-of-arithmetic`, `chinese-remainder-theorem`, `absolute-value` (exact), `irrational-numbers` (algebraic irrationality witnesses, e.g., $\sqrt{n}$ non-square check).<br>**`polynomials` (16):** `monomials`, `binomials`, `trinomials`, `polynomials`, `adding-and-subtracting-polynomials`, `multiplying-polynomials`, `notable-products`, `binomial-theorem`, `polynomial-division`, `synthetic-division`, `completing-the-square`, `factoring-polynomials-ac-method`, `roots-of-a-polynomial`, `vieta-formulas`, `unique-factorization-of-polynomials`, `partial-fraction-decomposition` (exact over $\mathbb{Q}$). *(Audit and build on existing `rational.rs`, `integer_factorization.rs`, `residue.rs`, `polynomial.rs`, `polynomial_factorization.rs`.)* |
| `engine_combinatorics` | `code/rust/math/combinatorics/` | Tier 1a | **Strictly Exact** | **`numbers` (2):** `factorial`, `binomial-coefficient`. *(Verify/extend existing `enumeration.rs` without duplicating.)* |
| `linear_algebra` | `code/rust/math/linear_algebra/` | Tier 1a | **Exact + isolated `real` (`f64`/`Complex64` via `nalgebra`)** | **`vectors-and-matrices` (11):** `vectors`, `matrices`, `linear-combinations`, `linear-maps`, `rank-of-a-matrix`, `determinant-of-a-square-matrix`, `inverse-matrix`, `kernel-and-image-of-a-linear-map`, `change-of-basis-matrix`, `eigenvalues-and-eigenvectors`, `matrix-diagonalization`.<br>**`linear-systems` (6):** `systems-of-linear-equations`, `systems-of-linear-equations-in-two-variables`, `systems-of-linear-equations-in-three-variables`, `gaussian-elimination`, `cramers-rule`, `rouche-capelli-theorem`.<br>**`algebraic-structures` (LA subset, 3):** `vector-spaces`, `subspaces`, `inner-product-spaces`.<br>**`various` (1):** `cosine-similarity` (+ Euclidean distance). *(Audit existing `exact_field/`, `determinant.rs`, `image_kernel.rs`, `change_basis.rs`, `linear_map.rs`, `similarity.rs`, `hermitian_eigen.rs` first; add only missing APIs such as Cramer's rule, explicit Rouché-Capelli witnesses, general real diagonalization, and cosine similarity.)* |

### New Workspace Crates Promoted from Existing `code/rust/math/` Placeholders

| New Crate | Directory | Tier | Numeric Regime | Syllabus Folders & Topics Covered |
|---|---|---|---|---|
| `engine_set_theory` | `code/rust/math/set_theory/` | Tier 1a | **Exact Discrete / Symbolic** | **`sets` (7):** `sets` (finite sets: union, intersection, difference, symmetric difference, power set with budget), `de-morgan-laws`, `cartesian-product`, `inclusion-exclusion-principle`, `cardinality-and-countable-sets`, `cantor-theorem` (finite diagonalization witness), `the-cartesian-coordinate-plane` (coordinate pair & quadrant/distance primitives).<br>**`logic` (4):** `propositional-logic` (AST, valuation, truth tables, tautology/satisfiability, CNF/DNF), `automated-deduction-in-propositional-logic` (resolution, DPLL/tableaux refutation certificates), `first-order-logic` (terms, formulas, free/bound variables, substitution, finite-model evaluation), `automated-deduction-in-first-order-logic` (Robinson unification with occurs-check, Skolemization/clausal normal form, bounded resolution). |
| `engine_algebra` | `code/rust/math/algebra/` | Tier 1a | **Exact (finite algebraic structures) + Real (`f64`/`Complex64` equation & inequality solvers in `real_solvers`)** | **`algebraic-structures` (10):** `groups`, `subgroups`, `cyclic-groups`, `dihedral-groups`, `symmetric-group`, `lagrange-theorem-for-finite-groups` (left/right cosets, index, order divisibility witness), `homomorphisms-and-isomorphisms` (kernel, image, first isomorphism check on finite groups/rings), `rings`, `fields`, `modules` (Cayley-table / finite-carrier axiom verifiers & constructors).<br>**`powers-radicals-logarithms` (4):** `powers`, `radicals`, `logarithms`, `bernoulli-inequality` (exact rational & real witnesses).<br>**`equations` (22):** `equations`, `linear-equations`, `linear-equations-with-parameters`, `equations-with-parameters`, `quadratic-equations`, `incomplete-quadratic-equations`, `quadratic-formula`, `factoring-quadratic-equations`, `geometric-interpretation-quadratic-equations`, `quadratic-equations-with-complex-solutions`, `quadratic-equations-with-parameters`, `binomial-equations`, `trinomial-equations`, `polynomial-equations` (rational root + real/complex companion-matrix / Durand-Kerner / Aberth root finder), `rational-equations`, `irrational-equations`, `absolute-value-equations`, `exponential-equations`, `logarithmic-equations`, `trigonometric-equations`, `homogeneous-trigonometric-equations`, `loss-of-roots` (extraneous/lost-root verification checks).<br>**`inequalities` (14):** `inequalities`, `linear-inequalities`, `quadratic-inequalities`, `geometric-interpretation-quadratic-inequalities`, `polynomial-inequalities`, `rational-inequalities`, `irrational-inequalities`, `inequalities-with-absolute-value`, `exponential-inequalities`, `logarithmic-inequalities`, `trigonometric-inequalities`, `sign-analysis-in-inequalities` (exact/real interval-union solution sets), `systems-of-inequalities`, `loss-of-solutions-in-inequalities`. |
| `engine_geometry` | `code/rust/math/geometry/` | Tier 1a | **Real (`f64`, `libm`)** | **`trigonometry` (18):** `angles-and-angular-measure`, `unit-circle`, `pythagorean-theorem`, `pythagorean-identity`, `right-triangle-trigonometry`, `sine-and-cosine`, `tangent-and-cotangent`, `secant-and-cosecant`, `arcsine-and-arccosine`, `arctangent-and-arccotangent`, `reduction-formulas-and-reference-angles`, `trigonometric-identities`, `law-of-sines`, `law-of-cosines`, `hyperbolic-sine-and-cosine`, `hyperbolic-tangent-and-cotangent`, `hyperbolic-secant-and-cosecant`, `hyperbolic-identities`.<br>**`lines-planes-conic-sections` (9):** `lines`, `vector-and-parametric-equations-of-a-line`, `planes`, `polar-coordinates`, `introduction-to-conics` (general $Ax^2+Bxy+Cy^2+Dx+Ey+F=0$ invariant & discriminant classifier), `circumference`, `parabola`, `ellipse`, `hyperbola` (foci, eccentricity, directrices, asymptotes, intersections, tangents). |
| `engine_analysis` | `code/rust/math/analysis/` | Tier 1b | **Real & Complex (`f64`, `Complex64`, `libm`)** | **`numbers` (real-line subset, 5):** `real-numbers`, `properties-of-real-numbers`, `intervals` (open/closed/half-open/unbounded + set operations), `supremum-and-infimum`, `topology-of-the-real-line` (interior, closure, boundary, limit/isolated points on finite/interval subsets).<br>**`complex-numbers` (12):** `complex-numbers`, `complex-number-operations`, `complex-numbers-trigonometric-form`, `complex-numbers-exponential-form`, `euler-formula`, `de-moivre-theorem`, `complex-powers`, `roots-of-unity`, `complex-logarithm`, `triangle-inequality`, `cauchy-schwarz-inequality`, `complex-number-fundamental-inequalities`.<br>**`functions` (41):** `functions`, `determining-the-domain-of-a-function`, `injective-surjective-and-bijective-functions`, `composite-functions`, `inverse-function`, `transformations-of-functions`, `even-and-odd-functions`, `increasing-and-decreasing-functions`, `convexity-and-concavity-of-functions`, `continuous-functions`, `discontinuities-of-real-functions`, `uniform-continuity`, `analyzing-the-graphs-of-functions`, plus elementary & special real function evaluators (`absolute-value-function`, `sign-function`, `floor-and-ceiling-functions`, `heaviside-function`, `dirichlet-function` [rational-probe], `piecewise-functions`, `polynomial-function`, `rational-functions`, `power-function`, `irrational-functions`, `exponential-function`, `logarithmic-function`, `gaussian-function`, `sigmoid-function`, and real function wrappers for `sine`, `cosine`, `tangent`, `cotangent`, `secant`, `cosecant`, `arcsine`, `arccosine`, `arctangent`, `arccotangent`, `hyperbolic-sine`, `hyperbolic-cosine`, `hyperbolic-tangent`, `hyperbolic-cotangent`).<br>**`limits` (12):** `limits`, `algebra-of-limits`, `theorems-on-limits`, `squeeze-theorem`, `heine-sequential-criterion-for-limits`, `remarkable-limits`, `indeterminate-forms`, `limits-using-taylor-expansions`, `asymptotes`, `hierarchy-of-growth-rates`, `big-o-notation`, `little-o-notation`.<br>**`derivatives` (13):** `derivatives`, `difference-quotient`, `differentiation-rules`, `chain-rule`, `derivative-of-composite-power-functions`, `derivative-of-the-inverse-function`, `higher-order-derivatives`, `partial-derivatives` (gradients, Jacobians, Hessians), `differential-of-a-function`, `points-of-non-differentiability`, `maximum-minimum-and-inflection-points`, `taylor-formula-with-remainder`, `asymptotic-expansion` (implement forward-mode dual numbers & jets + checked central finite differences).<br>**`differential-calculus-theorems` (8):** `intermediate-value-theorem` (bisection/Brent root witness), `weierstrass-theorem` (compact-interval extrema), `fermat-theorem` (stationary point witness), `rolle-theorem`, `lagrange-theorem` (MVT point finder), `cauchy-theorem` (extended MVT witness), `darboux-theorem` (intermediate derivative witness), `hopital-rule`.<br>**`integrals` (25):** `definite-integrals`, `riemann-integrability-criteria` (Darboux upper/lower sum oscillation checks), `fundamental-theorem-of-calculus`, `mean-value-theorem-for-integrals`, `numerical-integration` (midpoint, trapezoid, Simpson, adaptive Simpson, Gauss-Legendre), `improper-integrals`, `convergence-tests-for-improper-integrals`, `indefinite-integrals` & elementary antiderivative/symbolic-expression integrators (`integral-of-rational-functions`, `integral-of-the-exponential-function`, `integral-of-trigonometric-functions`, `integrals-of-irrational-functions`, `integration-by-parts`, `integration-by-substitution`, `trigonometric-substitution-for-integrals`, `the-weierstrass-substitution`, `reduction-formulas-for-integrals`, `integration-strategies`), plus geometric applications (`finding-areas-by-integration`, `arc-length-of-a-curve`, `volumes-from-parallel-cross-sections`, `the-disc-method`, `the-washer-method`, `the-shell-method`, `surface-area-of-revolution`).<br>**`sequences` (11):** `sequences`, `arithmetic-sequence`, `geometric-sequence`, `monotone-sequences`, `convergent-and-divergent-sequences`, `cauchy-sequence`, `superior-and-inferior-limits-of-a-sequence`, `euler-number-limit-sequence`, `techniques-for-computing-limits-of-sequences`, `sequences-of-functions` (pointwise vs uniform convergence max-norm check), `principle-of-mathematical-induction` (finite base+step verifier).<br>**`series` (16):** `series`, `arithmetic-series`, `geometric-series`, `harmonic-series`, `telescoping-series`, `series-with-positive-terms`, `asymptotic-comparison-test`, `ratio-test-for-series-convergence`, `root-test-for-series-convergence`, `integral-test-for-series-convergence`, `leibniz-criterion`, `cauchy-convergence-criterion-series`, `power-series`, `taylor-series`, `fourier-series`, `function-series`.<br>**`differential-equations` (4):** `differential-equations`, `first-order-differential-equations` (Euler, Heun, RK4, adaptive RK45 IVP solvers + residual verification), `separable-differential-equations`, `first-order-linear-differential-equations` (integrating factor $\mu(x)=e^{\int p(x)\,dx}$ + homogeneous/particular affine solution check).<br>**`kinematics` (1):** `velocity` (1D/nD position, displacement, average velocity, instantaneous velocity via derivative/IVP). |
| `engine_probability` | `code/rust/math/probability/` | Tier 1b | **Real (`f64`, `libm`)** *(distinct from exact `engine_finite_probability`)* | **`probability-and-statistics` (24):** `probability`, `discrete-random-variables`, `continuous-random-variables`, `bernoulli-distribution`, `binomial-distribution`, `geometric-distribution`, `hypergeometric-distribution`, `poisson-distribution`, `uniform-distribution`, `normal-distribution`, `standard-normal-z-table`, `gamma-distribution`, `beta-distribution`, `chi-square-distribution`, `student-t-distribution` (PDF/PMF, CDF, survival, quantile/inverse-CDF, mean, variance via Lanczos gamma, erf/erfc, regularized incomplete gamma & beta), `introduction-to-the-mean`, `arithmetic-mean`, `geometric-mean`, `harmonic-mean`, `root-mean-square`, `median-and-quantiles`, `mean-or-expected-value-of-a-random-variable`, `variance`, `variance-and-covariance-of-a-random-variable`. |

### Explicit Non-Code Exclusions (Record in Coverage Ledger)
- `introduction/` (`2` EN): `learning-mathematics`, `mathematical-foundations` -> `N/A (expository essay)`.
- `category/` (`3` EN): `integrals`, `powers-radicals-logarithms`, `trigonometry` -> `N/A (chapter landing page; topics covered in dedicated folders)`.
- `**/IT/*.md` (`103` files) -> `N/A (Italian translations of EN syllabus)`.
- `**/svg/*.svg` (`375` files) -> `N/A (illustrations)`.

---

## 5. Phased Execution Plan (Small, Verified Slices)

Execute sequentially in reviewable slices. Complete compilation, clippy, and all tests for Slice $k$ before starting Slice $k+1$:

- **Slice 0 — Audit & Coverage Ledger:** Inventory existing symbols in `engine_combinatorics`, `engine_number_theory`, `linear_algebra`, and `engine_finite_probability`. Create `code/rust/math/TEXTBOOK_SYLLABUS_COVERAGE.tsv` mapping every one of the `315` EN entries to `(crate, module, symbol_or_exclusion, numeric_regime, test_target)` with zero unmapped entries.
- **Slice 1 — Exact Extensions (`engine_combinatorics`, `engine_number_theory`, `linear_algebra`):** Fill verified gaps in exact number theory, exact polynomials (partial fractions, Vieta, synthetic division, ac-factoring, completing the square), exact/real linear systems (Gaussian elimination, Cramer, Rouché-Capelli), real diagonalization, and cosine similarity. Keep exact modules 100% float-free.
- **Slice 2 — `engine_set_theory` (`sets` + `logic`):** Finite sets, De Morgan, Cartesian product, inclusion-exclusion, cardinality/Cantor diagonalization, propositional logic (truth tables, CNF/DNF, resolution/DPLL certificates), and first-order logic (terms, unification with occurs-check, finite-model evaluation, bounded resolution).
- **Slice 3 — `engine_algebra` (`algebraic-structures`, `powers-radicals-logarithms`, `equations`, `inequalities`):** Finite groups ($C_n, D_n, S_n$, subgroups, cosets, Lagrange witness, homomorphisms/isomorphisms), finite rings/fields/modules, powers/radicals/logarithms/Bernoulli, real/complex/parametric equation solvers with extraneous/lost-root guards, and interval-union inequality solvers + sign charts.
- **Slice 4 — `engine_geometry` (`trigonometry`, `lines-planes-conic-sections`):** Angles, unit circle, trig/inverse-trig/hyperbolic functions & identities, triangle solvers (Law of Sines/Cosines), 2D/3D lines & planes, polar coordinates, and full conic classification & geometry.
- **Slice 5 — `engine_analysis` Part A (`numbers` real-line, `complex-numbers`, `functions`, `limits`, `derivatives`, `differential-calculus-theorems`):** Real intervals, sup/inf, 1D topology, complex arithmetic/polar/exp/log/roots-of-unity/inequalities, elementary & special real functions + graph diagnostics, numerical limits/asymptotes/growth rates, dual-number AD + higher-order jets + partials + Taylor remainder, and constructive witnesses for IVT/Weierstrass/Fermat/Rolle/Lagrange/Cauchy/Darboux/L'Hôpital.
- **Slice 6 — `engine_analysis` Part B (`integrals`, `sequences`, `series`, `differential-equations`, `kinematics`):** Darboux/Riemann sums, numerical quadrature (trapezoid/Simpson/adaptive/Gauss-Legendre), improper integrals, elementary symbolic/antiderivative integrators & geometric applications (areas, arc length, revolution volumes/surface areas), sequences & series + convergence tests + Taylor/Fourier series, ODE solvers (Euler/Heun/RK4/adaptive RK45, separable, first-order linear integrating factor with residual check), and kinematics velocity.
- **Slice 7 — `engine_probability` (`probability-and-statistics`):** Discrete & continuous distributions (PDF/PMF, CDF, quantile, moments, standard normal z-table) using `libm` and verified special functions (Lanczos gamma, erf/erfc, regularized incomplete beta/gamma), plus descriptive statistics (all 4 means, median/quantiles, variance, covariance).
- **Slice 8 — Workspace Integration & Final Verification:** Wire all new crates into `code/rust/Cargo.toml` (`members` + `[workspace.dependencies]`), update `code/rust/Cargo.lock` offline, update `code/rust/math/README.md`, finalize `TEXTBOOK_SYLLABUS_COVERAGE.tsv` (`310/310` implemented + `5/5` meta exclusions), and verify zero workspace regressions.

---

## 6. Test & Verification Bar

Every module must ship falsifying tests (no tautologies, no empty assertions, no skipped tests):

1. **Mathematical Law & Identity Tests:** Group/ring/field axioms, Lagrange divisibility, CRT reconstruction, Vieta's relations, Bezout identity, rank-nullity, $A A^{-1} = I$, $P^{-1} A P = D$, De Morgan's laws, propositional/FOL resolution soundness, trig/hyperbolic identities, Euler's formula & De Moivre, FTC ($\frac{d}{dx}\int_a^x f \approx f$), ODE residual checks ($y' + p(x)y - q(x) \approx 0$) + analytical reference comparisons, PDF integration to $1$ and CDF/quantile inversion round-trips.
2. **Convergence & Accuracy Checks (for `f64` code):** Verify empirical convergence orders (e.g., Simpson $O(h^4)$, RK4 $O(h^4)$, central differences $O(h^2)$) and explicit tolerance bounds.
3. **Property-Based Tests (`proptest`):** Algebraic laws, inequalities (triangle, Cauchy-Schwarz, Bernoulli), polynomial division $p = q d + r$ with $\deg r < \deg d$, set identities, and numerical symmetry/invariance laws.
4. **Mandatory Negative Controls:** Singular matrices, inconsistent & underdetermined linear systems, non-abelian $S_3$ counterexamples, zero denominators, `NaN`/`Inf` rejection, domain refusals ($\ln(-1)$, $\arcsin(2)$, non-positive variance/scale), divergent series/integrals, extraneous/lost-root equation traps, non-differentiable corners ($|x|$ at $0$), and budget-exceeded refusals.
5. **Required Local Commands:**
   - Per slice:
     ```powershell
     cargo test --offline --manifest-path code/rust/Cargo.toml -p <crate>
     cargo clippy --offline --manifest-path code/rust/Cargo.toml -p <crate> --all-targets -- -D warnings
     ```
   - Final workspace check (when no other heavy Cargo/Lake build is active):
     ```powershell
     cargo build --offline --manifest-path code/rust/Cargo.toml --workspace
     ```

---

## 7. Final Report Format

When complete, report:
1. Worktree path, branch name, and base revision.
2. Summary table of created/extended crates, module counts, test counts, and exact `cargo test` / `cargo clippy` commands + exit statuses.
3. Coverage verification from `code/rust/math/TEXTBOOK_SYLLABUS_COVERAGE.tsv` (`310/310` substantive topics mapped to tested symbols; `5` meta entries excluded).
4. Exact-vs-real boundary attestation (confirming zero float additions to `engine_number_theory`, `engine_combinatorics`, and `engine_finite_probability`, and documenting tolerances/budgets for `f64` crates).
5. Claim hygiene envelope: (a) what the tests support, (b) what they do not support (e.g., `f64` numerical checks are finite-precision witnesses, not formal Lean proofs), (c) narrowest defensible claim, (d) next check or downstream integration step.
```
