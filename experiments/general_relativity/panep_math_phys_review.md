# Multi-Lens Technical, Physics, and Architecture Review: `experiments/general_relativity/`

**AuthorityEffect:** `None` (Read-only analytical audit; no code, Lean, Rust, or test artifacts modified)  
**Date:** 2026-11-26  
**Audited Scope:**

- `experiments/general_relativity/speculative/` (`6` Python scripts)
- `experiments/general_relativity/src/gr_l1/` (`91` Python files; `724` functions)
- `experiments/general_relativity/code/` (`4` non-test files + `26` test modules in `code/tests/`)
- `experiments/general_relativity/lean4/` (`7` Lean 4 files)
- `experiments/general_relativity/pyproject.toml` and `experiments/general_relativity/gr_py_refactor.md`
- Rust parity reference: `code/rust/src/omega_general_relativity/` (`48` `.rs` files + `fixtures/regge_4d_receipt.json`)

**Fixed Point (`/code-review`):** `origin/main` (`35edeff58136b1f9ec29797c020443b10e668858`) vs `feat/gr-l1-python-refactor` (`1724386abe464af1789e65ae080b897d35003b5a`; `121` files, `+20,254` lines)

**Quantitative Snapshot (`src/gr_l1/`, `speculative/`, `lean4/`, Rust):**

- `src/gr_l1/`: `91` files, `724` functions (`33` returning `Result`, `186` `raise` statements, `112` public functions annotated with `Any`, `46` functions returning untyped `dict[str, Any]`/`dict[str, object]`, `0` Pydantic v2 wire DTOs).
- Tooling availability & gates: `importlinter` installed = `False`; `speculative/` anti-pattern scan = `4` `AP_PY_002` `MAJOR` findings (`quantum_presheaf.py:185,187,319,579`); `lean4/*.lean` = `0` `sorry`/`axiom`/`admit`/`unsafe` tokens; `code/rust/src/omega_general_relativity/` = `48` `.rs` files (`0` PyO3 / `extern "C"` FFI exports).

---

## Part I — `/panep-math-and-physics-prof`: Physics & Mathematics Review (KWIK / KWIO)

### 1.1 Landau Theoretical Minimum Gate

| Claim Area | 1. INVARIANT (What Actually Holds) | 2. BOUNDARY (Declared Hypotheses & Carrier) | 3. WITNESS (Exact Certificate / Check) | 4. FALSIFIER (Counterexample / Obstruction) |
| --- | --- | --- | --- | --- |
| **Exact Quotient $L^1$ Repair** (`exact_lp.py`, `finite_obstruction.py`) | For finite complex $d_0$ over $\mathbb{Q}$, $\min_\alpha \|\omega - d_0\alpha\|_1 = \max\{\langle \omega, w \rangle : d_0^T w = 0, \|w\|_\infty \le 1\}$ | Finite incidence matrix over exact `Fraction`; bounded feasible LP | Primal $\alpha \in \mathbb{Q}^n$, residual $r = \omega - d_0\alpha$, dual $w$ with $d_0^T w = 0$, $\|w\|_\infty \le 1$, zero gap | Float inputs (`inf`/`nan`), missing dual witness, or $d_1 d_0 \neq 0$ |
| **Lean 4 Leaf Modules** (`lean4/*.lean`) | Elementary identities on $\mathbb{R}^3$, $\mathbb{Q}$, and $\mathbb{N}$ scalars/triples | Hardcoded 3-tuples or scalars; no Mathlib general complex | Lean kernel normalization via `ring` / `norm_num` (`0` `sorry`, `0` custom axioms) | General $n$-simplex complexes, general $k$-forms, arbitrary $6j$ symbols, or $\inf_\alpha \|\omega - d_0\alpha\|_1$ |
| **Hex Lattice Regge Wall** (`alpha_wall.py`, `deficit_hexwall.py`) | On planar hex disk of radius $R \ge 1$, $\sum (6 - k_v) = 6 + 18R$ with interior angle defect; boundary turning sum $= 2\pi$ | Planar equilateral triangle tiling $\{3,6\}$ in $\mathbb{R}^2$ | Explicit hex vertex/triangle enumeration; Gauss-Bonnet closure check | Boundary turning angle $\pi - k\pi/3$ removes linear $18R$ growth; 3D/4D regular simplices do not tile flat space |
| **Wigner $6j$** (`ponzano_regge_6j.py`) | Exact rational Racah evaluation for integer spins with rational prefactor square (`{1 1 1; 1 1 1} = 1/6`) | Integer spins only, rational $\sqrt{\Delta}$ product | Exact `Fraction` single-sum arithmetic (`wigner_6j_exact`) | Half-integer spins or non-square Racah prefactors raise `ValueError`; large-$j$ cosine asymptotics unimplemented |
| **Gauge/SM Exclusion** (`l1_sm_susy_proximity.py`, `high_energy.py`) | Zero triples in enumerated 10-group catalog attain $L^1$ target residual $0$ | Bounded finite 10-group menu; fixed feature weights | Exhaustive `10^3 = 1000` census (`is_sm=False`, `is_susy=False`) | Out-of-menu Lie groups, chiral anomaly cancellation, and experimental fermion masses are unmodeled |
| **Regge-SM / Cosmology** (`speculative/*.py`, `l1_topological_defects.py`) | No continuum GR, QM, or SM invariant is established | Hardcoded constants or 2D / 1-site toy equations | Internal failures documented in §1.3–§1.4 below | `h` off by $5.3 \times 10^4$, `G` off by $1.4 \times 10^{-54}$, circular RGE fit, backwards $U(3)$ loop order |

### 1.2 KWIK — Know What It Knows (Verified Finite Results)

#### A. Lean 4 Formalizations (`experiments/general_relativity/lean4/*.lean`)

All 7 Lean 4 files formalize small, axiom-clean (`0` `sorry`/`axiom`/`admit`/`unsafe`) arithmetic facts on fixed $\mathbb{R}^3$, $\mathbb{Q}$, or $\mathbb{N}$ objects—no general manifolds, simplicial complexes, Lie groups, or asymptotics:

| File | Theorems Established | Actual Carrier & Narrow Scope |
| --- | --- | --- |
| [`GR002.lean`](file:///C:/Users/a343o/source/repos/omega_codex/experiments/general_relativity/lean4/GR002.lean#L1-L7) | Module aggregator (`6` imports) | None |
| [`HodgeDiracSUSY.lean`](file:///C:/Users/a343o/source/repos/omega_codex/experiments/general_relativity/lean4/HodgeDiracSUSY.lean#L10-L38) | `d1_d0_nilpotent` ($d_1(d_0(\alpha)) = 0$); `delta1_is_3_identity` ($\Delta_1 w = 3w$) | Hardcoded linear maps on $\mathbb{R} \times \mathbb{R} \times \mathbb{R}$ (`K_3` triangle) via `ring`. No spacetime SUSY or Dirac operator. |
| [`HodgeSplitC3.lean`](file:///C:/Users/a343o/source/repos/omega_codex/experiments/general_relativity/lean4/HodgeSplitC3.lean#L12-L47) | `e0_split_inflation`, `e1_split_inflation`, `e2_split_inflation` ($R_{\text{split}} = 7/3$ at basis vectors); `nonzero_equal_ratio` | Hardcoded $\mathbb{R}^3$ formulas; `d0` (`L12`) is unused; $7/3$ is checked only at the 3 standard basis points via `norm_num`, not shown to be a supremum over $\mathbb{R}^3 \setminus \{0\}$. |
| [`LinearEnergy.lean`](file:///C:/Users/a343o/source/repos/omega_codex/experiments/general_relativity/lean4/LinearEnergy.lean#L10-L54) | Absolute scaling of $\|\cdot\|_1$ on $\mathbb{R}^3$ and unique zero at $t=0$ for $\lvert t \rvert \Phi$ ($\Phi > 0$) | Does not formalize the quotient infimum $\inf_\alpha \|\omega - d_0\alpha\|_1$. |
| [`PonzanoRegge6j.lean`](file:///C:/Users/a343o/source/repos/omega_codex/experiments/general_relativity/lean4/PonzanoRegge6j.lean#L10-L24) | `racah_sum_is_96` ($-24 + 120 = 96$); `regular_fixture_arithmetic_equals_one_sixth` ($\frac{1}{576}\cdot 96 = \frac{1}{6}$) | Hardcoded constants `z3_term := -24`, `z4_term := 120`, `prefactor := 1/576`. No factorials, Racah summation, triangle rules, or asymptotics. |
| [`ReggeDeficit.lean`](file:///C:/Users/a343o/source/repos/omega_codex/experiments/general_relativity/lean4/ReggeDeficit.lean#L15-L40) | `total_units_formula` ($24 + 18(R-1) = 6 + 18R$ for $R \ge 1$); monotonicity; `(6 + 18R)·π/3` | Natural-number arithmetic; no planar hex mesh vertices/triangles, dihedral angles, or Gauss-Bonnet. |
| [`TopDimensionVanishing.lean`](file:///C:/Users/a343o/source/repos/omega_codex/experiments/general_relativity/lean4/TopDimensionVanishing.lean#L10-L22) | `cochain_dim_zero_above_top` (`k > D -> (if k <= D then 1 else 0) = 0`) | Tautological `if`-unfolding on $\mathbb{N}$; no cochain modules $C^k(K)$. |

#### B. Disciplined / Salvaged Core in `src/gr_l1/`

Modules that accurately report their finite boundaries and explicit non-claims (`AuthorityEffect: None`):

- **Exact finite solvers:** [`exact_lp.py`](file:///C:/Users/a343o/source/repos/omega_codex/experiments/general_relativity/src/gr_l1/domain/solvers/exact_lp.py#L176-L368) runs pure-`Fraction` Bland simplex emitting dual witness $w$ with $d_0^T w = 0$, $\|w\|_\infty \le 1$, and zero duality gap; [`finite_obstruction.py`](file:///C:/Users/a343o/source/repos/omega_codex/experiments/general_relativity/src/gr_l1/domain/solvers/finite_obstruction.py#L195-L269) executes exact `Fraction` Gauss-Jordan classification with a dual period witness; [`network_simplex/boundary.py`](file:///C:/Users/a343o/source/repos/omega_codex/experiments/general_relativity/src/gr_l1/domain/solvers/network_simplex/boundary.py#L107-L140) solves exact integer min-cost flow for $\Phi_1$.
- **Exact combinatorics & epistemic fences:** [`alpha_wall.py`](file:///C:/Users/a343o/source/repos/omega_codex/experiments/general_relativity/src/gr_l1/domain/regge/alpha_wall.py#L57-L85) builds axial hex disks and verifies $\sum(6-k_v) = 6 + 18R$ while explicitly setting `is_qed_theorem: False`, `formula_selected_post_hoc: True`, `wall_selects_formula: False`, `born_rule_derived: False` (`L127-129, 170-173`). [`path_kernel_lift.py`](file:///C:/Users/a343o/source/repos/omega_codex/experiments/general_relativity/src/gr_l1/domain/regge/path_kernel_lift.py#L118-L166) counts exact hex shortest paths $\binom{n}{\min(|x|,|y|,|z|)}$ and flags `born_derived_here: False`, `physical_identifications_proved: False`. [`ponzano_regge_6j.py`](file:///C:/Users/a343o/source/repos/omega_codex/experiments/general_relativity/src/gr_l1/domain/regge/ponzano_regge_6j.py#L30-L67) evaluates exact `Fraction` Racah sums for rational-prefactor integer spins (`{1 1 1; 1 1 1} = 1/6`). [`climb.py`](file:///C:/Users/a343o/source/repos/omega_codex/experiments/general_relativity/src/gr_l1/domain/regge/climb.py#L50-L211) enumerates `SU(2)` triads and verifies $Q^2 = (d_0^* d_0, d_0 d_0^*)$ on $C_3$ with `physical_susy_identification: False`. [`walk.py`](file:///C:/Users/a343o/source/repos/omega_codex/experiments/general_relativity/src/gr_l1/domain/regge/walk.py#L92-L344) records a 5-rung toy arithmetic ledger with explicit `lifts_not_taken`.
- **Simplicial & presheaf mechanics:** [`lorentzian_regge.py`](file:///C:/Users/a343o/source/repos/omega_codex/experiments/general_relativity/src/gr_l1/domain/regge/lorentzian_regge.py#L40-L183) builds downward-closed 4-complexes, integer $\partial_k$ / $\partial_{k-1}\partial_k = 0$, and combinatorial 1->5 Pachner refinement. [`causal_set.py`](file:///C:/Users/a343o/source/repos/omega_codex/experiments/general_relativity/src/gr_l1/domain/presheaf/causal_set.py#L60-L90) enforces poset acyclicity and transitive closure; [`density_matrix.py`](file:///C:/Users/a343o/source/repos/omega_codex/experiments/general_relativity/src/gr_l1/domain/presheaf/density_matrix.py#L89-L130) implements checked trailing-qubit partial trace and trace/entrywise $L^1$ distances.
- **Honest quarantine fences:** [`high_energy.py`](file:///C:/Users/a343o/source/repos/omega_codex/experiments/general_relativity/src/gr_l1/domain/fences/high_energy.py#L46-L149) quarantines 5 high-energy numerological claims as `QUARANTINED_FALSIFIED`; [`cosmological_ads.py`](file:///C:/Users/a343o/source/repos/omega_codex/experiments/general_relativity/src/gr_l1/domain/fences/cosmological_ads.py#L15-L75) rejects unsigned $|\Phi|$ as dark energy; [`horizon_boundary.py`](file:///C:/Users/a343o/source/repos/omega_codex/experiments/general_relativity/src/gr_l1/domain/fences/horizon_boundary.py#L13-L90) shows $\dim H^1 = 0$ on contractible wheel disks; [`l1_sm_susy_proximity.py`](file:///C:/Users/a343o/source/repos/omega_codex/experiments/general_relativity/src/gr_l1/domain/fences/l1_sm_susy_proximity.py#L109-L135) rejects 3-2-1 uniqueness over a 10-group finite menu (`is_sm=False, is_susy=False`).

### 1.3 Hardcoded / Imported Physical Constants & Structural Assumptions

| Imported Constant / Assumption | Source Locations | How Treated / Misrepresented |
| --- | --- | --- |
| `H_SI`, `C_SI`, `G_SI`, `L_PLANCK`, `T_PLANCK = L_PLANCK/C_SI`, `ALPHA_EM = 1/137.036` | [`03_bounty_602_dimensional_reduction.py`](file:///C:/Users/a343o/source/repos/omega_codex/experiments/general_relativity/speculative/03_bounty_602_dimensional_reduction.py#L34-L41) | Circularly reused to recover `C_SI = L_PLANCK/T_PLANCK` while claiming to derive `h, c, G` |
| `QED_ALPHA_INV = 137.035999177` | [`alpha_wall.py`](file:///C:/Users/a343o/source/repos/omega_codex/experiments/general_relativity/src/gr_l1/domain/regge/alpha_wall.py#L12), [`walk.py`](file:///C:/Users/a343o/source/repos/omega_codex/experiments/general_relativity/src/gr_l1/domain/regge/walk.py#L156) | Explicit NIST 2022 reference constant (`is_qed_theorem: False`) |
| `ALPHA_EM_INV_MZ = 127.9`, `alpha_s(M_Z) = 0.118`, `M_Z = 91.2`, `M_PLANCK = 1.22e19` | [`master_l1_derivation.py`](file:///C:/Users/a343o/source/repos/omega_codex/experiments/general_relativity/speculative/master_l1_derivation.py#L7331-L7579) (and duplicate `Topological Constraint...py`) | Both `alpha_em(M_Z)` and `alpha_s(M_Z)` are fit targets solved for `(M_SUSY, M_GUT)`, then printed as `"DERIVED PREDICTIONS"` (`L7572-7579`) |
| `M_GUT = 1.7e16`, `M_SUSY = 800`, `M_Z = 91.1876`, `delta_running = 9.0`, `v = 246` | [`gut_l1_derivation.py`](file:///C:/Users/a343o/source/repos/omega_codex/experiments/general_relativity/speculative/gut_l1_derivation.py#L756-L1283), [`Constraint-Based Selection...py`](file:///C:/Users/a343o/source/repos/omega_codex/experiments/general_relativity/speculative/Constraint-Based%20Selection%20of%20Gauge%20Structure%20from%20L1%20Topology.py#L978-L1993) | Scan-tuned mass scales + hardcoded `+9.0` IR offset to match `137.0` |
| SM/MSSM 1-loop $\beta$-coeffs (`33/5, 1, -3`; `41/10, -19/6, -7`) & $SU(5)$ `k = 5/3` | `gut_l1_derivation.py:766-1178`, `Constraint-Based Selection...py:988-1883`, `master_l1_derivation.py:7348-7858` | Imported from $SU(5)$ GUT / QFT while claiming $SU(5)$ is falsified (`execute_39`) |
| `immirzi_gamma = 0.274066` | [`monte_carlo.py`](file:///C:/Users/a343o/source/repos/omega_codex/experiments/general_relativity/src/gr_l1/domain/regge/monte_carlo.py#L151), [`l1_regge.py`](file:///C:/Users/a343o/source/repos/omega_codex/experiments/general_relativity/src/gr_l1/application/regge/l1_regge.py#L78), [`l1_topological_defects.py`](file:///C:/Users/a343o/source/repos/omega_codex/experiments/general_relativity/src/gr_l1/application/fences/l1_topological_defects.py#L194) | Imported LQG black-hole entropy parameter; un-derived |
| `d = 4`, signature `(-,+,+,+)` | [`lorentzian_regge.py`](file:///C:/Users/a343o/source/repos/omega_codex/experiments/general_relativity/src/gr_l1/domain/regge/lorentzian_regge.py#L114-L277), [`cauchy_sandwich.py`](file:///C:/Users/a343o/source/repos/omega_codex/experiments/general_relativity/src/gr_l1/domain/regge/cauchy_sandwich.py#L75) | Hardcoded ambient $\mathbb{R}^{1,3}$ embedding and `eta = [-1,1,1,1]` |
| `Lambda ~ 1e-122`, $4\pi^3 + \pi^2 + \pi$ | `master_l1_derivation.py:10506-10510`, `alpha_wall.py:30-32` | Explicit comment placeholder (`Lambda`) and flagged post-hoc numerology (`alpha`) |

### 1.4 Failures, Circularities & Hand-Waved Derivations

#### A. All 6 Files in `experiments/general_relativity/speculative/`

1. **[`03_bounty_602_dimensional_reduction.py`](file:///C:/Users/a343o/source/repos/omega_codex/experiments/general_relativity/speculative/03_bounty_602_dimensional_reduction.py#L61-L225):**
   - *Dimensional & magnitude failures (`L63-80`):* `h = alpha * lattice_spacing**2 / tick_duration` has dimensions $L^2 T^{-1}$ (missing mass $M$), returning `3.5359e-29` vs `H_SI = 6.6261e-34` (off by factor `5.336e4`). `G = alpha * lattice_spacing**2 * c / (2*pi)` has dimensions $L^3 T^{-1}$ (off by $M^{-1} T^{-1}$), returning `9.0955e-65` vs `G_SI = 6.6743e-11` (off by `1.363e-54`—54 orders of magnitude).
   - *Tautology (`L83-107, 207-225`):* Never checks `h == H_SI` or `G == G_SI`; `c = L_PLANCK/T_PLANCK` holds because `L39` sets `T_PLANCK = L_PLANCK/C_SI`; `check_planck_consistency` evaluates the algebraic identity $1 = 1$; claims `"2 DOF (one scale + one alpha)"` while taking 3 inputs `(l, t, alpha)`.
2. **[`master_l1_derivation.py`](file:///C:/Users/a343o/source/repos/omega_codex/experiments/general_relativity/speculative/master_l1_derivation.py) (`10,643` lines) & [`Topological Constraint on the Electromagnetic Coupling Scale from a Discrete L1 Obstruction.py`](file:///C:/Users/a343o/source/repos/omega_codex/experiments/general_relativity/speculative/Topological%20Constraint%20on%20the%20Electromagnetic%20Coupling%20Scale%20from%20a%20Discrete%20L1%20Obstruction.py) (`10,649` lines):**
   - *Byte-duplicate pair:* Identical except for a 6-line disclaimer docstring at `L8-13` of the second file.
   - *Dead-code indentation bug (`L14-7286`):* In 26 of the 36 `execute_*` functions (`execute_00_01_wave_sim` through `execute_25_01_observer_stability`, excepting `execute_00_paper_000_single_obstruction` at `L52`), the call invoking the inner driver (`simulate_l1_advanced()`, `run_experiment()`, `main()`) is indented 8 spaces inside the nested function itself (`L48, 168, ..., 7286`). Running the script prints 26 banners while executing zero computation or checks for the first 7,286 lines.
   - *Circular RGE selection (`execute_26`, `L7289-7633`):* Fits `ln(M_SUSY/M_Z)` directly to experimental `alpha_s(M_Z) = 0.118` (`L7558`), sets `scale_defect = 0.0` for all SM survivors (`L7430`), hardcodes `if r[0] == "SUSY-G3H2D0"` (`L7525`), prints fit targets back as `"DERIVED PREDICTIONS"`, and misstates $D = 1 - 9/\pi^2 \approx 0.088109$ as `0.08883` (`L7322-7323`).
   - *Beta discrepancy (`execute_30`, `L7846-7858`):* Prints 1-Higgs SM `(4.1, -19/6, -7.0)` then calculates 2HDM `(4.2, -3.0)` with arithmetic comment error `# = -19/6 + 4 + 1/3` (which would be `+7/6`).
   - *`a = 3/pi` hand-wave & contradiction (`execute_32`, `L7970-10034`):* Restricts `S^1` to `[-pi/6, pi/6]` by dividing a DFT eigenvalue cell `[-pi/3, pi/3]` by vertex degree `2` (conflating spectral domain with spatial graph degree, `L8083-8110`), picks `cos(theta)` ad hoc (`L8174-8185`), and applies Haar invariance on a non-subgroup arc. Lines `8270-8310` show $a(N) = \operatorname{sinc}(\pi/(2N))$ is strictly *increasing* in $N$, yet `L8359` asserts `N=3 = argmax a(N)`.
   - *Reversed $U(3)$ loop product & wrong $D$ (`execute_33`, `L10037-10128`):* Evaluates `T31' @ T23' @ T12' = (V3 L V1†)(V2 L V3†)(V1 L V2†)` (wrong order; passes only because `L = a*I_3` commutes; a non-scalar diagonal `L` gives discrepancy `0.1517`), samples 6-DOF `SO(3)*T^3` instead of 9-DOF $U(3)$ (`L10059-10070`), and equates $1 - (3/\pi)^6 = 0.241722$ with `1 - (3/pi)^2` (`L10126`).
   - *2D plane vs 3+1D cosmology (`execute_34`, `L10130-10599`):* Extrapolates flat planar $\{3,6\}$ triangulation to 3+1D flatness, inflation, dark matter, and placeholder $\Lambda \sim 10^{-122}$ (`L10507`), failing in 3D/4D where regular simplices cannot tile flat Euclidean space ($2\pi/\arccos(1/3) \approx 5.104$, $2\pi/\arccos(1/4) \approx 4.767$).
3. **[`gut_l1_derivation.py`](file:///C:/Users/a343o/source/repos/omega_codex/experiments/general_relativity/speculative/gut_l1_derivation.py) (`1,424` lines) & [`Constraint-Based Selection of Gauge Structure from L1 Topology.py`](file:///C:/Users/a343o/source/repos/omega_codex/experiments/general_relativity/speculative/Constraint-Based%20Selection%20of%20Gauge%20Structure%20from%20L1%20Topology.py) (`2,562` lines):**
   - *Cross-file contradiction on $a(N)$:* `execute_36` (`gut_l1_derivation.py:179-233`, `Constraint-Based Selection...py:365-420`) defines $a(N) = \operatorname{sinc}(\pi(N-2)/(2N))$ (the interior half-angle explicitly rejected in `master_l1_derivation.py:8137-8141`) to force $a(5) < a(3)$ and reject $SU(5)/SO(10)/E_6$ (`execute_39`).
   - *Group-theory & axiom errors (`execute_35, 37, 38`):* `Constraint-Based Selection...py:223-256` imposes mutually inconsistent axioms `(A1)/(A3)/(A4)` (`Z(S) = U(1)^3` is abelian), then swaps in a table filter `center == "Z_3" and simple and dim == 3` (`L311-315`); `L525, 626, 678-679` misidentifies $U(N)/U(1)$ as $SU(N)$ rather than $PSU(N) = SU(N)/\mathbb{Z}_N$. `gut_l1_derivation.py:71` falsely asserts abelian gauge fields have zero holonomy; `L76-85` asserts tracelessness implies $\det(T) = 1$; `L376-400` falsely claims $\det(U) \neq 1$ breaks $|\psi_L|^2 + |\psi_R|^2$.
   - *Coupling, formatting, and arithmetic defects (`execute_40..48`):* `execute_40` discards discrepant $1/\alpha_2 = 30.265 \neq 1/\alpha_3 = 25.536$ (`L662-715`) and equates them by fiat; `execute_41` prints unprefixed `{alpha_em_inv:.4f}` strings (`L1063-1113`) and conflicts with `execute_43e` (`N_h=1` vs `N_h=2` beta coefficients); `execute_43b/c/d` substitute prose for Dirac Brillouin-zone checks and conflate one $SU(2)$ doublet's `(H^+, H^0)` with MSSM's `H_u, H_d`; `execute_44` (`L1878-1881`) miscomputes `Tr(Y^2) = 10/3` (actually `3`) and `Tr(T_3^2) = 2` (actually `3/2`); `execute_47/48` relabels $1/\alpha_i > 0$ at 3 scales as causal-set consistency.
4. **[`quantum_presheaf.py`](file:///C:/Users/a343o/source/repos/omega_codex/experiments/general_relativity/speculative/quantum_presheaf.py) (`914` lines):**
   - Imports missing `anomalon_kernel.*` (`L53-58`); circularly hardcodes Born weights $|T|^2$ (`L394`) and Sorkin $I_3 = 0$ identity (`L429-434, 875`); computes $\|\delta^0\|$ instead of Čech $H^1$ (`L484-546`); caps local Hilbert dimension at $2^3 = 8$ (`L207`) and truncates top-left $d \times d$ blocks using `Tr(rho_a rho_b)` as amplitude (`L804-808`).

#### B. Defects in `src/gr_l1/`

- **Regge & Wheeler-DeWitt (`domain/regge/`, `application/regge/`):**
  - [`l1_regge.py`](file:///C:/Users/a343o/source/repos/omega_codex/experiments/general_relativity/src/gr_l1/application/regge/l1_regge.py#L37-L101): Uses `A_eq = I` in `linprog` (`L53-58`), pinning $x = |\epsilon|$ with zero optimization freedom; applies `"hinge_areas"` to 3D Regge calculus where hinges are 1D edges; uses un-derived scalar $A(\epsilon + \gamma^{-1}\sin\epsilon)$.
  - [`monte_carlo.py`](file:///C:/Users/a343o/source/repos/omega_codex/experiments/general_relativity/src/gr_l1/domain/regge/monte_carlo.py#L182-L293): Samples decoupled 1-site integers $k_i \in \{3..8\}$ without triangulation topology, then marks `status = "SOLVED"` and `certificate.is_valid = True` once `n_steps >= 3*n_hinges` despite setting `equilibrium_assertion = "NOT_CERTIFIED_BUDGET_HEURISTIC_ONLY"` (`L241`).
  - [`wdw_constraint.py`](file:///C:/Users/a343o/source/repos/omega_codex/experiments/general_relativity/src/gr_l1/application/regge/wdw_constraint.py#L57-L303): Uses positive-definite `sum(p_e^2) - R(v)` omitting $1/\sqrt{q}$ and the conformal trace term $-(\mathrm{Tr}\,\pi)^2/2$ (`L123-127, 208-209`); sets momentum constraint to raw $p_e$ quotiented by $\mathrm{im}(d_0)$ (`L99-106, 214-222`) instead of covariant divergence $D_j \pi^j_i = 0$; decouples `d_joint = [d_0; 0]` (`L146, 263`); double-counts `2 * sum(eps * l)` across vertex stars (`L57-84`) with hardcoded `dual_volume = 1.0`; lacks Poisson/Dirac constraint algebra.
  - [`lorentzian_regge.py`](file:///C:/Users/a343o/source/repos/omega_codex/experiments/general_relativity/src/gr_l1/domain/regge/lorentzian_regge.py#L194-L277) & [`cauchy_sandwich.py`](file:///C:/Users/a343o/source/repos/omega_codex/experiments/general_relativity/src/gr_l1/domain/regge/cauchy_sandwich.py#L170-L223): Embedded in global flat Minkowski $\mathbb{R}^{1,3}$; omits Lorentzian dihedral/boost angles and Regge equations of motion; uses scalar `d_2 omega = 0` proxy for $SO(3,1)$ Bianchi; `apply_lapse_shift_variation` returns `d_1 beta` (in $\mathrm{im}(d_1)$ by construction); `build_sandwich_wdw_constraint_cochain` injects constants `(0.5, -0.25)`.
  - [`bianchi.py`](file:///C:/Users/a343o/source/repos/omega_codex/experiments/general_relativity/src/gr_l1/domain/regge/bianchi.py#L15-L53): Requires ambient flat $\mathbb{R}^3$ coordinates and evaluates linearized abelian $\sum \epsilon_e \hat{e} = 0$ rather than exact $SO(3)/SO(3,1)$ holonomy closure $\prod R_e = I$.
  - [`ponzano_regge.py`](file:///C:/Users/a343o/source/repos/omega_codex/experiments/general_relativity/src/gr_l1/domain/regge/ponzano_regge.py#L92-L143): Never implements $\cos(S_R + \pi/4)/\sqrt{12\pi V}$ asymptotics; `verify_regge_action_lipschitz_bound` holds angles fixed (evaluating Holder's inequality, not Schläfli's variation inside the Cayley-Menger positive-volume cone).
  - [`deficit_hexwall.py`](file:///C:/Users/a343o/source/repos/omega_codex/experiments/general_relativity/src/gr_l1/domain/regge/deficit_hexwall.py#L27-L58): Applies interior $2\pi - k\pi/3$ formula to boundary vertices, manufacturing linear defect growth that collapses to $2\pi$ under boundary turning angle $\pi - k\pi/3$.
- **Presheaf & Holonomy (`domain/presheaf/`, `domain/cochain/holonomy.py`):**
  - [`density_matrix.py`](file:///C:/Users/a343o/source/repos/omega_codex/experiments/general_relativity/src/gr_l1/domain/presheaf/density_matrix.py#L23-L27) omits $\rho = \rho^\dagger \ge 0$, $\mathrm{Tr}(\rho)=1$ checks; [`quantum_presheaf.py`](file:///C:/Users/a343o/source/repos/omega_codex/experiments/general_relativity/src/gr_l1/domain/presheaf/quantum_presheaf.py#L49,L153-L172) keeps the $2^3$ cap, equates $H^1$ with $\|\delta^0\|$, and swallows restriction `Err` as `0.0` (`L161-163`); [`decoherence.py`](file:///C:/Users/a343o/source/repos/omega_codex/experiments/general_relativity/src/gr_l1/domain/presheaf/decoherence.py#L46-L114) scales amplitude pairs by `initial_state.entry(0, 0)` (vanishing on $|1\rangle\langle 1|$), truncates subblocks, and retains the circular Sorkin $I_3 = 0$ test.
  - [`holonomy.py`](file:///C:/Users/a343o/source/repos/omega_codex/experiments/general_relativity/src/gr_l1/domain/cochain/holonomy.py#L128-L164): Inherits reversed product `t31_p @ t23_p @ t12_p`, 6-DOF `SO(3)*T^3` sampler, and `1 - alpha^6` mismatch from `master_l1_derivation.py`.
- **Fences, Pipelines, Solvers & DDA:**
  - [`l1_topological_defects.py`](file:///C:/Users/a343o/source/repos/omega_codex/experiments/general_relativity/src/gr_l1/application/fences/l1_topological_defects.py#L55-L227): Hardcodes `phi_1 = 1.0` (`L55`) inside `evaluate_c3_hodge_split_inflation`; runs uncertified float LP to claim `"is_pure_topological_derivation": True`, `"Z_3 spectral mode L1 defect hierarchy"`, and `"Dark energy as irreducible mean L1 residual"` (`L173-221`) with unverified `lean4_proof_witness` strings—contradicting [`cosmological_ads.py`](file:///C:/Users/a343o/source/repos/omega_codex/experiments/general_relativity/src/gr_l1/domain/fences/cosmological_ads.py#L29).
  - [`l1_sm_susy_proximity.py`](file:///C:/Users/a343o/source/repos/omega_codex/experiments/general_relativity/src/gr_l1/domain/fences/l1_sm_susy_proximity.py#L190-L199) sets triangle `even_dim=3, odd_dim=3` (hollow $C^0 \oplus C^1$), conflicting with [`hodge_dirac_susy.py`](file:///C:/Users/a343o/source/repos/omega_codex/experiments/general_relativity/src/gr_l1/domain/fences/hodge_dirac_susy.py#L94-L115) (`n_even=4, n_edge=3`, Witten index `1`).
  - [`causal_regge_cdt.py`](file:///C:/Users/a343o/source/repos/omega_codex/experiments/general_relativity/src/gr_l1/domain/fences/causal_regge_cdt.py#L23-L111) injects synthetic potential $\lambda(k-6)^2$ rather than a foliation transfer matrix.
  - [`higgs_certificate.py`](file:///C:/Users/a343o/source/repos/omega_codex/experiments/general_relativity/src/gr_l1/application/pipelines/higgs_certificate.py#L22-L73), [`pure_diagnostics.py`](file:///C:/Users/a343o/source/repos/omega_codex/experiments/general_relativity/src/gr_l1/application/pipelines/pure_diagnostics.py#L14-L56), [`linear_energy_obstruction.py`](file:///C:/Users/a343o/source/repos/omega_codex/experiments/general_relativity/src/gr_l1/domain/fences/linear_energy_obstruction.py#L66-L67), and [`claim_vs_reality_plots.py`](file:///C:/Users/a343o/source/repos/omega_codex/experiments/general_relativity/src/gr_l1/entrypoints/claim_vs_reality_plots.py#L18-L176) fit `|phi|` to `linspace(0.1, 5.0, 50)` or plot hardcoded constants (`[1.0, 1.0, 0.9856]`, `[246.0, 1.0, 246.0]`) without running any cochain/LP pipeline.
  - [`cascade_solver.py`](file:///C:/Users/a343o/source/repos/omega_codex/experiments/general_relativity/src/gr_l1/application/dda/cascade_solver.py#L177-L338) rebinds `self.network` in `attach_normal_cell` without updating `self.dda_engine.network`; [`engine.py`](file:///C:/Users/a343o/source/repos/omega_codex/experiments/general_relativity/src/gr_l1/application/dda/engine.py#L256-L355) uses stale sequential curls and mutates `self.network` back out of sync; [`router.py`](file:///C:/Users/a343o/source/repos/omega_codex/experiments/general_relativity/src/gr_l1/application/dda/router.py#L48-L74) omits $d_1 d_0 = 0$ checks; [`growth_iterator.py`](file:///C:/Users/a343o/source/repos/omega_codex/experiments/general_relativity/src/gr_l1/application/dda/growth_iterator.py#L98-L144) applies norm-preserving midpoint subdivision (`|u-m|+|m-v|=|u-v|`) and reports `steps=1000` on early break.

### 1.5 KWIO — Know What It Owes Mathematics and Physics

#### What the Code Still Owes Mathematics

1. **Non-trivial Lean 4 formalization:** Formalize arbitrary finite simplicial complexes $(C_\bullet, \partial_\bullet)$, exact quotient norm $\Phi_1([\omega]) = \inf_{\alpha} \|\omega - d_0\alpha\|_1$, general Racah $6j$ symmetry/identities, planar vs boundary Gauss-Bonnet, and Čech $H^1 = \ker(\delta^1)/\mathrm{im}(\delta^0)$—replacing the current 3-tuple/scalar arithmetic files.
2. **Intrinsic simplicial geometry & holonomy:** Compute exact Cayley-Menger areas/volumes, Euclidean and Lorentzian dihedral/boost angles inside non-degenerate simplex cones, exact non-abelian $SO(3)/SO(3,1)$ holonomy closure $\prod R_e = I$ (`O(epsilon^2)` included), and explicit Ponzano-Regge large-$j$ asymptotic error bounds.
3. **Presheaf & cohomological repair:** Index tensor factors by causal-past event subsets (removing the $2^3$ cap), enforce $\rho = \rho^\dagger \ge 0$ and $\mathrm{Tr}(\rho)=1$, compute true $\check{H}^1$ without swallowing `Err`, replace rank-1 `rho[0,0]` weighting with $\mathrm{Tr}(C_a \rho_{\mathrm{init}} C_b^\dagger)$, and fix the reversed $U(3)$ product in `holonomy.py`.
4. **Consistent Dual-Witness Certification & Bug Repair:** Wire [`exact_lp.py`](file:///C:/Users/a343o/source/repos/omega_codex/experiments/general_relativity/src/gr_l1/domain/solvers/exact_lp.py) into `DualCertifiedL1Solver`, `DdaCascadeRouter`, and `l1_topological_defects.py`; remove the vacuous `A_eq = I` LP in `l1_regge.py`; remove the hardcoded `phi_1 = 1.0` in `l1_topological_defects.py:55`; fix `CascadeSolver`/`DDAEngine` state desync and `growth_iterator.py` step accounting.

#### What the Code Still Owes Physics

1. **Ab-initio constants & unification scales:** Every dimensional or SM/QFT quantity (`h, c, G`, `alpha = 1/137.036`, `gamma_BI`, `M_GUT`, `M_SUSY`, `M_Z`, `v = 246 GeV`, $\beta$-coefficients, $\Lambda$) is imported, circularly inverted, or fit-tuned. None is derived from $L^1$ combinatorics.
2. **Genuine GR constraint dynamics & continuum limit:** Missing exact 4D Lorentzian Regge equations of motion, indefinite DeWitt supermetric $G_{ijkl}$, covariant divergence momentum constraint, Dirac hypersurface deformation algebra $\{H_\perp, H_\perp\} = D$, and triangulation-refinement convergence bounds toward smooth spacetime.
3. **Quantum & Standard Model structure:** The Born rule ($|T|^2$, Sorkin $I_3 = 0$), chiral SM gauge representations, anomaly cancellation, $N_g = 3$ generations, and Higgs electroweak symmetry breaking are assumed, tautologically checked, or conflated in prose—not derived.
4. **Observer Quarantine & No-Container Relativity:** `bianchi.py`, `lorentzian_regge.py`, `cauchy_sandwich.py`, and `presheaf/` depend on global $\mathbb{R}^3$ / $\mathbb{R}^{1,3}$ coordinate containers and unindexed global Hilbert/state assignments rather than observer-indexed pairings $\langle E, \rho \rangle_O$ and intrinsic edge-length relations.

---

## Part II — `/techne-code-python-principal-developer`: Architecture, Engineering, Rust Parity & Extensions

### 2.1 What Is Wrong (Contract, Architecture, ROP & Parity Gaps)

1. **Anemic Dicts & Missing Wire DTOs (`RULE_DDD_PROFESSIONAL_STANDARDS_001`):**
   - `46` functions return raw `dict[str, Any]` / `dict[str, object]` across `domain/fences/`, `application/fences/`, `application/pipelines/`, and `application/solvers/network_lp.py`.
   - `0` Pydantic v2 schemas (`BaseModel` with `ConfigDict(strict=True, extra="forbid", frozen=True)`) exist. JSON deserializers in [`regge_4d_receipt.py`](file:///C:/Users/a343o/source/repos/omega_codex/experiments/general_relativity/src/gr_l1/infrastructure/rust_bridge/regge_4d_receipt.py#L158-L178) cast raw fields with `bool(...)` and `int(...)`, coercing string `"false"` to `True` and boolean `True` to `1`.
2. **Clean Architecture & Aggregate Boundaries (`RULE_CLEAN_ARCH_INWARD_001`):**
   - [`domain/ports.py`](file:///C:/Users/a343o/source/repos/omega_codex/experiments/general_relativity/src/gr_l1/domain/ports.py#L13-L29) (`TraceSink`, `ExactQuotientPort`) has `0` implementers or callers (`ExactQuotientPort` returns `-> Any`).
   - [`pyproject.toml`](file:///C:/Users/a343o/source/repos/omega_codex/experiments/general_relativity/pyproject.toml#L45-L58) omits `sympy` from `domain` forbidden modules (`presentation.py:13` imports `sympy` in `domain/`) and omits `application -> infrastructure/entrypoints` contracts; `importlinter` is not installed.
   - `domain/fences/` lacks `__init__.py` (implicit namespace package).
   - No `CascadeAggregate`: `CascadeSolver` and `DDAEngine` hold un-synchronized mutable `network` references (`cascade_solver.py:177` vs `engine.py:355`).
   - Dead exports & duplication: [`hodge_primal_dual.py`](file:///C:/Users/a343o/source/repos/omega_codex/experiments/general_relativity/src/gr_l1/domain/solvers/hodge_primal_dual.py#L145-L186) exports 8 `NotImplementedError` stubs; `dual_witness.py` and `degree2_dual_witness.py` share ~95% duplicated code; `legacy_quarantine/solver.py:199,224` maintains an unused import-time `_SOLVER_REGISTRY`.
3. **Partial ROP & Unhandled Failure Paths (`RULE_ROP_RESULT_MONAD_001`):**
   - Only `33` of `724` functions return `Result` (`8` modules import `gr_l1.domain.result`), vs `186` `raise` statements, `4` production `raise AssertionError` calls ([`finite_obstruction.py:214-236`](file:///C:/Users/a343o/source/repos/omega_codex/experiments/general_relativity/src/gr_l1/domain/solvers/finite_obstruction.py#L214-L236)), `float("nan")` sentinels (`hodge_split_c3.py:44,63`), and silent LP failures (`network_lp.py:90-101`).
   - [`exact_lp.py`](file:///C:/Users/a343o/source/repos/omega_codex/experiments/general_relativity/src/gr_l1/domain/solvers/exact_lp.py#L71-L105,L276-L283) accepts floats, lets `Fraction(float("inf"))` raise uncaught `OverflowError`, runs an unbounded `while True:` simplex loop, and raises `RuntimeError` inside `solve_exact_l1_quotient_checked`.
   - [`phi_l1_lp.py`](file:///C:/Users/a343o/source/repos/omega_codex/experiments/general_relativity/src/gr_l1/application/solvers/phi_l1_lp.py#L80-L85) catches `ValueError` from `DivergenceFreeDual.create(...)` and silently bypasses validation via direct constructor instantiation.
4. **Rust PROD Parity & FFI Seam (`RULE_FFI_RESULT_PARITY_001`, `RULE_FFI_SEAM_ISOLATION_001`):**
   - [`code/rust/src/omega_general_relativity/`](file:///C:/Users/a343o/source/repos/omega_codex/code/rust/src/omega_general_relativity/src/lib.rs) contains `48` `.rs` files (`exact_regge/` over `BigRational`, `cayley_menger`, `certified_dihedral`, `hamiltonian_constraint`, `spin_foam`, etc., plus `src/bin/regge_4d.rs`), yet `Cargo.toml` defines `0` `pyo3` / `cdylib` / `extern "C"` exports.
   - [`regge_4d_receipt.py`](file:///C:/Users/a343o/source/repos/omega_codex/experiments/general_relativity/src/gr_l1/infrastructure/rust_bridge/regge_4d_receipt.py#L189-L207) reads one static checked-in JSON fixture, casts `Fraction(1, 576)` to `float` (`tol=1e-12`), and ignores `closed_s4`, `refinement`, `holonomy_identity`, and `manufactured_bound_*` checks. (Rust also retains dead scaffold symbols `BoundaryError_c462cb37` in `lib.rs:18-20` and `BoundaryRecordf0704ae3` in `bin/regge_4d.rs:369-450`.)
5. **Packaging, Entrypoints & Artifact Hygiene:**
   - [`pyproject.toml`](file:///C:/Users/a343o/source/repos/omega_codex/experiments/general_relativity/pyproject.toml#L10) declares only `numpy` (omitting runtime dependencies `scipy`, `sympy`, `matplotlib`) and has no `uv.lock`.
   - [`code/run_notebook.ps1`](file:///C:/Users/a343o/source/repos/omega_codex/experiments/general_relativity/code/run_notebook.ps1#L4) invokes nonexistent `code/run_notebook.py`; [`entrypoints/run_notebook.py`](file:///C:/Users/a343o/source/repos/omega_codex/experiments/general_relativity/src/gr_l1/entrypoints/run_notebook.py#L16-L36) targets nonexistent `jupyter_notebooks/reviewer_constraint_closure_l1.ipynb` via `exec()` + `except Exception`; [`code/README.md`](file:///C:/Users/a343o/source/repos/omega_codex/experiments/general_relativity/code/README.md) documents deleted flat files; `code/higgs_pure_linear_certificate.json` and `code/latest_dda_trace.json` remain as untracked artifacts; [`archive/speculative_frozen/README.md`](file:///C:/Users/a343o/source/repos/omega_codex/experiments/general_relativity/archive/speculative_frozen/README.md#L9-L12) cites 4 nonexistent filenames.

### 2.2 What Can Be Improved & Extended

| Priority | Improvement / Extension | Concrete Engineering & Math Action |
| --- | --- | --- |
| **P0** | **Wire exact rational dual verification everywhere** | Implement `ExactQuotientPort` in `exact_lp.py`; route `DualCertifiedL1Solver`, `DdaCascadeRouter`, and `l1_topological_defects.py` through exact `Fraction` polish/verification; delete duplicated `degree2_dual_witness.py`; remove `phi_l1_lp.py` validation bypass. |
| **P0** | **Synchronize DDA state via `CascadeAggregate`** | Replace split mutable `network` state across `CascadeSolver` and `DDAEngine` with one `CascadeAggregate` returning `Result` transitions; validate `move_type`; enforce monotone `gamma2` descent; fix `growth_iterator.py` step count. |
| **P0** | **Replace fake certificates & broken fences** | Rewire `higgs_certificate.py`, `pure_diagnostics.py`, and `claim_vs_reality_plots.py` to evaluate actual `solve_exact_l1_quotient_checked` trajectories; remove `phi_1 = 1.0` hardcoding and bogus `lean4_proof_witness` / `"Dark energy"` labels in `l1_topological_defects.py`. |
| **P1** | **Add Pydantic v2 DTOs & converge on ROP** | Introduce strict Pydantic v2 DTOs at `regge_4d_receipt.py` and `trace_recorder.py` (`TraceSink.emit`, atomic temp+rename, injectable clock); convert `AssertionError`/`RuntimeError` and `dict[str, Any]` returns into frozen Value Objects + `Result[T, DomainError]`; reject floats and bound iterations in `exact_lp.py`. |
| **P1** | **Establish live Rust `exact_regge` parity** | Build a PyO3 crate (`omega_gr_py`) or typed CLI runner over `cargo run --bin regge_4d` verifying all fields (`orthogonal_pentatope`, `closed_s4`, `refinement`, `holonomy_identity`) in exact `Fraction` arithmetic. |
| **P2** | **Clean packaging & archive hygiene** | Declare `scipy`/`sympy`/`matplotlib` (or extras) in `pyproject.toml`, generate `uv.lock`, install/run `import-linter`, add `domain/fences/__init__.py`, remove `NotImplementedError` stubs in `hodge_primal_dual.py`, repair `archive/speculative_frozen/README.md` + `code/README.md`, replace `run_notebook.py` with `nbclient` or remove broken scripts. |
| **P2** | **Physics & Lean extensions** | Add intrinsic 4D Lorentzian Cayley-Menger dihedral/boost solver, exact $SO(3)/SO(3,1)$ matrix holonomy closure, event-indexed presheaf restrictions + true Čech $H^1$, and non-trivial Lean 4 finite simplicial complex proofs. |

### 2.3 Principal-Developer `EvidenceReceipt` Summary

```text
authority_effect:      "None"
sys_executable:        py -3.12 (Python 3.12.10, win32)
packaging_root:        experiments/general_relativity/pyproject.toml
git_head_reviewed:     1724386abe464af1789e65ae080b897d35003b5a (clean worktree feat/gr-l1-python-refactor)
gates_run_prior_step:  ruff(src)=PASS, ruff(tests)=PASS, mypy(91 files)=PASS, exact_eq=PASS, ap_audit=0, tqg=26/0, pytest=314/314
gates_run_this_audit:  ast_metrics=PASS(91 files/724 funcs/33 Result/186 raise/112 Any), speculative_ap=4 MAJOR, lean4_scan=0 sorry/axiom
unavailable_gates:     importlinter (not installed), markdownlint-cli (check status in Step 2), live cargo test omega_general_relativity (not executed here)
open_obligations:      [unverified_claim, missing_oracle, type_precision_loss, anti_pattern_detected, packaging_mismatch, architectural_smell, invariant_not_reexecutable]
```

---

## Part III — `/omega-old-man-red-team`: Adversarial Audit (`AuditFindingV1`)

### 3.1 Refined Dual-Witness & Seven Science Gates Snapshot

- **Primal-only float64 LPs with zero dual witness:** `application/dda/router.py:14-37,72-74` (misnamed `phi1_exact`), `application/solvers/degree_generic_residual.py:84-105,207-209`, `application/solvers/network_lp.py:90-101`, `application/fences/l1_topological_defects.py:132-141`, `infrastructure/legacy_quarantine/regge_susy_saturation_solver.py:38-46`.
- **Float64 dual LPs with loose/tautological checks:** `application/solvers/dual_witness.py:141-170` & `degree2_dual_witness.py:142-170` (`res_ok` checks `residual` against its own defining expression; `check_atol = max(1e-7, self.tol * 10)` admits $5 \times 10^4\times$ tolerance violations); `application/solvers/phi_l1_lp.py:80-85` bypasses `DivergenceFreeDual.create`.
- **Exact rational dual-certified modules:** `domain/solvers/exact_lp.py` (unused by `application/`!), `domain/solvers/finite_obstruction.py`, `domain/solvers/network_simplex/boundary.py` (integer flow without post-solve verification).

### 3.2 `AuditFindingV1` Records

```yaml
- finding_id: "OMC-GR-2026-11-26-01"
  gate: "claim_to_code_parity"
  severity: "BLOCKER"
  blocking: true
  evidence_refs:
    - "experiments/general_relativity/src/gr_l1/application/fences/l1_topological_defects.py:55-58"
    - "experiments/general_relativity/src/gr_l1/application/fences/l1_topological_defects.py:121-227"
    - "experiments/general_relativity/src/gr_l1/domain/fences/cosmological_ads.py:29"
  counterexample: "evaluate_c3_hodge_split_inflation([0.0, 2.0, 0.0]) returns hardcoded phi_1=1.0; derive_cosmological_constant_residual([6,6,6,6]) flips negative eps_6/s_6 via abs() and emits 'Dark energy' with unverified lean4_proof_witness."
  reproducer: "py -3.12 -c \"from gr_l1.application.fences.l1_topological_defects import evaluate_c3_hodge_split_inflation; print(evaluate_c3_hodge_split_inflation([0.0, 2.0, 0.0]))\""
  required_repair: "Compute phi_1 via solve_exact_l1_quotient_checked, remove fabricated lean4_proof_witness literals, and align dark-energy claims with cosmological_ads.py."
  authority_effect: "None"

- finding_id: "OMC-GR-2026-11-26-02"
  gate: "algorithmic_state_integrity"
  severity: "BLOCKER"
  blocking: true
  evidence_refs:
    - "experiments/general_relativity/src/gr_l1/application/dda/cascade_solver.py:177-182"
    - "experiments/general_relativity/src/gr_l1/application/dda/cascade_solver.py:329-338"
    - "experiments/general_relativity/src/gr_l1/application/dda/engine.py:355"
  counterexample: "attach_normal_cell rebinds self.network with the new 2-cell while self.dda_engine.network keeps the hollow network; step_dda('multi_cycle_l1') on a hollow 3-cycle still sees phi1=3.0 instead of 0.0."
  reproducer: "Construct CascadeSolver on hollow 3-cycle K3 with omega=(1,1,1) and inspect cascade_solver.dda_engine.network.faces after attach_normal_cell."
  required_repair: "Unify network state in one CascadeAggregate shared by CascadeSolver and DDAEngine and add a regression assertion checking dda_engine.network.faces parity."
  authority_effect: "None"

- finding_id: "OMC-GR-2026-11-26-03"
  gate: "dual_witness_certification"
  severity: "BLOCKER"
  blocking: true
  evidence_refs:
    - "experiments/general_relativity/src/gr_l1/application/solvers/dual_witness.py:141-170"
    - "experiments/general_relativity/src/gr_l1/application/solvers/degree2_dual_witness.py:142-170"
    - "experiments/general_relativity/src/gr_l1/application/solvers/exact_lp.py"
  counterexample: "res_ok compares residual against omega_vec - d0 @ alpha_opt (its defining line); check_atol=max(1e-7, tol*10) certifies is_certified=True when caller requested tol=1e-12 and ||d^T w||_inf = 5e-8."
  reproducer: "Call DualCertifiedL1Solver(tol=1e-12) on an ill-conditioned system with dual divergence 5e-8."
  required_repair: "Enforce caller tol strictly, remove tautological res_ok, and route exact rational problems through exact_lp.py + verify_exact_dual_witness."
  authority_effect: "None"

- finding_id: "OMC-GR-2026-11-26-04"
  gate: "synthetic_curve_detection"
  severity: "BLOCKER"
  blocking: true
  evidence_refs:
    - "experiments/general_relativity/src/gr_l1/application/pipelines/higgs_certificate.py:22-73"
    - "experiments/general_relativity/src/gr_l1/application/pipelines/pure_diagnostics.py:14-56"
    - "experiments/general_relativity/src/gr_l1/entrypoints/claim_vs_reality_plots.py:18-176"
  counterexample: "Even if pure_l1_energy is mutated to phi**4 - phi**2, generate_certificate() and claim_vs_reality_plots.py still report r2_linear=1.0 and hardcoded '[1.0, 1.0, 0.9856]'."
  reproducer: "Inspect lines 22-38 of higgs_certificate.py: energies_pure = np.abs(np.linspace(0.1, 5.0, 50))."
  required_repair: "Evaluate energy rays via solve_exact_l1_quotient_checked(t * omega_0, d0) and pass measured data to plotting entrypoints."
  authority_effect: "None"

- finding_id: "OMC-GR-2026-11-26-05"
  gate: "fail_closed_attestation"
  severity: "BLOCKER"
  blocking: true
  evidence_refs:
    - "experiments/general_relativity/src/gr_l1/infrastructure/legacy_quarantine/regge_susy_saturation_solver.py:155-171"
    - "experiments/general_relativity/src/gr_l1/infrastructure/legacy_quarantine/solver.py:178-196"
  counterexample: "SolverOutput(status='OBSTRUCTED', certificate=SolverCertificate(..., is_valid=True, certificate_hash='bad')) passes BaseSolver.verify_output and receives authority_effect='FactOnly'."
  reproducer: "Pass tampered SolverOutput to BaseSolver().verify_output(output)."
  required_repair: "Recompute SHA-256 witness digests fail-closed, deny validity when status != 'SOLVED', and set authority_effect='None'."
  authority_effect: "None"

- finding_id: "OMC-GR-2026-11-26-06"
  gate: "dimensional_and_mathematical_soundness"
  severity: "BLOCKER"
  blocking: true
  evidence_refs:
    - "experiments/general_relativity/speculative/03_bounty_602_dimensional_reduction.py:63-80"
    - "experiments/general_relativity/speculative/master_l1_derivation.py:14-7286,7331-7579,10099-10128"
    - "experiments/general_relativity/src/gr_l1/domain/cochain/holonomy.py:159-164"
  counterexample: "03_bounty_602 yields h=3.54e-29 (5.3e4x error) and G=9.10e-65 (1.4e-54x error); holonomy.py applies reversed loop product t31_p @ t23_p @ t12_p (non-scalar error 0.1517); master_l1_derivation skips 26/36 execute_* bodies."
  reproducer: "py -3.12 experiments/general_relativity/speculative/03_bounty_602_dimensional_reduction.py"
  required_repair: "Archive/remove broken speculative scripts with honest readme tags; fix U(3) matrix multiplication order in holonomy.py to t12_p @ t23_p @ t31_p and add diagonal-link nonabelian test."
  authority_effect: "None"

- finding_id: "OMC-GR-2026-11-26-07"
  gate: "carrier_and_type_hygiene"
  severity: "MAJOR"
  blocking: true
  evidence_refs:
    - "experiments/general_relativity/src/gr_l1/infrastructure/rust_bridge/regge_4d_receipt.py:158-207"
  counterexample: "JSON string 'false' for closure/volume_conserved coerces via bool('false') -> True; JSON true for vertices coerces via int(True) -> 1; parity compares float casts on 1 scalar only."
  reproducer: "Pass {'closure': 'false', ...} to load_and_verify_regge_4d_receipt."
  required_repair: "Validate JSON via strict Pydantic v2 schema or exact type(v) is bool/int guards; compare exact Fraction Cayley-Menger determinant and invoke live Rust binary/PyO3."
  authority_effect: "None"

- finding_id: "OMC-GR-2026-11-26-08"
  gate: "exact_vs_float_and_rop_totality"
  severity: "MAJOR"
  blocking: true
  evidence_refs:
    - "experiments/general_relativity/src/gr_l1/domain/solvers/exact_lp.py:71-106,276-283"
  counterexample: "solve_exact_l1_quotient_checked([float('inf')], [[1]]) raises uncaught OverflowError bypassing Result[ExactL1Result, DomainError]."
  reproducer: "py -3.12 -c \"from gr_l1.domain.solvers.exact_lp import solve_exact_l1_quotient_checked; solve_exact_l1_quotient_checked([float('inf')], [[1]])\""
  required_repair: "Reject float inputs or convert non-finite floats into Err(DomainError), bound simplex iterations, and convert RuntimeError at L282 to Err."
  authority_effect: "None"

- finding_id: "OMC-GR-2026-11-26-09"
  gate: "silent_failure_and_validation_bypass"
  severity: "MAJOR"
  blocking: true
  evidence_refs:
    - "experiments/general_relativity/src/gr_l1/application/solvers/network_lp.py:90-101,199,211"
    - "experiments/general_relativity/src/gr_l1/application/solvers/phi_l1_lp.py:80-85"
    - "experiments/general_relativity/src/gr_l1/domain/presheaf/quantum_presheaf.py:161-163"
    - "experiments/general_relativity/src/gr_l1/domain/presheaf/decoherence.py:70-84"
  counterexample: "_solve_l1_lp returns zero potentials on failure; vector_residual_after_gauge_fix raises StopIteration on {}; phi_l1_lp bypasses DivergenceFreeDual validation; coboundary_norm skips Err edges; decoherence vanishes on |1><1|."
  reproducer: "vector_residual_after_gauge_fix(net, {}) or decoherence.interference on initial_state=|1><1|."
  required_repair: "Propagate Err(DomainError) on LP/restriction failures, remove DivergenceFreeDual bypass, and compute Tr(C_a rho C_b^dagger) in decoherence.py."
  authority_effect: "None"

- finding_id: "OMC-GR-2026-11-26-10"
  gate: "adm_and_lp_model_fidelity"
  severity: "MAJOR"
  blocking: false
  evidence_refs:
    - "experiments/general_relativity/src/gr_l1/application/regge/l1_regge.py:53-58"
    - "experiments/general_relativity/src/gr_l1/application/regge/wdw_constraint.py:57-127,208-263"
    - "experiments/general_relativity/src/gr_l1/domain/regge/monte_carlo.py:182-293"
    - "experiments/general_relativity/src/gr_l1/domain/regge/ponzano_regge.py:92-122"
  counterexample: "l1_regge uses A_eq=I (0-DOF feasible point); wdw_constraint omits conformal -Tr(pi)^2/2, double-counts vertex curvature, and leaves H_perp decoupled from alpha; monte_carlo sets status='SOLVED' at 3*n_hinges."
  reproducer: "Inspect l1_regge.py:53-58 and wdw_constraint.py:146,263."
  required_repair: "Rename/quarantine heuristic placeholders accurately, enforce genuine constraint equations, and rename MCMC status when convergence diagnostics are absent."
  authority_effect: "None"

- finding_id: "OMC-GR-2026-11-26-11"
  gate: "dda_and_boundary_invariants"
  severity: "MAJOR"
  blocking: false
  evidence_refs:
    - "experiments/general_relativity/src/gr_l1/application/dda/engine.py:256-310"
    - "experiments/general_relativity/src/gr_l1/application/dda/growth_iterator.py:98-144"
    - "experiments/general_relativity/src/gr_l1/application/dda/router.py:48-74"
  counterexample: "step_dda(move_type='bogus') returns valid DDAStepCert; midpoint subdivision leaves L1 norm constant yet returns steps=max_steps on early exit; compute_hodge_components skips d1 @ d0 == 0."
  reproducer: "CellGrowthIterator().iterate(triangle_poset, np.array([1.0, 0.0, -1.0]))"
  required_repair: "Reject invalid move_type, fix steps=step+1, assert d1 @ d0 == 0, and guard curl descent monotonicity."
  authority_effect: "None"

- finding_id: "OMC-GR-2026-11-26-12"
  gate: "packaging_and_entrypoint_hygiene"
  severity: "MAJOR"
  blocking: false
  evidence_refs:
    - "experiments/general_relativity/pyproject.toml:10"
    - "experiments/general_relativity/src/gr_l1/entrypoints/run_notebook.py:16-36"
    - "experiments/general_relativity/code/run_notebook.ps1:4"
    - "experiments/general_relativity/archive/speculative_frozen/README.md:9-12"
  counterexample: "pyproject.toml omits scipy/sympy/matplotlib; run_notebook.ps1 targets missing code/run_notebook.py; run_notebook.py runs raw exec() on a missing notebook; archive README lists 4 nonexistent files; barbero_immirzi.py:69 raises KeyError when 6 not in k_range."
  reproducer: "mcmc_valency_demo(k_range=(10, 15)) -> KeyError: 6."
  required_repair: "Declare all dependencies + lockfile, validate k_range bounds, fix archive/README manifests, and retire raw exec() runner."
  authority_effect: "None"

- finding_id: "OMC-GR-2026-11-26-13"
  gate: "lean4_vs_python_parity"
  severity: "MINOR"
  blocking: false
  evidence_refs:
    - "experiments/general_relativity/lean4/PonzanoRegge6j.lean:10-24"
    - "experiments/general_relativity/lean4/HodgeSplitC3.lean:12-47"
    - "experiments/general_relativity/lean4/HodgeDiracSUSY.lean:10-38"
    - "experiments/general_relativity/src/gr_l1/domain/fences/l1_sm_susy_proximity.py:190-199"
  counterexample: "Lean files establish fixed-number/R^3 arithmetic rather than general simplicial complexes or Racah sums; hollow vs filled triangle grading disagrees between l1_sm_susy_proximity.py (3,3) and hodge_dirac_susy.py (4,3)."
  reproducer: "Compare triangle_grading() in l1_sm_susy_proximity.py vs evaluate_hodge_dirac_c3() in hodge_dirac_susy.py."
  required_repair: "Bound prose references to Lean theorems strictly to R^3/scalar scope and align hollow vs filled C3 labels."
  authority_effect: "None"

- finding_id: "OMC-GR-2026-11-26-14"
  gate: "evidence_builder_and_trace_custody"
  severity: "MINOR"
  blocking: false
  evidence_refs:
    - "experiments/general_relativity/src/gr_l1/domain/solvers/evidence.py:65,144-149"
    - "experiments/general_relativity/src/gr_l1/domain/solvers/finite_obstruction.py:214-236"
    - "experiments/general_relativity/src/gr_l1/domain/solvers/hodge_primal_dual.py:145-186"
    - "experiments/general_relativity/src/gr_l1/infrastructure/trace_recorder.py:60-131"
  counterexample: "SolverResult.new_certified() runs no check and aliases new_with_diagnostics(); finite_obstruction.py raises AssertionError; trace_recorder.py swallows OSError and ignores TraceSink."
  reproducer: "Call SolverResult.new_certified(object(), _DummyCert()) without verifying witness."
  required_repair: "Enforce witness verification in new_certified(), return Err instead of AssertionError, remove dead NotImplementedError stubs, and write traces atomically via TraceSink."
  authority_effect: "None"
```

---

## Part IV — `/code-review`: Two-Axis Review (`origin/main` vs `feat/gr-l1-python-refactor`)

- **Fixed point:** `git diff 35edeff58136b1f9ec29797c020443b10e668858...1724386abe464af1789e65ae080b897d35003b5a` (`1` commit: `1724386ab`)
- **Spec source:** [`gr_py_refactor.md`](file:///C:/Users/a343o/source/repos/omega_codex/experiments/general_relativity/gr_py_refactor.md)
- **Standards sources:** `AGENTS.md`, `CONTRIBUTING.md`, `experiments/general_relativity/pyproject.toml`, `.agents/AGENTS.md` + Fowler baseline smells
- **Issue tracker note:** `docs/agents/issue-tracker.md` is missing in this repository (per `/code-review`, run `/setup-matt-pocock-skills` if GitHub issue-tracker integration is desired).

### Standards

#### (a) Documented Standard Violations

##### Hard violations

1. **Caller-minted certificate validity** (`.agents/AGENTS.md` — Exact Verification & Witness Integrity): `src/gr_l1/infrastructure/legacy_quarantine/solver.py:178-196` trusts `output.certificate.is_valid` without recomputing a witness and sets `authority_effect="FactOnly"`; `src/gr_l1/application/dda/engine.py:68-70, 105-110` (`FoundationCert.is_valid`, `DDAStepCert.is_valid`) checks only `len(...) == 64`.
2. **Fabricated provenance filenames** (`AGENTS.md` — Preservation & Claim Hygiene): `archive/speculative_frozen/README.md:9-12` lists 4 nonexistent files instead of the actual filenames in `speculative/`.
3. **Missing `bool` guard on numeric contracts** (`.agents/AGENTS.md` — Python Contracts): `domain/geometry/simplex.py:223` (`isinstance(length, (int, float))`) and `application/dda/cascade_solver.py:94` (`isinstance(obl, (int, float))`) accept `bool`.
4. **Incomplete packaging & layer gate** (`.agents/AGENTS.md` — Code-first gates; `pyproject.toml`): `pyproject.toml:10` omits runtime imports `scipy`, `sympy`, `matplotlib`; `L47-57` omits `sympy` from `domain` forbidden modules and leaves `application -> infrastructure/entrypoints` unguarded.
5. **Raw `exec()` + broad `except Exception`** (`.agents/AGENTS.md` — ROP / silent-failure discipline): `entrypoints/run_notebook.py:32-36` executes notebook cells via `exec(compile(...))` under `except Exception`.

##### Judgement-call standard gaps

- **Partial ROP & mutable certs** (`.agents/AGENTS.md`): Only `12/89` checked modules (`8` importing `domain.result`) adopt `Result`, while `42` modules contain `186` `raise`s and `27` dataclasses remain mutable (`FoundationCert`, `DDAStepCert`, `SolverCascadeReceipt`, `DDAOperationRecord`).
- **Stale test docstring:** `code/tests/conftest.py:3` cites `code` in `pythonpath`, whereas `pyproject.toml:16` sets `["src"]` only.
- **Clean checks:** `0` Claim Hygiene hype words in `src/gr_l1/`; legacy `"admission"` in `domain/regge/walk.py:1` is exempt under `AGENTS.md`; `0` cross-layer import violations observed.

#### (b) Baseline Smells (Judgement Calls)

1. **Speculative Generality:** `domain/ports.py:13-26` defines `TraceSink` and `ExactQuotientPort` with zero implementers or callers outside `domain/__init__.py`.
2. **Duplicated Code:** `application/solvers/dual_witness.py:16-201` vs `degree2_dual_witness.py:16-202` (~95% identical); `application/dda/router.py:14-37` (`_phi1_exact_matrix`) duplicates HiGHS LP in `phi_l1_lp.py:47-63`; `domain/geometry/finite_cochain_complex.py:19-32` duplicates `_scalar`/`coerce_vector` from `finite_obstruction.py:33-44`.
3. **Middle Man:** Legacy aliases `router.py:123` (`QuotientDescentRouter`), `trace_recorder.py:134-135`, and `engine.py:147-149` (`num_tetrahedra`).
4. **Primitive Obsession:** Untyped string statuses (`"Exact"`, `"FAILED"`, `"KILLED"`) and `dict[str, object]` bags in `cascade_solver.py:30-39,83` and `pure_diagnostics.py:14-66`.

### Spec

#### (a) Missing or Partial Requirements

1. **Unarchived/un-deduplicated `speculative/`** (`gr_py_refactor.md` §1.1–1.3 `L58, 74, 169-170`): `archive/speculative_frozen/` contains only `README.md`; duplicate scripts remain in `speculative/`.
2. **Missing layout & tooling pieces** (§1.2–1.3 `L101, 157, 161-168`; §6.2–6.3 `L1047, 1062-1063, 1088`): Missing `domain/spectral/` (`execute_07..25`), `infrastructure/receipt_io.py` (Pydantic v2), `entrypoints/cli.py`, `entrypoints/plots/`, `domain/fences/__init__.py`, `code/rust/src/gr_py_bridge` PyO3 crate, and split `tests/{unit,property,integration,architecture}/` (`pyproject.toml:17-18` keeps flat `code/tests` and omits `pytest-cov`/`xdist`/`timeout`).
3. **Unmerged duplicates & unwired ports** (§1.1 `L79`, §1.3 `L116, 141, 176`, §3.1 `L557`): `dual_witness.py` vs `degree2_dual_witness.py` and `sm_susy_proximity.py` vs `l1_sm_susy_proximity.py` stay separate; `domain/ports.py` has zero implementers; `trace_recorder.py:68-78,123-131` retains `.write_probe` and `_global_recorder`.
4. **Missing tests & monkeypatch retention** (§2.2 `L498`, §4 `L681-757, 924-947`): Hypothesis tests for `network_simplex` and `q_obstruction` are absent (`q_obstruction.py`, `evidence.py`, `entrypoints/*` have `0` tests); `test_gr_l1_phase1_foundation.py:84-89` checks 2 symbols rather than `pkgutil.walk_packages`; `test_computational_remediations.py:125` retains `monkeypatch.setattr`. (Note: in clean worktree commit `1724386ab`, `ruff` on `code/tests` passes for `F401/F821/F841`, though full-rule `ruff` without `--select` flags pre-existing test formatting/style issues.)
5. **Unmarked quarantine** (§1.3 `L178`): `infrastructure/legacy_quarantine/*.py` omit `QUARANTINED_HISTORICAL`.

#### (b) Unrequested Behaviour (Scope Creep)

1. **Kept legacy `solver.py`** (§1.3 `L159, 178`; §5.2 `L971` asked for `solver_evidence.py`): Added `infrastructure/legacy_quarantine/solver.py`.
2. **Extra subpackages & static JSON bridge** (§1.3 `L108-171`; §6.2 `L1042-1047`): Added `application/fences/`, `application/regge/`, and static JSON reader `regge_4d_receipt.py` instead of the requested PyO3 exact-rational bridge.
3. **Extra `Result` combinators** (§1.4 `L206-229`): `domain/result.py:50-58, 82-91` adds `map`/`and_then`/`map_err` and renames `is_refusal` attribute to `refusal` + method `is_refusal()`.

#### (c) Implemented-Looking but Wrong

1. **Fabricated archive filenames** (§1.2 `L95-104`): `archive/speculative_frozen/README.md:9-12` lists 4 nonexistent files.
2. **Notebook runner still uses `exec()`** (§1.1 `L87-89`; §5.3 `L996-1005`): `entrypoints/run_notebook.py:33-36` still calls raw `exec()`, catches `Exception`, and returns `int`.
3. **Weak certificate validation & caller-minted `is_valid`** (§1.1 `L48-52`): `engine.py:68-69, 105-110` checks only `len == 64`; `legacy_quarantine/solver.py:178-196` trusts caller `is_valid`.
4. **Reversed $U(3)$ contraction** (§1.2 `L102`): `domain/cochain/holonomy.py:154-164` multiplies links as `t31_p @ t23_p @ t12_p` (masked by `link = (3/pi)*I`), omits `execute_28..29`, and has no Rust cross-check.

**Axis Summary:** **Standards:** `5` hard violations, `2` judgement-call gaps, `4` baseline smells (worst: caller-minted certificate validity & `"FactOnly"` promotion in `legacy_quarantine/solver.py:178-196`). **Spec:** `5` missing/partial items, `3` scope-creep items, `4` wrong implementations (worst: missing PyO3/archive moves while keeping broken `exec()` runner and reversed `holonomy.py` loop contraction).

---

## Part V — Claim Hygiene Summary

1. **What this review supports:** Line-cited evidence across all audited Python, Lean 4, JSON, and Rust reference files in `experiments/general_relativity/` and `code/rust/src/omega_general_relativity/` distinguishing verified finite combinatorics/exact LP checks (`exact_lp.py`, `finite_obstruction.py`, `alpha_wall.py`, `high_energy.py`, `lean4/*.lean`) from circular fits, dimensional failures (`h`, `G`), hardcoded fake certificates, reversed nonabelian products, Lean-vs-Python overclaims, and OOP/ROP/FFI engineering gaps.
2. **What it does not support:** This static multi-lens audit did not run live Rust `cargo test` in `code/rust`, re-run `lake build`, or execute the mutated negative reproducers for `AF-GR-001`..`AF-GR-014` as newly added regression tests.
3. **Narrowest defensible claim:** On revision `1724386ab` (`speculative/`, `src/gr_l1/`, `code/`, `lean4/`), only finite carrier identities, bounded group-menu exclusions, and standalone exact-rational primal-dual $L^1$ solvers (`exact_lp.py`, `finite_obstruction.py`) hold within their stated finite hypotheses, while claimed derivations of fundamental constants, GR constraint dynamics, SM/MSSM spectra, and dark energy fail or rely on imported/hardcoded values and uncertified float approximations.
4. **Next test / action needed:** Remediate the 6 blocking findings (`AF-GR-001`..`AF-GR-006`) starting with adding executable negative controls that fail before repair and pass after (e.g., diagonal-link $U(3)$ holonomy test, hollow-3-cycle `CascadeSolver` attachment test, strict `DualCertifiedL1Solver` tolerance test, live `solve_exact_l1_quotient_checked` test for `l1_topological_defects.py` and `higgs_certificate.py`, and fail-closed `regge_4d_receipt` + quarantine checks).
