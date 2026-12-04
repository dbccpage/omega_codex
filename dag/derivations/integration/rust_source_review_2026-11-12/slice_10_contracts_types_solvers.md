# Slice 10_contracts_types_solvers

- Sources: `anomalon/omega_engine/crates_rs` at revision cdbd787a9f (crates `auto_p`, `omega_contracts`, `omega_solvers`, `omega_types`). No files from `theory_of_finite_quantum_mechanics` (revision e45ed2e13) are in this slice.
- Files in list: 291. Lines in list: 132,445 (auto_p 36 files / 30,799; omega_contracts 97 / 38,569; omega_solvers 56 / 30,597; omega_types 102 / 32,480).
- Files read in full: 64 of 291 (32,367 of 132,445 lines): all 56 files of omega_solvers and 8 files of omega_types. The other 227 files (100,078 lines) were not read and carry no verdict; they are listed under "Not read".
- Reading order: omega_solvers, then omega_types, then omega_contracts, then auto_p. The slice was too large for one reviewer context and no helper agents could be started (the session's agent limit was reached), so the order puts the crates closest to the theory first. Files not reached are listed under "Not read".

Columns: Path (relative to `crates_rs/`) | What it computes | Exact or float | Omega Codex match | Verdict | Notes

## omega_solvers

Pattern seen across this crate: most files end with a comment `Mutation Accounting: killed=6, survived=0, ...` and many carry a generated `BoundaryRecord<hash>` struct or an "exact carrier witness" struct with its own two tests. The comment is a literal, not a measured result, and the generated structs are unrelated to the file's subject. They are noted once here and not repeated per row unless the generated test is the file's only test.

| Path | What it computes | Exact or float | Omega Codex match | Verdict | Notes |
|---|---|---|---|---|---|
| omega_solvers/src/lib.rs | Module list; `RationalConvexImage::try_combine` checks image x total weight = weighted sum of integer points | Exact (checked i128) | none | SKIP | Crate glue. The convex check is a small generated witness, not used by the solvers. |
| omega_solvers/src/bin/solve_graph_phi1.rs | Reads a JSON graph request on stdin, calls `solve_graph_phi1`, prints PASS or REFUSE | Exact (delegates) | none | SKIP | CLI glue. The startup guard `SimpleGraphPairCeiling::try_new(1)` (line 8) cannot fail; it is filler. |
| omega_solvers/src/cert_channel_capacity.rs | Top singular value of the edge defect map restricted to (all-green subspace) ∩ span(protected directions), with residuals and a SHA-256 of the model bits | Float (nalgebra f64, tolerance 1e-9) | Nearest: `wdp/discrete_gauge_and_topology.py` `lggr_quotient_verdict`; no DAG node | REFERENCE | States itself as numerical evidence, so not a false exactness claim. Tests check sqrt(2) on a one-edge carrier to 1e-9 and the refusal paths. Needs `nalgebra`; not for the exact port. |
| omega_solvers/src/cert_cohomology_admission.rs | For a 1-cochain s on C0→C1→C2 over Q: exact (s = d0 a, with a), closed non-exact (separator z with d0ᵀz = 0, ⟨z,s⟩ ≠ 0), or not closed (d1 s ≠ 0); also dim Q¹, Z¹, H¹ from exact ranks; a verifier that replays each certificate | Exact (Rational, row reduction) | DER-54, DER-51, TFQ-0546, TFQ-0547; `wdp/obstruction.py` `classify_signature`; `po/dual_certifier.py` `classify_diagnostic_trichotomy` | PORT-NOW | Lines 195-286. Depends on other legacy crates (`linear_algebra::exact_field::elimination`, `omega_functional::gamma2::ExactCochainComplexQ`), so the port needs its own exact solve with an inconsistency certificate. Test (398-447) checks all three classes on the hollow and filled triangle and rejects forged certificates. Lines 293-377 and 465-490 are the generated boundary record; skip them. |
| omega_solvers/src/cert_cohomology_c011.rs | Checks a claimed optimum of the weighted L1 graph repair: c_e − r_e = p_v − p_u, \|y_e\| ≤ w_e, zero divergence of y at each node, primal = dual = reported phi1; plus JSON/Python-message plumbing | Exact (BigRational; floats refused) | DER-50, DER-115, DER-216, TFQ-0544; `wdp/obstruction.py` `verify_quotient_certificate`; `wdp/standalone_calculi/dual_witness_lps.py` `verify_dual_witness_certificate` | PORT-NOW | Port only `check_c011` (598-669). Lines 25-254 and 326-564 are Python-repr and challenge-detection plumbing (SKIP). Note: complementary slackness is not checked separately; zero gap implies it. The golden test (863-882) needs `cert_cohomology_c011_golden.json`, which is not in this slice. |
| omega_solvers/src/cert_hodge_decomp.rs | Checks a Hodge certificate over Q: exact = d0 α, coexact = d1ᵀ β, harmonic in ker d0ᵀ ∩ ker d1, sum = flow, pairwise orthogonal, and d1 d0 = 0 | Exact (BigRational with an operation budget) | DER-199; `fm/lean/Math/WitnessedDifference/DiscreteHodgeSplit.lean` | FILLS-GAP | Checker only (the solver is `solver_hodge_rational_decomp.rs`). SUSPECT test: the only test in the file (190-199) asserts `Ok(1).is_ok()` and `Err(..).is_err()`; it does not call `check_hodge_certificate`. |
| omega_solvers/src/cert_lggr_soundness.rs | Per-edge isolation rank of a covering carrier, the "every edge full" verdict, the all-green subspace, top singular value ("hidden mass"), an audit-budget count, and a replay comparison | Float (f64 Gram–Schmidt and SVD, tolerance 1e-9 / 1e-7) | `wdp/discrete_gauge_and_topology.py` `lggr_quotient_verdict`; no DAG node | SUSPECT | Doc line 8 calls it "the decidable NEC check" and line 19 "a rank computation per edge". `nec_check` (423-433) returns a plain bool from `rank_of` (373-383), an f64 SVD rank with a 1e-9 threshold, with no residual attached. The exact check is re-exported from another crate (`omega_epk::lggr_v`, line 34). Tests in this file exercise only malformed-carrier refusal and the delegated exact check; no test runs `nec_check` on a valid carrier. |
| omega_solvers/src/cert_normal_forms/mod.rs, pyrepr.rs | `Refusal` type; Python-style `repr` strings for messages | n/a | none | SKIP | Message plumbing. |
| omega_solvers/src/cert_normal_forms/bqnf.rs | Incremental maintenance verdict for one SQL change event against SUM/AVG/MIN/MAX boundaries | Exact (BigRational) | none | SKIP | Database view maintenance; outside the theory. |
| omega_solvers/src/cert_normal_forms/micnf.rs | Checks a sign-reversing involution on a declared cancellation set: involutive, fixed-point free, sign reversing, weight preserving, survivors positive; returns signed sum = survivor sum | Exact (BigRational; float weights refused) | DER-156; `fm/lean/Math/WitnessedDifference/InvolutionCancellation.lean` | FILLS-GAP | `verify_micnf` (83-203). The final "arithmetic contradiction" check (189) can only fire on duplicate path ids. Tests cover one cancelling pair and a same-sign refusal. |
| omega_solvers/src/cert_normal_forms/chase.rs | Functional-dependency chase for lossless join; confluence over rule orders (≤ 8 rules) | Exact (symbolic) | none | SKIP | Relational database theory. |
| omega_solvers/src/cert_normal_forms/tsnf.rs | Boundary matrices of a simplicial complex up to dimension 3, d∘d = 0, Smith invariant factors, Betti numbers, torsion | Exact (checked i128; overflow refuses) | DER-253, DER-30, DER-13; `po/simplicial.py` | FILLS-GAP | `smith_normal_form` (99-129) is a usable integer Smith form (factors only, no transforming matrices, so it cannot produce the "supplied inverses" of DER-253). SUSPECT parts: the "Euler–Poincaré" flag (338-353) compares nv−ne+nf with b0−b1+b2 where the b's are defined from the same ranks, so it is an identity and can never fail; the "divisibility" flag (311-322) re-tests the output of the Smith routine. Betti numbers are reported even when d∘d ≠ 0. |
| omega_solvers/src/cert_normal_forms/finite_dpo.rs | One double-pushout rewrite step on a small attributed graph with explicit match, protected elements, SHA-256 digests | Exact (symbolic) | Loosely DER-182/186 (rewriting), but on graphs not words | SKIP | Graph-rewrite plumbing with JSON decoding. No match search. |
| omega_solvers/src/cert_normal_forms/relational.rs | Attribute closure, candidate keys, 1NF–BCNF checks, minimal cover, Bernstein 3NF synthesis, BCNF decomposition | Exact (symbolic) | none | SKIP | Relational database theory. |
| omega_solvers/src/cert_normal_forms/wire.rs | JSON request/answer wrappers for the normal-form functions above | n/a | none | SKIP | Serialization glue. |
| omega_solvers/src/cert_phi1_distribution.rs | Given a positive gap α and nonnegative loads v_i: the bound t = αμ/(α+μ+m2) with μ the mean and m2 = Σv²/Σv, the checks behind it, and (module `sharp`, 660-1531) rational bisection for the root of (α/n) Σ 1/(α+v_i−t) = 1 | Exact (BigRational with bit ceilings) | none (a spectral lower bound; no DAG node) | SUSPECT | The arithmetic is exact and sound as arithmetic. The certificate carries a "theorem receipt" naming Lean theorems `PaperFOC004.*` and SHA-256 pins; the file itself says (lines 48-53, 731-736) those Lean files are absent from the repository and its history. α is a caller premise and is not checked against any graph (line 416). The only test in the file (1540-1549) asserts `Ok(1).is_ok()`; neither verifier is exercised here. |
| omega_solvers/src/compliance.rs | `Solver` trait, f64 residual diagnostics, a trust policy (required certificate kinds, max residual), determinism checks | Float fields (policy only) | none | SKIP | Solver-interface plumbing. Tests use a mock solver. |
| omega_solvers/src/data_computation_carrier.rs | Truth-table Boolean function → CNF with one clause per wrong row, exhaustive check of a CNF against the table; a deterministic Turing-style machine stepped for a bounded number of steps, with run replay | Exact (bool, integers) | DER-183, DER-187, DER-188 (bounded prefix only); `lean4/Computation/TuringRewriting.lean`, `BooleFromDifference.lean` | FILLS-GAP | `FiniteMachine::step/execute/verify_run` (243-313) is a plain finite-prefix machine, usable as the executable side of DER-187. It is not word rewriting; the simulation claim of DER-187 is not here. SUSPECT test: the only test (318-327) is the self-literal `Ok(1).is_ok()`; nothing in the file is tested. |
| omega_solvers/src/data_cochain_packet.rs | A weighted oriented 2-complex with d0, d1 as rational matrices, exact ranks, dim B¹/Z¹/H¹, raw mass Σw\|x\|, and wrappers that call the Phi1 solver, the closure defect ‖d1 x‖₁ and the three-way classification | Exact (Rational) | DER-13, DER-30, DER-54, TFQ-0542, TFQ-0546; `wdp/cochains.py` `FiniteComplex`, `wdp/obstruction.py` `compute_obstruction_signature` | PORT-NOW | The shape matches `FiniteComplex` + `compute_obstruction_signature`. The mathematics is in other legacy crates (`omega_holonomy::CellComplex`, `omega_functional::{phi1,gamma2}`, `omega_policy::trichotomy`); this file is the assembly. Tests (452-591) check budgets, empty complexes and tamper refusal, not values of Phi1 on a non-trivial complex. |
| omega_solvers/src/data_repair_packet.rs | For d0: Q^k → Q^m with positive weights: quotient norm min_a ‖x − d0 a‖₁,w (delegated), exact membership x ∈ im d0 with a preimage, dim coker d0 | Exact (Rational) | DER-51, DER-50, TFQ-0544, TFQ-0659; `wdp/obstruction.py` `exact_quotient_l1`; `wdp/standalone_calculi/component_repair.py` | PORT-NOW | Small and clean. Test (187-234) checks: preimage replays, quotient norm 6 on a weighted example, invariance under adding an image vector, and that two packets give the same norm with different cokernel dimension. |
| omega_solvers/src/solver_cohomology_quotient_phi1.rs | `certified_phi1`: runs the exact simplex for min_a ‖x − d0 a‖₁,w, then has a separate verifier replay the primal and dual witnesses; `lggr_cochain_witness`: two cochains with equal \|x_e\| but different class | Exact (BigRational) | DER-50, TFQ-0544, TFQ-0546; `wdp/obstruction.py` `exact_quotient_l1` + `verify_quotient_certificate` | PORT-NOW | 99 lines of real code (48-186). Limit: 256 on each axis. Tests: triangle with x = (1,1,1) gives 3; (2,−1,−1) gives 0; d0 = [[1],[1]] with (1,1) exact and (1,−1) closed-residual; budget 0 refuses. The replay verifier (`omega_functional::phi1`) is in another slice. |
| omega_solvers/src/solver_cohomology_simplicial_l1.rs | `QuotientCertificate` {distance, repair, residual, witness} with `verify`; `solve_l1_quotient` (unit weights) and a curved, closure-constrained variant, both thin wrappers | Exact (BigRational) | `wdp/obstruction.py` `QuotientCertificate`, `exact_quotient_l1`, `verify_quotient_certificate` | PORT-NOW | The struct has the same name and fields as the Python class. Only lines 1-75 matter; 82-193 are the generated boundary record and its test, and that generated test is the file's only test. |
| omega_solvers/src/solver_hodge_rational_decomp.rs | Solves d0ᵀd0 α = d0ᵀf and d1 d1ᵀ β = d1 f over Q (fraction-free elimination in another crate), harmonic = f − d0α − d1ᵀβ, then replays the certificate | Exact (BigRational) | DER-199; `fm/lean/Math/WitnessedDifference/DiscreteHodgeSplit.lean` | FILLS-GAP | Unweighted inner product only. Lines 1-103 are the solver; 110-227 are the generated boundary record. No test in this file computes a decomposition. |
| omega_solvers/src/solver_lp_exact_simplex.rs | `solve_weighted_l1_projection`: min_γ ‖target − Mγ‖₁,w over Q by revised simplex (exact LU, eta updates, Bland after 20 degenerate pivots, pivot budget), returning γ, residual, dual y with Mᵀy = 0, \|y_e\| ≤ w_e, y·target = value | Exact (BigRational; nalgebra only as a container in one wrapper) | DER-50, DER-114, DER-115, DER-216, TFQ-0544, TFQ-0667; `wdp/obstruction.py` `solve_standard_lp` / `exact_quotient_l1`; `po/dual_certifier.py` `solve_exact_l1_lp`; `wdp/standalone_calculi/dual_witness_lps.py` `solve_exact_primal_dual_lp` | PORT-NOW | The strongest file in the crate. Real tests: 3-cycle circulation = 3; weights (2,2,5) give 6; fractional target gives 1; 40-cycle gives 40; a 75-case sweep on two triangles sharing an edge is compared against an independent enumeration of basic solutions (1083-1269); FTRAN/BTRAN are compared with an independent solve over 85 basis updates (1537-1583). Note line 707-722: the dual is clamped to [−w, w] before the final replay; at a true optimum this is a no-op, and the replay at 765 would reject a clamped non-optimal dual. Final value comes from `omega_functional::phi1::evaluate_exact_witness` (other slice), so a port needs its own replay. |
| omega_solvers/src/solver_lp_phi1_quotient.rs | (a) `solve_exact_phi1`: primal min ‖ω − Bα‖₁,w and dual max ⟨ω,y⟩ (Bᵀy = 0, \|y\| ≤ w) solved as two separate LPs by a dense two-phase Bland tableau simplex (`minimize`, 212-381), then replayed. (b) A closure-constrained variant for K = d1 d0 ≠ 0: min ‖ω − d0 f‖₁,w subject to ‖d1 ω − K f‖₁ ≤ ‖d1 ω‖₁ + τ, with its coupled dual and a full certificate verifier (832-874) | Exact (BigRational) | (a) DER-50, TFQ-0544; `wdp/obstruction.py` `solve_standard_lp`, `exact_quotient_l1`; (b) DER-120 (d1 d0 = K), TFQ-0614, `po/covering_edge.py` `CurvatureCochain` | PORT-NOW | `minimize` + `run_simplex` + `pivot` (301-381) is a self-contained 80-line exact LP solver for min cᵀx, Ax = b, x ≥ 0 and is the simplest thing to port for `solve_standard_lp`. It has no pivot budget (Bland guarantees termination). Tests: triangle values 0 and 3; agreement with spanning-forest enumeration on three graphs (1246-1302); a 2⁷⁰ input; a degenerate case with value 5/2; the curved example d0 = [[1],[1]], d1 = [[1,−2]] with τ = 0, 1/2, 1 giving 3, 2, 1; three tampered certificates rejected. The curved part (b) is new relative to the Python and is FILLS-GAP for DER-120. |
| omega_solvers/src/solver_graph_phi1_distance.rs | Weighted L1 graph repair by enumerating every spanning forest, taking the tree potential, and scoring; the reported value comes from a replay with a dual from the LP | Exact (BigRational from strings) | DER-50, DER-114, TFQ-0548; `wdp/obstruction.py` `exact_quotient_l1` (independent cross-check) | PORT-NOW | Useful as the independent oracle in tests: it shares no code with the simplex except the final replay. Limit 100,000 forests. Tests: triangle 0 and 1; weighted rational triangle 1/2; two triangles sharing an edge give 4 with 8 forests; the three-triangle ring gives 9 with 54 forests; limit 53 refuses. The modules `tests` (334-440) and `paper_conformance` (443-548) repeat the same five tests. |
| omega_solvers/src/solver_lp_standard_form.rs | min c·x, A x = b, x ≥ 0 by two-phase Bland simplex with a pivot budget; `verify` checks primal feasibility, Aᵀy ≤ c, c·x = b·y = value | Exact (BigRational) | DER-202, DER-115; `wdp/obstruction.py` `solve_standard_lp` + `verify_standard_lp`; `lean4/ProjectionObstruction/DualWitness/LinearCertificates.lean` | PORT-NOW | 250 lines, no dependency on other legacy crates. This is the closest match to the Python `LinearProgramSolution` pair. Tests: value 1 with a forged dual rejected; infeasible, unbounded and budget-exhausted are distinct; redundant and negative rows. |
| omega_solvers/src/solver_lp_phi1_boundary.rs | The same L1 graph repair posed as a min-cost transshipment on integer data and solved by the network simplex; `solve_l1_boundary` is the dual-side problem (min Σw\|z\| with boundary z = x) | Exact (checked i128) | DER-203 (flow and cut certificates), TFQ-0544 | REFERENCE | Integer weights only. No test in this file runs either solver; the only test (436-467) is the generated boundary record. Depends on `solver_flow_network_simplex.rs`. |
| omega_solvers/src/solver_lp_bounded_candidate.rs | For at most 8 rows and 16 columns: enumerate row subsets of size rank, solve each square system on a fixed-width stack rational, keep the minimisers of the weighted L1 residual | Exact (fixed-width rational, overflow refuses) | Same problem as `exact_quotient_l1` | SKIP | A no-heap duplicate of the enumeration; the doc says its output must be re-verified elsewhere. SUSPECT test: the only test (306-315) is `Ok(1).is_ok()`. |
| omega_solvers/src/solver_neville_aitken_enclosure.rs | Given sample intervals for f(x_i) and caller-declared remainder bounds B_N, propagates the intervals through Neville interpolation at a point, adds ±B_N, intersects prefix by prefix, and replays the result (including a separate Lagrange image) | Exact (BigRational intervals, operation budget) | DER-181, DER-179, DER-180; `lean4/FiniteToContinuum/EnclosureAlgebra.lean` | FILLS-GAP | The interval Neville recurrence itself is in another crate (`linear_algebra::exact_field::neville_aitken`); this file is the certificate wrapper. The remainder bounds are premises, as the doc says. SUSPECT test: the only test (559-568) is `Ok(1).is_ok()`. See ERRATA.md for the wrong Neville value in a comment of `wdp_joint_continuum.rs` (other slice). |
| omega_solvers/src/finite_belief_game.rs | Two-player reachability game on ≤ 128 states with positive rational action costs: value iteration (min over actions of cost + max over successors), a Bellman certificate check, an upper-bound-only check, a losing-trap check, and partition refinement by (target, action label, cost, successor blocks) with the quotient arena | Exact (BigRational) | TFQ-0653; `wdp/standalone_calculi/belief_game.py`; `fm/lean/Math/WitnessedDifference/BeliefGameQuotient.lean` | FILLS-GAP | The Python module has one function (`budget_transport`); this file has the solver, three verifiers and the quotient, so it is wider than what is being ported. SUSPECT test: the only test (366-375) is `Ok(1).is_ok()`; `solve`, `verify`, `refine` and `quotient` are untested here. |
| omega_solvers/src/data_difference_ledger.rs | For a family of 1-cochains: every pairwise difference x_i − x_j, whether it lies in im d0 (with a potential, replayed) or not (rank pair), a check that the verdicts form an equivalence relation, the classes in Q¹ = C¹/im d0, and a BLAKE3 Merkle root over the rows bound to the carrier | Exact (BigRational); hashing | DER-51, DER-05, DER-01, TFQ-0546; `fm/lean/WitnessedDifference/Difference.lean`; nearest Python: `wdp/genesis_bridges/difference_boundaries.py` | FILLS-GAP | The class partition of a family in Q¹ (179-343) is the useful part; membership is decided in another crate (`linear_algebra::image_kernel::solve_in_image`). Tests are real: one class for three coboundaries; two classes with the obstructed pairs exactly (0,2),(1,2); potentials replay; a 2¹²⁷ coefficient survives. The Merkle half (345-442 and its tests) is commitment plumbing: SKIP for the port. Comment at line 503 says the cycle is [1,1,1] while the code at 508 uses [1,1,−1]; the code is the right one for edge (0,2). |
| omega_solvers/src/data_hodge_packet.rs | Versioned request/result wrapper around the Hodge solver: header checks, SHA-256 of d0, d1 and flow, solve, replay | Exact (delegates) | DER-199 (wrapper only) | SKIP | Wire format and digest plumbing; the mathematics is in `solver_hodge_rational_decomp.rs` and `cert_hodge_decomp.rs`. SUSPECT test: the only test (474-483) is `Ok(1).is_ok()`. |
| omega_solvers/src/finite_stream_interpreter.rs | Compiles a finite partial transition table into the tape machine of `data_computation_carrier.rs` (event a → symbol a+1; accept and reject state ranges), checks every one-step rule, runs a word, and compares with direct table lookup | Exact (integers) | DER-251 (sink-totalised partial dynamics), DER-187 | REFERENCE | A compiler from one finite model to another with a self-check; depends on `omega_category_theory::finite_continuation::PartialDynamics` (other slice). SUSPECT test: the only test (293-302) is `Ok(1).is_ok()`. |
| omega_solvers/src/solver_cohomology_mayer_vietoris.rs | For cochain spaces of U, V and U∩V: stacks the two restriction matrices into [r_U, −r_V] per degree and returns its numerical null space; also the three cohomology dimension lists; an FNV-1a hash helper | Float (f64 SVD with caller tolerance) | none | SUSPECT | The header calls it "Categorical Mayer-Vietoris Gluing". The code (114-169) builds no long exact sequence and no connecting map; it returns kernels of cochain-level difference maps. `domain_hash_vertex` (44-62), described as preventing "index collision attacks when gluing", is never called by the gluing function. No test calls `compute_mayer_vietoris_gluing_witness`; the tests check the hash and matrix shapes only. |
| omega_solvers/src/solver_cohomology_sheaf.rs | H^k dimensions of a cochain complex as nullity(d_k) − rank(d_{k−1}) from f64 SVD; null-space basis; a d∘d ≈ 0 check within tolerance | Float (f64 SVD, caller tolerance) | Problem matches DER-30, DER-13 and `wdp/cochains.py`, but those are exact | SUSPECT | Integer-valued dimensions are computed from floating singular values against an absolute tolerance (102-108, 121-126). Line 49 uses `saturating_sub`, so a rank that exceeds the nullity is silently reported as dimension 0. Do not port; use exact ranks (as `data_cochain_packet.rs` does). Tests: H⁰ = 1 for one edge; rank and null space of the identity. |
| omega_solvers/src/solver_cohomology_splitting.rs | Decides whether im d0 has a complement whose residual projection has weighted-L1 operator norm ≤ τ, as an exact linear feasibility problem; returns the splitting or Farkas multipliers | Exact (BigRational) | Possibly DER-212 (diagonal line); TFQ-0659; no Python match found | REFERENCE | Sound and tested: the diagonal line in Q³ has no contractive complement, 4/3 is attained, 1333/1000 is not (372-389); the plane case is contractive; a 13-row Farkas certificate replays and a tampered one fails. Depends on `omega_functional::residual_splitting` (other slice). |
| omega_solvers/src/solver_convex_farkas_feasibility.rs | Exact feasibility of M v ≤ b: either a rational point or multipliers η ≥ 0 with ηᵀM = 0, ηᵀb < 0; both replayed | Exact (BigRational) | DER-202, DER-115; `lean4/ProjectionObstruction/DualWitness/LinearCertificates.lean`; `wdp/standalone_calculi/dual_witness_lps.py` | FILLS-GAP | 250 lines on top of `solver_lp_standard_form.rs`, no other dependency. `verify_farkas` (164-192) is the inequality-form certificate checker DER-202 states. Tests: feasible box, infeasible pair, four tampered certificates each rejected with the right defect, 0 ≤ −1 with no unknowns. |
| omega_solvers/src/router_plan_grammar.rs | Sorts declared plan evaluations into verified / rejected / inconclusive and keeps the lexicographic minimum or the Pareto front of integer cost vectors; SHA-256 ids of canonical JSON | Exact (i64 costs) | none | SKIP | Planner plumbing ("solver of solvers"). The one test checks JSON key sorting against a fixed digest. |
| omega_solvers/src/router_structure_extension.rs | Builds a receipt for "add new questions" when no same-level plan was verified and the class count strictly grows | n/a | Loosely DER-08 (refinement rounds), not a computation of it | SKIP | Receipt plumbing; its test is a copy of the JSON-digest test above. |
| omega_solvers/src/solver_fixpoint_operator.rs | Runs `step` until a caller-supplied predicate says converged, or a step budget ends | n/a | none | SKIP | Generic loop utility. Tests use a counter. |
| omega_solvers/src/solver_flow_network_simplex.rs | Min-cost flow on integer data (zero lower bounds, no capacities) by network simplex with a big-M artificial root, plus `verify_network_solution`: conservation, non-negative reduced costs, complementary slackness, objective | Exact (checked i128) | DER-203 (flow and potential certificates); `lean4/ProjectionObstruction/DualWitness/CombinatorialCertificates.lean` | REFERENCE | `verify_network_solution` (696-720) is a clean certificate check and could back DER-203. The solver takes the first negative reduced cost and rebuilds the tree each pivot (slow but simple). SUSPECT test: the only test (728-737) is `Ok(1).is_ok()`; the solver and verifier are untested in this file. |
| omega_solvers/src/solver_sat_dpll.rs | Boolean problems made of "not both" pairs and "exactly one of this context" constraints; DPLL with unit propagation and a node budget; assignment check; deletion-minimal unsatisfiable core by constraint id | Exact (bool) | DER-94 (Cabello 18 rays), DER-116 (parity certificates on contexts), DER-161; `fm/lean/Math/WitnessedDifference/CabelloParity.lean`, `ContextParityCertificates.lean` | FILLS-GAP | This is the right shape for "does a 0/1 valuation with exactly one true ray per context exist". It decides existence, which the gcd test criticised in ERRATA.md (`cabello_obstruction.rs`, other slice) does not. Tests are real: a model for a 4-variable cover; the odd cycle of three exactly-one pairs is UNSAT with all three in the core and each two-subset SAT; agreement with brute force over 16 context masks; budget 0 refuses instead of saying UNSAT. |
| omega_solvers/src/solver_sat_unsat_core.rs | Stores clauses and labels; `localize` returns `None` | n/a | none | SUSPECT | The type is named `CadicalUnsatCoreLocalizer` and the doc (99-105) says it runs the solver and extracts the core. Line 106-118: the body is a comment and `None`. `extract_core_by_deletion` (122-124) returns an empty list and `is_unsat_quick` (128-130) returns `false`. The test module (237-239) is empty. Nothing is computed. |
| omega_solvers/src/solver_sat_multiscale_repair.rs | For each generator in turn, takes the first candidate whose f64 `phi` passes a descent test | Float (f64) | none | SUSPECT | Header: "Categorical SAT Core Repair Loop ... convergent alternating projection". There is no SAT instance and no projection. The result's `dichotomy` is always `Resolution` (144), `phi_meta` is the literal 0.0 (145), `steps` and `maps` are always empty. The only test is the generated boundary record. |
| omega_solvers/src/solver_descent_gradient.rs | A gate comparing old and new (Φ1, Γ2, R_cl, Ξ) f64 tuples lexicographically with a tolerance and a closure-ratio cap | Float (f64, tolerance 1e-9) | Uses the names Phi1/Gamma2 of DER-50/DER-54 but computes neither | SUSPECT | The gate can never accept. `evaluate_receipt` sets `decision: Reject` on every path (lines 221, 242, 261); a drop in Φ1 returns `RejectedFloatComparisonNotAdmission` (175-177). The three `Accepted*` reasons (106-108) are never constructed, so the scores in `DescentLaw::accept` (293-298) are always 0. The header (5-15) and the test names say otherwise: `test_gate_accepts_strict_primary_phi1_descent...` (482-493) carries the comment "Must ACCEPT" and asserts `Reject`; same at 511-522 and 543-550; `select_guarded_descent_candidate` is asserted to return `None` for a genuine improvement (610). `LexicographicDescentEvaluator::evaluate` (326-334) returns fixed literals. |
| omega_solvers/src/solver_quantum_lefschetz_thimble.rs | Explicit Euler steps of φ ← φ − conj(∂S/∂φ)·dt on complex f64 vectors, tracking drift of Im S; "residual phase" = trace of Im(Hessian) | Float (complex f64) | none | SKIP | The file labels itself `ARCHIVED_AS_METAPHOR` and proposal-only. Outside the exact theory. Tests use S = Σz²/2; one test (340-359) asserts nothing. |
| omega_solvers/src/solver_flow_gomory_hu.rs | Exact max-flow / min-cut on an undirected rational network (BFS augmenting paths), a flow/cut certificate check, Gusfield's cut tree, and an all-pairs re-check of the tree | Exact (BigRational with a fuel budget) | DER-203; `lean4/ProjectionObstruction/DualWitness/CombinatorialCertificates.lean` | REFERENCE | `verify_min_cut` (137-152) checks capacity bounds, conservation and cut capacity = flow value, which is the weak-duality certificate of DER-203. The header says an older float version "was not a Gomory-Hu algorithm". SUSPECT test: the only test (420-429) is `Ok(1).is_ok()`. |
| omega_solvers/src/solver_graph_reconciliation.rs | Compares Γ_raw(x) = ‖D x‖₁,w with Γ_quot(x) = min_u ‖D x + A u‖₁,w: decides agreement at every x by testing all 2^m sign vertices for feasibility (table of extensions, or a Farkas certificate and an explicit x with a gap); decides zero-test agreement im D ∩ im A = 0 by ranks or a kernel witness | Exact (BigRational) | DER-255 (Gamma reconciliation by sign-vertex tables); `fm/lean/Math/WitnessedDifference/GammaReconciliation.lean` | FILLS-GAP | Direct match to DER-255. The checkers live in `omega_functional::gamma_reconciliation` (other slice); this file is the search. Tests: D = (1,1), A = (1,0) gives raw 2, quotient 1 and a replayed Farkas certificate; weights (2,3) give 5 and 3; A = (1,−1) agrees at all 4 vertices; D = A disagrees on the zero test; budget 0 refuses. Exponential in the number of rows. |
| omega_solvers/src/solver_convex_finite_hull.rs | Exact membership of a rational vector in the convex hull of a declared finite family: either convex weights or a separating functional and threshold, each re-verified; transport of a decomposition through a linear map | Exact (BigRational) | DER-200 (CHSH floor over the sixteen local assignments), DER-201, DER-164; `fm/lean/Math/WitnessedDifference/ChshRepairFloor.lean`, `ContextualFractionCertificates.lean`, `LocalStrategyCapacity.lean` | FILLS-GAP | `ConvexDecomposition::verify` (162-190) and `SeparatingWitness::verify` (234-250) are small standalone checkers. `decide_membership` reduces to the weighted-L1 simplex with a penalty construction (285-340). The doc states it does not decide separability over all product states. One test: the midpoint of {0,2} is a member, 3 is separated, transport through ×2 replays. Limit 256 members and 256 coordinates. |
| omega_solvers/src/solver_crn_deficiency.rs | For a chemical reaction network: complexes n, linkage classes ℓ, stoichiometric rank s over Q, deficiency n − ℓ − s, weak reversibility | Exact (BigRational elimination) | none | SKIP | Chemical reaction network theory; outside the theory here. No test of the calculator in the file (only the generated boundary record). |
| omega_solvers/src/solver_convex_vertex_enum.rs | (a) Convex-hull membership by exhausting affinely independent supports of size ≤ d+1, with a weight witness; (b) vertices of {E x = e, A x ≤ b} by exhausting active sets; (c) the packing LP max Σx, x ≥ 0, A x ≤ b with a primal/dual certificate; (d) reverse-search vertex traversal from a seed vertex | Exact (BigRational) | DER-201, DER-164 (contextual fraction as a packing LP with a dual certificate), DER-200; `fm/lean/Math/WitnessedDifference/ContextualFractionCertificates.lean`, `CfNegativeMassFixtures.lean` | FILLS-GAP | `verify_packing_witness` (353-372) is the dual-certificate check for a noncontextual-fraction style LP; the comment at 376-378 names "strongly contextual support models". Tests are real: membership with a tampered witness rejected and budget 13 vs 14; the unit square's four vertices; packing optima compared with a complete integer grid over 80 right-hand sides (606-629). The reverse search (664-1018) has no test in this file. Depends on `linear_algebra::exact_field` and `omega_combinatorics` (other slices). |
| omega_solvers/src/solver_gauge_yang_mills.rs | Returns a record about a gauge group on a named 4-manifold: "perturbative descent", "obstruction source", "mass gap expected", an instanton moduli dimension, a "Gribov dimension", exp(−8π²/g²), and a truth value | Float for the scale; the rest are constants and integer formulas | Name overlap only with IMG-07 (finite lattice gauge theory); nothing here is a lattice computation | SUSPECT | Literals presented as computations. `pi3_order` returns 0 for every group (39-41). `DescentDatum::compute_obstruction` ignores its data and returns `descent_possible: true`, class 0 (54-62). `BVAction::pure_yang_mills` has an empty field list and `cme_holds: true` (104-109), so "perturbative descent" is always true and the field counts are always 0. `mass_gap_expected` is `non-abelian && obstruction != None` (443) and for any SU(n) the obstruction is never `None`, so SU(3) on R⁴ yields `OmegaTruthValue::True` (test 766-772). The moduli-dimension test comment (823-826) says the true value is 5 and the formula gives 2, then asserts only `dim >= 0`. The module header does say these are "model diagnostics, not certificates". |
| omega_solvers/src/solver_spectrum_laplacian.rs | Eigenvalues of δᵀδ + V by cyclic Jacobi rotations, with residuals; exp of a skew matrix; imaginary-time decay ratios; weighted change of variables; and one exact piece: `parity_shadow_check` (d1 d0 = 0 over the integers, and the mod-2 pattern of d0 is the same under re-orientation) | Float (f64), except `parity_shadow_check` (i128, unchecked `+=`) | `parity_shadow_check`: DER-13 (F2 vs Z coboundary, orientation), DER-155. The rest: none | REFERENCE | States its scope as finite real-symmetric truncations and numerical evidence. The exact parity check (716-765) is 50 lines and has no test in this file. Tests cover symmetrize, non-skew refusal, and λ = 2 for one edge. |
| omega_solvers/src/solver_spectrum_periodic.rs | Generalized eigenvalues of a periodic 1-D finite-volume Laplacian on a non-uniform mesh with exact rational gaps (checked exactly to sum to 1, conditioning checked exactly), solved in f64 with residual and orthogonality gates and comparison to (2πk)²; plus closed-form uniform cycle and path modes 4n² sin²(πk/n) with stated error bounds | Float for all spectra (inputs and gates exact) | DER-176/177 and the finite-to-continuum rung only by theme; `lean4/FiniteToContinuum/*` has no spectral statement | REFERENCE | Calls itself a "numerical falsifier" and marks its analytic interval as resting on an "unmechanized premise" (206-211). Not for the exact port. Depends on `omega_types::refinement_tower::PositiveRational` (not read, see below). Tests exercise the residual gates and interval classification on hand-built 2×2 data, not a full solve. |

### omega_solvers totals

56 of 56 files read in full (30,597 lines). Verdicts by file: PORT-NOW 10, FILLS-GAP 13, REFERENCE 8, SKIP 17, SUSPECT 8.

Shared dependencies the PORT-NOW files need from other legacy crates (other slices): `omega_functional::phi1` (certificate replay: `verify_exact_certificate`, `evaluate_exact_witness`), `omega_functional::gamma2` (‖d1 x‖₁ and the d1 d0 = 0 check), `omega_policy::trichotomy::classify_exact`, `linear_algebra::exact_field::elimination` (rank, solve with inconsistency certificate, kernel basis, rref), `omega_holonomy::CellComplex`. `solver_lp_standard_form.rs`, `solver_convex_farkas_feasibility.rs`, `solver_sat_dpll.rs`, `cert_normal_forms/tsnf.rs`, `cert_normal_forms/micnf.rs`, `solver_graph_phi1_distance.rs` (apart from its final replay) and the `minimize` routine in `solver_lp_phi1_quotient.rs` need only `num-bigint`/`num-rational`.

Recurring test defect: 15 files have as their only test a generated function `rejects_invalid_boundary_mutant` that asserts `Ok(1).is_ok()` and `Err(..).is_err()`, or a generated `BoundaryRecord` test unrelated to the file. Files: cert_hodge_decomp, cert_phi1_distribution, data_computation_carrier, data_hodge_packet, finite_belief_game, finite_stream_interpreter, solver_lp_bounded_candidate, solver_neville_aitken_enclosure, solver_flow_network_simplex, solver_flow_gomory_hu (self-literal test); solver_cohomology_simplicial_l1, solver_hodge_rational_decomp, solver_lp_phi1_boundary, solver_sat_multiscale_repair, solver_crn_deficiency (boundary-record test only).

## omega_types (8 of 102 files read)

These eight were chosen by name as the most likely to hold mathematics. Most of the file bodies turned out to be data wrappers plus the same generated boundary record.

| Path | What it computes | Exact or float | Omega Codex match | Verdict | Notes |
|---|---|---|---|---|---|
| omega_types/src/gf2.rs | Sparse vectors over F2 (sorted support lists) with addition by symmetric difference and weight; a row-list matrix container | Exact | DER-13, DER-254, DER-155 need F2 rank, which is not here | REFERENCE | No elimination, rank or solve. `Gf2Matrix` (73-87) only stores rows. The only test (180-205) is the generated boundary record; `CochainVector::add` is untested here. |
| omega_types/src/exact_domain.rs | Input policy for rational text: canonical reduced p or p/q, a bit cap on the denominator, and refusal of denominators ≥ 10⁷ made only of 2s and 5s | Exact (BigUint) | none | SKIP | Input admission policy for prices and work units. Real tests, including that the policy is not closed under addition (254-276), which the doc states. |
| omega_types/src/primitive_difference.rs | A boxed predicate "x and y are zero-difference related" and a check that a function agrees on the related pairs in a supplied list | n/a | DER-01, DER-05; `fm/lean/PrimitiveDifference.lean` | SUSPECT | Weaker than its doc. `factors_through` (69-75) is documented as "phi factors through the residual quotient" and is exactly `invariant_on` over whatever pairs the caller lists; an empty list returns true. The header cites Lean backing `OmegaCore.PrimitiveDifference`; nothing in this file checks against it. `PrimitiveDifferenceJudgment` (11-19) is a record of strings and one bool. The only test is the generated boundary record. |
| omega_types/src/finite_causal_poset.rs | Checks that a declared relation on ≤ 128 named regions is irreflexive and transitive (every composite present) | Exact | TFQ-0550; nearest Python `wdp/chapters/ch06_succession_order.py` `is_reachability_strict_partial_order` (not compared line by line) | REFERENCE | `try_strict_order` (137-149). It checks a relation as given; it does not compute reachability. `Site`, `CohomologyGroup`, `PresheafMarker` (25-33) are empty marker types. Tests: a 3-chain passes; a missing composite and a loop are refused. |
| omega_types/src/quotient.rs | Checks that a list of classes is a partition of 0..n and agrees with a class map | Exact | DER-08, TFQ-0553 (data shape only) | REFERENCE | `PartitionWitness::try_from_classes` (57-75). `CongruenceCoreQuotient` is a plain record; nothing here computes a quotient. Two small real tests. |
| omega_types/src/quotient_mass.rs | Record holding an exact scalar (or interval) with two hash labels; refuses negative or malformed values | Exact | DER-51 (name only) | SKIP | Data wrapper around a value computed elsewhere. |
| omega_types/src/obstruction_mass.rs | Serde wrapper that replays a Phi1 primal-dual certificate on every deserialization | Exact (delegates) | DER-50 (wrapper only) | SKIP | Serialization. The test fixture (156-166) is a usable hand example: ω = (3,2), d0 = [[1],[0]], α = 3, residual (0,2), dual (0,1), value 2. |
| omega_types/src/closure_defect.rs | Display copy of an exact Γ2 value as a string plus an f64 that is refused when it would round to 0 or infinity | Display float only | none | SKIP | Display and DTO plumbing. |

## Not read

227 files, 100,078 lines. Reason: the slice is 132,445 lines and could not be read in one reviewer context; the attempt to split it across helper agents failed because the session's agent limit was already reached. Reading stopped after omega_solvers (complete) and the eight omega_types files above. No verdict is given or implied for any file below. A machine-readable copy of this list (path, tab, line count) is at `C:\Users\a343o\AppData\Local\Temp\claude\5c5c460c9bb20e9e\7562e5a1-3d45-4547-8e1a-30af4fd8e5fb\scratchpad\s10_not_read.txt`.

Unread files most likely to matter for the theory, judged by name and size only (not by content): `omega_types/src/q_continuum.rs` (2,096), `refinement_tower.rs` (968; `solver_spectrum_periodic.rs` depends on its `PositiveRational`), `detector_adequacy.rs` (1,043), `observer_quotient.rs`, `observer_comparison.rs`, `dual_witness.rs`, `l1_projected_vector.rs`, `gauge_sep_cert.rs`, `fredholm_index.rs`, `sign_*.rs`, `prime.rs`, `power_series.rs`, `infinity_groupoid.rs`; in auto_p: `compiler/heyting_check.rs`, `predual_norm.rs`, `light_cone.rs`, `planck_calibration.rs`, `cubical_trace.rs`, `string_diagram.rs`, `braid_schedule.rs`. By name, omega_contracts looks like governance and registry plumbing, and `python_case_v1.rs`, `python_unicode_v1.rs`, `python_alnum_v1.rs` look like Unicode tables; that is a guess from names and must not be read as a SKIP verdict.

### auto_p (36 files, 30799 lines)

- `auto_p/src/benches/ptir_emission_benchmark.rs` (259)
- `auto_p/src/bin/autop_check.rs` (713)
- `auto_p/src/bin/autop_sql_nf.rs` (301)
- `auto_p/src/compiler/analysis/mod.rs` (126)
- `auto_p/src/compiler/analysis/module_dependency_graph.rs` (412)
- `auto_p/src/compiler/ast/auto_p_ast.rs` (458)
- `auto_p/src/compiler/ast/mod.rs` (128)
- `auto_p/src/compiler/boundary_check.rs` (3967)
- `auto_p/src/compiler/braid_schedule.rs` (1063)
- `auto_p/src/compiler/codegen.rs` (1350)
- `auto_p/src/compiler/cubical_trace.rs` (473)
- `auto_p/src/compiler/eager_validator.rs` (1002)
- `auto_p/src/compiler/emitter.rs` (678)
- `auto_p/src/compiler/heyting_check.rs` (82)
- `auto_p/src/compiler/lambda_emitter.rs` (632)
- `auto_p/src/compiler/lexer.rs` (1062)
- `auto_p/src/compiler/lifetime_check.rs` (1150)
- `auto_p/src/compiler/light_cone.rs` (170)
- `auto_p/src/compiler/mod.rs` (123)
- `auto_p/src/compiler/multi_module.rs` (976)
- `auto_p/src/compiler/parser.rs` (5848)
- `auto_p/src/compiler/phase_wiring.rs` (667)
- `auto_p/src/compiler/planck_calibration.rs` (91)
- `auto_p/src/compiler/predual_norm.rs` (110)
- `auto_p/src/compiler/ptir.rs` (1408)
- `auto_p/src/compiler/ptir_bytecode.rs` (1084)
- `auto_p/src/compiler/resource_graph.rs` (667)
- `auto_p/src/compiler/rewrite_proof.rs` (679)
- `auto_p/src/compiler/sql_normal_form.rs` (688)
- `auto_p/src/compiler/streaming_compiler.rs` (537)
- `auto_p/src/compiler/string_diagram.rs` (2420)
- `auto_p/src/compiler/symbol_table.rs` (569)
- `auto_p/src/lib.rs` (138)
- `auto_p/src/stubs/omega_engine.rs` (110)
- `auto_p/src/stubs/omega_engine_os.rs` (352)
- `auto_p/src/stubs/topos.rs` (306)

### omega_contracts (97 files, 38569 lines)

- `omega_contracts/build.rs` (768)
- `omega_contracts/src/artifact_policy.rs` (431)
- `omega_contracts/src/audit.rs` (1025)
- `omega_contracts/src/audit_declarations.rs` (211)
- `omega_contracts/src/authorization_basis.rs` (723)
- `omega_contracts/src/bin/attest_build.rs` (78)
- `omega_contracts/src/bin/evidence_gate.rs` (69)
- `omega_contracts/src/binding.rs` (430)
- `omega_contracts/src/build_attestation.rs` (175)
- `omega_contracts/src/certificate_promotion.rs` (1079)
- `omega_contracts/src/contracts_contract.rs` (427)
- `omega_contracts/src/contract_descriptors.rs` (1923)
- `omega_contracts/src/contract_images.rs` (191)
- `omega_contracts/src/contract_property_witnesses.rs` (196)
- `omega_contracts/src/corpus_ids.rs` (30)
- `omega_contracts/src/council_canon.rs` (462)
- `omega_contracts/src/council_decision_wire.rs` (369)
- `omega_contracts/src/council_standard_decision.rs` (764)
- `omega_contracts/src/descriptors.rs` (90)
- `omega_contracts/src/descriptors_bindings.rs` (419)
- `omega_contracts/src/descriptors_laws.rs` (761)
- `omega_contracts/src/descriptors_product_spine.rs` (1152)
- `omega_contracts/src/enforcement.rs` (83)
- `omega_contracts/src/enforcement_artifacts.rs` (560)
- `omega_contracts/src/enforcement_generated.rs` (149)
- `omega_contracts/src/enforcement_governance.rs` (115)
- `omega_contracts/src/enforcement_governance_blackrod.rs` (1451)
- `omega_contracts/src/enforcement_governance_errors.rs` (323)
- `omega_contracts/src/enforcement_governance_woland.rs` (659)
- `omega_contracts/src/enforcement_macros.rs` (628)
- `omega_contracts/src/evidence_manifest.rs` (743)
- `omega_contracts/src/file_contract_substring.rs` (89)
- `omega_contracts/src/functional_property_witnesses.rs` (277)
- `omega_contracts/src/improvement.rs` (119)
- `omega_contracts/src/improvement_canonical_json.rs` (217)
- `omega_contracts/src/improvement_ids.rs` (272)
- `omega_contracts/src/improvement_types.rs` (655)
- `omega_contracts/src/in_code_contracts.rs` (290)
- `omega_contracts/src/kinds.rs` (335)
- `omega_contracts/src/lib.rs` (154)
- `omega_contracts/src/mub_domain_ownership.rs` (238)
- `omega_contracts/src/nomos_urn.rs` (448)
- `omega_contracts/src/nomos_urn_golden_parity.rs` (332)
- `omega_contracts/src/normal_forms.rs` (293)
- `omega_contracts/src/no_authority.rs` (186)
- `omega_contracts/src/omega_contract_binding_audit.rs` (227)
- `omega_contracts/src/operator_gauge.rs` (610)
- `omega_contracts/src/published_corpus.rs` (363)
- `omega_contracts/src/registry.rs` (141)
- `omega_contracts/src/registry_math_corpus.rs` (389)
- `omega_contracts/src/registry_projections.rs` (449)
- `omega_contracts/src/registry_v1_loader.rs` (484)
- `omega_contracts/src/registry_v1_types.rs` (638)
- `omega_contracts/src/registry_v1_validate.rs` (348)
- `omega_contracts/src/registry_v1_vocabulary.rs` (204)
- `omega_contracts/src/runtime.rs` (164)
- `omega_contracts/src/runtime_subsystem.rs` (198)
- `omega_contracts/src/schema.rs` (514)
- `omega_contracts/src/sealed.rs` (100)
- `omega_contracts/src/three_role_authority.rs` (331)
- `omega_contracts/src/traits.rs` (144)
- `omega_contracts/src/traits_analysis.rs` (375)
- `omega_contracts/src/traits_authority_laws.rs` (436)
- `omega_contracts/src/traits_candidates.rs` (225)
- `omega_contracts/src/traits_evidence.rs` (792)
- `omega_contracts/src/traits_execution.rs` (322)
- `omega_contracts/src/traits_fixed_layer.rs` (289)
- `omega_contracts/src/traits_governance.rs` (321)
- `omega_contracts/src/traits_identity.rs` (112)
- `omega_contracts/src/traits_intake.rs` (140)
- `omega_contracts/src/traits_operators.rs` (248)
- `omega_contracts/src/traits_representation.rs` (108)
- `omega_contracts/src/traits_structure.rs` (337)
- `omega_contracts/src/validate.rs` (1474)
- `omega_contracts/src/validate_architecture.rs` (507)
- `omega_contracts/src/validation.rs` (107)
- `omega_contracts/src/validation_artifact.rs` (224)
- `omega_contracts/src/validation_assertions.rs` (227)
- `omega_contracts/src/validation_decision.rs` (132)
- `omega_contracts/src/validation_file_audit.rs` (186)
- `omega_contracts/src/validation_generated.rs` (110)
- `omega_contracts/src/validation_invariant_atlas.rs` (804)
- `omega_contracts/src/validation_lean_obligations.rs` (425)
- `omega_contracts/src/validation_registry.rs` (112)
- `omega_contracts/src/validation_rules.rs` (595)
- `omega_contracts/src/validation_source_bindings.rs` (787)
- `omega_contracts/src/validation_validator.rs` (145)
- `omega_contracts/src/validation_violation.rs` (165)
- `omega_contracts/src/witness.rs` (200)
- `omega_contracts/src/witness_capability.rs` (158)
- `omega_contracts/src/witness_directive.rs` (259)
- `omega_contracts/src/witness_empirical.rs` (505)
- `omega_contracts/src/witness_evidence.rs` (524)
- `omega_contracts/src/witness_law_checker.rs` (848)
- `omega_contracts/src/witness_property_macros.rs` (309)
- `omega_contracts/src/witness_totality_macros.rs` (250)
- `omega_contracts/src/witness_witness.rs` (118)

### omega_types (94 files, 30710 lines)

- `omega_types/src/analysis_kernel.rs` (154)
- `omega_types/src/architecture_loop.rs` (86)
- `omega_types/src/authority.rs` (1136)
- `omega_types/src/authority_effect_label.rs` (199)
- `omega_types/src/authority_index.rs` (209)
- `omega_types/src/authority_lattice.rs` (295)
- `omega_types/src/calculus_types.rs` (99)
- `omega_types/src/candidate.rs` (193)
- `omega_types/src/category.rs` (250)
- `omega_types/src/category_base.rs` (240)
- `omega_types/src/category_errors.rs` (41)
- `omega_types/src/causal_trace.rs` (221)
- `omega_types/src/ceiling.rs` (250)
- `omega_types/src/coherence_structures.rs` (275)
- `omega_types/src/coherence_world.rs` (133)
- `omega_types/src/context_outcome.rs` (384)
- `omega_types/src/ddc_op.rs` (122)
- `omega_types/src/descent_packet.rs` (301)
- `omega_types/src/detector_adequacy.rs` (1043)
- `omega_types/src/diagnostic_vector.rs` (325)
- `omega_types/src/discrete_bundle.rs` (123)
- `omega_types/src/domain_types.rs` (339)
- `omega_types/src/dual_witness.rs` (292)
- `omega_types/src/epistemic_sieve.rs` (299)
- `omega_types/src/evaluation_trajectory.rs` (143)
- `omega_types/src/everett_dag_state.rs` (165)
- `omega_types/src/execution_record.rs` (390)
- `omega_types/src/expr.rs` (197)
- `omega_types/src/failures.rs` (92)
- `omega_types/src/fda.rs` (278)
- `omega_types/src/fragment_delta.rs` (127)
- `omega_types/src/fragment_importance.rs` (68)
- `omega_types/src/fredholm_index.rs` (361)
- `omega_types/src/gauge_sep_cert.rs` (245)
- `omega_types/src/index_build_error.rs` (104)
- `omega_types/src/infinity_groupoid.rs` (164)
- `omega_types/src/integral_test.rs` (112)
- `omega_types/src/invariant_packet.rs` (328)
- `omega_types/src/ir.rs` (339)
- `omega_types/src/jcs.rs` (5)
- `omega_types/src/l1_projected_vector.rs` (252)
- `omega_types/src/labeled.rs` (532)
- `omega_types/src/lanczos_types.rs` (92)
- `omega_types/src/lattice_region.rs` (98)
- `omega_types/src/lib.rs` (369)
- `omega_types/src/linear_algebra_types.rs` (90)
- `omega_types/src/mcts_scheduler.rs` (250)
- `omega_types/src/monoidal_types.rs` (133)
- `omega_types/src/morphism_id.rs` (100)
- `omega_types/src/node_id.rs` (164)
- `omega_types/src/observer.rs` (383)
- `omega_types/src/observer_comparison.rs` (719)
- `omega_types/src/observer_family.rs` (189)
- `omega_types/src/observer_quotient.rs` (338)
- `omega_types/src/operad.rs` (97)
- `omega_types/src/operator.rs` (192)
- `omega_types/src/operator_metadata.rs` (81)
- `omega_types/src/operator_signature.rs` (120)
- `omega_types/src/packet.rs` (569)
- `omega_types/src/power_series.rs` (156)
- `omega_types/src/prime.rs` (184)
- `omega_types/src/proof_state.rs` (187)
- `omega_types/src/python_alnum_v1.rs` (869)
- `omega_types/src/python_case_v1.rs` (3676)
- `omega_types/src/python_unicode.rs` (236)
- `omega_types/src/python_unicode_v1.rs` (2324)
- `omega_types/src/q_continuum.rs` (2096)
- `omega_types/src/reasoning_kernel.rs` (149)
- `omega_types/src/refinement_tower.rs` (968)
- `omega_types/src/refusal_class.rs` (277)
- `omega_types/src/refusal_monad.rs` (270)
- `omega_types/src/routing.rs` (274)
- `omega_types/src/safe_step_result.rs` (89)
- `omega_types/src/sign_cancellation.rs` (102)
- `omega_types/src/sign_graph_types.rs` (196)
- `omega_types/src/sign_topology.rs` (161)
- `omega_types/src/sign_value.rs` (112)
- `omega_types/src/solver_config.rs` (73)
- `omega_types/src/solver_error.rs` (342)
- `omega_types/src/status_vocabulary.rs` (217)
- `omega_types/src/string_topology.rs` (108)
- `omega_types/src/structural_intake.rs` (251)
- `omega_types/src/symplectic_witnesses.rs` (170)
- `omega_types/src/s_level.rs` (186)
- `omega_types/src/terminal_status.rs` (384)
- `omega_types/src/tolerant_float.rs` (202)
- `omega_types/src/trace_artifact.rs` (209)
- `omega_types/src/trace_artifact_id.rs` (133)
- `omega_types/src/trace_step.rs` (134)
- `omega_types/src/utc_text.rs` (254)
- `omega_types/src/verdict_encoding.rs` (314)
- `omega_types/src/witness.rs` (129)
- `omega_types/src/xi_diagnostic.rs` (268)
- `omega_types/src/zero_sum_types.rs` (115)

## Top findings

Coverage first: 64 of 291 files were read. Everything below is about omega_solvers and eight omega_types files only.

1. PORT-NOW. `omega_solvers/src/solver_lp_standard_form.rs`: exact two-phase Bland simplex for min c·x, A x = b, x ≥ 0 with a primal/dual `verify`. About 250 lines, needs only `num-rational`. Closest match to `wdp/obstruction.py` `solve_standard_lp` / `verify_standard_lp`.
2. PORT-NOW. `omega_solvers/src/solver_lp_exact_simplex.rs`: exact weighted-L1 projection min ‖target − Mγ‖₁,w with a dual witness (Mᵀy = 0, |y| ≤ w, y·target = value). Tested against an independent enumeration on 75 cases. Matches `exact_quotient_l1`, `po/dual_certifier.py` `solve_exact_l1_lp`, `dual_witness_lps.py`.
3. PORT-NOW. `omega_solvers/src/solver_lp_phi1_quotient.rs` lines 212-381: an 80-line dense exact LP (`minimize`) and the primal/dual pair built on it; simplest route to Phi1 with a certificate. Lines 383-1185 add the closure-constrained variant for d1 d0 = K ≠ 0 (FILLS-GAP for DER-120).
4. PORT-NOW. `omega_solvers/src/cert_cohomology_c011.rs` `check_c011` (598-669) and `solver_cohomology_simplicial_l1.rs` `QuotientCertificate`: the certificate checks behind `verify_quotient_certificate` / `verify_dual_witness_certificate`.
5. PORT-NOW. `omega_solvers/src/cert_cohomology_admission.rs` (195-286) with `data_cochain_packet.rs` and `data_repair_packet.rs`: exact / closed-non-exact / not-closed classification of a 1-cochain with a certificate for each case, dim H¹ from exact ranks, and membership in im d0 with a preimage. Matches DER-54, DER-51, TFQ-0546 and `classify_signature`.
6. PORT-NOW (as test oracle). `omega_solvers/src/solver_graph_phi1_distance.rs`: spanning-forest enumeration of the same graph L1 repair, independent of the simplex. Its fixtures (4 with 8 forests, 9 with 54 forests, weighted 1/2) are good acceptance values.
7. FILLS-GAP. `omega_solvers/src/solver_graph_reconciliation.rs`: raw versus quotient Γ by sign-vertex tables with Farkas certificates. Direct match to DER-255.
8. FILLS-GAP. `omega_solvers/src/solver_convex_farkas_feasibility.rs` (DER-202) and `solver_convex_finite_hull.rs` / `solver_convex_vertex_enum.rs` (DER-200, DER-201, DER-164): exact feasibility with Farkas multipliers, convex-hull membership with a separating functional, and a packing LP with a dual certificate.
9. FILLS-GAP. `omega_solvers/src/solver_sat_dpll.rs`: exact DPLL for "not both" and "exactly one per context" constraints with a deletion-minimal core. It decides existence of a 0/1 valuation, which DER-94 / DER-116 need and which the one-sided gcd test listed in ERRATA.md does not.
10. FILLS-GAP. `omega_solvers/src/solver_hodge_rational_decomp.rs` + `cert_hodge_decomp.rs` (DER-199), `cert_normal_forms/tsnf.rs` `smith_normal_form` (DER-253, factors only), `cert_normal_forms/micnf.rs` (DER-156), `data_difference_ledger.rs` class partition in Q¹ (DER-51).
11. SUSPECT. `omega_solvers/src/solver_descent_gradient.rs`: the "guarded descent" gate rejects on every path (lines 221, 242, 261) and never constructs an accept. Tests named "accepts ..." with comments "Must ACCEPT" assert `Reject` (482-493, 511-522, 543-550, 610).
12. SUSPECT. `omega_solvers/src/solver_gauge_yang_mills.rs`: constants returned as analysis results (`pi3_order` = 0 at 39-41, `compute_obstruction` fixed at 54-62, empty BV complex with `cme_holds: true` at 104-109); "mass gap expected" is true for every SU(n) and is exported as `OmegaTruthValue::True`.
13. SUSPECT. `omega_solvers/src/solver_sat_unsat_core.rs`: `CadicalUnsatCoreLocalizer::localize` (106-118) always returns `None`; the helpers return empty or false; the test module is empty. `solver_sat_multiscale_repair.rs` has no SAT content and always reports `Resolution` (144).
14. SUSPECT. Float where an integer or decision is reported: `solver_cohomology_sheaf.rs` gets cohomology dimensions from f64 singular values and hides rank inconsistency with `saturating_sub` (line 49); `solver_cohomology_mayer_vietoris.rs` is titled Mayer–Vietoris and computes only null spaces of difference maps, with an unused hash helper; `cert_lggr_soundness.rs` `nec_check` (423-433) returns a bare bool from an f64 rank while the doc calls it decidable.
15. SUSPECT. Tests that test nothing: 15 omega_solvers files have as their only test a generated self-literal (`Ok(1).is_ok()`) or an unrelated `BoundaryRecord` check, including files with real mathematics (`cert_hodge_decomp.rs`, `solver_neville_aitken_enclosure.rs`, `finite_belief_game.rs`, `solver_flow_network_simplex.rs`, `solver_flow_gomory_hu.rs`, `data_computation_carrier.rs`). The comment `Mutation Accounting: killed=6, survived=0` on nearly every file is a literal. `cert_phi1_distribution.rs` binds its certificates to Lean files that the source itself says are absent (48-53, 731-736). `tsnf.rs` reports an "Euler–Poincaré" check that is an identity (338-353).
