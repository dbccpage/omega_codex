# Review of least-action-mechanization

Status: draft, awaiting human review. AuthorityEffect: None.

Scope: the commits from 6e4f3244 (base) to 1f3ed6e5 (head), 14 commits. They add 11 DAG nodes, TFQ-2648 to TFQ-2658. They edit the bottlenecks of TFQ-2640 (VAR-GRAPH-LEIBNIZ-IFF-ASYMMETRIC) and TFQ-2644 (VAR-FISHER-VARIATION-IS-BOHM-POTENTIAL). They also add or change:

- the Lean modules `lean4/VarietyFisher.lean`, `lean4/ClassicalActionCounterexamples.lean` and `fm/lean/Math/Combinatorics/VarietyGraph.lean`, which build on `fm/lean/Math/Analysis/ClassicalActionWave.lean`;
- the receipt `evidence/lean_receipts/least_action_lean_replay.json`;
- the Rust crates `classical_action_wave`, `variety_graph`, `variety_fisher` and `least_action_replay`;
- `evidence/least_action/`.

The statements are reviewed as they stand at 1f3ed6e5. The rule applied: PROVED_LEAN only if Lean declarations in the repository state the node's full statement and compile with only propext, Classical.choice and Quot.sound. COMPUTATIONALLY_CHECKED only if the code and its recorded outputs carry the full statement at the stated range.

Method:

- **Instructions.** I read the overclaim-hunter skill and its rubric and followed Steps 1 to 4.
- **Scanner.** `scripts/overclaim_scan.py` (last changed in 60800a41) ran in-process, with `load_diff(root, "6e4f3244")` and `scan()`, at 1f3ed6e5.
- **Lean rebuilt, in a scratch directory outside the repository.** Lean 4.35.0 compiled `ClassicalActionWave`, `VarietyFisher`, `ClassicalActionCounterexamples` and `VarietyGraph`, in that order. The executable's SHA-256 begins bf8d54e4, the same as in the receipt. All four exit 0.
  - A `#print axioms` audit of the 30 declarations cited by the six Lean nodes matches the receipt row for row:
    - `aut_of_indiff_all` uses [propext, Quot.sound];
    - `path3_K01` uses [propext];
    - `automorphism_indiff`, `indiff_zero`, `k_ge_one` and `r_ge_one` use no axioms;
    - every other declaration uses the three allowed axioms.
  - The sources' SHA-256 hashes equal the receipt's. `imports_sha256` equals the hash of `ClassicalActionWave.lean`.
- **Lean mutation files, recompiled in scratch.** Each mutant fails, and each control compiles, exactly as recorded:
  - `evidence/least_action/variety_fisher/mutations/` m1 to m6;
  - `evidence/least_action/classical_action_counterexamples/mutations/` m1 to m6, with the recorded error counts;
  - `evidence/least_action/variety_graph_lean/mutations/` m1 to m7 and m2_equivalent, with errors at the recorded line and column.
- **Cargo runs.** All used `--offline` and a scratch target directory, with `WRITE_EVIDENCE` and `TFQM_WRITE_EVIDENCE` unset.

  | Crate | Default tests | Ignored release tests |
  |---|---|---|
  | `tfqm_classical_action_wave` | 95 passed, 2 ignored (debug); 95 passed (release) | Not run: `reference_agreement.rs:39-43` and `mutation_campaign.rs:263-267` rewrite committed files without a guard |
  | `tfqm_variety_graph` | 26 passed, 1 ignored | `seven_points_pinned` ok |
  | `tfqm_variety_fisher` | 27 passed, 2 ignored | Both ok, `full_table_matches_the_recorded_table` included |
  | `least_action_replay` | 79 passed in 24 of 25 runs | Not applicable |

  - In the first of the 25 harness runs, `run_reads_the_files_after_a_refusal_and_a_failed_receipt_write_leaves_nothing_in_place` failed once. That test passed alone and in the 24 later runs. The failure message was not captured.
  - `cargo clippy --all-targets` (clippy 0.1.97) reports no warnings for `tfqm_classical_action_wave`. It reports 2 style warnings for `tfqm_variety_graph` and 7 for `tfqm_variety_fisher`. Those two nodes do not claim to be free of clippy warnings.
- **Harness check.** `least_action_replay --check` ran on a `git archive` copy of 1f3ed6e5. It prints "the Lean receipt matches the working tree (6 rows)" and "the verification record matches the working tree", and exits 0.
  - I also recomputed the SHA-256 of the five expected-output files in the working tree. All five equal the values in `evidence/least_action/verification.json`.
- **Other checks at 1f3ed6e5.**
  - `dag/derivations/implementation/validate_derivation_dag.py --repo-root .` gives nodes=1026, routes=1034, records=1078, failures=0.
  - `scripts/build_readme_facts.py --check` reports the README facts as stale. That is at 1f3ed6e5; at d7e1d1a2 it reports them current. See the corrections.
- **Independent recomputation in scratch, exact arithmetic only.** None of these scripts is committed.
  - SymPy for the classical-action cases.
  - `fractions.Fraction` for the finite variety.
  - A C program that prints canonical forms (the minimum edge mask over all relabellings) with automorphism counts. A Python computation of K_ij on those forms.
  - Finite rings F_p[x]/(x^p) and F_p[x,t]/(x^p,t^p), to check that the hypotheses of the counterexample theorems can be met.
- **Timing.** The head moved during the review. The Lean rebuild, the Lean mutations, the engine cargo runs and the recomputation used the tree at d7e1d1a2. The one later commit, 1f3ed6e5, changes the harness crate and its README and mutation list. It changes the `checked_at` line of the Lean receipt and adds `evidence/least_action/verification.json`. It touches no Lean module, no engine crate, no DAG text and no node page. The scanner, validator, README check, harness tests and `--check` were rerun at 1f3ed6e5.

Result: 9 nodes reviewed with verdicts: 5 FULL, 4 NARROWED, 0 OVERCLAIM. The two OPEN ledger nodes and the two bottleneck edits are text-checked below. No node was raised, and no status change is proposed.

Corrections to the PR's own text, worst first:

- **CAW-RESIDUAL-ENGINE-RUST.** The statement (dag/derivation_dag.json:21958) says "two exact branches give residuals that cancel in their sum". The branches in `code/rust/src/classical_action_wave/cases.rs:700-755` are a = 2 + cos x and a = 2 - cos x, with phi = V = 0. Both classical equations hold for them. Their doubled residuals are S/E = -hbar^2 cos(x)/m and +hbar^2 cos(x)/m (SymPy), so neither branch is exact. The Python reference says "two non-exact branches" (`evidence/classical_action_wave/checks/classical_action_wave_check.py:28`).
  - The same statement calls the decided quantity "2 m S[a e^{i phi/hbar}] / e^{i phi/hbar}". The engine decides S/E with S = 2 i hbar psi_t + (hbar^2/m) Lap psi - 2 V psi (`wave.rs:10`). That is twice the undoubled residual, with no factor m. The zero verdicts agree, because m is invertible. The witness values (-1/2, -1/2, 1/4, 36/125) are values of the engine's S/E.
  - Corrected text is in the table.
- **VAR-SMOLIN-FINITE-VARIETY-READINGS-RUST.** Item (4) is stated for every N. The bottleneck (dag/derivation_dag.json:21893) opens "Observations on the listed N only: nothing here is a bound". Item (4) is a hand identity: the comment at `code/rust/src/variety_fisher/lib.rs:1436-1441` gives the three-term cancellation. It is checked exactly for N = 2..14 (`:1442`), and its closed form for N <= 24 and N = 32, 64, 100, 200 (`:1554`, `:1560`). It also contains a bound, "at least 4(N-1)(N-2)/N".
  - Readings K2 and K3 give the same term by definition (`lib.rs:296-302`). So the "nine settings" are six distinct ones, and the 30 series of item (5) hold at most 20 distinct ones (17 on the table).
  - Corrected text is in the table.
- **VAR-FISHER-EL-IS-Q-LEAN.** The last sentence says "With 8 k = hbar^2 mi ... this is Q = -(hbar^2/2m) Lap(sqrt rho)/sqrt rho (eq. 52): the coefficient 1/8 of eq. 31 gives exactly the 1/2 of eq. 52." None of the four cited declarations has a hypothesis 8 k = h*h*mi:
  - `fisher_el_eq_q` (VarietyFisher.lean:62);
  - `fisher_el_eq_q2` (:80);
  - `fisher_el_eq_q3` (:89);
  - `fisher_variation_is_bohm_potential` (:195).

  Q is not defined in Lean. Reading -4 k (D D a) ai as -(hbar^2/2m)(Lap a)/a needs 1/2 in the ring, which is not assumed. The sentence is in the docstring only (VarietyFisher.lean:60-61). The arithmetic 4 * (1/8) = 1/2 is correct.
- **VAR-WAVE-EXACT-WITH-Q-LEAN.** The statement says "the defect is exactly the Fisher term's variation". The Lean states that the defect is -2 fisherEL (a*E) (`residual_is_minus_q`, VarietyFisher.lean:149; `residual_is_minus_q3`, :168). fisherEL is the hand-written formula. That it is the variation of the Fisher integral is the admission F-EL, which this node's bottleneck does not mention. The phrase "that is -2 Q a E" depends on the reading above.
- **VAR-FISHER-VARIATION-IS-BOHM-POTENTIAL (TFQ-2644) bottleneck edit.** The edit says "The three items are in Lean". That overstates the Lean in three ways:
  - Item (1) is in Lean as the ring identity only; the agreement of 1/8 and 1/2 is outside Lean.
  - Item (2), the residual identity with Q added, is in Lean only as the implication `wave_exact_with_q`/`_q3`: the wave is exact if both equations hold with Q.
  - Items (2) and (3) are in Lean for d = 1 and d = 3, not d = 2, while the node's statement says "one, two and three dimensions".
- **CAW-LEMMA31-CONSTANT-START-LEAN bottleneck.** "in characteristic 0 it is the same as c not zero" is not right for rings with nilpotents. In Q[e]/(e^2), with c = e, the ring has characteristic 0 and c ≠ 0, but 48 c^2 = 0. Over a Q-algebra, 48 c^2 ≠ 0 is the same as c^2 ≠ 0. Over a field (or domain) of characteristic 0 it is the same as c ≠ 0. The statement itself is right: it says "48 c^2 is not zero", as in `cs_residual_ne_zero` (ClassicalActionCounterexamples.lean:244).
- **CAW-LEMMA31-GAUSSIAN-COUNTEREXAMPLE-LEAN bottleneck.** "Finite models satisfying every hypothesis were built during review" has no artifact in the repository. This review records two such models in the section "Finite models".
- **VAR-LEAST-ACTION-ADMISSION-LEDGER.** "Every step that the Lean and Rust packages ... do not prove is a row". Two unproved steps named elsewhere in this scope have no row:
  - the two-dimensional wave theorem (the bottleneck of VAR-WAVE-EXACT-WITH-Q-LEAN says "Two dimensions is not stated");
  - the reading of fisherEL as Q, which needs 1/2 in the ring.

  Either add the two rows or write "Each step listed below".
- **CAW-LEAST-ACTION-ADMISSION-LEDGER.** The node's text for G-MODEL2 includes "on the region 1 + c x t^2 > 0, with the initial data a(x,0) = 1, phi(x,0) = 0". The G-MODEL2 row in `evidence/least_action/classical_action_counterexamples/admissions.json` does not say this. The row and the node should say the same thing.
- **README facts block.** At 1f3ed6e5, `scripts/build_readme_facts.py --check` fails. README.md:74 says "Rust test functions 16597"; the script, run in a shared clone at 1f3ed6e5, gives 16603. 1f3ed6e5 added six harness tests and did not regenerate the block. The check passes at d7e1d1a2.
- **Claims in the PR text that have no artifact in the repository.** None of these is a node statement, so none changes a verdict.
  - In node source_status: "an adversarial review over five rounds", "killed 17 of 19 mutants", "120 table rows" and the grades "L4D" and "L4C".
  - In the commit message of 1f3ed6e5: "112 recorded mutants killed", not rerun.
  - The source_status of CAW-RESIDUAL-ENGINE-RUST also says "clippy reports no warnings". This one was checked: it holds for that crate.
- **Small file inconsistencies.**
  - `evidence/least_action/variety_fisher/README.md:14` says "five false variants (m1 to m5)". The directory holds m1 to m6 and a control, and no `.out` files. All six fail and the control compiles.
  - `evidence/least_action/variety_graph_lean/mutations/status.txt` lists 8 of the 9 mutation files: m7 is missing, though `m7.out` is present.

## Per-node table

| Node | Declarations / code that discharge it | Verdict | Reason |
|---|---|---|---|
| VAR-FISHER-EL-IS-Q-LEAN (PROVED_LEAN) | `fisherEL` (VarietyFisher.lean:57); `fisher_el_eq_q` (:62); `fisherEL2`/`fisherEL3` (:71, :76); `fisher_el_eq_q2` (:80); `fisher_el_eq_q3` (:89); `fisher_variation_is_bohm_potential` (:195) | NARROWED | The ring identity fisherEL = -4 k Lap(a) ai holds in d = 1, 2, 3 under a*ai = 1 and D k = 0, and matches the types. The Q reading and the 1/8-to-1/2 sentence are in no type. |
| VAR-WAVE-EXACT-WITH-Q-LEAN (PROVED_LEAN) | `wave_exact_with_q` (:102); `wave_exact_with_q3` (:120); `residual_is_minus_q` (:149); `residual_is_minus_q3` (:168) | NARROWED | (1) and (2) match the types, hypothesis for hypothesis, including hk8. "The Fisher term's variation" is the admission F-EL, which the bottleneck omits. |
| CAW-LEMMA31-GAUSSIAN-COUNTEREXAMPLE-LEAN (PROVED_LEAN) | `gaussian_classical_equations` (ClassicalActionCounterexamples.lean:86); `gaussian_residual` (:97); `gaussian_residual_ne_zero` (:125) | FULL | (a) -> :86; (b) 4 S[G] = h*h*mi*si^4*(x*x - 2*σ*σ)*G -> :97; (c) with hypotheses h*hi = 1, m*mi = 1, σ*si = 1, G*Gi = 1 and 2 ≠ 0 -> :125. Bottleneck correction above. |
| CAW-LEMMA31-CONSTANT-START-LEAN (PROVED_LEAN) | `cs_derivatives` (:160); `cs_classical_equations` (:188); `cs_residual` (:213); `cs_residual_ne_zero` (:244) | FULL | (a) -> :188; (b) S = 2*h*h*mi*c*c*t^4*ui^3*E -> :213; (c) with 48*c*c ≠ 0 and E invertible -> :244. The statement itself says that 18/125 is not stated in Lean. Bottleneck correction above. |
| VAR-GRAPH-LEIBNIZ-IFF-TRIVIAL-AUT-LEAN (PROVED_LEAN) | Definitions at VarietyGraph.lean:33-86; `leibnizian_iff_trivial_automorphisms` (:200); `aut_of_indiff_all` (:188); `automorphism_indiff` (:142); `indiff_zero` (:97); `k_ge_one` (:113); `r_ge_one` (:120) | FULL | Each named claim matches its declaration. The equivalence is for every N and every connected g, with an unbounded radius. The bottleneck says so (B-FIN). |
| VAR-GRAPH-NO-CONNECTED-LEIBNIZIAN-2-TO-4-LEAN (PROVED_LEAN) | `no_connected_leibnizian_2/3/4` (:409, :413, :417); `checkAll_sound` (:377); `check_two/three/four` (:404-406, `decide +kernel`); `gk2` (:449); `gk2_connected` (:463); `gk2_leibnizian` (:597); `gk2_K02` (:584); `gk2_K13` (:591); `gk2_R0` (:642); `path3_K01` (:466) | FULL | The kernel evaluates the checks; there is no native_decide. Mask 694 has edges 02 03 05 12 14 23 (recomputed). |
| CAW-RESIDUAL-ENGINE-RUST (COMPUTATIONALLY_CHECKED) | `cases.rs::all_reports`, `run_case`, `constant_start_residual_closed_form`; `wave.rs::residuals`; `tests/reference_agreement.rs`; the `tfqm_classical_action_wave` row of `evidence/least_action/verification.json` | NARROWED | All 10 case verdicts, the 4 witnesses, 18/125 and the 12 row flags were recomputed and agree. "Two exact branches" is false, and the normalisation "2 m S" is not the engine's. |
| VAR-GRAPH-CENSUS-N7-RUST (COMPUTATIONALLY_CHECKED) | `variety_graph/lib.rs::census` (:838), `census_inner` (:784), `seven_points_pinned`, `six_points_matches_the_record`, `leibniz_report_matches_the_python_output`; `n6_output.txt`, `n7_output.txt` | FULL | Every number in the statement was recomputed by an independent enumeration and matches. The test reran and passed. |
| VAR-SMOLIN-FINITE-VARIETY-READINGS-RUST (COMPUTATIONALLY_CHECKED) | `variety_fisher/lib.rs::variety` (:309), `variety_fast_all` (:336), `f0_k1_infinite_closed_form` (:448), `r_infinite_variety_is_a_sum_of_pair_terms` (:1435), `f0_closed_form_equals_triple_sum_and_bound_holds` (:1552), `full_table_matches_the_recorded_table`; `table_output.txt` | NARROWED | Items (1)-(6) were recomputed and agree, including all 210 table rows. The narrowing is needed because (4) is stated for every N, the bottleneck contradicts it, and K2 and K3 coincide. |
| CAW-LEAST-ACTION-ADMISSION-LEDGER (OPEN) | `classical_action_counterexamples/admissions.json` (G-MODEL, G-MODEL2); `classical_action_wave_engine/admissions.json` (E-PRES, E-NOTPORTED) | text checked | 4 rows. The layers (CS, CS, CS, null) and the marks (all open) match the text, as do 27 Python checks and 12 Rust rows. The G-MODEL2 wording differs (above). |
| VAR-LEAST-ACTION-ADMISSION-LEDGER (OPEN) | `variety_fisher/` (2 rows), `variety_graph_lean/` (5), `variety_graph_engine/` (1), `variety_fisher_engine/` (21) | text checked | 29 rows, matching every id, layer and mark named in the statement. "Every step" is not met (above). |
| TFQ-2640 bottleneck edit | Not applicable | text checked | Accurate. Optional: add "with an unbounded radius; K_ij <= N - 1 is not proved in Lean (B-FIN)". |
| TFQ-2644 bottleneck edit | Not applicable | text checked | Overstated; corrected text below. |

Text proposed for the narrowed nodes and the edits follows. No status changes. The same text belongs in `dag/derivation_dag.json`, in `dag/derivations/implementation/theory_of_finite_qm.jsonl` where it carries the text, and in the Statement and Limits sections of the node pages under `dag/derivations/20_continuum_interface/`. At 1f3ed6e5 those sections equal the DAG fields.

**VAR-FISHER-EL-IS-Q-LEAN** (status stays PROVED_LEAN).

statement:

> In any commutative ring with derivations (Lean core only, the setting of fm/lean/Math/Analysis/ClassicalActionWave.lean), let rho = a*a with a*ai = 1 (so rhoi = ai*ai is 1/rho) and let k be a constant (D k = 0 for each derivation D). The Euler-Lagrange expression of the Fisher density k (D rho)^2 / rho, written fisherEL D k rho rhoi = -(k (D rho)^2 rhoi^2) - D(2 k (D rho) rhoi) and summed over the derivations in two and three dimensions, equals -4 k Lap(a) ai, where Lap(a) is D D a, Dx Dx a + Dy Dy a, or Dx Dx a + Dy Dy a + Dz Dz a. With k = hbar^2/8m (Smolin eq. 31) the right side reads -(hbar^2/2m) Lap(sqrt rho)/sqrt rho, Bohm's Q of eq. 52; that reading (4 * 1/8 = 1/2) is arithmetic over the reals and is not stated in Lean, where 2 need not be invertible and Q is not defined.

bottleneck:

> F-EL (open, layer CS): fisherEL is the formula dL/drho - sum_c D_c(dL/d(D_c rho)) written out by hand; that it is the functional derivative of the integral, with boundary terms dropped, is admitted, not proved. The identification of -4 k Lap(a) ai with Q is not a Lean statement: fisher_el_eq_q, fisher_el_eq_q2, fisher_el_eq_q3 and fisher_variation_is_bohm_potential carry no hypothesis 8 k = h^2 mi, and Q needs 1/2 in the ring. F-RING (open, layer CS): sqrt(rho) and 1/rho are ring elements with supplied laws, and a*ai = 1 means rho has no zeros, so nodal states are not covered. Nothing here touches the passage from the finite variety of eq. 9 to eq. 31, which is VAR-SMOLIN-LARGE-N-ADMISSIONS. Ledger: evidence/least_action/variety_fisher/admissions.json.

**VAR-WAVE-EXACT-WITH-Q-LEAN** (status stays PROVED_LEAN).

statement:

> In the same ring setting, with I*I = -1, h*hi = 1, Dx I = Dx hi = 0, the phase laws Dt E = I hi (Dt phi) E and Dx E = I hi (Dx phi) E, a*ai = 1, Dx k = 0 and 8 k = h^2 mi: (1) if the doubled Hamilton-Jacobi residual with Q added vanishes (H + 2 fisherEL = 0) and the continuity residual vanishes, the doubled Schrodinger residual of a*E is zero; (2) if instead the classical equations hold (H = 0 and C = 0), the doubled Schrodinger residual of a*E equals -2 fisherEL (a*E), read as -2 Q a E through VAR-FISHER-EL-IS-Q-LEAN. Both are proved in one dimension and in three dimensions (constant isotropic mass). So the wave sqrt(rho) exp(i phi/hbar) is exact when Q is put back into Hamilton-Jacobi, and without it the defect is exactly -2 fisherEL (a E), the hand-written Euler-Lagrange expression of the Fisher term, the term CAW-SCHRODINGER-RESIDUAL-IDENTITY shows the classical-action construction drops.

bottleneck:

> F-EL (open, layer CS): fisherEL is the Euler-Lagrange formula written out by hand; that it is the variation of the Fisher integral is admitted (VAR-FISHER-EL-IS-Q-LEAN). Proved as implications from the stated equations, not as hypothesis-free identities. Two dimensions is not stated (it would follow from the three-dimensional theorem with a zero derivation; not written). exp(i phi/hbar) enters only through its derivative law; rho has no zeros (F-RING). Ledger: evidence/least_action/variety_fisher/admissions.json.

**CAW-RESIDUAL-ENGINE-RUST** (status stays COMPUTATIONALLY_CHECKED; bottleneck unchanged).

statement:

> An exact Rust engine (Laurent polynomials with rational coefficients, no floating point) presents each case of the classical-action construction of Lohmiller and Slotine (Proc. R. Soc. A, 2026) by generators, a derivation table and relations, and decides whether the doubled Schrodinger residual 2 S[a e^{i phi/hbar}] / e^{i phi/hbar}, with S[psi] = i hbar psi_t + (hbar^2/2m) Lap psi - V psi, reduces to zero under the relations. It reproduces the verdicts of the twelve symbolic checks of the existing Python reference that it ports. Reduced to zero: point_source_1d, point_hole_3d, constant_amplitude_1d, oscillator_point_source_1d, free_kernel_2d, and cubic_potential_exact_branch_2d. Not reduced to zero, each with a rational witness point on the intended function where the residual is nonzero: gaussian_ensemble_at_rest, gaussian_ensemble_fixed_momentum, stationary_outgoing_radial_2d and constant_start_classical_evolution. The constant-start residual at x = t = m = hbar = lambda = 1 is 18/125 (undoubled), and two branches that satisfy both classical equations but are not exact (a = 2 + cos x and a = 2 - cos x, phi = 0, V = 0) have Schrodinger residuals that cancel in their sum. A resource limit or an arithmetic overflow is never reported as a verdict.

**VAR-SMOLIN-FINITE-VARIETY-READINGS-RUST** (status stays COMPUTATIONALLY_CHECKED).

statement: as it stands, with two changes.

- After "...and three cutoff settings (Theta(0) = 0, Theta(0) = 1, and R = infinity).", insert:

  > K2 and K3 give the same value in every setting (dropping the undefined view and setting it to 0 give the same squared term), so the nine settings are six distinct ones.

- Item (4) becomes:

  > (4) At R = infinity, V/A under K1 is 4(N-2)/N^3 times the sum over i < j of 1/D_ij^2, and under K2 and K3 it is 4(N-1)/N^3 times the same sum; for the uniform family x_k = k/N under K1 this is 4(N-2)/N times the sum over m = 1..N-1 of (N-m)/m^2, at least 4(N-1)(N-2)/N (its m = 1 term). These are hand identities (the cancellation 1/((a-b)(a-c)) + 1/((b-c)(b-a)) + 1/((c-a)(c-b)) = 0 removes every three-point cross term), checked exactly on random rational configurations for N = 2..14 and, for the uniform family, for N <= 24 and N = 32, 64, 100, 200.

bottleneck: replace the first sentence ("Observations on the listed N only: nothing here is a bound, a rate or a limit (...)") with:

> Items (1), (3), (5) and (6) are exact computations on the listed configurations and N; items (2) and (4) are hand identities checked exactly on listed cases (under K1 at N = 2 the inner sum is empty); nothing here bounds |V_N/A - eq. 30 leading terms|, gives a rate or takes a limit (S-GAP and S-QP-IDENT, layer CS_Q, OracleNeeded(Convergence); S-ASYM, the limit (V/A)/N -> 2 pi^2/3, layer CS, open).

The rest of the bottleneck is unchanged.

**CAW-LEMMA31-CONSTANT-START-LEAN** (FULL; bottleneck only). Replace "in characteristic 0 it is the same as c not zero" with:

> over a Q-algebra it is the same as c^2 not zero, and over a field of characteristic 0 the same as c not zero

**CAW-LEMMA31-GAUSSIAN-COUNTEREXAMPLE-LEAN** (FULL; bottleneck only). Replace "Finite models satisfying every hypothesis were built during review, so the hypotheses are consistent." with:

> A finite model satisfying every hypothesis is recorded in docs/overclaim/reviews/2026-11-11_least-action-mechanization.md (F_3[x]/(x^3), Dx = d/dx, Dt = 0, sigma = si = h = m = 1, G = 1 + 2x^2), so the hypotheses are consistent.

**VAR-FISHER-VARIATION-IS-BOHM-POTENTIAL (TFQ-2644)** (status stays COMPUTATIONALLY_CHECKED). Bottleneck: replace "The three items are in Lean, in a ring ... items (2) and (3) in VAR-WAVE-EXACT-WITH-Q-LEAN." with:

> The items are in Lean in part, in a ring with derivations where rho = a*a has an inverse (so rho has no zeros), with the Euler-Lagrange expression written out by hand: item (1) as the ring identity fisherEL = -4 k Lap(a) ai in one, two and three dimensions (VAR-FISHER-EL-IS-Q-LEAN; the agreement of the coefficients 1/8 and 1/2 is arithmetic outside Lean); item (2) only as the implication that the wave is exact when both equations hold with Q, and item (3) as the residual -2 fisherEL (a E) under the classical equations, both in one and three dimensions only (VAR-WAVE-EXACT-WITH-Q-LEAN).

**VAR-LEAST-ACTION-ADMISSION-LEDGER** (OPEN). Start the statement with "Each step listed below that the Lean and Rust packages ... do not prove is a row", or add the rows for the two-dimensional wave case and the Q reading.

## Finite models

These show that the hypotheses of the two counterexample theorems can be met, so the theorems are not vacuous. Both models were checked by exact arithmetic modulo p.

- **Gaussian (gaussian_classical_equations, gaussian_residual, gaussian_residual_ne_zero).**
  - The setting: R = F_3[x]/(x^3), Dx = d/dx and Dt = 0. Dx is well defined because d/dx (x^3) = 3x^2 = 0.
  - The values: sigma = si = h = hi = m = mi = 1. G = 1 + 2x^2, the truncation of exp(-x^2/4), since 1/4 = 1 in F_3. Gi = 1 + x^2.
  - The law holds: 2 Dx G = 8x = 2x, and -(x si si) G = -x - 2x^3 = 2x.
  - The residual: S[G] = h^2 mi Dx Dx G = 4 = 1 ≠ 0. 4 S[G] = 1, and h^2 mi si^4 (x^2 - 2 sigma^2) G = (x^2 - 2)(1 + 2x^2) = -2 - 3x^2 = 1, as `gaussian_residual` states.
  - The same check passes in F_5[x]/(x^5).
- **Constant start (cs_classical_equations, cs_residual, cs_residual_ne_zero).**
  - The setting: R = F_13[x,t]/(x^13, t^13), with Dx = d/dx and Dt = d/dt.
  - The values: I = 5 (5^2 = 25 = -1), lambda = 2, m = 1, c = 3, so 2 m c = 6 = 3 lambda. 48 c^2 = 432 = 3 ≠ 0. u = 1 + 3 x t^2 and E = exp(I phi) with phi = 2 t x^3; both are invertible because x is nilpotent. 2V is as in the statement.
  - Every hypothesis holds. cs_residual holds as an equation in R, and S ≠ 0.
- **G-MODEL as worded.** The ledger row asks for "some differential ring over the rationals" that realizes G with dx G = -(x/2 sigma^2) G and dt G = 0. Q[[x]] with d/dx, or smooth real functions, meet that wording with G = exp(-x^2/4 sigma^2). So the admission could be paid by naming such a ring. The F_3 model above shows only that the Lean hypotheses can be met, not G-MODEL, which asks for the rationals. That is a remark, not a correction.

## Numbers recomputed

| Where | Claimed | Recomputed (method) | Match |
|---|---|---|---|
| CAW-LEMMA31-GAUSSIAN, (b) | 4 S[G] = h^2 mi si^4 (x^2 - 2 sigma^2) G; law 2 Dx G = -(x si si) G from exp(-x^2/4 sigma^2) (scanner R5 "2/4") | SymPy: d/dx exp(-x^2/(4 sigma^2)) = -(x/(2 sigma^2)) G; 4S - h^2/m sigma^-4 (x^2 - 2 sigma^2) G = 0 | yes |
| CAW-LEMMA31-CONSTANT-START, (b) and the 18/125 | S = 2 h^2 mi c^2 t^4 ui^3 E; 18/125 undoubled at x = t = m = hbar = lambda = 1 | SymPy: S/E/2 minus the closed form is 0. With c = 3/2 and u = 5/2: 2 (9/4)(8/125) = 36/125 doubled, 18/125 undoubled. a(x,0) = 1, phi(x,0) = 0 | yes |
| CAW-RESIDUAL-ENGINE-RUST, 10 case verdicts | 6 zero, 4 nonzero | SymPy on the intended functions: the same 6 zero and 4 nonzero; H = C = 0 in all 10 | yes |
| CAW-RESIDUAL-ENGINE-RUST, witnesses (cases.rs:22-31) | -1/2, -1/2, 1/4, 36/125 | SymPy, engine normalisation S/E | yes |
| CAW-RESIDUAL-ENGINE-RUST, branch sums | "two exact branches" | SymPy: S/E = -hbar^2 cos(x)/m, +hbar^2 cos(x)/m, and 0 for a = 4; H = C = 0 for all three | **no**: not exact |
| CAW-RESIDUAL-ENGINE-RUST, counts | 12 ported, 15 of 27 not ported; 95 tests | python_reference.json has 27 checks and rust_rows.jsonl 12 rows. Test reruns: 95 passed in debug and in release (R5 "95") | yes |
| VAR-FISHER-EL-IS-Q-LEAN, 1/8 and 1/2 (R5) | k = hbar^2/8m gives the 1/2 of Q | -4 (hbar^2/8m) = -hbar^2/(2m) by exact arithmetic. SymPy: fisherEL + 4k A''/A = 0 for rho = A^2 | yes (arithmetic outside Lean) |
| VAR-GRAPH-CENSUS-N7-RUST, N = 7 | 2,097,152 labelled; 1,866,256 connected; 725,760 Leibnizian; 144 unlabelled | 2^21 = 2,097,152 (R5 "21"). The C canonical forms give 853 connected unlabelled graphs, with 1,866,256 connected labelled ones (sum of 7!/Aut). 144 have trivial Aut, 144 x 5040 = 725,760. K_ij from the definitions: Leibnizian on exactly those 144, 0 disagreements | yes |
| VAR-GRAPH-CENSUS-N7-RUST, V' multiset (R5 "19/6, 11/3, 9/2, 11/2") | 19/6:1, 11/3:2, 4:4, 9/2:7, 5:29, 11/2:14, 6:62, 7:25; max 7, attained 25 times | Fractions over the 144 graphs: identical | yes |
| VAR-GRAPH-CENSUS-N7-RUST, N <= 6 | Byte-identical to the Python check | Ran dag/derivations/20_continuum_interface/checks/var-graph-leibniz-iff-asymmetric.py: its output is byte-identical to n6_output.txt | yes |
| VAR-GRAPH-CENSUS-N7-RUST, counts | 26 tests | Rerun: 26 passed, 1 ignored; `seven_points_pinned` ok (R5 "26") | yes |
| VAR-GRAPH-LEIBNIZ-IFF-ASYMMETRIC, N = 6 (R5 "5760") | 8 unlabelled, 5760 labelled, max V' = 6; none for 2 <= N <= 5 | 112 connected unlabelled graphs, 8 with trivial Aut, 8 x 720 = 5760. V' multiset {4:1, 5:6, 6:1}. N = 2..5: 1, 2, 6, 21 connected, none asymmetric | yes |
| VAR-GRAPH-NO-CONNECTED-LEIBNIZIAN-2-TO-4-LEAN, witnesses | Mask 694 = edges 02 03 05 12 14 23; K_02 = 2, K_13 = 1, R_0 = 2; path3 K_01 = 1; docstring R = [2,1,2,1,2,2], V' = 4 (VarietyGraph.lean:422-425) | Bits of 694 in pair order: the same edges. K_02 = 2, K_13 = 1, K_45 = 2, R = [2,1,2,1,2,2], V' = 1/2+1+1/2+1+1/2+1/2 = 4; path3 K_01 = 1 | yes |
| VAR-SMOLIN, (1) | N = 1: 0 in every setting | Fractions, triple sum, 9 settings | yes |
| VAR-SMOLIN, (2) | K1: 0 for every D; K2, K3: 1/(2 D^2) below R | D in {1/4, 1/2, 1, 2, 3}: K1 0. K2 and K3 give 8, 2, 1/2, 1/8, 1/18 at R = infinity, with the cutoff values as in the table. By hand, K1 is an empty sum and K3 gives 2 x 2/D^2 / 8 = 1/(2 D^2) | yes |
| VAR-SMOLIN, (3) | N = 3 varies in all 9 settings | The six-configuration grid; in each setting at least two values differ | yes |
| VAR-SMOLIN, (4) | Pair identities, closed form, bound | Random rational configurations, N = 2..20 (triple sum N <= 9). Uniform family: closed form against the fast sum for N <= 40, 64 and 128; bound for N <= 40, 64, 128, 256, 512. Hand derivation via the three-term identity | yes (identity) |
| VAR-SMOLIN, (5) Fisher integral | 7/96 | ∫_1^4 (rho')^2/rho dx with rho = 1/(2 sqrt x): (1/8)(2/3)(1 - 4^(-3/2)) = 7/96; ∫_1^4 rho = 1 | yes |
| VAR-SMOLIN, (5) table | 30 series at N = 8..512 | 210 rows recomputed (Fractions, per-k fast sum, checked against the triple sum for N <= 16); all 210 equal table_output.txt | yes |
| VAR-SMOLIN, (5) claims | Strictly increasing; 3/2 < V_512/V_256 < 5/2; \|gap(512)\| > \|gap(8)\|, in all 30 series | 30/30, 30/30, 30/30; 17 distinct series | yes |
| VAR-SMOLIN, (6) eq. 56 (R5 "27/2") | As transcribed ≠ V/A; all squared, all plus = (27/2) V/A under K1, R = infinity | x = [0,1,3]: V/A = 49/243, E-A = 17/36, E-C = 49/18. x = [0,2,6]: V/A = 49/972, E-A = 83/144, E-C = 49/72. Ratio 27/2 in both; the reading with signs alternating gives 0 | yes |
| VAR-SMOLIN, "1506" (R5) | arXiv:1506.02938v1 | An identifier, not a quantity | n/a |
| Ledger nodes | VAR 29 rows; CAW 4 rows; 15 of 27 | Rows counted in the six admissions.json files: 2 + 5 + 1 + 21 = 29, 2 + 2 = 4 | yes |
| Lean receipt | 6 rows, hashes, axioms | Rebuild plus #print axioms on 30 declarations; source SHA-256 recomputed | yes |
| verification.json | Per-crate passed counts 95/2, 26/1, 27/2; 5 SHA-256 values | My reruns give the same default counts; I reran the graph and Fisher ignored tests (1 and 2 passed) but not the wave ignored tests. sha256sum of the 5 files equals the record | yes |
| README.md:74 | 16597 Rust test functions | Facts script at 1f3ed6e5 (shared clone): 16603 | **no**: stale |
| source_status numbers | "17 of 19", "five rounds", "120 rows", "112 mutants" | No artifact; not recomputed | not recomputed |

## Scanner output

The scanner at 1f3ed6e5 against base 6e4f3244 gives HIGH 3, MEDIUM 0, LOW 12. The three HIGH findings are all R9, on CAW-RESIDUAL-ENGINE-RUST, VAR-GRAPH-CENSUS-N7-RUST and VAR-SMOLIN-FINITE-VARIETY-READINGS-RUST: "status (new node) -> COMPUTATIONALLY_CHECKED; no new resolving Lean reference and no new replay-receipt row".

The 12 LOW findings are all R5, numbers in no cited file. Each is recomputed in the table above, except "120", which is a review artifact and was not recomputed. README.md:21 ("0/1 frame") is an unchanged line outside this scope.

What R9 reads (`scripts/overclaim_scan.py:696-737`): a new resolving Lean reference plus a new receipt row for that node, or, for a COMPUTATIONALLY_CHECKED node, a changed `checks/independent/<id>.py` (:728). It never reads a node's `rust` field or a Rust record. The three nodes are Rust only, so R9 fires whatever their evidence is. The owner wants Rust, not new Python checks, so adding `checks/independent/*.py` files is not the remedy.

For a Rust node, R9 would need to read the following:

- every new `rust` reference resolves: the file exists and the symbol is defined in it;
- the Rust verification record is new or changed in the diff, and has `schema_version` tfqm.least-action-verification.v1 and `passed: true`;
- the crate row is the one whose `code/rust/src/<dir>` holds the node's `rust` references. The record has no `dag_node` field, so the map runs through `RUST_CRATES` (`least_action_replay/lib.rs:162-184`) or a new field;
- both runs are ok, and the default and ignored passed counts sum to more than 0;
- the SHA-256 of every expected-output file in the record equals the committed file.

At 1f3ed6e5, `evidence/least_action/verification.json` meets all five for the three crates. I checked the hashes myself, and `--check` agrees.

Two gaps remain before such a rule would bind the record to the code:

- The record holds no hash of the crate sources. `check_rust` (`least_action_replay/lib.rs:1867-1899`) re-hashes only the expected outputs, so a later edit to an engine that leaves its expected files unchanged still "matches". A record field with the SHA-256 of each crate's source files, rechecked by `--check`, would close this.
- In `tfqm_classical_action_wave`, the harness's `--ignored` run (`lib.rs:1704`) rewrites `rust_rows.jsonl` and `mutation_receipt.json` before they are hashed (`lib.rs:1708`), because those two tests write without a guard. The default run compares both files with fresh output first (`recorded_rows_equal_fresh_output_byte_for_byte`, `receipt_file_equals_the_computed_receipt`), so a mismatch still fails. Even so, the recorded hash is of the rewritten file. An environment guard like the one in the other two crates (`WRITE_EVIDENCE`, `variety_graph/lib.rs:1179`; `TFQM_WRITE_EVIDENCE`, `variety_fisher/lib.rs:1167`) would close this.

Proposal: extend R9 to read the Rust record as above. That is a change to the scanner, not a new independent check, and it needs its own PR and a test in the scanner's tests. Until then, add three baseline entries (`--write-baseline`) for the three R9 findings, with this reason: "Rust-only COMPUTATIONALLY_CHECKED node; evidence is evidence/least_action/verification.json (passed true, expected-output hashes equal the committed files) and the crate's own tests, rerun in docs/overclaim/reviews/2026-11-11_least-action-mechanization.md; R9 does not read Rust records." The bottleneck sentence in each of the three nodes ("this node has a Rust receipt instead, which that rule does not yet read") is accurate at 1f3ed6e5.

What the scanner could not decide, and how this review handled it:

- **Whether each statement means what the types say.** Done by hand; see the per-node table.
- **Whether the paper equation numbers and quotations are faithful to the sources.** These are eq. 6, 7, 9, 12, 30, 31, 52 and 56 of arXiv:1506.02938v1, and Lemma 3.1 and Theorem 3.2 of the classical-action paper. They were checked only against the transcriptions already in the repository (the TFQ-2643 page and the Python reference), not against the papers.
- **"A resource limit or an arithmetic overflow is never reported as a verdict" (CAW-RESIDUAL-ENGINE-RUST).** This is a property of the code. It is exercised by the error tests (`resource_limit_in_derivatives_is_a_typed_error_on_the_row`, `error_exponent_overflow_and_zero_denominator`, among others), all of which pass. It is not shown for every input.
- **Review claims outside the repository.** These are "five rounds", "17 of 19 mutants", "120 table rows", the grades L4C and L4D, and "112 recorded mutants". There is no artifact, so they cannot be checked. The clippy claim was checked and holds for that crate.
- **The single failure of the harness test.** It failed once and was not reproduced; the cause is undecided.
- **README.md:21.** Outside this scope; not decided.

## Applied before the pull request was opened

The corrections above were applied in the commit that adds this file, with no status change:

- the statements and bottlenecks of VAR-FISHER-EL-IS-Q-LEAN, VAR-WAVE-EXACT-WITH-Q-LEAN, CAW-RESIDUAL-ENGINE-RUST and VAR-SMOLIN-FINITE-VARIETY-READINGS-RUST, as proposed;
- the bottlenecks of CAW-LEMMA31-CONSTANT-START-LEAN and CAW-LEMMA31-GAUSSIAN-COUNTEREXAMPLE-LEAN, as proposed;
- the TFQ-2644 bottleneck, as proposed, and the TFQ-2640 bottleneck with the optional B-FIN clause;
- VAR-LEAST-ACTION-ADMISSION-LEDGER now says "The steps ... are rows in four ledgers" and names the two limits that are stated on the nodes rather than as rows; CAW-LEAST-ACTION-ADMISSION-LEDGER uses the same wording, and its G-MODEL2 text now says that the region and the initial data are not expressed in the ring, as the ledger row and CAW-LEMMA31-CONSTANT-START-LEAN do;
- the three Rust nodes now cite `evidence/least_action/verification.json` and the harness;
- `evidence/least_action/variety_fisher/README.md` says six false variants (the Lean companion of `lean4/VarietyFisher.lean` re-recorded, with m6 added to its evidence); `evidence/least_action/variety_graph_lean/mutations/status.txt` lists m7 (rerun: exit 1);
- the README facts block was regenerated.

Not applied: no baseline entries were added for the three R9 findings, and the scanner was not changed. Both are decisions for the repository owner. The two gaps named under "Scanner output" (crate source hashes in the Rust record, and a write guard on the wave crate's regenerate tests) and the single harness test failure were handed to the harness package for a further fix round.

## After the pull request was opened

On the owner's word, R9 was extended instead of adding baseline entries (commit 207d4aa7). The owner's review of that commit found the extension too weak, and it was tightened:

- **Complete records only.** A COMPUTATIONALLY_CHECKED node may rise on new Rust refs only when each ref's file is a `sources` entry of a crate row of a Rust run record (schema `tfqm.least-action-verification.v2`) that is in the diff and absent from the base version of the record, and that row is complete: the record passed; `default_run` and `ignored_run` are both present, recorded as ok, with integer test counts, and the default run passed at least one test; `sources`, `expected_outputs` and `build_inputs` are non-empty; `build_inputs` holds `code/rust/Cargo.toml`, `code/rust/Cargo.lock` and every source file of each `local_dependencies` crate; `sources` holds every source file of the crate; every recorded SHA-256 equals the working tree. A record of schema v1 is not read.
- **Definitions by Rust syntax.** Each ref must name an item that the file defines. A small lexer drops line, block and doc comments, strings (plain, byte, C and raw) and character literals before the item keywords are read, so `// fn nonexistent_proof() {}`, a name in a string and a call are not definitions.
- **Build inputs.** The replay harness now writes schema v2: each crate row lists its local dependencies (from `cargo metadata`) and hashes the workspace manifest, the lockfile and every source file of each local dependency, before and after the cargo runs; the record holds the full `rustc -vV` and `cargo -vV` reports. `--check` refuses a changed lockfile, manifest or dependency source.
- Rust evidence never backs PROVED_LEAN.

Tests are in `scripts/test_overclaim_scan.py` (153 pass with `scripts/auto/test_auto_checks.py`), including the two cases of the owner's review: a hash-current row with no `ignored_run` and `expected_outputs = []` gives HIGH, and a ref whose only declaration is commented out gives HIGH. With the v2 record regenerated by a full harness run (Lean and Rust, Lean 4.35.0), the scan of this branch against 6e4f3244 gives HIGH 0, MEDIUM 0, LOW 10. Removing `ignored_run` and the expected outputs from the graph crate's row of the committed record brings back HIGH on VAR-GRAPH-CENSUS-N7-RUST; appending a line to `code/rust/Cargo.lock` gives HIGH on all three Rust nodes. The bottleneck sentence of the three Rust nodes says the scanner checks them against `evidence/least_action/verification.json`.

This review covers the statements as they stood at 1f3ed6e5. A second, independent review of the head 50570523, with the answer to each of its findings, is `docs/overclaim/reviews/2026-11-11_pr-607-head-review.md`; after it R9 was tightened further (one crate per row, declared path dependencies, files read at compile time, toolchain reports, no errors).
