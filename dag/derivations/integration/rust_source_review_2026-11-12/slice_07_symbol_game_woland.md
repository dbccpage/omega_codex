# Slice 07_symbol_game_woland

Sources: anomalon/omega_engine/crates_rs at revision cdbd787a9f (crates omega_symbol_game, omega_symbol_game_runtime, omega_woland). No files from theory_of_finite_quantum_mechanics are in this slice.

Files in list: 308. Lines in list: 143570.

Files read in full: 35 of 308 (17,701 of 143,570 lines). 273 files were not read; they are listed under "Not read" with the reason. Long lines were viewed cut at 88 to 170 columns and one repeated generated block was matched mechanically; see "Coverage".

Paths in the tables are relative to crates_rs/.

## omega_symbol_game_runtime

| Path | What it computes (one plain line) | Exact or float | Omega Codex match | Verdict | Notes |
|---|---|---|---|---|---|
| omega_symbol_game_runtime/src/rational.rs | Checks a supplied LP primal/dual pair (feasible both sides, equal objectives) and a supplied L1 quotient-distance pair (p, y) for min_p ‖ω − Bp‖₁; also exact det (Bareiss), rank, LDLT pivots, leading minors, Faddeev–LeVerrier char poly | Exact (BigRational) | lean4/ProjectionObstruction/DualWitness/{WeakDuality,LinearCertificates,ZeroGap}.lean, WitnessedDifference/CycleL1Minimum.lean; code/python/src/po/dual_certifier.py, wdp/standalone_calculi/dual_witness_lps.py | PORT-NOW in part (code/python/src/po/dual_certifier.py `verify_dual_witness_certificate`; the Python also has a solver `solve_exact_l1_lp`, this file has none); DER-202, DER-216 | Verifier only, no solver. The L1 check delegates to omega_functional::Phi1Functional (another slice); det/rank/LDLT delegate to the linear_algebra crate. Doc on line ~575 says "strong duality then says no better primal exists"; weak duality is what the check uses. `is_positive_definite` doc says Sylvester but runs LDLT and maps every LDLT error to `false` (line ~200). Tests assert computed values (LP 10 = 10, gap 8 vs 10, L1 distance 1 with residual (1/2, −1/2)). Two tests grep their own source for "f64"/"Deserialize"; those pin text, not behaviour. |
| omega_symbol_game_runtime/src/f2.rs | Dense F2 matrices (product, rank, solve, kernel basis) and the three-way verdict for a parity cochain a on a board (D0, D1): D1·a ≠ 0 / a = D0·λ with λ returned / a ∉ im D0 with a separator z, D0ᵀz = 0, ⟨a,z⟩ = 1 | Exact (bool) | fm/lean/Math/Algebra/LocalGlobalObstruction.lean, WitnessedDifference/ContextParityCertificates.lean, CabelloParity.lean; code/python/src/wdp/cochains.py, wdp/discrete_gauge_and_topology.py | FILLS-GAP (DER-254, fm/lean/Math/WitnessedDifference/F2WitnessTrichotomy.lean: the node says it was reconstructed from the PFP copy of this file's `GaugeBoard::classify`; omega_codex has Lean and a Python check for it but no Rust) | Sound. Refuses D1·D0 ≠ 0 first. Each verdict returns a replayable witness, and the tests replay it (D0ᵀz = 0 and ⟨a,z⟩ = 1 are asserted, not just the token). Self-contained, std + serde only. |
| omega_symbol_game_runtime/src/cochain.rs | Builds C⁰→C¹→C² over Q from an oriented graph and faces, checks d1·d0 = 0, then classifies an edge cochain c from a supplied potential and dual witness: Φ₁ = min_a ‖c − d0 a‖₁ and Γ₂ = ‖d1 c‖₁ give exact / closed non-exact / non-closed / refusal | Exact (BigRational) | WitnessedDifference/CycleL1Minimum.lean, CochainTransport.lean; code/python/src/wdp/cochains.py, wdp/chapters/ch04_cochains_quotients.py | PORT-NOW in part (code/python/src/po/dual_certifier.py `classify_diagnostic_trichotomy`: Φ=0 / Φ>0 closed / Φ>0 not closed); DER-54, DER-215 | Φ₁ and Γ₂ themselves are computed in omega_functional (another slice); this file is graph lowering, admission and the case split. Also carries prompt-custody plumbing (SHA-256 of source bytes, "protected answers", a budget counter) that is not mathematics. Tests check values: triangle c=(1,1,1) gives Φ₁=3, Γ₂=3 with face, Γ₂=0 without; forged potential is refused. |
| omega_symbol_game_runtime/src/homology_holonomy.rs | Checks ∂∂ = 0 for signed 2-cells and for a simplicial complex (via omega_homology), Euler characteristic, and the ordered product of rational matrices along a word | Exact | WitnessedDifference/Boundaries.lean, ProjectionObstruction/Curvature/GroupPlaquetteHolonomy.lean; code/python/src/po/simplicial.py | SUSPECT (line 162–163, 173) | `ordered_loop_product` inverts a table by transposing it ("Inversion is transposition for orthogonal tables") but never checks the table is orthogonal, so `is_ordered_closure` can report a wrong answer for a non-orthogonal rational table. The boundary checks are thin wrappers. Lines 219–336 are a generated "BoundaryRecord9252cc24" capacity struct unrelated to homology. |
| omega_symbol_game_runtime/src/modular.rs | Least non-negative residue (rem_euclid) with a checked variant | Exact (i128) | none | SKIP (one-line helper) | Lines 21–110 and 171–197 are the same generated "BoundaryRecord" filler as above. |
| omega_symbol_game_runtime/src/density.rs | Wraps omega_engines::quantum::prompt_density: spectrum, purity, entropy and quantum Jensen–Shannon divergence of a hashed-word density matrix of a text | Float (f64, declared as a diagnostic) | none | SKIP (text diagnostic; outside the theory) | Honest about being float. `bits_below_pow10` decides a 10⁻ᵏ threshold on the IEEE bit pattern in integers so the file has no float literal; that is a lint workaround, not exactness. |
| omega_symbol_game_runtime/src/operad.rs | Typed prompt trees: operators with input/output "colours", slot grafting with colour and arity checks, absorbing NullTree, text-span offset checks, string checks named "congruence ideals" and "annihilator decoys" | Exact (strings) | none (no omega_codex node on prompt operads) | SUSPECT (line 757; also 627) | `AnnihilatorDecoy::evaluate` accepts a "refutation witness" when its text is non-empty and contains the substring "!=" (line 757). Nothing is evaluated. The doc on lines 725–726 calls this a "sound refutation witness". `evaluate_rational_domain` rejects any string containing "e" or "." and otherwise only parses i64 (lines 627–645). Grafting itself is ordinary typed-tree substitution, delegated to omega_operad_theory. The operad vocabulary (O⁺, O⁻, ideal I) is naming, not a checked operad law: no associativity or unit test is in this file. Otherwise prompt plumbing. |
| omega_symbol_game_runtime/src/operand.rs | Size and status filter for "skill operand" text snippets injected into prompts (≤3, ≤1200 tokens, Promoted only) | n/a | none | SUSPECT test (lines 174–180); the file itself is SKIP (prompt plumbing) | The only test, `rejects_invalid_boundary_mutant`, asserts `Ok(1).is_ok()` and `Err(..).is_err()` on two literals. The doc on lines 109–110 says a mutation of the filter "must fail tests"; no test calls `select_operands_for_injection`. |
| omega_symbol_game_runtime/src/stabilizer/{mod,solver,input,certificate}.rs (4 files) | For ≤8 qubits and ≤24 commuting Pauli terms with rational weights and ±1 targets: picks independent generators over F2 (symplectic vectors, via f2.rs), writes each term as a signed product of generators, enumerates all 2^k sign assignments, returns the minimum penalty Σ w(1 − target·λ)/2 and its degeneracy 2^(n−k)·#minimisers; reports an anticommuting pair as out of scope | Exact (Rational64 in, BigRational sum, i64 out with refusal on overflow) | code/python/src/wdp/quantum_supplements/toric_syndrome.py (stabilizer syndromes), TFQ-0661 (Pauli); no node states this ground-energy problem | REFERENCE; certificate.rs is weaker than its doc (line 496) | The solver is sound as read. `certificate::check` ("total certificate checker") reruns `solve` on the case and compares fields (line 496), so it is a self-comparison, not an independent check; only the OUT_OF_SCOPE branch re-verifies a witness (anticommutation, lines 107–143). None of the four files has a test of the solver; their only tests are the generated capacity-struct test. Depends on omega_quantum_physics::pauli (another slice). |
| omega_symbol_game_runtime/src/rewriting/{mod,reduction,peak}.rs (3 files) | String rewriting: apply a rule at a position, replay a declared path, breadth-first reachable set under a step budget (returns "closed" only when the frontier empties), critical pairs from overlaps of left-hand sides, and joinability of two endpoints by intersecting two closed reachable sets (nearest common reduct by distance) | Exact (strings, u64 counts) | DER-182, DER-186 (lean4/Computation/Rewriting.lean, WordRewriting.lean: one step, reach, contexts, decided bounded reach) | FILLS-GAP (DER-186 "decided bounded reach": omega_codex has the Lean, no Rust) | Sound and careful about what it claims: an exhausted budget gives BOUNDED_WITH_UNJOINED_PEAK, never non-confluence; NOT_JOINABLE only when both reachable sets closed. It does not decide confluence of a system and says so. peak.rs also carries host-policy plumbing (SHA-256 "pins" of a presentation, SELF_CONSISTENT_ONLY token) that is not mathematics. Self-contained apart from crate::canonical::framed_sha256. |
| omega_symbol_game_runtime/src/rewriting/permutation.rs | Cycle decomposition and exact order (lcm of cycle lengths, BigUint) of a permutation given as single-symbol rules | Exact | none found | REFERENCE; SUSPECT test (lines 174–180) | The function is correct as read. Its only test is the literal `Ok(1).is_ok()` check; tests.rs and operation_tests.rs never call `permutation_order`. |
| omega_symbol_game_runtime/src/rewriting/tests.rs, operation_tests.rs (2 files) | Tests: forged endpoints on either branch are refused by replay; growing rules stay bounded; a cycling (non-terminating) system with a finite reachable set is still decided; nearest join "mn" preferred over lexicographic "a"; the critical pairs of {ab→c, bc→a} are exactly one (abc → cc, aa); digest is order-independent and not delimiter-injectable | n/a | DER-182, DER-186 | REFERENCE (tests) | The assertions check computed values against hand-derived ones, and several guard their own fixtures. Good fixtures to carry over if rewriting is ported. |

## omega_symbol_game

Most files in this crate are JSON "host seams": they parse a request, call a mathematics crate from another slice (omega_wdp, omega_homology, omega_functional, omega_number_theory), and wrap the answer. The rows say so where that is the case.

| Path | What it computes (one plain line) | Exact or float | Omega Codex match | Verdict | Notes |
|---|---|---|---|---|---|
| omega_symbol_game/src/derivation_dag_witnesses.rs | 33 functions, each returning `passed: bool` and a list of "covered" node ids of the legacy 177-node Pre-Genesis-to-Finite-QM DAG; a master receipt ANDs them | Exact (i64, usize, BigRational) | The legacy DAG it names (PG-*, L1-*, FQ-*, GP-*, DS-*, IMPL-* ids) is an ancestor of dag/derivation_dag.json; ids differ. Topics overlap DER-54/55, DER-155, DER-159, TFQ-0544 and the Cabello, CHSH and Mermin–Peres nodes | SUSPECT (whole file; worst lines below) | Presented as "exact computational witnesses" for all 177 nodes. Most checks are literals compared with literals, or identities that hold for any input. Examples: line 240–242 `c3_min_l1 = 1; k4_extended_min_l1 = 1; ok = 1 <= 1` stands for PG-WDP-GROWTH-NO-REPAIR; line 374 `2 + 72 + 72` and line 1418 `50 + 96` both "give" the Cabello polytope count 146 (two different literal splits, nothing enumerated); line 350 finds k with 2 == 2^k and calls it the p = 2 power rule; line 389 a dual objective typed in as 1+1+1+1, divergence never checked; line 413–418 "Lüders idempotence" and "graded coboundary" are `(1,1) != (1,0)` and `15 − 15 == 0`; line 438 `majorana_ok = comm_trace_zero`, where the commutator matrix on line 425 is itself a literal; lines 963–967 `[true, false].all()`; lines 918–926 `c500_scoped_blocks = 10; == 10`, `24 != 48`; line 1339 a literal sum of "legacy float debt files" == 79; lines 1726–1755 sum literal arrays to 177 nodes and 172 routes and call it DAG completeness; lines 2422–2488 and 2504–2697 (tranches 23–24) run one index-only formula per node id (the node's content is not used), check `countermodel == idx + 2r`, which is true by the definitions three lines above, and compare sums of a typed-in table with typed-in totals 2540, 921, 63620, 16885. Each family lists many more covered nodes than it has checks (e.g. family 9 lists DS-QM110-111-LQG-GR-KINEMATICAL-SHADOWS and DS-QM090-092-AUTHORITY-FIREWALL with nothing computed for them). Real small computations do exist and are correct as read: Mermin–Peres 3×3 parity has 0 of 512 assignments (lines 532–549); all 16 deterministic CHSH values have |S| = 2 (lines 557–563, 1222–1228); the odd 3-cycle satisfies at most 2 of 3 parity constraints (lines 493–501); Cabello's 9 contexts give every ray degree 2 (lines 354–371); Pythagorean CHSH value 14/5; K₂,₃ primal value 4 at one point. The 4 tests only assert `passed` and the typed-in sums. Do not cite this file as evidence for any node. |
| omega_symbol_game/src/mssn_sn_stages.rs | Seven "S(n) stage checks" S(0)–S(6) | Exact | docs/codex_spine.md rungs (Floor, Distinction, Succession) by topic only | SUSPECT (lines 14–62) | The checks are true by construction: S(0) is `0 == 0` and two empty sets; S(1) a one-element set has length 1; S(3) includes the literal `cost_floor == 2`; S(5) a 3-element array has length 3; S(6) the identity closure returns its argument. S(4) does count pairs. The module doc says "nothing here is a proof", which is accurate; the names (`ground_inertia`, `retraction_identity`) say more than the code does. |
| omega_symbol_game/src/mssn_tower.rs, mssn_tower_tests.rs (2 files) | Parser and serializer for the packet grammar `<> | <word> | op<packet*>` over 0-9a-z with two error profiles; "active at level" test for levels 0 and 1 only; loads a 101-row stage table pinned by SHA-256 | Exact (strings) | none | SKIP (wire grammar; ported from PFP Python, golden-file parity tests) | Tests compare against a JSON fixture written by the old Python, so they pin parity, not correctness. Levels above 1 are refused as undeclared. The stage table is text. |
| omega_symbol_game/src/pinned_permutation.rs | Compares a claimed permutation order (decimal string) with the order computed by rewriting::permutation_order for a host-pinned presentation | Exact | none | SKIP (wire wrapper around rewriting/permutation.rs) | The one real test covers only the non-total branch. |
| omega_symbol_game/src/wdp_kernel.rs | Calls omega_wdp::application_kernel::check_certificate on a JSON model and certificate; adds digests | n/a | code/python/src/wdp/standalone_calculi/certified_progress.py, belief_game.py by topic | SKIP (host seam; the checker is in omega_wdp, another slice) | Tests accept a pilot WIN_OPTIMAL certificate and refuse a tampered rank; those exercise omega_wdp. |
| omega_symbol_game/src/wdp_observation.rs | Parses states, a query and priced instruments; calls omega_wdp::observation_cost solve / verify | Exact rational strings | fm/lean/Math/InformationTheory/PricedObservation.lean, WitnessedDifference/AdaptiveQueryBudget.lean by topic | SKIP (host seam) | Test pins fixed-suite value "1/2" on a 3-state instance and refusal of a tampered certificate. |
| omega_symbol_game/src/wdp_packet.rs | Size and depth limits, then omega_wdp::wdp_source_packet evaluate / replay | n/a | none | SKIP (wire limits) | |
| omega_symbol_game/src/continuum.rs | JSON dispatcher for five checks done in other crates: cyclic embedding Z/n → Z/m commutes; finite average of a trigonometric polynomial equals its zero coefficient when order > max frequency; Lipschitz sample enclosures; graph symmetry; cochain-complex symmetry | Exact | lean4/FiniteToContinuum/{FiniteCyclicDuality,CochainSymmetry,EnclosureAlgebra}.lean | SKIP (adapter; arithmetic in omega_number_theory and omega_homology); one SUSPECT line (165–166) | `eval_graph_symmetry` returns the literals `"incidence_intertwines": true, "laplacian_equivariant": true` whenever `verify_graph_symmetry` returns Ok. Whether that call checks the Laplacian is decided in another crate. No tests of its own. |
| omega_symbol_game/src/coupled_relational_operad.rs | Seven fixed "stages": projectors P± on Q², the symmetric and difference projectors on Q³, their Kronecker products on Q²⊗Q³, Q³⊗Q³ and (Q³)^⊗3; sector ranks by trace; an orthogonality-and-completeness defect; the commutator K = R − R⁻¹ of the 3-cycle with K³ + 3K; S₃ symmetric / mixed / alternating split of the difference sector; brute-force spanning-tree counts of the diamond (4 vertices, 5 edges) and the prism (6 vertices, 9 edges) and how many trees leave a chord defect for one fixed edge cochain | Exact (BigRational, i64) | DER-64 (spanning-tree gauge and fundamental-cycle holonomy), DER-113 (commutator trace), DER-132 by topic; no node states the S₃ sector ranks | REFERENCE for the linear algebra; SUSPECT for the receipt (lines 925–937, 331–369, 396–397) | The matrix work is real and exact as read. But `status: "PASS"` depends only on whether optional expected values in the request match and on `free_parameter_count == 0` (lines 908–937); none of the computed defects is checked to be zero, so PASS does not mean the identities hold. Stage 1 ("survivor tower") counts entries of a typed-in list of strings (lines 331–369). Stage 2 returns literal arrays `[1,1,1,1]`, `[1,-1,-1,1]` as "scaled projector rows" (lines 396–397). There is no test of any stage in the file; the only test is the generated capacity-struct test. Self-contained (num, serde). |
| omega_symbol_game/src/genesis.rs | Three types for "G0 → G1 → G2": a zero-sized datum, a bracket scanner (counts and depth profile of a `<`/`>` word), admission of Dyck words; an "observer regime" (a list of wrap depths and an evaluation to a rational); a checker for irreflexivity and asymmetry of a finite relation with a seeded SplitMix64 generator and a BLAKE3-bound score receipt | Exact | fm/lean/PrimitiveDifference.lean, WitnessedDifference/Beginning.lean, MinimalSeparation.lean; code/python/src/wdp/genesis_and_sn.py; spine rungs Floor and Distinction | SUSPECT (lines 238, 492–504; 595–599; 352–365; 888–894) | (1) Separation can never happen. `OpaqueDatum` is zero-sized and `render` ignores its datum argument (line 238), so `context.fill(left)` and `context.fill(right)` are always the same carrier and `separating_context` (lines 492–504) returns `None` for every regime, not only the ground one. The module doc says separation is "relative to an admitted family of contexts"; in this code no family separates anything. (2) `LandauVerdict::is_strict` says "a strict partial order needs both" irreflexive and asymmetric (lines 595–599); transitivity is not checked. (3) `boundary_isolated` re-checks the two conditions `admit` already enforced, so it is true for every admitted context (lines 352–365); the comment correctly says it is not d² = 0. (4) The only test asserts `Ok(1).is_ok()` (lines 888–894). The Dyck scanner and the relation checker are correct for what they compute. |

## omega_woland

Only six small files of this crate were read. They are support code.

| Path | What it computes (one plain line) | Exact or float | Omega Codex match | Verdict | Notes |
|---|---|---|---|---|---|
| omega_woland/src/exact.rs | Serde wrapper: JSON number ↔ BigInt | Exact | none | SKIP (serialization) | |
| omega_woland/src/stage/exact.rs | Serde wrapper: quoted string ↔ BigRational; accepts `a/b`, decimals and exponent notation | Exact after parsing | code/rust/src/lib.rs rational parsing, by function only | SKIP (serialization) | Unlike `omega_kernel::parse_exact`, this parser accepts "0.5" and "1e3" and converts them exactly (lines 34–52). Two different input policies exist in the same workspace; a port should pick one. |
| omega_woland/src/teamwork/mod.rs | Module list | n/a | none | SKIP | |
| omega_woland/src/teamwork/mt19937.rs | Mersenne Twister seeded as CPython `random.Random(int)`; 32- and 64-bit draws | Exact (integer) | none | SKIP (RNG port for replaying a Python run) | Test compares four outputs with values quoted from CPython; I could not re-run CPython here, so the constants are unverified by me. |
| omega_woland/src/stage/numpy_rng.rs | NumPy SeedSequence(u32) → PCG64 → uniform and ziggurat standard normal | Float (f64 by design, bit-compatibility with NumPy is the goal) | none | SKIP (RNG port) | Says it is numerical. Tables live in numpy_ziggurat.rs (not read). |
| omega_woland/src/soundness.rs | Calls omega_epk::lggr_v::check_soundness(D, Q) and stores the report | Exact | none in this file | SKIP (wrapper) | |

## Coverage

Read in full: 35 of 308 files, 17,701 of 143,570 lines (12% of lines). Every row above is for a file read in full.

How the reading was done, so the claim is checkable:
- Files were printed with line numbers, blank lines and lines holding only closing brackets removed, and long lines cut at 88 to 170 columns. A few long string literals and long `format!` lines were therefore seen only up to the cut.
- 231 of the 308 files carry the same generated block (a `BoundaryRecord<hash>` capacity struct with its own test, or a `rejects_invalid_boundary_mutant` test). I read that block in full four times (homology_holonomy.rs, modular.rs, stabilizer/mod.rs, stabilizer/solver.rs). In later files its lines were removed mechanically when they matched the block line for line after replacing the 8-hex-digit suffix; the count removed was printed per file.

Why the rest was not read: the slice is 143,570 lines, which does not fit in one reviewer's context. I split it into 14 parts and tried to start 14 sub-reviewers; all 14 were refused because the session was already at its limit of 20 concurrent agents. I then read by priority myself: the files that compute mathematics on their own first, then the file that names the derivation DAG.

To finish the slice, the 14 part lists and a ready sub-brief are in the session scratchpad: `s07_part_01.txt` … `s07_part_14.txt` and `s07_sub_brief.md` (about 10,000 lines per part). The parts include the 35 files already read.

## Counts across the slice from text search (not a review)

These come from searching the files, not from reading them.
- 231 of 308 files contain the comment `Mutation Accounting: killed=6, survived=0, ...`. The numbers are the same in every file. In the 35 files read, nothing in the file supports the figure; where a test sits next to it, the test is the generated capacity-struct test or the literal `Ok(1).is_ok()` test. Treat the comment as a literal, not a mutation-testing result.
- 24 files contain a test `rejects_invalid_boundary_mutant` (12 in omega_symbol_game, 6 in omega_symbol_game_runtime, 6 in omega_woland). In the three I read (operand.rs, rewriting/permutation.rs, genesis.rs) it asserts two literals against themselves.
- 175 files contain a generated `BoundaryRecord<hash>` struct unrelated to the file's subject.
- 20 files mention `f64` or `f32`. The heavy ones are omega_woland/src/stage/numpy_ziggurat.rs (514 mentions, NumPy tables) and omega_symbol_game/src/epics/manifold.rs (14). Neither was read.

## Not read

273 files, 125,869 lines. Reason for all of them: not reached (see Coverage). No verdict is given for any of these. The third column is the file's own first doc-comment line, copied by script so a later reviewer can order the work; it is the file's claim about itself, not a finding.

| Path | Lines | File's own first doc line (unverified) |
|---|---|---|
| omega_symbol_game/build.rs | 196 | (no module doc line) |
| omega_symbol_game/src/anthropic_host.rs | 384 | The Anthropic Messages transport as a Symbol Game host action. |
| omega_symbol_game/src/anti_skill_host.rs | 505 | Closed compiled truth-boundary detector snapshot; never admission evidence. |
| omega_symbol_game/src/architecture_dag.rs | 287 | Read current repository artifacts before accepting an ownership DAG record. |
| omega_symbol_game/src/arms.rs | 134 | Matched Arms Harness and Statistics Validator (U08). |
| omega_symbol_game/src/bin/verify_phi2.rs | 239 | JSON line adapter for the canonical finite rational Phi2 (degree-2 obstruction) verifier. |
| omega_symbol_game/src/bin/verify_phi3.rs | 158 | JSON line adapter for the canonical finite rational Phi3 (degree-3 obstruction & Bianchi) verifier. |
| omega_symbol_game/src/bin/verify_phi4.rs | 122 | JSON line adapter for the canonical finite rational Phi4 (degree-4 obstruction & Pontryagin/curvature) verifier. |
| omega_symbol_game/src/bin/verify_wall_functionals.rs | 548 | Replay only the exact functional claims in an omega_id_run wall deposit. |
| omega_symbol_game/src/certifiers.rs | 190 | Sovereign certifier integrations bridging omega_certifiers into the Symbol Game host. |
| omega_symbol_game/src/challenge.rs | 556 | Challenge Packet Runner with Commit-Reveal (U07). |
| omega_symbol_game/src/coda.rs | 509 | Input-bound CODA-CODA_GTLA pipeline evaluation across the runtime seam. |
| omega_symbol_game/src/context/admission.rs | 164 | Raw-byte admission for context requests (ticket EC-09a). |
| omega_symbol_game/src/context/attestation.rs | 92 | Build attestation at the context seam (ticket EXE-03). |
| omega_symbol_game/src/context/limits.rs | 82 | Accepted limits for context operations (CTX-03). |
| omega_symbol_game/src/context/mod.rs | 336 | Computation-context seam: one typed path from raw request bytes to a |
| omega_symbol_game/src/context/observation_cost.rs | 270 | The pilot operation: priced observation cost (P4, Codex GEN-WDP-47, |
| omega_symbol_game/src/context/record.rs | 534 | Execution records at the context seam (ticket EXE-01). |
| omega_symbol_game/src/context/refusal.rs | 131 | The closed refusal vocabulary of context operations (CTX-01). |
| omega_symbol_game/src/context/registry.rs | 188 | The computation-context operation contract and its closed registry (CTX-01). |
| omega_symbol_game/src/context/replay.rs | 97 | Offline replay entry for the separate verifier (ticket RPL-01). |
| omega_symbol_game/src/daemon.rs | 394 | Persistent stdio daemon for high-speed NDJSON runtime invocation. |
| omega_symbol_game/src/ddc.rs | 631 | DDC tape verification runtime action. |
| omega_symbol_game/src/decode_v2.rs | 308 | Byte-level validation for the declared finite output language. V1 is unchanged. |
| omega_symbol_game/src/epics/bytecode/compile.rs | 474 | (no module doc line) |
| omega_symbol_game/src/epics/bytecode/machine.rs | 423 | (no module doc line) |
| omega_symbol_game/src/epics/bytecode/mod.rs | 165 | Symbolic bytecode register machine and its grammar compiler. |
| omega_symbol_game/src/epics/bytecode/tests.rs | 837 | (no module doc line) |
| omega_symbol_game/src/epics/coda.rs | 517 | CODA layer bridges and the quarantine for speculative adapters. |
| omega_symbol_game/src/epics/dda.rs | 1118 | Discrete Deformation Calculus composition and the Meron cluster sign solver. |
| omega_symbol_game/src/epics/debate.rs | 1087 | Adversarial disagreement localization over a precommitment DAG. |
| omega_symbol_game/src/epics/grammar.rs | 823 | Incremental token frontiers and grammar-aligned decoding. |
| omega_symbol_game/src/epics/guard.rs | 380 | Rejection receipts and learned guard rails. |
| omega_symbol_game/src/epics/library.rs | 455 | Research-library custody: the census, the evidence ceiling, and the |
| omega_symbol_game/src/epics/manifold.rs | 942 | Constraint pressure, thermodynamic annealing, and grammar termination. |
| omega_symbol_game/src/epics/mod.rs | 191 | Epic modules for the Symbol Game. |
| omega_symbol_game/src/epics/modular.rs | 135 | Integer modular arithmetic shared by Rust-side Symbol Game re-derivations. |
| omega_symbol_game/src/epics/ooutwire.rs | 470 | The Ooutwire ingestion manifest and the glyph game registry. |
| omega_symbol_game/src/epics/probing.rs | 669 | Prompt topology probing: discrete curvature, exactly. |
| omega_symbol_game/src/epics/retraction.rs | 1122 | The seven-act retraction engine, its descent validator, and the Cemetery. |
| omega_symbol_game/src/epics/transport.rs | 862 | Functorial carrier transport with exact loss accounting. |
| omega_symbol_game/src/foundation/dda.rs | 680 | (no module doc line) |
| omega_symbol_game/src/foundation/extension.rs | 537 | (no module doc line) |
| omega_symbol_game/src/foundation/packet.rs | 303 | (no module doc line) |
| omega_symbol_game/src/foundation/repair.rs | 516 | (no module doc line) |
| omega_symbol_game/src/foundation.rs | 153 | Primitive-first, exact finite foundation for the Symbol Game. |
| omega_symbol_game/src/functional.rs | 426 | Input-bound exact functional evaluation across the runtime seam. |
| omega_symbol_game/src/genesis_reports.rs | 158 | Bounded native transport for Genesis admission reports. No filesystem I/O. |
| omega_symbol_game/src/genesis_resolution.rs | 546 | Bounded, input-bound Genesis potential certificates from the existing exact solver. |
| omega_symbol_game/src/glyph_trajectory.rs | 524 | Bounded native execution of declared glyph-game turns. |
| omega_symbol_game/src/graph.rs | 416 | Bound graph evaluation on the existing projection and LGGR rails. |
| omega_symbol_game/src/host/frontier.rs | 198 | Replayed guard compilation and exact candidate fingerprint masking. |
| omega_symbol_game/src/host/intake.rs | 348 | Request profile validation and explicit source-evidence binding grades. |
| omega_symbol_game/src/host/prime_execution.rs | 868 | Exact Prime 0/1/2 execution, witness commitments and typed mathematical refusals. |
| omega_symbol_game/src/host.rs | 504 | Prime-host orchestration. Intake fences precede exact execution and evidence sealing. |
| omega_symbol_game/src/invoke/council.rs | 29 | OEGOV003 council decision actions. AuthorityEffect: None. |
| omega_symbol_game/src/invoke/decode_controls.rs | 27 | C005 decode-control checks through the runtime seam. AuthorityEffect: None. |
| omega_symbol_game/src/invoke/evidence.rs | 362 | Candidate-bound evidence, patch admission and source/Lean audit dispatch. |
| omega_symbol_game/src/invoke/exact.rs | 1199 | Native exact mathematics and certificate verification; no transport or host I/O. |
| omega_symbol_game/src/invoke/level_engine.rs | 196 | Level Engine checks through the runtime seam. AuthorityEffect: None. |
| omega_symbol_game/src/invoke/majorana_math.rs | 1174 | Bounded wire adapters for the paper's native math owners. No local solvers. |
| omega_symbol_game/src/invoke/native_functional.rs | 549 | Bounded transport to canonical finite functional calculations. |
| omega_symbol_game/src/invoke/native_homology.rs | 515 | Wire validation for the canonical exact homological-perturbation owner. |
| omega_symbol_game/src/invoke/native_matrix.rs | 642 | Bounded wire adapters to the canonical exact matrix implementations. |
| omega_symbol_game/src/invoke/normal_forms.rs | 26 | Relational, topological, cancellation and boundary normal-form checks, and |
| omega_symbol_game/src/invoke/oeos.rs | 24 | OEOS harness-event chain verification. AuthorityEffect: None. |
| omega_symbol_game/src/invoke/operads.rs | 24 | Skill-operad decisions through the runtime seam. AuthorityEffect: None. |
| omega_symbol_game/src/invoke/paper_rules.rs | 64 | Runtime wire for the research-paper rules. AuthorityEffect: None. |
| omega_symbol_game/src/invoke/pfp_aggregates.rs | 137 | PFP run-root decision rules through the runtime seam. AuthorityEffect: None. |
| omega_symbol_game/src/invoke/pfp_cochain.rs | 17 | Tree-cochain repair and PFP retraction evidence through the runtime seam. |
| omega_symbol_game/src/invoke/pfp_gate.rs | 23 | PFP fail-closed gate through the runtime seam. AuthorityEffect: None. |
| omega_symbol_game/src/invoke/pfp_immune.rs | 24 | Legacy PFP immune turn loop through the runtime seam. AuthorityEffect: None. |
| omega_symbol_game/src/invoke/pfp_math.rs | 56 | PFP mathematics actions moved out of Python. AuthorityEffect: None. |
| omega_symbol_game/src/invoke/pfp_tower.rs | 95 | PFP MSS-N tower actions through the runtime seam. AuthorityEffect: None. |
| omega_symbol_game/src/invoke/policy.rs | 31 | Local-CI gate evaluation through the runtime seam. AuthorityEffect: None. |
| omega_symbol_game/src/invoke/ports.rs | 398 | Explicit host effects: provider, filesystem, Woland and subsystem adapter dispatch. |
| omega_symbol_game/src/invoke/presentations.rs | 233 | Build-bound rewrite presentations. Candidate inputs cannot replace these pins. |
| omega_symbol_game/src/invoke/pr_audit.rs | 27 | PR-audit REFUTE/VERIFY decisions through the runtime seam. AuthorityEffect: None. |
| omega_symbol_game/src/invoke/qddc.rs | 424 | Strict wire conversion for finite QDDC. Mathematical operations are native. |
| omega_symbol_game/src/invoke/qm_classical.rs | 550 | Bounded experiment wire format; mathematics stays in sovereign owners. |
| omega_symbol_game/src/invoke/requests.rs | 501 | Strict invocation DTOs and refusal encoding at the JSON boundary. |
| omega_symbol_game/src/invoke/tests.rs | 1007 | (no module doc line) |
| omega_symbol_game/src/invoke/wire.rs | 235 | Exact wire encodings and their declared digest profiles; no host I/O. |
| omega_symbol_game/src/invoke/woland_domain.rs | 41 | Woland domain laws through the runtime seam. AuthorityEffect: None. |
| omega_symbol_game/src/invoke/workflow.rs | 1095 | Sequential search, descent, composition and challenge orchestration over supplied values. |
| omega_symbol_game/src/invoke.rs | 808 | Unified runtime invocation dispatcher for cross-language FFI seam. |
| omega_symbol_game/src/jcs.rs | 26 | The RFC 8785 subset byte screen shared with omega_woland and omega_policy. |
| omega_symbol_game/src/lggr.rs | 399 | LGGR runtime actions for Symbol Game. |
| omega_symbol_game/src/lib.rs | 202 | Atomic, evidence-only host for Symbol Game candidates. |
| omega_symbol_game/src/main.rs | 381 | (no module doc line) |
| omega_symbol_game/src/mcp.rs | 515 | Bounded MCP stdio transport. All tools execute the existing native owners. |
| omega_symbol_game/src/measurement_certificate.rs | 403 | Input-bound finite measurement certificates for PO-000 section 7.8. |
| omega_symbol_game/src/model.rs | 412 | One call to a free OpenRouter model through the repository's single call |
| omega_symbol_game/src/policy.rs | 1416 | Who may spend what, and what the engine remembers between requests. |
| omega_symbol_game/src/port_host.rs | 606 | Input-bound native application endpoints over existing domain crates. |
| omega_symbol_game/src/prime.rs | 563 | Prime 000 admission and replay runtime actions. |
| omega_symbol_game/src/projection.rs | 559 | Prompt-bound declared finite carrier projection. No semantic inference. |
| omega_symbol_game/src/prompt_geometry_host.rs | 224 | Wire adapter for the existing numerical density engine. No provider I/O. |
| omega_symbol_game/src/protocol.rs | 999 | (no module doc line) |
| omega_symbol_game/src/public_runs.rs | 566 | Retention of public runs: every authorized request the website sends to |
| omega_symbol_game/src/reply_control.rs | 240 | Untrusted machine-block parsing and residual declaration checks. |
| omega_symbol_game/src/report_operation.rs | 396 | Runtime composition of the report checker, detached operator, policy and |
| omega_symbol_game/src/research_host.rs | 222 | Research-loop operations on the `woland_support` host surface. |
| omega_symbol_game/src/review.rs | 1513 | Paper review v0: a bounded producer–critic loop over a paper's sections. |
| omega_symbol_game/src/run.rs | 167 | One beta run: seed -> operad mining and QM reading -> PFP template -> |
| omega_symbol_game/src/server.rs | 1122 | HTTP front for the engine: `POST /v1/analyze`, `POST /v1/workbench/*`, |
| omega_symbol_game/src/signed_transport.rs | 313 | Bounded signed-gauge wire adapter over the sovereign holonomy certifier. |
| omega_symbol_game/src/wire_limits.rs | 133 | Bounded transport preflight for programmatically supplied JSON values. |
| omega_symbol_game/src/woland_checker.rs | 504 | Host-owned finite C011 verification over exact candidate bytes. |
| omega_symbol_game/src/woland_checker_tests.rs | 643 | Native C011 composition contracts. AuthorityEffect: None. |
| omega_symbol_game/src/woland_command.rs | 486 | `omega_symbol_game woland run-bout` calls the in-process host. |
| omega_symbol_game/src/woland_custody.rs | 448 | Woland's versioned storage cutover, independent of caller path claims. |
| omega_symbol_game/src/woland_host.rs | 2270 | Native Woland composition root. Domain execution stays behind its owned ports. |
| omega_symbol_game/src/woland_live_admission.rs | 563 | Verify and consume the operator's existing signed instruction decision before live IO. |
| omega_symbol_game/src/woland_scoring.rs | 440 | Concrete exact carrier scorer over the existing native projection solver. |
| omega_symbol_game/src/woland_support.rs | 943 | Native boundaries for Woland's public Python DTO callers. AuthorityEffect: None. |
| omega_symbol_game/src/work.rs | 263 | The work lane: host-funded Anthropic calls for real work. |
| omega_symbol_game/src/workbench_routes.rs | 742 | `POST /v1/workbench/{prepare,call,check,package,cancel}`. |
| omega_symbol_game_runtime/build.rs | 342 | Compile-time enforcement of the governance packet contracts. |
| omega_symbol_game_runtime/src/aggregate_rules/code_change.rs | 198 | Code-change candidate rules: path fences, budgets, gate receipts, terminal. |
| omega_symbol_game_runtime/src/aggregate_rules/llm_turn.rs | 473 | LLM-turn candidate rules: reply machine block, binding, budgets, terminal. |
| omega_symbol_game_runtime/src/aggregate_rules/tests.rs | 100 | Golden parity with the Python decision cores, frozen before the port. |
| omega_symbol_game_runtime/src/aggregate_rules.rs | 116 | Decision rules of the PFP code-change and LLM-turn run roots. |
| omega_symbol_game_runtime/src/answer.rs | 75 | Checks on the model's answer string. These read what the model wrote; a |
| omega_symbol_game_runtime/src/canonical.rs | 691 | Strict canonical encoding and length-delimited domain digests. |
| omega_symbol_game_runtime/src/catalog.rs | 142 | The prompt anti-pattern / healthy-operation catalog, read from JSON. |
| omega_symbol_game_runtime/src/code_change/commands.rs | 492 | Sequential create, submit and candidate-bound gate evaluation commands. |
| omega_symbol_game_runtime/src/code_change/tests.rs | 587 | (no module doc line) |
| omega_symbol_game_runtime/src/code_change/validation.rs | 103 | Pure input, path-list and budget validation for code-change admission. |
| omega_symbol_game_runtime/src/code_change.rs | 445 | Code Change Proposal, Patch candidate submission, and Gate validation. |
| omega_symbol_game_runtime/src/curriculum.rs | 181 | Curriculum and Self-Play Instance Generators (U23). |
| omega_symbol_game_runtime/src/decode_control.rs | 342 | Exact decode control and logit-level intervention receipt verifier. |
| omega_symbol_game_runtime/src/diff_parser.rs | 572 | Strict unified diff parser and security path validation. |
| omega_symbol_game_runtime/src/driver.rs | 614 | Real Model-in-the-Loop Engine Turn Driver (U05). |
| omega_symbol_game_runtime/src/immune_fence.rs | 278 | Render admitted, reviewed guidance without copying detector fixtures into prompts. |
| omega_symbol_game_runtime/src/interface.rs | 349 | Transport-independent `symgam` request boundary. |
| omega_symbol_game_runtime/src/jcs.rs | 585 | Bounded local encoding profile; not a full RFC 8785/JCS conformance claim. |
| omega_symbol_game_runtime/src/lean_verify.rs | 1052 | Lean 4 Source Scanner and Axiom Audit Engine (U17). |
| omega_symbol_game_runtime/src/lib.rs | 316 | The Symbol Game round loop and its exact domain adapters. |
| omega_symbol_game_runtime/src/main.rs | 182 | Thin sequential stdin/stdout adapter for the transport-independent `symgam` interface. |
| omega_symbol_game_runtime/src/mine.rs | 484 | Mine a seed prompt into a planar coloured operad tree and find anti-pattern |
| omega_symbol_game_runtime/src/packets.rs | 766 | Candidate packets, host round records, and frontier state. |
| omega_symbol_game_runtime/src/packet_wire.rs | 483 | Python-compatible omega-canonical-v1 packet wire checks. |
| omega_symbol_game_runtime/src/paper_rules/code_tests.rs | 137 | Python code and test layout rules. AuthorityEffect: None. |
| omega_symbol_game_runtime/src/paper_rules/deposit.rs | 995 | Deposit-consistency rules from the 2026-10-12 review of the MUB(6) deposit. AuthorityEffect: None. |
| omega_symbol_game_runtime/src/paper_rules/latex.rs | 256 | LaTeX and PDF rules. AuthorityEffect: None. |
| omega_symbol_game_runtime/src/paper_rules/lean.rs | 363 | Lean 4 package rules. AuthorityEffect: None. |
| omega_symbol_game_runtime/src/paper_rules/math_claims.rs | 635 | Mathematical-model and claim-hygiene rules over the manuscript prose. AuthorityEffect: None. |
| omega_symbol_game_runtime/src/paper_rules/mod.rs | 301 | Research-paper package gate rules. AuthorityEffect: None. |
| omega_symbol_game_runtime/src/paper_rules/notebooks.rs | 198 | Companion-notebook rules. AuthorityEffect: None. |
| omega_symbol_game_runtime/src/paper_rules/package.rs | 221 | A paper package as the rules see it: relative posix path -> bytes. AuthorityEffect: None. |
| omega_symbol_game_runtime/src/paper_rules/packaging.rs | 375 | Packaging rules: manifests, paths, directories, verifiers, witnesses. AuthorityEffect: None. |
| omega_symbol_game_runtime/src/paper_rules/pandoc.rs | 651 | Pandoc and XeLaTeX build-hygiene rules and their text probes. AuthorityEffect: None. |
| omega_symbol_game_runtime/src/paper_rules/review.rs | 288 | Adversarial paper-review adjudication over declared attestations. AuthorityEffect: None. |
| omega_symbol_game_runtime/src/paper_rules/supplement.rs | 577 | Supplement republication review rules C01-C17 (PO-000 remediation). AuthorityEffect: None. |
| omega_symbol_game_runtime/src/paper_rules/text.rs | 443 | Python string and `re` behaviour the rules relied on. AuthorityEffect: None. |
| omega_symbol_game_runtime/src/pfp_gate/host_stages.rs | 560 | Host stage rules of the staged PFP pipeline. AuthorityEffect: None. |
| omega_symbol_game_runtime/src/pfp_gate/mod.rs | 953 | PFP fail-closed refusal gate for the pilot checkers. AuthorityEffect: None. |
| omega_symbol_game_runtime/src/pfp_gate/pyval.rs | 560 | Python value trees for the PFP fail-closed gate. AuthorityEffect: None. |
| omega_symbol_game_runtime/src/pfp_gate/tests.rs | 89 | Golden parity with the Python gate it replaced. AuthorityEffect: None. |
| omega_symbol_game_runtime/src/pfp_gate/text.rs | 301 | Text scans of the PFP fail-closed gate. AuthorityEffect: None. |
| omega_symbol_game_runtime/src/pfp_task_turn.rs | 569 | Native string-answer profile of Python PFP task_turn, not a task-specific judge. |
| omega_symbol_game_runtime/src/prompt_artifact.rs | 1073 | Python-compatible prompt artifact compilation and strict wire verification. |
| omega_symbol_game_runtime/src/prompt_turn.rs | 350 | Prompt compilation, turn execution, and obstruction elimination receipts. |
| omega_symbol_game_runtime/src/refusal.rs | 80 | The refusal every Symbol Game and Woland port returns. AuthorityEffect: None. |
| omega_symbol_game_runtime/src/research_evidence.rs | 261 | Research source artifacts, intake bundles, claim packets, and evidence verification. |
| omega_symbol_game_runtime/src/scoring_frontier.rs | 880 | Discrete coboundary scoring, frontier ranking, and residual evaluation. |
| omega_symbol_game_runtime/src/scratch_board.rs | 384 | Host Scratch Space and Working Memory (U12). |
| omega_symbol_game_runtime/src/strict_json.rs | 251 | Bounded JSON with duplicate-key rejection and exact number lexemes. |
| omega_symbol_game_runtime/src/symbol_game_host.rs | 825 | Symbol Game Minimal Host & Three-Layer Verification Protocol. |
| omega_symbol_game_runtime/src/synthesis_dag.rs | 289 | Program Synthesis Loop v2: Module DAG and Stateful Retraction (U10). |
| omega_symbol_game_runtime/src/turn.rs | 101 | Wrap a seed prompt in the PFP prompt template and response template. |
| omega_woland/src/act_capture.rs | 188 | Shared source-owned seat provenance and checked candidate-list witness bytes. |
| omega_woland/src/algorithm_metadata.rs | 217 | Scoped exact cochain metadata validation; no claim about a global cover. |
| omega_woland/src/authorization.rs | 826 | Act VII selection and authorization over checked evidence and injected sinks. |
| omega_woland/src/bin/woland_dialectic.rs | 227 | Stdin command, stdout local-profile JSON receipt plus LF. AuthorityEffect: None. |
| omega_woland/src/bout_auxiliary.rs | 457 | Source sieve diagnostics, unverified sandbox reporting and re-entry genealogy. |
| omega_woland/src/bout_boundary.rs | 369 | Journal/custody boundary around injected acts. This is not the seven-act runner. |
| omega_woland/src/candidate_checks.rs | 266 | Ordered candidate-check application flow and exact audit-step emission. |
| omega_woland/src/candidate_proposals.rs | 557 | Act III: immutable content-bound proposals and source cheap-gate history. |
| omega_woland/src/carrier.rs | 1097 | Exact JSON carrier admission; topology data delegates computation to scoring ports. |
| omega_woland/src/carrier_digits.rs | 180 | (no module doc line) |
| omega_woland/src/carrier_framing.rs | 333 | Act I: carrier admission precedes history and synthetic perception. |
| omega_woland/src/checker_ports.rs | 204 | Checker contracts owned by Woland. Concrete host checkers are injected. |
| omega_woland/src/complete_bout.rs | 1602 | Seven-act application controller. IO and independent checks are injected. |
| omega_woland/src/council.rs | 605 | Council YAML assembly over existing immutable Arena records. |
| omega_woland/src/custody.rs | 396 | Seat custody with write-ahead guards. No infrastructure dependencies. |
| omega_woland/src/dialectic.rs | 1075 | Seven-act dialectic kernel. Depth is capped at 5. AuthorityEffect: None. |
| omega_woland/src/evidence.rs | 536 | Exact carrier measurements and byte-bound candidate checks. |
| omega_woland/src/evidence_parse.rs | 435 | Semantic admission of checker receipts and fenced critic findings. |
| omega_woland/src/gateway.rs | 808 | Ordered model attempts and exact admission; transports, ledger and clock are injected. |
| omega_woland/src/gauge_break.rs | 422 | Act IV: bounded diagnostic stagnation triggers a cochain-preserving lift. |
| omega_woland/src/gluing_wal.rs | 520 | Crash-recoverable, fsynced, hash-chained Write-Ahead Log (WAL) for cross-layer |
| omega_woland/src/independent_witness.rs | 542 | Act V: byte-bound critic turns and ordered candidate elimination. |
| omega_woland/src/instruction_plan.rs | 291 | Bounded, non-authorizing transport for exact ordered OEWAS instruction bodies. |
| omega_woland/src/intergates.rs | 853 | Bounded native port of the existing ten PFP diagnostic predicates. |
| omega_woland/src/intergates_source_contract.rs | 1344 | Finite source-contract profile; legacy diagnostics remain in intergates.rs. |
| omega_woland/src/jcs.rs | 180 | RFC 8785 subset: sorted objects, no insignificant whitespace, no IEEE numbers. |
| omega_woland/src/journal.rs | 274 | Pure write-ahead vocabulary and ordered crash inventory. Single writer. |
| omega_woland/src/journal_store.rs | 353 | Fsynced JSONL adapter. Reads damaged lines without promoting them to events. |
| omega_woland/src/kernel_observation.rs | 1071 | Authenticated, source-bound Lake execution; the existing native audit owns axiom parsing. |
| omega_woland/src/ledger.rs | 198 | Explicit append-only JSONL ledger. AuthorityEffect: None. |
| omega_woland/src/lib.rs | 131 | Woland specialization over generic Arena ports. AuthorityEffect: None. |
| omega_woland/src/literature_receipt.rs | 474 | Bibliographic binding receipt. AuthorityEffect: None. |
| omega_woland/src/mam.rs | 816 | MAM: the Retinue's story of one run, as Markdown, LaTeX and PDF. |
| omega_woland/src/model_json.rs | 438 | Strict decoder for JSON that arrives in model text (ticket WH-05). |
| omega_woland/src/native_gate_summary.rs | 315 | Native gate summary: coverage, residuals and the all-pass verdict derived |
| omega_woland/src/novella.rs | 648 | Evidence-led rendering with exact captured text and source-order records. |
| omega_woland/src/obstruction_identification.rs | 266 | Act II: exact scorer delegation and source-ordered obstruction audit. |
| omega_woland/src/oears_job.rs | 191 | The OEARS job state machine of the Woland research host. |
| omega_woland/src/oewas_oeeis_bridge.rs | 637 | Sovereign Rust bridge connecting `omega_epistemic_immune_system` (OEEIS), |
| omega_woland/src/pfp_gateway.rs | 912 | Active native model boundary: PFP task turns over the existing route/account ledger. |
| omega_woland/src/primary_gates.rs | 1888 | Executable bounded predicates for 22 primary and three empirical PFP gates. |
| omega_woland/src/process_observation.rs | 396 | Finite owning-host process observations authenticated relative to configured EIS trust. |
| omega_woland/src/providers/anthropic/mod.rs | 84 | Anthropic Messages API transport with the advisor and code-execution server tools and |
| omega_woland/src/providers/anthropic/raw_store.rs | 238 | Write-once custody for raw provider replies. |
| omega_woland/src/providers/anthropic/request.rs | 444 | Messages API request bodies, including the advisor and code-execution server tools. |
| omega_woland/src/providers/anthropic/response.rs | 445 | Messages API replies: typed blocks for what the host reads, raw blocks for history. |
| omega_woland/src/providers/anthropic/tool_round.rs | 228 | Returning client tool results for a turn that requested several tools at once. |
| omega_woland/src/providers/anthropic/transport.rs | 438 | The Anthropic Messages transport: quote, gate, send, persist, parse. |
| omega_woland/src/providers/budget.rs | 585 | Integer micro-USD quotes bound to effective, observed and expiring price evidence. |
| omega_woland/src/providers/credentials.rs | 262 | Explicit file first, inherited environment second; no directory search or environment writes. |
| omega_woland/src/providers/mod.rs | 189 | Provider credentials and bounded transport. AuthorityEffect: None. |
| omega_woland/src/providers/request.rs | 258 | (no module doc line) |
| omega_woland/src/providers/transport.rs | 572 | HTTP lives only here. TLS verification and inherited proxy configuration stay enabled. |
| omega_woland/src/receipt.rs | 153 | Fail-closed receipt. AuthorityEffect: None. |
| omega_woland/src/recovery.rs | 158 | Startup closure through a domain port; no cause or cost is inferred. |
| omega_woland/src/render_record.rs | 372 | Source-ordered presentation data; never canonical certificate or money data. |
| omega_woland/src/research_loop/budget.rs | 508 | The one host-owned budget ledger for a research run. |
| omega_woland/src/research_loop/canonical.rs | 248 | Canonical JSON bytes and `sha256:` digests for loop artifacts. |
| omega_woland/src/research_loop/invalidation.rs | 267 | Dependency-aware invalidation for incremental repair. |
| omega_woland/src/research_loop/mission.rs | 431 | Mission admission: the fixed contract a research run is held to. |
| omega_woland/src/research_loop/mod.rs | 210 | Host controller for the WF_RESEARCH_PFP research loop. |
| omega_woland/src/research_loop/occurrence.rs | 179 | Execution occurrences: one attempt at one stage of one round. |
| omega_woland/src/research_loop/pack.rs | 419 | The research workflow folder, checked against this controller. |
| omega_woland/src/research_loop/phase.rs | 179 | The nine loop phases and the PFP stages each one runs. |
| omega_woland/src/research_loop/response_schema.rs | 636 | A bounded JSON Schema 2020-12 validator for model responses. |
| omega_woland/src/research_loop/routing.rs | 465 | Host routing: the disposition of a completed round. |
| omega_woland/src/research_loop/state.rs | 1199 | The research-loop state machine. |
| omega_woland/src/research_policy.rs | 643 | Research repair policy for the Woland paper run graph. |
| omega_woland/src/residual_ledger.rs | 344 | Act VI: residual declaration and injected failure-history updates. |
| omega_woland/src/residual_licensing.rs | 397 | Residual laws and the licensing boundary of the Woland residual algebra. |
| omega_woland/src/routing.rs | 687 | (no module doc line) |
| omega_woland/src/run_folder_store.rs | 755 | Filesystem adapter for historical bundles and consolidated UNS/DDC/UTS/MAM bundles. |
| omega_woland/src/run_persistence.rs | 957 | Content-addressed run custody through an injected artifact transaction port. |
| omega_woland/src/run_reporting.rs | 984 | Deterministic UNS/UTS projections of captured run history, never new verdicts. |
| omega_woland/src/scene_orchestration.rs | 699 | Bounded request-bound PFP scenes between the mandatory seven acts. |
| omega_woland/src/scene_plan.rs | 618 | Declared scene plans: the order of a run as finite data that the host walks. |
| omega_woland/src/scoring_ports.rs | 115 | Woland-owned carrier scoring port; concrete certifiers are injected. |
| omega_woland/src/skill_run.rs | 564 | Skill-authored run validation and byte-bound persistence. AuthorityEffect: None. |
| omega_woland/src/specialization.rs | 444 | `SwarmSpecializationV1`: the contract every Woland swarm declares. |
| omega_woland/src/stage/canonical.rs | 380 | Canonical identities for the pure Arena domain. No authority is granted. |
| omega_woland/src/stage/ddc.rs | 187 | Arena DDC actions reuse the sovereign calculus alphabet directly. |
| omega_woland/src/stage/ddc_tape_evaluator.rs | 1200 | Discrete Difference Calculus (DDC) Tape Evaluator in compiled Rust. |
| omega_woland/src/stage/diagnostics.rs | 182 | Synthetic SBE reports are diagnostics, never certificates or authority. |
| omega_woland/src/stage/emission.rs | 444 | Ordered Intelligence Spine emission. Concrete sinks and the clock are injected. |
| omega_woland/src/stage/evaluation.rs | 276 | Frozen evaluator coordinates and exact weighted valuation, with no authority effect. |
| omega_woland/src/stage/file_adapters.rs | 420 | Concrete single-process history and lossless cemetery storage. |
| omega_woland/src/stage/genealogy.rs | 465 | Immutable cemetery, failure-count and lineage metadata. |
| omega_woland/src/stage/mod.rs | 138 | The stage that runs a Woland bout: the generic arena contracts formerly in `omega_woland`. AuthorityEffect: None. |
| omega_woland/src/stage/numpy_ziggurat.rs | 1002 | NumPy 2.5.3 double ziggurat constants; exact IEEE-754 bit encodings. |
| omega_woland/src/stage/oscillation.rs | 271 | Proposal-token similarity and per-scene circuit breaking; distances carry no authority. |
| omega_woland/src/stage/packets.rs | 393 | Immutable packets used by the deterministic scheduler. |
| omega_woland/src/stage/ports.rs | 279 | (no module doc line) |
| omega_woland/src/stage/receipt_replay.rs | 448 | Strict run receipt ingress and independent scheduler replay. |
| omega_woland/src/stage/run.rs | 466 | Bounded progress, stop conditions and causally ordered run state. |
| omega_woland/src/stage/run_swarm.rs | 607 | Generic circuit execution through injected ports; no invented evaluation or DDC evidence. |
| omega_woland/src/stage/scheduler.rs | 511 | Deterministic N=1 causal scheduler and replay, independent of provider or character lore. |
| omega_woland/src/stage/synthetic_diagnostic.rs | 163 | Concrete deterministic synthetic SBE adapter; no verification or authority. |
| omega_woland/src/stage/topology.rs | 429 | Immutable topology records. Deserialization checks content before binding identity. |
| omega_woland/src/supplied_time.rs | 304 | Caller-supplied time text (`now_utc`) at the Woland ingress. |
| omega_woland/src/teamwork/yardstick.rs | 1169 | The yardstick: how often an arm is right, and what each correct answer costs, exactly. |
| omega_woland/src/wire_json.rs | 175 | Pure source-compatible sorted, spaced ASCII JSON for durable wire records. |

## Verdict counts (35 files read)

Counted per file, taking the main verdict of the row: PORT-NOW 2 (rational.rs, cochain.rs; both in part); FILLS-GAP 4 (f2.rs; rewriting mod.rs, reduction.rs, peak.rs); REFERENCE 7 (stabilizer mod.rs, solver.rs, input.rs; rewriting permutation.rs, tests.rs, operation_tests.rs; coupled_relational_operad.rs for its linear algebra); SUSPECT 7 (homology_holonomy.rs, operad.rs, operand.rs, stabilizer/certificate.rs, derivation_dag_witnesses.rs, mssn_sn_stages.rs, genesis.rs); SKIP 15. Three of the REFERENCE or SKIP rows also carry a SUSPECT note on one part (permutation.rs test, coupled_relational_operad.rs receipt, continuum.rs literal flags).

## Top findings

PORT-NOW and FILLS-GAP

- omega_symbol_game_runtime/src/f2.rs is the Rust that DER-254 (fm/lean/Math/WitnessedDifference/F2WitnessTrichotomy.lean) was reconstructed from, in its PFP copy. It is self-contained, exact, and each of its three verdicts returns a witness that its tests replay. FILLS-GAP: take `F2Matrix` (rank, solve, kernel basis) and `GaugeBoard::classify`.
- omega_symbol_game_runtime/src/rational.rs `verify_l1_certificate` and `verify_lp_certificate` check a supplied primal/dual pair exactly. PORT-NOW in part for code/python/src/po/dual_certifier.py `verify_dual_witness_certificate` (DER-202, DER-216). It has no solver; the Python `solve_exact_l1_lp` has no counterpart here. The L1 check itself is in omega_functional (another slice), so port that with it.
- omega_symbol_game_runtime/src/cochain.rs builds C⁰→C¹→C² over Q from a graph with faces and does the Φ₁ = 0 / closed / not closed case split. PORT-NOW in part for po/dual_certifier.py `classify_diagnostic_trichotomy` (DER-54, DER-215). Leave behind its prompt-custody fields (source hash, protected answers, budget).
- omega_symbol_game_runtime/src/rewriting/{reduction,peak}.rs decide bounded reach and joinability of one pair for string rewriting, and enumerate critical pairs. FILLS-GAP for DER-186 (lean4/Computation/WordRewriting.lean, "decided bounded reach"). Its tests (tests.rs, operation_tests.rs) are good fixtures. Leave behind the SHA-256 "pin" layer.
- omega_symbol_game_runtime/src/stabilizer/solver.rs is a sound exact ground-energy enumerator for commuting Pauli penalty Hamiltonians (≤ 8 qubits). No node needs it yet. REFERENCE. It has no tests of its own.

Worst SUSPECT items

- omega_symbol_game/src/derivation_dag_witnesses.rs claims exact witnesses for all 177 nodes of the legacy derivation DAG. Most are literals checked against literals (lines 240–242, 374, 389, 413–418, 438, 918–926, 963–967, 1339, 1418, 1726–1755). Tranches 23–24 (lines 2422–2488, 2504–2697) run one formula that depends only on a node's position in a list and compare sums of a typed-in table with typed-in totals. No node of dag/derivation_dag.json should cite it.
- omega_symbol_game/src/genesis.rs: no observer regime can ever separate two data, because the datum is zero-sized and `render` ignores it (lines 238, 492–504). The documented "separation relative to admitted contexts" is not implemented. `is_strict` omits transitivity (lines 595–599).
- omega_symbol_game/src/coupled_relational_operad.rs: the receipt says PASS without checking that any computed defect is zero (lines 925–937). The linear algebra behind it is real; the PASS is not evidence for it. No tests.
- omega_symbol_game/src/mssn_sn_stages.rs: five of the seven S(n) stage checks are true by construction (lines 14–62), including a literal `cost_floor == 2`.
- omega_symbol_game_runtime/src/operad.rs line 757: a "refutation witness" is accepted if its text contains "!=".
- omega_symbol_game_runtime/src/homology_holonomy.rs lines 162–163: a table is inverted by transposing it, with no check that it is orthogonal.
- omega_symbol_game_runtime/src/stabilizer/certificate.rs line 496: the "certificate checker" reruns the solver and compares, so it cannot catch a solver error.
- Across the slice (text search, 231 files): the comment `Mutation Accounting: killed=6, survived=0` is identical everywhere, and the tests beside it in the files read do not test the file's subject. 24 files have a test that asserts `Ok(1).is_ok()`.
- 273 of 308 files (88% of lines) are unread. Nothing in this document should be taken as a judgement on them. By their own doc lines most are LLM host, provider, journal and wire plumbing, but omega_woland/src/stage/ddc_tape_evaluator.rs, teamwork/yardstick.rs, gauge_break.rs, obstruction_identification.rs, omega_symbol_game/src/invoke/{exact,majorana_math,native_homology,native_matrix,qddc}.rs, ddc.rs, projection.rs, functional.rs and epics/{dda,manifold,transport,retraction}.rs look mathematical and should be read first.
