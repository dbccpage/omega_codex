# Slice 11_probability_state_numbers

Sources (read-only, nothing built or run in them):
- anomalon/omega_engine/crates_rs at revision cdbd787a9f (crates omega_engines, omega_finite_probability, omega_number_theory, omega_ooutwire_primitives, omega_state): 184 files, 95,867 lines.
- theory_of_finite_quantum_mechanics/code/rust/src at revision e45ed2e13 (finite_probability/, number_theory/): 155 files, 42,975 lines.

Files in list: 339. Lines in list: 138,842.

**Files read in full: 100 of 339 (16,251 of 138,842 lines). 239 files (122,591 lines) were not read and have no verdict; they are listed under "Not read" with the reason.**

How the 100 were read: comment and code lines in order, blank lines dropped. For some files the display cut lines at 170 to 330 columns, so the tails of a few very long literal or format lines were not seen (test wire-line literals, and the one-line `examples/cech_f2_replay.rs`). The 26 `examples/pfp_*_replay.rs` stubs were read as one 13-line template and confirmed identical up to the module name by hashing.

Verdict counts over the 100 files read: PORT-NOW 15, FILLS-GAP 6, REFERENCE 16, SKIP 56 (46 of them example binaries), SUSPECT 7. One PORT-NOW file (covering_edge.rs) also has a SUSPECT injected block.

A note on PORT-NOW in this slice: omega_codex already has Rust ports of the Python modules named below (code/rust/src/wdp, wdp/chapters, po). So here PORT-NOW means "a second, independent Rust implementation of something in code/python/src", useful as a cross-check or as a source of test cases, not "missing code to copy".

## Method note

The slice is 138842 lines. Parallel sub-reviewers were not available (the session's agent limit was already reached), so one reviewer read files in priority order: theory-facing code first, plumbing last. Files not reached are listed under "Not read" at the end. Paths are relative to `crates_rs/` (anomalon) or prefixed `tfqm:` relative to `code/rust/src/`.

Shared finding for all `tfqm:finite_probability/pfp_*.rs` files: each says it is an exact replay of a Python producer `code/python/src/qm/pfp_*.py` in the TFQM repo (PFP batch 01, node `PG-*`). Those Python producers are not in omega_codex `code/python/src`, so none of them is PORT-NOW by the brief's definition. Each emits a tab-separated "wire line" of counts from exhaustive enumeration over tiny finite carriers. Tests compare wire lines to literal strings; the literals pin computed output (regression pins), and several tests add closed-form cross-checks, which are real checks.

## tfqm:finite_probability, pfp_* certificate modules

| Path | What it computes (one plain line) | Exact or float | Omega Codex match | Verdict | Notes |
|---|---|---|---|---|---|
| tfqm:finite_probability/pfp_exact.rs | BigRational matrix helpers: validate, transpose, add, multiply, tensor, trace, determinant by elimination, PSD by all principal minors (n ≤ 16) | Exact (BigRational) | code/rust/src/wdp/linalg.rs and python wdp/quantum_supplements/linalg_utils.py play the same role | REFERENCE | No tests in file. PSD test is 2^n minors: correct, exponential. Duplicates what the port already has. |
| tfqm:finite_probability/pfp_admission_floor.rs | Counts relations on Fin n (n ≤ 5) by irreflexive/nonempty, and maps q with lawful targets and identified related pairs (n ≤ 3) | Exact (u64) | DER-45, TFQ-0630, lean4/WitnessedDifference/PrimitiveAdmissionFloor.lean; code/rust/src/wdp_genesis_bridges/primitive_floor.rs already exists | REFERENCE | Tests: no cut on 0 or 1 points, 3 cuts on 2 points, an identifying map never has a lawful target (overlap = 0). Assertions check computed counts. The law is supplied data, as the doc says. |
| tfqm:finite_probability/pfp_chain_retraction.rs | Over Q: Betti numbers of a finite chain complex and of a subcomplex, rank of H_k(inclusion), and solvability (rank vs augmented rank) of the linear system for a chain retraction | Exact (BigRational) | TFQ-0607 (PO-034 cochain projection and retraction), TFQ-0696; python po/higher_cell.py is the nearest | FILLS-GAP (weak) | The rank formula for ker H_k(i) is in the doc and implemented. Tests pin six cases (edge, triangle, tetrahedron) as wire-line literals; the hollow-in-solid tetrahedron case shows "class killed, no retraction". Over Q only, and says so. Compare with po/higher_cell before calling it a gap. |
| tfqm:finite_probability/pfp_collapse_barrier.rs | For all profiles p: X→Y and tasks s: X→Z on tiny sets: fibre constancy, number of factorisations g, least tag alphabet that makes s factor | Exact (u64) | DER-138 (collapsed pairs stay collapsed), TFQ-0626 (fibre constancy); code/rust/src/wdp_genesis_bridges/proposal_admission.rs | REFERENCE | Tests: a factorisation exists iff fibre-constant (violations 0) on 8 cases; the count of g equals my^n·mz^my on a 4×3×3 grid (real cross-check). The `min_tag` condition `mz >= 1 \|\| distinct.len() == my*k` is an unexplained boundary rule for empty Z; a test pins it. |
| tfqm:finite_probability/pfp_demand_accounting.rs | Checks \|(W∖D)∪B\| = \|W\|−\|D\|+\|B\| over all subset triples (u ≤ 6), counts (d,b) decompositions of a count sequence, list-register census | Exact (u64/i64) | TFQ-0451 (no endogenous demand generator), DER-70 (aggregate admission counting), fm/lean/WitnessedDifference/AdmissionCount.lean; code/rust/src/wdp_genesis_bridges/admission_count.rs; python wdp/genesis_and_sn.py (`DemandAccount`, `demand_step`) | PORT-NOW (cross-check only) | The Python `demand_step` is the same s − d + b register step; a Rust port already exists at code/rust/src/wdp/genesis_and_sn.rs, so this file is useful as an independent exhaustive check, not as new code. Tests: class sizes 5^u, 7^u−5^u, 6^u−5^u (real closed forms); identity holds exactly when D⊆W and survivors∩B=∅. Line 98: the list-register "identity" compares `reg.len()` with an expression that simplifies to `surv.len()+births.len()`, so it is true by construction. |
| tfqm:finite_probability/pfp_free_monoid_noniso.rs | Word counts, homomorphisms with images of length ≤ 2 between free monoids on n and m letters, discrete-category equivalences, shortlex set bijection | Exact (u64/u128) | none in DAG titles; the Lean module `FreeMonoidNoniso` named in the doc is not in omega_codex lean4/ | SUSPECT (minor) | Line 46: `atoms` tests `!(1..w.len()).any(\|i\| !w[..i].is_empty() && !w[i..].is_empty())`. Both slices are always nonempty for 1 ≤ i < len, so this is `len == 1`. The test "atoms are the letters" checks a tautology. Injective/onto are judged on words of length ≤ 2 only. The rest is honest enumeration. |
| tfqm:finite_probability/pfp_history_report.rs | For every report r: H→V and question q: H→S: q factors through r iff q is constant on r-fibres; counts extensions off the image | Exact (u64) | DER-160 (record-relative determination), TFQ-0626; Lean `HistoryReport` named in the doc is not in omega_codex | REFERENCE | Tests: mismatch 0 on a 4×4×3 grid; factoring count equals the surjection-number formula (real cross-check); off-image extension is not unique. |
| tfqm:finite_probability/pfp_inert_diamond.rs | Enumerates all event traces up to length L (8 events) in a toy admission model where "supply" is the identity; 22 counters | Exact (u64) | OWE-05 (pre-Genesis diamond-to-root bridge), DER-136 (inertia of supply); Lean `InertDiamond` not in omega_codex | REFERENCE | `step` defines supply as a no-op, so "supply is invisible" (counters 3, 5, 16, 19 = 0) holds by definition. The file says it is a definition node showing only consistency and independence. Closed-form trace counts are checked. |
| tfqm:finite_probability/pfp_obligation_monoid.rs | Monoid laws for N^k counter vectors on a finite sample, partial associativity of bounded add, non-cancellation of saturating add, event-trace abelianisation, a generate/discharge ledger with refusals | Exact (u64, checked add) | DER-56 (five-obligation ledger algebra), fm/lean/WitnessedDifference/BridgeObligationReductions.lean | REFERENCE | Lines 260, 267 use f64 `powi` only as an input-size guard, not in a result. The doc says Genesis events are not shown to be monoid morphisms. Tests pin wire lines; the saturating non-cancellation counts 20 and 112 are computed. |
| tfqm:finite_probability/pfp_old_image_injective.rs | Census of lifts u: A→B with recoveries r: B→A+refusal satisfying r∘u = id; the law forces u injective | Exact (u64) | TFQ-0645 (refinement factorization kernel condition); code/rust/src/wdp_genesis_bridges/refinement_factorization.rs | REFERENCE | Tests: law count equals falling(b,a)·(a+1)^(b−a) (real cross-check); non-refusing recoveries exist (12, 72). |
| tfqm:finite_probability/pfp_phase_blind_fiber.rs | Gaussian integers of a given norm, and the set of unnormalised Hadamard readouts (\|a+b\|², \|a−b\|²) over two norm fibres | Exact (i64) | DER-263 (phase-blind descent over Z[i]), fm/lean/Math/WitnessedDifference/ShadowPhaseBlindDescent.lean | FILLS-GAP | Line 9: `isqrt` seeds from an f64 sqrt and then corrects with integer loops, so the result is exact. Tests: fibre sizes are r₂(n) for 8 values; nonzero realizable sectors never give a single readout for weights ≤ 29. Small, self-contained numeric companion to the Lean file. |
| tfqm:finite_probability/pfp_pregen_constructive.rs | First-match reconstruction of an answer from a listing of histories vs fibre constancy on the listing, over all listings, reports and answers | Exact (u64) | DER-160; Lean `PregenConstructive` not in omega_codex | REFERENCE | Tests: listed fibre constancy equals reconstruction correctness on a 4×4×3×3 grid; complete listings agree with the global criterion; totals match closed forms. |
| tfqm:finite_probability/pfp_primdiff_axioms.rs | Truth tables of transcribed axioms A1, A3, A4, A5, A7, A10 over all relations on 1–3 points; an admission kernel; closure counts; Φ1 = least l1 residual of a 1-cochain by spanning-tree enumeration | Exact (i64/u64) | DER-01, DER-103 (readings of primitive difference), DER-215 (Φ1 is the minimum l1 residual), fm/lean/PrimitiveDifference.lean | SUSPECT (partly literal) | Line 172: A10 is a free boolean looped over `[true, false]`, never computed, yet its status string is "state_predicate". Line 283: `diag_in_model` counts irreflexive relations that contain a diagonal pair, so it is 0 by construction. Line 339: "token_irrelevant" is true because `kernel_admit` never reads the token. A3 holds for every relation (the file says so). The header admits the predicates are a transcription, not a derivation. The preorder counts 1, 4, 29 and `phi1` are real computations; `phi1` is the useful part for DER-215. |
| tfqm:finite_probability/pfp_root_diff_structure.rs | Counts maps out of a disjoint union a+b and retractions onto each summand | Exact (u64) | DER-183 (two-slot carrier), DER-01 | SUSPECT (tautological flags) | Lines 43–46: `inl_injective`, `inr_injective`, `disjoint`, `covering` are computed from the ranges 0..a and a..a+b, so they are always 1. Line 96: the last `posit` flag is `(size>0) == (a>0 \|\| b>0)` with size = a+b, always 1. Only c^(a+b) = c^a·c^b and the retraction counts are computed. The doc says it derives nothing. |
| tfqm:finite_probability/pfp_realification_j.rs | Realification R(A) = [[P, −Q],[Q, P]] of Gaussian-rational matrices: multiplicativity, J-intertwining, star to transpose, trace doubling, image test (commutes with J), Hermitian PSD by exact elimination, integer 2×2 square roots of −I | Exact (i128 rationals, unchecked overflow) | python wdp/genesis_and_sn.py `realify_2x2` (already ported in code/rust/src/wdp/genesis_and_sn.rs); TFQ-1027 (realification adapter) | PORT-NOW (cross-check only) | Generalises the Python 2×2 case to m×n. Tests: `census` of √−I checked against a 4-nested brute force for bounds 1–8 (real cross-check); only ±J commute with J; PSD of A equals PSD of R(A) on five cases. `Rat` arithmetic multiplies i128 without overflow checks; fine for the test sizes, not for general input. |
| tfqm:finite_probability/pfp_refine_separates.rs | Conflict graphs: components, proper one-bit tags (2-colourings), chromatic number, least number of tag bits, odd girth; all labelled graphs on ≤ 6 vertices; injective tag counts; refinement by a supplied tag | Exact (u64) | DER-35, DER-39 (refinement stabilisation), TFQ-0391 | SUSPECT (one tautology) | Lines 255–266: in `refine_line`, `equal` is defined as `q[a]==q[b] && g[a]==g[b]`, and `refined_a == refined_b` is the same condition, so `failures` is 0 by construction. The graph part is real: labelled bipartite counts 1, 2, 7, 41, 376 are computed and correct. Doc says existence tables only. |
| tfqm:finite_probability/pfp_residual_sector_weights.rs | On an n-cycle: holonomy S = Σc, Φ1 = \|S\|, number of l1 minimisers as a binomial, sector-weight vectors as weak compositions, weighted and two-cycle variants | Exact (i64/u128) | DER-215 (Φ1 is minimum l1 residual), fm/lean/Math/WitnessedDifference/CycleL1Minimum.lean | SUSPECT (formula, not a minimisation) | Lines 81, 137, 163: the minimiser count is the closed form C(m+n−1, n−1); nothing is minimised and Φ1 is set to \|S\|. Line 223: the test "minimizer count is the composition count" compares that binomial with the same binomial. The header does state the closed forms it uses. To check the claim one would run `phi1` from pfp_wdp_degree1_window.rs on the same cycles; this file does not. |
| tfqm:finite_probability/pfp_six_operations.rs | Traces of six operations (mention, supply, designate, admit, retain, operate) on a 6-field state; which operations write which field; shortest trace separating a conflated reading | Exact (u8 masks, u64) | DER-136, OWE-03 | REFERENCE | A definitional model, as the doc says: "only admit writes admitted" holds because `step` is written that way. Trace counts (22621 = (12^5−1)/11) pin enumeration size. Useful as a fixture, not as evidence. |
| tfqm:finite_probability/pfp_sn_carrier.rs | S(n) base presentations, section lift, retraction with refusal, on an explicit universe; compares a declared cardinality table with alphabet counts | Exact (u64) | python wdp/genesis_and_sn.py `verify_sn_postnikov_refusal`; code/rust/src/wdp/genesis_and_sn.rs | PORT-NOW (cross-check only) | Line 34: `TABLE = [0,1,2,2,4,5,6]` is a declared literal; the test shows it equals 1+g+3g² for no g (except n = 1 at g = 0), so the file documents a mismatch rather than a count. Retraction∘lift = id is checked for g ≤ 5, 7 stages. |
| tfqm:finite_probability/pfp_sn_off_image.rs | Same S(n) model: the retraction refuses exactly off the section image; a lax variant; toy sections x ↦ c·x | Exact (u64) | same as pfp_sn_carrier.rs | PORT-NOW (cross-check only) | Duplicates ~130 lines of pfp_sn_carrier.rs. Line 157: `lax_viol` counts `lax_retr(..).is_none()`, and `lax_retr` always returns `Some`, so it is 0 by construction. The iff "refused ⇔ off image" is checked over the whole universe for g ≤ 3 (real check). |
| tfqm:finite_probability/pfp_u1_selector_segment.rs | Order (up to 12) of rational points on the unit circle via Gaussian-integer powers; p-adic valuations of 2·Re(z^k); census of Cayley points; circle group over F_p | Exact (i128, checked mul) | OWE-16 (fixed real embedding), DER-72 (complex-field selection) | SUSPECT (already in ERRATA) | Cross-reference: ERRATA "Weaker than stated", `pfp_u1_selector_segment.rs`. Line 80: `order_of` returns 0 when no order ≤ 12 is found (line 9 `ORDER_BOUND = 12`); the test name says "has infinite order". The valuation rows (−k·v_p) are the actual evidence of non-torsion, for k ≤ 6 only. `isqrt` is float-seeded then integer-corrected. |
| tfqm:finite_probability/pfp_wdp_bridge_obligations.rs | Status vectors in {open, control-only, discharged}^5: counts, prefix order, single-step upgrades | Exact (u8) | DER-56, OWE-05..OWE-10 | SKIP (bookkeeping) | A status ledger, not mathematics. `NODE_READING = 11111` is a declared literal. The doc says nothing here discharges any obligation. |
| tfqm:finite_probability/pfp_wdp_protected_questions.rs | Points fixed by every permutation fixing a declared subset pointwise; inclusion-minimal selecting subsets | Exact (u32 masks) | OWE-39 (stake uniformity), TFQ-0644 (loosely) | REFERENCE | Real enumeration over all n! permutations, n ≤ 8. Tests: no invariant point for the empty declaration (n ≥ 2); frontier is the singletons. |
| tfqm:finite_probability/pfp_wdp_degree1_window.rs | Degree-1 window (d0, d1, weights, cochain h): ranks, dim H¹, Φ1 = min weighted-l1 residual by vertex enumeration with a primal potential and a dual vector, Γ2 = ‖d1 h‖₁, three-class diagnostic | Exact (BigRational) | python wdp/obstruction.py (`exact_quotient_l1`, `classify_signature`, `compute_obstruction_signature`), wdp/cochains.py, standalone_calculi/dual_witness_lps.py; DER-54, DER-215 | PORT-NOW (independent cross-check) | The best file in this group. Primal and dual optima are computed separately and asserted equal (strong duality as a run-time check). Test compares Φ1 = 3 on K4 with a 9³ lattice search (real). code/rust/src/wdp/obstruction.rs already ports the Python; this is a second implementation by a different method. Exponential in edges; fine for windows ≤ ~10 edges. |
| tfqm:finite_probability/pfp_wdp_growth_no_repair.rs | Compares Φ1, Γ2 and class before and after restrict / attach / edit of a window | Exact (BigRational) | TFQ-0671 (complex growth, residual invariance), python wdp/standalone_calculi/complex_growth.py, fm/lean/Math/WitnessedDifference/ComplexGrowth.lean | PORT-NOW (cross-check only) | First ~300 lines are a verbatim copy of the solver in pfp_wdp_degree1_window.rs. Tests: restriction never raises Φ1 over all 63 edge subsets of K4 for three cochains (real); attaching a 2-cell keeps Φ1 and raises Γ2; reweighting can raise Φ1. |
| tfqm:finite_probability/pfp_wdp_quotient_sequence.rs | Same window: dimension count of 0→H¹→Q¹→im d1→0, J-to-l1 operator norm of d1 (max column sum over weight), bound Γ2 ≤ ‖d1‖·Φ1 | Exact (BigRational) | python wdp/cochains.py `d1_operator_norm_1to1`; DER-54 | PORT-NOW (cross-check only) | Third copy of the same solver. The column-9 flag `m − r0 == dim_h1 + r1` is true by construction because dim_h1 is defined as m − r1 − r0. The norm bound and the weight-0 seminorm control are real checks. |
| tfqm:finite_probability/pfp_wdp_diagnostic_routing.rs | Tables of transcribed enum maps: 21 terminal statuses to route, residual class and authority tag; which map determines which; a `fiber_status` decision over 640 inputs | Exact (enums, i64 counts) | DER-54 (three-class diagnostic), TFQ-0633 (loosely); python wdp/standalone_calculi/finite_routing.py | REFERENCE | The maps are transcribed from other legacy crates (`omega_types`, `omega_policy`), as the header says, so the tables describe that code, not mathematics. The "policies" summary (343 maps from 3 classes to 7 routes, 210 injective, 0 surjective) is plain counting; its first two and last fields are the literals 3, 7 and 3·7. Useful finding it records: the source defines no total map from diagnostic class to routing terminal (ExactClass has no declared route). |

## tfqm:finite_probability, Bell / Born / Cabello / interface modules

Context for matches: omega_codex already has Rust for the chapters these touch (code/rust/src/wdp/chapters/ch18_quantum_audit.rs, ch19_unpaid_interfaces.rs). Python ch18 has `kochen_specker_18_vectors_uncolorable`, `verify_classical_instrument`, `verify_stochastic_and_permutation_inverse`; ch19 has `pr_box_missing_global_section`, `pythagorean_phase_no_square_root`.

| Path | What it computes (one plain line) | Exact or float | Omega Codex match | Verdict | Notes |
|---|---|---|---|---|---|
| tfqm:finite_probability/mod.rs, lib.rs | Module lists; `verify_distribution_sum` on `Ratio<i64>` | Exact | none | SKIP (glue) | mod.rs and lib.rs both declare the same tree; lib.rs is the superset. The three `operational_*` modules are compiled only under `cfg(test)`. One trivial test (1/3 + 2/3 = 1). |
| tfqm:finite_probability/build.rs | Calls a governance contract macro | n/a | none | SKIP (build glue) | 6 lines. |
| tfqm:finite_probability/error.rs | Error enum for the classical-shadow modules | n/a | none | SKIP (plumbing) | Depends on `linear_algebra` and `tfqm_number_theory::rational`. |
| tfqm:finite_probability/c500_ledger.rs | Counts target and clause status records | Exact (usize) | none | SKIP (bookkeeping) | The doc says it counts records, not proofs. |
| tfqm:finite_probability/bell_joint_extension.rs | For a joint law on 16 deterministic assignments: correlators, CHSH value, mass on ±2 vertices, slacks 2±S; an independent certificate verifier | Exact (BigRational) | python wdp/chapters/ch19_unpaid_interfaces.py (`pr_box_missing_global_section`), fm/lean/Math/WitnessedDifference/ChshRepairFloor.lean | PORT-NOW (cross-check) | Tests check S = 2(p₊ − p₋) and slack = 4·mass on all 16 vertices and all pair mixtures (real identities, not literals); forged certificate fields are each rejected; a signed quasi-law reaching S = 4 is refused. This is the "joint law implies \|S\| ≤ 2" direction, shown as an identity. |
| tfqm:finite_probability/bell_separator_extension.rs | From compatible pair tables: separator interval, split into two triples, conditional glue to a joint law, re-projection check; else names a violated CHSH facet | Exact (BigRational) | same as above; ch19 PR-box | PORT-NOW (cross-check) | Cross-reference ERRATA "Legacy Fine-converse code": only the disjoint-interval branch is tied to a violated facet (`InconsistentReduction` otherwise); the converse is a run-time construction, not a theorem. The file header says the same. The constructive branch does verify its output by projection. All 8 PR-box facets are tested. |
| tfqm:finite_probability/rational_bell.rs | Born pair tables Tr(ρ·Aᵢ⊗Bⱼ) for rational two-qubit data, CHSH value, separator interval | Exact (BigRational) | python wdp/quantum_supplements/entanglement_witness.py; ChshRepairFloor.lean | FILLS-GAP | Gives an exact rational Bell violation: Φ⁺ with settings Z, X and (3/5, 4/5) rotations has S = 14/5 > 2, all 16 supports positive, no joint law (separator lower > upper). No √2 needed. Test values are computed. |
| tfqm:finite_probability/born_gap.rs | Two-label weak contract; quadratic vs quartic readout sums over two orthogonal frames | Exact (BigRational) | python wdp/quantum_supplements/born_rule_bounds.py (`verify_readout_nonselection`) | PORT-NOW (cross-check) | `weak_contract` returns two literal `Q::one()` fields (output positions 4, 5). `frame` shows quadratic sums are 1 in both frames while quartic sums differ by 288/625 on the 3-4-5 rotated frame: a real computed counterexample to a quartic rival rule. The doc says uniqueness stays imported. |
| tfqm:finite_probability/born_ray.rs | Normalises weight vectors; same ray iff no nonzero 2×2 minor; Born weights of amplitude pairs | Exact (BigRational) | python wdp/chapters/ch08_multiplicity_weight.py (`normalize_finite_weights`) | REFERENCE | Test runs all pairs on a 4³ grid and checks the scale or the minor against the inputs (real). |
| tfqm:finite_probability/entropy_exact.rs | Rational lower and upper bounds for −Σ p ln p from the atanh series with a geometric tail bound; purity and power sums | Exact (BigRational enclosures) | Information rung; no direct DAG title match found | REFERENCE | The enclosure is correct: for 0 < p < 1 the remainder of 2·atanh((p−1)/(p+1)) is negative and bounded by the stated tail. Test: ln 2 lies in (2/3, 1). "Baker" (irrationality needed to compare two entropies exactly) is kept as a named hypothesis. |
| tfqm:finite_probability/carrier_contract.rs | Lifts cyclotomic numbers Q(ζ_n) → Q(ζ_mid) → Q(ζ_target) and checks lift commutes with +, ×, conjugation, norm | Exact | none in omega_codex code (no cyclotomic code there) | REFERENCE | Depends on tfqm number_theory cyclotomic_field. The doc says label lcm is not a field-minimality proof. |
| tfqm:finite_probability/declared_interface.rs | Checks a supplied 2×2 real-rational state, effect, Kraus family and orthogonal step; returns traces | Exact | python wdp/quantum_supplements/state_effect.py | REFERENCE | Validation only; "not a reconstruction" in the doc. |
| tfqm:finite_probability/cabello_obstruction.rs | gcd of column sums of a frame incidence vs number of frames (parity obstruction); normalised indefinite matrix with frame sums 1 and a negative direction | Exact (i64, BigRational) | python ch18 `kochen_specker_18_vectors_uncolorable`; fm/lean/Math/WitnessedDifference/CabelloParity.lean | PORT-NOW (cross-check) | Cross-reference ERRATA "cabello_obstruction.rs gcd test": line 36 `remainder = rhs % divisor`; a nonzero remainder refutes a 0/1 valuation, a zero remainder proves nothing. The tests only pin the parity helper on toy incidences; `certify` (the 18-ray case) has no in-file test. |
| tfqm:finite_probability/cabello_certificates.rs | Vertices of the frame-function polytope of a 4-dimensional ray system; for each, the symmetric matrix, a negative integer direction found by lattice search, and a spectral class at −1/2 or above −1/4 | Exact | CabelloParity.lean, ContextualFractionCertificates.lean | FILLS-GAP (with frame_polytope.rs) | Tests in this file are small refusals only; the 18-ray census is exercised through the example binary, not asserted here. So the counts are not pinned in this file. |
| tfqm:finite_probability/frame_polytope.rs | Frame functions on integer rays: incidence rank, projector-span rank, unique symmetric ρ from a frame function, vertex enumeration for degree-two systems by leaf peeling and odd-cycle solving, eigenvalue margins by exact inertia | Exact (BigRational) | CabelloParity.lean; ch18 Kochen–Specker check | FILLS-GAP | No tests in the file. The doc header states what is computed and what is refused. Every basic solution is replayed against A before use. Needs the legacy `linear_algebra` exact-field crate and `tfqm_combinatorics` (other slices). Says it is a port of an external file with a pinned SHA-256. |
| tfqm:finite_probability/cech_f2.rs | Over F2: frame incidence rank, a δ0 map on overlaps, discrepancy pairing, a global section by elimination | Exact (F2) | python po/simplicial.py, fm/lean/Math/Algebra/LocalGlobalObstruction.lean | SUSPECT (already in ERRATA) | Cross-reference ERRATA "PFP Čech F2 decision". Line 235: `h1_dimension: n - rd` is n minus rank δ0, a cokernel dimension on a degree-two cover, not H¹. The obstruction pairing (XOR of discrepancies) and the rank comparison 8 vs 9 on the Mermin square are computed. |
| tfqm:finite_probability/complex_selection.rs | dim Herm_n(D) = n + d·n(n−1)/2 for D = R, C, H; rank of product spans of local Hermitian bases in the joint space; a real two-rebit state pair that local products cannot tell apart | Exact (BigRational, quaternion arithmetic) | DER-72 (complex-field dimension selection) | FILLS-GAP | Tests: dim(nm) = dim(n)·dim(m) for all n, m ≤ 6 iff d = 2 (or a factor is 1); defect identity 4·defect = d(2−d)·nm(n−1)(m−1) for d ≤ 7; span ranks 9/10 (real), 16/16 (complex), 28 of 36 after projection (quaternion). All computed. Header: classification and tomography are supplied premises. |
| tfqm:finite_probability/phase_scope.rs | A dispatch of small rational formulas by name (tensor, u1, interference, fibre, weights), plus byte counts of "sorry"/"axiom" in a file | Exact, plus file IO | none | SKIP (glue), one literal | Line 49: the "continuum" case returns the literal 5 as its last field (the discriminant of x²−x−1, not computed). The "corpus"/"custody" cases read a file from disk. Tests pin outputs on single inputs. |
| tfqm:finite_probability/operational_tomography.rs | Test-only: ranks and descent identities for matrices read from a `candidate.json` under the TFQM `dag/results` tree | Exact | none | SKIP (tests tied to an external fixture) | Not portable without the JSON file. The two fixture-free tests (alternative calibrations, invariant line) are real small checks. |
| tfqm:finite_probability/examples/pfp_*_replay.rs (26 files: admission_floor, chain_retraction, collapse_barrier, demand_accounting, free_monoid_noniso, history_report, inert_diamond, obligation_monoid, old_image_injective, phase_blind_fiber, pregen_constructive, primdiff_axioms, realification_j, refine_separates, residual_sector_weights, root_diff_structure, six_operations, sn_carrier, sn_off_image, u1_selector_segment, wdp_bridge_obligations, wdp_degree1_window, wdp_diagnostic_routing, wdp_growth_no_repair, wdp_protected_questions, wdp_quotient_sequence) | Reads lines from stdin, calls `<module>::replay`, prints | n/a | none | SKIP (CLI glue) | Confirmed identical after replacing the module name (one hash for all 26). |
| tfqm:finite_probability/examples/{born_boundary_exact, boundaries_exact, dynamics_exact, genesis_impl_exact, l1_import_exact, resources_exact, structure_exact, phase_scope, cech_f2, entropy_exact, bell_operad, bell_separator, born_gap, born_ray, c500_ledger, cabello_obstruction, cabello, carrier_contract, declared_interface, rational_bell}_replay.rs | stdin TSV to stdout TSV wrappers around the library calls | n/a | none | SKIP (CLI glue) | Several append fixed status strings that are not computed: born_gap `uniqueness_status NOT_DISCHARGED`, c500_ledger, carrier_contract `declaration_boundary false DECLARED false false`, declared_interface, entropy_exact `EXPLICIT_UNPAID_HYPOTHESIS`. cech_f2_replay emits literal "0" and one "1" per overlap. These are labels, honest in wording, but they are constants. |
| tfqm:finite_probability/operational_filters.rs | Test-only: checks reset-filter matrices from a `candidate.json` fixture (orthogonal Gram witnesses, descent, hidden-kernel exposure) and rejects malformed envelopes | Exact | none | SKIP (tests tied to an external fixture) | Reads `dag/results/FQ-GAP-TENSOR-UNIQUENESS/.../candidate.json` in the TFQM repo. Half the tests are JSON schema refusals. Declares its five premises as constants and asserts the file repeats them. |
| tfqm:finite_probability/operational_independence.rs | Test-only: orbit partitions of a flip symmetry on 4^n points, equivariant channels, no-signalling and tensor interchange, from a JSON fixture | Exact | none | SKIP (tests tied to an external fixture) | Orbit count 2^(2n−1) is recomputed and compared (real). Same fixture dependence. |
| tfqm:finite_probability/structure_exact.rs | A dispatch of ten small exact evaluations: l_p readout vs third-order interference, quartic selection rival, Sorkin I₃ of αt²+βt⁴, pinching, a K₂,₃ transport primal/dual pair, a Tsirelson sum-of-squares identity in Q(√2), 2×2 Gaussian matrix identities | Exact (BigRational pairs for Q(√d)) | python wdp/chapters/ch19_unpaid_interfaces.py (`sorkin_3path_alternating_sum`), ch09_probability_fences.py (l_p norms); OWE-16 for the √2 arithmetic | PORT-NOW (cross-check, Sorkin and l_p parts) | Tests compare computed against computed (I₃ = 12β·abc(a+b+c) gives 36 = 36; the SOS identity is checked as 32 equal coefficients; K₂,₃ primal = dual = 6 and 9/2). `eval_power` returns a literal 1/2 in position 1. The Tsirelson piece is an exact certificate that 2√2·I ∓ C is a sum of squares for the fixed Z, X settings only. |
| tfqm:number_theory/rational.rs | `Rational = BigRational` helpers: constructors, exact integer and rational square roots, squarefree part by trial division with an explicit refusal when undecided | Exact (BigInt) | code/rust/src/lib.rs (i128 rationals; the port adds BigRational); python ch19 `_has_rational_square_root` | PORT-NOW | The right-sized helper layer for the BigRational addition. `squarefree_part` is correct: after removing all primes ≤ L, a cofactor below L³ that is not a square is prime or a product of two distinct primes, so squarefree; larger cofactors are refused, not guessed. Tests check n = f·s² and squarefreeness of f for all \|n\| ≤ 3000 against a naive test (real). `rq` panics on a zero denominator; `checked_ratio` is the safe form. |
| tfqm:number_theory/scalar.rs | Generic exact-field helpers (power with an exponent budget, inverse, divide, integer-polynomial evaluation) and a macro wiring Gaussian, Eisenstein and cyclotomic types into the `linear_algebra` Semiring/Ring/Field traits | Exact | none in omega_codex (no trait tower there) | REFERENCE | Field axioms are tested on small samples for Q(i), Q(ζ₃), Q(ζ₅), Q(ζ₈), Q(ζ₁₂), Q(ζ₂₄); inverses in Q(ζ₂₈), Q(ζ₁₂₀). Only useful if the legacy `linear_algebra` trait tower is also taken. |
| tfqm:finite_probability/classical_instrument.rs | Finite classical instruments (families of nonnegative matrices with column sums 1): apply, condition, compose, adaptive compose, coarse-grain; conditional boxes: no-signalling witness, CHSH value, support-compatible deterministic assignments, local-model verification | Exact (BigRational) | python wdp/chapters/ch18_quantum_audit.py (`verify_classical_instrument`), ch19 (`pr_box_missing_global_section`), standalone_calculi/instrument_repeatability.py | PORT-NOW (cross-check) | `compose` re-checks forget(L∘K) = forget(L)·forget(K) at run time. Tests: composed masses on a 2×2 fixture are literals that follow from the fixture (regression pins); adaptive control breaks the non-adaptive forget formula (real counterexample); PR box is no-signalling, CHSH = 4, and has no support-compatible deterministic pair (computed over 16 pairs). `verify_local_model` only verifies a supplied table; nothing searches for one, so "no local table" for the PR box rests on the empty support set, which is sufficient. |
| omega_ooutwire_primitives/src/alpha_projection_obstruction/covering_edge.rs | Covering-edge coboundary Δ(s)_e = r·s(b) − s(a), tally I(s) = Σ‖Δ‖₁, bound I ≤ 2\|E\|‖s‖_∞, descent test | Exact (i128 rational from the sibling rational.rs) | python po/covering_edge.py; code/rust/src/po/covering_edge.rs (already ported) | PORT-NOW (cross-check) plus SUSPECT boilerplate | The header says it replicates `covering_edge.py`; fixture gives defect 2, tally 2, bound 6, as in the Python. The doc is careful: a represented defect, "never an H¹ class". SUSPECT part: lines from "Origin: ... l4-production-boundary" to the end add an unrelated `BoundaryRecordc69beebe` struct (admitted_items ≤ capacity_bound) with its own test and a comment "Mutation Accounting: killed=6, survived=0". That count is a literal in a comment; nothing in the file runs mutations. A `CheckedInvariantExt_c69beebe` trait wrapping `unreachable!` is also injected at the top. Do not port either. |

## Same-name copies in the two repos (machine comparison only)

The TFQM `number_theory/` and `finite_probability/` files share names with files in anomalon `omega_number_theory/src` and `omega_finite_probability/src`. I compared each pair with comments and blank lines stripped (`diff --strip-trailing-cr`). This is a mechanical comparison, not a reading of the anomalon copies.

- Code identical (differences in comments only): number_theory circle_haar, cyclotomic_field, four_squares, gaussian_norm, gf2, power_series, rational, rational_circle, scalar, sums_of_squares.
- Fewer than 12 differing code lines: number_theory algebraic_real, certified_angles, polynomial, quadratic, integer_factorization, polynomial_map, rational_turns, residue; finite_probability joint_table, local_deterministic, log_form, majorization, markov_chain.
- The anomalon copy carries an appended `BoundaryRecord<hash>` block of the kind described above (found by pattern count; about 89 extra code lines each): number_theory binary_field, character_sums, cyclotomic, cyclotomic28/44/52/120, finite_field, gaussian_regular, power_basis, radical_sum, test_support; finite_probability error, finite_set, paired_tests, simplex, stochastic_map, test_support. The TFQM copies have none.
- Other larger differences, cause not examined: number_theory lib, cyclotomic_integer, cyclotomic_ordered, dyadic_presentation, polynomial_factorization, real_embedding; finite_probability classical_instrument, finite_valuation, lib, marginal_compatibility, signed_representation.
- The TFQM number_theory copies have their doc comments stripped; the anomalon copies keep them.

Practical reading: where both exist, take the TFQM copy. It is the shorter one and does not carry the injected blocks.

## Crate-wide observations from a pattern scan (not a reading)

A script counted four things in every listed file: lines mentioning `f64`/`f32`, `#[test]` attributes, the injected `BoundaryRecord<8 hex>` block, and the string "Mutation Accounting". Counts only; they say nothing about correctness.

| Crate | Files | Files with injected `BoundaryRecord` block | Files with a "Mutation Accounting" comment | Files with float lines (total lines) | `#[test]` count |
|---|---|---|---|---|---|
| omega_engines | 39 | 21 | 39 | 28 (530) | 177 |
| omega_finite_probability | 16 | 6 | 16 | 0 | 140 |
| omega_number_theory | 37 | 12 | 37 | 1 (7, real_embedding.rs) | 266 |
| omega_ooutwire_primitives | 69 | 58 | 69 | 5 (119) | 260 |
| omega_state | 23 | 0 | 23 | 0 | 28 |
| tfqm finite_probability + number_theory | 155 | 0 | 0 | 5 (12): three pfp files read above (input-size guard, float-seeded integer sqrt), genesis_impl_exact.rs 1, real_embedding.rs 7 | 725 |

What this supports, and what it does not:

- Every one of the 184 anomalon files in this slice has a "Mutation Accounting" comment. In the one file read (covering_edge.rs) it is a literal "killed=6, survived=0" beside a test of the injected block. Treat these counts as unverified text until someone reads them against a real mutation run.
- 97 anomalon files carry the injected `BoundaryRecord` block. In the file read it is unrelated to the module's subject. Where the first doc line of a file is "Bounded admission record for module-level L4 production boundary verification" (omega_engines examples/replays/cases.rs, quantum/complex_quantum_density_engine.rs, quantum/quantum_density_engine.rs), the injected block's doc is the first doc comment in the file.
- omega_engines/src/quantum is float code by this count (density matrices, fidelity, entropy diagnostics on `f64`). Under the brief's rule that would be SUSPECT wherever exactness is claimed, but I did not read the files, so I give no verdict.
- number_theory/real_embedding.rs (both copies) has 7 float lines. The ones sampled by the scan (lines 423–426, 693–697 of the TFQM copy) compare exact values with 2·cos(2πk/n) in what look like tests. Whoever reads the file should confirm no float reaches a returned sign or order.
- omega_state has no float lines and few tests for its size (28 tests in about 22,000 lines). Its first doc lines describe sprint, receipt and migration governance ("S07-006 frozen plan for the CODA paper-corpus relocation", "Canonical sprint governance"). That reads like process plumbing, which the brief would mark SKIP, but this is a guess from headers.
- omega_ooutwire_primitives top-level files describe the admission engine's sorts and primitives (token, mark, regime, event, history, judgment, context, renaming, candidate, certificate, terminal, boundary). These are the closest legacy Rust to the Distinction and Succession rungs and to fm/lean/Studies/AdmissionReplay.lean, Regime4Renaming.lean, RetentionAndRefusal.lean. They deserve a real reading; I did not get to them.
- omega_ooutwire_primitives/src/alpha_projection_obstruction says it is "PO-000 replicated in Rust". omega_codex code/python/src/po and code/rust/src/po already cover PO. Of its 17 files only covering_edge.rs was read. `numeric.rs`, `quantum_lattice.rs` and `derivative_bound.rs` are the float files (29, 61 and 22 float lines); their headers call them a "numerical rail".

## Not read

239 of 339 files were not read. Reason for all of them: the slice is about 139,000 lines, the session could not start sub-reviewers, and one reviewer's context does not hold it. I chose the TFQM certificate modules first because they are small, self-contained, and closest to the Python being ported.

No verdict is given for any file below. The columns are the pattern counts from the scan above and the file's first doc-comment line, copied so the next reviewer can pick an order. A blank doc cell means the file has no `///` or `//!` line.

| Path | Lines | Float lines | `#[test]` | Injected block | First doc line (verbatim, truncated) |
|---|---|---|---|---|---|
| omega_engines/src/cycle_aware.rs | 477 | 7 | 9 | yes | A generator that proposes candidates targeting cycle obstructions |
| omega_engines/src/engine_invariants.rs | 264 | 5 | 1 | no | Catches silent drops and out-of-band pruning. |
| omega_engines/src/engine_stream.rs | 108 | 0 | 2 | no | # Quadrillion-Scale Streaming Engine |
| omega_engines/src/everett.rs | 150 | 1 | 2 | no | Positive reduced world weights whose sum is exactly 1. |
| omega_engines/src/examples/benchmarks.rs | 355 | 0 | 1 | no |  |
| omega_engines/src/examples/replays/cases.rs | 722 | 0 | 1 | yes | Bounded admission record for module-level L4 production boundary verification. |
| omega_engines/src/examples/replays.rs | 191 | 0 | 1 | no |  |
| omega_engines/src/lib.rs | 103 | 0 | 2 | no |  |
| omega_engines/src/licensed_commit.rs | 332 | 0 | 5 | yes | Commit a detached, licensed report state. No solving, evaluation or minting. |
| omega_engines/src/multipath_iterator.rs | 4513 | 0 | 1 | no | Finite, typed, obstruction-directed iteration for Paper 070. |
| omega_engines/src/obstruction_branch_search.rs | 532 | 13 | 5 | yes | Obstruction-native branch search over candidate residual transitions. |
| omega_engines/src/obstruction_metrics.rs | 361 | 19 | 6 | yes | Obstruction metrics types shared across the omega engine. |
| omega_engines/src/obstruction_runtime.rs | 749 | 8 | 9 | no | Obstruction-guided runtime contracts. |
| omega_engines/src/operator_algebra_engine.rs | 808 | 38 | 6 | no | Left multiplication representation on the matrix-unit spanning set. |
| omega_engines/src/quantum/complex_quantum_density_engine.rs | 443 | 19 | 1 | yes | Bounded admission record for module-level L4 production boundary verification. |
| omega_engines/src/quantum/cycle_space_projector.rs | 269 | 8 | 4 | yes | Orthonormal basis of harmonic 1-cochains, `ker(Bᵀ) ⊆ R^(E)`. |
| omega_engines/src/quantum/dda_orbit_state_solver.rs | 679 | 46 | 1 | yes | Discrete Deformation Calculus (DDC) Orbit State & Equational Reasoning Solver. |
| omega_engines/src/quantum/density.rs | 262 | 11 | 1 | yes | Density matrix observables and quantum fidelity metrics. |
| omega_engines/src/quantum/density_config.rs | 134 | 0 | 2 | no | Quantum-engine compatibility surface for density matrix configuration. |
| omega_engines/src/quantum/density_diagnostics.rs | 239 | 22 | 9 | no | A governance-compliant wrapper containing density matrix diagnostics. |
| omega_engines/src/quantum/density_error.rs | 82 | 0 | 2 | no | Quantum-engine compatibility surface for density matrix errors. |
| omega_engines/src/quantum/density_from_h1.rs | 763 | 31 | 19 | yes | Pure bridge from L1 Hodge residuals to density matrices. |
| omega_engines/src/quantum/density_matrix.rs | 101 | 2 | 2 | no | Exact purity of a two-level diagonal state with masses n/d and (d-n)/d: |
| omega_engines/src/quantum/entropy.rs | 134 | 3 | 2 | no | An exact Cauchy tail: every pair in the window is within numer/denom. |
| omega_engines/src/quantum/eqcm_deliberation_engine.rs | 510 | 34 | 1 | yes | Extreme Quantum Cognition Machine (EQCM) Deliberation Engine. |
| omega_engines/src/quantum/gomc_diagnostics.rs | 441 | 12 | 6 | yes | Executable diagnostics for the General Obstruction Management Calculus. |
| omega_engines/src/quantum/graph_density.rs | 247 | 0 | 3 | yes | Legacy real-density conversion. This does not prove graph semantic |
| omega_engines/src/quantum/harmonic_density.rs | 263 | 4 | 6 | yes | Harmonic density matrix – a robust topological fingerprint. |
| omega_engines/src/quantum/mod.rs | 155 | 1 | 2 | no | Quantum engine surfaces under `omega_engines`. |
| omega_engines/src/quantum/packed_density_operator.rs | 174 | 0 | 3 | yes | Numerical density-operator adaptation of the shared packed Hermitian carrier. |
| omega_engines/src/quantum/process_matrix_engine.rs | 864 | 29 | 6 | no | It deliberately does not claim full causal-separability SDP solving. |
| omega_engines/src/quantum/prompt_density.rs | 792 | 18 | 8 | yes | Bounded structural observations of captured prompt/reply bytes. |
| omega_engines/src/quantum/quantum_channel.rs | 236 | 2 | 1 | yes | Kraus operators: K_i : H_source -> H_target |
| omega_engines/src/quantum/quantum_density_engine.rs | 319 | 17 | 1 | yes | Bounded admission record for module-level L4 production boundary verification. |
| omega_engines/src/quantum/quantum_geometry.rs | 170 | 4 | 1 | no | Quantum geometry observables. |
| omega_engines/src/quantum/quantum_information_engine.rs | 741 | 59 | 2 | no | Operational quantum-information tools that sit above density matrices. |
| omega_engines/src/quantum/reasoning_density.rs | 1052 | 32 | 26 | yes | Experimental density diagnostics for information-system reasoning traces. |
| omega_engines/src/quantum/residual_density_bridge.rs | 843 | 35 | 16 | yes | Diagnostics-only bridge from H1 residual mass to density reports. |
| omega_engines/src/quantum/semantic_geometry_engine.rs | 740 | 50 | 1 | yes | Numerical low-rank density geometry with a historical 1024-D interface. |
| omega_finite_probability/src/classical_instrument.rs | 842 | 0 | 8 | no | Finite classical instruments, their composition and coarse-graining, and conditional |
| omega_finite_probability/src/error.rs | 185 | 0 | 1 | yes | Refusals of the finite-carrier, simplex and stochastic-map layer. |
| omega_finite_probability/src/finite_set.rs | 273 | 0 | 6 | yes | The finite carrier `Fin n = {0, ..., n-1}`. |
| omega_finite_probability/src/finite_valuation.rs | 220 | 0 | 1 | no | Exact nonnegative finite Boolean valuations; no normalization requirement. |
| omega_finite_probability/src/joint_table.rs | 1313 | 0 | 24 | no | Finite bipartite weight tables: marginals, conditionals, independence and couplings. |
| omega_finite_probability/src/lib.rs | 127 | 0 | 1 | no | `omega_finite_probability` -- exact finite probability for the Omega Engine. |
| omega_finite_probability/src/local_deterministic.rs | 223 | 0 | 2 | no | Local deterministic vertices of a declared finite measurement scenario. |
| omega_finite_probability/src/log_form.rs | 853 | 0 | 18 | no | Entropies of rational distributions as exact rational combinations of logarithms of primes. |
| omega_finite_probability/src/majorization.rs | 835 | 0 | 13 | no | Majorization of finite probability vectors, exactly. |
| omega_finite_probability/src/marginal_compatibility.rs | 403 | 0 | 2 | no | Finite rational marginal compatibility and minimax L1 repair formulation. |
| omega_finite_probability/src/markov_chain.rs | 1117 | 0 | 10 | no | Finite Markov chains: classes, recurrence, period, stationary laws, absorption and mixing. |
| omega_finite_probability/src/paired_tests.rs | 211 | 0 | 1 | yes | Exact Rational Paired Statistics (U08). |
| omega_finite_probability/src/signed_representation.rs | 343 | 0 | 1 | no | Exact operational classification of normalized signed finite valuations. |
| omega_finite_probability/src/simplex.rs | 785 | 0 | 19 | yes | Probability simplices over `Fin n` with exact rational masses. |
| omega_finite_probability/src/stochastic_map.rs | 1381 | 0 | 32 | yes | Row-stochastic maps between finite carriers: the category of finite stochastic kernels. |
| omega_finite_probability/src/test_support.rs | 172 | 0 | 1 | yes | Shared fixtures for the unit tests of this crate. |
| omega_number_theory/src/algebraic_real.rs | 516 | 0 | 8 | no | Exact real algebraic values, with canonical polynomial and quadratic carriers. |
| omega_number_theory/src/binary_field.rs | 428 | 0 | 8 | yes | `GF(2^k)` with elements packed as bit masks: bit `i` of an element is its |
| omega_number_theory/src/certified_angles.rs | 179 | 0 | 1 | no | Rational enclosures of sqrt, atan and pi with explicit error budgets. |
| omega_number_theory/src/character_sums.rs | 274 | 0 | 1 | yes | Additive characters and quadratic Gauss sums over `GF(q)`, valued in an |
| omega_number_theory/src/circle_haar.rs | 252 | 0 | 3 | no | Finite, exact witnesses for the circle bridge. No infinite object is certified. |
| omega_number_theory/src/cyclotomic.rs | 1216 | 0 | 8 | yes | Exact Cyclotomic Fields and Discrete Rings. |
| omega_number_theory/src/cyclotomic120.rs | 362 | 0 | 4 | yes | Clean-room exact arithmetic in `Q(zeta_120)`. |
| omega_number_theory/src/cyclotomic28.rs | 351 | 0 | 3 | yes | Clean-room exact arithmetic in `Q(zeta_28)`. |
| omega_number_theory/src/cyclotomic44.rs | 356 | 0 | 3 | yes | Clean-room exact arithmetic in `Q(zeta_44)`. |
| omega_number_theory/src/cyclotomic52.rs | 350 | 0 | 3 | yes | Clean-room exact arithmetic in `Q(zeta_52)`. |
| omega_number_theory/src/cyclotomic_field.rs | 2425 | 0 | 44 | no | Cyclotomic number fields `Q(zeta_n)` of any conductor `1 <lt;= n <lt;= MAX_CONDUCTOR`, exact. |
| omega_number_theory/src/cyclotomic_integer.rs | 486 | 0 | 8 | no | Exact elements of `Z[zeta_n]` for a run-time conductor `n`, the value ring of |
| omega_number_theory/src/cyclotomic_ordered.rs | 959 | 0 | 5 | no | Ordered real places and CM coordinates of finite cyclotomic fields. |
| omega_number_theory/src/dyadic_presentation.rs | 237 | 0 | 1 | no | Declared finite dyadic cyclic presentations and their exact characters. |
| omega_number_theory/src/finite_field.rs | 460 | 0 | 1 | yes | Finite fields `GF(p^k)` as polynomials over `F_p` modulo a monic |
| omega_number_theory/src/four_squares.rs | 167 | 0 | 2 | no | Bounded constructive Lagrange four-square certificates for nonnegative integers. |
| omega_number_theory/src/gaussian_norm.rs | 265 | 0 | 2 | no | Rational Gaussian norms and their exact odd-prime obstruction classes. |
| omega_number_theory/src/gaussian_regular.rs | 167 | 0 | 1 | yes | The regular Q-linear representation Q(i) -> M_2(Q). |
| omega_number_theory/src/gf2.rs | 958 | 0 | 3 | no | Linear algebra over GF(2): bit-packed vectors and matrices with exact |
| omega_number_theory/src/integer_factorization.rs | 290 | 0 | 1 | no | Bounded, exact integer factorisation with no probabilistic prime verdicts. |
| omega_number_theory/src/lib.rs | 160 | 0 | 3 | no | `omega_number_theory` — exact number systems for the Omega Engine. |
| omega_number_theory/src/polynomial.rs | 2282 | 0 | 50 | no | Dense univariate polynomials over an exact field, and exact real-root machinery over `Q`. |
| omega_number_theory/src/polynomial_factorization.rs | 632 | 0 | 3 | no | Bounded Berlekamp-Zassenhaus factorisation over Q. |
| omega_number_theory/src/polynomial_map.rs | 168 | 0 | 1 | no | Sparse rational polynomials and exact Jacobians of declared polynomial maps. |
| omega_number_theory/src/power_basis.rs | 164 | 0 | 1 | yes | Shared inversion for power-basis number fields `Q[t]/(f)`. |
| omega_number_theory/src/power_series.rs | 231 | 0 | 1 | no | Formal exact power series modulo x^(N+1). Coefficients use the estate's |
| omega_number_theory/src/quadratic.rs | 1938 | 0 | 38 | no | Quadratic number fields `Q(sqrt d)`, exact. |
| omega_number_theory/src/radical_sum.rs | 178 | 0 | 2 | yes | Canonical finite sums of normalized real radicals. AuthorityEffect: None. |
| omega_number_theory/src/rational.rs | 622 | 0 | 19 | no | Exact rational arithmetic and the integer arithmetic it rests on. |
| omega_number_theory/src/rational_circle.rs | 89 | 0 | 1 | no | Exact geodesic distances in Q/Z and nearest roots of unity. |
| omega_number_theory/src/rational_turns.rs | 111 | 0 | 1 | no | Exact rational turns Q/Z and their declared root-of-unity character. |
| omega_number_theory/src/real_embedding.rs | 944 | 7 | 21 | no | Exact sign and order of real elements of `Q(zeta_n)` under each real embedding, with no |
| omega_number_theory/src/residue.rs | 96 | 0 | 1 | no | Roots of unity and additive two-torsion in residue rings, by prime powers and CRT. |
| omega_number_theory/src/scalar.rs | 510 | 0 | 8 | no | The exact scalar tower for this crate's number fields. |
| omega_number_theory/src/sums_of_squares.rs | 169 | 0 | 1 | no | Constructive two-square norm certificates from complete prime factorisation. |
| omega_number_theory/src/test_support.rs | 205 | 0 | 1 | yes | Test-only helpers shared by the unit tests of several modules: the field axioms |
| omega_number_theory/src/vanishing_sums.rs | 429 | 0 | 4 | no | Lam-Leung lengths of vanishing sums of n-th roots with nonnegative integer |
| omega_ooutwire_primitives/src/admission.rs | 244 | 0 | 4 | yes | Primitive — **admission**: the only thing that changes state. |
| omega_ooutwire_primitives/src/alpha_projection_obstruction/cochain_presentation.rs | 892 | 0 | 7 | yes | §7.2 — the three certification levels on one exact linear presentation: |
| omega_ooutwire_primitives/src/alpha_projection_obstruction/derivative_bound.rs | 313 | 22 | 4 | yes | Appendix B second-derivative bound assembly and numerical kill-hook companion. |
| omega_ooutwire_primitives/src/alpha_projection_obstruction/family_bound.rs | 486 | 0 | 3 | yes | Corollary 5.1.A — the uniform family bound on a *supplied* finite |
| omega_ooutwire_primitives/src/alpha_projection_obstruction/gauge_coupling_bridge.rs | 761 | 0 | 7 | yes | Exact finite matrix diagnostics for a declared corner-based curvature polynomial. |
| omega_ooutwire_primitives/src/alpha_projection_obstruction/main.rs | 160 | 0 | 1 | no | `po000` — recompute the PO-000 replication and print its receipt. |
| omega_ooutwire_primitives/src/alpha_projection_obstruction/matrix.rs | 497 | 0 | 4 | yes | Exact rational matrices: the linear algebra PO-000's certificates need |
| omega_ooutwire_primitives/src/alpha_projection_obstruction/mod.rs | 933 | 4 | 5 | yes | # alpha_projection_obstruction — PO-000 replicated in Rust |
| omega_ooutwire_primitives/src/alpha_projection_obstruction/numeric.rs | 541 | 29 | 3 | no | The numerical rail's arithmetic: complex `f64` matrices, Kronecker |
| omega_ooutwire_primitives/src/alpha_projection_obstruction/observer_carriers.rs | 1063 | 0 | 7 | yes | §7.4 — observer carriers over a covering-edge diagram: the raw tally |
| omega_ooutwire_primitives/src/alpha_projection_obstruction/projection_factor.rs | 305 | 0 | 3 | yes | §3.4 and Proposition 3.B — projection is not authorization. |
| omega_ooutwire_primitives/src/alpha_projection_obstruction/quantum_lattice.rs | 888 | 61 | 5 | yes | §§5–6 — finite quantum-lattice numerical replays: a one-/two-local |
| omega_ooutwire_primitives/src/alpha_projection_obstruction/rational.rs | 596 | 3 | 5 | yes | Exact rational arithmetic and univariate polynomials, dependency-free. |
| omega_ooutwire_primitives/src/alpha_projection_obstruction/replica_hierarchy.rs | 798 | 0 | 4 | no | §4 — the replica-extensive hierarchy RE1–RE5, audited exhaustively on a |
| omega_ooutwire_primitives/src/alpha_projection_obstruction/retraction_geometry.rs | 479 | 0 | 3 | no | §§2.3, 3 — the graph retraction `Π(x, y, z) = (x, y, x²)` with one skew |
| omega_ooutwire_primitives/src/alpha_projection_obstruction/transfer.rs | 388 | 0 | 3 | yes | §5.6 — the reverse-triangle transfer certificate, premise-gated. |
| omega_ooutwire_primitives/src/alpha_projection_obstruction/verify.rs | 256 | 0 | 1 | yes | Conformance checker for the pinned PO-000 v6.3 receipt. |
| omega_ooutwire_primitives/src/automorphism.rs | 279 | 0 | 4 | yes | Primitive — **automorphism group** and **pair orbits**: the state's own |
| omega_ooutwire_primitives/src/bin/genesis_replay.rs | 329 | 0 | 4 | yes | Line-oriented paper reproduction interface, with no registry dependencies. |
| omega_ooutwire_primitives/src/bin/verify_po000.rs | 200 | 0 | 1 | no | `verify_po000` — pinned receipt conformance checker for the PO-000 replication receipt. |
| omega_ooutwire_primitives/src/boundary.rs | 502 | 0 | 6 | yes | The twelfth sort — a **boundary with two sides**, the one admitted |
| omega_ooutwire_primitives/src/bounds.rs | 205 | 0 | 3 | yes | Primitive — **declared bounds**: the finite candidate space. |
| omega_ooutwire_primitives/src/budget.rs | 190 | 0 | 3 | yes | Primitive — **budget**: fuel, represented; gates rule 1. |
| omega_ooutwire_primitives/src/candidate.rs | 157 | 0 | 4 | no | Sort 9 — **Candidate**: a one-step augmentation of the regime. |
| omega_ooutwire_primitives/src/canonical.rs | 588 | 0 | 6 | no | Primitive — **canonical key**: `⌊Γ⌋`, and `≅` defined as equal keys. |
| omega_ooutwire_primitives/src/census.rs | 352 | 0 | 5 | yes | Primitive — a lexical census of explicitly spelled event-returning APIs. |
| omega_ooutwire_primitives/src/certificate.rs | 279 | 0 | 3 | yes | Sort 10 — **Certificate**: evidence of a specific kind, never of another. |
| omega_ooutwire_primitives/src/certification.rs | 169 | 0 | 3 | yes | Primitive — **certification**: a claimed regime against its history. |
| omega_ooutwire_primitives/src/closure.rs | 222 | 0 | 5 | yes | Primitive — the **declared pair-separation closure policy**, and the |
| omega_ooutwire_primitives/src/context.rs | 235 | 0 | 4 | yes | Sort 7 — **Context**: a form plus a slot tuple with holes. |
| omega_ooutwire_primitives/src/enumeration.rs | 344 | 0 | 3 | yes | Primitive — **enumeration** of the candidate space: pruned by four named |
| omega_ooutwire_primitives/src/event.rs | 233 | 0 | 2 | yes | Sort 4 — **Event**: a presentation or an admission. |
| omega_ooutwire_primitives/src/export.rs | 311 | 0 | 5 | yes | Primitive — **export**: deterministic serialisation, and full replay of |
| omega_ooutwire_primitives/src/hash.rs | 167 | 0 | 4 | no | Primitive — **fingerprint**: the replay hash. |
| omega_ooutwire_primitives/src/hidden.rs | 347 | 0 | 7 | yes | Primitive — the **hidden-input countermodels**: seven ways an engine |
| omega_ooutwire_primitives/src/imposition.rs | 173 | 0 | 3 | yes | Primitive — **imposition**: an externally imposed requirement. |
| omega_ooutwire_primitives/src/judgment.rs | 213 | 0 | 3 | yes | Sort 6 — **Judgment**: a positive observation form that holds or does not. |
| omega_ooutwire_primitives/src/lib.rs | 326 | 0 | 2 | yes | # ooutwire_primitives |
| omega_ooutwire_primitives/src/license.rs | 208 | 0 | 3 | yes | Primitive — **licence**: authorization to create structure; gates rule 2. |
| omega_ooutwire_primitives/src/main.rs | 301 | 0 | 1 | yes | `omega` — run the engine and print what it did, what it asked for, and |
| omega_ooutwire_primitives/src/mark.rs | 243 | 0 | 2 | yes | Sort 2 — **Mark**: an internal identity, the admission index. |
| omega_ooutwire_primitives/src/measure.rs | 201 | 0 | 2 | yes | Primitive — **cost measures** `mu1` and `mu2`: declared, never inferred. |
| omega_ooutwire_primitives/src/menu.rs | 216 | 0 | 3 | yes | Primitive — the **response menu**: the declared finite proposal set. |
| omega_ooutwire_primitives/src/minima.rs | 364 | 0 | 5 | yes | Primitive — **minimum responses**, quotiented into **classes**.  Never a |
| omega_ooutwire_primitives/src/observer.rs | 360 | 0 | 5 | yes | Primitive — **observer**: a bit-vector extractor **plus** a reading of the |
| omega_ooutwire_primitives/src/obstruction.rs | 219 | 0 | 4 | yes | Primitive — **obstruction**: a recorded requirement plus the EXHAUSTIVE |
| omega_ooutwire_primitives/src/omega.rs | 1351 | 0 | 12 | yes | The **Omega engine**: a fold with four holes. |
| omega_ooutwire_primitives/src/outside.rs | 289 | 0 | 3 | yes | The **outside**: the push the engine cannot give itself. |
| omega_ooutwire_primitives/src/panel.rs | 230 | 0 | 4 | yes | Primitive — the **certification panel**: certifies up to the panel, |
| omega_ooutwire_primitives/src/profile.rs | 231 | 0 | 3 | yes | Primitive — **profile**: which pluggings are derivable — and the two bits |
| omega_ooutwire_primitives/src/reading.rs | 343 | 0 | 4 | yes | Primitive — the two **admission readings** L and F, and Challenges 0–2. |
| omega_ooutwire_primitives/src/refusal.rs | 209 | 0 | 3 | yes | Primitive — **refusal**: a record, requiring a certificate, and |
| omega_ooutwire_primitives/src/regime.rs | 265 | 0 | 3 | yes | Sort 3 — **Regime**: admitted state, and nothing else. |
| omega_ooutwire_primitives/src/renaming.rs | 317 | 0 | 3 | yes | Sort 8 — **Renaming**: a transformation the reading permits. |
| omega_ooutwire_primitives/src/repair.rs | 213 | 0 | 3 | yes | Primitive — the **repair family**: the menu members that actually repair. |
| omega_ooutwire_primitives/src/replay.rs | 198 | 0 | 5 | yes | Primitive — **replay**: rebuild a regime from genesis. |
| omega_ooutwire_primitives/src/response.rs | 368 | 0 | 3 | yes | Primitive — **response validity**: separates the target, preserves the |
| omega_ooutwire_primitives/src/retention.rs | 184 | 0 | 2 | yes | Sort 5 — **History** (retention): a finite sequence of events. |
| omega_ooutwire_primitives/src/role.rs | 250 | 0 | 3 | yes | Primitive — **transition roles**, derived from the accepted responses. |
| omega_ooutwire_primitives/src/scope.rs | 146 | 0 | 1 | no | Primitive — **scope**: a result carries the scope it was certified under. |
| omega_ooutwire_primitives/src/separability.rs | 230 | 0 | 5 | yes | Primitive — **internal separability**: two data are separable exactly |
| omega_ooutwire_primitives/src/supply.rs | 185 | 0 | 4 | yes | Primitive — **supply**: external presentation, provably inert. |
| omega_ooutwire_primitives/src/support.rs | 218 | 0 | 3 | yes | Primitive — **support**: the projection of state a transition can read, |
| omega_ooutwire_primitives/src/terminal.rs | 334 | 0 | 3 | yes | Sort 11 — **Terminal**: a declared final status, and the terminalizer |
| omega_ooutwire_primitives/src/testkit.rs | 113 | 0 | 2 | no | Test-only helpers.  Compiled under `cfg(test)` only, so nothing here is |
| omega_ooutwire_primitives/src/token.rs | 149 | 0 | 3 | no | Sort 1 — **Token**: a presentation identity. |
| omega_ooutwire_primitives/src/tree.rs | 568 | 0 | 6 | yes | Primitive — the **branch tree**: breadth-first expansion quotiented by |
| omega_ooutwire_primitives/src/world.rs | 407 | 0 | 4 | yes | Primitive — the **represented world**: the sealed carrier plus the two |
| omega_state/src/application_convergence.rs | 856 | 0 | 1 | no | S16-005 eleven-lane convergence evidence. |
| omega_state/src/coda1_classifier.rs | 1250 | 0 | 1 | no | Finite CODA-1 sliding-window classification and replay receipts. |
| omega_state/src/coda2_degree_shift.rs | 1069 | 0 | 1 | no | Bounded CODA-2 degree-label transport for admitted CODA-1 windows. |
| omega_state/src/coda3_lift_license.rs | 1043 | 0 | 1 | no | Bounded CODA-3 lift-trigger and license-candidate verification. |
| omega_state/src/coda4_transition_coverage.rs | 1419 | 0 | 1 | no | Bounded S06-002 / CODA-4 typed DDA transition coverage. |
| omega_state/src/coda6_defect_terminalization.rs | 1623 | 0 | 1 | no |  |
| omega_state/src/coda7_migration_bundle.rs | 1814 | 0 | 3 | no | Finite CODA-7 migration-bundle preservation for S03-002. |
| omega_state/src/coda8_import_oracle_firewall.rs | 1589 | 0 | 1 | no | Bounded S06-004 / CODA-8 import and oracle firewall. |
| omega_state/src/coda_corpus_migration.rs | 204 | 0 | 1 | no | S07-006 frozen plan for the CODA paper-corpus relocation. |
| omega_state/src/coda_foundations_registry.rs | 638 | 0 | 1 | no | S07-002 G11 foundations target registry. |
| omega_state/src/coda_gtla_protocol.rs | 1138 | 0 | 1 | no | Canonical structural CODA/CODA_GTLA execution protocol. |
| omega_state/src/coda_gtla_run_receipt.rs | 1936 | 0 | 1 | no | Bounded S06-001 CODA/CODA_GTLA run-receipt DAG verifier. |
| omega_state/src/coda_gtla_t26_glue.rs | 268 | 0 | 1 | no | S07-003 exact CODA_GTLA-T26 hypothesis accounting. |
| omega_state/src/delta2_closure.rs | 271 | 0 | 1 | no | S07-004 delta2 scalar and equivariance obstruction registry. |
| omega_state/src/lib.rs | 152 | 0 | 2 | no | `0 <lt; admitted <lt;= total`, stored as a reduced ratio. |
| omega_state/src/operator_registry_runtime.rs | 1287 | 0 | 1 | no | Bounded S02-001 operator registry execution and substitution receipts. |
| omega_state/src/published_series_agreement.rs | 387 | 0 | 3 | no | Imported agreement schema with unresolved manuscript custody in CODA. |
| omega_state/src/research_claim_binding.rs | 376 | 0 | 1 | no | S07-001 paper-claim to program binding. |
| omega_state/src/research_program_common.rs | 117 | 0 | 1 | no | Shared evidence-only boundary for SAGA-07 research-program packets. |
| omega_state/src/software_change_profile.rs | 432 | 0 | 1 | no | S08-001 bounded software-change profiles. |
| omega_state/src/sprint_governance.rs | 972 | 0 | 1 | no | Canonical sprint governance and process-profile validation. |
| omega_state/src/task_admission.rs | 1664 | 0 | 1 | no | Bounded S03-001 mixed-carrier packet admission and host lease receipts. |
| omega_state/src/witness_receipt_dag.rs | 1455 | 0 | 1 | no | Bounded S04-001 witness identities, ranked receipt DAG, and replay. |
| tfqm:finite_probability/born_boundary_exact.rs | 898 | 0 | 20 | no | Exact finite computations with literal import boundaries and validity tags. |
| tfqm:finite_probability/boundaries_exact.rs | 893 | 0 | 24 | no | Scoped exact finite boundary controls, never a physical certification oracle. |
| tfqm:finite_probability/dynamics_exact.rs | 703 | 0 | 20 | no | Exact finite witnesses, with no continuum or authority status oracle. |
| tfqm:finite_probability/finite_set.rs | 129 | 0 | 5 | no |  |
| tfqm:finite_probability/finite_valuation.rs | 175 | 0 | 0 | no |  |
| tfqm:finite_probability/genesis_impl_exact.rs | 1158 | 1 | 21 | no | Exact scoped finite calculations; no physical admission or authority oracle. |
| tfqm:finite_probability/joint_table.rs | 1183 | 0 | 24 | no |  |
| tfqm:finite_probability/l1_import_exact.rs | 702 | 0 | 20 | no | Exact bounded replay. No continuum structure or general observer classification is admitted. |
| tfqm:finite_probability/local_deterministic.rs | 208 | 0 | 2 | no |  |
| tfqm:finite_probability/log_form.rs | 717 | 0 | 18 | no |  |
| tfqm:finite_probability/majorization.rs | 713 | 0 | 13 | no |  |
| tfqm:finite_probability/marginal_compatibility.rs | 339 | 0 | 2 | no |  |
| tfqm:finite_probability/markov_chain.rs | 979 | 0 | 10 | no |  |
| tfqm:finite_probability/paired_tests.rs | 72 | 0 | 0 | no |  |
| tfqm:finite_probability/resources_exact.rs | 788 | 0 | 21 | no | Exact witnesses on supplied finite carriers. No physical selection oracle. |
| tfqm:finite_probability/signed_representation.rs | 238 | 0 | 0 | no |  |
| tfqm:finite_probability/simplex.rs | 608 | 0 | 18 | no |  |
| tfqm:finite_probability/stochastic_map.rs | 1123 | 0 | 31 | no |  |
| tfqm:finite_probability/test_support.rs | 45 | 0 | 0 | no |  |
| tfqm:number_theory/algebraic_real.rs | 478 | 0 | 8 | no |  |
| tfqm:number_theory/binary_field.rs | 332 | 0 | 8 | no |  |
| tfqm:number_theory/build.rs | 6 | 0 | 0 | no |  |
| tfqm:number_theory/certified_angles.rs | 161 | 0 | 1 | no |  |
| tfqm:number_theory/character_sums.rs | 121 | 0 | 0 | no |  |
| tfqm:number_theory/circle_haar.rs | 233 | 0 | 3 | no |  |
| tfqm:number_theory/cyclotomic.rs | 1002 | 0 | 7 | no |  |
| tfqm:number_theory/cyclotomic120.rs | 237 | 0 | 3 | no |  |
| tfqm:number_theory/cyclotomic28.rs | 226 | 0 | 2 | no |  |
| tfqm:number_theory/cyclotomic44.rs | 231 | 0 | 2 | no |  |
| tfqm:number_theory/cyclotomic52.rs | 225 | 0 | 2 | no |  |
| tfqm:number_theory/cyclotomic_field.rs | 2227 | 0 | 44 | no |  |
| tfqm:number_theory/cyclotomic_integer.rs | 420 | 0 | 8 | no |  |
| tfqm:number_theory/cyclotomic_ordered.rs | 898 | 0 | 5 | no |  |
| tfqm:number_theory/dyadic_presentation.rs | 177 | 0 | 0 | no |  |
| tfqm:number_theory/finite_field.rs | 289 | 0 | 0 | no |  |
| tfqm:number_theory/four_squares.rs | 152 | 0 | 2 | no |  |
| tfqm:number_theory/gaussian_norm.rs | 251 | 0 | 2 | no |  |
| tfqm:number_theory/gaussian_regular.rs | 19 | 0 | 0 | no |  |
| tfqm:number_theory/gf2.rs | 865 | 0 | 3 | no |  |
| tfqm:number_theory/integer_factorization.rs | 258 | 0 | 0 | no |  |
| tfqm:number_theory/lib.rs | 47 | 0 | 0 | no |  |
| tfqm:number_theory/mod.rs | 46 | 0 | 0 | no |  |
| tfqm:number_theory/polynomial.rs | 2029 | 0 | 50 | no |  |
| tfqm:number_theory/polynomial_factorization.rs | 588 | 0 | 3 | no |  |
| tfqm:number_theory/polynomial_map.rs | 147 | 0 | 0 | no |  |
| tfqm:number_theory/power_basis.rs | 33 | 0 | 0 | no |  |
| tfqm:number_theory/power_series.rs | 220 | 0 | 1 | no |  |
| tfqm:number_theory/quadratic.rs | 1721 | 0 | 38 | no |  |
| tfqm:number_theory/radical_sum.rs | 55 | 0 | 1 | no |  |
| tfqm:number_theory/rational_circle.rs | 79 | 0 | 1 | no |  |
| tfqm:number_theory/rational_turns.rs | 80 | 0 | 0 | no |  |
| tfqm:number_theory/real_embedding.rs | 856 | 7 | 21 | no |  |
| tfqm:number_theory/residue.rs | 76 | 0 | 0 | no |  |
| tfqm:number_theory/sums_of_squares.rs | 159 | 0 | 1 | no |  |
| tfqm:number_theory/test_support.rs | 75 | 0 | 0 | no |  |
| tfqm:number_theory/vanishing_sums.rs | 383 | 0 | 4 | no |  |

(In the table above one doc line was edited: a `|E|` in omega_engines/src/quantum/cycle_space_projector.rs is written `(E)` so the table renders.)

## Top findings

These cover only the 100 files read. The other 239 may hold better or worse items.

PORT-NOW and FILLS-GAP

- **tfqm:finite_probability/pfp_wdp_degree1_window.rs** (PORT-NOW, cross-check). Exact Φ1 (least weighted-l1 residual of a 1-cochain modulo d0) by vertex enumeration, with a primal potential and a dual vector asserted equal, plus Γ2 and the three-class diagnostic. Independent second implementation of python wdp/obstruction.py `exact_quotient_l1` / `classify_signature`. Its K4 lattice-search test is a ready acceptance case for code/rust/src/wdp/obstruction.rs.
- **tfqm:number_theory/rational.rs** (PORT-NOW). The BigRational helper layer the port is adding: `ri`, `rq`, `checked_ratio`, exact integer and rational square roots, and a squarefree part that refuses when undecided. 529 lines, well tested, no dependencies beyond num.
- **tfqm:finite_probability/complex_selection.rs** (FILLS-GAP, DER-72). Exact check that dim Herm_n(D) is multiplicative under tensor exactly for D = C among R, C, H, with product-span ranks 9 of 10, 16 of 16, 28 of 36 and a rebit state pair local tests cannot separate. Self-contained, 325 lines.
- **tfqm:finite_probability/rational_bell.rs** with bell_separator_extension.rs and bell_joint_extension.rs (FILLS-GAP / PORT-NOW cross-check; ChshRepairFloor.lean, python ch19 PR box). An all-rational CHSH violation S = 14/5 from Φ⁺ and 3-4-5 settings, with an exact decision "joint law exists, here it is" or "this facet is violated".
- **tfqm:finite_probability/classical_instrument.rs** (PORT-NOW cross-check; python ch18 `verify_classical_instrument`, ch19). Instruments, composition, coarse-graining, no-signalling witness, PR box.
- **tfqm:finite_probability/frame_polytope.rs** with cabello_certificates.rs (FILLS-GAP; CabelloParity.lean, python ch18 Kochen–Specker). Exact frame-function polytope vertices and the symmetric matrix behind each. Needs the legacy `linear_algebra` exact-field crate, and has no tests of its own in these files.
- **tfqm:finite_probability/pfp_phase_blind_fiber.rs** (FILLS-GAP; DER-263, ShadowPhaseBlindDescent.lean). 123 lines of Gaussian-integer norm fibres and Hadamard readouts.
- **omega_ooutwire_primitives/.../alpha_projection_obstruction/covering_edge.rs** (PORT-NOW cross-check; python po/covering_edge.py). Same fixture and numbers as the Python (defect 2, tally 2, bound 6). Take the logic, not the injected block.
- pfp_realification_j.rs, pfp_sn_carrier.rs, pfp_sn_off_image.rs, pfp_demand_accounting.rs: cross-checks for python wdp/genesis_and_sn.py (`realify_2x2`, `verify_sn_postnikov_refusal`, `demand_step`).

SUSPECT

- **Injected blocks and literal mutation counts in the anomalon crates.** covering_edge.rs ends with an unrelated `BoundaryRecordc69beebe` struct, its test, and a comment "Mutation Accounting: killed=6, survived=0". By pattern count the same block is in 97 of the 184 anomalon files in this slice and the "Mutation Accounting" comment is in all 184. Read in one file, counted in the rest. Prefer the TFQM copies where a file exists in both.
- **tfqm:finite_probability/pfp_residual_sector_weights.rs**, lines 81, 137, 163, 223. Described as l1 residual minimisers on the n-cycle; it evaluates the closed form C(m+n−1, n−1) and sets Φ1 = \|S\|. The test compares the binomial with itself. No minimisation is run.
- **tfqm:finite_probability/pfp_primdiff_axioms.rs**, lines 172, 283, 339. Axiom A10 is a free boolean with status "state_predicate"; `diag_in_model` and `token_irrelevant` are fixed by construction. The file's header admits it is a transcription.
- **tfqm:finite_probability/pfp_root_diff_structure.rs**, lines 43–46, 96. Five reported flags are always 1.
- **tfqm:finite_probability/cech_f2.rs**, line 235 (already in ERRATA). `h1_dimension = n − rank δ0` is not H¹.
- **tfqm:finite_probability/pfp_u1_selector_segment.rs**, lines 9, 80 (already in ERRATA). "Infinite order" means no order up to 12.
- Smaller tautologies: pfp_free_monoid_noniso.rs line 46 (`atoms` is `len == 1`), pfp_refine_separates.rs lines 255–266 (`failures` is 0 by construction), pfp_sn_off_image.rs line 157, pfp_demand_accounting.rs line 98, pfp_wdp_quotient_sequence.rs column 9, and the literal 5 in phase_scope.rs line 49.

Process

- Three copies of the same 300-line window solver sit in pfp_wdp_degree1_window.rs, pfp_wdp_growth_no_repair.rs and pfp_wdp_quotient_sequence.rs; pfp_sn_carrier.rs and pfp_sn_off_image.rs share about 130 lines. Port one copy.
- All pfp_* modules name Python producers `code/python/src/qm/pfp_*.py` and Lean modules (FreeMonoidNoniso, HistoryReport, InertDiamond, PregenConstructive) that are in the TFQM repo and not in omega_codex.
- This slice needs a second pass. In priority order: the 13 remaining TFQM finite_probability core files (simplex, stochastic_map, markov_chain, majorization, log_form, joint_table and the six `*_exact.rs` dispatch files), TFQM number_theory (polynomial, quadratic, cyclotomic_field, real_embedding first), the other 16 alpha_projection_obstruction files, then the 52 omega_ooutwire_primitives sort and primitive files. omega_engines and omega_state last.
