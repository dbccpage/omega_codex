# The Far-Apart Coin Game, and the Sibling Repository Next Door

> You will be able to picture a game two far-apart people cannot win every time, find its best ordinary score yourself (3 out of 4), and see what the sibling repository TFQM studies about the gap above that score.

## The toy

You need a deck of playing cards and two players, Alice and Bob, who sit in different rooms. A referee deals each player one card, red or black, chosen by a coin flip (the two flips are independent). Each player then answers "high" or "low" by laying down a high card or a low card. Alice and Bob may agree on a plan beforehand, but once the cards are dealt they cannot talk. They win a round if their answers match, except when both were dealt black: then they win only if their answers differ.

## Play with it

1. Each player's plan is a pair of answers: what to say on red and what to say on black. Write down all four plans (high-high, high-low, low-high, low-low). Two players give 16 pairs of plans.
2. Pick any pair of plans. Check the four possible deals (red-red, red-black, black-red, black-black) and count how many the pair wins. Do this for all 16 pairs.
3. Look at your scores. No pair wins all four deals. The best pairs win three. Since every deal is equally likely, three of four is 75 percent.
4. Let the players flip a shared coin to choose which pair of plans to use. Average the scores. Does a shared coin beat three of four? It cannot, because an average of numbers that are at most 3 is at most 3.
5. Now try to win all four on paper (this is where the obvious thing fails). Alice's red answer must equal Bob's red answer, and also Bob's black answer. Bob's red answer must equal Alice's black answer. So all four of those answers are the same, and then the black-black deal comes out "match", not "differ". The four demands go round in a circle and contradict each other.

## What you just noticed

Each plan is a fixed table from the card you hold to the answer you give. That is a **local plan**: each side answers using only what it holds. Your 16-pair table shows that every local plan, and every shared-coin mix of local plans, stops at three of four. That ceiling is the **classical bound**.

The circle in step 5 is a **structural obstruction**: a reason, visible in the rule itself, why no assignment of answers can satisfy all four demands.

Here is where the toy stops matching the mathematics. With cards, 3 out of 4 really is the limit. The sibling repository TFQM looks at "rule books" of a different kind, drawn from quantum theory, whose tables are not fixed local plans. Cards cannot play such a rule book, so you cannot do that part by hand. What can be done is exact arithmetic on the rule books. A standard way to write the score is as a sum of four averages, call it S, with S equal to 2 at the classical bound. In that sum, a score of 2 is 3 out of 4, and a score of 4 is a sure win (my own conversion: win chance is 1/2 plus S/8). TFQM's "norm admission" work asks which assumed geometry for the rule book gives which ceiling on S.

## What the project actually establishes

This page is mostly about a neighbouring repository, TFQM (theory of finite quantum mechanics), read at its latest published state (origin/main at 60800a418, 2026-11-11). Its statuses are quoted in its own words. The last column says whether Omega Codex has a counterpart.

| What TFQM has | Plain meaning | Status in TFQM (its own words) | Counterpart in omega_codex |
|---|---|---|---|
| CHSH norm admission, `fm/lean/CHSHNormAdmission.lean`, node `FQ-CHSH-NORM-ADMISSION-COMPARISON` (note TFQ-2621) | The score ceiling depends on which geometry you admit: with a "parallelogram" geometry it is 2 times root 2 (about 85 percent); with two flat-sided geometries (l1 and l-infinity planes) it reaches 4; a hexagon geometry reaches 3 | PROVED_LEAN, "100 theorem anchors", conditional statements; the geometric premises are "supplied", not derived. Uses Mathlib | NOT YET IN THE REPOSITORY. Related: `WitnessedDifference/ComponentQuantum.lean` (`deterministic_chsh`, `bs_quad_le` for one operator only), `EmpiricalModel.lean` (`chsh_deterministic_le`, `chsh_prBox`), node DER-79 (`readout_sq_le_eight`, `CountingFailure.lean`). Core-only, so a port is needed |
| Hexagon countermodel, `hexagon_radon_reciprocity_without_ficken_reaches_three` | A hexagon-shaped norm passes one symmetry test yet reaches 3 | COUNTERMODEL inside the 100 theorems | NOT YET IN THE REPOSITORY |
| Born additivity, `three_sector_norm_conservation_nonneg_normalized_implies_born` | If three-part totals are conserved under squares, a nonnegative normalized weight must be the square | PROVED_LEAN, conditional on the stated conservation premise | NOT YET IN THE REPOSITORY. Nearby: IMG-04 (imagined; names the admission `frame_additivity_admission`) |
| Gleason frame functions on Q(i)^3, TFQ-1055 | A rule for weights that adds to 1 on every orthogonal triple does not have to be the usual square rule when only rational numbers are allowed | REFUTED label means the unrestricted "it must be quadratic" claim is refuted; the counterexample theorems (`exoticQi3_not_quadratic`, `no_zero_one_frame_function`, `no_exotic_extension`) are kernel-checked | NOT YET IN THE REPOSITORY. Nearby: `QuantumImports.lean` (`import4_unforced`, a much smaller quartic stand-in), IMG-04 |
| Gleason continuity, TFQ-1057 (Piron steps, collar chains) | Whether continuity at every point forces uniform continuity | OPEN_OBLIGATION | NOT YET IN THE REPOSITORY |
| Classical-action wave paper record, TFQ-2622, `fm/lean/Math/Analysis/ClassicalActionWave.lean` (9 theorems, core only) | A published claim that a classical action plus a transported density gives an exact quantum wave: it holds exactly when the amplitude's Laplacian is zero, and fails otherwise | SOURCE_RECORD; the residual identity is PROVED_LEAN over an abstract ring with derivations supplied; counterexamples are exact SymPy checks, not Lean | NOT YET IN THE REPOSITORY. Only the source papers sit in `atlas/archive/150_external_papers/010_relational/barbour_mit_qm/` |
| Contracts for all PROVED_LEAN nodes (#600) | Each proved node carries a stated contract file and score record | commit message: "contract all 292 PROVED_LEAN nodes" | OWED to check: Omega has its own receipts in `docs/*_verification.json`; I did not compare the two schemes |
| Wilson-Dirac gamma5 identity, TFQ-1050 | A symmetry of a lattice operator used in finite QCD | OPEN_OBLIGATION; only Clifford and determinant lemmas are Lean | NOT YET IN THE REPOSITORY |
| Hinge-lineon sign claim, TFQ-1219 | A claim that some fracton models have no sign problem | COMPUTATIONAL_CONTROL, titled "(unsupported)" | NOT YET IN THE REPOSITORY |

The where-it-fails list for the classical-action paper, as TFQM states it: the printed Lemma 3.1 is refuted by a Gaussian ensemble that meets every printed premise (the constant-start example refutes it only on a local reading); the box example needs a factor of minus one per wall reflection; the step-barrier matching conditions have only the zero solution; the quaternion chain rule fails when the direction varies; collapse and the Born rule are supplied, not derived. The relativistic and Coulomb parts are "Open", not checked.

## What this does not say

- A passing proof checks the written statement under its supplied assumptions. The norm, the real scalars and the readout rule are all supplied in TFQM-2621; the file says it does not derive them.
- The CHSH page does not say that a ceiling of 2 times root 2 characterizes quantum theory. TFQM says so itself: the geometry result concerns norms and inner products, not a ceiling-only characterization.
- Reaching 4 or 3 in an abstract geometry is a formal result about that rule book. It is not a claim that any experiment or physical device does so.
- TFQM's own intake review (in the project Library, not in the repository) lists cautions. Seven Rust receipt files hardcode PASS. Three files claim "no fourth mutually unbiased basis in dimension six", which is an open problem, and the cited theorem `max_mub_six_equals_three` does not exist. About 53 tests assert `... or True`. Treat none of these as results. I did not re-open those files myself; this is the review's report.
- TFQ-1219 contradicts itself: its header says the claim is unsupported, while its witness audit says "formally proved". Read it as unsupported.
- None of this gives Omega Codex a theorem yet. The items above are candidates for agreed slices, not imports.

## Try this next

- Change the rule: both players must differ when either card is black. Recount the 16 pairs. Is the best still 3 of 4? Hint: look for the same circle of demands with the count of "differ" demands even or odd.
- Give each player a third card value (red, black, blue). Write the demands as a circle again and see how long a circle you need to force a failure.

## Words used here

- Local plan: a fixed table from what you hold to what you answer.
- Classical bound: the best average score over local plans and shared-coin mixes, 3 of 4 here.
- Structural obstruction: a contradiction among the demands that no assignment can escape.
- Norm: a rule for how long a vector is; the admitted geometry in TFQM-2621.
- Countermodel: a small example showing a claimed implication does not hold.
- Admission: an assumption taken on purpose and stated out loud.
- PROVED_LEAN: a TFQM status meaning a Lean proof exists for the stated claim.
- Frame function: a weight on directions that sums to 1 on every orthogonal triple.

## Where this lives

- `ComponentQuantum.lean` (historical path, retired/not in current tree)
- `EmpiricalModel.lean` (historical path, retired/not in current tree)
- `CountingFailure.lean` (historical path, retired/not in current tree)
- `QuantumImports.lean` (historical path, retired/not in current tree)
- [derivation_dag.json](../../../../dag/derivation_dag.json) (IMG-04, DER-79, DER-94, TFQ-0690)
- [source papers for the wave claim](https://github.com/dbccpage/omega_codex/tree/c60083738f8ac35ddf85a890563cd84e41aa1dfd/atlas/archive/150_external_papers/010_relational/barbour_mit_qm/)
- [TFQM review of Omega relevance](../../../../dag/derivations/integration/source_reviews/tfqm-review-progress.md)
- TFQM paths (other repository, not linked): `fm/lean/CHSHNormAdmission.lean`, `evidence/chsh_norm_admission/README.md`, `dag/derivations/10_finite_qm_core/tfq_2621_chsh_norm_admission_comparison.md`, `dag/derivations/20_continuum_interface/tfq_2622_classical_action_waves_lohmiller_slotine_2026.md`, `evidence/classical_action_wave/README.md`, `dag/derivations/10_finite_qm_core/tfq_1055_fq_gleason_qi3_frame_functions.md`
