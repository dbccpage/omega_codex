# OWE-10702 · When can a spin ladder give a surface-area reading?

[Grade 5 acceptance tests and results](grade5_targets.md)

**Grade 5 · Open proof obligation · Six-month research program**

[Current campaign results, counterexamples and replay commands](campaign.md)

There are two deliverables. First derive the squared raising coefficient `(j−m)(j+m+1)` from a finite carrier with exchange. Then specify an observation of a surface pierced by an edge and establish what would make its positive, dimensionless reading `√(j(j+1))`. The algebraic derivation can succeed even if the surface semantics remain open.

## Starting evidence and terms

DER-12701 takes the ladder coefficients as input. With doubled labels `n=2j` and `k=2m`, it derives the integer identity `ladder n k + k² + 2k = n(n+2)` and the first squared doubled levels 0, 3, 8, 15. DER-12710 discharged the separate scale question OWE-10704 by showing that the finite chain does not fix a physical unit. A unit conversion such as `8πγℓ_P²` is outside this program. [Current DAG statement](https://github.com/dbccpage/omega_codex/blob/bb729bda59a7a25071440f5d85a99ef2e1c3296a/dag/derivation_dag.json#L128181)

The DAG records `S0_lean_core_host` from OWE-01 and a `supplies_terms` edge from OWE-10702 to DER-12701. Propose binary tensor factors, exchange symmetry, the subset-basis inner product and the single-site flip as explicit terms for part A. Part B needs a piercing test, a composition or flux rule, a positive observable, and a calibration convention. Identify which of these are supplied and which follow from earlier objects.

The completed Agent 1 effort worksheet records row 489 as Grade 5 (frontier, open-ended). Its recorded basis is reproduced here from `agent-1-graded.tsv` (SHA-256 `e39066eb3d18de05ddf1caf8220537ebe95b2b249b05dbbb203cbd1f436d7458`). The repository worksheet supplies the corresponding assignment. [Assignment row 489](https://github.com/dbccpage/omega_codex/blob/bb729bda59a7a25071440f5d85a99ef2e1c3296a/dag/derivations/integration/effort_review_4x550/agent-1.tsv#L490) · [Grading rubric](https://github.com/dbccpage/omega_codex/blob/bb729bda59a7a25071440f5d85a99ef2e1c3296a/dag/derivations/integration/effort_review_4x550/README.md#grading-scale)

> Symmetric powers give a route to the ladder coefficients but the terms connecting the square root of the Casimir to an area observation remain unspecified.

**Proof and replay owners.** [Integer ladder and checks](https://github.com/dbccpage/omega_codex/blob/bb729bda59a7a25071440f5d85a99ef2e1c3296a/dag/derivations/03_finite_obstruction/gravity/der_12701_area_spectrum_ladder.md) · [Ladder implementation](https://github.com/dbccpage/omega_codex/blob/bb729bda59a7a25071440f5d85a99ef2e1c3296a/lean4/WitnessedDifference/AreaSpectrumLadder.lean) · [Unit-selection result](https://github.com/dbccpage/omega_codex/blob/bb729bda59a7a25071440f5d85a99ef2e1c3296a/dag/derivations/03_finite_obstruction/gravity/der_12710_finite_gravity_obstructions.md) · [Existing exact Rust tests](https://github.com/dbccpage/omega_codex/blob/bb729bda59a7a25071440f5d85a99ef2e1c3296a/code/rust/src/checks/checks_g02/tests/test_area_spectrum_six_j.rs)

## Before the first proof attempt

Run `10702-A` and `10702-F` independently from week one. In the free integer module on subsets, let vᵣ sum the basis vectors of size r. Count the preimages of a target subset under addition R and deletion L. In the interior Rvᵣ=(r+1)vᵣ₊₁ and Lvᵣ=(n−r+1)vᵣ₋₁. At the ends Rvₙ=Lv₀=0. The orthonormal subset basis gives the orbit sums Gram diagonal choose(n,r). Keep it when compressing to n+1 coordinates. [Search tasks and return terms](../integration/grade5_directed_search/README.md)

On one unoriented crossing, set C=j(j+1) and calibrate at C₀=3/4. The readings √(C/C₀) and C/C₀ agree at j=1/2. At j=1 their **squares** are 8/3 and 64/9. Test both against the same crossing/miss records, positivity for a crossing labelled by j>0, monotonicity and orientation reversal. An independent measurement at j=1 could distinguish the rivals. A law for all spins still requires its own justification. Record separately who supplies that law and the physical scale.

- **Importing the coefficient through normalization.** Compute with unnormalized orbit sums and integer incidences first. Use adjacent binomial counts to obtain the squared normalized coefficient without a square-root library.
- **An area defined to equal the desired answer.** Require an independently described piercing and flux experiment. Test a rival reading with the same symmetries, for example the Casimir itself, and identify a law that distinguishes them.
- **Units or many punctures enter too early.** Use one puncture and dimensionless squared readings. Keep a separate column for instrument calibration. Check the OWE-10704 scale negative before interpreting any absolute area.

## Weekly milestones

Plan for 26 weeks, Monday 23 November 2026 through Sunday 23 May 2027. Dates are Friday review targets. Each row describes evidence to bring to that review. The ladder and surface tracks have separate decisions in weeks 8 and 13.

| Week | Review by | Expected evidence |
| --- | --- | --- |
| 1 | 2026-11-27 | Start two independent tasks. Count the n=2 subset flips with their multiplicities (10702-A). Calibrate the two one-crossing area functions at j=1/2 and compare their squares at j=1 (10702-F). |
| 2 | 2026-12-04 | Define the n-fold two-state carrier and exchange action. Write exact subset bases and orbit sums for n=0, 1 and 2. |
| 3 | 2026-12-11 | Implement one-site raising and lowering on raw subset vectors. Record both matrices at n=2 and verify they are transposes in the chosen inner product. |
| 4 | 2026-12-18 | Count preimages for addition and deletion. Check the coefficients r+1 and n−r+1 where the target layer exists and both zero endpoints. |
| 5 | 2026-12-25 | Prove that each layer has `choose(n,r)` orthogonal unit basis vectors. State the norm of its orbit sum in this convention. |
| 6 | 2027-01-01 | Derive the squared norm identity from the binomial Gram matrix. At n=2 change layer weights to (1,1,4). Check the upper squared coefficient changes from 2 to 8 and adjointness fails (10702-B/D). |
| 7 | 2027-01-08 | Set k=2r−n. Derive its bounds and parity. Test n=1,k=0 as an inadmissible weight before the comparison with the existing integer ladder. |
| 8 | 2027-01-15 | Decide if part A derives the coefficient from the carrier operations. Check the proof after deleting every reference to the pre-existing ladder formula except the final comparison. |
| 9 | 2027-01-22 | With K acting by 2r−n derive Q=4LR+K²+2K and eigenvalue n(n+2) on orbit sums. Keep the Gram matrix in the compressed representation (10702-C/D). |
| 10 | 2027-01-29 | At n=2 apply Q to the sum and difference of the two one-element subsets. Record eigenvalues 8 and 0 and the carrier of the general conclusion (10702-E). |
| 11 | 2027-02-05 | Define a one-edge, one-surface crossing record with an orientation and a no-crossing control. Specify what a second observer can read from it. |
| 12 | 2027-02-12 | Propose an independent flux measurement and an area comparison rule. Write the squared quantity and its positivity condition before identifying any operator with area. |
| 13 | 2027-02-19 | At midpoint deliver the ladder proof or its exact failed lemma. For the area track require a written measurement law with provenance or switch to classifying ambiguous readings. |
| 14 | 2027-02-26 | Check orientation reversal: directed flux changes sign while the candidate area magnitude is preserved. Keep a transverse crossing and a miss as separate fixtures. |
| 15 | 2027-03-05 | Test exchange relabelling of carrier factors and a change of basis on the spin representation. State exactly which invariances follow for the surface reading. |
| 16 | 2027-03-12 | Challenge the week-one area pair with the strongest law found so far (10702-G). Test whether summing independent single crossings still allows both functions. Record the first distinguishing measurement or missing term. |
| 17 | 2027-03-19 | Try deriving an area-squared law from the independent flux norm and the piercing map. Mark the first equality that depends on external geometry. |
| 18 | 2027-03-26 | Determine whether positivity and that squared law uniquely select the nonnegative root. Use symbolic squared quantities until an ordered scalar extension is needed. |
| 19 | 2027-04-02 | Check j=0, 1/2, 1 and 3/2 against DER-12701. State the distinction between C and the stored `4C` in every test. |
| 20 | 2027-04-09 | Revisit DER-12710 with an arbitrary positive unit multiplier. Verify which dimensionless ratios survive and record the unmeasured scale. |
| 21 | 2027-04-16 | Formalize the combinatorial argument using existing ladder endpoints and integer tables. Add an exact Rust oracle built from subset flips independent of the formula. |
| 22 | 2027-04-23 | Mutate the index shift, orbit normalization and single-puncture condition independently. Require a named weight or crossing record to detect each error. |
| 23 | 2027-04-30 | Formalize the conditional measurement bridge, or construct two readings on the same retained crossing records and prove they disagree on a normalized ratio. |
| 24 | 2027-05-07 | Replay the narrow ladder tests and the new carrier proof. Record the domain, toolchain, declaration dependencies and each supplied measurement law. |
| 25 | 2027-05-14 | Have an independent reader infer the claimed observable from the piercing protocol alone. Record which ambiguity survives before handing them the Casimir calculation. |
| 26 | 2027-05-21 | Deliver separate verdicts for the coefficients and the area interpretation. Price the remaining geometry or calibration term and keep any experimental test distinct from a formal operator identity. |

## Six-month decision

Accept part A when its finite carrier yields the formula at every admissible weight. Accept part B when a justified surface readout forces the claimed dependence and its scale is declared. If two normalized readouts satisfy the available terms, attach both, their distinguishing spin, and the missing law. That outcome leaves a precise bridge for the next team.
