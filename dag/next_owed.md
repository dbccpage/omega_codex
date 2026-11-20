# Next owed

Generated from `dag/derivation_dag.json` and `dag/codex_spine.json` by
`cargo run --offline --manifest-path code/rust/Cargo.toml -p checks_g03 --bin next_owed`.
Do not edit by hand; `next_owed --check` refuses a stale copy.

An open obligation is ready when every input node (derives, extends_to or
motivates_bridge) is DERIVED. Ready obligations do not depend on each other, so
each group below can be worked in parallel. The second wave becomes ready once
the first lands. Start at the top: the main line first, then the bands, then intake.

Open obligations: 2511. Ready now: 2153. Second wave: 1. Still blocked: 357.

| Group | Ready now | Second wave |
|---|---:|---:|
| R2 | 1 | 0 |
| R6 | 2 | 0 |
| R7 | 2 | 0 |
| B-GOV | 5 | 0 |
| B-AUDIT | 1 | 0 |
| B-BRANCH | 1 | 0 |
| NONE | 62 | 0 |
| B-INTAKE | 2079 | 1 |

## R2

| Node | Unblocks | Inputs | Title |
|---|---:|---:|---|
| OWE-200 | 0 | 5 | Host status of the pricing principles: whether excluded middle, Boolean comprehension, unique choice and uniqu… |

## R6

| Node | Unblocks | Inputs | Title |
|---|---:|---:|---|
| OWE-08 | 3 | 4 | Endogenous Sheet-Flip Holonomy Forcing and Ten-Stick Carrier Selection Beyond Minimal n = 3 (N19-N20) |
| OWE-350 | 0 | 2 | Untruncated Univalence for Finite Presentations in a Host with Univalent Identity Types, and Whether It Arises… |

## R7

| Node | Unblocks | Inputs | Title |
|---|---:|---:|---|
| OWE-51 | 0 | 4 | P versus NP relative to a Turing cost model: open |
| OWE-119 | 0 | 2 | Hardness of the search over an admitted family of presentations against the unpresented problem: open |

## B-GOV

| Node | Unblocks | Inputs | Title |
|---|---:|---:|---|
| OWE-11002 | 0 | 5 | Report descent as an engine gate: refuse or withhold 'same report, so same readout' unless the readout descend… |
| OWE-11000 | 0 | 4 | The Omega Engine emits its results as claims with terms and receipts and runs the DAG terms check before it re… |
| OWE-11004 | 0 | 2 | Any phenomenal reading of a tally or predicate: what would have to hold between the parties for it to count |
| OWE-121 | 0 | 1 | The Operational and Institutional Layer of Accountability: a No-Change Variant in a Running Proposal Type, Aut… |
| OWE-11003 | 0 | 1 | Reading a passage tally as elapsed time: the calibration, the twin sign and the rate law as stated terms |

## B-AUDIT

| Node | Unblocks | Inputs | Title |
|---|---:|---:|---|
| OWE-12 | 0 | 4 | Source-Level Bridge Between Prose WDP-CH01-D03 and Pinned Legacy Represented/Horizon (OQ-08) |

## B-BRANCH

| Node | Unblocks | Inputs | Title |
|---|---:|---:|---|
| OWE-117 | 1 | 1 | The External Witness (SelD) as an Admission of the Side Branch Only, and the Open Question It Raises: Whether … |

## NONE

| Node | Unblocks | Inputs | Title |
|---|---:|---:|---|
| OWE-5016 | 0 | 4 | Unrestated helpers of the nineteenth seed |
| OWE-5000 | 0 | 3 | Unrestated helpers of the base seed |
| OWE-5001 | 0 | 3 | Unrestated helpers of the second seed |
| OWE-5002 | 0 | 3 | Unrestated helpers of the third seed |
| OWE-5003 | 0 | 3 | Unrestated helpers of the fourth seed |
| OWE-5006 | 0 | 3 | Unrestated helpers of the seventh seed |
| OWE-5008 | 0 | 3 | Unrestated helpers of the ninth seed |
| OWE-5009 | 0 | 3 | Unrestated helpers of the tenth seed |
| OWE-5010 | 0 | 3 | Unrestated helpers of the eleventh seed |
| OWE-5011 | 0 | 3 | Unrestated helpers of the twelfth seed |
| OWE-5012 | 0 | 3 | Unrestated helpers of the thirteenth seed |
| OWE-5013 | 0 | 3 | Unrestated helpers of the fourteenth seed |
| OWE-5014 | 0 | 3 | Unrestated helpers of the fifteenth seed |
| OWE-5015 | 0 | 3 | Unrestated helpers of the eighteenth seed |
| OWE-5017 | 0 | 3 | Unrestated helpers of the twentieth seed |
| OWE-5018 | 0 | 3 | Unrestated helpers of the twentyfirst seed |
| OWE-5021 | 0 | 3 | Unrestated helpers of the twentyfourth seed |
| OWE-5022 | 0 | 3 | Unrestated helpers of the twentyfifth seed |
| OWE-5004 | 0 | 2 | Unrestated helpers of the fifth seed |
| OWE-5005 | 0 | 2 | Unrestated helpers of the sixth seed |
| OWE-5007 | 0 | 2 | Unrestated helpers of the eighth seed |
| OWE-5019 | 0 | 2 | Unrestated helpers of the twentysecond seed |
| OWE-5020 | 0 | 2 | Unrestated helpers of the twentythird seed |
| OWE-8111 | 0 | 2 | LGGR LP certificates for CF and N_min in Rust |
| OWE-8000 | 0 | 1 | Contextual fraction against half an L1 distance stays unreconstructed |
| OWE-8001 | 0 | 1 | Live-memory trials and native logs are host observations |
| OWE-8002 | 0 | 1 | Async and rewiring notes are not a transport law |
| OWE-8003 | 0 | 1 | Real Lipschitz envelopes and real simplex certificates stay unreconstructed |
| OWE-8004 | 0 | 1 | Paper 001 host trial logs are observations |
| OWE-8005 | 0 | 1 | Statistical readings of the fibre and query files stay owed |
| OWE-8006 | 0 | 1 | Variance and institutional hypotheses stay unformalized |
| OWE-8007 | 0 | 1 | Paper 002 host logs are observations |
| OWE-8008 | 0 | 1 | The choice-bearing image decoder stays unported |
| OWE-8009 | 0 | 1 | Operator bounds and continuum shadows stay unformalized |
| OWE-8010 | 0 | 1 | Paper 003 host logs are observations |
| OWE-8011 | 0 | 1 | Choice-bearing source proofs stay unported |
| OWE-8012 | 0 | 1 | Campaign, dating, and institutional prose stay unformalized |
| OWE-8013 | 0 | 1 | Host logs and the remaining search tables stay observations |
| OWE-8014 | 0 | 1 | The choice-bearing transport direction stays unported |
| OWE-8015 | 0 | 1 | Repair prose and pedagogy stay unformalized |

22 more ready in NONE.

## B-INTAKE

| Node | Unblocks | Inputs | Title |
|---|---:|---:|---|
| OWE-7325 | 0 | 2 | Open BQNF obligation on boundary exactness |
| OWE-7326 | 0 | 2 | Open BQNF obligation on boundary repair soundness |
| OWE-3001 | 0 | 1 | In C^3 with entries in Z[omega] (omega^2 = -1-omega), the computational basis together with the three … |
| OWE-3002 | 0 | 1 | d = 3 over Z[omega] (omega^2 = -1 - omega, conj(a + b omega) = (a - b) - b omega) |
| OWE-3003 | 0 | 1 | Let F be a finite field with 2 != 0, R a commutative domain with involution, and psi: F -> R a nontrivial … |
| OWE-3005 | 0 | 1 | d = 3 over Z[omega]: 4 mutually unbiased bases (12 stabilizer states) with /<u/v>/^2 = 1/3 across bases |
| OWE-3006 | 0 | 1 | QM_020 Theorem 2b: for real p > 1 the l^p power sum is strictly subadditive on vectors with overlapping … |
| OWE-3007 | 0 | 1 | QM_020 Theorem 6.1 as one statement: l^1 weights do not force the quadratic (Born) form |
| OWE-3008 | 0 | 1 | QM_020 Theorem 6.2: the Gleason route for dimension d >= 3 (frame functions are quadratic) |
| OWE-3009 | 0 | 1 | Discrete path interpolation: any multi-hole separating context yields a single-hole separating context … |
| OWE-3019 | 0 | 1 | Upstream (R): norm conservation on three sectors forces an additive (quadratic) readout … |
| OWE-3021 | 0 | 1 | Upstream (R): Q(sqrt2) Hadamard quadratic readout family and monotonicity squeeze selecting the quadratic … |
| OWE-3023 | 0 | 1 | Tsirelson bound (legacy CW form) |
| OWE-3024 | 0 | 1 | CF <= (160/17) N_min for n >= 64 |
| OWE-3025 | 0 | 1 | 48 LGGR rows shown at stated type in lean4/WitnessedDifference/LggrRecovery/Batch01/*.lean; no DAG node … |
| OWE-3026 | 0 | 1 | transStep_rename_fwd and transStep_image_total: a datum renaming carries every TransStep (impose pair into … |
| OWE-3027 | 0 | 1 | For every depth k>=1, /g(2^-k)/ <= 1/2 (shown for all k via halving_bound), so /L_{2^k} - 1/3/ <= … |
| OWE-3028 | 0 | 1 | The hint square (root interface into root+hint+context edge) is a pushout with a constructed mediator that … |
| OWE-3029 | 0 | 1 | The selected hint rewrite is a concrete DPO step: both squares commute and are pushouts (selected_hint_dpo). |
| OWE-3030 | 0 | 1 | Disjoint graft interchange: grafting at two distinct slots commutes, with the later slot shifted to k+m-1 … |
| OWE-3031 | 0 | 1 | Graft of explicit trees satisfies left and right unit laws with the identity tree (graft_left_unit, … |
| OWE-3032 | 0 | 1 | Nested graft associativity at slot i+j: (f ∘_i g) ∘_{i+j} h = f ∘_i (g ∘_j h) for explicit trees … |
| OWE-3033 | 0 | 1 | Disjoint splice interchange: splicing at two distinct slots in either order agrees (splice_disjoint). |
| OWE-3034 | 0 | 1 | Nested splice associativity: splicing into a spliced slot equals splicing the composite (splice_nested), … |
| OWE-3035 | 0 | 1 | Graft is equivariant: acting on the outer or inner tree commutes with graft up to the induced block … |

2054 more ready in B-INTAKE.
