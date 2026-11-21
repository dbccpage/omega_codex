# Next owed

Generated from `dag/derivation_dag.json` and `dag/codex_spine.json` by
`cargo run --offline --manifest-path code/rust/Cargo.toml -p checks_g03 --bin next_owed`.
Do not edit by hand; `next_owed --check` refuses a stale copy.

An open obligation is ready when every input node (derives, extends_to or
motivates_bridge) is DERIVED. Ready obligations do not depend on each other, so
each group below can be worked in parallel. The second wave becomes ready once
the first lands. Start at the top: the main line first, then the bands, then intake.

Open obligations: 2390. Ready now: 2032. Second wave: 1. Still blocked: 357.

| Group | Ready now | Second wave |
|---|---:|---:|
| R2 | 1 | 0 |
| R6 | 2 | 0 |
| R7 | 1 | 0 |
| B-GOV | 5 | 0 |
| B-AUDIT | 1 | 0 |
| B-BRANCH | 1 | 0 |
| NONE | 62 | 0 |
| B-INTAKE | 1959 | 1 |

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
| OWE-3003 | 0 | 2 | Let F be a finite field with 2 != 0, R a commutative domain with involution, and psi: F -> R a nontrivial … |
| OWE-3006 | 0 | 2 | QM_020 Theorem 2b: for real p > 1 the l^p power sum is strictly subadditive on vectors with overlapping … |
| OWE-3019 | 0 | 2 | Upstream (R): norm conservation on three sectors forces an additive (quadratic) readout … |
| OWE-3021 | 0 | 2 | Upstream (R): Q(sqrt2) Hadamard quadratic readout family and monotonicity squeeze selecting the quadratic … |
| OWE-3023 | 0 | 2 | Tsirelson bound (legacy CW form) |
| OWE-3024 | 0 | 2 | CF <= (160/17) N_min for n >= 64 |
| OWE-3042 | 0 | 2 | Bianchi identity D_a F_a = 0 in an all-degree parity DGA |
| OWE-3043 | 0 | 2 | D_a^2 x = F_a x - x F_a in an all-degree parity DGA |
| OWE-3044 | 0 | 2 | Alternating sum of internal deletions squares to zero |
| OWE-3045 | 0 | 2 | Graded Leibniz rule for b with respect to the overlapping cup |
| OWE-3046 | 0 | 2 | Incidence differential b satisfies b o b = 0 |
| OWE-3047 | 0 | 2 | Covariant differential D = b + [a,-] squares to commutator with curvature F = b a + a cup a |
| OWE-3048 | 0 | 2 | Overlapping cup on incidence cochains is associative |
| OWE-3049 | 0 | 2 | Strict-chain incidence cochains of any poset: b^2 = 0 |
| OWE-3050 | 0 | 2 | Covariant square law on poset incidence cochains |
| OWE-3051 | 0 | 2 | Graded Leibniz for strict-chain incidence cochains of any poset |
| OWE-3052 | 0 | 2 | Graded Leibniz for heterogeneous cochains |
| OWE-3053 | 0 | 2 | b^2 = 0 for heterogeneous endpoint-Hom cochains |
| OWE-3054 | 0 | 2 | Covariant square law D^2 = [F,-] for heterogeneous cochains |
| OWE-3055 | 0 | 2 | CAR 4-site ring Trotter response matrix G over 8M labels has signature (4M, 1, 4M-1) for M=1..4 (not PSD); … |
| OWE-3056 | 0 | 2 | Any trace-zero Hermitian Y with //Y//_1 <= //X//_1 is reached from X != 0 by an explicit … |
| OWE-3058 | 0 | 2 | Stabilizer distance from commuting Pauli generators computed by search with logical witness: [[9,1,3]], … |
| OWE-3059 | 0 | 2 | Gradient descent under vertex push-forward: T(dg)(a,b) = m_b s_a - m_a s_b; every gradient maps to a … |
| OWE-3061 | 0 | 2 | Two-valued function 'third coordinate odd' on rational rays (box side 5) sums to 1 on every orthogonal … |
| OWE-3062 | 0 | 2 | Peres 33 rays: 72 orthogonal pairs, 16 triads, no Kochen-Specker 0/1 colouring |

1934 more ready in B-INTAKE.
