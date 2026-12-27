# DER-9161 · Shared-boundary feasibility for isotropic Bell fragments

The [current Alpha Result 002](sources/alpha_codex_result_002.md) proposes a two-fragment example in which separate feasibility loses the information needed for gluing. Its [source manifest](sources/manifest.json) records the original notebook and excerpt hashes. This slice checks just that example, using [DER-9160](../noisy_triangle_marginals/README.md) and [DER-9159](../signed_bell_reconstruction/README.md). It does not import Alpha's cosmological interpretation, information-causality argument, or proposed universal quotient.

## Supplied inputs and intended result

Supply four binary variables A0,A1,B0,B1, uniform single marginals, a positive integer d and 0 ≤ p ≤ d. The four context correlations are p/d,p/d,p/d,-p/d. Admit the candidate shared B0/B1 table (1+(t/d)b0*b1)/4 as a reconstruction interface. Its joint observability is not assumed. The first triple is (A0,B0,B1); the second is (A1,B0,B1). Neither a byte receipt nor a bare occurrence supplies these variables, their probabilistic interpretation, or this interface.

Write c=p/d and r=t/d. A complementary pair of assignments has the same three mismatch bits. The triangle criterion applied to mismatch numerators (d-p,d-t,d-p), respectively (d-p,d-t,d+p), at denominator 2d yields the exact boundary intervals

R0=[2c-1,1], R1=[-1,1-2c].

Their intersection is nonempty exactly when 2p ≤ d; t=0 witnesses the feasible case. DER-9159 identifies precisely the same condition for existence of a nonnegative four-bit joint realizing the four supplied contexts. This is an equivalence of existence statements. The bridge does not construct a four-bit joint preserving an arbitrary specified feasible t, and the integer formalization does not encode all real probability measures.

For accepted t, the eight explicit triple weights are (d+p*a*(b0±b1)+t*b0*b1)/(8d). Their total is one, their singles are uniform, and their three full pair tables have the stated correlations. The Lean proof obtains existence through DER-9160's integer construction at total 8d; the independent Rust reconstruction checks these explicit weights and every pair-table cell. Any rational c,r can be expressed with a common positive denominator; the formal statements themselves are integer scaled.

At c=3/5 the intervals [1/5,1] and [-1,-1/5] are disjoint even though both triples are separately feasible and all four original pair tables have full support. Keeping only the two success bits identifies this example with the compatible c=1/5 example. Keeping the boundary relations preserves the distinction needed for this gluing query. This is not a general minimality theorem for all observation languages. The obstruction here is positivity of a common assignment model; it is not missing relative phase.

## Exact formal and executable links

[Atlas claim](../../../../atlas/documentation/claims_and_dag/atlas_claim_ledger.md#der-9161) · [DAG DER-9161](../../../derivation_dag.json) · [Lean module](../../../../fm/lean/Math/WitnessedDifference/BellFragmentBoundary.lean) · [Source-bound receipt](evidence/lean.json).

The namespace is WitnessedDifference.BellFragmentBoundary. Its five checked statements are:

| Lean theorem | Exact scope |
| --- | --- |
| first_fragment_interval | For integer d,p,t and p ≥ 0, FirstFragment d p t iff 2p-d ≤ t ≤ d. |
| second_fragment_interval | Under the same hypothesis, SecondFragment d p t iff -d ≤ t ≤ d-2p. |
| common_boundary_iff | For integer d,p with p ≥ 0, a common integer t exists iff 2p ≤ d. |
| common_boundary_iff_positive_joint | Additionally d > 0: common integer t exists iff a nonnegative four-bit joint has the isotropic report at scale 16d. |
| separate_feasibility_loses_compatibility | FirstFragment 5 3 5 and SecondFragment 5 3 (-5), but no common t. |

The axiom dependencies of all five are propext and Quot.sound; no Classical.choice or additional axioms. The interval lemmas are stronger integer statements than the normalized-probability interpretation, which requires d>0 and 0≤p≤d.

The [direct Rust test](../../../../code/rust/checks/checks_g09/tests/test_bell_fragment_boundary.rs) enumerates complementary three-bit assignment masses at total 4d independently of the interval formula. The domain d=1..6, p=0..d, t=-d..d contains 251 triples and two fragment comparisons each: **502 comparisons**. Accepted cases check the total, all three singles, all three correlations and all twelve pair cells of the explicit joint. It also checks 27 overlap decisions and the full-support negative control.

The [LP test](../../../../code/rust/checks/checks_g03/tests/test_bell_fragment_boundary_lp.rs) uses [cf_negative_mass](../../../../code/rust/checks/checks_g03/cf_negative_mass.rs) to solve the full sixteen-assignment signed-joint problem on the same 27 (d,p) tables with exact rational arithmetic. It independently verifies primal and dual certificates, checks that zero optimal negative mass agrees with boundary overlap, and checks the optimal mass max(0,(2p-d)/(2d)). Passing finite checks does not replace the quantified Lean statements.

## Replay and remaining boundaries

The [validation record](validation.json) binds the checked sources and records the successful full Lake build, required Rust workspace build and path-scoped gates, all three new Rust tests, and 169 catalogue regressions. [Rust output](evidence/execution/rust.txt), [catalogue output](evidence/execution/catalogue_checks.txt), and the [283-paper audit](evidence/execution/derivation_audit.txt) are retained. The latter still lists its 28 pre-existing missing-oracle gaps. No full Rust workspace test run or TFQM build is claimed. Historical receipts remain unchanged; only the two active Unpointed relocation receipts received the new Lakefile digest and passed their associated gates.

Run from the repo root:

~~~text
lake build
cargo run --offline --locked --manifest-path code/rust/Cargo.toml -p checks_g02 --bin check_primitive_difference -- --module WitnessedDifference.BellFragmentBoundary --verify-receipt
cargo test --offline --locked --manifest-path code/rust/Cargo.toml -p checks_g09 -p checks_g03 --test test_bell_fragment_boundary --test test_bell_fragment_boundary_lp
cargo run --offline --locked --manifest-path code/rust/Cargo.toml -p checks_g03 --bin validate_derivation_dag
cargo run --offline --locked --manifest-path code/rust/Cargo.toml -p checks_g05 --bin audit_wdp_derivation_papers
~~~

OWE-05 remains OPEN_PROOF_OBLIGATION and IMG-03 remains PLANNED_STAGE. Recovering relative phase still requires a supplied phase-sensitive readout and its calibrated relation to the state, as in DER-173 and DER-195. No new continuum, action, quantum, relativity, or primitive-occurrence derivation is claimed. The [separate Gemini source review](../evidence/action_projection_research/gemini_alpha_2026_11_16/README.md) evaluates further proposals; its model outputs are research evidence rather than proofs.
