# DER-9165 · Boundary-preserving gluing of the Bell fragments

## Supplied inputs and claim boundary

The inputs are those of [DER-9161](../bell_fragment_boundary/README.md): four binary variables, uniform singles, integers d>0 and 0≤p≤d, isotropic correlations p/d,p/d,p/d,-p/d, and a candidate shared B0/B1 table (1+(t/d)b0b1)/4 admitted as a reconstruction interface. DER-9161 shows that a common t exists exactly when 2p≤d, and records the gap: "The bridge does not construct a four-bit joint preserving an arbitrary specified feasible t." This node fills that gap. No phase, physical selection rule or quantum realization is derived.

## Gluing two local distributions

Let P0(a0,b0,b1) and P1(a1,b0,b1) be nonnegative and normalized with the same (b0,b1) marginal M. Put W=P0·P1/M where M(b0,b1)>0 and W=0 where M(b0,b1)=0. Summing over a1 gives P0·M/M=P0. Where M=0, nonnegativity forces every P0 and P1 cell on that (b0,b1) to vanish, so both marginal identities hold without division. The total is one. Conversely, any W with both triple marginals, even signed, gives each side's (b0,b1) marginal as the same sum of W. So equal shared marginals are necessary and sufficient. W is not unique: adding a multiple of a0a1 on one (b0,b1) cell keeps both triple marginals.

## Specialization to DER-9161

The explicit DER-9161 fragments at scale 8d are d+p·a0(b0+b1)+t·b0b1 and d+p·a1(b0-b1)+t·b0b1. On b0=b1 the second does not depend on a1; on b0≠b1 the first does not depend on a0. So the division cancels and

w_t(z) = d + p·chsh(z) + t·b0b1 at scale 16d,

which is DER-9159's signed section plus t times the b0b1 character. It has the isotropic report, its B0B1 moment is 16t, and each triple marginal is twice the corresponding fragment. It is nonnegative exactly when 2p-d ≤ t ≤ d-2p. Conversely, two pointwise facets, a0(b0+b1)-b0b1 ≤ 1 and a1(b0-b1)+b0b1 ≤ 1, bound the B0B1 moment of every nonnegative joint with the isotropic report. Hence, for each t separately, both fragments accept t exactly when a nonnegative four-bit joint with the isotropic report keeps that t.

The Lean statements hold for all integers d and t with p≥0. On the probability range the feasible set is exactly [2p-d, d-2p]. The M=0 branch arises only at t=±d, which is feasible only at p=0.

## Exact Lean and Rust correspondence

[Atlas claim](../../../../atlas/documentation/claims_and_dag/atlas_claim_ledger.md#der-9165) · [DAG DER-9165](../../../derivation_dag.json) · [Lean module](../../../../fm/lean/Math/WitnessedDifference/BellFragmentGluing.lean) · [Lean receipt](evidence/lean.json) · [Rust check](../../../../code/rust/checks/checks_g09/tests/test_bell_fragment_gluing.rs).

| Lean theorem | Exact scope |
| --- | --- |
| `glued_report` | `report (glued d p t) = isotropicReport d p` for all integers |
| `glued_boundary` | the B0B1 moment of `glued d p t` is 16t |
| `glued_nonneg_iff` | for p≥0: `glued d p t` is nonnegative iff 2p-d ≤ t ≤ d-2p |
| `boundary_bounds` | the two facet inequalities for every nonnegative weight list |
| `boundary_preserving_joint` | for p≥0: a nonnegative joint with the isotropic report and B0B1 moment 16t exists iff 2p-d ≤ t ≤ d-2p |
| `fragments_iff_boundary_preserving_joint` | for p≥0: `FirstFragment d p t ∧ SecondFragment d p t` iff such a joint exists |
| `frag_first_reports`, `frag_second_reports` | the explicit fragments satisfy DER-9160's `FullReports` used by DER-9161 |
| `glued_marginals` | every cell of each triple marginal of the joint is twice the fragment cell |

All nine theorems use no axioms beyond `propext` and `Quot.sound`. The Rust target computes W=P0·P1/M cell by cell as an exact fraction, with the M=0 branch, on all 524 (d,p,t) with d≤8. On the 164 feasible cases it equals w_t exactly, and it checks the total, singles, all four correlations and the B0B1 moment of w_t on every case. It also glues arbitrary nonnegative fragment witnesses whose free triple moments a·b0·b1 range over [-d,d], and checks nonnegativity and both triple marginals by cross-multiplication. The Lean gluing statement concerns the explicit fragments; the general division construction above is a written proof with this finite replay.
