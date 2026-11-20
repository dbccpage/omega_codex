# Claim ledger: The fermion sign on finite graphs

Version 0.1.0, 2026-11-17. One row per claim of the paper. Tags as in the paper. "Record" is the derivation-graph node; evidence paths are in [references.md](references.md).

| Id | Section | Claim (narrowest true scope) | Tag | Record | Evidence |
| --- | --- | --- | --- | --- | --- |
| FSG-01 | 1 | Exterior-algebra creation and interior annihilation satisfy the CAR on $N$ admitted modes | Derived (prose) | FSP-CAR-EXTERIOR-FOCK | prose |
| FSG-02 | 1 | The CAR do not fix the Hamiltonian ($0$, free hopping, Hubbard are distinct) | Derived (prose) | FSP-CAR-DYNAMICS-NONUNIQUE | prose, 2-site matrix by hand |
| FSG-03 | 2 | Hop sign = product of the two Jordan–Wigner parities, all $2^6$ states and ordered pairs of 6 modes | Witnessed | FSP-JORDAN-WIGNER-HOP-SIGN | Rust test |
| FSG-04 | 2 | Signed path series for $\operatorname{Tr}e^{-\beta H}$; closed-term sign is $(-1)^{\sum\varepsilon}$ | Derived (prose) | FSP-SIGNED-HOPPING-PATH-SERIES | prose |
| FSG-05 | 2 | $\langle\mathrm{Sign}\rangle=Z/Z_{\mathrm{abs}}=e^{-\beta N\Delta f}$ as a definition | Supplied | FSP-AVERAGE-SIGN-DEFINITION | definition |
| FSG-06 | 2 | Independent-sample bound $M_s\ge(1-s^2)/(\epsilon^2s^2)$; 10,194 at $s=19/27$, $\epsilon=1\%$ | Derived (prose); number Witnessed | FSP-SIGN-ESTIMATOR-VARIANCE | prose; `small.sample_bound` |
| FSG-07 | 3 | Diagonal gauge exists iff every configuration cycle is even (general: balance theorem) | Supplied (general); Derived (one 3-cycle) | FSP-COBORDISM-INTRINSIC-SIGN (cites the 3-cycle lemmas) | Lean `SignedTriangleSwitching` |
| FSG-08 | 3 | Switching normal form on a fixed labelled graph with spanning forest; $2^{\lvert E\rvert-\lvert V\rvert+c}$ classes | Derived | FSP-SWITCHING-NORMAL-FORM | Lean `SwitchingNormalForm` (rechecked) |
| FSG-09 | 3 | Occupation-basis gauge table: chain yes; ring (2,1) and (2,2) no; star (1,1) yes; star (2,1) no, odd cycle length 6 | Witnessed | FSP-HUBBARD-PROTECTED-REPRESENTATIONS (source sentences); new replay | `gauge.*` |
| FSG-10 | 3 | Rational quotient normal form is sound, idempotent, complete; not an ℓ¹ minimizer | Derived (prose); 3 laws Derived for span(1,2) | FSP-RATIONAL-QUOTIENT-NORMAL-FORM | Lean `NormalFormLaws` (rechecked) |
| FSG-11 | 4.1 | A sign-reversing map permuting a finite list cancels its signed sum | Derived (new) | FSP-INVOLUTION-PAIR-CANCELLATION | Lean `FermionSignOrbits.involution_sum_zero` |
| FSG-12 | 4.1 | One pair cancels; no fixed point; $+2-1-1$; observable doublet | Derived | FSP-INVOLUTION-PAIR-CANCELLATION | Lean `MeronClusterInvolution`, `MeronCharacter` (rechecked) |
| FSG-13 | 4.2 | Orbit sum is 0 with a meron, $2^k$ without (unit weight) | Derived | FSP-MERON-CHARACTER-CANCELLATION | Lean `MeronCharacter` (rechecked) |
| FSG-14 | 4.2 | Sum over a finite list of graphs with natural weights equals the meron-free sum and is nonnegative | Derived (new), conditional on equal orbit weights and the character law | FSP-MERON-CHARACTER-CANCELLATION | Lean `FermionSignOrbits.meron_reduction`, `signed_sum_nonneg` |
| FSG-15 | 4.2 | Four-site fixture: 256, 1,296, 192, 57 (384 / 192), 199, character law on all, $Z=912$ by reduction and by transfer trace | Witnessed | FSP-MERON-CHARACTER-CANCELLATION (fixture in the archived meron paper) | `meron.*` |
| FSG-16 | 4.3 | Free triangle: 27 paths, 6 negative of weight 8/27, positives 4/9 and 1; spectrum $\{-1,-1,2\}$ | Witnessed | FSP-FREE-TRIANGLE-REPRESENTATION | Rust test |
| FSG-17 | 4.3 | Disjoint weight spectra exclude a weight-preserving sign-reversing involution | Derived | FSP-FREE-TRIANGLE-REPRESENTATION | Lean `FrustratedSpectrumObstruction` (rechecked) |
| FSG-18 | 4.3 | Ring: 32 negative paths matched to equal-weight positives on weight fibres | Witnessed | FSP-GIN-EQUAL-WEIGHT-PAIRING | Rust test |
| FSG-19 | 5 | Half-filled bipartite: $\det T=1$, $\eta T\eta=T^{-1}$, $d_\downarrow=d_\uparrow/\det P_\uparrow$, weight $\ge0$ | Derived (prose); last step Derived (proof checker, relation as hypothesis) | FSP-HUBBARD-PROTECTED-REPRESENTATIONS | Lean `FermionSignHubbardProtected` (not rerun) |
| FSG-20 | 5 | Same, on all 256 fields of the 4-ring, 2 slices, $r=3/2,h=2,z=1$ | Witnessed | same | `aux.kinetic_det_one`, `aux.half_filled_*` |
| FSG-21 | 5 | Attractive: $P_\uparrow=P_\downarrow$ on any graph; weight $\ge0$; all 64 triangle fields have $d_\uparrow=d_\downarrow$ | Derived (prose); Witnessed (instance) | same | `aux.attractive_equal_spins` |
| FSG-22 | 5 | Negative fields: ring $z=2$ mask 15721 and triangle $z=1$ mask 1281 have $d_\uparrow>0>d_\downarrow$ | Witnessed (recomputed from the model; the proof checker holds stored values) | same | `aux.doped_ring_witness`, `aux.triangle_witness` |
| FSG-23 | 6 | The involution-or-NP-hard dichotomy is false as stated | Refuted | FSP-MASTER-DICHOTOMY-REFUTED | FSG-16, FSG-17, FSG-12 |
| FSG-24 | 6 | Troyer–Wiese reduction for the frustrated $\sigma^x\sigma^x$ family | Supplied | FSP-TROYER-WIESE-REDUCTION | literature |
| FSG-25 | 6 | No efficient sampler follows from anything here | Open | FSP-EFFICIENT-SAMPLING-OBLIGATIONS | — |
| FSG-26 | 6 | Fugacity circle identity at half filling | Derived (algebra); route Supplied (literature) | none (not a record) | 2026-11-14 notes |
| FSG-27 | 6 | Real-rootedness of the grand partition zeros fails on larger clusters; cluster expansion fails at a Fermi surface | Numerical (floating point), not a witness | none | 2026-11-14 notes |
| FSG-28 | 7 | The 25 lattice-field and topological records, tags as in the table | as recorded | see references.md | as recorded |

## Questions for the author

1. FSP-HINGE-LINEON-SIGN-CLAIM is recorded as COMPUTATIONALLY_CHECKED, while its own statement says no fermionic model, path expansion or sign computation exists. The paper reports only what is in hand (one-hinge order and collision lemmas). Should the record be narrowed to those lemmas or its status lowered?
2. FSG-26 and FSG-27 have no record in the derivation graph. Should they get records, or stay as notes?
