# Requested derivations

The DAG discharges 31 obligations and records eight supplied host or interpretation terms. Each row links to the argument and identifies its scope.

| ID | DAG status | Result and evidence |
| --- | --- | --- |
| OWE-52 | Discharged | Exact clocked tableau-to-CNF correspondence and polynomial clause bound. [Computation](computation.md) |
| OWE-24 | Discharged | Initial E1/HALT declaration under finite run-prefix inclusion at the shared genesis readings. [Computation](computation.md) |
| OWE-53 | Discharged | CNF reduces to 3-colouring and MAX-CUT, with exact edge counts and composition with the tableau. [Computation](computation.md) |
| OWE-54 | Discharged | Clocked binary tape cost model with composition, polynomial pairing, clean first projection, witness-preserving maps and a guard enforcing the polynomial witness bound. [Computation](computation.md) |
| OWE-55 | Discharged | The pinned finite-state M0 satisfies the four interpreter premises for Kleene-computable deciders in the external Mathlib host. [Computation](computation.md) |
| OWE-57 | Discharged | Pinned compiler theorems transport the complete terminal configuration and the core decoder reads every binary output from its padded main track. [Computation](computation.md) |
| OWE-62 | Discharged | Both standard class equivalences are checked for uniform state-accepting binary Turing machines, with arbitrary terminal tape and head position. [Computation](computation.md) |
| OWE-63 | Discharged | No Mathlib partial-recursive code decides normal-form reach on all finite words of this fixed machine. The explicit finite word numbering is injective. [Computation](computation.md) |
| OWE-10900 | Discharged | Every reachable instance of the zero-deletion rule has a certificate within a quadratic bit bound. [Computation](computation.md) |
| OWE-9030 | Discharged | Sign-piece characterization, universal cactus criterion and integer spanning-forest minimizer. General proof with LP duality and executable Rust. [Repair](repair.md) |
| OWE-4378 | Discharged | Every dependency list passing the superkey check passes the superkey-or-prime check. [Geometry](geometry.md) |
| OWE-7109 | Discharged | Irreflexivity forces distinct endpoints in DER-01. [Geometry](geometry.md) |
| OWE-7115 | Discharged | Equal event histories replay identically from every common state. [Geometry](geometry.md) |
| OWE-3022 | Discharged | Integer and rational forest potentials. The original no-return-walk handoff also replays under Lean 4.33.0. [Repair](repair.md) |
| OWE-49 | Discharged | One characteristic-five domain carries compatible primitive roots of every dyadic order. [Algebra](algebra.md) |
| OWE-10200 | Discharged | Typed cyclotomic, real-quadratic, rational and dyadic maps, with precise root-lifting terms and DER-41/118/600 readout transport. [Algebra](algebra.md) |
| OWE-61 | Discharged | Exact Bloch distance and Pauli square, with the rational product and reciprocal decay bounds. [Geometry](geometry.md) |
| OWE-10302 | Discharged | Lean checks the linear classification and the natural pair bijection for named marks that retain their origin after mixing. [Readout](readout.md) |
| OWE-10301 | Supplied term | IMG-03 supplies quarter-turn invariance, fulfilling the stated alternative. DER-12410 retains the term on its isotropic readout. [Readout](readout.md) |
| OWE-10304 | Supplied term | The inner-split route and its necessity countermodel are recorded. [Readout](readout.md) |
| OWE-10305 | Supplied term | Finite outcome normalization and additivity are explicit terms on IMG-03. [Readout](readout.md) |
| OWE-10306 | Supplied term | Coprime counting is a supplied choice of absolute calibration. [Readout](readout.md) |
| OWE-10307 | Supplied term | The shared one-mark protocol fixes the absolute counting unit. [Readout](readout.md) |
| OWE-10308 | Supplied term | Ratio-only observation and its positive-denominator domain are recorded. [Readout](readout.md) |
| OWE-10309 | Supplied term | Physical units and the positive conversion per counted mark are explicit host terms on IMG-03. [Readout](readout.md) |
| OWE-10310 | Supplied term | Inner-slot sign reversal and inner-axis exchange are explicit terms on IMG-03. [Readout](readout.md) |
| OWE-60 | Discharged | Exact rational-complex gate model and telescoping operator-error bound with rational certificates. [Computation](computation.md) |
| OWE-9502 | Discharged | Unique orbit parameterization at each prime. Six orbits at p=3, twelve at p=5, 480 of 90,000 five-site profiles in core Lean, and the exact seven-site reversal. [Geometry](geometry.md) |
| OWE-9000 | Discharged | Split binary coordinates, explicit row encodings, annihilator row and branching recurrence checked. [Algebra](algebra.md) |
| OWE-9500 | Discharged | Odd-prime converse via cyclotomic histogram rigidity and the cited planar-function theorem. [Geometry](geometry.md) |
| OWE-10303 | Discharged | Core Lean proves the equivalence at every order N≥2, the forced multiplier and common PSD form, including H4 and H8. [Algebra](algebra.md) |
| OWE-09 | Discharged | The provisionally selected elementary-edit clock yields cycle prices 2 and 3 and uniquely recovers weights (1,1). [Readout](readout.md) |
| OWE-10706 | Discharged | Eight-child box subdivision with a volume invariant at every dyadic level. [Geometry](geometry.md) |
| OWE-10701 | Discharged | Real Euclidean tetrahedron first variation and the exact open-block counterterm. The existing core angle bridge is conditional. [Geometry](geometry.md) |
| OWE-58 | Discharged | All-prime face-mismatch reductions, rational LP certificate and MAX-CUT obstruction for unrestricted integer two-complexes. [Computation](computation.md) |
| OWE-9301 | Discharged | Two-sided bound for the minimum integer shift against the oriented complete-graph objective. [Repair](repair.md) |
| OWE-204 | Discharged | Lean checks the real derivative bridge, default component derivatives and mean-value witnesses on every subinterval. Unrestricted clipping has a counterexample. [Algebra](algebra.md) |
| OWE-50 | Discharged | The axis energy observable has sharp trapezoid curvature budget 2 at every positive grid size. [Geometry](geometry.md) |
| OWE-8109 | Discharged | Dual obstruction to exact repair and sharp midpoint minimax on arbitrary finite rational fibres. [Repair](repair.md) |

The 40 core Lean modules in this batch have 428 checked theorems. Each JSON receipt binds the source, its imports and the dependencies of each theorem. Three additional Lean modules check 26 declarations for real analysis and computability against pinned dependencies. [External verification](external_hosts.md)

The forest handoff was checked separately from its preserved source tree. The Rust integration tests exercise finite graph repair, rational circuits, prime orbits and the seven-site reversal. [Rust checks](../../../../code/rust/src/checks/checks_g07/tests/test_obligation_derivations.rs)
