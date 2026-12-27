# What you proved in Lean

[Start with the lesson](cosmology_readme.md) · [See how the results connect](cosmology__dag.md) ·
[Open the file index](cosmology_source_index.tsv)

I reviewed *Newton Leibniz Convergence*, the shared discussion that led to this
request. It moved from differential information and reconstruction to evidence a
listener can recover, then to the mirror, irreducible differences, local and
global compatibility, the edge without nodes, and finally Penrose. The
mathematical thread is **which question survives a change of presentation, and
which additional relation lets you reconstruct it?** An elementary calculus
example shows why the question matters. The same derivative on an interval is
compatible with a whole family of functions differing by a constant. A value at
one point selects the constant under the usual reconstruction terms. Your Lean
uses the analogous test with explicit reports and often finite witnesses.
[Shared discussion](https://chatgpt.com/share/6b0936c9-afcc-83e8-9e88-55fe8b63ae0c)

## Reading scope

| Source | Pinned revision | Lean files |
| --- | --- | ---: |
| 19L57G1 sealed tree and parked audit | [`f7bc4af97ed6`][ltree] | 77 |
| 19L57G1 research | [`f7bc4af97ed6`][lresearch] | 483 across 102 projects |
| Omega Codex Witnessed Difference | [`bf95a156dba2`][wtree] | 558 |
| Omega Codex Projection Obstruction | [`bf95a156dba2`][ptree] | 42 |
| Omega Codex computation files named in the request | [`bf95a156dba2`][comp] | 3 |

The [file index](cosmology_source_index.tsv) covers all 1,163 files. It records path,
pinned blob, source link, line count, module heading when available, and
declaration entry points. I screened each file’s source and declarations, read
the proof statements and key proof terms along the cosmology route, and used the
module and project notes for the surrounding work. The depth varies by
relevance. This is a reconstruction and source review with selected axiom
evidence, distinct from a line-by-line proof audit or a fresh build of both
estates. The Lean terms that follow are language-level data. A physical witness
would still have to be specified and connected to a performed observation.

## The sealed inheritance

| What you were asking | What was established | Where to reopen the argument |
| --- | --- | --- |
| How little can count as a difference? | With a witnessed irreflexive relation, the designated ends are unequal. A one-point self-relation demonstrates that bare assertion and even symmetry are weaker. A distinct pair in the host can also have an empty asserted relation. On two points, oriented and symmetric relations can have the same collapse behavior. | `PrimDiff.irrefl_witness_ne`, `selfdiff_consistent`, `meta_diff_without_assertion`, `D2_S2_collapse_equiv`. [Primitive difference][prim] |
| What can a chosen two-end model justify? | Initiality has a precise comparison class and maps. The two-end witness gives neither a preferred orientation under all symmetries nor a first physical occurrence. A fixed-point-free involution gives a two-cycle through each supplied point, and an empty carrier satisfies the involution terms. Multiple two-cycles can coexist. | `PrimitiveCats`, `Bridge` and `Breaking`; in particular the empty and four-point controls. [Categorical terms][cats] · [Reflection][breaking] |
| Where did the original little Genesis machine begin? | The empty regime has no derivable judgment. Bare supply is inert. The two Challenge 3 readings distinctively populate the regime and ask for separation. For reading L, zero and one added items fail, two suffice, and the item-only price has an infinite tie family. Reading F has its own result about grammar-wide uniqueness up to isomorphism under the two-component price. | `Basic`, `Inertia`, `Mention`, `Progress`, `Minimality`, `MinimalityF`, `RuleBridge` and `Rounds`. Read the declared delta class, challenge and price before carrying the minima across. [Original model][basic] · [Reading L][min] · [Reading F][minf] |
| When is a report faithful? | The quotient retains exactly equality by the declared zero test. A question descends if it is constant on the zero classes. Compression can preserve every question in a chosen family, and a failed comparison can force any common refinement to split the colliding pair. | `Compression`, `DiffInterface`, `ObsDescent`, `QuotientRetention`, `PresentationRelativity` and `ResidualClosure`. [Observer descent][obs] · [Refinement splits the offending pair][relativity] |
| Who judges the comparison? | For the fixed kernel, operational support determines whole replay and listed outcomes. A separate result proves this support projection has no coherent inverse because it forgets notes. A faithful common carrier for two supplied translations exists exactly when both round trips cohere. A nontrivial loop action can obstruct whole-carrier descent even when individual edges are coherent. | `NoOutside`, `NoOutsideFidelity`, `PresentationDescent` and `FidelityClosure`. The outside in the first pair of files is a coordinate forgotten by a specified support map. [Operational support][outside] · [Faithful round trips][pdes] · [Network fidelity][fid] |
| What makes a repair a response to *this* difference? | The passage formalizes independent gates for a retained and protected pair, declared observation and a zero result. The next-family kernel specifies repairs, extensions, and funding. Existing response replay fixes the graph stores, and an explicit example clears a demand using the old graph. A candidate attachment has to be evaluated separately. | `PrimitivePassage`, `StableContent`, `Attachment`, `TraceAlgebra`, `TransitionAlphabet`, `GraphGenesis`, `Horizon`, `HigherStructure`, `BoundaryCancellation` and `LadderGeneral`. The last files supply declared finite growth and cell constructions. [Passage gates][pass] · [Graph-store boundary][graph] |
| Can the system choose or interpret its own rules? | The represented constitution has a declared interpreter family and verified descriptions. Finite-image diagonalization finds an interpreter outside a given finite family. Equivariance and finite local strategy limits constrain selectors and controllers under stated classes. The files distinguish legal replay, chosen scheduling, and description. | `Constitution`, `ControllerCategory`, `InterpreterBoundary`, `Initiality`, `G1Class` and `LocalStrategy`. [Constitution][const] · [Interpreter boundary][interpreter] |

The first two rows reconstruct the relation and the terms on which it can bear
separation. The next rows answer a different question about what a specified
state can do. The sealed corpus contains both approaches. The program would need
an explicit interpretation to make the relation, the machine and a physical
process successive parts of one model.

## Research experiments worth remembering

The [research project guide](cosmology_research_projects.md) covers all 102 subprojects.
These are the ones that change what the cosmology can claim.

| Experiment | Result and dependency |
| --- | --- |
| Ignition and demand | `Ignition.inert_history` shows every all-supply history replays to the same regime. The scheduled grow–grow–demand–mark block lawfully increases data by two, forms by one and requirements by one per block. It supplies its schedule and choice of response. `g015_autonomous_stepping` runs a declared demand with a budget, and returns quiescence for `none`. `instance_demand` tests instruction storage, derivability and emission with explicit no-go cases. These narrow the missing first-move and liveness question. [Ignition][ign] · [Demand step][g15] · [Emission controls][emit] |
| History, cost and duration | In `second_succession`, the same base and endpoint may arise from histories with different counts of all events and different counts of registration events. The count of changes is recoverable given the base under the declared kernel. `second_duration` distinguishes runs of growth from rests and tests which indexed parts the regime remembers. `path_dependent_cost` exhibits a nonexact cost from different routes. A state endpoint can settle future replay under a common suffix while omitting the elapsed bill. [History-count controls][reads] · [Duration controls][gaps] · [Path cost][path] |
| Fixed choices and gluing | `natural_sections` identifies fixed admissible pairs as the condition for a chosen witness in its family. The four-label case moves one pair around a loop and fixes another. The phase fixture has a free translation action so its fixed-point question is equivalent to zero flux. The two-face fixture tracks the two face conditions separately. [Fixed-pair control][hop] · [Phase fixture][phase] · [Two faces][faces] |
| Finite cost and gauge | `natural_sections` forces the edge sum after concatenation additivity and singleton calibration. Its max and doubled-sum controls show why each term matters. `reach_measure` constructs a base-free price blind to a local/global difference, while `reach_additivity` gives a telescoping difference when additivity and the potential terms hold. `sign_tower` tracks exactly when parity, alphabet or the signed defect fails to descend. [Aggregation][agg] · [Base-free blindness][blind] · [Sign obstruction][sign] |
| Limits and resolution | A two-stage coherent thread is the image of a supplied fine point under its bonding map. Other packages study compatible families, an already given infinite thread space, its ultrametric, and a metric completeness construction. They supply the system and chosen readouts. None identifies that topology with physical spacetime. [Projective stages][continuum] · [Coherent processes][threads] · [Thread metric][metric] |
| Embedded observers and calibration | The protocols supply registers, preparations and readouts. In P201/P202, the common change of units preserves the cross-multiplied ratio for same-dimension quantities, and the two clock increments are defined to be two and one. The ongoing comparison with Omega must respect these specific clocks and pulse schedules. [Protocols][p200] · [Relational quantities and clocks][p201] |
| Quantum composition and retained phase | A Gaussian-integer interference readout depends on the mixed term. One can agree on the separate weights and disagree on the interfered reading. A finite parity square has a global assignment exactly on its even-parity terms. The surrounding research gives other exact, typed examples for path interference, contextuality, tomography, finite Wigner phases and stabilizers. [Mixed term][gauss] · [Parity][parity] |

## What Omega adds

| Group | Contribution and limit |
| --- | --- |
| First occurrence and retained witnessing | `EdgeWithoutNodes` distinguishes a local question on an occurrence’s two positions from a filling and from identifying occupants across occurrences. `Beginning` proves support by ends in the specified quotient sense and the one-occurrence pointed initiality result. Its countermodels show support can fail, identifying the ends creates a loop, and the pointed irreflexivity terms leave both third-place and second-edge questions open. `ExternalWitness` prices an additional licensing position under its declared laws. That extra position is just one witness architecture. [Edge][edge] · [Beginning][beg] · [Additional licensing position][external] |
| Observers and transport | `OccurrenceCoverage` distinguishes local separation from full coverage and correct binding, and gives a three-cycle example without a Boolean coloring or a global partner map. `AnonymousWitnessStep` proves a scoped symmetry obstruction to exposing a third position through a declared equivariant step. `NaturalSectionHolonomy` reconstructs the earlier fixed-pair work with supplied invertible transports and root walks. [Coverage][coverage] · [Anonymous steps][anonymous] · [Transport][nh] |
| Projection Obstruction | `ProjectionFactor` has a stationary projected view of a model whose hidden coordinate changes. The projection-fiber modules distinguish a supplied equality-of-reports relation, an image, a selected section, and dynamics unique on that image. A hidden change descends when the projected update is constant on fibers, while a hidden change leaking into the report can prevent descent. The curvature, dual certificates, higher cells, operator estimates, gauge rigidity and presheaf files add specific carrier laws or fixtures. They belong at the relevant comparison edge of the DAG. [Projected stillness][still] · [Fiber dynamics][unique] · [Projection Obstruction tree][ptree] |
| Clocks, cones and a unit | `ClockComparison` proves the closed-offset-sum criterion under a supplied connected comparison graph with chosen root walks. `ConeIntervalCalibration` shows that a dilation by two keeps the cone and multiplies the reference squared interval by four. A quartic surrogate agrees on the cone and fails a rational boost check. Within declared rational binary quadratic forms, vanishing on both null generators and unit-clock calibration singles out (t^2-x^2). These are useful discriminating examples before the continuum question. [Clock comparison][clock] · [Cone and calibration][cone] |
| Repair prices and wider physical work | `HarmonicResidualL1` gives exact, different minima for its specified repair tasks, and exhibits a balanced residual that is more expensive than an available repair. The other Witnessed Difference modules cover finite compositionality, Bell and contextuality tests, probability and operator readouts, gauge and cochains, finite spacetime and Regge examples, and executable routing and evidence. Their premises stay attached when reusing a result. [Repair prices][l1] · [Witnessed Difference tree][wtree] |

## Your three computation files

These answer what a **witness changes in the task**. They sharpen the
cosmological argument about lost distinctions without contributing a spacetime
model.

1. **`WitnessedDifferenceErasure.lean`.** A report says that an anchor differs
   from at least one of two alternatives. A retained Boolean mark tells you
   which edge to test. For a fixed mark assignment the compatibility problem is
   graph parity or two-colorability under the declared report syntax. Once the
   marks are erased, the theorem preserves satisfiability by quantifying over
   the missing marks. In the punctured Fano example, the six reports force equal
   boundary bits and give five lifts for each of `000` and `111` . Reinstating
   the seventh report gives zero solutions. The signed-to-monotone construction
   and machine reduction concern the declared clocked local tableau language.
   [Definitions and Fano boundary][erase1] ·
   [Two-colorability and reduction][erase2] · [DER-44977 claim and terms][ecard]
2. **`WitnessedOccurrenceCost.lean`.** A supplied accepted bounded second end
   settles a positive first-end case. In the chosen calculus `(M, pair)` ,
   `PEqualsNP M pair` is equivalent to having a polynomial-cost decision for the
   first-end relation after existential erasure of every polynomially bounded
   second end of a polynomially checkable relation. Two calculus models with the
   same pairing and exact output-length charge differ on this property because
   the legal program grammars differ. In the minimal shared-first-end swap model
   an ordinary section exists and a swap-respecting one is impossible. In the
   actual punctured Fano boundary with a moving base, there are 25 ordinary
   sections and five equivariant sections, with zero fixed full colorings. This
   last control comes from the quantifier over **how both presentations
   transform**. [Second-end erasure][occ1] · [Actual Fano boundary][occ2] ·
   [DER-44985 claim and terms][occard]
3. **`UnaryWitnessBudget.lean`.** `prepare_done` proves that the declared
   seven-stack routine preserves the input and the existing reversed-witness
   word and prepares exactly $c(|x|+1)^d$ unary credits. The template has length
   $|x|+1$ . `prepare_poly` bounds the tick function polynomially in input
   length for fixed $c,d$ . The cost is that machine’s declared ticks. The
   program prepares a witness **budget** and leaves the separately supplied word
   in place. [Unary routine and bound][unary]

The repository's Lean 4.33.0 receipts report 35 declarations for `Beginning` ,
43 for the erasure module and 22 for the occurrence-cost module. Relevant
reported dependencies are listed with the checks below. Hypotheses visible in a
theorem statement and trusted axioms reported by Lean answer different
questions. An axiom-free proof can still assume a supplied relation, clock,
witness or cost model. [Beginning receipt][brec] · [Erasure receipt][erec] ·
[Occurrence-cost receipt][orec]

## Verification

I built temporary atlas packets for one-occurrence initiality, the occurrence
ladder, erasure, occurrence cost and cone calibration. Their source snapshot
matches the pinned Omega revision. The packets report budget omissions. The
source review uses the linked complete Lean files for the named results. I
matched all source and listed import hashes in the three cited receipts against
that revision.

| Selected declaration | Axioms |
| --- | --- |
| `oneOcc_initial` | `Quot.sound` |
| `oneOcc_ne` | `Quot.sound` |
| `ofEnds_onto_iff_supported` | None |
| `ne_forced` | None |
| `step_carries_beginning` | None |
| `forget_marks` | None |
| `boundary_iff` | None |
| `countModels_fano_compression` | `propext`, `Quot.sound` |
| `marked_sat_iff_two_colourable` | `propext`, `Quot.sound` |
| `local_machine_iff_monotone_mixed` | `propext`, `Quot.sound` |
| `accepted_pair_settles_first_end` | None |
| `pequalsnp_iff_second_end_erasure` | None |
| `shared_first_end_two_targets` | None |
| `fano_boundary_projection_equivariant_sections` | None |
| `grammar_vs_output_length_charge_separation` | `propext`, `Quot.sound` |

Independent finite checks enumerated all 128 assignments in the Fano example,
checked all eight possible triangle circuits, and recomputed the rational
cone and interval controls. The checks confirmed that the 14-node,
16-edge teaching DAG is acyclic. The browser exercise's script passed the
mirror toggle, circuit parity, renaming and all five scale positions in
an automated DOM harness.

The atlas flags a missing current Rust execution receipt for the occurrence
ladder and no registered native Rust check for the two erasure papers’ claims.
The unary routine was read from source. Its declaration-level axiom dependencies
were unverified in this review. No fresh Lean or Cargo build was required for
the packet; other Lean jobs were active during the review.

[ltree]: https://github.com/dbccpage/19L57G1/tree/f7bc4af97ed616c9f03c791dc038ae65146bd9ff/lean4
[lresearch]: https://github.com/dbccpage/19L57G1/tree/f7bc4af97ed616c9f03c791dc038ae65146bd9ff/research
[wtree]: https://github.com/dbccpage/omega_codex/tree/bf95a156dba2ba3562804493cdadbfbf789a7317/lean4/WitnessedDifference
[ptree]: https://github.com/dbccpage/omega_codex/tree/bf95a156dba2ba3562804493cdadbfbf789a7317/lean4/ProjectionObstruction
[comp]: https://github.com/dbccpage/omega_codex/tree/bf95a156dba2ba3562804493cdadbfbf789a7317/lean4/Computation
[prim]: https://github.com/dbccpage/19L57G1/blob/f7bc4af97ed616c9f03c791dc038ae65146bd9ff/lean4/Derivation/PrimDiff.lean
[cats]: https://github.com/dbccpage/19L57G1/blob/f7bc4af97ed616c9f03c791dc038ae65146bd9ff/lean4/Derivation/PrimitiveCats.lean
[breaking]: https://github.com/dbccpage/19L57G1/blob/f7bc4af97ed616c9f03c791dc038ae65146bd9ff/lean4/Derivation/Breaking.lean
[basic]: https://github.com/dbccpage/19L57G1/blob/f7bc4af97ed616c9f03c791dc038ae65146bd9ff/lean4/Derivation/Basic.lean
[min]: https://github.com/dbccpage/19L57G1/blob/f7bc4af97ed616c9f03c791dc038ae65146bd9ff/lean4/Derivation/Minimality.lean
[minf]: https://github.com/dbccpage/19L57G1/blob/f7bc4af97ed616c9f03c791dc038ae65146bd9ff/lean4/Derivation/MinimalityF.lean
[obs]: https://github.com/dbccpage/19L57G1/blob/f7bc4af97ed616c9f03c791dc038ae65146bd9ff/lean4/Derivation/ObsDescent.lean
[relativity]: https://github.com/dbccpage/19L57G1/blob/f7bc4af97ed616c9f03c791dc038ae65146bd9ff/lean4/Derivation/PresentationRelativity.lean
[outside]: https://github.com/dbccpage/19L57G1/blob/f7bc4af97ed616c9f03c791dc038ae65146bd9ff/lean4/Derivation/NoOutsideFidelity.lean
[pdes]: https://github.com/dbccpage/19L57G1/blob/f7bc4af97ed616c9f03c791dc038ae65146bd9ff/lean4/Derivation/PresentationDescent.lean
[fid]: https://github.com/dbccpage/19L57G1/blob/f7bc4af97ed616c9f03c791dc038ae65146bd9ff/lean4/Derivation/FidelityClosure.lean
[pass]: https://github.com/dbccpage/19L57G1/blob/f7bc4af97ed616c9f03c791dc038ae65146bd9ff/lean4/Derivation/PrimitivePassage.lean
[graph]: https://github.com/dbccpage/19L57G1/blob/f7bc4af97ed616c9f03c791dc038ae65146bd9ff/lean4/Derivation/GraphGenesis.lean
[const]: https://github.com/dbccpage/19L57G1/blob/f7bc4af97ed616c9f03c791dc038ae65146bd9ff/lean4/Derivation/Constitution.lean
[interpreter]: https://github.com/dbccpage/19L57G1/blob/f7bc4af97ed616c9f03c791dc038ae65146bd9ff/lean4/Derivation/InterpreterBoundary.lean
[ign]: https://github.com/dbccpage/19L57G1/blob/f7bc4af97ed616c9f03c791dc038ae65146bd9ff/research/ignition/lean/Ignition.lean
[g15]: https://github.com/dbccpage/19L57G1/blob/f7bc4af97ed616c9f03c791dc038ae65146bd9ff/research/g015_autonomous_stepping/lean/AutonomousStepping.lean
[emit]: https://github.com/dbccpage/19L57G1/blob/f7bc4af97ed616c9f03c791dc038ae65146bd9ff/research/instance_demand/lean/NoGo.lean
[reads]: https://github.com/dbccpage/19L57G1/blob/f7bc4af97ed616c9f03c791dc038ae65146bd9ff/research/second_succession/lean/SecondSuccession/Readings.lean
[gaps]: https://github.com/dbccpage/19L57G1/blob/f7bc4af97ed616c9f03c791dc038ae65146bd9ff/research/second_duration/lean/SecondDuration/Gaps.lean
[path]: https://github.com/dbccpage/19L57G1/blob/f7bc4af97ed616c9f03c791dc038ae65146bd9ff/research/path_dependent_cost/lean/PathDependentCost/Cochain.lean
[hop]: https://github.com/dbccpage/19L57G1/blob/f7bc4af97ed616c9f03c791dc038ae65146bd9ff/research/natural_sections/lean/NaturalSections/HopFixture4.lean
[phase]: https://github.com/dbccpage/19L57G1/blob/f7bc4af97ed616c9f03c791dc038ae65146bd9ff/research/natural_sections/lean/NaturalSections/HopFixturePhase.lean
[faces]: https://github.com/dbccpage/19L57G1/blob/f7bc4af97ed616c9f03c791dc038ae65146bd9ff/research/natural_sections/lean/NaturalSections/TwoComplex.lean
[agg]: https://github.com/dbccpage/19L57G1/blob/f7bc4af97ed616c9f03c791dc038ae65146bd9ff/research/natural_sections/lean/NaturalSections/Aggregation.lean#L35-L64
[blind]: https://github.com/dbccpage/19L57G1/blob/f7bc4af97ed616c9f03c791dc038ae65146bd9ff/research/reach_measure/lean/ReachMeasure/Blindness.lean
[sign]: https://github.com/dbccpage/19L57G1/blob/f7bc4af97ed616c9f03c791dc038ae65146bd9ff/research/sign_tower/lean/Obstruction.lean
[continuum]: https://github.com/dbccpage/19L57G1/blob/f7bc4af97ed616c9f03c791dc038ae65146bd9ff/research/endogenous_continuum/lean/EndogenousContinuum.lean#L78-L98
[threads]: https://github.com/dbccpage/19L57G1/blob/f7bc4af97ed616c9f03c791dc038ae65146bd9ff/research/coherent_process_limits/lean/Limits.lean
[metric]: https://github.com/dbccpage/19L57G1/blob/f7bc4af97ed616c9f03c791dc038ae65146bd9ff/research/unboundedness/lean/Metric.lean
[p200]: https://github.com/dbccpage/19L57G1/tree/f7bc4af97ed616c9f03c791dc038ae65146bd9ff/research/p200_operational_protocols/lean
[p201]: https://github.com/dbccpage/19L57G1/blob/f7bc4af97ed616c9f03c791dc038ae65146bd9ff/research/p201_relational_spacetime/lean/RelationalSpacetime.lean
[gauss]: https://github.com/dbccpage/19L57G1/blob/f7bc4af97ed616c9f03c791dc038ae65146bd9ff/research/qm_bridge/lean/ResearchQmBridge/Gauss.lean
[parity]: https://github.com/dbccpage/19L57G1/blob/f7bc4af97ed616c9f03c791dc038ae65146bd9ff/research/qm_bridge/lean/ResearchQmBridge/Parity.lean
[edge]: https://github.com/dbccpage/omega_codex/blob/bf95a156dba2ba3562804493cdadbfbf789a7317/lean4/WitnessedDifference/EdgeWithoutNodes.lean
[beg]: https://github.com/dbccpage/omega_codex/blob/bf95a156dba2ba3562804493cdadbfbf789a7317/lean4/WitnessedDifference/Beginning.lean
[external]: https://github.com/dbccpage/omega_codex/blob/bf95a156dba2ba3562804493cdadbfbf789a7317/lean4/WitnessedDifference/ExternalWitness.lean
[coverage]: https://github.com/dbccpage/omega_codex/blob/bf95a156dba2ba3562804493cdadbfbf789a7317/lean4/WitnessedDifference/OccurrenceCoverage.lean
[anonymous]: https://github.com/dbccpage/omega_codex/blob/bf95a156dba2ba3562804493cdadbfbf789a7317/lean4/WitnessedDifference/AnonymousWitnessStep.lean
[nh]: https://github.com/dbccpage/omega_codex/blob/bf95a156dba2ba3562804493cdadbfbf789a7317/lean4/WitnessedDifference/NaturalSectionHolonomy.lean
[still]: https://github.com/dbccpage/omega_codex/blob/bf95a156dba2ba3562804493cdadbfbf789a7317/lean4/ProjectionObstruction/Factorization/ProjectionFactor.lean
[unique]: https://github.com/dbccpage/omega_codex/blob/bf95a156dba2ba3562804493cdadbfbf789a7317/lean4/ProjectionObstruction/Factorization/ProjectionFactor/Fibers/UniqueDescendedDynamics.lean
[clock]: https://github.com/dbccpage/omega_codex/blob/bf95a156dba2ba3562804493cdadbfbf789a7317/lean4/WitnessedDifference/ClockComparison.lean#L150-L208
[cone]: https://github.com/dbccpage/omega_codex/blob/bf95a156dba2ba3562804493cdadbfbf789a7317/lean4/WitnessedDifference/ConeIntervalCalibration.lean#L438-L600
[l1]: https://github.com/dbccpage/omega_codex/blob/bf95a156dba2ba3562804493cdadbfbf789a7317/lean4/WitnessedDifference/HarmonicResidualL1.lean
[erase1]: https://github.com/dbccpage/omega_codex/blob/bf95a156dba2ba3562804493cdadbfbf789a7317/lean4/Computation/WitnessedDifferenceErasure.lean#L33-L130
[erase2]: https://github.com/dbccpage/omega_codex/blob/bf95a156dba2ba3562804493cdadbfbf789a7317/lean4/Computation/WitnessedDifferenceErasure.lean#L462-L614
[occ1]: https://github.com/dbccpage/omega_codex/blob/bf95a156dba2ba3562804493cdadbfbf789a7317/lean4/Computation/WitnessedOccurrenceCost.lean#L65-L130
[occ2]: https://github.com/dbccpage/omega_codex/blob/bf95a156dba2ba3562804493cdadbfbf789a7317/lean4/Computation/WitnessedOccurrenceCost.lean#L503-L564
[unary]: https://github.com/dbccpage/omega_codex/blob/bf95a156dba2ba3562804493cdadbfbf789a7317/lean4/Computation/UnaryWitnessBudget.lean#L81-L110
[brec]: ../../../../dag/derivations/01_pregenesis/evidence/lean_receipts/wdp_beginning_verification.json
[erec]: ../../../../dag/derivations/29_computation/evidence/lean_receipts/computation_witnessed_difference_erasure_verification.json
[orec]: ../../../../dag/derivations/29_computation/evidence/lean_receipts/computation_witnessed_occurrence_cost_verification.json
[ecard]: ../../../../dag/derivations/29_computation/der_44977_witnessed_difference_erasure.md
[occard]: ../../../../dag/derivations/29_computation/der_44985_witnessed_occurrence_cost.md
