# Regge Walk antibodies and operads — kept file (AuthorityEffect: None)

Compiled 2027-01-01 by review of every recorded response in
`experiments/sg0/regge_walk/` (Expedition I RW-001–RW-030 and Expedition II
RW-031–RW-040) and `experiments/sg0/research_logs/`, under the commission
in `experiments/weekend_cleanup/two_ships.md` (PR #1966; the planning file
is deleted by the PR that lands this file).

**Status fence.** Nothing in this file is host-verified mathematics.
Expedition I is host-unverified throughout (the walk's consolidated report
states none of its claims is checked by code). Expedition II carries a
recorded checker status of EXECUTED_PASS for all ten steps, with evaluator
caveats and mostly pending host receipts — see the review antibody
*Checker-Weakness-Flags-In-Eval-Only* below. Statuses are the walk's and
the review's, not new verification. ANA-200 registers the novel items at
REPORTED in its claim ledger §15.3.

**Already in the tree, not duplicated here:** the antibody
`ABX-LEDGER-GROUP-NOTATION-001` (`antibody_abx_ledger_group_notation_v1.md`,
with its scan-only checker `antibody_ledger_group_notation.py`).

---

## Part A — Antibodies

- Antibodies mined by Regge Walk Expedition I (RW-001–RW-030) — AuthorityEffect: None

- Source: experiments/sg0/regge_walk/summary.json `antibodies`. Scope-limited; none checked by code; none universal

## AB-RW: Holonomy-Is-Not-Curvature

- from: RW-001
- scope: Comparison-only records possessing closed-cycle sums but no face, transport structure, metric, or connection.
- open_obligations: Formalize the minimal face/connection structure required before any curvature claim is legitimate.

## AB-RW: Holonomy-Filling-Quotient-Not-Curvature

- from: RW-002
- scope: Comparison records with closed cycles, optional formal faces, gauge-like vertex shifts, subdivision refinements, and coefficient quotients, but no metric or geometric structure.
- open_obligations: Check multi-face shared-edge cases, formalize when a separate 2-transport is required, and prevent physical-gauge interpretations of finite characters.

## AB-RW: RawReduction-May-Erase-PrimitiveHolonomy

- from: RW-003
- scope: Finite directed graphs with additive Z-comparisons whose nonzero loop image is dZ and whose reduction modulus m shares a factor with d.
- open_obligations: Classify all gcd(d,m)>1 cases, test composite moduli, and state behavior when the image is zero.

## AB-RW: Single-Occurrence-Flip-Breaks-d2-Zero

- from: RW-004
- scope: Formal directed cell complexes in which one directed edge occurs in several oriented face boundaries and additive signs are used.
- open_obligations: Systematize the distinction among global edge-coordinate reversal, full face-orientation reversal, and compensating sign changes that preserve partial_1 partial_2=0.

## AB-RW: RawMod-m-Exactness-Can-Hide-PrimitiveClass

- from: RW-005
- scope: Finite graphs with additive integer cochain values whose loop image is dZ and whose reduction modulus shares a factor with d, compared against formal face boundaries that are multiples of cycles.
- open_obligations: Composite moduli and partial gcd factors, zero loop image, and interaction with multiple independent face boundaries.

## AB-RW: Rank-Alone-Does-Not-Determine-Quotient

- from: RW-006
- scope: Finite integer matrices mapping into a free lattice, especially face-boundary maps into ker partial_1 with possible non-saturated images.
- open_obligations: Pair with explicit Smith or determinantal-divisor certification; classify when additional columns change only torsion versus also saturation or kernel.

## AB-RW: FaceDefectGcd-Not-Saturation-Or-SNF

- from: RW-007
- scope: Integer face complexes with a Z-cochain and raw or primitive face defects; prevents inference of image index, saturation, or homology from the gcd of face defects.
- open_obligations: Determine additional invariants needed to reconstruct image saturation and test composite-modulus face defects without relying on defect gcd.

## AB-RW: Edgewise-Divisibility-Is-Not-Cycle-Invariant-Under-Subdivision

- from: RW-008
- scope: Additive Z cochains on formal directed graphs where an edge shared by multiple faces is replaced by signed directed segments.
- open_obligations: Classify all integer signed splits preserving edgewise divisibility by d and distinguish intermediate vertex potentials from invariant cycle data under repeated subdivisions.

## AB-RW: Edgewise-Divisibility-Is-Lift-Dependent

- from: RW-009
- scope: Connected directed graphs with additive Z-comparisons whose cycle sums are divisible by d, especially after signed subdivision and vertex-coboundary changes.
- open_obligations: Specify when a canonical tree/lift is intended, distinguish chosen-lift from orbit-existence claims, and test broken faces where coboundary shifts do not cancel.

## AB-RW: FaceDuplication-Preserves-Image-Lattice

- from: RW-010
- scope: Finite integer chain complexes where a cell is represented by a column of partial_2 and is duplicated without scaling or changing entries.
- open_obligations: Interactions with a nonzero partial_3, restrictions to specified modular subrings, and weighted or scaled copies that are not literal duplicates.

## AB-RW: JointBreak-Does-Not-Factor-Into-PerFace-Data

- from: RW-011
- scope: Simultaneous broken faces in an additive chain/cochain framework where one graph coboundary acts on the summed chain.
- open_obligations: Determine a general composition rule only if simultaneous breaks of three or more faces expose further non-factorable cases; do not generalize beyond additive Z-valued records.

## AB-RW: Edgewise-Divisibility-Is-Not-Cycle-Normalization

- from: RW-012
- scope: Subdivided additive cochains whose edge values may be divided by a global divisor, with sum-preserving lifts and possible broken boundaries.
- open_obligations: Classify other divisors and repeated subdivisions; determine when h shares factors with the divisor and how intermediate potentials affect naive quotient orbit definitions.

## AB-RW: Subdivision-Division-Not-Edgewise-or-Orbit-Scaled

- from: RW-013
- scope: Additive cochain records where a common divisor of total comparisons labels an evaluation quotient but individual integral subdivision lifts need not share that divisor.
- open_obligations: Classify divisors other than 6 and interactions with simultaneous subdivision of several edges.

## AB-RW: RepeatedEqualSixthSplit-NotIntegral

- from: RW-014
- scope: Broken integer-valued edges with values 12 or 18 under two successive equal six-way subdivisions.
- open_obligations: Classify arbitrary divisors d, uneven repeated subdivisions, simultaneous subdivision of three or more edges, and any positivity or divisibility constraints.

## AB-RW: SegmentLocalizedReversal-Is-Not-WholePath-Evaluation

- from: RW-015
- scope: Broken edges or paths subdivided into integral segments where a reversal may occur on one segment.
- open_obligations: Determine whether positivity bounds ever restrict the full residue orbit modulo m beyond the quotient by gcd(h,m).

## AB-RW: CancelPair-Retains-Proper-GCD

- from: RW-016
- scope: Records where two breaks reverse both paired edge occurrences of the same face and axis.
- open_obligations: Check whether cancellation pairs can affect higher-cell relations or H2 multiplicities without altering H1/gcd invariants.

## AB-RW: EightBreakThreeAxis-NeedsAtLeastNineTerms

- from: RW-017
- scope: Strict subset-gcd-avoiding classes with eight single-occurrence breaks, h>1, all three D-coordinates nonzero, and |m_i|<=8.
- open_obligations: Cases with h=1, with relaxations of subset-gcd avoidance, with removable cancellations admitted, or with recorded coefficients exceeding magnitude 8.

## AB-RW: SmithForm-Does-Not-Determine-Augmented-Torsion

- from: RW-018
- scope: Integer presentations whose cokernel torsion is quotiented by newly recorded columns; bare Smith invariants alone are insufficient.
- open_obligations: Always record the full residue functional for each added column, not merely the un-augmented Smith form.

## AB-RW: Bare-Base-SNF-Does-Not-Fix-Augmented-Quotient

- from: RW-019
- scope: Adding columns to an integer presentation when only the SNF of the base matrix is retained; includes cyclic cokernel cases.
- open_obligations: Determine and record the minimal additional invariant (left-unimodular class data or augmented SNF) needed, and test noncyclic cases only when required.

## AB-RW: Scalar-Gcd-Cannot-Detect-Noncyclic-Augmentation

- from: RW-020
- scope: Finite abelian cokernel presentations with noncyclic base SNF and appended columns, where only column sums or a single entry gcd are available.
- open_obligations: Replace scalar tests by class vectors or determinantal-divisor/SNF computation in all higher-rank cases; classify when cyclic specialization legitimately reduces to scalar gcd.

## AB-RW: CoordinateSum-And-EntryGcd-Not-Cokernel-Invariant

- from: RW-021
- scope: Augmented abelian relation matrices where scalar column sums or global entry gcd are proposed as sufficient data.
- open_obligations: Do not generalize beyond abelian presentations without a separately witnessed composition law; use vector residues or full SNF.

## AB-RW: RawDiagonalResidues-Not-InvariantFactorCoordinates

- from: RW-022
- scope: Diagonal integer bases not in divisibility-chain form, such as diag(2,3,6), or other non-SNF ambient coordinates with appended columns.
- open_obligations: Extend audit to non-diagonal and rank-deficient bases, and keep the left ambient transformation on appended columns distinct from right generator changes of the base columns.

## AB-RW: Paired-Ambient-Basis-Not-Single-Appended-Inverse

- from: RW-023
- scope: Augmented integer presentations [D|C] under U in GL_m(Z), especially when col(D) is not U-stable.
- open_obligations: Characterize exactly when L+Zc and L+Z(U^{-1}c) generate the same subgroup or merely isomorphic cokernels, and extend the criterion to multiple appended columns.

## AB-RW: AbstractCokernelIsomorphism-Is-Not-Ambient-Subgroup-Equality

- from: RW-024
- scope: Quotients of Z^m by embedded subgroups generated after fixing D and appending one or more columns.
- open_obligations: Classify embedded subgroups with isomorphic cokernels in higher rank and with torsion; do not conflate equality with isomorphism in later rounds.

## AB-RW: BaseSNFAlone-Is-Not-Enough-For-AugmentedCokernel

- from: RW-024
- scope: Augmentation of a fixed integer matrix D by specified integer columns, especially rank-deficient D.
- open_obligations: Determine exact Aut(G)-invariant special cases where the warning does not apply.

## AB-RW: PairedRowAction-Is-Not-FixedD-Covariance

- from: RW-024
- scope: Comparisons of [D|C], [UD|UC], and [D|U^-1 C] under U in GL_m(Z).
- open_obligations: Keep ambient subgroup equality distinct from cokernel isomorphism under U when U does not preserve L.

## AB-RW: Same-Cokernel-Type-Not-Same-ResidueSubgroup

- from: RW-025
- scope: Augmented integer matrices where U^-1 acts on appended columns while the base lattice is held fixed.
- open_obligations: Determine when isomorphism type plus subgroup order forces subgroup equality; find sharp criteria beyond U-stability.

## AB-RW: Base-SNF-Alone-Not-Augmented-Cokernel

- from: RW-025
- scope: Comparisons of same abstract base cokernel type with different sublattice embeddings or different appended residue positions.
- open_obligations: Characterize minimal additional residue data needed for every finite abelian base type and for bases with free summands.

## AB-RW: Characteristic-Alone-Not-Enough

- from: RW-025
- scope: Finite abelian groups and appended subgroups guaranteed only to be Aut(G)-invariant.
- open_obligations: Classify cases where size/type of a characteristic subgroup does force the quotient type.

## AB-RW: Subgroup-Order-Alone-Not-Enough

- from: RW-025
- scope: Non-elementary finite abelian groups and noncyclic free parts.
- open_obligations: Give exact order-plus-type criteria across all finite abelian p-groups.

## AB-RW: Order-Exponent-Type-Can-Fail-To-Determine-Quotient

- from: RW-026
- scope: Fixed finite abelian group G and Aut-invariant subgroups H, even when H has the same abstract type.
- open_obligations: Determine the minimal general obstruction for all finite abelian groups and for p odd.

## AB-RW: ResidueOrderGcd-Not-Quotient-Data

- from: RW-026
- scope: Appended column sets C in a finite presentation [D|C], with residue orders in coker(D).
- open_obligations: Test whether equal column-count and residue-order moments of higher order can still separate quotient types.

## AB-RW: SaturationIndex-Not-Torsion-Type

- from: RW-026
- scope: G=Z^r plus finite torsion; H with image K and finite intersection F.
- open_obligations: Find intrinsic conditions on the lift classes beyond prime-coprimality.

## AB-RW: ResidueOrder-GCD-Not-Quotient-Type

- from: RW-027
- scope: Diagonal D and column residues in Z^s/D where column counts, individual residue orders, gcd, or generated subgroup order agree.
- open_obligations: Determine minimal complete residue-subgroup data; extend to rank-deficient D and mixed-prime saturation.

## AB-RW: Characteristic-Type-Not-Unique-p2

- from: RW-027
- scope: Finite abelian 2-groups containing the proved diagonal family H_c=<2^c e1+2^{b-1}e2> with b<=c<=a-2, and the verified (4,2,1) family.
- open_obligations: Complete classification beyond the inspected types; determine whether noncyclic same-type characteristic pairs occur.

## AB-RW: Certification-Is-Meta-Check

- from: RW-027
- scope: Audits of already declared claims and finite symbolic records.
- open_obligations: Test whether any future certification operation requires an object not expressible by R1/R2; keep unresolved refutations separate from moves.

## AB-RW: ScalarOrderGcdNotEnoughForResidueEmbedding

- from: RW-028
- scope: Abelian quotients by generated residue subgroups in groups with nontrivial p-filtration.
- open_obligations: Test higher-rank multi-generator residues where individual profiles may need simultaneous intersection data.

## AB-RW: UniquePartNeedsGapForTwist

- from: RW-028
- scope: 2-primary characteristic-subgroup comparisons using the socle-twist construction.
- open_obligations: Verify scope beyond total exponent 8 before claiming a universal characteristic-subgroup theorem.

## AB-RW: ExtensionOrbitNotMiddleGroupType

- from: RW-028
- scope: Abelian extension records with fixed A and B and filtered Aut equivalence.
- open_obligations: Classify all rank-one A coincidence cases and determine whether rank>=2 adds new coincidences.

## AB-RW: SameTypeVocabularyAmbiguity

- from: RW-028
- scope: Discussions comparing characteristic subgroups or quotient types.
- open_obligations: Always state which of the three equalities is intended.

## AB-RW: Individual-Profile-Addition-Is-Not-Joint

- from: RW-029
- scope: Residue-generated subgroups when more than one residue is present.
- open_obligations: Determine the minimal joint data needed when residue multiplicity varies.

## AB-RW: Abstract-Intersection-Type-Is-Not-RankDef-Embedding

- from: RW-029
- scope: Rank-deficient diagonal presentations with a free part.
- open_obligations: Classify all free-saturation invariants needed for arbitrary free rank.

## AB-RW: Characteristic-Subgroup-Type-Does-Not-Fix-Embedding

- from: RW-029
- scope: Finite 2-primary abelian groups with nonregular characteristic subgroups.
- open_obligations: Record embedded characteristic pairs rather than subgroup types alone.

## AB-RW: TorsionOnlyProfile-Erases-FreePosition

- from: RW-030
- scope: Finitely generated abelian groups with both free and torsion summands.
- open_obligations: Classify the minimal free-rank and free-filtration data needed for every number of free summands.

## AB-RW: Exceptional-Cyclic-H-Closure-Check

- from: RW-030
- scope: Types (7,1), (5,3), (4,2,1,1) only.
- open_obligations: Prove a general classification for larger exceptional types rather than extrapolating from these three.

```

---

## A.2 The in-tree antibody (summary)

### 2.3 Already in the tree: ABX-LEDGER-GROUP-NOTATION-001

File `regge_walk/antibody_abx_ledger_group_notation_v1.md` (status: CANDIDATE + scan-only check `antibody_ledger_group_notation.py`, not a gate). Pattern rejected: a compressed ledger writing an abelian group as bare `Z<n>`, collapsing Z/n (cyclic) and Z^n (free). Observed instance RW-006: claim text 'H2 is 0,0,Z,Z^3', 'H1 is … Z/3+Z' vs ledger line `H1=Z6/Z4/0/Z3+Z; H2=0/0/Z/Z3`. Rule: ledger lines may write only `Z/n`, `Z^n`, `Z`, or a claim reference. Scan over RW-001–030 flags 7 rounds (RW-005, 006, 007, 020, 023, 027, 030); only RW-006, RW-007, RW-030 are truly ambiguous (`claims_disagree_on_form: true`).

---

## A.3 Expedition II directive antibodies (prescribed, not findings)

### 2.4 Expedition II directive antibodies (prescribed by the operator in `expedition_ii/directive.md` §VI — requirements, not findings)

- **AB-BASIN** — Detect repeated refinement of an unchanged representation without satisfaction of a previously unsatisfied demand. Route to structural exploration. Do not declare mathematical impossibility merely because search stagnated.
- **AB-NOVELTY** — Reject structural novelty claims when the proposed construction is equivalent to an already admitted construction under the relevant comparison maps.
- **AB-IMPORT** — Detect imported structures presented as derived structures.
- **AB-DEMAND-DRIFT** — Reject branch comparisons that silently change the original demand.
- **AB-FAKE-ESCAPE** — Reject claims of basin escape unsupported by a separating witness.
- **AB-NECESSITY** — Reject claims that a successful construction is necessary merely because it succeeds.
- **AB-UNDERDETERMINATION** — Require explicit examination of inequivalent realizations satisfying the same observations.
- **AB-UNIFICATION** — Reject claims of unification unsupported by simultaneous demand preservation.

---

# Antibodies from review of Regge Walk RW-001–RW-040 — AuthorityEffect: None

## AB-REVIEW: Scalar-Summary-Substitution (meta-pattern)
- pattern: A scalar summary of a presentation (SNF of the base alone, gcd of defects, coordinate sum, entry gcd, residue orders/gcd, subgroup order, exponent, abstract type) is treated as if it determined an augmented/embedded/quotient object. This single basin generates at least 15 of the 45 Expedition I antibodies.
- citations: RW-006 (Rank-Alone), RW-007 (FaceDefectGcd), RW-018 (SmithForm-Does-Not-Determine-Augmented-Torsion), RW-019 (Bare-Base-SNF), RW-020 (Scalar-Gcd), RW-021 (CoordinateSum-And-EntryGcd), RW-024 (BaseSNFAlone; Same-Cokernel-Type), RW-025 (Characteristic-Alone; Subgroup-Order-Alone), RW-026 (Order-Exponent-Type; ResidueOrderGcd), RW-027 (ResidueOrder-GCD), RW-028 (ScalarOrderGcd), RW-029 (Individual-Profile-Addition), RW-030 (TorsionOnlyProfile). Rule: refuse any claim of the form 'scalar X determines object Y' unless X is the full residue subgroup / augmented SNF / determinantal-divisor data.

## AB-REVIEW: Self-Graded-Move-Class
- pattern: The model assigns its own R1/R2 move-class labels under a definition it chose; the resulting 18 ambiguous / 12 neither split is then at risk of being read as a test of R1/R2 exhaustiveness. It is not an independent test (consolidated report, R1/R2 section).
- citations: RW-001–RW-030 throughout; explicitly unresolved at RW-003, RW-013, RW-017, RW-027. Rule: move-class labels are model self-reports; an exhaustiveness claim requires an independent grading definition.

## AB-REVIEW: Basin-Drift-By-Ledger-Carry
- pattern: A prompt-carry loop that only feeds back a compressed ledger rewards local refinement of the current layer and never introduces a new carrier/demand: Expedition I entered integral homology at RW-004 and never left it, ending in pure finite-abelian-group classification (RW-018–RW-030). Expedition II's directive names this itself: the first 30 walks 'remained predominantly within a homological and finite-abelian refinement basin'.
- citations: RW-004–RW-030 (drift); directive.md §I (diagnosis). Rule (AB-BASIN operational form): if N consecutive rounds introduce no new demand and no new carrier, stop and force a separating-witness demand q(s)=q(t), d(s)!=d(t).

## AB-REVIEW: Ledger-Compression-Loses-The-Data
- pattern: Free-text ledger compression silently drops the data later rounds need: (i) bare Z<n> collapses Z/n vs Z^n (RW-006, carried into RW-007/RW-008 prompts); (ii) numeric data c1..c8 and E are referenced by ledger lines but never carried as values, so a seven-break evaluation stays permanently UNRESOLVED.
- citations: RW-006/RW-007 (notation); RW-016, RW-017, RW-018, RW-019, RW-020, RW-023, RW-025, RW-030 (c1..c8/E unresolved). Rule: carry ledger items as typed structured data (group constructors, numeric values), never as free-text lines — the consolidated report's own 'next test' 2.

## AB-REVIEW: Necessity-From-Success
- pattern: A branch is recorded as justified because its separating witness succeeds, while necessity/minimality is simultaneously recorded OPEN. Reading the verdict without the OPEN flag promotes a sufficient construction into a necessary one (directive AB-NECESSITY).
- citations: RW-031, RW-032, RW-033, RW-034, RW-038, RW-040 (all B_justified with 'necessity OPEN'); RW-035/RW-037 (evaluator: general claims 'rely on visible finite arguments beyond small checked cases'). Rule: quote verdict and necessity status together, always.

## AB-REVIEW: Unexecuted-Formalization-Beside-Executed-Checker
- pattern: A step ships an `unexecuted.lean` file next to an EXECUTED_PASS checker receipt; the Lean file was never run and must not be cited as formalization evidence (directive §VIII: 'Never label an unexecuted Lean file CHECKED').
- citations: RW-036 (unexecuted.lean, verdict A_suffices), RW-038 (unexecuted.lean, verdict B_justified). Rule: Lean status for RW-031–RW-040 is UNEXECUTED unless a host Lean receipt exists; none is recorded in summary.json.

## AB-REVIEW: Checker-Weakness-Flags-In-Eval-Only
- pattern: Evaluator criticisms that weaken a step's receipt live only inside eval text, not in the headline checker field: weak/redundant checks (RW-031: 'C5/C3 are weak or redundant; C6 proved, C7 open, C8 assumed'), hardcoded witness data (RW-034: 'some data are hardcoded'), host receipt still pending (RW-031–RW-034, RW-038, RW-039, RW-040 summaries).
- citations: RW-031, RW-034, RW-035 ('checker is nontrivial and host-passed' — the exception), RW-040 ('checker pending host' in main summary vs EXECUTED_PASS in eval). Rule: a step's evidence class is the weakest of {checker field, eval caveats, host-receipt status}.

## AB-REVIEW: Holonomy-Promoted-To-Curvature (standing refusal, reaffirmed)
- pattern: Nonzero closed-loop sum / holonomy is named geometric or local curvature without a face-supported, localized, compositional residual. The walk itself refuses this in every round where it arises; Expedition II RW-034 supplies the positive separation (bouquet: nonzero loop holonomy, trivial declared faces).
- citations: RW-001, RW-002 (antibodies Holonomy-Is-Not-Curvature, Holonomy-Filling-Quotient-Not-Curvature); RW-034 (separating witness). Keep as a standing antibody; do not retire it because RW-034 defines a face-word residual — that residual is explicitly 'No geometric curvature' in the same summary.

## AB-REVIEW: Imported-Structure-Named-As-Derived (standing refusal, reaffirmed)
- pattern: A group action is called a derived gauge theory, a graph distance a physical metric, a signed measure or complex representation quantum mechanics, a named structure a derivation. Expedition II was designed around this refusal and its positive results stay negative on exactly these points.
- citations: RW-035 (no physical gauge derived), RW-036 (bilinear/signature/connection/tensor 'not licensed'), RW-037 (no geometry/gauge), RW-038 (complex/QM 'unnecessary' — a non-necessity result, not a QM derivation).

## AB-REVIEW: Vocabulary-Collision-On-'Same-Type'
- pattern: 'Same type' is used for three different equalities (abstract isomorphism type, Aut-orbit, embedded subgroup equality) and conclusions silently switch between them.
- citations: Named by the walk itself at RW-028 (SameTypeVocabularyAmbiguity: 'Always state which of the three equalities is intended'); instances RW-024, RW-025, RW-027, RW-029. Rule: every comparison claim must name its equality: type / orbit / embedded.

```

---

# Part B — Operads

# Operads mined by Regge Walk Expedition I (RW-001–RW-030) — AuthorityEffect: None

# Source: experiments/sg0/regge_walk/summary.json `operads`. Scope-limited; none universal

## OP-RW: LoopDefect

- from: RW-001
- scope: Finite connected directed graphs with abelian comparison values, reversal and concatenation, tested for exact potential representation.
- open_obligations: Generalize to multiple independent cycles, torsion-valued comparisons, and nonabelian composition only if such composition is later introduced.

## OP-RW: TransportBoundaryDefect

- from: RW-002
- scope: Finite directed graphs with additive abelian 1-cochains, formal reversal, concatenation, sum-preserving subdivision, and optional oriented 2-cell boundary incidences; separates unfilled-loop holonomy
- open_obligations: Extend to multiple independent cycles and faces, shared boundaries, torsion coefficients, gcd normalization of loop values, and nonabelian composition only if later introduced.

## OP-RW: PrimitiveCellularDefect

- from: RW-003
- scope: Finite connected directed graphs with Z-valued additive 1-cochains, formal oriented 2-cell boundaries, shared edges, and sum-preserving subdivision; separates cycle evaluation, image subgroup gcd, pri
- open_obligations: Multiple faces with boundary relations and nonzero H2, zero image, torsion coefficients, orientation changes, and nonabelian composition only if a concrete failure demands it.

## OP-RW: MultiFaceBoundaryKernelDefect

- from: RW-004
- scope: Finite connected directed formal 2-complexes with Z-valued additive 1-cochains, oriented face boundaries satisfying partial_1 partial_2=0, possible redundant faces, integral kernel of partial_2, and f
- open_obligations: Non-saturated face-boundary images and torsion in H1, multiple independent 2-cycles, nonzero H1, higher cells, and nonabelian composition only after a witnessed additive failure.

## OP-RW: NonSaturatedFaceDefect

- from: RW-005
- scope: Finite connected directed formal 2-complexes with Z-valued additive 1-cochains and face boundaries that are integer multiples of cycles; tracks image saturation, integral H1 torsion, formal 2-cycles,
- open_obligations: Multiple independent cycles and face relations, higher-index sublattices, composite moduli, compensating edge-orientation changes, and zero cycle images; nonabelian data only after a concrete failure.

## OP-RW: MultiGeneratorFaceLattice

- from: RW-006
- scope: Finite connected directed graphs with abelian Z-valued 1-cochains and formal 2-cell attachments whose boundaries lie in ker partial_1; computes cycle-basis matrices, Smith data, saturation, H1/H2, raw
- open_obligations: Test cycle rank above two, higher composite Smith interactions, arbitrary torsion products, compensating multi-edge reversals, and subdivisions of several shared edges; extend beyond abelian compositi

## OP-RW: RankThreeCompositeLatticeDefect

- from: RW-007
- scope: Finite connected directed graphs with a free rank-three cycle basis and Z-valued additive 1-cochains, supporting integer face-relation matrices, SNF, H2, saturation, and raw/primitive face defects.
- open_obligations: Generalize to arbitrary rank; classify shared-edge compensated reversals; compare multiple moduli and non-saturated lattice additions; test whether primitive normalization can be edgewise integer afte

## OP-RW: FaceAttachmentCohomologyAudit

- from: RW-008
- scope: Finite connected directed graphs with Z-valued additive 1-cochains and formal directed 2-cell boundaries expressed in a cycle basis; ordered face attachments, duplicates, signed face reversals, and si
- open_obligations: Higher cells, torsion-valued coefficients, multiple subdivisions, non-saturated images after selective face deletion, and nonabelian composition only if later required.

## OP-RW: BrokenFaceCoboundaryOrbit

- from: RW-009
- scope: Finite connected directed graphs with Z-valued additive 1-cochains, formal faces whose lifted boundaries may fail closure, and evaluation modulo m under all integer vertex coboundaries.
- open_obligations: Multiple broken coefficients on distinct edges, simultaneous vertex boundaries, composite moduli beyond the tested list, torsion-valued comparisons, and refinement/face-deletion compatibility.

## OP-RW: BrokenBoundaryCoboundaryOrbit

- from: RW-010
- scope: Finite directed Z-chain complexes with paired closed graph edges, formal 2-cell columns, arbitrary single- or multi-edge sign flips, vertex coboundary action, raw evaluation, and reduction modulo m.
- open_obligations: Multiple independently broken faces, cancellation between defects on shared edges, localized breaks after subdivision, torsion-valued comparisons, and higher-cell differentials.

## OP-RW: SimultaneousBreakOrbit

- from: RW-011
- scope: Finite directed graphs with integer additive 1-cochains and formal oriented 2-faces mapped to cycles, under simultaneous single-occurrence edge sign flips of two or more faces; returns the joint verte
- open_obligations: Test three or more simultaneous breaks, breaks on zero entries, subdivision compatibility, and canonical or lift-relative primitive normalization of the joint orbit.

## OP-RW: TripleBreakJointOrbit

- from: RW-012
- scope: Finite directed graph presentations with additive Z-valued comparisons, duplicated a_i/b_i cycle pairs, and three or more single-occurrence face sign breaks.
- open_obligations: Extend to four or more breaks, repeated occurrences, breaks on zero coefficients across multiple axes, composite torsion, and nonabelian composition only if introduced.

## OP-RW: BrokenBoundaryOrbitSubdivision

- from: RW-013
- scope: Finite connected three-loop oriented graphs with Z-valued additive 1-cochains, formal face columns, single-occurrence sign breaks, boundary gcd orbit E+hZ, and sum-preserving path subdivision.
- open_obligations: Extend beyond three cycle axes, to repeated breaks on one face, to nonabelian composition only if introduced, and to other subdivision divisors; prove scope boundaries.

## OP-RW: MultiBreakBoundaryOrbit

- from: RW-014
- scope: Finite connected directed graphs with abelian Z-valued comparison cochains, formal faces with paired-edge boundaries, single-occurrence breaks, total boundary vector D, evaluation E, and gcd potential
- open_obligations: Extend to six or more breaks on mixed axes, repeated occurrences on one face, arbitrary subdivision divisors, and nonabelian composition only if a concrete failure requires it.

## OP-RW: IntegralSubdivisionLift

- from: RW-015
- scope: Finite additive integer cochains on broken edges with sum-preserving subdivision and a distinguished whole-path broken occurrence.
- open_obligations: Extend to uneven subdivisions, non-additive cochain values, and multiple simultaneously broken occurrences on the same subdivided path.

## OP-RW: SevenBreakStrictGcdAvoidance

- from: RW-016
- scope: Finite six-edge split rank-3 bouquet records with single-occurrence break magnitudes in {2,4,6,8}, coordinate-sum defects D, and comparison of full gcd against proper restricted subset sums and genera
- open_obligations: Map the magnitude multiset to explicit c1..c8 occurrences and compute exact E; extend the classification to larger coefficients, more axes, and repeated occurrences.

## OP-RW: AugmentedTorsionColumnQuotient

- from: RW-017
- scope: Rank-three integer lattices with recorded six-column Smith form (1,1,g), a designated cyclic residue functional s, and one or more added columns.
- open_obligations: General rank and noncyclic torsion; cases where the residue functional is not coordinate sum; interaction with higher cells only if an H2/H1 fusion is witnessed.

## OP-RW: AddedColumnCokernelQuotient

- from: RW-018
- scope: Three-dimensional integer presentations with SNF diag(1,1,g), one or two added columns, and a recorded residue functional r to Z_g.
- open_obligations: Generalize to noncyclic torsion, rank greater than three, and presentations without a rank-three Smith diag(1,1,g); do not use it to infer gauge groups.

## OP-RW: CyclicCokernelAddedColumnQuotient

- from: RW-019
- scope: Integer presentations with cyclic cokernel Z_g and one or more appended columns whose classes r_j in Z_g are computed under the presentation relations.
- open_obligations: Extend to noncyclic cokernels using class vectors or augmented SNF, and specify coordinate-free transformation rules under unimodular changes.

## OP-RW: BoundedAxisPartitionAndAugmentedSNFAudit

- from: RW-020
- scope: Finite three-axis integer-sum realizations with per-term bound B<h and finite free-abelian presentation matrices whose base is in Smith diagonal form with at most two appended columns, tested in ranks
- open_obligations: Generalize to non-diagonal original bases, higher rank, more than two columns, noncyclic torsion beyond exponent two, and multi-axis coefficient occurrences; keep the unavailable historical occurrence

## OP-RW: AugmentedDiagonalCokernel

- from: RW-021
- scope: Finite free abelian presentations with full-rank diagonal relation matrix D and finitely many appended integer relator columns, including cyclic and noncyclic finite cokernels.
- open_obligations: Account explicitly for unimodular basis changes, rank-deficient presentations, free parts, and arbitrary rank if such a case is witnessed.

## OP-RW: AugmentedCokernelPresentationInvariance

- from: RW-022
- scope: Finite-rank free abelian presentations [D|C] with finitely many appended columns, compared by left GL_m(Z), right generator changes of D, and ambient automorphisms stabilizing col(D); invariant factor
- open_obligations: Test general non-stabilizing left changes in the paired form [UD|UC], rank-deficient bases and free parts, non-diagonal bases, and more than three appended columns.

## OP-RW: RankDeficientAugmentedSubgroupAudit

- from: RW-023
- scope: Finite integer matrices with possible rank deficiency, finitely many appended columns, and exact cokernel computation via determinantal divisors or SNF; paired ambient coordinate changes use U in GL_m
- open_obligations: More than three appended columns, arbitrary non-diagonal rank-deficient bases, exact criteria for subgroup equality versus abstract cokernel isomorphism without stabilizer, and non-unimodular presenta

## OP-RW: GeneratedResidueSubgroupAugmentation

- from: RW-024
- scope: Finite free abelian ambient lattice Z^m with fixed column lattice L=col(D), arbitrary finite appended column list C, and comparison under U in GL_m(Z) or fixed-D augmentation.
- open_obligations: Extend to arbitrary numbers of appended columns and general rank-deficient bases; classify when so-called base-SNF-only cases are Aut(G)-invariant; keep separate from any geometric or physical interpr

## OP-RW: CumulativeColumnSNFAudit

- from: RW-024
- scope: Cumulative appending of columns to a fixed 4-row rank-deficient non-diagonal integer matrix, with exact determinantal divisors, free rank and torsion.
- open_obligations: Test more than four appended columns, non-redundant rank-deficient bases, and bases with equal SNF but different residue embeddings.

## OP-RW: AugmentedResidueSubgroupMembership

- from: RW-025
- scope: Integer matrices D and C, quotient G=Z^m/col(D), and left GL_m matrices U; exact generated-lattice equality via subgroup equality in G and integer membership witnesses.
- open_obligations: Characterize minimal witnesses for nonstable U; extend audits to arbitrary rank and arbitrary numbers of columns; nonabelian variants only if later composition is introduced.

## OP-RW: BaseSNFInferenceAudit

- from: RW-025
- scope: Finite or finitely generated abelian base cokernels together with constraints on appended subgroup position, order, characteristicity, or triviality.
- open_obligations: Classify Aut(G)-invariant subgroups with order/type data for general finite abelian groups; extend systematically to free parts; decide when order plus exponent data suffices.

## OP-RW: RankDeficientAugmentedSmithAudit

- from: RW-025
- scope: Four-row rank-deficient integer bases with cumulative appended columns, tracking all determinantal divisors, SNF, free rank, and torsion.
- open_obligations: Generalize beyond diagonal-equivalent examples and the present five-column sequence; compare non-saturated bases with equal SNF and equal residue-side constraints.

## OP-RW: CharacteristicQuotientFiber

- from: RW-026
- scope: Finite abelian 2- and 3-primary groups in the audited orders, with Aut-invariant subgroups and quotient comparison.
- open_obligations: Extend beyond orders 64 and 81, classify p=2 exceptions in all ranks, and prove or refute the universal characteristic-subgroup theorem.

## OP-RW: TorsionFreeLiftFiber

- from: RW-026
- scope: Groups of form Z^r plus finite torsion, arbitrary subgroups H, with image K and intersection F=H cap T.
- open_obligations: Classify lift orbits modulo Aut(T_F) in the shared-prime case and extend to non-abelian or non-finitely generated records only if later demanded.

## OP-RW: SharedPrimeExtensionPresentation

- from: RW-027
- scope: Finitely generated abelian G=Z^r plus finite T quotiented by finitely many columns, with Smith-reduced free projection and prime-by-prime torsion extension classes.
- open_obligations: Extend orbit classification beyond small s<=3 and arbitrary m; separate extension-orbit equivalence from middle-group isomorphism in larger cases; test nonabelian extensions only if later introduced.

## OP-RW: FilteredResidueQuotientProfile

- from: RW-028
- scope: Finitely generated abelian presentations with residue-generated subgroup H and quotient by H, including finite and free parts.
- open_obligations: Extend scope only if nonabelian composition or non-finitely generated records are explicitly introduced; keep Aut orbit classification separate from quotient-type classification.

## OP-RW: JointSubgroupOrbitRecord

- from: RW-029
- scope: Finite presentable abelian groups with diagonal relations, subgroup generated by columns, and tested rank<=2 plus one-free-summand examples.
- open_obligations: General rank, multiple free summands, arbitrary prime powers, and comparison with full Aut-orbit canonicalization.

## OP-RW: FilteredSubgroupOrbitAudit

- from: RW-030
- scope: Finite abelian p-groups of rank three and small total degree, with distinguished characteristic subgroups and subgroups generated by at most three columns.
- open_obligations: Extend to rank four and to odd primes; test larger total degrees and groups with multiple free summands.

```

---

## B.2 Expedition II directive operads (prescribed, not findings)

### 3.3 Expedition II directive operads (prescribed in `expedition_ii/directive.md` §VII — requirements, not findings)

- **OP-EXPLORE** — Generate relevant new demands capable of distinguishing currently equivalent presentations.
- **OP-SEPARATE** — Construct finite separating witnesses.
- **OP-COMPARE** — Compare conservative and representation-changing branches against identical demands.
- **OP-EXHAUST** — Exhaust an explicitly bounded admissible search domain. Record the domain. Never confuse bounded exhaustion with universal impossibility.
- **OP-LIFT** — Construct additional representational capacity justified by a witnessed obstruction.
- **OP-FORGET** — Determine what information a proposed representation discards.
- **OP-COUNTERMODEL** — Construct inequivalent realizations or explicit counterexamples to necessity claims.
- **OP-REPAIR** — Remove a witnessed defect while preserving independently verified sibling results.

---

## OP-RW2: SeparateBySecondCarrier
- in: representation q: S -> Q, demand d, pair s,t with q(s)=q(t), d(s)!=d(t). out: a second carrier (token state set with per-edge maps) whose path action separates s,t. preserves: Q data. loses: nothing on Q; adds external state maps (RW-033: 'State maps external'). citations: RW-031 (3-token loop actions, commutator), RW-033 (id/id vs id/swap). necessity: OPEN in both.

## OP-RW2: OrderWitness
- in: two comparison sequences with identical abelianized/multiset data (AB vs BA). out: smallest separating composition system. findings: two-mark constant-0 and swap maps separate (1 vs 0); reversible minimum claimed 3 marks; invertible group not needed — irreversibility suffices. citation: RW-032 (reuses RW-031's 3-token witness).

## OP-RW2: FaceWordResidual
- in: a declared face, per-edge token maps. out: boundary-word product modulo reversible basepoint conjugacy, as a face-supported residual. separates: identity vs 3-cycle boundary action on Q-equal data (RW-034). fences: bouquet with nonzero loop holonomy and trivial declared faces shows the residual is not holonomy; attachment/splitting change localization; 'No geometric curvature'.

## OP-RW2: PresentationOrbitAudit
- in: locally bijective presentation changes. out: which quantities survive (edge/path equality, loop identity/conjugacy) and which change (named entries), by finite orbit enumeration. citation: RW-035 (Branch A suffices; no new separator).

## OP-RW2: DurationQuotient
- in: finite nonnegative duration records Q. out: path sums, path-vs-path order, route-min delta. finding: delta is a directed quasi-pseudometric; symmetry, separation and metric status are NOT forced; equal records admit inequivalent completions (d=0 vs d=1, asymmetric vs symmetric). citation: RW-036.

## OP-RW2: NonIdentifiabilityWitness
- in: two algebraic realizations agreeing on all invoked demands. out: a finite pair that no admitted demand separates (here: two order-4 exponent-2 actions on 4 states, same Q/durations/word-identity residuals, different cycle type; factor tags hidden by coordinate swap). citation: RW-037. use: the correct output when a separation (geometric vs internal transport) is not forced is this witness, not a forced distinction.

## OP-RW2: SignedJointRealization
- in: a finite multi-context table with no nonnegative joint realization (CHSH 82/29 > 2). out: signed Fourier weight realizing all moments; optionally a rational real matrix/projection realization (noncommuting). fences: signed != nonnegative; real matrices suffice; complex amplitudes not required. citation: RW-038.

## OP-RW2: TaggedProductRepresentation
- in: the accumulated demand family. out: one tagged product carrier simultaneously carrying scalar, duration, token, face and signed-context components; total action maps compose associatively, need not invert; partial/mixed certificates need support/intersection rules. citation: RW-039 (both branches succeed; tagged product preferred; minimality OPEN).

## OP-RW2: StateIndexedCostProfile
- in: a demand for duration conditional on token state (D_COND). out: state-indexed rational cost profiles separating systems that scalar+token tags identify (path ef costs 0/4 vs 2/2), preserving mean cost c by averaging and the token maps. citation: RW-040. necessity/minimality: OPEN.

```

---

# Part C — Novelty disposition vs ANA-200 (from the review)

### 4.2 NOT in ANA-200 — Expedition I results (exact wording quoted/paraphrased from the walk's ledger lines; all UNVERIFIED, none recomputed by the host or by this review)

| # | RW | Claim (walk's wording) | Finite-checkable? |
| --- | ---- | ------------------------ | ------------------- |
| N1 | RW-006, RW-007, RW-008 | Integral SNF/H₁ torsion for small face-attached graphs, e.g. RW-006: "D1-D4 SNF (1,6)/(1,4)/(1,1)/(3); H1=Z6/Z4/0/Z3+Z; H2=0/0/Z/Z3"; RW-007: "rank-3 bouquet phi=(12,18,30); D1-D4 SNF (1,1,30),(1,1,12),(1,1,12),(1,2); H1=Z30,Z12,Z12,Z+Z2; sat indices 30,12,12". ANA-200 works over R with weighted ℓ¹ quotients (P01–P04) and has no integral SNF table of this kind. | **Yes** — exact integer SNF recomputation per stated matrix; the consolidated report names RW-007 as a sample for exactly this next test. |
| N2 | RW-003, RW-005 | Raw vs primitive defect distinction: "raw mod2 differs from primitive mod2" (RW-003); "raw mod2 exact vs primitive not" (RW-004/RW-006 form). No raw/primitive pair appears in P01–P29. | **Yes** — finite integer/modular arithmetic on the stated examples. |
| N3 | RW-009, RW-010 | Broken-face coboundary orbit: "broken face orbit E+2uZ; invariant mod gcd(2u,m)" (RW-009); RW-010 double-flip face "boundary (2,-4,2,0), orbit -36+2Z, closure mod m only m=2". ANA-200 has no broken-face (∂₁∂₂≠0) orbit construction. | **Yes** — finite orbit/gcd computation on stated data. |
| N4 | RW-011, RW-012, RW-013 | Joint-vs-individual break data: "pair-break joint h=gcd(D); addition h=12 vs individual 4,8; full cancellation joint closed neither closed" (RW-011); triple-break values "joint-zero E=-228, pair-zero=>third-zero E=-138, joint h4 vs ind gcd2 E=-54" (RW-012). | **Yes** — finite integer arithmetic on stated data. |
| N5 | RW-010, RW-013, RW-015 | Subdivision dichotomy: edgewise division is lift-dependent while cycle-functional / whole-path normalization is invariant — "3-path lifts preserve E but edgewise /6 fails" (RW-013); selected lifts CycleFunctionalSubdivisionNormalization (RW-013), WholePathCycleFunctionalSubdivision (RW-015). ANA-200 P19 has restricted hinge-subdivision statements for Regge data, not this cochain-lift dichotomy. | **Yes** — finite, on the stated subdivisions/divisor 6. |
| N6 | RW-016, RW-017, RW-018, RW-020 | Bounded break-avoidance bounds: "no strict 3-axis 8-break class if \|m\|<=8, h>1" (RW-017 form: EightBreakThreeAxis-NeedsAtLeastNineTerms); "h>M strict quotient needs >=9 terms for M=8,9,10,12" (RW-018); RW-020 refutes the standalone 8-break no-go by exhibiting "8-term q=(1,2,2) (h>=3)". | **Yes, only as bounded statements** — finite enumeration inside the stated bounds (\|mᵢ\|≤8, term counts ≤9); **No** if read as unbounded theorems. |
| N7 | RW-018–RW-025 | Augmented-cokernel non-determination family: "bare SNF insufficient" (RW-018); RW-020: "diag(2,2)/(1,2,2) two-column pairs separate 0 from Z2 despite equal scalar sums"; RW-024: "diamond iso-unequal" and the iff criterion for cyclic-subgroup augmentation. ANA-200 P09's two displayed cokernels are not this: no statement there that base SNF fails to determine the augmented quotient, and no separating pairs. | **Yes** — exact SNF/determinantal-divisor recomputation on the stated matrices. |
| N8 | RW-026, RW-027, RW-028, RW-030 | Characteristic-subgroup quotient non-determination with explicit p-group exceptions: RW-026 "enumerated characteristic subgroups p2<=64, p3<=81; type fails only (3,1),(4,1),(5,1),(4,2)"; RW-028/RW-030 exceptional types "(7,1),(5,3),(4,2,1,1) closed under sums/intersections". Nothing of this kind is in P01–P29 or the §11/§14 rows reviewed. | **Yes within the stated bounds** (orders ≤64 / ≤81, stated types); **No** as a universal characteristic-subgroup theorem — the walk itself leaves that as an open obligation (CharacteristicQuotientFiber). |
| N9 | RW-028, RW-029 | Primewise filtered profiles as the separating invariant: selected lifts "PrimewiseFilteredIntersectionProfile" (RW-028) and "JointIndexedPrimeFilteredProfile" (RW-029), with recorded profile collisions "D4,2, D4,0, D12,6" for coarser profiles (RW-029). | **Yes** — finite, on the stated presentations. |

### 4.3 NOT in ANA-200 — Expedition II results (wording from `expedition_ii/summary.json` state lines; checker recorded EXECUTED_PASS for all ten steps, host receipt pending for most — see Antibody §2.5 Checker-Weakness)

| # | RW | Claim (walk's wording) | Finite-checkable? |
| --- | ---- | ------------------------ | ------------------- |
| N10 | RW-038 | "four-context table c00=20/29, c01=20/29, c10=21/29, c11=-21/29 has CHSH 82/29>2; no nonnegative global ±1 measure, signed Fourier weight exists; rational real 2x2 matrices and projections realize same and noncommute; complex/QM unnecessary". ANA-200 has the Bell positive-extension *theme* (§4.1.6) but not this table, this CHSH value, the signed Fourier weight, or the real-matrix realization. | **Yes** — exact rational arithmetic; the step's checker is recorded EXECUTED_PASS with a negative control (evaluator summary). Necessity OPEN. |
| N11 | RW-031 | "Q-equal 3-mark/4-edge scalar complexes differ only in hidden 3-token reversible loop actions; ordered commutator returns in commuting case and not in noncommuting case." A concrete separating pair for P13's criterion in token-transport form; the pair itself is not in ANA-200. | **Yes** — finite token/permutation check; evaluator notes C5/C3 weak or redundant, C6 proved, C7 open, C8 assumed. |
| N12 | RW-032 | "D_ord compares AB and BA with equal multiset Q data. Static Q cannot separate. Two-mark constant-0 and swap maps give 1 vs 0; reversible minimum is 3 marks; invertible group not needed." The minimality claim (reversible minimum 3) is the novel, falsifiable part. | **Yes** — finite enumeration for the stated small cases; the reversible-minimum claim is checkable by exhaustive search over 2-mark reversible systems as stated. |
| N13 | RW-034 | Face-supported residual "defined by boundary-word product modulo reversible basepoint conjugacy", with the bouquet witness (nonzero loop holonomy, trivial declared faces) and the finding that "attachment and splitting change localization". ANA-200 P18/P21 fence holonomy language but define no such face-word residual. Partial overlap: the *separation* holonomy≠local-curvature is ANA-200's fence (§4.1.2); the *construction* is the walk's. | **Yes** — finite word/permutation arithmetic on stated data; evaluator: "some data are hardcoded". |
| N14 | RW-036 | "δ is directed quasi-pseudometric, not forced symmetric/separating/metric. Equal records admit d=0/1 and asym/sym completions." ANA-200 §9.3/TS-C rows discuss clocks but state no such underdetermination theorem for duration records. | **Yes** — finite, on the stated records/completions. Lean formalization UNEXECUTED (unexecuted.lean). |
| N15 | RW-037 | Non-identifiability of geometric vs internal transport: "Two order-4 exponent-2 actions on 4 states agree on Q, durations and all word identity residuals but differ in cycle type; coordinate swap hides factor tags." Not in ANA-200. | **Yes** — finite group-action check on 4 states. |
| N16 | RW-039, RW-040 | Tagged-product common representation (RW-039: components compose associatively, "need not invert"; support/intersection rules needed for partial certificates) and the conditional-duration demand D_COND with its separating witness (RW-040: "path ef costs 0/4 vs 2/2", state-indexed rational cost profiles "preserve mean and token maps"). Neither construction is in ANA-200. | **Yes** — finite, on stated witnesses. Minimality/necessity OPEN in both. |
| N17 | RW-033, RW-035 | RW-033's calibration separation ("Alternating 4-cycle has directed path agreement but no potential; every 3-edge deletion calibrates") and RW-035's presentation-invariance audit (which quantities survive local bijective presentation change, decided by finite orbit enumeration in RW-034's data) — neither stated in ANA-200. | **Yes** — finite, on stated data. RW-035's general claims, per its evaluator, "rely on visible finite arguments beyond small checked cases" — read the general form as UNVERIFIED beyond the checked cases. |

### 4.4 Not mathematics / not a novelty claim

- **The candidate third move class "certify/refuse"** (Expedition I, recurring RW-004–RW-027; consolidated report §R1/R2) is a claim about the walk's own move taxonomy, self-graded by the model. It is not a mathematical claim, is not finite-checkable as stated, and ANA-200 (paper + ledger) contains no R1/R2 move-class discussion to be novel against. Status: UNRESOLVED by the walk's own account ("The model did not settle this").
- **No Expedition I/II step derives** curvature in the geometric sense, a connection, a gauge group (U(1)/SU(2)/SU(3) are not derived — consolidated report, long-horizon section), a metric spacetime, or quantum mechanics. RW-038's result is a *non-necessity* result for complex amplitudes on one finite table, not a QM derivation. Any future citation of the walk as deriving any of these is an AB-IMPORT / AB-NOVELTY violation (§2.4).
- **Overlap warning in the other direction:** ANA-200's own Regge package (P17–P23: simplicial star, deficit conventions, Regge action/residual separation, analytic ∂Δ⁵ counterexample P20, Bianchi P21, Lorentz-magnitude limitation P22, Ponzano–Regge phase bound P23) is far beyond anything in the walk. The walk never reaches Regge geometry proper; its "Regge" content is the comparison/cochain layer underneath it.

---

## 5. Bottom line for the parent reader

- 40 RW steps exist (30 + 10), all with parsed records; Expedition I is host-unverified throughout, Expedition II carries EXECUTED_PASS checker fields with evaluator caveats and mostly pending host receipts.
- The reusable yield is: 45 + 8 prescribed + 10 review antibodies (§2), 34 + 8 prescribed + 9 distilled operads (§3), and 17 novelty items against ANA-200 (§4.2–4.3), every one of them finite-checkable at least on its stated examples/bounds — which makes the natural next step the consolidated report's own next test 1: independently recompute a sample (RW-007, RW-013, RW-026 named there) with an exact SNF routine before any of N1–N17 is cited as established.
- The walk's most consequential negative findings are about the *process*, not the mathematics: ledger compression loses data (§2.5 Ledger-Compression), self-grading cannot test R1/R2 (§2.5 Self-Graded), and refinement without a new demand drifts (§2.5 Basin-Drift).

---

# Part D — The second Regge walk (`regge_walk_qm_gr/`, Regge Walk 2): disposition

Reviewed 2027-01-01 under the same commission. This walk is a
controlled-compression screen on the Ponzano–Regge spin-2 (6j) formula —
a different format from the step-folder walks (screens of recorded trial
JSON, `screen.py` / `bound_screen.py` / `next_screen.py`, plus its own
`PonzanoRegge.lean` / `PonzanoRegge.py`, untouched by this review).

**Recorded trials (31).** SCREEN: 20 calls, USD 0.0196 of a USD 0.08
cap; all four inscriptions (Full 344, Compact 196, Glyph 154, Short 112
code points) passed all spin-2 recall trials; generalisation 8/8 exact
on held-out spins, one trial per prompt. BOUND_SCREEN: 5 calls; one
malformed-JSON failure (an extra opening bracket — its own report
records this as an observation, not a repaired pass); the unbound
scrambled control returned the correct typed refusal. NEXT_SCREEN: 6
calls, USD 0.0099 of a USD 0.05 cap; all three strict Gamma38
inscriptions failed the fixed JSON scorer (format, format, length); the
named shorthand passed its single trial; the plain-English control
exhausted 32,000 completion tokens with no visible answer.

**Its own fences (SCREEN.md, verbatim substance):** recall gives no
reliability guarantee; changing j alone tests the same identity, so no
transfer test ran; discovery requires an independently checked new
result — none claimed.

**Disposition.** Nothing here is novel against ANA-200: the 6j /
Ponzano–Regge subject is already P23, and the screens measure prompt
compression and recall, not mathematics. No claim from this walk is
registered in the ANA-200 ledger. Its reusable yield is process-level,
and is the reason this Part exists:

- **AB-RW2-SCREEN: Compression-Fragility-Is-Format-First.** Under
  compression, the first failures are format failures (extra bracket,
  scorer-format mismatch, token exhaustion), not wrong mathematics.
  A screen that scores only the fixed format cannot distinguish the
  two; its failures must be dispositioned one by one before any of
  them is read as a capability result.
- **AB-RW2-SCREEN: Scorer-Format-Is-Not-The-Claim.** A correct typed
  refusal scored as `format` (the unbound control) and a numerically
  correct answer scored as malformed (the two-layer bound inscription)
  are scorer artefacts. Repairing either after the fact converts a
  recorded failure into a pass the record does not contain — refused.
- **AB-RW2-SCREEN: Recall-Is-Not-Transfer.** Passing recall and
  held-out-spin generalisation on the same identity establishes
  compression quality for that identity only. No transfer, no
  discovery, and no reliability guarantee follows, per the walk's own
  report.
