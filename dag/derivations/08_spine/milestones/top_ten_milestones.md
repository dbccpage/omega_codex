# Ten milestone derivations (plan, 2026-11-17)

A plan, not a result. It registers no node and moves no count. Source review and repairs
on 2026-11-17 use these fixed revisions; a source's reported verification is not a new
execution in this planning PR:

| Source | Revision and scope |
|---|---|
| Omega Codex DAG and spine | PR #297 head `d366fe5bdbfaedc4b728fa4f1b3d3e6deae6a6ce`, based on `9589b424130ad9925afa5153162a08eab3816cfb` |
| [PR #293](https://github.com/dbccpage/omega_codex/pull/293), phase-kernel work | `064cbcf6188b51a18137cfae49b32bc6fb1508f8`; open and its swarm files unregistered at review |
| [TFQM](https://github.com/dbccpage/theory_of_finite_quantum_mechanics/tree/f43c985bca04093e658e66168ce156bb3b5233f3) | `f43c985bca04093e658e66168ce156bb3b5233f3`; transfer candidates, not completed Codex ports |

Node status below means status in the pinned Codex DAG. A recovered claim filed as OWED
is not a completed reconstruction, and a proposed partial result does not discharge a
larger obligation. The semantic maps tests proposed here have not been implemented or run.

A **milestone** has 2 to 10 sub-derivations. Each sub-derivation below names what it
builds on (nodes on main), what it owes, and the TFQM material that feeds it. Node
numbers for new work are assigned when a piece is registered, not here.

Word rules: "terms" for new text; no floats; no Python. Older names in code stay until
their rename PR.

## The working hypothesis, stated so it can fail

Jeremy's reading: quantum mechanics, special and general relativity, black holes, P versus
NP and reasoning meet where **presentations map to one another**, especially families of
presentations indexed by number families (Z/N, Z[ζ_N], Z[√2], the dyadic tower). "The world
is nothing but maps."

Test form used in this plan. Before evaluating a candidate, fix the presentation language,
permitted maps, readouts, terms, and cost model. Reuse DER-600's declared carrier, context
action, emission and commuting compression where applicable. For each milestone state:

> a family of presentations P_i, maps f_ij between them, and a readout r;
> the result says which readouts descend along which maps, and what a map costs.

An encoding alone does not pass. Require the claimed preservation, descent, reconstruction
or non-gluing statement to have a proof or an independent finite check. For a fixed report
q and target readout r, test whether q(x) = q(y) always implies r(x) = r(y) on the declared
domain. To claim a descended readout, construct r_bar on the declared report image and
check r = r_bar ∘ q; a larger report codomain needs explicit coverage or extension terms.
Fibre constancy alone does not supply an executable r_bar. A pair with equal q and unequal
r refutes that particular descent claim. Failed commuting squares and changed readouts
supply other explicit counterexamples. Record the domain, bound, source and checker with
each outcome; resource exhaustion is unresolved.

Renaming every object a presentation, or hiding the desired answer in a supplied readout,
cannot establish the working hypothesis. A Rust packet/schema checker can check bindings
and execute specified finite obligations; it cannot decide the reading from statement
vocabulary. A failure concerns the frozen claim, not every possible future presentation.
The statuses in this plan are **not run**; later receipts may support a scoped pass,
counterexample or unresolved result without settling a universal philosophical claim.

## Do not stake a milestone on these

One line each; none is a milestone target.

- **Generic sign-problem algorithm.** Troyer and Wiese's specified quantum Monte Carlo
  problem is NP-hard; a generic polynomial-time solution would imply P = NP. This is a
  worst-case statement, not hardness of every model or a prohibition on special families
  ([primary source](https://arxiv.org/abs/cond-mat/0408370)). TFQM `26_fsp` keeps finite
  cancellation lemmas; they feed Milestone 9 with discovery and checking costs separate.
- **P versus NP.** Open (OWE-51). Milestone 9 is about what the maps hypothesis says about
  search against checking, not about settling it.
- **Black-hole information problem, full quantum gravity.** Open in physics. TFQM
  `QG-FULL-THEORY-COMPLETION-OPEN` already records this; Milestone 8 stays finite.
- **A value of ħ from bookkeeping.** The pinned, unmerged PR #293 §7 records a negative:
  its arithmetic terms force the reduced denominator D(N), not the numerator or a physical ħ.

## Order

| # | Milestone | Sub-derivations | Maps test today |
|---|---|---:|---|
| 1 | The left side: where the floor is, and pushing it further left | 7 | not run |
| 2 | Families of presentations and their maps | 6 | protocol proposed; not run |
| 3 | L1 to L2: comparing weight and amplitude presentations | 9 | not run |
| 4 | Back from L2 to L1: Born weights and the observer | 6 | not run |
| 5 | Dynamics: Schrödinger from our terms | 7 | not run |
| 6 | Special relativity: maps that keep the cone | 6 | not run |
| 7 | General relativity: curvature as a frame map that does not close | 7 | not run |
| 8 | Black holes: a cut whose report map loses its fibre | 6 | not run |
| 9 | P versus NP: search against checking, cheap and dear presentations | 7 | not run |
| 10 | Reasoning: an engine that keeps its terms | 7 | not run |

---

## Milestone 1. The left side

**Where the floor is today (R1 of the spine, status "met, with two-ness borrowed").**
Unpointed is a supplied carrier with a free partner map covering one orbit through a propositional
witness (OWE-203, DER-800, DER-801). Selecting an end gives the oriented comparison
(DER-802, DER-102, DER-333). What is still borrowed:

- the host logic (OWE-01) and its two-ness: two-ness enters at sum, Prop and two-constructor
  inductives, and no map, kept property or one-point former creates it (DER-401); a
  statement covering every host former is open (OWE-201);
- the carrier as a type with equality before any difference (leak L2 of the 2026-11-14
  review; apartness-first branch DER-805, DER-806);
- the partner map as a function on a pre-given carrier (Unpointed still has a "set of places");
- operationally invoked, fresh or productive continuation (OWE-07): Unpointed has a partner
  endomap, but that alone does not establish these operational properties;
- a common bill grammar to compare floors across signatures (DER-804 open part).

TFQM's floor supplies more structure: `PG-ROOT-DIFF-STRUCTURE` is a supplied typed coproduct
`PrimitiveDifference ⊔ Structure`, with `PG-INERT-DIAMOND` (`<>` as inert inscription) and
`TFQ-0000`/`TFQ-0001` (the gap between inscription and difference). Its useful pieces for
the left side are `PG-ADMISSION-FLOOR` (no cut on a subsingleton), `PG-COLLAPSE-BARRIER`,
`PG-HISTORY-REPORT-CRITERION` and `PGW-REPLAY-NECESSITY`; several of these already sit in
omega_codex as TFQ-03xx nodes in `03_finite_obstruction/`.

**Sub-derivations**

1. **Floor dependency ledger.** For each R1 theorem, retain elaborated dependencies on
   Prop, Eq, inductives, function types, quotients and imported constants alongside its
   axiom report. A Rust consumer can audit the exported data; text scanning alone is
   insufficient. This is dependency accounting, not a proof of metatheoretic independence.
   Builds on DER-800..804 and DER-401; the exporter/consumer is owed.
2. **Extend the declared former grammar.** DER-401 already has a deep `Code` and
   `interp_atMostOne` for atom, Unit, Empty, product and arrow, plus separate dependent
   closure lemmas. Extend that syntax to subtype, quotient, Π and Σ with explicit fibre
   conditions (Σ also needs an at-most-one index). Prove closure for this enlarged grammar.
   Sum, Prop-as-carrier and multi-constructor inductives remain boundaries; host-wide
   coverage or a parametricity argument remains OWE-201.
3. **Bounded bill and interpretation census.** DER-804's `Bill` is a predicate over
   arbitrary models; `Build` and `Interprets` are Prop-valued and include arbitrary
   re-housing data. Eight constructors do not make them finitely enumerable. First supply
   a finite bill syntax, model/carrier bounds, coded maps, a size measure and interpretation
   certificates. Report minima only in that comparison class, quotienting by verified
   mutual interpretation. Unknown comparisons stay unresolved. Preserve DER-804's existing
   counterbill; this does not settle a minimum across all signatures.
4. **Floor without a chosen global realization.** Supply an index category, local
   two-place presentations and restriction maps; test existence of a compatible global
   section or realization, and descent of unique occurrence modulo exchange. Record the
   index and local carriers as terms. A presheaf does not erase the host or establish
   absence of every global carrier.
5. **Apartness before object-level equality.** Extend DER-805/806's apartness-first
   signature. Derive sameness under cotransitivity and identify which DER-800..803 results
   need tightness, decidable equality or selection. Host `Eq` remains in the formalization;
   a setoid supplies an equivalence relation and is not an equality-free host.
6. **What the floor determines about continuation.** Retain DER-56's fixed-point and
   finite-orbit limits alongside its fresh-allocation and guarded-invocation constructions.
   A partner map is already a step map; it does not select indefinitely fresh or productive
   operational continuation. Keep OWE-07's witness-acquisition and invocation terms open.
7. **Description length under a fixed encoding.** Freeze DER-703's grammar, decoder,
   available library, target theorem set and search bound before comparing certified words
   for Unpointed, D2, the presheaf proposal and the apartness proposal. Report a shortest found
   word or a proved bounded minimum. Shorter serialization alone does not prove a weaker
   floor or an encoding-independent meaning of "further left".

**Proposals to break the habit** (not built; one-line reason each)

- *Presheaf floor Lean file* (sub-derivation 4): separates local data from the existence
  of a compatible global section, with the index and local carriers explicit.
- *Extended syntax Lean file* (sub-derivation 2): enlarges one precise comparison class;
  it is one proposed route toward OWE-201, not the only possible route.
- *Bounded bill census in Rust* (sub-derivation 3): compares a finite declared class once
  its syntax and certificates exist.
- *Description-length measure* (sub-derivation 7): measures presentation cost under one
  fixed encoding, keeping that cost separate from logical strength.
- *Reverse the arrow of the spine.* Start from a theorem on R5 (DER-600, sameness of finite
  presentations decided) and strip terms one at a time until it stops holding; record the
  remaining terms and the deletion order. Greedy deletion need not find a unique or
  globally minimal basis; a top-down candidate may differ from a bottom-up candidate.
- *Banned-vocabulary swarm.* Run swarm3 with a `left_side` family: five seats must describe
  Unpointed without the words set, element, equal, two, function, type; an adversary marks each
  host notion that sneaks back in. This is a prompt/notation diagnostic, not a proof that
  terms were removed. Any model-backed run needs an explicit budget and execution receipt.
- *Bounded rewriting census.* Enumerate rewriting systems with one mark and at most three
  rules of length at most three under a declared grammar, encoding and cost order (Rust).
  State whether empty words are permitted, fix strict/reflexive reach semantics, and
  independently check a nontrivial reach witness; report a
  bounded minimum only after checking all cheaper candidates. TFQM's `<>` inert inscription
  is a specified starting point.
- *Audit Prop's role.* Distinguish `Prop` used as a carrier of distinct propositions from
  proof use inside one proposition. Restricting the vocabulary does not remove the host;
  record dependencies and explicit alternative formalizations rather than claim that it does.
- *Drop the partner map.* Replace the involution by a symmetric relation with no function
  form (only "x and y are partners"). State totality, uniqueness and selection terms
  separately; symmetry and coverage alone do not supply an executable partner function.

**Owed after Milestone 1:** OWE-201, OWE-200 (separation of BinarySelection from
UniqueChoice), DER-804 open part, OWE-07 kept as a term.
**Maps test:** not run. Require the stated invariance/descent claims on fixed local
presentations; writing the floor as a presheaf is not itself a pass.
**TFQM feeds:** `01_pregenesis` (PG-ADMISSION-FLOOR, PG-COLLAPSE-BARRIER,
PG-HISTORY-REPORT-CRITERION, PGW-REPLAY-NECESSITY), `02_genesis` (regime events).
**Move first:** PG-ADMISSION-FLOOR (Lean `AdmissionFloor.lean`, needs a port off Mathlib
`Fintype`); PGW-REPLAY-NECESSITY.

---

## Milestone 2. Families of presentations and their maps

The common object of Milestones 3 to 10, and the test of the hypothesis.

1. **Number families as presentation families.** Z/N, Z[ζ_N], Z[√2], Q and the dyadic
   tower, with precisely typed reductions, inclusions and Galois maps where they exist.
   State divisibility and root-relation conditions; a characteristic-zero coefficient
   host is not interchangeable with a finite field. Builds on DER-174..177, DER-80,
   DER-262. Owed: OWE-47, OWE-48, OWE-49.
2. **Which readouts descend along which maps.** One statement covering DER-600 (sameness
   decided), DER-41 (faithful transport), DER-118 (image adjunction), PR #293's
   "Z[ζ_p] versus F₁₁" counterexample (`finite_field_breaks_the_histogram_converse`).
3. **Identity of presentations with automorphisms.** DER-700, DER-701; the untruncated form
   is a settled negative inside Lean (OWE-350, DER-701 `xorObs_aut_not_from_host_eq`).
4. **Gluing as the place where a family has no compatible global section.** DER-116 (Specker),
   DER-9161, DER-132 (natural sections), DER-361 (weak excluded middle).
5. **Costs under fixed procedures.** DER-600 gives `n*m - 1` refinement rounds for its
   finite-carrier procedure and a supplied finite context list; unrestricted sameness
   requires that list to cover all contexts. Its stated lookup budget is not a measured
   runtime or lower bound. Compare DER-122's probe costs only after aligning task and cost.
6. **The semantic test protocol.** A Rust checker validates a typed packet, source and
   checker bindings, and independently checks its specified finite commuting/descent or
   reconstruction obligations. Require retained negative controls and bounds. A word scan
   may aid intake but supplies no semantic verdict. Implement and run this before any PASS.

**Maps test:** protocol proposed above; implementation and execution owed.
**TFQM feeds:** `06_wdp`, `34_genesis_to_higher` (HoTT model, univalent-universe import),
`35_foc035_observer_presheaf` (pushforward functor, parity holonomy).
**Move first:** `OPS-PUSHFORWARD-FUNCTOR-LEAN` and `OPS-PARITY-HOLONOMY-LEAN`
(`LggrFiniteResults.lean`, core-only, no `Classical`).

---

## Milestone 3. L1 to L2: comparing weight and amplitude presentations

The centre of the plan. Jeremy's target is to relate L1 weights and L2 amplitudes as
presentations, identifying what their maps retain, forget or require as additional terms.
IMG-03 remains IMAGINED; neither normalization nor a retraction alone closes that bridge.

1. **L1 from extensivity.** Weighted L1 gauges from disjoint replicas (TFQ-0357,
   DER-11040). On main.
2. **Normalization and the L1 defect.** DER-9701 (QM_020 Theorems 1, 2a, 7). On main.
3. **The L2 form.** Finite l2, Cauchy–Schwarz, l2 ≠ l1 (DER-9700). On main.
4. **L2 residual versus L1 repair.** DER-11020 already discharges OWE-3464 for two specified
   unit-weight fixtures: equality on a three-cycle and failure on two triangles sharing an
   edge. Any cactus classification is a separate target: state graph class, all quantified
   claims, coefficient carrier, L2 pairing and L1 weights. With unweighted L2, the directed
   three-cycle and claim (3,0,0) give residual (1,1,1) at potential (0,2,1). L1 weights
   (1,2,2) price that residual at 5, while zero potential costs 3. The unqualified weighted
   cactus statement is therefore false; preserve this control. PR #274 concerns sequential
   retention, not this classification.
5. **The half step.** Phase as exactly four Gaussian half steps of the exchange (DER-262),
   cheap phases and the eighth-turn boundary (DER-9820..9824).
6. **Conditional power-chart selector.** Pin the proposed 2026-11-16 argument before
   using it. State the chart, exponent range, coefficient carrier, allowed reversible
   mixing maps and whether weight preservation holds for all states. Prove which of
   OWE-14/15/16 follows in that comparison class, with countermodels outside it. A bundle
   of mixing, linearity and conservation terms does not discharge those obligations by
   being called one term. Keep IMG-03 and each unproved implication open.
7. **Quadratic phase: three evidence scopes.** In pinned PR #293, Lean proves conditional
   ring character identities (`row_orth`, `row_diag`); the characteristic-zero cyclotomic
   census checks the converse at p = 3,5,7; the all-odd-prime planar-function converse is
   imported ([Minami--Nakagawa, Theorem 2.2](https://www.math.sci.hokudai.ac.jp/hmj/page/37-3/pdf/730.pdf)).
   Exact root order alone does not justify the census's histogram converse in a finite
   field. Construct conjugation/pairing before reading the identities as K K† = p I;
   construct the coefficient extension and normalization before reading them as unitary
   evolution. Register these scopes separately and record only partial OWE-3123 coverage.
8. **Readout maps, sections and lost fibres.** Separate amplitude-to-population reporting
   from matrix dephasing and diagonal inclusion. For diagonal extraction D and inclusion i,
   target D i = id. An amplitude section needs a separate construction; its square roots
   may leave the exact carrier. Preserve DER-263's phase-loss, missing-preimage and
   non-descent counterexamples. A retraction does not give an inverse equivalence of full
   states or guarantee that arbitrary dynamics descends.
9. **Update-relevant information for reasoning.** Use DER-263 and TFQM
   `L1-QM122-PHASE-BLIND-FIBER-INTERFERENCE`: equal population reports can evolve to unequal
   reports under mixing. The unnormalized Hadamard matrix [[1,1],[1,-1]] sends (1,1) and
   (1,-1) to output squares (4,0) and (0,4). Test whether an engine summary discards
   update-relevant distinctions. Disjoint extensivity does not prove witness independence, and signed
   vectors can cancel under either norm. Argument/amplitude semantics need a separate
   definition and benchmark. Feeds Milestone 10.

**Owed:** IMG-03, the explicit implications in 6 to 8, OWE-14/15/16 where still needed,
OWE-118 (amplitudes add, stays a term), OWE-3181 (QM_020 Theorem 4 certificate names).
OWE-3464 is discharged for DER-11020's finite scope; a broader classification is new work.
**Maps test:** not run. Specify the separate carriers, readouts, sections and updates;
retain the phase-blind counterexamples rather than infer an equivalence.
**TFQM feeds:** `07_l1_emergence` (L1-GS000-EDGEWISE-L1, L1-WDP-CH08-C01-REPLICA-L1,
L1-FRAMEWORK-KKT-CERT), `08_l1_to_l2` (QM_020, QM_062 U(1) selector, QM_122;
`repair_to_hilbert.md`), `09_finite_hilbert`.
**Move first:** `InterferenceNonDescent.lean`, `FiniteHilbertBoundary.lean`,
`Complexification.lean` (all core-only, no `Classical`); then `PhaseBlindFiber.lean` and
`ComplexFieldSelection.lean` (need a port off Mathlib).

---

## Milestone 4. Back from L2 to L1: Born weights and the observer

1. **Diagonal retraction on stated carriers.** Construct matrix dephasing and diagonal
   inclusion over the declared coefficient host, and prove their retraction law. Reuse
   DER-263's finite phase-average identities with normalization explicit; this does not
   invert amplitude-to-population reporting or prove arbitrary dynamics descends.
2. **Two-outcome quadratic readout on declared terms.** Develop the conditional target
   of Milestone 3.6. State the remaining interpretation terms before calling it Born;
   DER-9701's normalization identity alone does not derive the Hilbert lift or Born rule.
3. **Finite frame additivity.** The open part of IMG-04 (`frame_additivity_terms`).
4. **Contextuality as a gluing failure.** Specker triangle (DER-116), Bell fragments
   (DER-9161), the noisy-triangle and signed Bell reconstructions in
   `03_finite_obstruction/`.
5. **Audit the current Gleason/Born source results.** At the pinned TFQM revision,
   `GleasonRealSphere.lean` and `GleasonComplexSphere.lean` state three-dimensional results
   with continuity terms; `GleasonBornCompletion.lean` uses a nonnegative frame function
   on Q(i)^3 with uniform ray continuity. Audit exact carriers, frame/positivity/regularity
   terms, dependencies and theorem receipts before any port or all-dimension claim.
   TFQM's source developments and imported classical results do not discharge Codex's
   frame-additivity or carrier obligations. Keep their destination proof status explicit.
6. **The observer as a map.** Report fibres (TFQ-0323), record-relative determination
   (DER-160), IMG-02's causal-diamond observer functor in its finite part.

**Owed:** IMG-04, frame additivity, the exact selected Gleason/Born port and its terms.
**Maps test:** not run. Check the specified readouts and gluing claims on their stated
domains; a finite fixture is not a replacement for a theorem over all projectors.
**TFQM feeds:** `10_finite_qm_core`, `12_finite_qm_structure` (Mermin–Peres on a finite
cochain, superposition as a quotient fibre), `09_finite_hilbert` (Gleason route
`tfq_0307`), `35_foc035_observer_presheaf`.
**Move first:** Mermin–Peres cochain node (`tfq_0250`) and the strong-contextuality
equivalence (`tfq_2504`).

---

## Milestone 5. Dynamics: Schrödinger from our terms

Pinned PR #293 supplies finite character identities, censuses and explicit limitations.
Quadratic selection is conditional on its shift/cyclotomic/mass terms. The continuum
limit, physical constants, potential selection and Born interpretation remain separate.

1. **Register the phase-kernel swarm** (`phase_kernels_swarm/`: ħ denominator, mass
   keeping, cycle, root order, place cost p = 5) as DAG nodes with Lean in `lean4/` and
   Rust in `code/rust`. Unblocked since #288.
2. **Gauss sum modulus and remaining components.** Target |G(a)|² = p for odd prime p
   with a nonzero and the conjugate pairing explicit. OWE-3123 also names odd prime-power
   q, nontrivial linear-character sums and the exact prime Gauss-square phase. Register
   covered components separately; a prime norm proof does not close the whole obligation.
3. **Place-dependent cost.** Classify mass-keeping, self-composing kernels beyond p = 5
   with the equivalence fixed (diagonal gauge, global phase, simultaneous site relabelling,
   onsite phase kept apart). The swarm3 problem `phase_kernels_place_cost.md` is posed.
   Distinguish one squaring from repeated closure: PR #293's p = 7 example Wxy = xy + 2y²
   gives K² = G(2) K', but (K')² = 7 J for a permutation J, outside the all-entry-phase
   ansatz. A dynamics family must state the larger class containing its iterates.
4. **A potential.** A site phase z^(−V(x)) inside the sum and what mass keeping then allows
   (Step 13 of PR #293, no node today).
5. **Clock scaling family.** Before the limit, fix a family of finite kernels, maps between
   their state spaces, compatible observables, a normalization and a clock scaling, and a
   quantitative defect along those maps (the precondition PR #293 names for OWE-120 item 2).
6. **Euler step against Cayley step.** Reconstruct the recovered claims: for Hermitian H,
   the Euler defect is τ² H²; the Cayley result requires the stated inverse and coefficient
   host. OWE-4705, OWE-4699 and OWE-4809 are still OPEN_PROOF_OBLIGATION in the pinned DAG,
   so recovered source formulas are targets, not completed Codex proofs.
7. **The classical branch residual.** OWE-3012..3018 with TFQM's ring-with-derivations
   lemmas.

**Owed:** OWE-120 (the limit), OWE-118 (term), IMG-03 for K†.
**Maps test:** not run. Check finite composition, normalization, domains and transported
readouts before approaching the separately specified limit (OWE-120).
**TFQM feeds:** `11_finite_qm_dynamics` (Hamilton–Noether, two generator arguments),
`20_continuum_interface` (`CAW-SCHRODINGER-RESIDUAL-IDENTITY`, `VAR-FISHER-EL-IS-Q-LEAN`,
`CAW-BRANCH-SUM-OF-EXACT-BRANCHES`).
**Move first:** `CAW-SCHRODINGER-RESIDUAL-IDENTITY` and `VAR-FISHER-EL-IS-Q-LEAN`
(`ClassicalActionWave.lean`, core imports, but 11 mentions of `Classical` to triage before
any move).

---

## Milestone 6. Special relativity: maps that keep the cone

1. **Rational boosts as a group.** DER-9708 preserves a supplied Lorentzian interval under
   supplied rational a² - b² = 1. Add composition and inverse; keep the calibrated interval
   and clock law as terms rather than claim the walk below derives them.
2. **Order from an acyclic relation.** Supply acyclicity before taking a step relation's
   transitive closure, or explicitly unfold event histories. A cyclic state update is not
   itself a strict order. Relate the result to TFQM `CQFT-FINITE-STRICT-POSET-SPACELIKE`
   and keep OWE-07's invocation terms separate.
3. **Product structure implies no-signalling.** Port TFQM
   `CQFT-NO-SIGNALLING-PRODUCT-LEAN` with its normalization terms. Do not reverse this
   implication: no-signalling alone does not force product factorization. Compare the
   specified marginal/readout maps with Milestone 4's gluing obligations.
4. **Finite propagation under a declared walk.** Specify the internal carrier, update,
   norm and graph distance. In the scalar translation-invariant class
   U = a S^-1 + b I + c S on Z/p, p ≥ 5, unitarity gives conjugate(a)c = 0 and
   conjugate(a)b + conjugate(b)c = 0, hence only a phase times shift/stay over a field.
   Nontrivial mixing needs explicit extra components or a different declared architecture.
   Prove the propagation bound with cyclic wraparound; its connection to a Lorentzian
   cone, interval and scaling remains a separate target.
5. **Dimension from counting.** Myrheim–Meyer ordering fraction (TFQM
   `CQFT-MYRHEIM-MEYER-ORDERING-FRACTION-TARGET`).
6. **Scale is not kept.** Dilation keeps the cone order and scales the interval by L²
   (OWE-6393): which map changes the readout.

**Owed:** OWE-07 (term), IMG-02.
**Maps test:** not run. Keep preservation of the supplied interval, finite propagation
and any claimed relation between them as separate checked statements.
**TFQM feeds:** `31_causal_qft`.
**Move first:** `CausalOrder.lean` and `NoSignallingCore.lean` (core-only, no `Classical`);
then `FrontierMyrheimMeyer.lean` (needs a port off Mathlib).

---

## Milestone 7. General relativity: curvature as a frame map that does not close

1. **Corner holonomy.** A frame carried round a cube corner comes back turned by one
   quarter turn (DER-11301, merged with #285 fixes).
2. **Discrete Gauss–Bonnet and the Bianchi identity.** DER-53, TFQ-0682.
3. **Regge action and its finite Euler–Lagrange step.** Declare the triangulation,
   nondegenerate geometry, coefficient host, hinge measures, variation and boundary data
   before varying a sum of hinge deficits times hinge sizes. DER-336's path action is
   supporting methodology, not already this result. Toward IMG-08; OWE-46 remains open.
4. **A ruler that varies, or only a coordinate change.** PR #293 §6: at p = 5 mass keeping
   admits place-dependent costs: 480 of its 90,000 mass-keeping representatives are
   self-composing under the stated gauge/global-phase reduction. Separate transported
   relabellings from changed dynamics. Before interpreting
   anything as curvature, define connection/transport data and a gauge-covariant loop
   readout, and prove its behavior under the permitted presentation changes. Failing to
   lie in a translation-invariant orbit alone does not establish a gravitational field.
5. **What a calibration leaves undetermined.** DER-9162 is transport identifiability:
   a first component 3/5 leaves rotations (3/5, ±4/5), and a signed second component
   resolves the ambiguity. It is not a no-rational-frame theorem. Use that actual result
   to formulate a new local/global frame question; the curvature connection is owed.
6. **Area spectrum and 6j symbols as finite fixtures.** TFQM LQG targets, kept as fixtures,
   not as a theory of gravity.
7. **What is still missing, as a register.** Dynamical lengths, units, coupling to matter,
   any limit (IMG-08, OWE-46, TFQM `quantum_gravity_gaps.md`).

**Maps test:** not run. A finite holonomy calculation needs its own transport and gauge
terms; deriving a metric, dynamics or GR equations is an additional obligation.
**TFQM feeds:** `19_finite_qg`, `33_loop_quantum_gravity`, `14_finite_gauge`.
**Move first:** `FrontierAreaSpectrum.lean` (port off Mathlib) and the Regge deficit
receipts already partly in omega_codex (TFQ-0682).

---

## Milestone 8. Black holes: a cut whose report map loses its fibre

Finite only. No claim about astrophysical black holes.

1. **Horizon as a report map with a fibre that cannot be read back.** DER-12 (horizon
   morphism), DER-34 (finite distinction horizon), DER-43 (observer descent).
2. **Entropy of the fibre.** Count of the fibre in the Codex's coding terms (DER-501,
   DER-502; real-valued entropy owed, OWE-59).
3. **Entropy versus min cut on one finite patch.** TFQM
   `ADS-HAPPY-ENTROPY-MINCUT-TARGET` and `FrontierHappyMincut.lean` concern one explicit
   20-qubit patch. Their 380 contiguous intervals include 340 equalities and 40 cases with
   entropy + 1 = min cut; all satisfy entropy ≤ min cut. Preserve the deficits as controls,
   not a universal equality claim. The continuum RT formula stays imported
   (`ADS-RT-2006-SOURCE`); the toy-to-duality bridge stays open (`ADS-HAPPY-TOY-NOT-DUALITY-GAP`).
4. **Area in counted units.** TFQM `LQG-AREA-SPECTRUM-EXACT-TARGET` with the smallest
   nonzero level at spin one half.
5. **Full-state reversibility versus report recovery.** A normalized linear U with an
   explicitly verified inverse on the declared amplitude carrier is reversible. Raw
   K K† = p I needs normalization and an appropriate coefficient extension. Mass keeping
   alone does not give injectivity: the population matrix [[1,1],[0,0]] merges both basis
   states while preserving total mass. Even an invertible full-state update can lose
   recoverability after projection to a report; state the two questions separately.
6. **Where it stops.** Page curves, Hawking radiation and the information problem: open or
   imported; one register line each.

**Maps test:** not run. Bind each fibre/count/cut claim to the specified finite model;
retain both equalities and counterexamples before proposing a physical bridge.
**TFQM feeds:** `32_ads_cft`, `33_loop_quantum_gravity`.
**Move first:** `FrontierHappyMincut.lean` (core-only, no `Classical`).

---

## Milestone 9. P versus NP: search against checking

P versus NP stays open (OWE-51). The milestone is what the maps reading says about cost.

1. **The checker is a reach.** DER-702, DER-703; the checker written as a rule system of
   the Codex (rung 7, owed).
2. **NP as a map with a short certificate.** DER-191 over a declared cost model; Cook–Levin
   imported (OWE-52); OWE-62 (the classes agree with the standard ones).
3. **Hardness of search over a family of presentations.** OWE-119.
4. **Clifford boundary and simulation resources.** DER-9821 gives finite symplectic
   conjugation; DER-9822 gives the stated stabilizer-weight results. DER-9823 shows T
   leaves the Pauli-preserving family and HT has infinite order. That algebraic boundary
   does not prove a classical simulation lower bound. Declare the circuit family,
   non-Clifford resource count, output task and approximation terms before making a cost
   claim. Compare with [Bravyi--Gosset's T-count-dependent algorithms](https://arxiv.org/abs/1601.07601).
5. **Peeling correctness and bounded search.** DER-11000 proves soundness and completeness
   of its peeling relation; Rust checks declared finite search fixtures. OWE-9000 retains
   pruning and candidate-count obligations. Report discovery and independent certificate
   checking costs on specified instances. No general complexity separation or guarantee
   for growing k follows; do not label the outstanding search problem perfected.
6. **Φ₁ coefficient dichotomy.** OWE-58: a linear programme over Q, conjectured NP-hard
   over Z/p on 2-complexes. Ties the L1 repair minimum (Milestone 3) to hardness.
7. **Sign cancellation as a cheap presentation.** TFQM `FSP-INVOLUTION-PAIR-CANCELLATION`,
   `FSP-MERON-CHARACTER-CANCELLATION`: finite cases where a signed sum has a sign-free
   presentation. Not a claim on the sign problem.

**Maps test:** not run. Freeze encoding, family, requested answer and resource measure;
checking a finite witness does not settle search hardness or OWE-51.
**TFQM feeds:** `29_computation` (genesis to Turing computation, the TM0 output-form
gap), `26_fsp` (finite lemmas only), `atlas/archive/090_computation_complexity_pvnp`.
**Move first:** `MeronCharacter.lean` (core-only, no `Classical`) and the
`29_computation` C1 separation replay nodes.

---

## Milestone 10. Reasoning: an engine that keeps its terms

The engine goal: a reasoning engine that keeps its claims within its terms and evidence.
Transfer rule: specify the result's contract, then integrate it with the existing
Anomalon/Woland runtime and PFP owners using a local benchmark. A Codex theorem, a workflow
declaration, an executed check and a scientific interpretation remain different evidence.

1. **A claim is a node with terms and a receipt.** The Terms rule as a data type the
   engine emits (`Terms`, `supplies_terms`, `holds_on`), checked by the same validator as
   the DAG.
2. **Witness independence as a proposed slice.** No DER-10603 exists in the pinned DAG;
   assign a node only after the statement and evidence are registered. Distinct names,
   digests or model sessions do not establish independent observations. Retain subject,
   predicate, evidence-span and lineage bindings and a control that counts the same
   underlying observation only once. State whether independence is logical, evidential
   or statistical and supply the corresponding test.
3. **Summary sufficiency for the next update.** Milestone 3.9 motivates a test, not an
   established L2 calculus of arguments. Define the argument-state carrier, update,
   readout quotient and independent original-task checker. Exhibit equal-summary states
   requiring different outputs, or prove descent on the declared family. Compare any
   richer pairing representation with the baseline under the same resource budget.
4. **Contextual inconsistency detector.** Arguments that are locally fine and do not glue
   (Milestone 4, sub-derivation 4) as a Woland check. Freeze problems, evaluator, baseline
   and budget before comparison; a named model or service is not an independent oracle.
5. **Hella's prompt geometry.** Map the prompt to its milestone, available checks and open
   obligations. Route an open flagship problem to a bounded subproblem, counterexample
   search or explicit residual; its open status is not a blanket ban on investigating it.
6. **Record-relative determination.** Use DER-160's formal record-fibre determination
   laws as a specification. They are Prop-valued, not already a computable agent knowledge
   checker. Fibre enumeration and the agent-level interpretation need separate terms and
   evidence before giving them the meaning "I know this from this record".
7. **Shared contract, separately checked engines.** Propose frozen problems and adversarial
   vectors for Woland, swarm3 and TFQM make_it_better. Share a conformance oracle when
   appropriate; retain separate implementations where checker independence is claimed.
   Include invalid/null replies, transplanted or missing checker evidence, interrupted
   custody, duplicate signals and changed claims. Record actual per-engine runs, resource
   use and unavailable capabilities. These are proposed V1 tests, not completed acceptance
   evidence. Hold final transfer families outside adaptive selection feedback.

**Maps test:** not run. Require actual original-task checks, counterexamples and replay on
the declared argument presentations; role names and packet shape do not establish success.
**TFQM feeds:** `04_authorization` (proposal against reporting alphabet), `23_engine_custody`
(authority-effect ceiling), `30_constructor_theory` (tasks, possibility).
**Move first:** `04_authorization` terminal classes (`tfq_0330`) and replay packet
(`tfq_0331`).

---

## Converting TFQM into omega_codex

At the pinned TFQM revision its [README inventory](https://github.com/dbccpage/theory_of_finite_quantum_mechanics/blob/f43c985bca04093e658e66168ce156bb3b5233f3/README.md)
records 1,026 DAG nodes. Selected labels include 301 PROVED_LEAN, 190
COMPUTATIONALLY_CHECKED, 196 OPEN, 77 IMPORTED_ASSUMPTION and 3 ADMITTED_PRIMITIVE;
these are source inventory labels, not fresh verification in this PR. The pinned `lean4/`
subtree contains 1,788 `.lean` files: 1,171 ordinary files and 617 generated contract files,
with 1,492 contract theorem challenges intentionally left open. Raw file counts are not proof counts.
The pinned Codex DAG has 173 IDs beginning TFQ-; check existing equivalents before porting.

TFQM pins Lean 4.35.0 in `lean4/lean-toolchain`; Codex pins 4.33.0 and uses core-only
dependencies. Audit the full import closure, compile with the destination toolchain and
report every selected theorem's actual axiom dependencies against its module-specific
policy. Absence of a direct Mathlib import or a `Classical` token is not that audit.

Proposed order of moves, one milestone at a time, each move a node with Lean in `lean4/`,
Rust in `code/rust`, a write-up in `dag/derivations`, and a receipt row:

| Wave | Entry files (TFQM `lean4/`) | Source audit; destination proof still owed | Milestone |
|---|---|---|---|
| A | `InterferenceNonDescent`, `FiniteHilbertBoundary`, `Complexification` | core-only import closure inspected | 3 |
| A | `CausalOrder`, `NoSignallingCore` | core-only import closure inspected | 6 |
| A | `FrontierHappyMincut` | core-only import closure inspected; 40 strict deficits retained | 8 |
| A | `LggrFiniteResults` (pushforward, parity holonomy) | core-only import closure inspected | 2 |
| A | `MeronCharacter` | core-only import closure inspected | 9 |
| B | `PhaseBlindFiber`, `ComplexFieldSelection` | Mathlib port | 3 |
| B | `FrontierMyrheimMeyer`, `FrontierAreaSpectrum` | Mathlib port | 6, 7 |
| B | `AdmissionFloor` | Mathlib port (`Fintype`) | 1 |
| C | `ClassicalActionWave` | `Classical` triage | 5 |

Wave A has **eight entry files**, with a transitive local source-import closure of twenty
modules at the pinned TFQM revision: BornPairingBoundary, CausalOrder, Complexification,
ContinuousDynamicsFork, Core, FiniteHilbertBoundary, FreeLinearization, FrontierHappyMincut,
HWKernel, HilbertWalkPhaseBlindPresentation, InnerProductAdmission, InterferenceNonDescent,
IrreversibleFork, LggrFiniteResults, MeronCharacter, NoSignallingCore, PermutationUnitary,
PhaseFiber, ReversibilityGate and TensorCompositionBoundary (each under `lean4/`, suffix
`.lean`). Source inspection found no external imports or explicit `Classical` use in this
closure. No destination compilation or theorem-dependency audit was performed here.

Not moved: source records and imports that only cite outside papers (they stay in TFQM and
are cited); float scripts (for example the Regge scripts beside the exact `TFQ-0100`).
Before wave A, check each file's theorems against omega_codex for a duplicate under another
name; the 173 TFQ nodes already here were registered from earlier waves.

## What lands from this plan

No derivation lands from this plan. The first implementation slices proposed, in order:
Milestone 1.1–2 (dependency ledger and extended bounded grammar), Milestone 5.1 (scoped
registration of the pinned phase-kernel work after its own review), Milestone 3.6 (a precise
conditional selector statement before any claimed bridge closure), and TFQM wave A.

Each slice must retain its terms, exact statement, source revision, negative controls,
execution evidence and remaining obligations. No DAG status, theorem count or V1 capability
changes merely because a target appears in this document.

## Review controls and remaining verification

The review corrected source/status mismatches against the pinned DAG: OWE-3464 is already
discharged by DER-11020; DER-9162 concerns calibrated transport; DER-9821/9822/9823 have
different algebraic and computational scopes; the proposed witness-independence slice has
no registered node. Preserve the existing counts and historical receipts.

Retain at least these controls when implementing the relevant slices:

| Target | Required control or scope boundary |
|---|---|
| Maps test | Equal reported input, unequal required output; a vocabulary-only rewrite cannot pass |
| L1/L2 comparison | Three-cycle example in 3.4: weighted costs 5 versus 3 |
| Report descent | Hadamard equal-input-square pair with unequal output squares |
| Phase dynamics | Characteristic-zero converse terms; p = 7 failure of repeated phase-kernel closure |
| Finite causal walk | Cyclic successor is not strict order; scalar nearest-neighbour obstruction |
| HaPPY patch | All 340 equalities and all 40 strict deficits, not only equality cases |
| Reasoning transfer | Missing/changed receipts, same observation counted twice, interrupted recovery |

This repair changes only this plan and its current FILE_RECEIPTS row. The review checks
source identities, node references, milestone inventory and LF-normalized file hash/size;
it does not claim new proof-kernel execution. The full native receipt gate remains the
existing command:

```text
cargo test --offline --manifest-path code/rust/Cargo.toml -p checks_g09 --test test_file_receipts
```

Cargo, rustc, Lean and Lake were unavailable in this review environment. That native gate
was not completed here; source inspection and scoped byte checks do not substitute for it.
