# Ten milestone derivations (plan, 2026-11-17)

A plan, not a result. It registers no node and moves no count. Written for Jeremy from a
read of PR #293 (Schrödinger from our terms, with the swarm3 runner and the p = 5 census),
`dag/derivations`, `dag/derivation_dag.json` and `dag/codex_spine.json` on main 9589b424,
and `dbccpage/theory_of_finite_quantum_mechanics` (TFQM) at its current main.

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

Test form used in this plan. For each milestone, write its main statement as:

> a family of presentations P_i, maps f_ij between them, and a readout r;
> the result says which readouts descend along which maps, and what a map costs.

The hypothesis **fails** for a milestone if its main statement needs an object that is not
a presentation, a map or a readout (for example, a supplied real number with no presentation,
or a step rule with no map form). Milestone 2 builds the test; each later milestone ends
with one line "maps test: passes / fails / not yet" so the answer accumulates in one place.

## Do not stake a milestone on these

One line each; none is a milestone target.

- **Fermion sign problem.** Removing the sign for every local model is NP-hard (Troyer and
  Wiese 2005). TFQM `26_fsp` keeps its finite cancellation lemmas; they feed Milestone 9
  only as examples of a cheap presentation.
- **P versus NP.** Open (OWE-51). Milestone 9 is about what the maps hypothesis says about
  search against checking, not about settling it.
- **Black-hole information problem, full quantum gravity.** Open in physics. TFQM
  `QG-FULL-THEORY-COMPLETION-OPEN` already records this; Milestone 8 stays finite.
- **A value of ħ from bookkeeping.** Already a landed negative in PR #293 §7: the reduced
  denominator D(N) is forced, the numerator and a physical ħ are not.

## Order

| # | Milestone | Sub-derivations | Maps test today |
|---|---|---:|---|
| 1 | The left side: where the floor is, and pushing it further left | 7 | not yet |
| 2 | Families of presentations and their maps | 6 | built here |
| 3 | L1 to L2: two presentations of one object | 9 | passes on terms |
| 4 | Back from L2 to L1: Born weights and the observer | 6 | passes on terms |
| 5 | Dynamics: Schrödinger from our terms | 7 | passes, except the limit |
| 6 | Special relativity: maps that keep the cone | 6 | not yet |
| 7 | General relativity: curvature as a frame map that does not close | 7 | passes in finite form |
| 8 | Black holes: a cut whose report map loses its fibre | 6 | not yet |
| 9 | P versus NP: search against checking, cheap and dear presentations | 7 | passes as a framing |
| 10 | Reasoning: an engine that keeps its terms | 7 | not yet |

---

## Milestone 1. The left side

**Where the floor is today (R1 of the spine, status "met, with two-ness borrowed").**
U0 is a supplied carrier with a free partner map covering one orbit through a propositional
witness (OWE-203, DER-800, DER-801). Selecting an end gives the oriented comparison
(DER-802, DER-102, DER-333). What is still borrowed:

- the host logic (OWE-01) and its two-ness: two-ness enters at sum, Prop and two-constructor
  inductives, and no map, kept property or one-point former creates it (DER-401); a
  statement covering every host former is open (OWE-201);
- the carrier as a type with equality before any difference (leak L2 of the 2026-11-14
  review; apartness-first branch DER-805, DER-806);
- the partner map as a function on a pre-given carrier (U0 still has a "set of places");
- a next step (OWE-07): nothing on main derives that anything happens next;
- a common bill grammar to compare floors across signatures (DER-804 open part).

TFQM's floor is further right: `PG-ROOT-DIFF-STRUCTURE` is an admitted typed coproduct
`PrimitiveDifference ⊔ Structure`, with `PG-INERT-DIAMOND` (`<>` as inert inscription) and
`TFQ-0000`/`TFQ-0001` (the gap between inscription and difference). Its useful pieces for
the left side are `PG-ADMISSION-FLOOR` (no cut on a subsingleton), `PG-COLLAPSE-BARRIER`,
`PG-HISTORY-REPORT-CRITERION` and `PGW-REPLAY-NECESSITY`; several of these already sit in
omega_codex as TFQ-03xx nodes in `03_finite_obstruction/`.

**Sub-derivations**

1. **Floor ledger.** For every theorem on R1, list which host pieces it uses (Prop, Eq,
   inductive two-ness, function types, quotient) by a Rust scan of the Lean term, not only
   the Lean axiom report. Output: one table, R1 node by host piece. Builds on DER-800..804,
   DER-401. Owed: the scanner (Rust, in `code/rust`).
2. **OWE-201 by a syntactic universe.** A deep embedding of the host formers (Unit, Empty,
   Π, Σ, subtype, quotient) with an interpretation lemma: every closed code over a sort with
   at most one point denotes a sort with at most one point. Moves DER-401 from "three
   classes" to "every former in the grammar". Lean core, one file.
3. **Grammar-wide minimum of bills.** Make DER-804's open part computable: enumerate every
   bill up to size k in the eight-production Build grammar, order them by the
   interpretation preorder, list the minimal ones. Rust census plus Lean replay of the
   minima.
4. **Floor without a global carrier.** State the floor as a presheaf of local two-place
   pictures with no global set of places; gluing (a global carrier) becomes a term rather
   than the start. Hypothesis from the 2026-11-14 review. Lean core, one file; the test is
   whether DER-800's unique occurrence modulo exchange survives without a global carrier.
5. **Floor without equality.** Restate U0 over a setoid with only an apartness relation
   (no Lean `Eq` on places) and check which of DER-800..803 survive. Builds on DER-805,
   DER-806, DER-90.
6. **The first step as a term, settled.** Record as one node that no floor alone yields a
   step (fixed point repeats, two-state carrier repeats by step two, DER-56 lemmas) and that
   a step is a term (OWE-07). Mostly a registration of existing negatives.
7. **The shortest word that states the floor.** Using the Codex's own word encoding
   (DER-703, marks with one separator), measure the shortest checker input that states each
   floor candidate (U0, D2, presheaf floor, setoid floor). "Further left" then has a
   measured meaning: a shorter certified word with the same theorems.

**Proposals to break the habit** (not built; one-line reason each)

- *Presheaf floor Lean file* (sub-derivation 4): it removes the one global object every
  floor so far starts with.
- *Syntactic-universe Lean file* (sub-derivation 2): the only route to OWE-201 inside Lean
  core.
- *Bill census in Rust* (sub-derivation 3): turns "most basic" from an argument into a
  sorted list.
- *Shortest-word measure* (sub-derivation 7): uses presentations to rank floors, which is
  the project's own claim that presentations come before computation.
- *Reverse the arrow of the spine.* Start from a theorem on R5 (DER-600, sameness of finite
  presentations decided) and strip terms one at a time until it stops holding; record the
  last term standing. A floor found from the top may differ from the one built from the
  bottom.
- *Banned-vocabulary swarm.* Run swarm3 with a `left_side` family: five seats must describe
  U0 without the words set, element, equal, two, function, type; an adversary marks each
  host notion that sneaks back in. Cheap, laptop only, and its output is a leak census.
- *Zero-rule rewriting census.* Enumerate every rewriting system with one mark and at most
  three rules of length at most three (Rust), and find the least system whose reach
  relation carries an irreflexive pair. TFQM's `<>` inert inscription becomes a measured
  starting point instead of a slogan.
- *Lean without Prop's two.* Try to state the floor in a universe where `Prop` is used only
  through one fixed proposition, and record exactly which DER-800 theorems need a second
  one. Settles whether Prop is where two-ness comes in for this floor.
- *Drop the partner map.* Replace the involution by a symmetric relation with no function
  form (only "x and y are partners"), and check whether DER-801's involution law comes back
  from coverage alone.

**Owed after Milestone 1:** OWE-201, OWE-200 (separation of BinarySelection from
UniqueChoice), DER-804 open part, OWE-07 kept as a term.
**Maps test:** not yet. The floor is an object; the test passes only if sub-derivation 4
shows it as a presheaf, which is a family of maps.
**TFQM feeds:** `01_pregenesis` (PG-ADMISSION-FLOOR, PG-COLLAPSE-BARRIER,
PG-HISTORY-REPORT-CRITERION, PGW-REPLAY-NECESSITY), `02_genesis` (regime events).
**Move first:** PG-ADMISSION-FLOOR (Lean `AdmissionFloor.lean`, needs a port off Mathlib
`Fintype`); PGW-REPLAY-NECESSITY.

---

## Milestone 2. Families of presentations and their maps

The common object of Milestones 3 to 10, and the test of the hypothesis.

1. **Number families as presentation families.** Z/N, Z[ζ_N], Z[√2], Q, the dyadic tower,
   with reduction, inclusion and Galois maps between them. Builds on DER-174..177,
   DER-80, DER-262. Owed: OWE-47, OWE-48, OWE-49.
2. **Which readouts descend along which maps.** One statement covering DER-600 (sameness
   decided), DER-41 (faithful transport), DER-118 (image adjunction), PR #293's
   "Z[ζ_p] versus F₁₁" counterexample (`finite_field_breaks_the_histogram_converse`).
3. **Identity of presentations with automorphisms.** DER-700, DER-701; the untruncated form
   is a settled negative inside Lean (OWE-350, DER-701 `xorObs_aut_not_from_host_eq`).
4. **Gluing as the place where a family has no global presentation.** DER-116 (Specker),
   DER-9161, DER-132 (natural sections), DER-361 (weak excluded middle).
5. **Cost of a map.** The price of deciding sameness (DER-600 `n*m - 1` rounds) and the
   probe costs of rung 4 (DER-122) as costs of maps.
6. **The maps test itself.** A checker (Rust) that reads a DAG node's statement fields and
   flags any main object that is not a presentation, map or readout; run it over the main
   line of each milestone. A machine receipt for the hypothesis, not a vote.

**Maps test:** this milestone builds it.
**TFQM feeds:** `06_wdp`, `34_genesis_to_higher` (HoTT model, univalent-universe import),
`35_foc035_observer_presheaf` (pushforward functor, parity holonomy).
**Move first:** `OPS-PUSHFORWARD-FUNCTOR-LEAN` and `OPS-PARITY-HOLONOMY-LEAN`
(`LggrFiniteResults.lean`, core-only, no `Classical`).

---

## Milestone 3. L1 to L2: two presentations of one object

The centre of the plan. Jeremy's reading: L1 weights are Born weights, and L1 and L2 are two
presentations of one object. The bridge IMG-03 is IMAGINED today.

1. **L1 from extensivity.** Weighted L1 gauges from disjoint replicas (TFQ-0357,
   DER-11040). On main.
2. **Normalization and the L1 defect.** DER-9701 (QM_020 Theorems 1, 2a, 7). On main.
3. **The L2 form.** Finite l2, Cauchy–Schwarz, l2 ≠ l1 (DER-9700). On main.
4. **Joint A: L2 projection equals L1 repair iff the graph is a cactus.** OWE-3464, draft
   PR #274 (foundations thread). With TFQ-0357 weighted L1 fixed.
5. **The half step.** Phase as exactly four Gaussian half steps of the exchange (DER-262),
   cheap phases and the eighth-turn boundary (DER-9820..9824).
6. **One term instead of three.** The 2026-11-16 phase-origin pass found that one term (a
   reversible mixing step, linear in a power chart, conserving total weight) forces
   |amp|² = L1 weight and gives OWE-15, with OWE-14 following and OWE-16 avoidable. Register
   that as the bridge's terms, replacing OWE-14/15/16 as the IMG-03 route.
7. **Shift invariance plus mass keeping selects the quadratic phase.** PR #293 §3 and §7:
   in Z[ζ_p] the mass-keeping shift-invariant kernels are exactly the quadratic ones
   (p = 3, 5, 7 census; every odd prime by the cited planar-function theorem); the forward
   direction in Lean for every odd prime (`row_orth`, `row_diag`). Register as one node;
   discharges OWE-3123 for prime p.
8. **The map between the two presentations.** State squaring (L2 → L1) and dephasing
   (DER-263) as one retraction with its section, and say which readouts descend along it
   (Milestone 2, sub-derivation 2). This is the "two presentations of one object" claim in
   checkable form.
9. **What L1 to L2 means for reasoning.** L1 aggregates independent witnesses additively
   (extensivity); L2 lets two lines of evidence cancel. Finite test: TFQM
   `L1-QM122-PHASE-BLIND-FIBER-INTERFERENCE` (a population report that cannot carry the
   update), read as "a vote count that cannot predict the next round". Feeds Milestone 10.

**Owed:** IMG-03 (closed by 6 to 8 if they land), OWE-118 (amplitudes add, stays a term),
OWE-3464, OWE-3181 (QM_020 Theorem 4 certificate names).
**Maps test:** passes on terms (the object is a pair of presentations and a retraction).
**TFQM feeds:** `07_l1_emergence` (L1-GS000-EDGEWISE-L1, L1-WDP-CH08-C01-REPLICA-L1,
L1-FRAMEWORK-KKT-CERT), `08_l1_to_l2` (QM_020, QM_062 U(1) selector, QM_122;
`repair_to_hilbert.md`), `09_finite_hilbert`.
**Move first:** `InterferenceNonDescent.lean`, `FiniteHilbertBoundary.lean`,
`Complexification.lean` (all core-only, no `Classical`); then `PhaseBlindFiber.lean` and
`ComplexFieldSelection.lean` (need a port off Mathlib).

---

## Milestone 4. Back from L2 to L1: Born weights and the observer

1. **Dephasing as one theorem.** Classical is a retract of quantum via dephasing (DER-263,
   not yet stated as one theorem).
2. **Two-outcome Born from L1.** From Milestone 3 sub-derivation 6.
3. **Finite frame additivity.** The open part of IMG-04 (`frame_additivity_terms`).
4. **Contextuality as a gluing failure.** Specker triangle (DER-116), Bell fragments
   (DER-9161), the noisy-triangle and signed Bell reconstructions in
   `03_finite_obstruction/`.
5. **Gleason for d ≥ 3, imported.** A known theorem; registered as an imported term with
   its finite fixtures, not re-derived.
6. **The observer as a map.** Report fibres (TFQ-0323), record-relative determination
   (DER-160), IMG-02's causal-diamond observer functor in its finite part.

**Owed:** IMG-04, frame additivity. Gleason stays imported.
**Maps test:** passes on terms (an observer is a readout map; contextuality is a family
without a glued section).
**TFQM feeds:** `10_finite_qm_core`, `12_finite_qm_structure` (Mermin–Peres on a finite
cochain, superposition as a quotient fibre), `09_finite_hilbert` (Gleason route
`tfq_0307`), `35_foc035_observer_presheaf`.
**Move first:** Mermin–Peres cochain node (`tfq_0250`) and the strong-contextuality
equivalence (`tfq_2504`).

---

## Milestone 5. Dynamics: Schrödinger from our terms

PR #293 is the start. Its §5 verdict: in finite form as far as the student, one step
further (quadratic step cost forced), not yet the limit, ħ, m, potential, Born.

1. **Register the phase-kernel swarm** (`phase_kernels_swarm/`: ħ denominator, mass
   keeping, cycle, root order, place cost p = 5) as DAG nodes with Lean in `lean4/` and
   Rust in `code/rust`. Unblocked since #288.
2. **Gauss sum modulus.** |G(a)|² = p for prime p (OWE-3123), from sub-derivation 1.
3. **Place-dependent cost.** Classify mass-keeping, self-composing kernels beyond p = 5
   with the equivalence fixed (diagonal gauge, global phase, simultaneous site relabelling,
   onsite phase kept apart). The swarm3 problem `phase_kernels_place_cost.md` is posed.
4. **A potential.** A site phase z^(−V(x)) inside the sum and what mass keeping then allows
   (Step 13 of PR #293, no node today).
5. **Clock scaling family.** Before the limit, fix a family of finite kernels, maps between
   their state spaces, compatible observables, a normalization and a clock scaling, and a
   quantitative defect along those maps (the precondition PR #293 names for OWE-120 item 2).
6. **Euler step against Cayley step.** I − iτH does not keep mass (OWE-4705); Cayley steps
   do (OWE-4699, OWE-4809). Finite, exact, already recovered as owed claims.
7. **The classical branch residual.** OWE-3012..3018 with TFQM's ring-with-derivations
   lemmas.

**Owed:** OWE-120 (the limit), OWE-118 (term), IMG-03 for K†.
**Maps test:** passes for 1 to 6 (kernels are maps between presentations of Z/p);
the limit (OWE-120) is the place it could fail.
**TFQM feeds:** `11_finite_qm_dynamics` (Hamilton–Noether, two generator arguments),
`20_continuum_interface` (`CAW-SCHRODINGER-RESIDUAL-IDENTITY`, `VAR-FISHER-EL-IS-Q-LEAN`,
`CAW-BRANCH-SUM-OF-EXACT-BRANCHES`).
**Move first:** `CAW-SCHRODINGER-RESIDUAL-IDENTITY` and `VAR-FISHER-EL-IS-Q-LEAN`
(`ClassicalActionWave.lean`, core imports, but 11 mentions of `Classical` to triage before
any move).

---

## Milestone 6. Special relativity: maps that keep the cone

1. **Rational boosts as a group.** DER-9708 (boosts keep the squared interval); add
   composition (velocity addition in rational form) and the inverse.
2. **Cone order from succession.** A strict order on events from the step relation
   (needs OWE-07 as a term); TFQM `CQFT-FINITE-STRICT-POSET-SPACELIKE`.
3. **No-signalling as factorization.** TFQM `CQFT-NO-SIGNALLING-PRODUCT-LEAN`; ties to
   Milestone 4's gluing.
4. **A finite walk with a maximum speed.** A mass-keeping kernel on Z/p whose one-step
   support is {−1, 0, 1} (a checkerboard walk) has a light cone; compare its dispersion
   with Milestone 5's quadratic one. Known in the literature (Feynman checkerboard, quantum
   walks); recover, do not claim.
5. **Dimension from counting.** Myrheim–Meyer ordering fraction (TFQM
   `CQFT-MYRHEIM-MEYER-ORDERING-FRACTION-TARGET`).
6. **Scale is not kept.** Dilation keeps the cone order and scales the interval by L²
   (OWE-6393): which map changes the readout.

**Owed:** OWE-07 (term), IMG-02.
**Maps test:** not yet; passes if 1 and 4 show the interval as the readout kept by one
family of maps.
**TFQM feeds:** `31_causal_qft`.
**Move first:** `CausalOrder.lean` and `NoSignallingCore.lean` (core-only, no `Classical`);
then `FrontierMyrheimMeyer.lean` (needs a port off Mathlib).

---

## Milestone 7. General relativity: curvature as a frame map that does not close

1. **Corner holonomy.** A frame carried round a cube corner comes back turned by one
   quarter turn (DER-11301, merged with #285 fixes).
2. **Discrete Gauss–Bonnet and the Bianchi identity.** DER-53, TFQ-0682.
3. **Regge action and its finite Euler–Lagrange step.** Sum of hinge deficits times hinge
   sizes; vary one length and read the discrete equation, as DER-336 does for the path
   action. Toward IMG-08; OWE-46.
4. **A ruler that varies, or only a coordinate change.** PR #293 §6: at p = 5 mass keeping
   admits place-dependent costs, and 480 canonical self-composing tables exist. Decide which
   of them are a site relabelling (no curvature) and which carry a holonomy that does not
   close. This is the test of "gravity as a presentation mismatch".
5. **No global rational frame.** DER-9162 ((H, T) with c = 1/2 has no rational frame):
   state it as a family of local frames with no glued global one (Milestone 2,
   sub-derivation 4).
6. **Area spectrum and 6j symbols as finite fixtures.** TFQM LQG targets, kept as fixtures,
   not as a theory of gravity.
7. **What is still missing, as a register.** Dynamical lengths, units, coupling to matter,
   any limit (IMG-08, OWE-46, TFQM `quantum_gravity_gaps.md`).

**Maps test:** passes in finite form (curvature is a holonomy, that is a map round a loop).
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
3. **Entropy equals min cut in a finite tensor network.** TFQM
   `ADS-HAPPY-ENTROPY-MINCUT-TARGET` (Lean, hand-encoded HaPPY patch); the continuum RT
   formula stays imported (`ADS-RT-2006-SOURCE`) and its derivation open
   (`ADS-HAPPY-TOY-NOT-DUALITY-GAP`).
4. **Area in counted units.** TFQM `LQG-AREA-SPECTRUM-EXACT-TARGET` with the smallest
   nonzero level at spin one half.
5. **A reversible step keeps the record.** A mass-keeping kernel (Milestone 5) is a
   bijection on presentations; what an observer outside the cut can recover is a readout
   question (Milestone 2).
6. **Where it stops.** Page curves, Hawking radiation and the information problem: open or
   imported; one register line each.

**Maps test:** not yet; passes if 1 to 3 are one statement about a report map's fibre.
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
4. **Cheap and dear presentations.** Gottesman–Knill (DER-9821): booked phases at quarter
   turns keep a presentation cheap to simulate; the eighth-turn boundary (DER-9823) is where
   it stops being cheap. Known results; the reading is that quantum advantage, if any, lives
   where a presentation leaves the cheap family.
5. **Peel one form and cubic fibres.** DER-11000 (perfected), OWE-9000 (branch-count bound);
   the cubic-fibre problem is known (restriction degree stability), 30 of 31 Carlet rows
   reproduced. A concrete family where search and checking differ in measured cost.
6. **Φ₁ coefficient dichotomy.** OWE-58: a linear programme over Q, conjectured NP-hard
   over Z/p on 2-complexes. Ties the L1 repair minimum (Milestone 3) to hardness.
7. **Sign cancellation as a cheap presentation.** TFQM `FSP-INVOLUTION-PAIR-CANCELLATION`,
   `FSP-MERON-CHARACTER-CANCELLATION`: finite cases where a signed sum has a sign-free
   presentation. Not a claim on the sign problem.

**Maps test:** passes as a framing (complexity is the cost of a map between a problem's
presentation and its answer); it settles nothing about OWE-51.
**TFQM feeds:** `29_computation` (genesis to Turing computation, the TM0 output-form
gap), `26_fsp` (finite lemmas only), `atlas/computation_complexity_pvnp`.
**Move first:** `MeronCharacter.lean` (core-only, no `Classical`) and the
`29_computation` C1 separation replay nodes.

---

## Milestone 10. Reasoning: an engine that keeps its terms

The engine goal: a reasoning engine that does not lie. Transfer rule: each result here goes
into Omega Engine (Bolin swarm, Woland, Hella), PFP and Anomalon with a local benchmark.

1. **A claim is a node with terms and a receipt.** The Terms rule as a data type the
   engine emits (`Terms`, `supplies_terms`, `holds_on`), checked by the same validator as
   the DAG.
2. **Witness independence.** DER-10603 (test civ slice 1): when two witnesses count as two.
3. **L1 votes against L2 evidence.** From Milestone 3 sub-derivation 9: the engine keeps a
   vote count (L1) and a signed pairing of arguments (L2), and refuses an update that the
   vote count alone cannot carry (the phase-blind fibre).
4. **Contextual inconsistency detector.** Arguments that are locally fine and do not glue
   (Milestone 4, sub-derivation 4) as a Woland check; benchmark against Fable on a fixed
   problem set.
5. **Hella's prompt geometry.** Classify an incoming prompt by which milestone it touches
   and whether its target is on the "do not stake" list above; answer "open, here is the
   register line" instead of attempting it.
6. **Record-relative determination.** DER-160 (factivity, introspection, refinement, sound
   gates) as the engine's rule for "I know this from this record".
7. **Shared contract, separate engines.** The Woland V1 acceptance tests exported as frozen
   problems plus adversarial vectors that Woland, swarm3 and TFQM make_it_better all run
   (decision 2026-11-17); never one shared checker.

**Maps test:** not yet; passes if 3 and 4 run as readout maps on argument presentations.
**TFQM feeds:** `04_authorization` (proposal against reporting alphabet), `23_engine_custody`
(authority-effect ceiling), `30_constructor_theory` (tasks, possibility).
**Move first:** `04_authorization` terminal classes (`tfq_0330`) and replay packet
(`tfq_0331`).

---

## Converting TFQM into omega_codex

TFQM's DAG has 1,026 nodes (301 Lean, 190 computationally checked, 196 open, 77 imported,
3 admitted roots); its `lean4/` has 1,788 files, 261 of them importing Mathlib. omega_codex
already holds 173 TFQ-numbered nodes, mostly from `03_finite_obstruction`, `06_wdp` and the
spine. omega_codex is Lean core-only (propext and Quot.sound), so every Mathlib file needs a
port, and every `Classical` use needs triage, before it moves.

Proposed order of moves, one milestone at a time, each move a node with Lean in `lean4/`,
Rust in `code/rust`, a write-up in `dag/derivations`, and a receipt row:

| Wave | Files (TFQM `lean4/`) | Core-only today | Milestone |
|---|---|---|---|
| A | `InterferenceNonDescent`, `FiniteHilbertBoundary`, `Complexification` | yes | 3 |
| A | `CausalOrder`, `NoSignallingCore` | yes | 6 |
| A | `FrontierHappyMincut` | yes | 8 |
| A | `LggrFiniteResults` (pushforward, parity holonomy) | yes | 2 |
| A | `MeronCharacter` | yes | 9 |
| B | `PhaseBlindFiber`, `ComplexFieldSelection` | Mathlib port | 3 |
| B | `FrontierMyrheimMeyer`, `FrontierAreaSpectrum` | Mathlib port | 6, 7 |
| B | `AdmissionFloor` | Mathlib port (`Fintype`) | 1 |
| C | `ClassicalActionWave` | `Classical` triage | 5 |

Not moved: source records and imports that only cite outside papers (they stay in TFQM and
are cited); float scripts (for example the Regge scripts beside the exact `TFQ-0100`).
Before wave A, check each file's theorems against omega_codex for a duplicate under another
name; the 173 TFQ nodes already here were registered from earlier waves.

## What lands from this plan

Nothing yet. The first landings proposed, in order: Milestone 1 sub-derivations 1 and 2
(floor ledger, syntactic universe), Milestone 5 sub-derivation 1 (register the swarm
kernels, already unblocked), Milestone 3 sub-derivation 6 (the one-term bridge), and TFQM
wave A.
