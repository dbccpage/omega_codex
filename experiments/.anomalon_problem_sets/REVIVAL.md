# Anomalon Problem Sets — Revival Analysis

Date: 2026-12-26. Base: main `0f9863741a3d2344439e8faa27432c5f9d47b900`.

These eleven folders arrived on the day Jeremy discovered the Primitive
Difference (now Witnessed Difference) and Projection Obstruction ideas and
added renormalization of LLM responses to Omega Engine V0. Each folder is
assessed below against what the repo has learned since: Projection
Obstruction, Witnessed Difference and the demand/report fiber law, the
two-reports obstruction, observer-relative nonidentifiability, Aleph /
AlephIR, and the estate's own refutations.

Verdict key: (i) answered · (ii) refuted as posed · (iii) sharpened into a
finite/checkable problem · (iv) still open, obstruction named.
Estate citations are to paths verified in the tree at the base commit.
Nothing in the ANA folders themselves was edited in this pass.

---

## ANA000000001 — Causal Set Theory as Sheaf Extension

**Key question.** Which locally finite posets are manifold-like, and is
there a single structural (sheaf-descent / universal-property) criterion
that decides it?

**What the repo has learned since.** The estate now owns live causal-set
code: `code/rust/sciences/physics/relativity/general_relativity/causal_set.rs`
(Benincasa–Dowker action, sprinklings) and a sprinkling-obstruction module,
`code/rust/math/information_theory/information/lorentz_sprinkling_obstruction.rs`;
a uniform-grid sprinkling derivation is in the DAG
(`dag/derivations/08_spine/der_15032_uniform_grid_sprinkling.md`). Against
that, the folder SOLUTION's headline — "manifold-like ⟺ η_C is an iso ⟺ F
is a sheaf" — is a framing, not a proved equivalence, and the sheaf/causal
bridge family it belongs to was refuted/bounded as stated by the estate's
006 crosswalk (PR #1420; see the fence in
`fm/lean/Aleph/Sciences/ALEPH_OWNERS.md`). The folder's own table already
concedes the causal-set Hauptvermutung is an open conjecture in the
literature. A further finite obstruction the folder does not engage:
Kleitman–Rothschild-type orders dominate the space of finite posets, so any
finite manifold-likeness test is a statement about a named class of
posets, never about "posets" simpliciter.

**Verdict: (iii) sharpened.** Drop the universal-property claim. The finite
problem: fix the estimator suite already in `causal_set.rs` (Myrheim–Meyer
dimension, volume–cardinality, BD action) and a named test class
(sprinklings into 2D/4D Minkowski at fixed N and density vs.
Kleitman–Rothschild and layered adversarial orders); determine, with exact
thresholds, which estimators separate the classes and where each fails.
**Smallest next step:** extract the manifold-likeness test described in
the folder's Rust-port doc, re-run it against the current `causal_set.rs`
on a fixed seed set, and record per-estimator pass/fail — the folder's
claims currently rest on the v0-era engine, not the live owner.

## ANA000000002 — Born Rule from Sheaf Structure

**Key question.** Can the Born measure be derived from a quantum presheaf
and decoherence functional over a causal set, with H¹(C, Q) controlling
the classical/quantum boundary?

**What the repo has learned since.** This is the folder the estate has
already judged. The 006 sheaf/Born/causal crosswalk (PR #1420) refuted
the bridges as stated; `fm/lean/Aleph/Sciences/ALEPH_OWNERS.md` records
that no `*Sheaf*` owner exists in Aleph or Sciences and instructs checking
the crosswalk before asserting any such bridge. The SOLUTION's four-part
theorem is therefore not available to revive: item 1 is a definition of
P(A) := D(A,A), not a derivation of the Born rule; item 2's "iff" was
never proved; item 4 (third-order interference vanishing "due to local
finiteness") misattributes Sorkin's condition, which is a hypothesis on D,
not a consequence of finiteness. What survives in the estate is the finite
Born/Gleason core in `fm/lean/Aleph/Sciences/Physics/Quantum/` (the Born
family and `GleasonBornCompletion`): Born-type conclusions from explicit
finite Gleason hypotheses, priced as hypotheses — the opposite direction
from deriving them out of sheaf geometry. `omega_engine_upgrade_002.md`'s
"Theory Validated" list for this folder is exactly the refuted claim set
(see PROGRAM.md).

**Verdict: (ii) refuted as posed.** Revival, if any, is the finite
question: which of the finite Gleason hypotheses are *forced* by a
specified finite causal carrier, checkable carrier-by-carrier. That is a
new, smaller problem; the sheaf derivation is closed.

## ANA000000003 — The Sign Problem (PAPERS 1–2)

**Key question.** (Paper 1) Is sign-freeness of a lattice fermion model
classified by a Z₂ holonomy class — bipartite ⟺ sign-free? (Paper 2) Does
frustration bound the magic gap of fermion-to-qubit encodings?

**What the repo has learned since.** This folder grew into a programme:
ANA-320-FSP. Its mature results cut both ways. The exact-rational Gate E
counterexample (ledger row MERON-GATE-E in
`atlas/ANA-320-FSP/paper_claim_ledger.md`) refuted a positivity claim by
computation — the estate's method working as intended — while the G3/G4
closure claims in the same lineage were later *withdrawn by the programme
itself*. The archive grading salvaged the estate's only full meron-cluster
implementation, `src/review/meron_cluster.rs` (Chandrasekharan–Wiese), and
`src/review/magic_gap.rs`. Paper 1's classifier, as its own text half
admits, is graph bipartiteness (2-colorability) restated in cohomological
vocabulary — true, finite, and not new; and ANA000000004's
`sign_problem_sheaf_formulation.md` §4.1 already lists the standard
counterexamples to any purely topological reading (stoquastic
Hamiltonians, Majorana representations, bipartite half-filling symmetry).
Paper 2 already corrected itself: the quantitative bound is false; the
surviving conjecture is qualitative — frustration > 0 implies no encoding
eliminates the sign problem.

**Verdict: (iii) sharpened, with an open core.** The finite part (Paper
1's five-lattice scan) is a checkable computation, currently *reported,
not recomputed* against live owners. The qualitative conjecture is
(iv)-open: sign problems are representation-dependent in general, so the
conjecture needs its encoding class named before it can be true or false.
**Smallest next step:** run the salvaged `src/review/magic_gap.rs` on
Paper 2's Jordan–Wigner table (2/4/6 fermions at half-filling) and
reconcile the numbers exactly; then state the qualitative conjecture with
an explicit encoding class (JW, BK, and local encodings) as its domain.

## ANA000000003 — TQFT as Categorical Functor (Frobenius Algebras)

**Key question.** Implement 2Cob and verify computationally that 2D TQFTs
are exactly commutative Frobenius algebras.

**What the repo has learned since.** The classification is a known
theorem (Abrams 1996, Kock 2004), so nothing here is open mathematics;
the folder's value is as a verification target. The estate has no Lean
owner for it: the one `FrobeniusAlgebra.lean` in the tree
(`fm/lean/Math/NumberTheory/PadicHodge/...`) is a namesake from
p-adic Hodge theory, not the TQFT classification — a name match, not an
owner. The compositional machinery the folder reaches for (generators,
relations, string diagrams) is the part the programme actually built
elsewhere: operads (`omega_engine_operads/`, the Moscow operads line) and
the salvaged string-diagram compiler work in `src/review/`.

**Verdict: (iii) sharpened.** The finite problem: over exact rationals,
take A = k[x]/(xⁿ) for n ≤ 4 with the folder's structure maps; enumerate
all generator words up to a bounded length; verify (a) the Frobenius and
(un)itality relations hold, (b) Z(Σ_g) = Σᵢ λᵢ^(2−2g) for the computed
handle-operator eigenvalues at small g, and (c) decomposition
independence — two words for the same surface give the same map. Finite,
exhaustive, and in the estate's exact-arithmetic discipline.
**Smallest next step:** the bounded word-check for n = 2, g ≤ 2; a Lean
owner is earned only after the finite check exists.

## ANA000000004 — The Hard Problem of Consciousness

**Key question.** Is H¹(N, Q) ≠ 0 for a neural causal set *identical to*
phenomenal consciousness, with IIT's Φ the same obstruction measured as a
Kan-extension gap?

**What the repo has learned since.** Two things, both fatal to the claim
as posed. First, the folder's own code does not compute what the claim
needs: `quantum_presheaf.py`'s `CechCohomology` computes H¹ from the
nerve's graph topology (the operator content enters only through a scalar
decoherence parameter) — a point `open_problems.md` problem 1 already
made against this codebase (see PROGRAM.md, P4). An integer computed from
a toy graph is a property of the toy. Second, the repo's identification
results apply verbatim: a consciousness verdict issued from reports is a
decoder, and observer-relative nonidentifiability
(`fm/lean/Aleph/0.2.3.1.7.ObserverRelativeNonidentifiability.lean`) plus
the two-reports obstruction bound what any report-only classifier can
decide. That does not solve the hard problem; it shows the folder's
biconditional is untestable in principle from the data its own formalism
allows — there is no independent phenomenal measurement to check the
"iff" against. The zombie rebuttal in the PROBLEM ("H¹ is a functor of
the causal structure, so zombies are impossible") assumes the identity
it is meant to prove. Custody note: the SOLUTION file exists byte-identical
in two places in this folder (root and `SOLUTIONS/`); not edited in this
pass.

**Verdict: (ii) refuted as posed.** The folder's most defensible content
is a theorem about the model, not about experience:
`SOLUTIONS/consciousness_code/h1_monotonicity_theorem.md` — monotonicity
of the Čech 1-coboundary norm under quantum channels.
**Smallest next step:** restate that theorem with exact hypotheses and
verify it on the folder's own finite fixtures (`run_cptp_test.py` and
siblings, which parse and are runnable in principle); keep every
consciousness word out of the statement.

## ANA000000005 — The Snake Lemma

**Key question.** Computationally verify the snake lemma over Zⁿ and
build the long exact sequence from it.

**What the repo has learned since.** The theorem is classical and true;
what the estate has is abstract homology in Lean
(`fm/lean/Math/AlgebraicTopology/IntegralHomology/` and neighbours) and
an *external*, non-canonical file carrying snake/five/nine-lemma material
(`fm/lean/External/cslib-frontier-main/.../SnakeFiveNineLongExactSchanuelAndHilbertSyzygy.lean`).
No estate owner does the *computational* snake over Zⁿ — kernels and
cokernels via Smith normal form with exact integer arithmetic. That is
precisely the shape of problem this programme is now good at: finite,
exact, and checkable with controls that can fail.

**Verdict: (i) answered as mathematics; (iii) as an estate task.**
**Smallest next step:** exhaustive verification over all commutative
diagrams with Z²→Z² maps and entries in {−1, 0, 1}: construct δ by the
folder's chase, then check exactness at all six nodes of the snake
sequence by SNF. If the bounded census passes, a Lean port is a
known-form exercise against the Math homology owners.

## ANA000000006 — Spectral Sequence of the 4E Cognitive Filtration

**Key question.** For the filtration of a neural presheaf by the 4E levels
(embodied/embedded/enacted/extended), is d₂ ≠ 0 — is enacted cognition
irreducible to embodied + embedded?

**What the repo has learned since.** As posed, d₂ is *undefined*, not
nonzero: the 4E levels are a cognitive-science taxonomy, and the folder
never defines a functorial assignment of levels to subcomplexes of a
specific cochain complex, so there is no filtered complex whose spectral
sequence could be computed. Its six "falsifiable predictions" are not
falsifiable — any computed page can be re-narrated. The estate does own
real spectral-sequence mathematics in Lean
(`fm/lean/Math/AlgebraicGeometry/IntersectionTheory/ProjectionFormula/`,
Tor-page spectral sequences), which proves the machinery is formalizable
the moment the filtered complex is an actual mathematical object.

**Verdict: (ii) refuted as posed (undefined, not false).**
**Smallest next step toward the (iii) residue:** take one finite complex
that actually exists — the nerve complex of the ANA000000004 toy model —
declare a concrete 4-stage filtration of it by simplex type, compute the
spectral sequence over exact rationals, and report the pages. The result
is a finite fact about that named complex; no cognitive semantics attach.

## ANA000000007 — FTL as Causal Category Obstruction

**Key question.** When do added superluminal links between
spacelike-separated events create closed timelike curves, and is the
obstruction homological?

**What the repo has learned since.** Two of the folder's load-bearing
claims do not survive contact with the definitions. Prediction 4
("number of CTCs = β₁ of the extended graph") is false: β₁ of the
*undirected* graph counts undirected cycles, and every diamond in a poset
(a < b < d, a < c < d) is an undirected cycle with no directed cycle and
no CTC — ordinary causal sets are full of them. A directed cycle is a
property of the directed graph (equivalently: the extension fails to be
a partial order), decidable directly by cycle detection; homology is
the wrong instrument. The Layer-2 "theorem" (bidirectional FTL always
creates a CTC) is true by construction — the pair {(a,b), (b,a)} *is* a
2-cycle — and its Minkowski-sprinkling hypothesis does no work. The
Alcubierre layer restates the standard null-energy-condition obstruction
in categorical vocabulary. What is live: the estate's causal-set owner
(`code/rust/sciences/physics/relativity/general_relativity/causal_set.rs`)
and `lorentz_sprinkling_obstruction.rs` can carry the honest finite
question. (`conversation_notes.md` in this folder is a 1,067-line raw
conversation log, noted for the record.)

**Verdict: (iii) sharpened.** The finite problem: for sprinklings at
fixed n and density from the live `causal_set.rs`, enumerate *all*
spacelike pairs and compute exactly what fraction of single unidirectional
link additions close a directed cycle (transitive-closure reachability),
and how the fraction moves with n. That is prediction 3 with its quantifiers
made honest. **Smallest next step:** that enumeration at small n, exact
counts, no homology anywhere in the pipeline.

## ANA000000008 — Black Hole Information Paradox as Sheaf Descent Failure

**Key question.** Is the information paradox the failure of a quantum
presheaf to glue across a horizon, with the Page curve given by H¹(t)?

**What the repo has learned since.** The identification I(t) = H¹(C_t, Q_t)
is asserted, not derived: the folder's H¹ is a discrete, topology-only
quantity (see ANA000000004 above and PROGRAM.md P4), while the Page curve
is a state-dependent entropy; identifying them is the same move the 006
crosswalk refuted in the Born case. The actual literature's progress on
the Page curve (island/replica-wormhole computations) lives entirely
outside this folder's formalism. The estate's finite gravity owners
(`fm/lean/Aleph/Sciences/Physics/Relativity/`: `FiniteQFTAndGravity`,
`GaugeBlackHoleRegularity`, `GravityProxyVsReggeSum`, …) make no
Page-curve claim. In current programme language there is a *formal
analogy* worth one sentence and no more: an exterior report that merges
interior distinctions the global demand separates is the two-reports
obstruction shape — an analogy of form, not a derivation of any curve.

**Verdict: (iv) still open as physics; (ii) for the folder's specific
H¹ = Page-curve identification.** **Smallest next step:** the finite toy
of PROGRAM.md P3 (Page-curve universality in a finite horizon model) —
it tests the toy model's curve shape, and its result must be reported as
exactly that.

## ANA000000009 — Lawvere's Fixed-Point Theorem

**Key question.** Derive Cantor, Russell, Gödel, and Turing from the
single Lawvere diagonal theorem, giving the engine a formal account of
its own limitations.

**What the repo has learned since.** The theorem is real, classical, and
short; Cantor and Russell instantiate it cleanly. The folder's Gödel
corollary as written is loose — numbering plus a two-valued
"provability" object does not yield incompleteness without the
diagonal lemma and consistency hypotheses made explicit (Yanofsky's
treatment, which the folder cites, is the careful version). The
programme did absorb the diagonal pattern where it matters: Lawvere is
cited by live Aleph owners (`fm/lean/Aleph/0.0.0.0.0.MinusOne.lean`;
`fm/lean/Math/WitnessedDifference/UniversalImageDescent.lean`), and the
operational descendant of "the engine cannot certify itself" is the
estate's fail-closed authority rule — a system may not promote its own
reports to verified status. That rule, not a self-reference engine, is
what the folder's Layer 4 actually became.

**Verdict: (i) answered as mathematics.** Revival in finite form
(iii): for Y = Bool and |A| ≤ 3, enumerate *all* maps φ : A → Y^A and
confirm exhaustively that none is point-surjective (the finite Cantor
census), and dually that every point-surjective φ into a finite Y^A
forces a fixed point for every endomorphism of Y.
**Smallest next step:** that enumeration — small, exact, and a genuine
finite companion to the theorem rather than a re-narration of it.

## ANA000000014 — The Unreasonable Effectiveness of Category Theory

**Key question.** Can shared structure across domains be detected
mechanically — functor enumeration, adjunction detection, a "Rosetta
matrix" of cross-domain effectiveness?

**What the repo has learned since.** The folder's SOLUTION is the most
honest document in this set: it labels its results "illustrative only,
not evidence", lists what was not done, and concedes the tools "prove
nothing about unreasonable effectiveness" without real domain models.
The PROBLEM's headline quantities do not survive: the "adjunction gap"
effectiveness score is never given a definition that could be computed,
and prediction 4 (a common core "larger than either domain alone") is
incoherent as stated. But the folder's finite instinct — *when does
structure in one carrier faithfully represent structure in another* —
is a question the programme has since answered in the case that matters:
for carriers with interpretation maps, a lawful transport exists iff a
kernel inclusion holds, proved in
`atlas/ANA-006-COGOPS/004_carrier_relative_first_contact/lean/CarrierBridge.lean`,
with the fiber law (`fm/lean/Math/InformationTheory/ReportFiberDescent.lean`)
as the general form. "Effectiveness of domain i for domain j" became,
in practice, "does a decoder/transport exist, and what does it merge".

**Verdict: (iii) sharpened.** Drop the Rosetta matrix. The finite residue:
adjunction detection between *named, non-toy* finite categories by
exhaustive functor enumeration — the folder's own minimum-viable bar
(10+ objects, at least one adjunction between genuinely different
domains, not two relabelings of a 2-element poset).
**Smallest next step:** implement functor enumeration for categories of
≤ 6 objects and run it on the folder's Baez–Stay-style examples,
reporting adjunctions found or their absence as a finite fact.

---

## Cross-cutting note

Every folder's original framing reaches for category/sheaf vocabulary as
the *explanation*. The repo's consistent finding since — in the 006
crosswalk refutations, the fiber law, the ANA-320 withdrawals, and the
first-contact verdict — is that the vocabulary only earns its place when
it is replaced by a finite carrier, a named demand, and a check that can
fail. The revivals above are exactly the places where that replacement
can still be carried out.
