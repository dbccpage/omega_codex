# Four Omega Codex products, one shared experiment

**Current scope, 2026-11-14:** this product exploration is stopped and retained
as planning reference. The user's priority is Omega Engine and understanding
what Codex's theoretical models can support. The [original planning record](https://github.com/dbccpage/omega_codex/blob/1649d8e876808c92e2251b5a35438ead2dc29954/plans/omega_products/README.md)
records that decision and the parked S5 proposal. There is no active compiler,
hardware or S5 build programme and no scheduled physical restart. The dated
proposal and subsequent evidence below are preserved; their original next-step
language is not current authorization.

Design record, 2026-11-13. This is the requested product map and proposal, not an implemented reconstruction slice. The source revisions, evidence boundaries, and checked declarations are in [PROVENANCE.md](PROVENANCE.md). The four legacy roots were inspected read-only; nothing was imported or removed.

Subsequent agreed work: [S1 implementation and verification](s1/REPORT.md) records
the shared hidden-chord contract and executable AutoP profile. The proposal
below remains the original broader design; S2 and later slices have not begun.

The viable common programme is **a mathematics of witnessed transformations, an executable language for those transformations, physical kernels for their expensive operations, and an agent system that composes them**. The common object carries a presentation, allowed observations, permitted transformations, certificates, residual obligations, and an explicit bill of resources.

My proposed discipline name is **Witnessed Transformation Mathematics**, under the existing **Omega Codex** name. The language can be **AutoP/Ω**, with a versioned executable profile. **ATPU** remains the device family. **Omega Engine** composes agents and these tools. These are working names, not novelty claims.

| Product | Deliverable in this proposal | What is plausible within the bounded programme |
|---|---|---|
| Mathematics | A common mathematical object, notation, dependency map, and six research branches | A useful finite calculus with explicit bridges; a few new composition results after agreement |
| Language | [LANGUAGE.md](LANGUAGE.md): one semantics for objects, functions, relations, and effects | A small interpreter/compiler profile and checked lowering for selected kernels |
| Hardware | [HARDWARE.md](HARDWARE.md), [schematic](atpu_c5_schematic.svg), and [pin netlist](atpu_c5_netlist.tsv) | A real wired cochain circuit; subsequently a physical run of the existing FPGA checker |
| Agent systems | [EXPERIMENTS.md](EXPERIMENTS.md): applications, baselines, ablations, and effort limits | A laptop swarm experiment with explicit evidence and a physical backend |

There is no present basis for claiming a completed replacement for HoTT, category theory, representation theory, computational science, or quantum theory. Nor is there evidence of a processor that rivals NVIDIA across its workloads. There is a credible way to build a small, coherent product family and find out whether its distinctive combination earns an advantage.

**1. The mathematical centre**

The question is: **what must be retained, observed, supplied, or changed for a requested distinction or transformation to become possible, and what does that cost?**

At the formal modelling layer, start with a supplied package

\[
\mathcal W=(X,Q,\operatorname{obs},T,\operatorname{step},C,\operatorname{check},\operatorname{cost};A).
\]

Here `X` is a carrier of presentations; `Q` a declared family of questions; `obs` their readings; `T` permitted transformations; `step` their semantics; `C` certificates; `check` a specified checker; `cost` a resource accounting model; and `A` the admissions needed to interpret all of this. Partial operations return an explicit residual or stop. This package is a proposed organising definition. It is not already a single theorem in the DAG.

This is downstream of the primitive question. The inscription `<>` does not itself supply a set, a clock, an evaluator, a topology, composition, or a physical substrate. OWE-01 through OWE-04 record substantial supplied structure; DER-331 and DER-333 explicitly retain host two-ness. A physical circuit later supplies voltage states, wires, causal propagation, and a measurement protocol. Those are engineering premises, not deductions from the inscription.

For total deterministic actions (or actions completed with explicit refusal states), a central existing pattern is

\[
x\approx_Q y\quad\Longleftrightarrow\quad
\forall w\in T^*,\ \operatorname{obs}_Q(w\cdot x)=\operatorname{obs}_Q(w\cdot y).
\]

This is behavioural equivalence under all admitted finite continuations, not just equality of today's screen. DER-39 proves the corresponding greatest invariant relation and quotient factorisation. A representation may discard a distinction only after establishing that the distinction is irrelevant to the declared observations and continuations. Changing those declarations can invalidate a previously safe compression.

For a linear finite cochain model with an admitted chain law, another existing pattern is

\[
C^0\xrightarrow{d_0}C^1\xrightarrow{d_1}C^2,
\qquad d_1d_0=0,
\qquad Q^1=C^1/\operatorname{im}d_0.
\]

The closure map descends to `Q¹`. A zero local defect need not imply a globally removable class. DER-51, DER-54, and DER-254 give precise versions and certificates. This supplies a particularly executable branch of the programme; not every obstruction in mathematics is thereby a linear cohomology class.

The price of information is a third branch. DER-340 supplies finite states, a free report, a required answer, deterministic non-mutating measurements, and prices. A fixed observation suite suffices iff it separates every equal-report pair that needs different answers. A finite adaptive tree attains the least worst-case read cost when feasible, and its optimum is no greater than the fixed-suite optimum. This does not yet cover arbitrary noisy, destructive, learned, or state-changing measurements, nor the cost of constructing the optimal tree.

**2. Notation**

Retain familiar notation wherever it already says the right thing. Add annotations for the distinctions the programme needs, rather than an entirely new alphabet.

| Symbol | Proposed use | Boundary |
|---|---|---|
| `<>` | The supplied primitive inscription | Not shorthand for the complete package `𝒲` |
| `x #₍q,w₎ y` | `w` witnesses separation of `x,y` by question `q` | A formal certificate and a physical observation record have different types |
| `x ≈Q y` | Equality of declared observable behaviour | Does not mean entity identity or unrestricted equality |
| `πQ : X → X/≈Q` | An admitted behavioural quotient | Descent of each operation must be shown |
| `f : X → Y`, `g ∘ f` | Typed transformation and sequential composition | Effect, admission, and cost compatibility are additional obligations |
| `f ⊗ g` | Composition of independent transformations | Independence is an established condition, not implied by the glyph |
| `α : f ⇒ g` | A specified comparison between transformations | Higher coherence is extra structure |
| `∂`, `d`, `[a]` | Chain boundary, cochain differential, quotient class | Reserve these for declared algebraic models |
| `Ob₍Q,R₎(x)` | A typed obstruction to task `Q` under permitted repairs `R` | It may be a separator, a counterexample, or an information deficit |
| `Φ₍Q,R,c₎(x)` | An attained minimum or infimum, explicitly distinguished | Always name task, comparison class, cost, and feasibility |
| `Γ ⊢A f : X → Y ! ε` | A proposed language judgement with admissions and effects | Not an existing Codex theorem |
| `⟨v, e, κ, ρ⟩` | Value, checked evidence, accounted work, execution receipt | A digest `ρ` is not mathematical proof or device attestation |

Use ASCII spellings in the language (`distinct`, `equiv`, `compose`, `tensor`, `boundary`, `obstruction`), with Unicode as optional mathematical display. Keep `Ω` for the programme rather than overloading it as a numeric cost or universal witness.

**3. The discipline's six branches**

| Branch | Current DAG foothold | What the combined discipline could contribute | What still has to be supplied or proved |
|---|---|---|---|
| Identity and HoTT comparison | DER-05, DER-39, DER-700, DER-701 | Relative identity, observable quotients, and explicit costs of distinguishing presentations | Full higher identity structure and univalence. DER-701 shows why ordinary Lean equality cannot retain all presentation automorphisms; OWE-350 remains open |
| Categories and higher structure | DER-31, DER-38, DER-360, DER-361 | Typed composition of presentations, transports, local sections, and their obstruction certificates | Coherent higher composition, general weak higher categories, and proofs that the proposed effect/cost annotations compose |
| Obstruction and repair | DER-13, DER-30, DER-51, DER-54, DER-254, DER-338–340, DER-342 | One account of existence, failure certificates, information needed to choose a repair, and the price of doing so | Bridges beyond the finite linear and explicitly supplied models; no automatic solver for arbitrary obstructions |
| Representation | DER-39, DER-41, DER-66, DER-330, DER-360 | Representations that state exactly which observations, solutions, symmetries, and costs they preserve | General module/representation theory, decomposition theorems, harmonic analysis, and useful comparison functors |
| Computation and computational science | DER-182, DER-187, DER-188, DER-191, DER-702–703 | Rewrite certificates, declared resource models, and a route from semantics to measured execution | Compiler correctness, realistic cost transport, numerical error models, experimental validation, and efficient algorithms |
| Quantum and physical models | DER-62, DER-94, DER-200, DER-259, DER-343–347; TFQ-0579 and TFQ-0695 | Exact finite amplitude, tensor, contextuality, and observation models with their admissions visible | Physical selection, the Born/Hilbert bridge, dynamics, instrument semantics, and empirical correspondence |

The quantum branch is downstream and optional. Classical Boolean circuits do not become quantum devices because cohomology or amplitude notation appears in their design. The Codex's current physics chapter explicitly treats these results as finite comparisons, not performed physical witnessing.

The HoTT distinction is substantive: univalence and higher inductive types are central to the existing subject, so an isomorphism quotient is not a substitute for the whole programme. See the primary [HoTT book description](https://homotopytypetheory.org/book/).

**4. A proposed dependency map**

The `P-*` labels below are proposal identifiers in this document only. They do not allocate DER nodes or change the existing DAG.

```mermaid
flowchart TD
  A[Admissions and primitive distinction: OWE-01..04, DER-01] --> B[Observation and behavioural quotients: DER-04,05,39]
  A --> C[Typed paths and rewriting: DER-31,182,702,703]
  A --> D[Finite obstruction and certificates: DER-51,54,254,342]
  B --> E[Priced observation: DER-338,339,340]
  C --> F[P-M: witnessed transformation package]
  D --> F
  E --> F
  F --> G[P-L: executable AutoP profile]
  G --> H[P-H: C5 wired kernel and existing ATPU checker]
  G --> I[P-S: Omega Engine adapters and swarm evaluation]
  H --> I
  F --> J[P-Q: separately admitted quantum and continuum branches]
```

The productive new theorem targets would concern the arrows: a compiler preserves a declared question; a transport preserves solution coverage; incremental updates agree with recomputation; a physical sample refines a finite specification under stated electrical assumptions; a composition preserves the promised evidence and resource limits. Existing component results do not prove this whole diagram commutes.

The discipline can be organised around the following rules. This is a proposed common presentation of existing patterns and explicit future obligations, not a new completed proof system.

| Rule | Mathematical content | Existing support or remaining obligation |
|---|---|---|
| Distinguish | A checked difference of readings witnesses a distinction relative to the stated question | DER-04/05 and the declared observation model; physical readings need their own adapter |
| Refine observation | With the same transitions, adding questions can only refine behavioural equivalence classes | Follows directly from the universal-quantifier definition; price monotonicity needs its own comparison model |
| Descend | If `x ≈ y` implies `f(x) ≈ f(y)`, `f` acts consistently on quotient classes | DER-05/39 supply relevant descent/factorisation patterns |
| Compose | `f : X → Y` and `g : Y → Z` produce `g ∘ f`, with all required premises retained | Typed path composition exists; composition of the proposed effects, certificates, and cost bounds still needs proof |
| Transport | A sound representation carries a checked solution; reflecting absence of solutions also needs coverage | DER-41, including the counterexample to soundness alone |
| Obstruct | A certificate can rule out every permitted candidate, not merely report that a search failed | DER-254: `Aᵀz=0` and `⟨a,z⟩=1` exclude `Au=a` over the declared F₂ carrier |
| Complete or change | Supply a discriminating observation, change the representation, or enlarge the permitted transformations | DER-338/339 show the read case. Each change records a new premise or task, rather than erasing the obstruction retrospectively |
| Certify a minimum | Combine a feasible candidate of cost `b` with a proof that every permitted candidate costs at least `b` | DER-51 and DER-342 provide particular instances; approximation needs a different judgement |
| Realise | A physical encoding and sampling protocol implement a finite operation under stated electrical assumptions | An engineering refinement obligation; the C5 circuit is a proposed instance |

This gives the research programme a recurring method: expose a distinction, state the observation/operation class, exhibit an obstruction or construction, account for completion, and preserve the result through representation changes. The objects can grow richer without pretending that the first carrier or the next admission was free.

Three particularly useful research questions are:

1. When can one representation simultaneously preserve behaviour, solution coverage, and a stated resource bound? DER-41 already warns that soundness alone can lose the only solution.
2. When does an information purchase reduce total work after accounting for acquisition, planning, transport, and checking? A cheaper read tree can still produce a slower implementation.
3. Which obstruction certificates survive distributed or physical composition without rechecking everything? This needs a real dependency/invalidation rule and a soundness proof, not just shared hashes.

These would make a coherent research discipline if they produce reusable theorems and applications across the six branches. Merely renaming existing structures would not.

**5. One example that joins all four products**

Use the repository's vertex names and edge order, unchanged:

`vertices = (0,1,2,3)`; `edges = (01,13,32,20,03)`.

The outer square follows `0 → 1 → 3 → 2 → 0`. The chord is `03`. Write its five edge bits as `(a,b,c,d,x)`. The two face defects are

\[
s_L=a\oplus b\oplus x,\qquad
s_R=c\oplus d\oplus x.
\]

Take outer bits `(0,0,0,1)` and permit flips of only `01` and `32`.

| Hidden chord | Face defects | Unique permitted minimum repair | Minimum flips | Outer parity |
|---|---|---|---|---|
| `x=0` | `(0,1)` | Flip `32` | 1 | 1 |
| `x=1` | `(1,0)` | Flip `01` | 1 | 1 |

The same visible report and the same optimal cost do not identify the action. Reading the chord or either full face parity does. If their declared prices are respectively `(3,1,2)`, reading the left face costs one and selects the correct edit. If edits also cost one in that unit, the total is two. These are abstract task prices, not claimed voltage, latency, or energy measurements.

Mathematics provides the lower bound and the attaining policy (DER-338/339). The language represents the case, read capability, permitted edit, and resulting evidence. Ordinary XOR gates calculate the physical face defects and test candidate vertex labels. The agent decides whether it has enough information, purchases the discriminating read, proposes the edit, and receives a checked answer or residual.

The finite model assumes the read is truthful and non-mutating. Physical implementation adds sampling and calibration assumptions. An agent applying the same pattern to prose still owes a faithful translation from prose to formal constraints. Lowering a contradiction measure by deleting or altering a true claim is not a success: DER-215 supplies a relevant zero-obstruction-without-fidelity counterexample.

**6. What would count as an advantage**

The strongest initial prospect is **less unnecessary work with the same checked result**: fewer observations, fewer repeated computations, fewer invalid proposals reaching expensive execution, and smaller reusable certificates. A spatial device may later make selected local algebra cheaper.

Combining language paradigms is already established: [Flix](https://doc.flix.dev/) combines functional, logic, imperative, effect, and Datalog facilities. Incremental work is established in [differential dataflow](https://www.microsoft.com/en-us/research/publication/differential-dataflow/). Host checking of supplied evidence has a long history in [proof-carrying code](https://www.cs.cmu.edu/~fox/pcc-bib.html). These are comparison points, not things Omega invented.

The candidate contribution is their particular integration with question-relative identity, explicit admission tracking, priced observation, typed obstructions, and the same finite contract through a physical kernel. Novelty and usefulness both remain to be demonstrated. [EXPERIMENTS.md](EXPERIMENTS.md) makes the proposed tests and stopping rules concrete.
