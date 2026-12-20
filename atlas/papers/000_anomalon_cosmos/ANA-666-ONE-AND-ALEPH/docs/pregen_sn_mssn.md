# From `<>` to a Directed Cut: Pre-Genesis, the $S(n)$ Tower, and MSS-N

**AuthorityEffect: None.**  
**Revision anchor:** `cde7b1a7a2d2a323ce7885288ad163cc3b827cd7` (the base recorded in the supplied consolidation ledger). All file and section citations below refer to that snapshot; older commit hashes appearing inside quoted receipts are treated as historical provenance, not as the working revision.

**Scope.** This manuscript reads three distinct objects together without identifying them:

1. **Pre-Genesis (ANA-000)** — what can be said from the bare inscription `<>` with no assigned semantics or transition rules.
2. **$S(n)$ (ANA-001-SN)** — the obstruction-guided development of presentations, its stage presentation $P_n$, glyph stock $S^n=g(P_n)$, and fresh-glyph increment $k_n$.
3. **MSS-N (ANA-002-MSSN)** — the externally specified 101-row specification atlas whose rows can be compared with $S(n)$ stages on declared Terms.

The organizing thread is the $S(n)$ tower: a demand exposes an obstruction, an admissible response either removes it through already admitted structure or extends structure at a stated cost, and the resulting presentation is compared—not automatically identified—with an MSS-N specification row.

**Evidential status.** The supplied consolidation ledger reports Lean-checked results under pinned toolchains, paper derivations, finite Python checks, and source-reported measurements. This synthesis does not re-run Lean, Cargo, or Python, and it does not quote exact Lean declaration names as independently verified. It cites claim IDs, file names, and section headings; where a declaration name would matter, the source ledger retains it.

---

## 1. Pre-Genesis (ANA-000): What `<>` Does and Does Not Supply

### 1.1 The external description and the internal regime

The bare inscription is

$$
\langle\rangle.
$$

An external reader can describe two visible marks. The internal regime—before any carrier, comparison, test, or successor has been declared—has no carrier element, no identity criterion, no rule, and no transition. The inscription is not silently identified with the empty word $\varepsilon$, the empty set $\varnothing$, `Unit`, `Empty`, or a numeral. Those are host encodings or additions, not consequences of the inscription.

A system whose transition relation is empty is **quiescent**:

$$
{\longrightarrow}_0=\varnothing
\quad\Longrightarrow\quad
\nexists y\,(x\longrightarrow_0 y).
$$

“No continuation is forced” is therefore a valid outcome, not a failure. Any next inscription is either an externally supplied inscription or the result of a newly declared rule. The blind-trial record reports that both trials and the full replay said no continuation was forced; two runs nevertheless proposed repetition only after adding terms such as positions, an identity criterion, and a reproduction rule (`docs/pregen/README.md`, “The blind trials”; `docs/pregen/pre_genesis_teaching.md`, “Trial record” and “Lessons”).

### 1.2 Repetition already requires Terms

Repeating `<>` is not free. To distinguish “the inscription remains” from “a second occurrence has been produced,” the regime needs at least:

- positions or stages;
- a criterion of sameness across occurrences;
- a persistence or copying rule;
- a stable alphabet.

Thus the self-loop `<> → <>` is already structure. The source record keeps two native branches: Trial 1’s quiescent branch and Trial 2’s repetition branch, and it does not select a canonical successor without an added selection rule (`docs/pregen/README.md`, “The blind trials”; `docs/pregen/pre_genesis_teaching.md`, §2).

### 1.3 External difference versus internal distinction

The record separates three levels:

$$
\text{external presentation}
\;\neq\;
\text{regime membership}
\;\neq\;
\text{internal distinction}.
$$

Supplying `<a>` changes the written inscription; it does not by itself add an internal observation, comparison, or state. Likewise, `<a>` and `<ab>` are externally different strings but may be internally observationally collapsed. The correct relation, when observational collapse is the declared policy, is regime-relative equivalence:

$$
x \approx_n y
\quad\Longleftrightarrow\quad
\forall o\in O_n,\; o(x)=o(y).
$$

When $O_n$ is empty, the equivalence is vacuous: `<a> ≈_n <ab>`. This is not literal string equality and not a quotient construction; it says the current regime has no operation that separates the pair (`docs/pregen/pre_genesis_primary_sources.md`, “Trial 1 verdict” and “The `<a>` vs. `<ab>` collision”; `docs/pregen/README.md`, “Separation and sufficient history”).

### 1.4 Separation, sufficient history, and collision

If two inputs have the same value under every declared observation, every function of those observations returns the same value for both. Therefore a task requiring different answers needs a separating observation or retained history. If `report : H → V` and `answer : H → S` are supplied and two histories share a report while differing in answer, no auditor using only that report can be correct on both (`docs/pregen/README.md`, “Separation and sufficient history”; `docs/pregen/pre_genesis_teaching.md`, §3).

The source records a constructive finite-listed version: for a list `hs : List H` with decidable report equality, first-match reconstruction returns the listed answer exactly when answers are constant on listed report fibers; off-image reports return `none`. The ledger records this as Lean-checked over listed histories, with an empty axiom dependency set for the eight declarations reported there. It does not settle the relation between the `List.find?` implementation and the independent structural-recursion `PregenConstructive` algorithm (`docs/pregen/pre_genesis_sources_and_listed_history.md` §4.2; `docs/pregen/README.md`, “Separation and sufficient history”).

**Claim IDs.** `ANA000-OWE-05` remains open: an explicit licensed interpretation connecting the received inscription to the occurrence structure is required. `ANA000-DK`, `ANA000-G3`, and `ANA000-U1` remain `PENDING`; `U1`’s `(2,1)` minimum is conditional on the declared `R2L` repair language, not an absolute cost of obtaining a distinction (`docs/pregen/README.md`; `paper.md` Part VI; `paper_claim_ledger.md`, Part VII).

---

## 2. The $S(n)$ Tower: Obstruction-Guided Presentations

### 2.1 What $S(n)$ is

$S(n)$ is the obstruction-guided development of presentations. It is not one unparametrized numerical recurrence and not an externally numbered specification atlas. Different demands, response grammars, and prior admissions can produce different sequences. Along a witnessed history $h$,

$$
S(h)=g(\operatorname{end}(h)),
$$

and $S^n$ is shorthand for the glyph stock along a particular history (`paper.md` Part VII §1.4).

The stage data are separated as follows.

| Symbol | Meaning |
|---|---|
| $P_n$ | the admitted presentation: grammar, operations, readout, retained commitments |
| $S^n=g(P_n)$ | primitive glyph stock of that presentation |
| $k_n$ | fresh-glyph cost of one certified continuation, when a feasible response exists |
| $m_{\mathcal A,c}$ | minimum under a declared response language and cost; $+\infty$ when none resolves the demand |
| $\Lambda_n$ | admitted operations |
| $\mathcal E_n$ | admitted expressions and constructions |

The additive law

$$
S^{n+1}=S^n+k_n
$$

is a **retention** law. Equal stock does not identify presentations:

$$
S^{n+1}=S^n \not\Rightarrow P_{n+1}=P_n.
$$

The source records `same_repair_different_rule` as one `Bool` readout of this split: the same zero-fresh-glyph repair is Rule I under one policy and a new zero-glyph operation under another (`paper.md` Part VII §1.3–§1.4; `docs/pregen/README.md`).

### 2.2 Obstruction and the response rules

For a report $r:X\to\mathrm{Rpt}$ and a need $q:X\to\mathrm{Need}$, the obstruction is

$$
O(a,b)
\;:=\;
S_R(C_R(r_a,r_b))
\;\land\;
\neg S_Q(C_Q(q_a,q_b)).
$$

Equivalently, in the equality specialization,

$$
O(a,b)
\;:=\;
r(a)=r(b)\land q(a)\ne q(b),
\qquad
O(a,b)\Longrightarrow \nexists f\,(q=f\circ r).
$$

Two rules govern the response:

- **Rule I — remove the obstruction** through already admitted structure;
- **Rule II — construct structure**: if Rule I cannot satisfy the demand, admit sufficient additional structure at minimum permitted cost, with an independent witness of sufficiency and an independent witness of necessity.

Rule I has priority. Adding fresh glyphs when an internal Rule-I repair suffices violates the priority condition. A response is not a repair merely because it changes the report; a post-processing of the report that leaves the need fixed is not a repair. The source keeps the demand, obstruction, admissible response, preservation condition, sufficiency witness, necessity witness, and Rule-I priority as distinct fields (`paper.md` Part VII §1.3–§1.6).

### 2.3 $k_n$, feasibility, and local minimality

Let $\mathcal F(P_n,\nu)$ be the set of lawful responses that preserve protected distinctions and satisfy demand $\nu$, and let $\delta_g(L)$ count new primitive glyph types admitted by response $L$. Then, when the set is nonempty,

$$
k_n=\min_{L\in\mathcal F(P_n,\nu)}\delta_g(L),
\qquad
S^{n+1}=S^n+k_n\ \text{under retention}.
$$

When $\mathcal F(P_n,\nu)$ is empty, there is no minimum and hence no $k_n$ supplied by that demand. The local minimum is

$$
m_{\mathcal A,c}(P,\nu)
=
\inf\{\,c(L): L:P\rightsquigarrow P',\ L\in\mathcal A,\ P'\text{ resolves }\nu\,\}
\in\mathbb N\cup\{+\infty\}.
$$

Fixing $P$ prevents replacing an obstructed report by an unobstructed one at the same budget. Minimality is always relative to four items: **the task, the starting presentation, the permitted responses, and the cost measure** (`paper.md` Part VII §1.4; §2.4).

| Minimality claim | Task | Starting presentation | Permitted responses | Cost |
|---|---|---|---|---|
| `ch03_counting_forces_minimal_lift` | separate `Fin (n+2)` from `Fin (n+1)` | the canonical stage with capacity $g$ | `LawfulLift` with capacity $g\mapsto g$ and zero-cost surjectivity condition | `addedGlyphs`, attained at $1$ |
| `g1_exact_threshold` | distinguish $n$ answers | single-mark alphabet policy | one glyph per answer, word length $=1$ | alphabet size $\ge n$ |
| `g3_binary_width_lower_bound` | distinguish $n$ answers | fixed-width binary words | maps into `Fin L → Bool` | word length $L\ge\lceil\log_2 n\rceil$ |
| `mu2_unary_unique_R2L` | separate ordered pair `(0,1)` on `R2L` | `R2L = (data := 2, forms := [], insts := [], rules := [], reqs := [(0,1)])` | valid two-item deltas | lexicographic `(item count, arity sum)`; attained at `(2,1)` up to datum swap |

The `SubsetSchedule` bound (`2^S - S`) is qualified to its declared subset-naming family, not all schedules. The `R2L` minimum counts two construction items and unary arity; it does not count generation of the two starting endpoints. The source notes that the two endpoint-marking responses are related by datum swap and are not the foundational `U₀→U₁` passage (`paper.md` Part VII §2.3–§2.4; `paper_claim_ledger.md`, Part VII §3a).

### 2.4 Distinctions, glyph types, and occurrences

Three counts remain separate:

1. **Number of required distinctions/values** — what the task must separate;
2. **Number of available glyph types** — the alphabet size or admitted primitive stock;
3. **Number of glyph occurrences** — word length.

A large value domain does not automatically force a larger glyph alphabet. One glyph type with concatenation distinguishes arbitrarily many lengths (`one_glyph_words_exceed_identity_capacity`, `listRep_injective`). Conversely, a fixed-width binary policy with two glyph types requires length $L\ge\lceil\log_2 n\rceil$ to encode $n$ values. And a two-glyph prefix policy can encode `Tally`, `BalInt`, `SnGauss`, and `SnGaussRat` without adding glyph types (`paper.md` Part VII §1.5, §3; `docs/mssn/mssn_levels.md`, Level 01 and Level 02).

Therefore a new demand can sometimes be met by reusing the existing alphabet:

- if a zero-fresh-glyph response resolves the demand by existing structure or comparison, then $k_n=0$;
- if the response changes grammar, positions, readout, or length coding without adding a glyph type, then still $k_n=0$ but $P_{n+1}\ne P_n$;
- if Rule I fails and a permitted response must add a fresh glyph type, then $k_n>0$.

The anti-cheat condition `zeroCost_surj` blocks zero-glyph lifts that secretly enlarge capacity by an oracle or untracked total map. A zero-glyph step is not automatically free of structure.

### 2.5 The broken symmetry: fewer glyphs does not mean no new demand

The source preserves several counterexamples that keep the tower honest:

- **Separated stopping.** On $X=\{A,B\}$ with $r=\operatorname{id}_X$, every need $q:X\to Q$ satisfies
  $$
  \nexists a,b\,O_{r,q}(a,b).
  $$
  Witnessed difference plus an identity report does not produce another obstruction. The model is `separated_no_obstruction`; one-step continuation from a separated stage is blocked (`ANA001-DEF-01`; `paper.md` Part VII §1.7).
- **Self-counting.** `{0,1,3}` has count `3` already inside the repertoire, so unrestricted “the count always lies outside its repertoire” fails (`ANA001-CNT-01`).
- **Zero-glyph structural growth.** A one-glyph alphabet with concatenation changes expressive capacity while glyph stock stays at one (`k_n=0`, $P_{n+1}\ne P_n$).
- **Empty/one-element first-report split.** The one-element carrier isolates failure of the report term; the empty carrier fails report and renew; a retain omission fails only retain (`ANA001-FR-01`).
- **Report collision.** A decoder from a report that identifies two distinct inputs cannot recover the need for both; `<a>` and `<ab>` can be externally distinct yet collapsed under a fixed report (`ANA001-RB-01`; `paper.md` Part VII §2).
- **Open renewal (`Q-08`).** `Tower`, `LengthSeparating`, and `TowerExpressible` are a **sufficient** package for `NovelSummary ∧ RenewAt` and for unbounded finite `FreshChain` towers in `SnRenewal`; they are not shown necessary and are not derived from bare `<>`. `consecutive_prefix_renews_without_pairwise_length_separation` shows pairwise length separation is not necessary for one tower. The enough-conditions derive renewal only after those Terms are supplied (`paper.md` Part VII §1.7; `paper_claim_ledger.md`, Part VII §3.10).

---

## 3. MSS-N: The Externally Specified Atlas and Its Crosswalk

### 3.1 What MSS-N is—and is not

MSS-N is an externally designed 101-row atlas of glyph languages, mathematical capabilities, and proposed interfaces (`MSS-0` through `MSS-100`). Each row supplies a proposed carrier, grammar or interface, acceptance obligation, negative counterexample, and successor rationale. The row’s evaluator names and error codes are proposed interface labels unless an implementation is linked. Specification coverage,

$$
C_{\mathrm{atlas}}(N),
$$

is not verified object-language capability coverage, and licensed depth

$$
D(k)
$$

counts an unbroken chain of machine-checked lift records. A complete row ledger supplies $C_{\mathrm{atlas}}(100)$ coverage; it does not show that `MSS-0` generated `MSS-100` or that every capability is implemented (`docs/mssn/README.md`, “The 101-row atlas”; `docs/mssn/mssn_levels.md` §1).

### 3.2 Three different numbered objects

The source explicitly separates:

| Object | Numbering means | What its next stage requires |
|---|---|---|
| Genesis $S(n)$ | an actual provenance-bearing derivation stage | a forced or licensed step inside that development |
| MSS-N | an external specification row / capability target | a separate licensed lift record |
| Symbol Game | host/proposer verification machinery | evaluation, not derivation |

The global invariant is **index non-identity**:

$$
\boxed{\mathrm{MSS}\text{-}2\neq S(2)}.
$$

MSS-2 specifies directed and obstructed relations. $S(2)$ retains inscriptions under observational collapse without directed cuts. The post-hoc crosswalk for those relations points to $S(3)$. The source also records that `mss2_ne_s2_base` refutes a specific cardinality identification for `carrierCard 2` versus `baseCard g`; it does not by itself rule out every possible mathematical realization called `MSS-2` or every possible presentation called $S(2)$ (`docs/mssn/README.md`, “The 101-row atlas” and “Glyphs and their manipulation”; `docs/mssn/mssn_levels.md` §1; `paper.md` Part IX, `GCA-C3-03`).

### 3.3 Declared successor, candidate lift, licensed lift

The Ascent Triad is the central MSS-N distinction:

$$
\text{declared successor}
\;\neq\;
\text{candidate lift}
\;\neq\;
\text{licensed lift}.
$$

- A **declared successor** is a row specification: an obligation or target.
- A **candidate lift** proposes a construction, metadata, or correspondence; it does not by itself establish that a transition is licensed.
- A **licensed lift** requires exhausted candidate repairs, a minimized extension, a verified retraction, and a passing host replay.

The current source record keeps $D=0$ for MSS-N: no row-to-licensed-lift chain is credited merely by row enumeration, a `COMPUTED` flag, a `PASS` from a candidate gate, or a post-hoc crosswalk. The candidate gate in the Rust detector evaluates supplied fields; it does not receive the resulting presentation and is not a license (`docs/mssn/README.md`, “Glyphs and their manipulation”; `docs/mssn/mssn_levels.md` §1; `paper.md` Part IX, `ANA002-GRAM-01`).

### 3.4 MSS-N format and grammar examples

MSS-N separates raw glyph inscriptions from profiles. For example, in the `raw_glyphs` public start, `<>`, `><`, and `<<<` parse as glyph strings; in the boundary-packet grammar, `<>` denotes the atomic uncarved ground token. A profile must declare spelling and token boundaries, grammar and start rule, layout, empty-input convention, and ambiguity policy. Syntax recognition is not unique decoding or semantic validity: `a:1/0>b:2` can be accepted by a syntax profile while division by zero invalidates its intended numeric interpretation (`docs/mssn/README.md`, “Glyphs and their manipulation”; `docs/mssn/mssn_levels.md`, Level 01 and `MSSN_020` in the corroborating ledger).

The atlas’s early rows specify Ground, Glyphs, directed relations and obstructed cuts, simplices, tower extension/retraction maps, rewriting, observation, and authority. Later epochs specify dependent contexts, sheaves and descent, obstruction, statistical structure, games, linear resources, proof kernels, finite quantum structures, gauge/gravity interfaces, verified numerics, relational data, provenance, and release (`docs/mssn/README.md`, table “The 101-row atlas”; `docs/mssn/mssn_levels.md` §2).

---

## 4. Worked Example: `<a>` and `<ab>` Across All Three Sources

### 4.1 Starting presentation: bare `<>`

**Starting presentation.** $P_0$ contains the bare inscription `<>`, no assigned semantics, no carrier element, no transition rule. The external reader sees two marks. The internal regime has no comparison, no identity rule, and no successor.

**New demand.** An external actor supplies `<a>` and `<ab>` and requires the internal regime to distinguish them. At $P_0$ this is not an internal transition; it is an external intervention. If the regime has no transition rule, quiescence remains a valid outcome.

**Obstruction.** Before any report or need is declared, the obstruction is pre-relational: there is no internal observation that can separate the two inscriptions. Once a constant report $r$ and a need $q$ separating the pair are supplied, the obstruction becomes an `O` pair:

$$
r(<a>)=r(<ab>),\qquad
q(<a>)\ne q(<ab>),
$$

so $O(<a>,<ab>)$ holds and no decoder $f$ with $q=f\circ r$ exists. This is the clean $S(n)$ form of the Pre-Genesis collapse (`paper.md` Part VII §1.3; `docs/pregen/README.md`, “Separation and sufficient history”).

**Proposed response A.** Add a one-bit predicate “payload length exceeds one”:

$$
p_{\mathrm{len}}(<a>)=0,\qquad p_{\mathrm{len}}(<ab>)=1.
$$

**Proposed response B.** Add “payload contains `b`”:

$$
p_b(<a>)=0,\qquad p_b(<ab>)=1.
$$

Both separate the target pair. They disagree on `<aa>`: $p_{\mathrm{len}}(<aa>)=1$ while $p_b(<aa>)=0$. Both require more than a bare predicate: positions and glyph identity are needed to define “length” or “contains.” That is exactly the Pre-Genesis lesson that mention, supply, designation, identity, and internal operation are distinct (`docs/pregen/README.md`, “The blind trials” and “Separation and sufficient history”; `docs/pregen/pre_genesis_teaching.md`, §2 and §3).

### 4.2 In the $S(n)$ vocabulary

**Stage presentation.** Let $P_n$ contain the externally supplied inscriptions and whichever observations have actually been admitted. Its glyph stock is $S^n=g(P_n)$. The demand is to resolve the need $q$ differing on `<a>` and `<ab>`. The obstruction is $O$ when the current report collapses the pair.

**Feasible responses.** The permitted response class matters:

- If the response may add a new observation predicate over already available glyphs, then `p_len` or `p_b` may cost zero **new glyph types** while changing presentation structure: $k_n=0$, $P_{n+1}\ne P_n$.
- If the response may only add a new primitive glyph type, then the cost is counted in fresh glyph types, and the two observation schemes may not be permissible at all without first admitting position and identity structure.
- If the permitted response is a directed binary relation between the two admitted inscriptions, that is a binary relation of arity two; it is not the same as a unary predicate.

The local minimum is therefore not “the smallest lift” in the abstract. It is

$$
m_{\mathcal A,c}(P_n,\nu)
=
\inf\{c(L):L\in\mathcal A,\ L\text{ resolves }\nu\},
$$

with the task, starting presentation, allowed responses, and cost fixed. If no response resolves the demand, the local infimum is $+\infty$; no $k_n$ is supplied (`paper.md` Part VII §1.4; §2.4).

**Counterexample to a unique minimal lift.** The two predicates `p_len` and `p_b` both separate the target pair but disagree on `<aa>`. If the task is only `<a>` versus `<ab>`, both are admissible one-bit responses. If the task includes `<aa>`, they are not equivalent. A quotient or equivalence relation is a further construction, not a consequence of having two separating predicates. This is the Pre-Genesis “two predicates disagree on `<aa>`” witness and the $S(n)$ requirement that minimality always name the task (`docs/pregen/README.md`; `paper.md` Part VII §1.4).

### 4.3 The MSS-2 / $S(2)$ / $S(3)$ crosswalk

MSS-2 specifies **directed and obstructed relations**, including an irreflexive directed pair such as $\langle ab\rangle$ and its obstructed form. $S(2)$ retains inscriptions under **observational collapse** and has no directed cut. The source therefore sends the directed-relation crosswalk to $S(3)$:

$$
\mathrm{MSS}\text{-}2
\;\not\equiv\;
S(2),
\qquad
\text{directed-relation crosswalk}
\;\longrightarrow\;
S(3).
$$

This is a post-hoc comparison on declared Terms, not a licensed lift. MSS-2 remains a declared specification row; $S(3)$ is the stage to which the source crosswalk points; neither fact by itself gives an attested lift record (`docs/mssn/README.md`, “The 101-row atlas”; `docs/mssn/mssn_levels.md` §1 and Level 02; `paper.md` Part IX, `ANA002-GRAM-01` and `GCA-C3-03`).

**What the comparison teaches.** The directed-relation response is structurally richer than either unary predicate: it uses two endpoints and an orientation. Under an item-count cost, a unary mark and a binary link can both count as one or two items depending on whether properties, assignments, and arity are counted. Under an arity-sensitive cost, the unary response and binary response separate. The source’s `R2L` example already displays this: two unary endpoint-marking responses attain cost `(2,1)` up to datum swap, while binary responses appear at `(2,2)` (`paper.md` Part VII §2.4). The `<a>`/`<ab>` example is the informal Pre-Genesis parent of that cost-sensitive comparison; it should not be promoted to a canonical stage assignment without the spelling/reader Terms.

### 4.4 Bridge left open by the sources

The $S(2)\to S(3)$ relation and the MSS-2 directed-relation crosswalk are not licensed by an explicit spelling bridge in the supplied material. The exact obligation recorded in the source is the item-to-glyph bridge (`TFQ-0514`, `glyphSpellingBridge`): given an item-cost minimum such as `(2,1)` on `R2L`, supply the spelling and reader Terms that determine how many fresh glyph types are required and quantify over rival encoders. Without that bridge, a `(2,1)` item minimum does not establish $k\ge1$ fresh glyph types (`paper_claim_ledger.md`, Part VII §3; Part VI §5; `docs/pregen/README.md`, “Open lift obligations”).

**Smallest check.** Take the two-point presentation with requirement `(0,1)` and no forms or instances; enumerate admissible two-item responses under a declared spelling/reader; count glyph types, glyph occurrences, and structural additions separately; then check whether the exact same response can be represented as a directed relation at the declared $S(3)$ crosswalk stage. If no reader maps the response to the target stage, record the bridge as open rather than inferring it.

---

## 5. Compact Crosswalk

| Source | Capability | Supplied Terms | Corresponding $S(n)$ stage, where supported | Evidence |
|---|---|---|---|---|
| Pre-Genesis (`docs/pregen/README.md`) | Bare `<>`; external description vs internal expressibility | `<>` as opaque inscription; no carrier, comparison, test, or successor | Boundary before $S(0)$; no stage assignment without first-admission Terms | “The blind trials”; “Separation and sufficient history”; `paper.md` Part VI §1–§2 |
| Pre-Genesis | Quiescence / no forced continuation | Empty transition relation; “no move” valid | No $S(n)$ stage is forced from $<>$ | Trial record; `paper.md` Part VII §1.7; `ANA000-OWE-05` |
| Pre-Genesis / $S(n)$ | First admission and first report split | Carrier, report label, renewed report; `cZero≠cOne` | $S(1)$ candidate only after first-admission Terms are supplied | `ANA001-FR-01`; `paper.md` Part VII §1.2, §2.1; `docs/mssn/mssn_levels.md` Level 01 |
| $S(n)$ (`paper.md` Part VII) | Obstruction $O$; Rule I before Rule II; certified step | Report/need comparison, preservation, sufficiency, necessity, priority | Stages of presentation development; not a fixed index | §1.3–§1.6; `ANA001-DEF-01`; `SnKernel`-based ledger receipt |
| $S(n)$ | Glyph stock $S^n=g(P_n)$; fresh increment $k_n$; zero-cost structural growth | Retention, admissible response, cost measure, $P_n$ | Any stage where a feasible response exists; $k_n$ not supplied when infeasible | §1.4–§1.5; §2.4; `ANA001-CNT-01`; `ANA001-FR-01` |
| MSS-N (`docs/mssn/mssn_levels.md`, Level 00) | Ground row: uncarved token, zero degrees of freedom | Raw profile vs boundary profile; no semantics or transition | Compared with Pre-Genesis boundary, not automatically with $S(0)$ | Level 00; `docs/pregen/README.md`; revision ledger |
| MSS-N Level 01 | Single-mark admission; one generator | `AdmitDatum(a)`; one generator; no relational capacity | $S(1)$ candidate only under first-admission Terms | Level 01; `paper.md` Part VII §1.2; candidate-lift language |
| MSS-N Level 02 | Directed and obstructed relations; irreflexive pairing; diagonal rejection | Two endpoints, orientation, obstruction attachment; no licensed lift | $S(2)$ has observational collapse without directed cuts; **directed-relation crosswalk points to $S(3)$** | `docs/mssn/README.md`; Level 02; `ANA002-GRAM-01`; `GCA-C3-03` |
| MSS-N Level 06 / Mirror Prompt 4 | Tower extension and retraction; injection with typed partial inverse; refusal outside image | $u:X\to X'$, partial recovery $\hat r$, $F'\circ u=F$, commutation for future operations | Compared with the $S(6)$ contract as a candidate; not a licensed lift, and no quantitative metric or independence follows | `mirror_erasure_mss.md`, Prompt 4 and Prompt 13; `docs/mssn/mssn_levels.md` Level 06 |
| MSS-N Levels 08/18 | $\ell^1$ cochain cuts vs. $\ell^2$ Hodge split | Rational weights, cochains, primal-dual certificates; separate row obligations | No supported $S(n)$ stage; both remain `NOT_PORTED` / unlicensed | `ANA002-ROW-01`; `GCA-C3-03`; `mssn_levels.md` |

The table is a **crosswalk**, not an identification. A row comparison is licensed only when the Terms, construction, preservation, and lift evidence are supplied. `MSS-2 ≠ S(2)` is the standing warning.

---

## 6. Claim Status and Counterexamples

### 6.1 By evidence type

| Evidence type | Claims preserved in this manuscript | Boundary |
|---|---|---|
| **Lean-checked, as recorded by the supplied ledger** | Listed-history reconstruction in `PreMssnListed`; $S(n)$ certified-step and renewal kernels in `SnKernel` and `SnRenewal`; the declared finite anti-admission calculus in `SnAntiAdmission`; the $S(n)$-related compiled controls in Part VII; the Chapter 1–8 GenesisAtlas theorems | Not re-run here; exact declaration names are retained in the source ledger rather than independently verified by this synthesis |
| **Paper derivation** | Pre-Genesis separation/replay argument; $O(a,b)$ and failure of descent; Rule I/II priority; local-minimum conditions; $S(2)$ observational collapse and the MSS-2/$S(3)$ crosswalk; declared/candidate/licensed distinction | Holds only on the stated Terms; no physical or universal claim |
| **Finite/executable examples, as recorded** | `check_mssn.py` grammar cases; `sn_single.py`; `R2L` minimality controls; listed-history examples; finite mirror and mirror-role checks | Source-reported; this synthesis does not claim execution |
| **Proposed by this synthesis** | The three-role synthesis itself; the worked `<a>`/`<ab>` comparison across ANA-000/ANA-001/ANA-002; the compact crosswalk rows; the bridge diagnosis | Proposed comparison and bridge analysis only; no new Lean, no new licensed lift, no repository edit |

### 6.2 Useful counterexamples and claim IDs

| Claim ID / source | Counterexample or obstruction | What it blocks |
|---|---|---|
| `ANA000-OWE-05` | `<>` underdetermines the occurrence structure | Inferring a carrier, relation, or initial admission from the bare inscription |
| `ANA000-DK` / Pre-Genesis separation | Equal report with different answers | Report-only recovery; a decoder that is correct on both |
| `ANA001-FR-01` | One-element carrier fails only report; empty carrier fails report and renew | Treating the first admission as automatically supplied |
| `ANA001-DEF-01` | $X=\{A,B\}$, $r=\operatorname{id}_X$: every $q$ has no $O$ pair | Inferring indefinite continuation from witnessed difference |
| `ANA001-CNT-01` | Repertoire `{0,1,3}` contains its own count `3` | Unrestricted self-counting growth |
| `ANA001-RB-01` | Report collision with equal report and unequal need | Recovering the need by post-processing the report alone |
| `ANA002-GRAM-01` / `ANA002-GRAM-02` | `MSS-2 ≠ S(2)`; no alphabet cardinality matches the claimed stage table at stage 0 or 2; row coverage with $D=0$ | Equating row index with derivation stage; treating enumeration as a licensed lift |
| `GCA-C3-03` | Postnikov-style refutation `snPi0 0 ≠ snPi0 1`; no alphabet matches stage 0 or 2 | Identifying the $S(n)$ tower with a single-space filtration |
| `GCA-C8-06` | Thirteen frontier obligations remain `openObligation` | Treating the atlas handoff as complete |
| `Q-08` | `Tower`, `LengthSeparating`, `TowerExpressible` suffice only when supplied; `Unit` blocks length separation plus tower expressibility | Deriving renewal from bare `<>` without extra Terms |

The crosswalk’s central counterexample is therefore not a failed computation; it is an **over-identification**: reading an MSS-N row number as an $S(n)$ stage, reading a candidate lift as licensed, or reading an externally different inscription as internally distinguished.

---

## 7. Unresolved Bridges

1. **$S(2)\to S(3)$ / directed-relation spelling bridge (`TFQ-0514`, `glyphSpellingBridge`).**  
   *Obligation:* Provide the spelling and reader map from an item-cost response in the $S(n)$ presentation to fresh-glyph types and directed-relation syntax, quantifying over rival encoders.  
   *Smallest check:* Enumerate the two-item responses on the `R2L`-style two-endpoint presentation; count glyph types, glyph occurrences, predicates, and relation arity separately; check whether a directed pair at $S(3)$ is the same admitted response or only a post-hoc crosswalk.

2. **$Q-08$: renewal from bare `<>`.**  
   *Obligation:* Derive `Tower`, `LengthSeparating`, or a weaker adequate renewal principle from the primitive inscription, or exhibit a finite countermodel.  
   *Smallest check:* On the `Unit` mark presentation, test whether any first-admission terms can satisfy both `LengthSeparating` and `TowerExpressible`; the recorded `mark_carrier_blocks_renewal` blocks that joint package, so any proposed derivation must repair the Terms rather than ignore the obstruction.

3. **Licensed depth $D$ for MSS-N.**  
   *Obligation:* Supply one licensed lift record—exhausted repairs, minimized extension, verified retraction, host replay—rather than a declared successor or candidate metadata.  
   *Smallest check:* Choose a single early row (for example MSS-2 or MSS-6), supply $u$ and $r$ with $r(u(x))=x$, prove off-image refusal, verify the host replay, and only then record $D\ge1$.

4. **$Q-06$: constructive representative selection.**  
   *Obligation:* Select a representative for an arbitrary realized report without a supplied section, complete listing, or source witness.  
   *Smallest check:* A finite report with a non-singleton realized fiber and no preferred representative; show that choice-free selection is unavailable unless a section or listing is added.

5. **$Q-03$: repertoire-growth bridge.**  
   *Obligation:* Explain how a retained repertoire supplied by `SnRenewal` changes the next stage’s case population or obligation set, rather than only bounding advances on a fixed finite case type.  
   *Smallest check:* One finite `prefixSummaryRegime` stage where a new reported element is retained; compute the next demand set and verify whether the next presentation admits the required response without an unstated case replacement.

6. **Report-only versus witness-carrying decoding.**  
   *Obligation:* Keep separate `RealizedReportFiber` decoding, total-decoder existence on all reports, and decoding from a bundled `(report, witness)` package.  
   *Smallest check:* A finite collision pair where the report-only decoder fails but the bundled-witness decoder succeeds; then add a known section and test whether a total choice-free decoder exists.

---

## 8. Source Map (Revision Anchor)

The following files are cited by section or heading in this manuscript at revision `cde7b1a7a2d2a323ce7885288ad163cc3b827cd7`:

- `atlas/papers/000_anomalon_cosmos/ANA-666-ONE-AND-ALEPH/docs/pregen/README.md` — “The blind trials”; “Separation and sufficient history”; “Open lift obligations.”
- `docs/pregen/pre_genesis_primary_sources.md` — experimental design, Trial 1/Trial 2 analysis, `<a>`/`<ab>` collision.
- `docs/pregen/pre_genesis_teaching.md` — trial record; results and arguments; lessons.
- `docs/pregen/pre_genesis_sources_and_listed_history.md` — listed-history proof and audio custody; §4.2.
- `docs/mssn/README.md` — “Glyphs and their manipulation”; “The 101-row atlas”; index non-identity; declared/candidate/licensed distinction.
- `docs/mssn/mssn_levels.md` — §1 architecture and evidential stratification; §2 complete levels ledger; Levels 00–02, 06, 08, 18.
- `docs/mssn/mirror_erasure_mss.md` — Prompt 4 and Prompt 13 for the $S(6)$/MSS-6 tower extension and retraction contract.
- `atlas/papers/000_anomalon_cosmos/ANA-666-ONE-AND-ALEPH/paper.md` — Part VI Pre-Genesis; Part VII $S(n)$ §1.1–§1.7 and §2.4; Part IX GenesisAtlas cross-checks.
- `paper_claim_ledger.md` — Part VI–IX claim IDs, status vocabulary, and unresolved obligations.

No repository file was edited by this synthesis.