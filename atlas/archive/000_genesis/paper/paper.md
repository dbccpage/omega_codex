# Omega Codex Eschaton

Jeremy's Genesis-to-Cosmos reconstruction · Research draft · 4 December 2026

## A first experiment

Write `01` on one slip and `10` on another. Hand a partner just the number of ones on each slip. Ask which slip began with a one. Their two records both say **1**. Now hand over the first position as well. The question has an answer on the new records, and your partner can still read the old count by covering the extra column.

The three research programs in this paper ask what happens between those two handovers. Pre-Genesis asks what you supplied before you could call either slip a record. Genesis gives rules for changes that make two items distinguishable and lets us count what a repair costs. The symmetric-group presentations and minimal symbol systems ask what an enlargement preserves. A question that can be answered on both sides of a handover supplies a precise starting point for the Witnessed Difference Programme. Whether the parties and their first difference can themselves be derived remains open. The predecessor manuscripts serve as historical sources. Their original claim grades and withdrawals are recorded in the ledger. [Claim ledger](paper_claim_ledger.md) · [Executable examples](../docs/replay.md) · [Source concordance](../docs/sources.md)

```mermaid
flowchart TD
    P["Supplied parties, comparison and terms"] --> R["Records and a question"]
    R --> F["Equal answers on every report fiber"]
    F --> D["Unique answer on realized reports"]
    R --> C["Two equal reports with different answers"]
    C --> B["No decoder through this report"]
    B -. "seek a repair" .-> T["Supply a separating tag or a richer context"]
    T --> V["Check separation and recovery"]
    G["Supply a finite regime, target and cost"] --> M["Prove a minimum in that regime"]
    G --> L["Choose a fixed-carrier closure policy"]
    X["Supply a complex and chain maps"] --> H["Test which classes survive"]
    Q["Origin of the parties and their terms?"] -. open .-> P
```

Read the solid arrows as conditional mathematical steps. The collision establishes a reason to seek a repair. Constructing one takes further data. The finite regime and the chain complex enter the diagram on their own terms.

<a id="mark-and-terms"></a>

## 1. Before the first mark

Put four cards on the table. On the first, the caller delivered nothing. On the second, the caller delivered a word of length zero. The third contains the two printed characters `<>`. The fourth declares a carrier in which operations can take arguments. Which cards could a parser distinguish? The answer depends on its input type and grammar. An optional string can distinguish a missing argument from a present empty string. A parser may recognize the literal two-character packet. A semantic rule is still needed to use that packet as ground. Even the missing-argument case uses a host representation.

The Pre-Genesis trials give this distinction a history. A fenced prompt and raw punctuation controls elicited different readings. After `<>`, all three runs recognized that a continuation needed another rule. After `<a>` and `<ab>`, one response treated the absence of a separating operation as an identification. In another case a short audit missed a difference visible on replay. These transcripts preserve the prompts, answers and contexts of particular trials. They supply neither a frequency estimate nor a way to select a world from a token. [Trial records and provenance](../docs/sources.md#source-records)

Six verbs protect the experiment. You can **mention** a mark in an account, **supply** it to a procedure, **designate** something already available, **accept** a change under stated rules, **retain** a record and **operate** on the resulting data. A repeated supply can change a history while leaving its present state fixed. Naming an operation in a sentence gives neither party an implementation. The code that handles historical `AdmitDatum` events explicitly decides what repeated labels do. The event name identifies that model's transition.

Suppose the parties supply a relation $R$, the law that $R(x,x)$ never holds, and a witness of $R(a,b)$. If the endpoints were equal, substitution would produce the forbidden loop. Hence $a\ne b$. There is also a unique map from the oriented two-point edge that takes its two designated endpoints to $a,b$ and preserves that edge. Trying the two-element relation with only the forward edge shows exactly what is left open. The theorem supplies neither a reverse edge nor the act of one party witnessing the other. “I witness you, and you witness me” would require the two directions and their terms to be given or constructed. [Primitive difference in Genesis](../003_u1_genesis/lean4/Derivation/PrimDiff.lean)

<a id="history-report"></a>

## 2. Which questions survive a handover?

Let $q$ send each history to the report the recipient gets, and let $a$ give the intended answer on histories. To check a proposed handover, group histories by their reports. If two histories in one group give different answers, a decoder would have to return two answers on the same input. If every group agrees, assign that common answer to its report. On the image of $q$ the assignment is unique because every such report has a history. Unused report values have no such constraint. The converse construction in the archived Lean proof chooses a representative of an inhabited fiber. The two-slip collision uses no choice. [History proofs](../001_pregenesis_mssn/lean4/Paper.lean) · [Worked Lean example](../lean4/History.lean)

| History | Count delivered | First bit | Twice the count |
|---|---:|---:|---:|
| 01 | 1 | 0 | 2 |
| 10 | 1 | 1 | 2 |
| 11 | 2 | 1 | 4 |

The last column descends to the count. The first-bit column supplies a collision. A finite enumeration of all eight possible Boolean answer columns on these three histories checks both directions of the criterion. If the handover includes a bit that differs on the two histories, projection onto the old column recovers the count. Supplying such a bit is already mathematical work. To repair all pairwise conflicts among three items with one binary tag would require three mutually different tags.

The maintained observer construction allows an indexed family of reports. Two presentations have the same profile exactly when every indexed report agrees. A question constant on these classes descends to the quotient. With a single constant report on two Boolean inputs, the input bit fails this test. The maintained module starts with a comparison, a predicate for zero and its reflexive, symmetric and transitive laws. Those are supplied terms for forming a quotient. There is no representative observer stationed outside the comparison in this argument. [Observer definition](../../../../lean4/OmegaCodexEschaton/Observation.lean) · [Quotient example](../lean4/ObservedPair.lean)

<a id="finite-genesis"></a>

## 3. Building the first separation in a finite regime

Genesis gives the experiment a state with five fields. $D$ indexes the available data. $F$ lists forms with positive arities. $I$ records instances of forms on ordered tuples. $U$ marks forms whose rule accepts every well-formed tuple. $Q$ stores unordered pairs whose separation must be preserved. Names and list order matter where the model says they do. Isomorphism can relabel data and forms while preserving arities, instance arguments, uniform rules and requirements. In particular, sorting a stored pair of endpoints encodes an unordered obligation.

A context chooses a form and fills each slot with a datum or a hole, using at least one hole. Plugging a datum fills all holes with that datum. Its profile consists of the contexts whose filled tuples are derivable. Two data separate if some context accepts one and rejects the other. For a form of arity $a$ over $n$ data there are $(n+1)^a-n^a$ contexts. Count all slot fillings, subtract the hole-free ones, then sum over the forms. With no selective instances, an all-tuples rule treats every plugging alike. Increasing the carrier alone can leave every profile equal. [Context enumeration](../003_u1_genesis/lean4/Paper.lean) · [Source observation semantics](../003_u1_genesis/lean4/Derivation/ObsDescent.lean)

Now try the two challenge sheets. Reading L initially treats the supplied token as outside the regime and later challenges the pair 0 and 1 among two data. Reading F initially keeps that token as datum 0 and challenges 1 and 2 among three. Both challenge states have no forms, instances or uniform rules. A response is an ordered list drawn from four allowed items. It may add a datum, a form, an instance or a uniform rule. It must apply successfully, separate the target and preserve each earlier requirement.

Count one unit per item. With zero items the profiles agree. One datum or one form leaves the instance set empty. One instance or uniform rule cannot use a form from the empty form table. Two items succeed. Add a unary form, then one instance at a demanded endpoint. Plug each endpoint into the unary hole. Only the marked one is accepted. This proves the minimum of **two items for these challenges over this response grammar**. The order matters. The edition's three-act Lean exercise lets you reverse the order and prove the result fails. The original four-item theorem has separate owners for the lower and upper bounds. [Original L proof](../003_u1_genesis/lean4/Derivation/Minimality.lean) · [Original F proof](../003_u1_genesis/lean4/Derivation/MinimalityF.lean) · [Three-act exercise](../lean4/FiniteGenesis.lean)

Under this item cost, a repeated-endpoint instance of a fresh $k$-ary form also works in L for every positive $k$. Isomorphism preserves arity, so infinitely many inequivalent minima remain. The bounded census restricted to arity at most two found six successful deltas in three classes for L and ten in five for F. Refine the cost lexicographically by the sum of the arities of new forms. The optimum is now ($2,1$) in each reading. Up to the declared isomorphism there is one unary class. Marking the unrequired datum in F would leave its required pair collapsed. The cost order explains why a single answer can emerge from a family of ties. [Genesis claims 007 and 008](paper_claim_ledger.md#wdp-p000-007)

<a id="closure"></a>

## 4. When the finite process stops

There are two questions at closure. **How many fresh rounds fit?** Fix a well-formed regime on $n$ data and a duplicate-free store $Q_0$ of well-formed unordered pairs. Each successful round adds one fresh pair. Its response preserves earlier separations and adds no data. After $m$ rounds, $|Q_0|+m$ pairs occupy at most $n(n-1)/2$ places. Hence $2(|Q_0|+m)\le n(n-1)$. This count only uses the size and growth of the store. [Round bound](../003_u1_genesis/lean4/Derivation/Rounds.lean)

**What has been separated when the run stops?** Start this process with every pair in $Q_0$ already separated. That is the handover from the initial challenge in §3: first carry out the successful response to its stored pair. Preserving responses keep the existing requirements satisfied. Any still-collapsed pair must then be fresh, and a fresh unary mark at one endpoint can separate it while preserving earlier separations. An unguarded maximal run under this policy therefore ends with every distinct pair separated. The source theorem takes well-formedness, satisfaction of every stored requirement and the terminal condition as separate arguments. [Progress construction](../003_u1_genesis/lean4/Derivation/Progress.lean) · [Terminal separation](../003_u1_genesis/lean4/Paper.lean#L164-L180)

Try the initial Reading L challenge *before* that first response. In `R2L` the store already contains the sole pair $(0,1)$, and the form table is empty. Both profiles are empty. There is no fresh target for a first closure round, so the empty fresh-target run is maximal while the stored pair is unresolved. The count still gives $2(1+0)=2$. A search budget introduces a separate reason for a run to stop. [R2L and well-formedness](../003_u1_genesis/lean4/Derivation/Basic.lean#L208-L212) · [Collapse](../003_u1_genesis/lean4/Derivation/Inertia.lean#L50-L51) · [Executable counterexample](../code/tests/test_eschaton.py)

Test the preservation clause. Take one unary form, two data and just the instance on the first datum. Its hole distinguishes the pair. Add the rule declaring all instances of that form valid. Both data now pass the test. The store grew while its old distinction disappeared. Monotonicity of a count does not settle monotonicity of what an observer can distinguish.

The second continuation tried 144 engines from each reading under explicit limits on response size, arity, data, rounds and search nodes. The archived account reports 288 runs and twelve decided FORCED census rows. In the cumulative dynamics, a step changing the regime strictly increases the total number of stored elements. A run cannot cycle back to a regime it has left. A fixed carrier and a policy can thus explain termination. At its endpoint an additional demand or carrier extension still needs a source. The historical closeout left the original seed completion gate unsatisfied. [Continuation record](../003_u1_genesis/docs/sources/continuation.txt) · [Closeout](../003_u1_genesis/docs/sources/closeout.txt)


<a id="stages"></a>

## 5. What is being counted?

Carroll devised MSS-N as the whole Minimal Symbol System and S(n) as its tower of witnesses. His first question was how many glyphs the system has at each stage from Genesis onward and what forced each increase. A repair expressible with the inherited glyphs stays at S(n). Suppose the run starts with only `a` and the reader needs three distinct outcomes. Under a one-glyph report rule, two new glyphs are necessary and sufficient. That is one enlargement. Under the MSS `word` start, `a`, `aa` and `aaa` already suffice if the reader can distinguish length. In the S(n) wire grammar the ground inscription `<>` is one token spelled with two bytes. These are different counts with explicit terms. [S(n) grammar guide](../../../../education/002_sn/grammar/sn_guide.md) · [MSS-N productions](../../../../education/003_mssn/grammar/mssn.ebnf) · [Witness tower and worked counts](../docs/sn_mssn_witness_tower.md#count-the-glyphs-in-a-run)

This gives the counting question a second use. Sometimes the witness establishes that the old vocabulary already suffices. Multiplicativity makes one value of a sign character decide descent from modulus 12 to modulus 4. In a dimension-six basis search, one address bit reproduces a stored verdict on 16 cells. A different task, exhibiting an overlap that obstructs two completing bases, has a minimum eight-ray witness at the standard Fourier pair among sets meeting all completions. [Arithmetic and MUB evidence](../docs/sn_mssn_witness_tower.md#where-the-witness-travels)

A native stage S(n) names a presentation in a specified construction. Alphabet size counts tokens under a token policy. A grammar start selects well-formed inscriptions. An MSS atlas row describes an intended structure. Homological degree labels one group in a chain complex. Giving any two of these the same integer supplies no map between them. In the teaching crosswalk, two opaque retained data can still have identical profiles. The two-symbol target in an atlas already specifies a vocabulary. A construction connecting them would have to say which data are read as which symbols, and when that reading survives a change of presentation. [Stages and ground](../001_pregenesis_mssn/lean4/SnSyntax.lean) · [Corrected stage claims](paper_claim_ledger.md#wdp-p001-001)

Keep a sheet of active demands. Strike off those discharged and enter newly born demands. Writing W for the old set, D for the discharged subset and B for births disjoint from the survivors gives |W′| = |W| − |D| + |B|. For example, start with three demands, discharge one and add one new one. The count stays three although the register changed. The sequence (0,1,1,1,0,1,1) in the old walkthrough is one chosen ledger. A set of receipts and an ordered history of attempts can also give different answers on the same run. The formula supplies no mechanism for creating a demand. [Demand accounting](../002_sn_mssn/lean4/Paper001.lean)

The historical S(n) reading also places a HoTT interpretation beside the stages. Equality, paths, higher composition and coherence each require the appropriate structure and laws. A table placing a shape beside a stage gives an interpretation to investigate. The corrected ledger withdraws claims of univalence, an automatic Postnikov tower and pentagon coherence from this finite evidence. The same discipline applies to vocabulary invariants. A free-monoid isomorphism preserves indecomposable nonidentity elements. In a free word monoid these are the single letters, so finite alphabets with two and ten generators cannot yield isomorphic free monoids. Similarly, equivalence preserves isomorphism classes of objects. In a discrete category each object is its own class, so the examples with two and twenty-six objects are inequivalent. [Language and category claims](paper_claim_ledger.md#wdp-p001-007)

<a id="recovery"></a>

## 6. Can the old reader recover its input?

Give a reader a lift u from an old type to a larger one and a decoder r that can return an old value or a refusal. Suppose r(u(a)) returns a for every old a. If two lifts agree, applying r recovers both old inputs from the same value, so the old inputs agree. The proof uses the recovery equation only on the image. Add a new value and arrange for r to return an old value on it. The same equation still holds. Requiring off-image refusal, preserving an observation and repairing a task impose further conditions. The edition implements that decoder on optional Booleans. [Recovery example](../lean4/Presentation.lean) · [Historical countermodels](paper_claim_ledger.md#wdp-p001-006)

Try reading the word `axb` when the old alphabet is `a,b`. A partial decoder refuses it. Total erasure drops `x` and gives `ab`. Restricting a language selects the old-alphabet words from a *set* of words. These maps even have different input or output types. A second source of loss is the code `a ↦ 0, b ↦ 00`. Both `aa` and `b` encode as `00`. Traversal supplies another example. Reversing an ordered walk and flipping its written directions can preserve its multiset of directed edges while changing which edge was traversed first. A reader who needs ordered history has a different test for recovery. [Word recovery proofs](../001_pregenesis_mssn/lean4/WordRecovery.lean)

The S(n) predecessor advertised section and retraction maps across stages. Two Lean reconstructions preserve the failures of its old interface. Feed a refusal token to `unconstrainedSectionLift` and its down-map accepts a ground term. In the separate type `UnrepairedCarrier`, a higher constructor inhabits the stage whose table says zero. These tests identify exactly which inputs and constructors made the earlier claims fail. [Historical counterexamples](../002_sn_mssn/lean4/SnCarrierDischarge.lean)

The repaired source makes a different promise. Its lift accepts a `BasePresentation` built from ground, supplied or relation constructors. For every stage $n$ and every such input $p$, `old_image_base` proves that decoding the lift returns `.accepted p.toPresentation`. The source type excludes refusals and nested lifts or retractions. The stage carrier is defined as `Fin (carrierCard n)`, and `ground_carrier_empty` proves that its stage-zero instance has no elements. The cardinality table is supplied by this presentation. Deriving that table from Genesis stage semantics, or showing that a particular parser or source regime implements the same maps, needs a further correspondence proof. [Restricted source model](../001_pregenesis_mssn/lean4/SnCarrier.lean#L29-L79) · [Recovery and empty carrier](../001_pregenesis_mssn/lean4/SnTheorems.lean#L87-L96) · [Reconciled ledger](paper_claim_ledger.md#e-06)

For two presentations with supplied translations in both directions, the round trips offer an additional test. Compatible injective embeddings into a common carrier would force both round trips to be identities. Conversely, coherent round trips give a common realization for those translations. Failure concerns the pair of maps tested. For finite regimes a representative selected inside each orbit and constant across it can classify isomorphism. To compare serialized keys one also needs injective serialization. Python and Rust historically chose orderings that can pick different labeled representatives. The portable-key construction makes the comparison rule explicit. [Translation terms](../003_u1_genesis/lean4/Derivation/PresentationDescent.lean) · [Wire format and limits](../docs/portable_keys.md)

<a id="graphs"></a>

## 7. When retaining every symbol still loses a class

Draw two isolated vertices a and b. Their old degree-zero chains include the difference b − a. No edge boundary can equal it, since there are no edges. Now draw an edge from a to b. Its boundary is exactly b − a. The names of both vertices survive the drawing operation, while the old nonzero homology class becomes zero. A chain-map retraction fixing the old graph would send the new edge to an old chain with that same boundary. There is no such chain. In general, a chain retraction induces a retraction on homology and forces the forward map on homology to be injective. [Chain construction](../001_pregenesis_mssn/lean4/ChainHomotopy.lean) · [Graph retraction](../001_pregenesis_mssn/lean4/GraphRetraction.lean)

The positive case identifies the missing term. If the endpoints of the new edge were already connected, an old path between them has the required boundary. Send the new edge to that signed path chain and fix old edges. In the finite graph model this gives a retraction exactly in the connected case. For c undirected components, the component totals identify integral H₀ with c independent integer coordinates. For a nonempty graph its reduced degree-zero group has c − 1 coordinates. Adding a loop changes no component count and gives a nonzero cycle when there are no two-cells. [Component coordinates](../001_pregenesis_mssn/lean4/FiniteCoordinates.lean) · [Edge extension](../001_pregenesis_mssn/lean4/GraphExtensions.lean)

Now walk around an oriented triangle. Summing its three edges cancels every endpoint. Every integral cycle on this graph is a multiple of that walk. Without a face its H₁ is the integers. Attach a face whose boundary is the walk and its generator becomes a boundary. More generally, a formal face of degree m gives the integer quotient by m. Degree zero keeps the whole integer coordinate, degree one kills it and degree two leaves an order-two class. These calculations use a specified chain complex. The bare inscription `a>b>c>a` has supplied neither a face nor an ambient space. [Triangle homology](../001_pregenesis_mssn/lean4/TriangleHomology.lean) · [Integer degrees](../001_pregenesis_mssn/lean4/TriangleDegree.lean)

There are other readouts even on the same drawing. An edge cochain with coefficients p,q,r evaluates on the face boundary as p+q+r. A word reader can retain the order of traversals. A free-group commutator can retain information lost by abelianization. Directed reachability, a homotopy, a cochain and a homology class each answer a different question about the drawing. The software bridge chooses an explicit incidence interpretation, checks faces, and passes a constructed complex to rational homology. Its triangle boundary and filled triangle have Betti numbers (1,1) and (1,0,0) on that walk. This is a checked passage through a specified interpretation. [Cochains](../001_pregenesis_mssn/lean4/Cochain.lean) · [Incidence construction](../003_u1_genesis/docs/sources/incidence_construction.txt)

<a id="scope"></a>

## 8. What reaches a primitive cosmos?

Return to the two slips. To justify a proposed lift, write the protected question, produce a collision under the old report, give the proposed change, recover what was protected, and exhibit the separation under the new report. To call the change minimal, also state the admissible competitors and cost and exclude every cheaper one. The handover to WDP uses these obligations in richer carriers. Parser conformance, executable examples, formal theorems and the act of two parties making a comparison each contribute distinct evidence. The 22 grammar starts below specify syntax. A runtime claim about a particular decoder needs evidence for that decoder. [WDP handover and sources](../docs/sources.md) · [Lift and task ledger](paper_claim_ledger.md#wdp-p001-015)

The corrected examples include a physical caution with a short calculation. For correlations (1,1,−1,1), the orientation E₁+E₂+E₃−E₄ gives 0. The orientation E₁+E₂−E₃+E₄ gives 4. Checking only the first would miss the violated bound of 2 in the second. The construction tests a readout on a specified tuple. The historical claims about a chiral-superconductor, quantum gravity, a universal physics bisimulation and an accomplished tier-three unification are withdrawn. The surviving matrix identities and finite probability examples have their own terms. [CHSH boundary](paper_claim_ledger.md#wdp-p001-016) · [Predecessor withdrawals](paper_claim_ledger.md#pgm-032)

For the proposed cosmology, three questions now have different answers. **Can a record erase a difference that matters?** Yes. Supply the report and the task and the two-history witness proves it. **Can terms for a new comparison be added at a known minimum cost?** Yes for the specified Genesis challenges and costs. **Do those proofs bring the parties or their comparison into being?** Their statements begin with those data. To make a cosmological crossover an instance, one would need mathematical counterparts for the parties, the records available on each side, the scale-sensitive quantity, the handover and its preservation or obstruction. No map from these finite models to conformal spacetime or to a physical crossover is given here. The philosophical objection to a view from nowhere raises that precise question. A theorem about one of these finite reports alone cannot adjudicate Penrose's physical proposal.

The next mathematical comparison can already be phrased without an outside judge. What can each party distinguish? What is handed from one to the other? On which shared terms can each recover the difference that matters to both? Where the two records identify different possibilities, the ledger asks for the collision, the repair and its cost. Where the parties and their terms have yet to be constructed, the gap stays visible in the diagram. [Open questions and countermodels](paper_claim_ledger.md)


<a id="grammar"></a>

## Appendix A. The 22 declared MSS grammar starts

Read each row as a grammar entry point. The third column is compared with the retained productions by the [020 grammar checker](../002_sn_mssn/code/sn_mssn_checks.py). Examples in the last columns describe the syntax accepted by that start.

| # | Start Symbol | EBNF Production | Canonical Input | Lexical & Structural Contract |
|---|---|---|---|---|
| **01** | `raw_glyphs` | `{ glyph \| "<" \| ">" }` | `a><b0<<` | Raw strings over $\Gamma_{38}$, including $\varepsilon$. No balancing required. |
| **02** | `word` | `glyph, { glyph }` | `alpha01` | Nonempty sequence over $\Sigma_{36}$. No delimiters. |
| **03** | `glyph_path` | `glyph, { direction, glyph }` | `a>b<c>a` | Alternating single glyphs and directions. |
| **04** | `label_path` | `word, { direction, word }` | `a0>b2>c1` | Directed paths between multi-glyph identifiers. |
| **05** | `suffix_path` | `suffix_vertex, { direction, suffix_vertex }` | `a0>b12<c3` | Vertex structured as `lower_latin` followed by `digits`. |
| **06** | `path_list` | `glyph_path, { ";", glyph_path }` | `a>b;c<d` | Semicolon-delimited sequence of independent paths. |
| **07** | `suffix_list` | `suffix_path, { ";", suffix_path }` | `a0>b1;c2<d3` | Semicolon-delimited sequence of suffix paths. |
| **08** | `scalar_path` | `scalar_vertex, { direction, scalar_vertex }` | `a:1.5>b:-2/3` | Paths with colon-separated scalar weights. `a:1/0` parses syntactically. |
| **09** | `vector_path` | `vector_vertex, { direction, vector_vertex }` | `a[1,2]>b[3,4]` | Bracketed vector-annotated vertices. |
| **10** | `edge_weight_path` | `lower_latin, { weighted_link, lower_latin }` | `a>2.5>b<1<c` | Arrow-flanked edge weights (`>w>` or `<w<`). Opposing marks (`>w<`) rejected. |
| **11** | `labelled_path` | `lower_latin, { "-", word, ">", lower_latin }` | `a-step>b` | Named relation links (`-label>`). |
| **12** | `prefix_tree` | `glyph \| direction, prefix_tree, prefix_tree` | `>ab` | Polish prefix notation for binary syntax trees. |
| **13** | `postfix_tree` | `glyph, { postfix_tree, direction }` | `ab>` | Reverse Polish notation for binary syntax trees. |
| **14** | `sequence` | `glyph, { ",", glyph }` | `a,b,c` | Comma-delimited list of single glyphs. |
| **15** | `nested_tree` | `glyph \| "(", [ nested_tree, { ",", nested_tree } ], ")"` | `(a,(b,c))` | Parenthesized nested trees. |
| **16** | `head_term` | `word, [ "(", [ head_term, { ",", head_term } ], ")" ]` | `f(x,g(y))` | Functional terms with head words and argument lists. |
| **17** | `incidence` | `incidence_item, { ";", incidence_item }` | `[a,b]>[c,d]` | Hypergraph directed incidence lists. |
| **18** | `unicode_path` | `unicode_glyph, { unicode_direction, unicode_glyph }` | `α→β←γ` | Directed paths over Greek/symbolic Unicode alphabets. |
| **19** | `arrow_path` | `glyph, { unicode_direction, glyph }` | `a→b←c` | ASCII glyphs joined by Unicode arrows (`→`, `←`). |
| **20** | `bitstream` | `bit, { bit }` | `10011010` | Nonempty binary digit strings (`0` and `1`). |
| **21** | `octets` | `hex_digit, hex_digit, { hex_digit, hex_digit }` | `deadbeef` | Lowercase hexadecimal byte strings (even length required). |
| **22** | `rewrite_rule` | `{ glyph }, "=>", { glyph }` | `a=>b` | String rewrite rules with optional empty sides. |
