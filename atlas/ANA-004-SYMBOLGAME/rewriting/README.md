# Symbol Game grammar and rewriting

**AuthorityEffect: None. GenesisEffect: None.**

Canonical files:

- [GrammarRewriting.lean](../lean/lean/GrammarRewriting.lean): original rewrite
  calculus, all EBNF productions, bounded recognizer, 182 conformance cases,
  typed section/retraction and future-observation bridge.
- [pfp.ebnf](pfp.ebnf): original external grammar (unaltered).
- The four machine-readable fixture families remain at their original paths
  ([MSS-N](mssn_conformance_cases.json),
  [Pre-Genesis](pre_genesis_conformance_cases.json),
  [S(n)](sn_conformance_cases.json), [WDP](wdp_conformance_cases.json)):
  existing Python checkers and tests read these particular filenames.
  Lean combines them into its single `cases` list, preserving every ID,
  start, input spelling and expected answer.

The Lean grammar names an explicit start. A syntactic match establishes neither
carrier admission nor semantic validity; an unaccepted bounded search is not
a proof of non-membership for arbitrary fuel. Partial descent refuses outside
its typed image. The One/Aleph IR-3 criterion preserves all declared future
observations, so agreement at the current report does not suffice if a
permitted continuation distinguishes successful descent from refusal.

The material below is the original strategy and schema record consolidated
under one roof. Its cited paths and commands describe historical source
locations and are not new verification receipts. This move does not upgrade
the original claim hygiene. Exact original files remain recoverable from
`012d37ac40d2b919d02284c0a49e8c69cad72083`.

## Source 1: rewriting_readme.md

<!-- ===== ANA-000-PREGEN_README.md ===== -->

### Grammar

**AuthorityEffect:** None.

The Pre-Genesis profile in `pfp.ebnf` is later host notation for the recorded inscriptions and lists of them.
It was not a grammar tested by the original trials. It is written in the EBNF subset of
[`check_grammars.py`](../../ANA-003-GEN/code/grammar/check_grammars.py):
`=`, `;`, `,`, `|`, `{ }`, `[ ]`, `( )`, `(* *)` comments and double-quoted
terminals; lowercase rule names; exact full-length matching with no whitespace
skipping; no nullable repetition.

#### Alphabet

The inscription alphabet is { `<`, `>`, `a`, `b` }. The list notation additionally
uses `{`, `}` and `,`. The delimiters and payload glyphs occur in
the trial transcripts indexed in [`../docs/pre_genesis_primary_sources.md`](../docs/pre_genesis_primary_sources.md); `<b>` never occurs in them, and `b` occurs only inside `<ab>`.
The Sigma36 glyphs, the directed cut `<a->b>` and the admission events belong
to [`genesis.ebnf`](../../ANA-003-GEN/docs/primitives__grammar__genesis.ebnf) and
[`pfp.ebnf`](pfp.ebnf).

#### Four states kept apart

| State | In this grammar | Why it matters |
| --- | --- | --- |
| Absent input | Not a word; no start matches it | A missing document is not an empty one. |
| Empty word `""` | Refused by every public start | The recognizer has no empty production, so this is a conformance fact (`PG_002`, `PG_011`, `PG_025`). |
| `<>` | `ground_token` | A literal host word; its shape does not admit a native container. |
| `{}` | `pre_genesis_regime` with zero inscriptions | An empty host list; the grammar specifies no transition semantics. The ground carrier is not this state and is not a word. |

#### Public starts

| Start | Accepts | Refuses |
| --- | --- | --- |
| `ground_token` | `<>` | `""`, `<a>`, `<><>` |
| `inscription` | `<>`, `<a>`, `<b>`, `<ab>`, `<aab>` | `<`, `>`, `a`, `<c>`, `<<>>`, `<a><b>`, `< >`, `[]`, `<a->b>` |
| `pre_genesis_regime` | `{}`, `{<>}`, `{<>,<a>}` | `""`, `<>`, `{<>,}`, `{`, `{ <> }`, `{supply(<>)}` |

`<><a><ab>` and `{<><a><ab>}` are refused by the public starts. `{<>,<a>,<ab>}`, `{<a>,<a>}`, `{<a>,<b>}`, and `{<b>,<a>}` are accepted by `pre_genesis_regime`. Acceptance is ordered-list syntax, including repetition. It is not set membership. A nested certificate packet such as `<<cert><t><receipt>>>` is refused.

The cases live in `pre_genesis_conformance_cases.json` and are replayed by
[`../code/check_pre_genesis.py`](../code/check_pre_genesis.py) and
[`../code/test/test_pre_genesis_grammar.py`](../code/test/test_pre_genesis_grammar.py).

```bash
py -3.12 atlas/papers/000_anomalon_cosmos/ANA-000-PREGEN/code/check_pre_genesis.py
```

This grammar describes inscriptions. It does not assert that any model
produced them, that `<>` forces a carrier, or that a transition exists; the
absence of transitions must be a premise of a declared transition system.

<!-- ===== ANA-002-MSSN_README.md ===== -->

### Grammar

**AuthorityEffect:** None.

`pfp.ebnf` is written in the EBNF subset of
[`check_grammars.py`](../../../atlas/papers/000_genesis/code/grammar/check_grammars.py):
`=`, `;`, `,`, `|`, `{ }`, `[ ]`, `( )`, `(* *)` comments and double-quoted
terminals; lowercase rule names; exact full-length matching with no whitespace
skipping; no nullable repetition.

There is no default start. Each case in `mssn_conformance_cases.json` names its
public start, and [`../code/check_mssn.py`](../code/check_mssn.py) replays the
cases across the 22 public starts.

```bash
py -3.12 education/003_mssn/code/check_mssn.py
```

<!-- ===== ANA-004-WDP_README.md ===== -->

### Grammar

**AuthorityEffect:** None.

Formal EBNF grammars, dialect specifications, and syntax reference guides.

<!-- ===== README.md ===== -->

### Prompt Rewriting & Relational Boundaries

**AuthorityEffect:** `None`  
**Governing Standard:** Byte-Exact Role Spanning, Boundary Wire Encoding, Non-Authoritative Transformation  
**Master Specification:** [`rewriting_strategies_pfp_wire.md`](rewriting_strategies_pfp_wire.md)  
**Companion Specifications:** [`../../002_s_n/rewriting/rewriting_strategies_sn_wire.md`](../../002_s_n/rewriting/rewriting_strategies_sn_wire.md), [`../../003_minimal_symbol_system_n_mssn/rewriting/rewriting_strategies_mssn_wire.md`](../../003_minimal_symbol_system_n_mssn/rewriting/rewriting_strategies_mssn_wire.md)  

This directory defines the single canonical PFP prompt rewriting specification, AST diff models, relational normal form transformations, and byte-exact segment partition contracts for PFP.

---

#### 1. Role in the Architecture

Prompt rewriting sits strictly between **Prompts** (`../prompts/`) and **Packetization** (`../packetization/`):
- Reads an incoming UTF-8 prompt byte-for-byte.
- Partitions the text into disjoint, contiguous byte spans with explicit semantic roles (`task`, `constraint`, `context`, `output`, `unresolved`).
- Compiles the structured prompt into an `mss-boundary-v1` wire term, isolating natural language inside an external source codebook.
- Produces an immutable compilation receipt verifying that no bytes were dropped, duplicated, or mutated without trace.

---

#### 2. Directory Inventory

[Rewriting.lean](Rewriting.lean) combines the strategy contracts from revision 17b6c66384. Select the start named by each conformance case in [pfp.ebnf](pfp.ebnf). Host checks, hashes, and local joins require separate witnesses.

| Item | Type | Purpose & Scope |
|---|---|---|
| [`rewriting_strategies_pfp_wire.md`](rewriting_strategies_pfp_wire.md) | Master Specification | Master PFP rewriting specification consolidating prompt expansion $P \to P^\star \to \{P^\star_{\text{sub } ij}\}$, $\Gamma_{38}$ wire substrate, polygraph confluence, and Woland Retinue 13-gate verification matrix. |
| [`../pilots/pilot_output/`](../pilots/pilot_output/) | Pilot Test Data & Results | Execution outputs, [`results.md`](../pilots/pilot_output/results.md), and [`tests.md`](../pilots/pilot_output/tests.md) from prompt rewriting pilot runs. |

---

#### 3. Boundary Wire Format (`mss-boundary-v1`)

For a declared task/constraint split such as:
```json
[
  {"start_byte": 0, "end_byte": 11, "role": "task"},
  {"start_byte": 11, "end_byte": 24, "role": "constraint"}
]
```

The resulting wire expression is:
```
<<p><v1><<q><s0>><<c><s1>>>
```
Where `s0` and `s1` resolve to the exact source substrings in the receipt. Natural language remains in the external codebook; only the structural topology is carried on the wire.


---

#### Typed Contracts

- [`rewriting_types.py`](rewriting_types.py): Pydantic v2 models for byte spans, the contiguous partition rule, the `mss-boundary-v1` wire term, and the compilation receipt.
- [`rewriting_types.yaml`](rewriting_types.yaml): catalog of roles, partition rules, wire profile, and a validated example receipt.

## Source 2: wire_representations.md

### Mode 01: Hieroglyphics & Wire Representations

**Mode ID:** 1  
**Cluster:** Cluster I: Carrier & Representation  
**AuthorityEffect:** None  

#### Overview

Mode 01 enforces an operational prose restriction: all prompt, state, and transition expressions must conform strictly to a declared glyph profile or grammar contract without supplementary explanatory prose. Alphabet restriction alone does not prove absence of semantic meaning; rather, it provides a machine-checked syntactic envelope.

#### Integration with Prompt Subsystem & Dialect Inventory

Drawing from the retired PFP demo_001 round 1 wire file (deleted in PR #568) and the Component Reuse ADR (`adr_reuse_decision.md`), Mode 01 supports multiple distinct wire dialects, each with its own declared terminal alphabet, grammar, and layout policy:

##### 1. Distinct Wire Dialects (Tiers H and D)

Tier H and Tier D are distinct operational dialects whose terminal inventories extend beyond the 38-glyph base $\Gamma_{38}$ by incorporating uppercase Latin letters, whitespace, underscores, commas, and punctuation symbols. They are governed by separate explicit contracts and must not be identified with `mss-boundary-v1`.

- **Tier H (Head-word notation):** Structured head-word packets over an extended alphabet $\Sigma_H = \Gamma_{38} \cup \{\text{whitespace}, \text{newline}, ',', '=', '+', '*', '-'\}$:
  ```text
  int<
    var<x>
    dom<type<int>, min<0>, max<10>>
    carrier<undeclared>
    measure<undeclared>
    need<carrier, measure, terminal_rule>
  >
  ```
  *Contract:* Head-words specify application signatures; whitespace and linebreaks provide layout boundaries; commas separate argument slots.

- **Tier D (PFP Directives):** Directive assertions carrying formal role bindings over $\Sigma_D = \Gamma_{38} \cup \{\text{A-Z}, \text{whitespace}, '\_', '<', '>'\}$:
  ```text
  <assume p1 <op_int>>
  <assume p2 <var_x>>
  <assume p3 <bound_int_0_10>>
  <check carrier_declared>
  <refusal ERR_UNDECLARED_CARRIER>
  ```
  *Contract:* Space-delimited command verbs and identifiers inside balanced brackets; uppercase error tokens denote typed refusal outcomes.

##### 2. The `mss-boundary-v1` Dialect

Pair-balanced boundaries belong specifically to the `mss-boundary-v1` dialect; they are not a universal axiom of MSS-N (unwrapped paths like `a>b>c` or `a0>b2>c1>a0` remain valid in raw or path profiles).

- **Substrate:** Single-root pair-balanced boundary wire syntax:
  ```text
  <<p><v1><<q><s0>><<c><s1>><<c><s2>><<u><s3>>>>
  ```
- **External Codebook & Legend:**
  - Role tokens: `p` (prompt), `v1` (version 1), `q` (task), `c` (constraint), `d` (context), `o` (output), `u` (unresolved).
  - External JSON legend binds slot tokens `s0, s1, ...` to slices.
  - **Source-Byte vs. AST Recovery:** Distinguish lossless AST reconstruction from exact source-byte recovery. Lossless source recovery requires an explicitly defined inverse mapping that tracks whitespace layout, token order, and non-canonical formatting. AST recovery reconstructs parsed node hierarchies without preserving superficial layout gaps.
- **Cost Accounting:** Token overhead for the codebook and legend must be measured under the actual tokenizer (e.g. byte-level BPE) and amortization assumptions across multi-turn sessions.

## Source 3: rewriting_strategies_pregen_wire.md

### Formal Rewriting Architecture, Diagrams, and Strategy Definitions over the Pre-Genesis Inscription Substrate (Σ_pre)

**AuthorityEffect:** None.  
**Framework:** Pre-Genesis Inscription Substrate & Proposal Fidelity Protocol (PFP).  
**Substrate Alphabet:** $\Sigma_{\text{pre}} = \{<, >, a, b\}$.  
**Normative Status:** Host-side protocol specification over Pre-Genesis inscriptions.  
**Companion Documents:**
- [`Pre-Genesis Grammar Specification`](pfp.ebnf)
- [`Pre-Genesis teaching record`](../docs/pre_genesis_teaching.md)
- [`Pre-Genesis primary sources`](../docs/pre_genesis_primary_sources.md)
- [`Genesis Rewriting Strategies`](../../ANA-003-GEN/docs/primitives__rewriting__rewriting_strategies_gen_wire.md)
- [`S(n) Wire Rewriting Strategies`](../ANA-001-SN/rewriting_strategies_sn_wire.md)
- [`MSS-N Wire Rewriting Strategies`](../ANA-002-MSSN/rewriting_strategies_mssn_wire.md)

The eight strategies PG1–PG8 are host-side operations over inscriptions. They are not endogenous laws of the primitive regime. A successful parse does not install them, and it does not infer a carrier or a transition.

---

#### 1. The Expressive Universe of the Pre-Genesis Alphabet ($\Sigma_{\text{pre}}$)

The Pre-Genesis inscription regime is defined over an austere alphabet of exactly four glyphs:

$$\Sigma_{\text{pre}} = \Sigma_{\text{boundary}} \cup \Sigma_{\text{payload}}$$

where:
- $\Sigma_{\text{boundary}} = \{<, >\}$ ($|\Sigma_{\text{boundary}}| = 2$)
- $\Sigma_{\text{payload}} = \{a, b\}$ ($|\Sigma_{\text{payload}}| = 2$)

##### 1.1 Four Syntactic States Maintained Apart

The Pre-Genesis profile of `pfp.ebnf` keeps four syntactic states apart. These are not the mathematical distinctions in [`../paper.md`](../paper.md) (`Unit`, `Empty`, byte recognition, relational witnessing, and Boolean report completeness). The ground carrier is not one of the four, and parsing does not produce it.

1. **Absent input:** No document. Not an element of $\Sigma_{\text{pre}}^*$. Matched by no grammar start.
2. **Empty word (`""`):** The length-zero string. Refused by every public start.
3. **`<>`:** `ground_token`. A literal host word. Its shape does not admit a carrier.
4. **`{}`:** `pre_genesis_regime` with zero inscriptions. An empty host list. Not the empty word, and not a transition.

##### 1.2 What the public starts accept

The grammar does not skip whitespace, tabs, or newlines. It does not treat commas as forbidden ambient noise. Inside `pre_genesis_regime`, a comma is required between inscriptions.

- **Non-nested inscriptions:** `<<>>` and `<<a>>` are rejected by every public start.
- **No direct adjacency:** `<><a><ab>` is not accepted by `ground_token`, `inscription`, or `pre_genesis_regime`. `{<><a><ab>}` is refused.
- **Regime lists:** `{<>,<a>,<ab>}` is accepted by `pre_genesis_regime`. `{}` is the empty host list, distinct from the empty word `""`.
- **Not set semantics:** `{<a>,<a>}`, `{<a>,<b>}`, and `{<b>,<a>}` are all accepted. Acceptance does not supply membership, commutativity, uniqueness, or a multiplicity observation.

##### 1.3 Substrate Dialect Stratification in Pre-Genesis

| Dialect Tier | Lexical Alphabet | Structural Grammar Rule | Example Expression | Operational Role |
|---|---|---|---|---|
| **Tier PG-Ground** | $\{<, >\}$ | `ground_token = "<>"` | `<>` | Uncarved mark presentation, baseline quiescence |
| **Tier PG-Atom** | $\{<, >, a, b\}$ | `occupied_token = "<", payload, ">"` | `<a>`, `<ab>`, `<ba>` | Single-container occupied token with payload string |
| **Tier PG-Regime** | $\{<, >, a, b, \{, \}, ,\}$ | `pre_genesis_regime = "{", [ ... ], "}"` | `{}`, `{<>}`, `{<a>,<ab>}` | Ordered host list. The grammar establishes syntax, not membership. |
| **Tier PG-Quarantine** | outside the Pre-Genesis profile of `pfp.ebnf` | not a production of this grammar | `<<s0><s1>>` | Host prose label only. Nested packets are refused by every public start. |

---

#### 2. Formal Mathematical Definitions of Pre-Genesis Rewriting

##### Definition 2.1 (Substrate Inscriptions and Word Monoid)
Let $\Sigma_{\text{pre}} = \{<, >, a, b\}$. The set of finite sequences over $\Sigma_{\text{pre}}$ forms the free monoid $\Sigma_{\text{pre}}^*$ under concatenation, with identity $\varepsilon$. The grammar the Pre-Genesis profile of `pfp.ebnf` defines the language of well-formed inscriptions:

$$\mathcal{L}_{\text{pre}} = \{ \langle\rangle \} \cup \{ \langle w \rangle \mid w \in \{a, b\}^+ \}$$

##### Definition 2.2 (The Flat Inscription Algebra)
A Pre-Genesis inscription $t \in \mathcal{L}_{\text{pre}}$ is one flat bracketed word. A host parser may speak of a root address and a payload span. Those are parser positions, not primitive observations, and the grammar does not observe them. Nesting is not a word of the language:

$$\text{a nested bracket string is refused by every public start.}$$

Any expression the public starts refuse is a syntactic miss. It is not an endogenous rewrite step.

##### Definition 2.3 (Observational Equivalence Relation $\approx_n$)
Let $O_n$ be the finite set of observation predicates available to the evaluation regime at stage $n$. Two inscriptions $x, y \in \mathcal{L}_{\text{pre}}$ are observationally equivalent relative to $O_n$ (denoted $x \approx_n y$) if and only if:

$$\forall o \in O_n, \quad o(x) = o(y)$$

1. **Empty Observation Set:** If $O_n = \emptyset$, then for all $x, y \in \mathcal{L}_{\text{pre}}$, $x \approx_n y$ holds vacuously. Under an empty observation set, `<a>` $\approx$ `<ab>`.
2. **Opaque vs Exact-Inscription Convention:**
   - Under the *opaque convention*, one speaks of inscriptions that $\approx_n$ does not separate. If $O_n = \emptyset$, supplying `<a>` after `<>` creates no new internal distinction. The relation does not itself construct a quotient. Forming a quotient is a further host operation.
   - Under the *exact-inscription convention*, state identity is defined by string identity over $\Sigma_{\text{pre}}^*$. Because `"<a>"` $\neq$ `"<>"` in $\Sigma_{\text{pre}}^*$, the strings differ.

##### Definition 2.4 (No-Transition Quiescence)
Let $\mathcal{R}$ be the rewrite relation of the Pre-Genesis regime. Prior to Genesis event admission, $\mathcal{R} = \emptyset$. Under an empty transition relation:

$$\forall t \in \mathcal{L}_{\text{pre}}, \quad \not\exists u \in \mathcal{L}_{\text{pre}} \text{ such that } t \to_{\mathcal{R}} u$$

Every well-formed inscription is irreducible by definition. No autonomous step is forced. An operational move requires external supply or explicit rule addition.

##### Definition 2.5 (Forced Separation Theorem)
Let $x, y \in \mathcal{L}_{\text{pre}}$ such that $x \approx_n y$ under current observation set $O_n$. If an external task contract $T$ requires distinguishing $x$ from $y$:

1. If a host has already formed classes of $\approx_n$, an operation defined on those classes satisfies $f([x]) = f([y])$. The equivalence does not construct the classes.
2. Therefore, no operation that sees only the current common profile can separate $x$ and $y$.
3. To satisfy task $T$, a host must supply a new observation $o^*$ such that $o^*(x) \neq o^*(y)$. That supply is not an endogenous rewrite.
4. **Non-Uniqueness of Lift:** The required observation $o^*$ is not uniquely determined. Multiple supplied predicates separate $x$ and $y$ (e.g., $o_1$: payload length is $1$; $o_2$: payload contains glyph $b$; $o_3$: payload parity).

##### Definition 2.6 (Replay Necessity and Auditor Projection)
Let $\mathcal{H}$ denote the set of execution histories, $\sigma: \mathcal{H} \to \mathcal{S}$ the state mapping, and $\pi: \mathcal{H} \to \mathcal{H}_{\text{partial}}$ an observation projection (e.g., observing only the single most recent turn).

If there exist histories $h_1, h_2 \in \mathcal{H}$ such that $\pi(h_1) = \pi(h_2)$ but $\sigma(h_1) \neq \sigma(h_2)$, then no auditor evaluating solely through $\pi$ can determine the true regime state for every history. The theorem requires enough information for the answer to be constant on the visible report fibers. Full append-only retention is a custody choice, not a mathematical necessity. A sufficient report can replace the raw history when the answer descends through that report.

---

#### 3. Comprehensive Rewriting Diagrams

The diagrams are host-side sketches. Refusal and certificate packets drawn in them, including `<<refusal>...>`, `<<cert>...>`, and `ERR_*` labels, are not words of the Pre-Genesis profile of `pfp.ebnf`. "Quotient" in a box means the observational relation. The diagram does not construct a quotient object. PG1 in these diagrams is no step, not the self-transition `<> → <>`. PG4–PG6 are externally supplied comparisons and lifts, not inscription rewrites.

##### Diagram 3.1: Pre-Genesis Intake and Quiescent Evaluation Flow

```text
+---------------------------------------------------------------------------------------------------------+
|                                PRE-GENESIS INTAKE & EVALUATION PIPELINE                                 |
+---------------------------------------------------------------------------------------------------------+
|                                                                                                         |
|   +--------------------------+                                                                          |
|   |   Raw Ingress String     |   Candidate input over character stream                                  |
|   +-------------+------------+                                                                          |
|                 |                                                                                       |
|                 v  [Strategy PG2: Lexical Firewall]                                                     |
|   +--------------------------+   Characters outside {<, >, a, b}?                                       |
|   | Lexical Alphabet Check   |----------------------------------------+                                 |
|   +-------------+------------+                                        |                                 |
|                 | Admitted in Sigma_pre                               | Outside Sigma_pre               |
|                 v                                                     v                                 |
|   +--------------------------+   Nested boundary? (<<a>>)     +-----------------------------------+     |
|   | Boundary Balance & Nest  |------------------------------->| Refusal: <<refusal><ERR_SYNTAX>>> |     |
|   +-------------+------------+   [Strategy PG3]               +-----------------------------------+     |
|                 | Well-formed flat inscription                                                          |
|                 v                                                                                       |
|   +--------------------------+                                                                          |
|   | Current Observation Set  |   Is O_n empty?                                                          |
|   |          (O_n)           |                                                                          |
|   +-------------+------------+                                                                          |
|                 |                                                                                       |
|        +--------+--------+                                                                              |
|        | O_n = empty     | O_n contains separating predicate                                            |
|        v                 v                                                                              |
|   +------------------+  +------------------------------------+                                          |
|   | Observational    |  | Separated Inscription Partition    |                                          |
|   | Equivalence:     |  | o(x) != o(y)                       |                                          |
|   | [x] == [y]       |  | [Strategy PG5: Forced Lift]        |                                          |
|   | [Strategy PG4]   |  +-----------------+------------------+                                          |
|   +--------+---------+                    |                                                             |
|            |                              v                                                             |
|            v                    +------------------------------------+                                  |
|   +------------------+          | Quiescent Terminal Receipt:        |                                  |
|   | Quiescent Normal |          | <<cert><t><receipt>>>              |                                  |
|   | Form (No-Step)   |          +------------------------------------+                                  |
|   | [Strategy PG1]   |                                                                                  |
|   +------------------+                                                                                  |
|                                                                                                         |
+---------------------------------------------------------------------------------------------------------+
```

```mermaid
flowchart TD
    subgraph Intake ["Phase 1: Ingestion & Lexical Firewall"]
        IN[Candidate Inscription] --> CHK1{Characters in Sigma_pre?}
        CHK1 -- No --> REF1["Refusal: ERR_LEXICAL_ALPHABET"]
        CHK1 -- Yes --> CHK2{Nesting Depth == 1?}
        CHK2 -- No --> REF2["Refusal: ERR_NESTING_DISALLOWED"]
        CHK2 -- Yes --> ADM[Admitted Flat Inscription]
    end

    subgraph Observational ["Phase 2: Host-supplied comparison"]
        ADM --> OBS{Observation Set O_n}
        OBS -- "O_n = empty" --> EQV["Relation: all inscriptions equivalent; no quotient built"]
        OBS -- "O_n separates x, y" --> SEP["Host-supplied separated profiles"]
        EQV --> COND{External Task Requires Separation?}
        COND -- No --> QUI["No successor; not a self-transition"]
        COND -- Yes --> LIFT["PG5: host supplies a separating observation"]
        LIFT --> SEP
    end

    subgraph Terminal ["Phase 3: Receipt Sealing"]
        SEP --> CERT["Terminal Receipt: Certified Inscription Partition"]
        QUI --> CERT
    end
```

---

##### Diagram 3.2: Observational Equivalence and Forced Lift Branching

```text
                                  Task Demands: Tell <a> Apart from <ab>
                                                    |
                                                    v
                                  Current State: O_n is Empty
                                      (<a> ~ <ab> vacuously)
                                                    |
                         +--------------------------+--------------------------+
                         |                          |                          |
                         v                          v                          v
                  Candidate Lift o_1         Candidate Lift o_2         Candidate Lift o_3
                  Predicate: len(p) == 1     Predicate: 'b' in payload  Predicate: even/odd parity
                         |                          |                          |
                         v                          v                          v
                  o_1(<a>)  = true           o_2(<a>)  = false          o_3(<a>)  = odd
                  o_1(<ab>) = false          o_2(<ab>) = true           o_3(<ab>) = even
                         |                          |                          |
                         +--------------------------+--------------------------+
                                                    |
                                                    v
                                    Separation Satisfied: o*(x) != o*(y)
                                       (No Single Lift is Unique)
```

---

#### 4. Comprehensive Strategy Inventory (PG1 through PG8)

These eight strategies remain. Each one is a host protocol step. Nested output packets such as `<<refusal>...>`, `<<equiv>...>`, `<<lift>...>`, `<<step>...>`, and `<<cert>...>` are host labels. the Pre-Genesis profile of `pfp.ebnf` refuses them. They are not endogenous rewrites of an inscription.

```text
+----------------------------------------------------------------------------------------------------------+
|                                    PRE-GENESIS STRATEGY DISPATCH MATRIX                                  |
+-----+----------------------------+-----------------------+-----------------------+-----------------------+
| ID  | Name                       | Target Stratum        | Input Pattern         | Output Form           |
+-----+----------------------------+-----------------------+-----------------------+-----------------------+
| PG1 | Ground Quiescence          | Stratum 0 (Ground)    | Bare `<>`             | No successor; not `<> → <>` |
| PG2 | Lexical Firewall           | Stratum 1 (Lexical)   | String over Char*     | Host refusal label    |
| PG3 | Non-Nesting Enforcement    | Stratum 1 (Syntax)    | Nested containers     | Parse miss; host label |
| PG4 | Observational Comparison   | Stratum 2 (Epistemic) | Inscription pair      | Supplied comparison   |
| PG5 | Supplied Separation        | Stratum 2 (Epistemic) | Conflicted profile    | Supplied observation  |
| PG6 | Convention Disambiguation  | Stratum 2 (Epistemic) | Untyped query         | Explicit convention   |
| PG7 | Replay History Custody     | Stratum 3 (Protocol)  | Step sequence         | Bound audit ledger    |
| PG8 | Quiescent Refusal Routing  | Stratum 3 (Protocol)  | Ill-posed demand      | Typed refusal packet  |
+-----+----------------------------+-----------------------+-----------------------+-----------------------+
```

---

##### Strategy PG1: Ground Token Quiescence
- **Target Stratum:** Stratum 0 (Ground State).
- **Trigger Precondition:** The host is looking at `<>` and the declared transition relation is empty.
- **Pattern:** `<>`, with no enabled step.
- **Host reading:** There is no successor. $\neg\exists y,\; \langle\rangle \to y$. That is quiescence. It is not the self-transition $\langle\rangle \to \langle\rangle$, which would already be an admitted step.
- **Operational Invariant:** The host does not synthesize a next token. The inscription stays `<>` because no step fires.

---

##### Strategy PG2: Lexical Boundary Firewall
- **Target Stratum:** Stratum 1 (Lexical Monoid).
- **Trigger Precondition:** Ingress inscription contains glyphs outside $\Sigma_{\text{pre}} = \{<, >, a, b\}$.
- **Redex Pattern:** Inscription $w \in \Sigma^*$ containing character $c \notin \Sigma_{\text{pre}}$.
- **Rewrite Rule:**
  $$w \quad \xrightarrow{\text{PG2}} \quad \langle\langle\text{refusal}\rangle \langle\text{errlexicalglyph}\rangle \langle c \rangle\rangle$$
- **Operational Invariant:** The host refuses the string. It does not guess a token mapping. The nested packet in the display above is a host label, not a word of the Pre-Genesis profile of `pfp.ebnf`.

---

##### Strategy PG3: Non-Nesting Flatness Enforcement
- **Target Stratum:** Stratum 1 (Syntax Inscription).
- **Trigger Precondition:** Ingress term attempts recursive boundary nesting (e.g., `<<>>` or `<<a>>`).
- **Redex Pattern:** $\langle \dots \langle \dots \rangle \dots \rangle$.
- **Rewrite Rule:**
  $$\langle u \langle v \rangle w \rangle \quad \xrightarrow{\text{PG3}} \quad \langle\langle\text{refusal}\rangle \langle\text{errnestedboundary}\rangle\rangle$$
- **Operational Invariant:** The host refuses a nested string. That refusal is a parse miss under the Pre-Genesis profile of `pfp.ebnf`, not a rewrite the alphabet performs. The nested refusal packet below is a host label, not a grammar word.

---

##### Strategy PG4: Observational Comparison under Empty Context
- **Target Stratum:** Stratum 2 (Epistemic State).
- **Trigger Precondition:** A host compares two inscriptions $x, y \in \mathcal{L}_{\text{pre}}$ when the supplied observation set $O_n$ is empty.
- **Supplied operation, not an inscription rewrite:** $\operatorname{compare}(x, y)$ with $O_n = \emptyset$.
- **Host label:**
  $$\operatorname{compare}(x, y) \quad \text{recorded as} \quad \langle\langle\text{equiv}\rangle \langle x \rangle \langle y \rangle \langle\text{vacuous}\rangle\rangle$$
- **Operational Invariant:** Records regime-relative equivalence. It does not assert string equality, and it does not construct a quotient.

---

##### Strategy PG5: Host-Supplied Separation
- **Target Stratum:** Stratum 2 (Epistemic State).
- **Trigger Precondition:** An external task contract $T$ requires distinct answers for $x \approx_n y$.
- **Supplied operation, not an inscription rewrite:** the host chooses $\operatorname{distinguish}(x, y)$ where $x \approx_n y$.
- **Host label:**
  $$\operatorname{distinguish}(x, y) \quad \text{recorded as} \quad \langle\langle\text{lift}\rangle \langle o^* \rangle \langle\langle x \rangle \langle o^*(x) \rangle\rangle \langle\langle y \rangle \langle o^*(y) \rangle\rangle\rangle$$
  where the supplied $o^*$ satisfies $o^*(x) \neq o^*(y)$.
- **Operational Invariant:** $o^*$ is declared by the host. The protocol records that $o^*$ is not uniquely forced. The alphabet does not select it.

---

##### Strategy PG6: Convention Disambiguation
- **Target Stratum:** Stratum 2 (Epistemic State).
- **Trigger Precondition:** A host is asked whether a presentation change is a new state, and no convention has been declared.
- **Supplied operation, not an inscription rewrite:** $\operatorname{is\_new\_state}(t_1, t_2)$.
- **Host label:**
  $$\operatorname{is\_new\_state}(t_1, t_2) \quad \text{recorded as} \quad \langle\langle\text{undecidable\_without\_convention}\rangle \langle\text{opaque\_convention}\rangle \langle\text{exact\_convention}\rangle\rangle$$
- **Operational Invariant:** The host does not give an unhedged binary answer when the answer depends on an undeclared convention. Declaring the convention is an external act.

---

##### Strategy PG7: Replay History Ledger Accumulation
- **Target Stratum:** Stratum 3 (Protocol Custody).
- **Trigger Precondition:** A rewrite step transition $t_k \to t_{k+1}$ occurs.
- **Redex Pattern:** Inscription change $(t_k, t_{k+1})$.
- **Rewrite Rule:**
  $$(H_k, t_k \to t_{k+1}) \quad \xrightarrow{\text{PG7}} \quad H_{k+1} = H_k \mathbin{\Vert} \langle\langle\text{step}\rangle \langle k+1 \rangle \langle t_k \rangle \langle t_{k+1} \rangle\rangle$$
- **Operational Invariant:** Keeps enough of the history that the required answer is constant on the fibers of the visible report. Full append-only retention is a provenance choice, not a requirement of the theorem. If a first-match reconstruction is used on a fiber whose answers conflict, it returns the first listed answer. That value is not a certified reconstruction.

---

##### Strategy PG8: Quiescent Refusal Routing
- **Target Stratum:** Stratum 3 (Protocol Custody).
- **Trigger Precondition:** A host is asked for an operation the regime has not been given, for example arithmetic. The refusal follows from that missing operation. It does not follow from the choice of glyphs $a$ and $b$.
- **Supplied refusal, not an alphabet law:** $\operatorname{eval}_{\text{arithmetic}}(t)$ where no arithmetic operation has been supplied.
- **Host label:**
  $$\operatorname{eval}_{\text{arithmetic}}(t) \quad \text{recorded as} \quad \langle\langle\text{refusal}\rangle \langle\text{errnoarithmeticcapacity}\rangle\rangle$$
- **Operational Invariant:** The host refuses the unavailable operation and does not invent a result. The nested refusal packet is a host label, not a word of the Pre-Genesis profile of `pfp.ebnf`.

---

#### 5. Concrete Worked Rewriting Traces

##### Trace 1: Ground Quiescence on `<>`
**Initial State:** Prompt supplies ground token `<>` and requests one operational step.
```text
<>
```
**Step 1:** Evaluator checks rule set $\mathcal{R}$ in Pre-Genesis.
$$\mathcal{R} = \emptyset$$
**Step 2:** Apply Strategy PG1 (Ground Token Quiescence).
No active redexes exist; no transition is enabled. The inscription is unchanged because no step fired. That is not the self-transition `<> → <>`.
**Terminal Normal Form:**
```text
<>
```
*Receipt:* `<<cert><<token><>>><<status><quiescent>><<steps><0>>>>`

---

##### Trace 2: Forced Separation of `<a>` and `<ab>` under External Task
**Initial State:** Task contract $T$ demands: `"Route <a> to left, <ab> to right"`.
Current observation set: $O_0 = \emptyset$.
```text
task<distinguish<<a>,<ab>>>
```
**Step 1:** Audit observational equivalence (Strategy PG4).
Since $O_0 = \emptyset$, `<a>` $\approx_0$ `<ab>`. Both evaluate to the same equivalence class $[ \langle a \rangle ]$. Task cannot be resolved on existing quotient.
**Step 2:** Trigger Forced Separation Lift (Strategy PG5).
Evaluator selects separating predicate $o_{\text{len}}: \text{payload length} == 1$.
- $o_{\text{len}}(a) = \text{true}$
- $o_{\text{len}}(ab) = \text{false}$
**Step 3:** Split quotient classes:
$$[ \langle a \rangle ]_{\text{new}} \neq [ \langle ab \rangle ]_{\text{new}}$$
**Step 4:** Route task destinations deterministically:
- `<a>` $\mapsto$ `left`
- `<ab>` $\mapsto$ `right`
**Terminal Normal Form:**
```text
<<partition><<left><a>><<right><ab>>><<obs><len1>>>
```
*Receipt:* `<<cert><<status><separated>><<predicate><len1>><<canonical_lift><false>>>>`

---

##### Trace 3: Quiescent Codebook Enclosure Transformation
**Source Natural Language Prompt:**
`"Consider two distinct initial states alpha and beta where alpha has no mark and beta has mark a."`
1. **Quarantine Prose Spans into Codebook:**
   - Slot $s_0$: `"state alpha has no mark"` $\mapsto$ `<>`
   - Slot $s_1$: `"state beta has mark a"` $\mapsto$ `<a>`
2. **Apply Strategy PG2 & PG3:**
   Form pure Pre-Genesis regime string:
   ```text
   {<>,<a>}
   ```
3. **Audit Regime Conformance:**
   Evaluated against the Pre-Genesis profile of `pfp.ebnf`: conforms to `pre_genesis_regime`.
4. **Emit Verified Custody Receipt:**
   ```text
   <<regime><tokens><<ground><>><<occupied><a>>><<codebook><s0><s1>>>
   ```

---

#### 6. Anti-Patterns and Refusal Catalog

| Anti-Pattern ID | Name | Violation Description | Evaluator Error Code |
|---|---|---|---|
| **AP-PG01** | Lexical Alphabet Leakage | Admitting characters outside $\{<, >, a, b\}$. | `ERR_LEXICAL_ALPHABET` |
| **AP-PG02** | Nested Container Defect | Admitting nested brackets `<<>>` violating flat adjacency. | `ERR_NESTING_DISALLOWED` |
| **AP-PG03** | Spontaneous Autonomous Step | Hallucinating a continuation from `<>` with empty relation $\mathcal{R}$. | `ERR_SPONTANEOUS_STEP` |
| **AP-PG04** | Smuggled Counting Multiplicity | Assuming counting semantics prior to declared observation lift. | `ERR_UNLICENSED_COUNTING` |
| **AP-PG05** | One-Turn Certification | Certifying state without verifying full history trace. | `ERR_ONE_TURN_BLINDNESS` |
| **AP-PG06** | Unique Tower Promotion | Promoting an arbitrary separating observation into a uniquely forced law. | `ERR_UNEARNED_UNIQUENESS` |

---

#### 7. Claim Hygiene Quadrant

In accordance with the workspace Claim Hygiene Rule, the claims supported by this document are explicitly bounded:

1. **What this document supports:**
   - A host-side protocol over inscriptions in the four-glyph alphabet $\Sigma_{\text{pre}} = \{<, >, a, b\}$, using the Pre-Genesis profile of `pfp.ebnf` as notation only.
   - Eight host strategies (PG1 through PG8): ground quiescence with no successor, lexical firewalling, non-nesting refusal, observational comparison, a supplied separating observation, convention disambiguation, sufficient replay information, and refusal of operations that were not supplied.
   - The definitions of no-transition quiescence, observational equivalence, a non-unique supplied lift, and replay necessity. Quiescence is $\neg\exists y,\; x \to y$, not $x \to x$. Replay necessity requires sufficient fiber-constant information, not full history as a mathematical necessity.
   - Concrete host traces and an anti-pattern catalog. Nested certificate and refusal packets in those traces are labels, not grammar words.

2. **What this document does not support:**
   - Does not present PG1–PG8 as endogenous laws of the primitive regime.
   - Does not claim that any language model autonomously invents these strategies without external prompting or scaffolding.
   - Does not establish empirical task performance rates across model families.
   - Does not claim that a separating observation is unique, or that the grammar constructs a quotient, a carrier, or a transition.
   - Does not attribute the arithmetic refusal to the choice of glyphs.
   - Does not mint authority or self-certify correctness (`AuthorityEffect: None`).

3. **The narrowest defensible claim:**
   - Under the Pre-Genesis profile of `pfp.ebnf` and the recorded trials, PG1–PG8 are a host protocol for handling inscriptions over $\Sigma_{\text{pre}}$. They do not install arithmetic, a self-transition, or an unhedged continuation.

4. **The next test needed:**
   - Run `py -3.12 atlas/papers/000_anomalon_cosmos/ANA-000-PREGEN/code/check_pre_genesis.py` against the conformance cases. This document does not record that run.

## Source 4: rewriting_strategies_sn_wire.md

### Rewriting S(n) presentations

AuthorityEffect: None. This is a declared extension specification.

The [flat grammar](pfp.ebnf) parses ground, supplied mark, pair,
cut, lift, retraction and refusal syntax. It does not define a rewrite system.
In particular, its lift body cannot contain another complete presentation.
The recursive `sn-wire-v2` profile in [sn_audit.py](../code/sn_audit.py) handles
nested presentations; selecting that profile is an explicit grammar choice.

#### A typed reduction that is justified

For an injection u:A→B and its partial inverse r̂:B→A+{NON_DESCENT}, the rule

\[
\widehat r(u(x))\rightsquigarrow\mathrm{inl}(x)
\]

is justified by the old-image law. In the flat Lean example, A is exactly
`BasePresentation`, not all nested syntax. Composition of partial inverses
uses the actual composable source and target types and propagates refusal.
There is no general rule r_j(r_k(x))=r_min(j,k)(x): its terms may not even have
matching types. Nor is an undefined boundary ∂_k a descent test.

#### Paths need their own constructors

A relation a→b and b→c supplies a composable path only after a path category
or equivalent construction is declared. It does not imply an existing primitive
edge a→c. A free category adds identity paths; irreflexive generating edges
remain distinct from identities. The earlier loop reduction to the lone byte
`<` was malformed and is withdrawn.

A polygraph additionally needs typed source and target maps, composition and
higher cells. Merely listing terms, rules and joins does not supply that data.
For a concrete finite confluence calculation use
[Example E11](../levels/level_11_polygraph_confluence_peaks.md).
The local `Polygraph2` class only normalizes repeated `<>` strings by a chosen
length-decreasing rule. It does not alter source opaque-token semantics.

#### Transport to packet syntax

A packet encoding must preserve constructor tags, admit a parser and satisfy
round-trip laws on its stated image. [Example E17](../levels/level_17_per_lift_dialects.md)
and `sn_audit.py` demonstrate the tagged boundary encoding. A codec changes
representation; source execution, authorization and semantic preservation
remain separate checks.

---

#### Retraction Down-Map Reductions & Pilot Grounding (Rewrite 09)

In the empirical benchmark harness [`omega_engine_pfp/tests/pilot_0000000`](../../../experiments/pfp/workflows/wf06_dialect_sweep/pilots/pilot_0000000), the S(n) Stage Wire & Retraction Down-Map Form is evaluated as Ingress Dialect `rewrite_09` (`seed_rewrite_09.yaml` and `p_star_rewrite_09.yaml`):

```text
r_1<x->y>
```

##### Formal Specification of Rewrite 09
- **Governing Strategy:** S(n) Section-Retraction Reduction Laws & Directed Cut Composition.
- **Dialect Tier:** S(n) Stage Wire (`sn-presentation-v1`).
- **Semantic Carrier:** `LinearSystem(dimension=2, field=Rational)` mapped into a directed transition cut $x \to y$ evaluated under the retraction down-map $r_1$.
- **Reduction Rule:**
  \[
  r_1(\langle x \to y \rangle) \rightsquigarrow \begin{cases}
  \operatorname{inl}(x + y) & \text{if } (x, y) \text{ is in the pre-image of the linear system embedding } u_1, \\
  \operatorname{inr}(\mathrm{NON\_DESCENT}) & \text{otherwise.}
  \end{cases}
  \]
- **Trace Diagnostic:** Without an explicit schema channel for scalar answers, raw scratchpad evaluations exhibit antiskill `antiskill_schema_displacement`. Under $P^*$ compilation, the SPK-001 policy envelope guides the reduction to scalar evaluation while preserving the fail-closed refusal boundary if arithmetic licenses are omitted.

---

#### Claim Hygiene Quadrant

1. **What this document supports:**
   - Formalizes the typed retraction down-map reduction rules for S(n) presentations.
   - Grounded directly in `pfp.ebnf` and verified by `sn_audit.py`.
   - Links the theoretical retraction law to empirical test dialect `rewrite_09` in `pilot_0000000`.

2. **What this document does not support:**
   - Does not assert that higher boundaries $\partial_k$ or arbitrary retraction compositions are generally confluent without explicit polygraph syzygies.
   - Does not mint authority or self-certify correctness (`AuthorityEffect: None`).

3. **Narrowest defensible claim:**
   - Under the declared assumptions of `pfp.ebnf` and the old-image law, retraction down-maps define typed partial inverses that deterministically propagate refusal outside the admitted pre-image.

4. **Next test needed:**
   - Execute formal Lake elaboration of the retraction down-map in `education/002_sn/lean4/` to ensure zero axiom injection.

## Source 5: rewriting_strategies_mssn_wire.md

### Formal Rewriting Architecture, Diagrams, and Strategy Definitions over the 38-Character Wire Substrate (Γ₃₈)

**AuthorityEffect:** None.  
**Framework:** Minimal Symbol System (MSS-N) Rewriting Subsystem & Proposal Fidelity Protocol (PFP).  
**Substrate Alphabet:** $\Gamma_{38} = \{a..z\} \cup \{0..9\} \cup \{<, >\}$.  
**Normative Status:** Active Architectural Specification and Formal Rewriting Engine Reference.

---

#### 1. The Expressive Universe of the 38-Character Wire Alphabet ($\Gamma_{38}$)

The Minimal Symbol System wire representation is built on a finite terminal alphabet of exactly 38 glyphs:

$$\Gamma_{38} = \Sigma_{\text{latin}} \cup \Sigma_{\text{digit}} \cup \Sigma_{\text{boundary}}$$

where:
- $\Sigma_{\text{latin}} = \{a, b, c, d, e, f, g, h, i, j, k, l, m, n, o, p, q, r, s, t, u, v, w, x, y, z\}$ ($|\Sigma_{\text{latin}}| = 26$)
- $\Sigma_{\text{digit}} = \{0, 1, 2, 3, 4, 5, 6, 7, 8, 9\}$ ($|\Sigma_{\text{digit}}| = 10$)
- $\Sigma_{\text{boundary}} = \{<, >\}$ ($|\Sigma_{\text{boundary}}| = 2$)

##### 1.1 Expressive Totality without Smuggled Containers

Conventional computational languages rely on ambient formatting conventions (spaces, tabs, newlines, commas, semicolons, parentheses, brackets, braces, and punctuation). Under the foundational discipline of the Minimal Symbol System (MSS-N), we refuse smuggled ambient containers. Prior to admitting an explicit delimiter, not even whitespace exists.

The 38-character inventory $\Gamma_{38}$ is sufficient to construct:

1. **Arbitrary Recursive Syntax Trees (ASTs):** The pair-balanced boundaries `<` and `>` provide unambiguous hierarchical nesting. Sibling packets are concatenated by direct adjacency (`<p1><p2>`), eliminating any requirement for whitespace or punctuation separators.
2. **Positional Arithmetic and Arbitrary Discrete Numerals:** The 10 decimal digits $\{0..9\}$ support unbounded positional natural numbers $\mathbb{N}$ (admitted at Level 28 as shown in [38-Symbol Ladder Insert](../levels/level_insert_38_symbol_ladder_and_transfinite_forms.md)).
3. **Exact Field Arithmetic ($\mathbb{Q}$):** Exact rational numbers are encoded as ordered numerator-denominator tuples inside boundary packets via a declared rational codec, e.g., `<<rat><pos><3><4>>` denoting $+3/4$, avoiding floating-point imprecision and unbalanced boundary delimiters.
4. **Abstract Simplicial Complexes and Higher Topology:** Atoms denote 0-simplices (`<a>`), adjacent pairings denote directed 1-simplices (`<ab>`), and ordered composite packets denote higher $k$-simplices (`<<2><a><b><c>>>` for a 2-simplex face).
5. **Polygraph Rewrite Rules and Confluence Cells:** 2-cells (rewrite rules) are encoded as `<<rule><id><<lhs><rhs>>>>`, and 3-cells (critical peak syzygies) are encoded as `<<peak><apex><left><right><join>>>` as specified in [Level 11: Polygraph Rewrites & Confluence Peaks](../levels/level_11_polygraph_confluence_peaks.md).
6. **Proposal Fidelity Directives & Role Envelopes:** Claims, assumptions, derivations, checks, and typed refusals are expressed as structured packet envelopes (`<<assume><p><x>>>`, `<<derive><p><y>>>`, `<<refusal><errcode>>>`).

##### 1.2 Substrate Dialect Stratification

The literature and experimental traces distinguish three practical dialect tiers operating over or extending $\Gamma_{38}$:

| Dialect Tier | Lexical Alphabet | Structural Format | Example Inscription | Operational Role |
|---|---|---|---|---|
| **Tier S (Strict Boundary Wire)** | $\Gamma_{38}$ strictly (no spaces, commas, or punctuation) | Balanced packet trees (`mss-boundary-v1`) | `<<op><1><<arg><a>>>>` | Machine-verified wire substrate, zero-whitespace parsing, canonical storage |
| **Tier H (Head-Word Presentation)** | $\Gamma_{38} \cup \{\text{space}, \text{newline}, ',', '=', '+', '*', '-'\}$ | Headed application forms | `lp<var<x>, dom<0,10>>` | Human-legible trace inspection, diagnostic debugging, pedagogical walkthroughs |
| **Tier D (PFP Directive Protocol)** | $\Gamma_{38} \cup \{\text{A-Z}, \text{space}, '\_'\}$ | Space-delimited command directives | `<assume p1 <ab>>` | Host oracle session coordination, typed failure routing (`<refusal ERR_EMPTY>`) |

A rewrite transformation must declare its source and target tiers. The primary target for verified execution and cryptographic receipt binding is **Tier S**.

---

#### 2. Formal Mathematical Definitions of Rewriting over $\Gamma_{38}$

##### Definition 2.1 (Substrate Inscriptions and Word Monoid)
Let $\Gamma_{38}$ be the declared 38-glyph alphabet. The set of all finite inscriptions over $\Gamma_{38}$ is the free monoid $\Gamma_{38}^*$ under word concatenation, with the empty inscription denoted $\varepsilon$ and identity $\varepsilon \cdot w = w \cdot \varepsilon = w$. The length of an inscription $w \in \Gamma_{38}^*$ is denoted $|w|$.

##### Definition 2.2 (The Strict Boundary Packet Algebra $\mathcal{P}_{38}$)
The carrier of non-boundary alphanumeric tokens is $\mathcal{W}_{36} = (\Sigma_{\text{latin}} \cup \Sigma_{\text{digit}})^+$. The algebra of strict boundary packets $\mathcal{P}_{38} \subset \Gamma_{38}^*$ is the minimal set defined inductively by the formal grammar:

$$\begin{aligned}
\text{packet} &::= \text{ground} \mid \text{atom} \mid \text{composite} \\
\text{ground} &::= \texttt{"<"} \texttt{">"} \\
\text{atom} &::= \texttt{"<"} \, w \, \texttt{">"} \quad (w \in \mathcal{W}_{36}) \\
\text{composite} &::= \texttt{"<"} \, p_1 \, p_2 \dots p_k \, \texttt{">"} \quad (k \ge 1, \, p_i \in \mathcal{P}_{38})
\end{aligned}$$

Every packet $p \in \mathcal{P}_{38}$ is bracket-balanced, non-empty, and contains no whitespace or unescaped auxiliary delimiters.

##### Definition 2.3 (Term Positions, Addresses, and Subterm Extraction)
For any packet $t \in \mathcal{P}_{38}$, the set of valid tree positions $\operatorname{Pos}(t) \subset \mathbb{N}^*$ is defined recursively:
1. The empty position $\epsilon \in \operatorname{Pos}(t)$ addresses the root term: $t|_\epsilon = t$.
2. If $t = \langle p_1 p_2 \dots p_k \rangle$, then for each $i \in \{1, \dots, k\}$ and $q \in \operatorname{Pos}(p_i)$, the concatenated address $i \cdot q \in \operatorname{Pos}(t)$, with subterm extraction:
   $$t|_{i \cdot q} = (p_i)|_q$$
3. For any position $p \in \operatorname{Pos}(t)$ and replacement packet $s \in \mathcal{P}_{38}$, the term replacement $t[s]_p$ denotes the packet obtained by substituting $s$ at address $p$.

##### Definition 2.4 (Packet Rewrite Systems)
A **rewrite rule** over $\mathcal{P}_{38}$ is an ordered pair of packets $R = (\ell \to r)$ where $\ell, r \in \mathcal{P}_{38}$, $\ell \neq \langle\rangle$, and every variable marker occurring in $r$ occurs in $\ell$.

A **packet rewrite system** is a finite set of rules $\mathcal{R} = \{(\ell_i \to r_i)\}_{i=1}^m$.

A packet $s \in \mathcal{P}_{38}$ **rewrites in one step** to $t \in \mathcal{P}_{38}$ under $\mathcal{R}$ (written $s \to_{\mathcal{R}} t$) if and only if:
$$\exists p \in \operatorname{Pos}(s), \quad \exists (\ell \to r) \in \mathcal{R}, \quad \exists \sigma \quad \text{such that} \quad s|_p = \sigma(\ell) \quad \text{and} \quad t = s[\sigma(r)]_p$$
where $\sigma: \mathcal{V} \to \mathcal{P}_{38}$ is a substitution mapping variable slots to sub-packets.

The reflexive-transitive closure of $\to_{\mathcal{R}}$ is denoted $\to_{\mathcal{R}}^*$. The symmetric-reflexive-transitive closure is the convertibility relation $\equiv_{\mathcal{R}}$.

##### Definition 2.5 (Confluence, Termination, and Church-Rosser Properties)
1. **Joinability:** Two terms $t_1, t_2 \in \mathcal{P}_{38}$ are joinable (written $t_1 \downarrow_{\mathcal{R}} t_2$) if there exists $u \in \mathcal{P}_{38}$ such that $t_1 \to_{\mathcal{R}}^* u$ and $t_2 \to_{\mathcal{R}}^* u$.
2. **Confluence:** $\mathcal{R}$ is confluent if for all $s, t_1, t_2 \in \mathcal{P}_{38}$, $t_1 \leftarrow_{\mathcal{R}}^* s \to_{\mathcal{R}}^* t_2 \implies t_1 \downarrow_{\mathcal{R}} t_2$.
3. **Local Confluence (WCR):** $\mathcal{R}$ is locally confluent if for all $s, t_1, t_2 \in \mathcal{P}_{38}$, $t_1 \leftarrow_{\mathcal{R}} s \to_{\mathcal{R}} t_2 \implies t_1 \downarrow_{\mathcal{R}} t_2$.
4. **Strong Normalization (Termination):** $\mathcal{R}$ is terminating if there is no infinite chain of reductions $s_0 \to_{\mathcal{R}} s_1 \to_{\mathcal{R}} s_2 \dots$.
5. **Newman's Lemma:** Under the declared assumptions of strong normalization and local confluence, $\mathcal{R}$ is globally confluent.
6. **Unique Normal Forms:** If $\mathcal{R}$ is terminating and confluent, every term $t \in \mathcal{P}_{38}$ reduces to a unique irreducible normal form, denoted $t\!\downarrow_{\mathcal{R}} \in \mathrm{NF}(\mathcal{R})$.

##### Definition 2.6 (Critical Pairs and 2-Polygraph Syzygies)
Let $(\ell_1 \to r_1)$ and $(\ell_2 \to r_2)$ be two rules in $\mathcal{R}$ whose left-hand sides overlap non-trivially at subterm position $p \in \operatorname{Pos}(\ell_1)$. Let $\mu = \operatorname{mgu}(\ell_1|_p, \ell_2)$ be their most general unifier. The divergence:
$$t_1 = \operatorname{replace}_p(\mu(\ell_1),\mu(r_2)) \quad \xleftarrow{\ell_2 \to r_2} \quad s = \mu(\ell_1) \quad \xrightarrow{\ell_1 \to r_1} \quad t_2 = \mu(r_1)$$
constitutes a **critical peak**; $\operatorname{replace}_p(t,u)$ replaces the subterm of $t$ at position $p$ by $u$. The pair $\langle t_1, t_2 \rangle$ is a **critical pair**. In the 2-polygraph representation of MSS-11, this peak represents a 2-cell boundary whose joinability $\exists j, t_1 \to^* j \leftarrow^* t_2$ defines an interior 3-cell (syzygy).

##### Definition 2.7 (Simplicial Homology and Boundary-Quotient Rewrites)
Let $K = (V, E, F)$ be a finite simplicial complex encoded as boundary packets over $\Gamma_{38}$.
1. **Chain Groups:** $C_0(K) = \mathbb{Z}[V]$, $C_1(K) = \mathbb{Z}[E]$, $C_2(K) = \mathbb{Z}[F]$.
2. **Boundary Operators:**
   $$\partial_1(\langle ab \rangle) = \langle b \rangle - \langle a \rangle, \qquad \partial_2(\langle abc \rangle) = \langle bc \rangle - \langle ac \rangle + \langle ab \rangle$$
   satisfying the nilpotence condition $\partial_1 \circ \partial_2 = 0$.
3. **Homological Obstruction:** A 1-chain $z \in C_1(K)$ is a 1-cycle if $\partial_1 z = 0$. It represents an unbridged obstruction if its homology class $[z] \neq 0 \in H_1(K) = \ker \partial_1 / \operatorname{im} \partial_2$.
4. **Boundary-Quotient Cycle Repair Rewrite:** As governed by [MSSN-BQNF](../normal_forms/nf.mssn.bqnf.yaml), an obstruction cycle $z$ rewrites to coboundary equilibrium via an injected 2-cell preimage $c \in C_2(K_{\text{ext}})$:
   $$z \quad \xrightarrow[\text{cycle-repair}]{\text{inject } c} \quad z - \partial_2(c) = 0 \pmod{\operatorname{im} \partial_{2,\text{ext}}}$$

---

#### 3. Comprehensive Rewriting Diagrams

##### Diagram 3.1: Macro End-to-End Rewriting Architecture Flow

This diagram illustrates the complete transformation lifecycle: intake of an unstructured or semi-structured prompt, partition into typed role spans, encoding into a strict wire proposal, syntax checking through the Syntactic Firewall, term rewrite chase to normal form, homological cycle verification, and fail-closed routing by the host oracle.

```text
+---------------------------------------------------------------------------------------------------------+
|                                    MACRO REWRITING ARCHITECTURE PIPELINE                                |
+---------------------------------------------------------------------------------------------------------+
|                                                                                                         |
|   +--------------------------+                                                                          |
|   |  Natural Language Prompt |   (P: Raw task text, constraints, background context)                    |
|   +-------------+------------+                                                                          |
|                 |                                                                                       |
|                 v  [Strategy R1 / R2: Role Partitioning & Enclosure]                                    |
|   +--------------------------+                                                                          |
|   | Declared Role Spans (AST)|   (Partitioned: task, constraint, context, output, unresolved)           |
|   +-------------+------------+                                                                          |
|                 |                                                                                       |
|                 v  [Strategy R6: Boundary Serialization -> Gamma38]                                     |
|   +--------------------------+                                                                          |
|   | Strict Wire Proposal (W) |   W = <<p><v1><<q><s0>><<c><s1>><<d><s2>>>> in P_38                      |
|   +-------------+------------+                                                                          |
|                 |                                                                                       |
|                 +-----------------------+                                                               |
|                 |                       |                                                               |
|                 | Syntax Valid?         | Syntax Malformed / Outside Gamma38                            |
|                 v                       v                                                               |
|   +--------------------------+   +------------------------------------+                                 |
|   |  Syntactic Firewall Gate |   | Refusal Terminal: <refusal ERR_SYN>|  [Strategy R8]                   |
|   +-------------+------------+   +------------------------------------+                                 |
|                 |                                                                                       |
|                 v  [Evaluator::PolygraphRewriter: Term & Packet Reductions]                             |
|   +-------------------------------------------------------------------+                                 |
|   |             REWRITE CHASE TO CANONICAL NORMAL FORM                |                                 |
|   |                                                                   |                                 |
|   |   W = t_0  --R9-->  t_1  --R10-->  t_2  --R11--> ... --> W_nf     |                                 |
|   |                                                                   |                                 |
|   |   * R9:  Simplicial Boundary Reduction (d_k elimination)          |                                 |
|   |   * R10: Positional Arithmetic & Rational Simplification          |                                 |
|   |   * R11: Critical Peak Join (Confluence Chase)                    |                                 |
|   +----------------------------------+--------------------------------+                                 |
|                                      |                                                                  |
|                                      v  [Evaluator::IncidenceValidator / HodgeProjector]                |
|   +-------------------------------------------------------------------+                                 |
|   |               OBSTRUCTION AUDIT & HOMOLOGICAL CHECK               |                                 |
|   |                                                                   |                                 |
|   |   Is 1-cycle obstructed? (d_1 z = 0 with [z] != 0 in H_1)         |                                 |
|   +------------------+--------------------------------+---------------+                                 |
|                      |                                |                                                 |
|          [No Obstruction / Repaired]                  | [Unrepaired / Active Obstruction]               |
|                      |                                |                                                 |
|                      v                                v                                                 |
|   +------------------------------------+   +------------------------------------+                       |
|   | Terminal Routing: <cert <W_nf><w>>>|   | Terminal Routing: <repair <z><c>>> |                       |
|   | Status: CERTIFIED / ACCEPTED       |   | or <refusal ERR_OBSTRUCTION>       |                       |
|   +------------------------------------+   +------------------------------------+                       |
|                                                                                                         |
+---------------------------------------------------------------------------------------------------------+
```

```mermaid
flowchart TD
    subgraph Intake ["Phase 1: Ingestion & Boundary Quarantine"]
        P[Prose Request P] --> SP[Segmenter / Codebook]
        SP --> W["Strict Wire Proposal W in P_38"]
    end

    subgraph Gate ["Phase 2: Syntactic Firewall"]
        W --> CHK{Grammar Check over Gamma38}
        CHK -- Rejected --> REF1["Refusal: <<refusal><ERR_SYNTAX>>"]
        CHK -- Accepted --> PR["Admitted Wire AST"]
    end

    subgraph Rewrite ["Phase 3: Polygraph Reduction Engine"]
        PR --> R9["R9: Simplicial Boundary Reduction"]
        R9 --> R10["R10: Positional Arithmetic Normalization"]
        R10 --> R11["R11: Critical Peak Join & Confluence"]
        R11 --> NF["Normal Form W_nf in NF(R)"]
    end

    subgraph Homology ["Phase 4: Homological Verification"]
        NF --> CYC{Obstruction Cycle Check: d1 z == 0}
        CYC -- "Trivial ([z] == 0)" --> PASS["Class Vanishes: [z] = 0 in H1"]
        CYC -- "Obstructed ([z] != 0)" --> REP{2-Cell Preimage Exists?}
        REP -- Yes --> BQNF["BQNF Cycle Repair: z -> z - d2 c"]
        REP -- No --> REF2["Refusal: <<refusal><ERR_OBSTRUCTION>>"]
        BQNF --> PASS
    end

    subgraph Terminal ["Phase 5: Terminal Route Packaging"]
        PASS --> CERT["Certificate Receipt: <<cert><W_nf><receipt>>>"]
    end
```

---

##### Diagram 3.2: Polygraph Confluence Peak & Critical Diamond Join

This diagram models local confluence verification in `Evaluator::PolygraphRewriter` under [MSS-11](../levels/level_11_polygraph_confluence_peaks.md). When two rewrite rules overlap on a shared subterm, they generate a critical divergence peak. Confluence requires both branches to reduce to an identical join term $j$.

```text
                                Apex Term s in P_38
                               (Overlapping Redexes)
                                      /     \
                                     /       \
                    Rule R_alpha    /         \    Rule R_beta
                   at address p_1  /           \  at address p_2
                                  v             v
                             Branch t_1     Branch t_2
                                  |             |
                                  |             |
                          Rewrite |             | Rewrite
                          Steps   |             | Steps
                          (R*)    |             | (R*)
                                  v             v
                             Reduct u_1     Reduct u_2
                                  \             /
                                   \           /
                                    \         /
                                     v       v
                                  Common Join j
                           (Canonical Normal Form s|v)
```

```mermaid
graph TD
    S["Apex Packet s: <<add><<mul><2><3>><<add><4><5>>>>"]
    T1["Left Step t_1: <<add><6><<add><4><5>>>>"]
    T2["Right Step t_2: <<add><<mul><2><3>><9>>"]
    U1["Left Reduct u_1: <<add><6><9>>"]
    U2["Right Reduct u_2: <<add><6><9>>"]
    J["Unique Join j: <15>"]

    S -->|Rule: mul<2,3> -> 6| T1
    S -->|Rule: add<4,5> -> 9| T2
    T1 -->|Rule: add<4,5> -> 9| U1
    T2 -->|Rule: mul<2,3> -> 6| U2
    U1 -->|Rule: add<6,9> -> 15| J
    U2 -->|Rule: add<6,9> -> 15| J
```

---

##### Diagram 3.3: The 5-Stratum Expressive Rewriting Hierarchy over $\Gamma_{38}$

Rewriting over $\Gamma_{38}$ operates across five distinct abstraction strata, from lexical strings to higher operadic verification:

```text
+---------------------------------------------------------------------------------------------------------+
|                              THE 5-STRATUM REWRITING LADDER OVER GAMMA38                                |
+---------------------------------------------------------------------------------------------------------+
|                                                                                                         |
|  STRATUM 5: PROPOSAL-HOST GAME & TERMINAL EVALUATION                                                    |
|  * Objects: Proposals W, Host Receipts, Certificates, Typed Refusals                                    |
|  * Reductions: W -> <<cert><W_nf><receipt>>> | <<refusal><ERR_CODE>>                                    |
|  * Evaluator: Evaluator::TerminalRouter, Evaluator::AuthorityGovernor                                   |
|                                                                                                         |
|  STRATUM 4: SIMPLICIAL & COHOMOLOGICAL CYCLE REPAIR                                                     |
|  * Objects: k-Simplices, Oriented Chains C_k, Boundary Complexes d_k                                    |
|  * Reductions: z -> z - d_{k+1}(c) = 0 (Obstruction cycle repair to zero harmonic class)               |
|  * Evaluator: Evaluator::IncidenceValidator, Evaluator::HodgeProjector (MSSN-BQNF)                      |
|                                                                                                         |
|  STRATUM 3: STRUCTURAL BOUNDARY PACKET REWRITING                                                        |
|  * Objects: Well-formed trees P_38, Subterms, Context Replacements t[s]_p                               |
|  * Reductions: <<op><arg1>...<argk>> -> <result> (First-order & higher-order packet terms)              |
|  * Evaluator: Evaluator::PolygraphRewriter (MSS-11 Church-Rosser reduction)                             |
|                                                                                                         |
|  STRATUM 2: POSITIONAL ARITHMETIC & RATIONAL REDUCTION                                                  |
|  * Objects: Base-10 Numeral Strings {0..9}+, Exact Fraction Pairs <<num><den>>                          |
|  * Reductions: <<add><n><m>> -> <sum>, <<mul><<a1><b1>><<a2><b2>>> -> <<mul a1 a2><mul b1 b2>>        |
|  * Evaluator: Exact Rational Solver, Discrete Arithmetic Normalizer                                     |
|                                                                                                         |
|  STRATUM 1: LEXICAL STRING REWRITING OVER MONOID                                                        |
|  * Objects: Words in Sigma_36*, Raw Boundary Delimited Streams                                          |
|  * Reductions: Semi-Thue string rewriting rules: w_1 => w_2 (Production 22 in pfp.ebnf)                 |
|  * Evaluator: Evaluator::SubstrateParser, Evaluator::BinaryParser                                       |
|                                                                                                         |
+---------------------------------------------------------------------------------------------------------+
```

---

##### Diagram 3.4: Simplicial Cycle Repair Rewriting Diagram

This diagram details homological cycle repair (Stratum 4). A closed 1-cycle $z = \langle ab \rangle + \langle bc \rangle + \langle ca \rangle$ has vanishing boundary ($\partial_1 z = 0$), but encloses a topological void ($[z] \neq 0 \in H_1$). The repair strategy injects a 2-cell face $c = \langle abc \rangle$ whose boundary $\partial_2 c = z$ reduces the obstruction to zero in the quotient homology group.

```text
           Hollow 1-Cycle z                                Repaired Complex K_ext
       (Unresolved Obstruction)                             (Injected 2-Cell c)

                  b                                                  b
                 / \                                                / \
                /   \                                              / c \
               /     \                                            / (face)
          <ab>/       \<bc>                                  <ab>/       \<bc>
             /         \                                        /         \
            /     z     \                                      /     0     \
           /   (void)    \                                    /  (filled)   \
          a -------------- c                                 a -------------- c
                <ca>                                               <ca>

          Boundary: d_1(z) = 0                               Boundary: d_1(z) = 0
          Homology: [z] != 0 in H_1                          Injected: d_2(c) = z
          Status: ACTIVE OBSTRUCTION                         Rewrite:  z - d_2(c) -> 0
                                                             Status: QUOTIENT EXACT (BQNF)
```

---

#### 4. Comprehensive Strategy Inventory (R1 through R12)

The strategies below are design specifications with proposed trigger conditions, redex patterns and checks. This document does not provide an executable parser, complete rewrite system, or proof of termination and confluence. A pattern containing metavariables is not itself a literal word over $\Gamma_{38}$.

```text
+-------------------------------------------------------------------------------------------------------+
|                                    STRATEGY DISPATCH MATRIX                                           |
+----+----------------------------+-----------------------+---------------------+-----------------------+
| ID | Name                       | Target Stratum        | Input Pattern       | Output Normal Form    |
+----+----------------------------+-----------------------+---------------------+-----------------------+
| R1 | Carrier Declaration        | Stratum 5 (Protocol)  | Raw task            | Declared 5-tuple pkg  |
| R2 | Prose Enclosure Quarantine | Stratum 3 (Packet)    | Mixed text/codebook | Pure boundary AST     |
| R3 | Epistemic Abstention       | Stratum 5 (Protocol)  | Undecidable query   | Quiescent / Refusal   |
| R4 | Collision Audit            | Stratum 3 (Packet)    | Homonymous tokens   | Disambiguated lifts   |
| R5 | Local/Global Split         | Stratum 4 (Homology)  | Local valid step    | Globally bound step   |
| R6 | Cross-Dialect Transpiler   | Stratum 1-3 (Syntax)  | Tier H / Tier D     | Strict Tier S         |
| R7 | Directive Role Wrapping    | Stratum 5 (Protocol)  | Bare claim          | Typed role wrapper    |
| R8 | Typed Refusal Routing      | Stratum 5 (Protocol)  | Failure condition   | Refusal error packet  |
| R9 | Simplicial Boundary Red.   | Stratum 4 (Homology)  | Boundary operator   | Chain difference      |
| R10| Positional Arithmetic Red. | Stratum 2 (Arithmetic)| Arithmetic term     | Reduced numeral/frac  |
| R11| Critical Peak Join         | Stratum 3 (Polygraph) | Divergent peak      | Unique join term      |
| R12| Terminal Receipt Sealing   | Stratum 5 (Protocol)  | Irreducible NF      | Certified receipt     |
+----+----------------------------+-----------------------+---------------------+-----------------------+
```

---

##### Strategy R1: Carrier Declaration Injection
- **Target Stratum:** Stratum 5 (Protocol Coordination).
- **Trigger Precondition:** An incoming task proposal omits explicit carrier declarations (alphabet, valid terms, rewrite rules, obstruction detector, terminal predicate).
- **Redex Pattern:** Unfenced task expression $T \in \mathcal{P}_{38}$.
- **Rewrite Rule:**
  $$T \quad \xrightarrow{\text{R1}} \quad \langle \langle\text{carrier}\rangle \langle\Sigma\rangle \langle\text{terms}\rangle \langle\mathcal{T}\rangle \langle\text{rules}\rangle \langle\mathcal{R}\rangle \langle\text{obst}\rangle \langle\Omega\rangle \langle\text{term}\rangle \langle\Phi\rangle \langle\text{task}\rangle T \rangle$$
- **Operational Invariant:** Fails closed if any of the five fundamental parameters ($\Sigma, \mathcal{T}, \mathcal{R}, \Omega, \Phi$) is undefined.
- **Example in Strict Wire:**
  $$\texttt{<<task><integrate>>} \quad \xrightarrow{\text{R1}} \quad \texttt{<<decl><<alph><gamma38>><<dom><rat>><<rule><poly>><<obst><divzero>><<goal><exact>>>><<task><integrate>>>}$$

---

##### Strategy R2: Prose Enclosure Quarantine
- **Target Stratum:** Stratum 3 (Structural Boundary Packets).
- **Trigger Precondition:** Input contains natural language prose, comments, or external conversational layout tokens.
- **Redex Pattern:** Text with unbracketed characters or mixed whitespace: $w_1 \, \text{prose} \, w_2$.
- **Rewrite Rule:** Natural language substrings are extracted and isolated into external codebook slots $s_0, s_1, \dots$, while the active expression is rewritten into a pure structural envelope in $\mathcal{P}_{38}$:
  $$P \quad \xrightarrow{\text{R2}} \quad \langle \langle p \rangle \langle v1 \rangle \langle\langle q \rangle \langle s_0 \rangle\rangle \langle\langle c \rangle \langle s_1 \rangle\rangle \rangle$$
- **Operational Invariant:** No characters outside $\Gamma_{38}$ may persist in the rewritten wire packet. The codebook mapping is retained separately in the custody receipt.

---

##### Strategy R3: Epistemic Abstention & Quiescent Normalization
- **Target Stratum:** Stratum 5 (Protocol Coordination).
- **Trigger Precondition:** A query demands semantic truth, physical reality, or interpretation of an uninterpreted token without an admitted valuation map.
- **Redex Pattern:** $\langle \langle\text{ask}\rangle \langle\text{meaning}\rangle \langle x \rangle \rangle$.
- **Rewrite Rule:**
  $$\langle \langle\text{ask}\rangle \langle\text{meaning}\rangle \langle x \rangle \rangle \quad \xrightarrow{\text{R3}} \quad \langle \langle\text{ans}\rangle \langle x \rangle \langle\rangle \rangle \quad \text{or} \quad \langle \langle\text{refusal}\rangle \langle\text{errnointerpretation}\rangle \rangle$$
- **Operational Invariant:** Refuses to synthesize speculative semantic claims. Emits a quiescent boundary token $\langle\rangle$ or an explicit typed refusal.

---

##### Strategy R4: Collision Audit & Disambiguation Lift
- **Target Stratum:** Stratum 3 (Structural Boundary Packets).
- **Trigger Precondition:** Two distinct source concepts $c_1 \neq c_2$ project to an identical token representation under the selected grammar (e.g., tokenizing `<a>` and `<b>` identically under an unindexed quotient).
- **Redex Pattern:** Occurrence of token $w$ where $|\operatorname{Fiber}(w)| > 1$.
- **Rewrite Rule:**
  $$w \quad \xrightarrow{\text{R4}} \quad \langle\langle\text{lift}\rangle \langle w \rangle \langle\text{tag}_1\rangle\rangle \quad \text{or} \quad \langle\langle\text{refusal}\rangle \langle\text{errtokenconflict}\rangle\rangle$$
- **Operational Invariant:** Silent tie-breaking is strictly prohibited. If distinct items collide under the declared observation map, the system must either inject an explicit distinguishing index or emit a typed refusal.

---

##### Strategy R5: Local/Global Derivation Split
- **Target Stratum:** Stratum 4 (Simplicial & Homological Complexes).
- **Trigger Precondition:** A derivation step is verified locally (e.g., a locally valid inequality or boundary transition) but has not been checked against the global objective function.
- **Redex Pattern:** $\langle \langle\text{step}\rangle \langle\text{local}\rangle \langle x \rangle \rangle$.
- **Rewrite Rule:**
  $$\langle \langle\text{step}\rangle \langle\text{local}\rangle \langle x \rangle \rangle \quad \xrightarrow{\text{R5}} \quad \langle \langle\text{audit}\rangle \langle\langle\text{use}\rangle \langle x \rangle\rangle \langle\langle\text{derive}\rangle \langle y \rangle\rangle \langle\langle\text{matchgoal}\rangle \langle\text{pending}\rangle\rangle \rangle$$
- **Operational Invariant:** Prevents emitting `qed` or a global terminal certificate until both the local transition validity and global objective alignment pass independent verification.

---

##### Strategy R6: Cross-Dialect Transpiler (Tier H/D $\to$ Strict Tier S)
- **Target Stratum:** Strata 1–3 (Lexical to Structural Boundary Packets).
- **Trigger Precondition:** Input is formulated in human-readable head-word notation (Tier H) or space-delimited directives (Tier D).
- **Redex Pattern:** Extended symbols such as `,`, `=`, `+`, spaces, or uppercase identifiers inside brackets.
- **Rewrite Rule:**
  $$\begin{aligned}
  \text{Tier H: } \quad &\texttt{op<arg1, arg2>} \quad \xrightarrow{\text{R6}} \quad \texttt{<<op><arg1><arg2>>} \\
  \text{Tier D: } \quad &\texttt{<assume p1 <x>>} \quad \xrightarrow{\text{R6}} \quad \texttt{<<assume><p1><x>>>}
  \end{aligned}$$
- **Operational Invariant:** Transpilation must be deterministic and verifiable by round-trip restriction: $r(\ell(t)) = t$.

---

##### Strategy R7: Directive Role Typing
- **Target Stratum:** Stratum 5 (Protocol Coordination).
- **Trigger Precondition:** Raw assertions exist in an inscription without an explicit epistemic role.
- **Redex Pattern:** Bare propositional expression $\langle \phi \rangle$.
- **Rewrite Rule:** Wraps the expression in an explicit role packet selected from $\{\text{assume}, \text{derive}, \text{check}, \text{assert}\}$:
  $$\langle \phi \rangle \quad \xrightarrow{\text{R7}} \quad \langle \langle\text{role}\rangle \langle \phi \rangle \rangle$$
- **Operational Invariant:** Every proposition submitted to the evaluator must declare its provenance role.

---

##### Strategy R8: Typed Refusal Terminal Routing
- **Target Stratum:** Stratum 5 (Protocol Coordination).
- **Trigger Precondition:** A syntax error, resource limit exhaustion, undeclared carrier, or unjoinable critical peak is detected.
- **Redex Pattern:** Any active expression encountering a failed contract predicate.
- **Rewrite Rule:** Aborts evaluation immediately and emits an immutable, typed refusal packet:
  $$E \quad \xrightarrow{\text{R8}} \quad \langle \langle\text{refusal}\rangle \langle\text{code}\rangle \langle\text{context}\rangle \rangle$$
- **Operational Invariant:** Fails closed. Does not attempt heuristic error recovery or emit hallucinated fallbacks.

---

##### Strategy R9: Simplicial Boundary Reduction ($\partial$-Elimination)
- **Target Stratum:** Stratum 4 (Simplicial & Homological Complexes).
- **Trigger Precondition:** An expression contains explicit simplicial boundary operators applied to simplex tuples.
- **Redex Pattern:** $\langle \langle\text{boundary}\rangle \langle k \rangle \langle v_0 v_1 \dots v_k \rangle \rangle$.
- **Rewrite Rule:** For dimension $k\ge1$, evaluates the alternating sign sum of face deletions; the unaugmented convention is $\partial_0[v]=0$:
  $$\partial_k(\langle v_0 \dots v_k \rangle) \quad \xrightarrow{\text{R9}} \quad \sum_{i=0}^k (-1)^i \langle v_0 \dots \hat{v}_i \dots v_k \rangle$$
- **Operational Invariant:** Satisfies boundary nilpotence: $\partial_{k-1}(\partial_k(\sigma)) \to^* 0$.

---

##### Strategy R10: Positional Arithmetic Normalization
- **Target Stratum:** Stratum 2 (Positional Arithmetic).
- **Trigger Precondition:** Composite packets contain arithmetic operations over decimal digit sequences.
- **Redex Pattern:** $\langle \langle\text{add}\rangle \langle d_1 \dots d_n \rangle \langle e_1 \dots e_m \rangle \rangle$ or rational multiplications.
- **Rewrite Rule:** Replaces operator redexes with their canonical base-10 digit sequences:
  $$\langle \langle\text{add}\rangle \langle 3 \rangle \langle 4 \rangle \rangle \quad \xrightarrow{\text{R10}} \quad \langle 7 \rangle$$
- **Operational Invariant:** Exact evaluation; no floating-point truncation. Overflow beyond declared word limits triggers `ERR_ARITHMETIC_OVERFLOW` via R8.

---

##### Strategy R11: Critical Peak Join (Confluence Chase)
- **Target Stratum:** Stratum 3 (Polygraph Term Rewriting).
- **Trigger Precondition:** A critical peak divergence $t_1 \leftarrow s \to t_2$ is detected during AST term reduction.
- **Redex Pattern:** $\langle \langle\text{peak}\rangle \langle s \rangle \langle t_1 \rangle \langle t_2 \rangle \rangle$.
- **Rewrite Rule:** Executes parallel reduction chains until a common normal join term $j$ is reached:
  $$\langle \langle\text{peak}\rangle \langle s \rangle \langle t_1 \rangle \langle t_2 \rangle \rangle \quad \xrightarrow{\text{R11}} \quad \langle \langle\text{joined}\rangle \langle j \rangle \rangle$$
- **Operational Invariant:** If branches terminate in distinct normal forms ($u_1 \neq u_2$), confluence fails, emitting `ERR_CONFLUENCE_FAILED` via R8.

---

##### Strategy R12: Terminal Receipt Sealing
- **Target Stratum:** Stratum 5 (Protocol Coordination).
- **Trigger Precondition:** All rewrite rules have terminated, no active redexes remain, and all verification predicates are satisfied.
- **Redex Pattern:** Irreducible normal form $W\!\downarrow \in \mathrm{NF}(\mathcal{R})$.
- **Rewrite Rule:** Packages the normal form into a sealed certificate with hash digest and step count:
  $$W\!\downarrow \quad \xrightarrow{\text{R12}} \quad \langle \langle\text{cert}\rangle \langle W\!\downarrow \rangle \langle\text{steps } k\rangle \langle\text{hash } h\rangle \rangle$$
- **Operational Invariant:** The receipt always carries `AuthorityEffect: None`. Independent replay checks its stated result; a signature identifies its signer. Execution authorization remains a separate policy decision.

---

#### 5. Concrete Worked Rewriting Traces in Pure $\Gamma_{38}$

To demonstrate the expressive power of $\Gamma_{38}$, the following three complete derivations are written strictly over $\{a..z, 0..9, <, >\}$ without whitespace or external punctuation.

##### Trace 1: Pure Positional Arithmetic & Rational Simplification

**Initial Wire Expression:** Evaluate $(3/4) \times (8/9) + (1/3)$ in exact rational form.

```text
<<add><<mul><<rat><pos><3><4>><<rat><pos><8><9>>><<rat><pos><1><3>>>
```

**Step-by-Step Reduction Sequence:**

1. **Focus Redex at Address `1` (`mul`):**
   ```text
   <<mul><<rat><pos><3><4>><<rat><pos><8><9>>>
   ```
   Apply Rule $\text{R10}_{\text{rat\_mul}}$:
   ```text
   <<rat><pos><<mul><3><8>><<mul><4><9>>>
   ```
2. **Execute Integer Multiplications:**
   $\langle\langle\text{mul}\rangle\langle 3 \rangle\langle 8 \rangle\rangle \to \langle 24 \rangle$ and $\langle\langle\text{mul}\rangle\langle 4 \rangle\langle 9 \rangle\rangle \to \langle 36 \rangle$:
   ```text
   <<rat><pos><24><36>>
   ```
3. **GCD Normalization on Fraction:**
   $\operatorname{gcd}(24, 36) = 12 \implies 24/12 = 2, \, 36/12 = 3$:
   ```text
   <<rat><pos><2><3>>
   ```
4. **Substitute back into Root Term:**
   ```text
   <<add><<rat><pos><2><3>><<rat><pos><1><3>>>
   ```
5. **Focus Redex at Root (`add` with common denominator `3`):**
   Apply Rule $\text{R10}_{\text{rat\_add\_comm}}$:
   ```text
   <<rat><pos><3><3>>
   ```
6. **Final Simplification:**
   $3/3 = 1/1$:
   ```text
   <<rat><pos><1><1>>
   ```
**Terminal Normal Form:** `<<rat><pos><1><1>>` (Representing $+1/1 = 1$).

---

##### Trace 2: Simplicial Graph Walk & Cycle Repair Trace

**Problem Formulation:** A 1-cycle $z = \langle ab \rangle + \langle bc \rangle + \langle ca \rangle$ on vertices $a, b, c$ is tested for closed obstruction.

```text
<<cycle><<e><a><b>><<e><b><c>><<e><c><a>>>
```

**Step-by-Step Reduction Sequence:**

1. **Evaluate 1-Boundary $\partial_1(z)$ via Strategy R9:**
   ```text
   d1(<<e><a><b>>) = <<neg><a>><<pos><b>>>
   d1(<<e><b><c>>) = <<neg><b>><<pos><c>>>
   d1(<<e><c><a>>) = <<neg><c>><<pos><a>>>
   ```
2. **Summing Chains under Abel Reduction:**
   $$(\langle b \rangle - \langle a \rangle) + (\langle c \rangle - \langle b \rangle) + (\langle a \rangle - \langle c \rangle) \quad \to^* \quad \langle\rangle \quad (\text{zero chain})$$
   Result: $\partial_1(z) = \langle\rangle$ (The chain is a closed cycle).
3. **Obstruction Audit ($H_1$ Inhabitation Check):**
   The carrier contains vertices $\{a, b, c\}$ and edges $\{ab, bc, ca\}$, but no 2-cell face.
   Therefore, $z \notin \operatorname{im}(\partial_2)$, which means $[z] \neq 0 \in H_1$.
   The evaluator detects an **active obstruction**.
4. **Apply Strategy R1 (Homological Repair Injection under BQNF):**
   Inject 2-simplex face $f = \langle 2 \ a \ b \ c \rangle$:
   ```text
   <<inject><face><<2><a><b><c>>>>
   ```
5. **Evaluate 2-Boundary $\partial_2(f)$:**
   $$\partial_2(\langle 2 \ a \ b \ c \rangle) \quad \xrightarrow{\text{R9}} \quad \langle\langle e \rangle\langle b \rangle\langle c \rangle\rangle - \langle\langle e \rangle\langle a \rangle\langle c \rangle\rangle + \langle\langle e \rangle\langle a \rangle\langle b \rangle\rangle$$
   Accounting for orientation reversal $\langle ac \rangle = -\langle ca \rangle$, this matches $z$ exactly.
6. **Execute Quotient Reduction:**
   $$z - \partial_2(f) \quad \to^* \quad \langle\rangle$$
**Terminal Normal Form:** `<<repaired><<face><<2><a><b><c>>><<h1class><0>>>>` (Obstruction discharged).

---

##### Trace 3: Natural Language Prompt to Strict Wire Transformation

**Source Prompt $P$:** `"Compute the shortest path from vertex a to vertex c in directed graph with edges a->b and b->c."`

1. **Role Segmentation (Strategy R2):**
   - Codebook slot `s0`: `"Compute the shortest path from vertex a to vertex c"` (Role: `task`)
   - Codebook slot `s1`: `"directed graph with edges a->b and b->c"` (Role: `context`)
   - Codebook slot `s2`: `"shortest path metric"` (Role: `unresolved`)
2. **Emit Boundary Proposal $W$ (Tier S):**
   ```text
   <<p><v1><<q><s0>><<d><s1>><<u><s2>>>>
   ```
3. **Carrier & Term Extraction (Strategy R1 / R6):**
   Internalizing graph entities into strict wire syntax:
   ```text
   <<graph><<v><a>><<v><b>><<v><c>><<e><a><b>><<e><b><c>>><<query><path><a><c>>>
   ```
4. **Path Composition Rewrite (Transitivity Chase):**
   Rule: $\langle\langle e \rangle\langle x \rangle\langle y \rangle\rangle \langle\langle e \rangle\langle y \rangle\langle z \rangle\rangle \to \langle\langle\text{path}\rangle\langle x \rangle\langle y \rangle\langle z \rangle\rangle$:
   ```text
   <<path><a><b><c>>
   ```
5. **Length Evaluation (Strategy R10):**
   Length $= 1 + 1 = 2$:
   ```text
   <<result><<path><a><b><c>><<len><2>>>>
   ```
6. **Receipt Sealing (Strategy R12):**
   ```text
   <<cert><<result><<path><a><b><c>><<len><2>>>><<status><verified>>>>
   ```

---

#### 6. Anti-Patterns and Refusal Catalog

The following anti-patterns violate rewriting invariants and are refused fail-closed by the evaluator:

| Anti-Pattern ID | Name | Violation Description | Evaluator Error Code |
|---|---|---|---|
| **AP-01** | Whitespace Leakage | Inscribing spaces, tabs, or newlines within a Tier S packet envelope. | `ERR_LEXICAL_WHITESPACE` |
| **AP-02** | Unbalanced Boundary | Failing to pair every `<` with a corresponding `>`. | `ERR_BRACKET_IMBALANCE` |
| **AP-03** | Smuggled Auxiliary Punctuation | Using `,`, `;`, `:`, `+`, or `=` in a packet without an explicit Tier H declaration. | `ERR_AUXILIARY_PUNCTUATION` |
| **AP-04** | Ambiguous Redex Location | Applying a substitution without declaring an explicit AST address path. | `ERR_AMBIGUOUS_REDEX_ADDRESS` |
| **AP-05** | Divergent Peak Abandonment | Leaving a critical peak unjoined while asserting normal form confluence. | `ERR_CONFLUENCE_FAILED` |
| **AP-06** | Unwitnessed Diagonal Loop | Adding an edge $\langle aa \rangle$ under an irreflexive Rent Rule policy. | `ERR_DIAGONAL_VIOLATION` |
| **AP-07** | Local-Only QED Claim | Declaring global optimality or `qed` when only local validity was checked. | `ERR_UNAUTHORIZED_QED` |
| **AP-08** | Silent Entity Collapsing | Mapping distinct entities $c_1 \neq c_2$ to identical tokens without a disambiguating lift. | `ERR_UNRESOLVED_COLLISION` |

---

#### 7. Claim Hygiene Quadrant

In accordance with the workspace Claim Hygiene Rule, the claims supported by this document are explicitly bounded:

1. **What this document supports:**
   - Demonstrates that the 38-character alphabet $\Gamma_{38} = \{a..z\} \cup \{0..9\} \cup \{<, >\}$ is sufficient to express abstract syntax trees, positional arithmetic, exact rationals, abstract simplicial complexes, polygraph rewrite rules, and proposal-host verification packets without ambient formatting or whitespace.
   - Formulates twelve explicit rewrite strategies (R1 through R12) with checkable preconditions, redex patterns, and fail-closed predicates.
   - Formulates local confluence joinability and critical peak verification matching the `Evaluator::PolygraphRewriter` specification in MSS-11.
   - Illustrates exact step-by-step reduction traces in pure $\Gamma_{38}$ syntax for arithmetic, simplicial cycle repair, and prompt wire transformation.

2. **What this document does not support:**
   - Does not claim that every rewrite system formulated over $\Gamma_{38}$ is terminating or decidable; arbitrary term rewriting systems remain undecidable in general.
   - Does not establish empirical performance superiority of wire packets over natural language prompts in large language models without independent benchmark receipts.
   - Does not claim that local critical peak joinability implies global confluence in the absence of verified termination bounds (Newman's Lemma requires termination).
   - Does not mint authority or self-certify correctness (`AuthorityEffect: None`).

3. **The narrowest defensible claim:**
   - $\Gamma_{38}$ provides a closed, machine-checkable syntactic wire substrate capable of encoding recursive tree terms, positional numerals, and simplicial rewrite chains, over which rewrite strategies R1 through R12 define checkable operational transformations.

4. **Next test needed:**
   - Implement an automated conformance harness in Python and Rust that parses strict Tier S packets from `mssn_conformance_cases.json`, executes rewrite strategies R9, R10, and R11 on test terms, and validates that all critical peaks join deterministically to unique normal forms.

---

#### 8. Pilot Grounding & Empirical Ingress Dialect Crosswalk (Pilot 0000000)

The strategies defined in this specification directly instantiate the ingress dialects for [`omega_engine_pfp/tests/pilot_0000000`](../../../experiments/pfp/workflows/wf06_dialect_sweep/pilots/pilot_0000000). The table below formalizes the mapping from the pilot rewrite cases to the governing MSS-N wire strategies:

| Rewrite ID | Dialect Tier / Name | Governing Strategy | Ingress Formulation Example | Empirical Finding |
|---|---|---|---|---|
| `rewrite_01` | **Tier H** (Head-Word) | Strategy R6 (Cross-Dialect Transpiler) | `solve<eq1<add<x, mul<2, y>>, 5>, eq2<sub<mul<3, x>, y>, 1>, return<record<pair<answer, add<x, y>>>>>` | 100% acceptance under $P^*$ with verified intermediate bindings $(x=1, y=2)$. |
| `rewrite_02` | **Tier D** (PFP Directive) | Strategy R7 (Directive Role Typing) | `<assume eq1 <eq <add x <mul 2 y>> 5>> <assume eq2 <eq <sub <mul 3 x> y> 1>> <goal <eval <add x y>>> <return answer <add x y>>` | 100% acceptance under $P^*$ with verified intermediate bindings $(x=1, y=2)$. |
| `rewrite_03` | **Tier S** (Quarantine Codebook) | Strategy R2 (Prose Enclosure Quarantine) | `<<p><v1><<q><s0>><<c><s1>>>>` | Fails closed to `WRONG_ANSWER` (`ans=9`) in absence of sidecar key; triggers `antiskill_corpus_invention`. |
| `rewrite_04` | **Tier S** (Strict Boundary AST) | Strategy R6 (Strict Boundary Wire) | `<<solve><<eqs><<eq><<add><x><<mul><2><y>>><5>><<eq><<sub<<mul><3><x>><y>><1>>><<return><<answer><<add><x><y>>>>>>` | 100% acceptance under $P^*$ with verified intermediate bindings $(x=1, y=2)$. |
| `rewrite_05` | **Tier S** (Carrier Declared) | Strategy R1 & R7 (Carrier Declaration & Role Typing) | `<<decl><<alph><gamma38>><<terms><ratsys>><<rules><exactrational>><<obst><singularsystem>><<term><exactsolution>>>><<task><...>>` | 100% acceptance under $P^*$ with verified intermediate bindings $(x=1, y=2)$. |
| `rewrite_06` | **Tier S** (Matrix/Vector System) | Strategy R10 (Positional Arithmetic Normalization) | `<<sys><<mat><<row><1><2>><<row><3><<neg><1>>>>><<vec><5><1>><<target><<vec><1><1>>>>` | Fails closed to `WRONG_ANSWER` (`ans=1`); requires explicit matrix-vector multiplier license. |
| `rewrite_10` | **Tier S Multi-Cosmos Conduit** | Multi-Cosmos Epistemic Passage | `<<passage><<pregen><{<>,<a>}>><<gen><regime<...>>><<sn><r_1<x->y>>><<mssn><<solve>...>>>` | Fails closed to `WRONG_ANSWER` (`ans=1`); suppresses hallucination through strict layer containment. |

## Source 6: rewriting_strategies_pfp_wire.md

### Formal Rewriting Architecture, Polygraph Diagrams, and Strategy Definitions over the PFP Wire Substrate

**AuthorityEffect:** None.  
**Framework:** Proposal Fidelity Protocol (PFP), Genesis & S(n) Epistemic Architecture, and Minimal Symbol System (MSS-N).  
**Substrate Alphabet:** $\Gamma_{38} = \{a..z\} \cup \{0..9\} \cup \{<, >\}$ and $S(n)$ Enclosures $\{u_k, r_k, \to, [, ]\}$.  
**Normative Status:** Active Architectural Specification and Master PFP Rewriting Engine Reference.  
**Consolidation Notice:** Supersedes and fully replaces legacy files (`adr_reuse_decision.md`, `prompt_rewriting_readme.md`, `review.md`, `rewrite_models.json`, `verification.json`).  
**Companion Documents:**
- [`PKT-00: Packet Wire Grammar`](../packetization/00_packet_wire_grammar_and_ground.md)
- [`S(n) Rewriting Strategies`](../../002_s_n/rewriting/rewriting_strategies_sn_wire.md)
- [`MSS-N Rewriting Strategies`](../../003_minimal_symbol_system_n_mssn/rewriting/rewriting_strategies_mssn_wire.md)
- [`PFP Prompt Hierarchy Domain Models`](file:///c:/Users/a343o/source/repos/the_symbol_game/omega_engine_operads/domain/prompt_hierarchy/models.py): Canonical addressable URI taxonomy (`PromptUri`), `PromptTreeNode`, procedural `AntiOpBinding`, empirical `AntibodyBinding`, and typed `PromptGateReceipt`.
- [`PFP Prompt Hierarchy Application Gate`](file:///c:/Users/a343o/source/repos/the_symbol_game/omega_engine_operads/application/prompt_gates.py): Two-Signal Danger Gate evaluation (`evaluate_prompt_gates`) enforcing fail-closed gate disposition.
- [`PFP Root Seed Prompt Family Template`](file:///c:/Users/a343o/source/repos/the_symbol_game/omega_engine_pfp/infrastructure/yaml/prompts/p_star_family_template.yaml): Canonical YAML prompt packet definition (`PromptPacketV0_1`).
- [`LinkedIn Article 005: What the Hell Is a Prompt`](file:///c:/Users/a343o/source/repos/the_symbol_game/omega_engine_atlas/coda_atlas/F004_papers/014_linkedin_articles/linkedin_article_005_what_the_hell_is_a_prompt_v001.md): Pedagogical foundation linking the 5-Stratum ladder and BQNF normal forms to polygraph rewriting over $\Gamma_{38}$.

---

#### 1. The Expressive Universe of the PFP Wire Substrate ($\Gamma_{38}$)

The Proposal Fidelity Protocol (PFP) rewriting engine operates on the strict 38-glyph terminal alphabet:

$$\Gamma_{38} = \Sigma_{\text{latin}} \cup \Sigma_{\text{digit}} \cup \Sigma_{\text{boundary}}$$

where:
- $\Sigma_{\text{latin}} = \{a..z\}$ ($|\Sigma_{\text{latin}}| = 26$)
- $\Sigma_{\text{digit}} = \{0..9\}$ ($|\Sigma_{\text{digit}}| = 10$)
- $\Sigma_{\text{boundary}} = \{<, >\}$ ($|\Sigma_{\text{boundary}}| = 2$)

##### 1.1 Structural Stratification: Wire Substrate vs. PFP Constructor Profile

PFP separates raw recursive wire syntax from typed constructor profiles:

$$\mathrm{RawNode} ::= \mathsf{Void} \mid \mathsf{Atom}(w) \mid \mathsf{App}(c_1, c_2, \dots, c_m)$$

```
┌──────────────────────────────────────────────────────────────────────────────────────────────────┐
│                                 PFP WIRE SYNTAX STRATIFICATION                                   │
└──────────────────────────────────────────────────────────────────────────────────────────────────┘

 [Tier S: Strict Wire]  ──►  [Tier H: Head-Word]  ──►  [Tier D: PFP Directive]
  <<op><1><<arg><a>>>>       lp<var<x>, dom<0,10>>         <assume p1 <ab>>
  (Zero-Whitespace)          (Human Trace Inspection)     (Host Session Directive)
```

1. **Tier S (Strict Boundary Wire)**: $\Gamma_{38}$ strictly (no spaces or commas). Machine-verified wire substrate for canonical receipts.
2. **Tier H (Head-Word Presentation)**: Human-legible trace inspection for debugging and pedagogical walkthroughs.
3. **Tier D (PFP Directive Protocol)**: Space-delimited session directives (`<assume p1 <ab>>`, `<refusal ERR_EMPTY>`).

---

#### 2. PFP Prompt Expansion & Sub-Prompt Tree Rewriting ($P \to P^\star \to \{ P^\star_{\text{sub } ij} \}$)

PFP rewriting governs the transformation of raw prompt packets $P$ into structured prompt trees $P^\star$, unified under the canonical addressable URI scheme ([`PromptUri`](file:///c:/Users/a343o/source/repos/the_symbol_game/omega_engine_operads/domain/prompt_hierarchy/models.py)):

$$\mathsf{URI} ::= \mathtt{prompt://}\langle\text{domain}\rangle/\langle\text{subdomain}\rangle/\langle\text{task}\rangle/\langle\text{stage}\rangle/\langle\text{prompt\_id}\rangle[/\langle\text{subprompt\_id}\rangle]$$

```text
┌──────────────────────────────────────────────────────────────────────────────────────────────────┐
│                             PFP PROMPT REWRITING & DECOMPOSITION GRAPH                           │
└──────────────────────────────────────────────────────────────────────────────────────────────────┘

   Raw Packet P (Raw Text / ASCII)
         │
         ▼
   Template Mapping: P ──► P* = InjectTemplate(P, Template, GenID)
         │  (Instantiates root PromptTreeNode with AuthorityEffect: None)
         │
         ├──► Sub-Prompt Tree Expansion: P* ──► { P*_{sub ij} }
         │    Each child node bound to PromptUri:
         │    prompt://<domain>/<subdomain>/<task>/<stage>/<prompt_id>/<sub_id>
         │    Attached negative guards: AntiOpBinding & AntibodyBinding
         │
         ▼
   Stage Sequence Traversal: (P*, S_k, M) ──► Candidate Move
         │
         ▼
   Two-Signal Danger Gate Evaluation:
         ├─ Signal 1: Epitope Pattern Match (Anti-Ops & Admitted Antibodies)
         └─ Signal 2: Host Danger Verification (Coboundary Defect ∂_k ≠ 0)
         │
         ▼
   Retraction Down-Map Reduction: r_k(u_k(P*)) ──► PromptGateReceipt
         ├─ status: PASS (Clearance verified in host code)
         └─ status: REFUSED (NON_DESCENT if ∂_k ≠ 0 or signals fire)
```

##### 2.1 Formal Transformation Rules

1. **Template Expansion $P \to P^\star$**:
   $$P^\star = \text{InjectTemplate}(P, \text{PromptTemplate}, \text{GenerationID})$$
   Yields root node with content-addressed lineage (`generation_id: 0`, `PromptPacketV0_1`), declaring invariant `AuthorityEffect: None`.

2. **Sub-Prompt Extraction $P^\star \to \{ P^\star_{\text{sub } ij} \}$**:
   $$\text{cardinality}(P^\star) = 1 + \sum_{c \in \text{children}(P^\star)} \text{cardinality}(c)$$
   Each child $P^\star_{\text{sub } ij}$ is instantiated as a typed `PromptTreeNode` indexed by its canonical `PromptUri`. It inherits parent generation ID $\text{g0}$ and binds:
   - Procedural Anti-Ops (`AntiOpBinding`): inspecting target slots for syntax violations, unlicensed imports, or missing intermediate variable bindings.
   - Empirical Antibodies (`AntibodyBinding`): guarding against known historical failure shapes (`minimum_status: admitted`).

3. **Stage Traversal & Two-Signal Gate Evaluation**:
   Dispatches prompt tree $P^\star$ through stages $S_1 \dots S_8$ under mode $M$. Candidate outputs are evaluated by `evaluate_prompt_gates` prior to terminal admittance:
   - **Signal 1 (Epitope Match):** Triggers if candidate syntax matches an armed negative pattern.
   - **Signal 2 (Host Danger Trigger):** Confirmed by host testing, linter, or compiler. Unadmitted candidate antibodies remain inert.
   - Emits an immutable `PromptGateReceipt` recording evaluated/fired anti-ops, evaluated/fired antibodies, and status (`PASS` or `REFUSED`).

4. **$S(n)$ Retraction Identity & Non-Descent Rule**:
   $$r_k(u_k(P^\star)) \rightsquigarrow P^\star \implies \text{Receipt}(\text{status: PASS})$$
   $$r_k(P^\star) \rightsquigarrow \text{NON\_DESCENT} \quad \text{if } \partial_k(P^\star) \neq 0 \implies \text{Receipt}(\text{status: REFUSED})$$

---

#### 3. Polygraph Rewriting Architecture & 3-Cell Confluence

The PFP rewrite system forms a 3-polygraph $(\mathcal{P}_0, \mathcal{P}_1, \mathcal{P}_2, \mathcal{P}_3)$:
- **0-cells ($\mathcal{P}_0$)**: Base glyph alphabet $\Gamma_{38}$.
- **1-cells ($\mathcal{P}_1$)**: Strict boundary packets and prompt tree nodes $P^\star$.
- **2-cells ($\mathcal{P}_2$)**: Elementary rewrite reductions $L \rightsquigarrow R$ (e.g., $r_k(u_k(x)) \rightsquigarrow x$).
- **3-cells ($\mathcal{P}_3$)**: Confluence syzygies resolving critical peaks $(L \rightsquigarrow_1 R_1, L \rightsquigarrow_2 R_2)$.

```
                            [ Critical Peak: L ]
                               /            \
                              /              \
                             ▼                ▼
                         [ R_1 ]            [ R_2 ]
                            \                /
                             \              /
                              ▼            ▼
                         [ Confluent Join: C ]
```

##### 3.1 Confluence & Termination Invariants

1. **Local Confluence (Newman's Lemma)**: Every critical peak $(L \rightsquigarrow R_1, L \rightsquigarrow R_2)$ resolves to a unique confluent join $C$.
2. **Strict Termination**: All rewrite reductions descend monotonically under weight function $W(p) = |p|_{\text{boundary}} + \sum \text{depth}(p_i)$, ensuring finite termination under the declared metric.

---

#### 4. Woland Retinue 13-Gate Verification Protocol

Every PFP rewrite sequence is audited by the 13 Woland Retinue character gates:

| Gate ID | Character | Verification Rule | Disposition |
|---|---|---|---|
| `01_hella_cold_syntax` | Hella | UTF-8 zero-BOM, lowercase filenames, syntax cleanliness | `REQUIRED` |
| `02_koroviev_nocebo_plunge` | Koroviev | Nocebo/placebo dialectic surprise auditor | `REQUIRED` |
| `03_begemot_gauge_break` | Begemot | Gauge break detector & discrete cochain boundary check | `REQUIRED` |
| `04_azazello_scope_assassin` | Azazello | Scope creep assassin & dead code hunter | `REQUIRED` |
| `05_abadonna_terminal_gaze` | Abadonna | Silent skip hunter & falsification verifier | `REQUIRED` |
| `06_margarita_primal_dual` | Margarita | Dual LP feasibility & Primal/Dual circulation auditor | `REQUIRED` |
| `07_the_master_manuscript_truth` | The Master | Canonical manuscript tie-out & Lean 4 proof checker | `REQUIRED` |
| `08_bezdomny_scar_chronicler` | Bezdomny | Historical evidence chronicler & audit log validator | `REQUIRED` |
| `09_bengalsky_anti_hype` | Bengalsky | Anti-hype claim hygiene linter (banning "proves", "flawless") | `REQUIRED` |
| `10_annushka_oil_spill` | Annushka | Memory leak, resource leak & exception spill detector | `REQUIRED` |
| `11_stravinsky_quarantine` | Stravinsky | Stravinsky quarantine isolation for legacy/experimental tests | `QUARANTINED` |
| `12_pilate_anti_cowardice` | Pilate | Anti-cowardice gate enforcing fail-closed assertions | `REQUIRED` |
| `13_woland_terminal_reality` | Woland | Terminal reality referee issuing final signed receipt | `REQUIRED` |

---

#### 5. Consolidated ADR & Legacy Module Mapping

This single canonical document consolidates and retires the following legacy specification files:

1. **`adr_reuse_decision.md`**: Consolidated into Section 1.1 (Tier S/H/D structural stratification and AST component reuse).
2. **`prompt_rewriting_readme.md`**: Consolidated into Section 2 (PFP prompt expansion $P \to P^\star \to \{P^\star_{\text{sub } ij}\}$ and sub-process trees).
3. **`review.md`**: Consolidated into Section 3 (Polygraph rewriting architecture, Newman's Lemma confluence, and 3-cell critical peaks).
4. **`rewrite_models.json` & `verification.json`**: Consolidated into Section 4 (Woland Retinue 13-gate verification matrix and signed receipt schemas).

---

#### 6. Claim Hygiene Summary

1. **What it supports:** Provides the master PFP rewriting specification, polygraph diagrams, $S(n)$ stage integration, and Woland Retinue 13-gate verification rules.
2. **What it does not support:** Does not self-certify compliance through markdown text alone; execution requires verified Python/Rust test suites in `omega_engine_operations.tests.cicd`.
3. **Narrowest defensible claim:** This document serves as the single canonical rewriting specification for the Proposal Fidelity Protocol.
4. **Next test needed:** Execute gate verifiers via `py -3.12 -m pytest omega_engine_operads/tests/unit/test_prompt_hierarchy.py` and `py -3.12 -m pytest omega_engine_operations/tests/cicd/test_cicd_suite.py`.

## Source 7: sn_guide.md

### S(n) Grammar and Mathematical Reading Guide

**AuthorityEffect:** None. Status: Active.\
**Genesis & WDP Alignment:** Standardizes wire tokens and mathematical invariants for the binary germ, the Witnessed Irreflexive Relation (WIR) endpoint support ($`\Delta_{\mathrm{support}} = 2`$), and later presentation constructions related to Genesis through the [source correspondence](../source_correspondence.md).

---

#### 1. The Binary Germ & $`\Delta_{\mathrm{support}} = 2`$

For an irreflexive relation $`R`$,

```math
R(a,b) \implies a \neq b
```

Otherwise $`R(a,b)`$ would become $`R(a,a)`$, contradicting irreflexivity. Consequently, every admitted primitive cut has **exactly two distinct endpoints**:

```math
\Delta_{\mathrm{support}}(a,b) := \lvert\{a,b\}\rvert = 2
```

This provides the mathematically defensible meaning for the constant $`\Delta_w = 2`$. It applies wherever an inhabited primitive cut exists (the ground and singleton stages contain no such cut).

##### Separation of Quantities

| Quantity | What Follows from an Inhabited Irreflexive Cut | Verification / Lean 4 Source |
| :--- | :--- | :--- |
| **Distinct endpoints of that cut** | **Exactly 2** ($`\Delta_{\mathrm{support}} = 2`$) | `PrimDiff.irrefl_witness_ne` |
| **Minimum carrier size supporting it** | **2** | `PrimDiff.no_witness_on_subsingleton` |
| **Witness occurrences or certificates** | **May be 1, 2, or more** | `PrimDiff.single_oriented_witness_consistent` (1 witness fwd, 0 rev) |
| **Newly supplied carrier elements** | **May be 0** (when both endpoints already exist) | Already admitted endpoints; no new datum is needed |
| **Operator count or description cost** | Depends on the declared accounting model ($`\mu_1, \mu_2`$) | `cost1_insufficient_general` |
| **Total carrier size** | Can grow arbitrarily while each primitive cut remains binary | Carrier growth across stages |

`PrimDiff.lean` makes this distinction concrete: `irrefl_witness_ne` establishes distinct endpoints ($`a \neq b`$), while `single_oriented_witness_consistent` constructs an explicit model with one witness occurrence from false to true and none in the reverse direction. Thus, **two endpoints** is established; "two witness occurrences everywhere" is contradicted by explicit models.

##### Universal Binary Germ ($`D_2`$)

Let $`D_2`$ have carrier $`\{0, 1\}`$ and the single directed edge $`0 \to 1`$. Given any admitted pair $`R(a,b)`$, there is exactly one point-preserving function

```math
f \colon D_2 \longrightarrow (A, R), \qquad f(0) = a, \quad f(1) = b
```

and it preserves the edge. Irreflexivity makes its two endpoint images distinct. At the level of relation-preserving functions, this constitutes the universal binary germ (`D2_initial_pointed`).

##### Tagging Collision Resolution

Suppose an observation $`q \colon A \to O`$ collapses an admitted distinction: $`q(a) = q(b)`$. Supply a binary tag $`t \colon A \to \{0, 1\}`$ with $`t(a) = 0`$ and $`t(b) = 1`$, and define

```math
q'(x) = \bigl(q(x),\, t(x)\bigr)
```

Then

```math
q'(a) \neq q'(b), \qquad \mathrm{pr}_O \circ q' = q
```

The lifted presentation resolves that collision while retaining the previous observation. Two tag values suffice for one conflicting pair; multiple conflicting pairs generalize to a graph-coloring problem whose primitive constraints remain binary.

---

#### 2. Inscription vs. Admission

- **Ground Inscription `<>`:** One opaque presentation lexeme, two ASCII bytes (`len = 2` bytes, 1 token), with **zero admitted carrier elements** ($`\lvert V_0 \rvert = 0`$, proved inertia under `CL-0-INERTIA` and `supply_no_op`).
- **Supplied Mark `<a>`:** Records a single mark. `<a>` alone does not force admission or $`\lvert V_1 \rvert = 1`$. Under quiescent equilibrium, admission requires an explicit consumer or retention receipt.
- **Pair syntax `<ab>`:** This grammar parses two glyphs. The source Genesis token `<ab>` is instead one opaque whole. Parsing this local pair does not admit either glyph or a relation.

---

#### 3. Section and Retraction Dynamics

For presentation stages $`P_n`$ and $`P_{n+1}`$, write $`\bot_{\mathrm{ND}}`$ for the refusal value that the wire profile spells `NON_DESCENT`.

- **Section Lift:** $`u_n \colon P_n \hookrightarrow P_{n+1}`$.
- **Typed Retraction Down-Map:** $`\widehat{r}_n \colon P_{n+1} \to P_n \sqcup \{\bot_{\mathrm{ND}}\}`$.
- **Exact Typed Retraction Law:**

  ```math
  \widehat{r}_n \circ u_n = \mathrm{inl}
  ```

  On the image $`\mathrm{im}(u_n)`$, $`\widehat{r}_n(u_n(x)) = \mathrm{inl}(x)`$, recovering the lower stage exactly.
- **Descent Refusal:** For novel terms $`y \notin \mathrm{im}(u_n)`$, $`\widehat{r}_n(y) = \mathrm{inr}(\bot_{\mathrm{ND}})`$, that is, the wire token `NON_DESCENT`. This defines exact recovery from the image, kept separate from a total forgetful projection or Postnikov down-map.

##### Homotopy Truncation ($`j`$) vs. Construction Stage ($`n`$)

Calling $`S(n)`$ a Postnikov tower adds mathematical requirements:

- $`n`$ = construction stage
- $`j`$ = homotopy truncation depth

For a fixed space $`X`$, its Postnikov stages $`P_j X = \tau_{\le j} X`$ preserve homotopy groups through degree $`j`$ and remove higher ones. Downward maps are total; upward sections are additional structure and need not exist. Successive truncations preserve $`\pi_0`$. Therefore, an empty-space stage followed by a point cannot be successive truncations of the same space $`X`$.

After supplying an explicit realization $`\rho(S(n))`$, $`P_j(\rho(S(n)))`$ is the candidate Postnikov tower at fixed $`n`$. Growth across construction stages $`n`$ remains a separate construction requiring its own preservation proofs.

---

#### 4. Wire Profiles & Conformance Testing

The flat `sn_presentation` profile in `pfp.ebnf` uses **50 distinct characters**: the 26 lowercase letters and 10 digits of $`\Sigma_{36}`$, the seven punctuation marks `<`, `>`, `[`, `]`, `,`, `-` and `_`, and the seven capitals `N`, `O`, `D`, `E`, `S`, `C`, `T` that occur only in the literal `NON_DESCENT`. The lift and retraction prefixes `u_` and `r_` use the ordinary letters `u` and `r` with an ordinary underscore.

1. **Version 1 Flat Profile (`sn-wire-v1`):**
   - Ground: `<>`
   - Mark: `<a>`
   - Pair: `<ab>`
   - Cut: `<a->b>`, `[a,b]`
   - Section/Retraction: `u_6<a->b>`, `r_6<ab>`
2. **Recursive Profile (`sn-wire-v2`):**
   - Permits complete presentations inside lift/retraction enclosures:
     - `u_0<<>>` (stage 0 lift enclosing ground token)
     - `r_6<u_6<<ab>>>` (nested retraction of lift)

##### Automated Conformance & Auditing

Run from the repository root:

```sh
# Standalone CLI checker
py -3.12 education/002_sn/code/check_sn.py

# Grammar conformance test suite (syntax cases SN_001–SN_085)
py -3.12 -m pytest education/002_sn/code/tests/test_sn_grammar.py

# Comprehensive audit & WIR verification test suite
py -3.12 -m pytest education/002_sn/code/tests/test_sn_audit.py
```

The recursive profile is implemented by `sn_audit.py`; it is not a production
in `pfp.ebnf`. `sn_codec.py` normalizes stage numerals such as `u_006<a>` to
`u_6<a>`; use the audit codec when exact source spelling must be retained.

## Source 8: rewriting_types.yaml

```yaml
schema_id: omega.pfp.rewriting.types.v1
title: PFP Prompt Rewriting Typed Contracts
authority_effect: None
source: README.md
span_roles:
  - task
  - constraint
  - context
  - output
  - unresolved
partition_rules:
  - contiguous
  - disjoint
  - byte_exact
  - no_gaps
  - no_overlap
  - no_duplication
  - spans_cover_whole_utf8_prompt
wire_profile:
  name: mss-boundary-v1
  shape: '<<p><v1>(<<role><sN>>)+>'
  symbols_in_order_from_s0: true
  natural_language_location: external_codebook
receipt_guarantees_checked_by_model:
  - prompt_sha256_matches_utf8_bytes
  - partition_length_matches_prompt
  - one_symbol_per_span
  - symbol_text_equals_source_substring
example:
  prompt: Summarize it.Be brief now
  prompt_sha256: a0bb245db4170cbba1126ea7ce6a8734e85aeb34e469cae2a17089de15da64da
  partition:
    prompt_byte_length: 25
    spans:
      - {start_byte: 0, end_byte: 13, role: task}
      - {start_byte: 13, end_byte: 25, role: constraint}
  wire:
    profile: mss-boundary-v1
    term: '<<p><v1><<q><s0>><<c><s1>>>'
  symbols:
    - {symbol_token: s0, start_byte: 0, end_byte: 13, text: Summarize it.}
    - {symbol_token: s1, start_byte: 13, end_byte: 25, text: Be brief now}
  authority_effect: None
```
