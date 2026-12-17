# Formal Rewriting Architecture, Diagrams, and Strategy Definitions over the Pre-Genesis Inscription Substrate (Σ_pre)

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

## 1. The Expressive Universe of the Pre-Genesis Alphabet ($\Sigma_{\text{pre}}$)

The Pre-Genesis inscription regime is defined over an austere alphabet of exactly four glyphs:

$$\Sigma_{\text{pre}} = \Sigma_{\text{boundary}} \cup \Sigma_{\text{payload}}$$

where:
- $\Sigma_{\text{boundary}} = \{<, >\}$ ($|\Sigma_{\text{boundary}}| = 2$)
- $\Sigma_{\text{payload}} = \{a, b\}$ ($|\Sigma_{\text{payload}}| = 2$)

### 1.1 Four Syntactic States Maintained Apart

The Pre-Genesis profile of `pfp.ebnf` keeps four syntactic states apart. These are not the mathematical distinctions in [`../paper.md`](../paper.md) (`Unit`, `Empty`, byte recognition, relational witnessing, and Boolean report completeness). The ground carrier is not one of the four, and parsing does not produce it.

1. **Absent input:** No document. Not an element of $\Sigma_{\text{pre}}^*$. Matched by no grammar start.
2. **Empty word (`""`):** The length-zero string. Refused by every public start.
3. **`<>`:** `ground_token`. A literal host word. Its shape does not admit a carrier.
4. **`{}`:** `pre_genesis_regime` with zero inscriptions. An empty host list. Not the empty word, and not a transition.

### 1.2 What the public starts accept

The grammar does not skip whitespace, tabs, or newlines. It does not treat commas as forbidden ambient noise. Inside `pre_genesis_regime`, a comma is required between inscriptions.

- **Non-nested inscriptions:** `<<>>` and `<<a>>` are rejected by every public start.
- **No direct adjacency:** `<><a><ab>` is not accepted by `ground_token`, `inscription`, or `pre_genesis_regime`. `{<><a><ab>}` is refused.
- **Regime lists:** `{<>,<a>,<ab>}` is accepted by `pre_genesis_regime`. `{}` is the empty host list, distinct from the empty word `""`.
- **Not set semantics:** `{<a>,<a>}`, `{<a>,<b>}`, and `{<b>,<a>}` are all accepted. Acceptance does not supply membership, commutativity, uniqueness, or a multiplicity observation.

### 1.3 Substrate Dialect Stratification in Pre-Genesis

| Dialect Tier | Lexical Alphabet | Structural Grammar Rule | Example Expression | Operational Role |
|---|---|---|---|---|
| **Tier PG-Ground** | $\{<, >\}$ | `ground_token = "<>"` | `<>` | Uncarved mark presentation, baseline quiescence |
| **Tier PG-Atom** | $\{<, >, a, b\}$ | `occupied_token = "<", payload, ">"` | `<a>`, `<ab>`, `<ba>` | Single-container occupied token with payload string |
| **Tier PG-Regime** | $\{<, >, a, b, \{, \}, ,\}$ | `pre_genesis_regime = "{", [ ... ], "}"` | `{}`, `{<>}`, `{<a>,<ab>}` | Ordered host list. The grammar establishes syntax, not membership. |
| **Tier PG-Quarantine** | outside the Pre-Genesis profile of `pfp.ebnf` | not a production of this grammar | `<<s0><s1>>` | Host prose label only. Nested packets are refused by every public start. |

---

## 2. Formal Mathematical Definitions of Pre-Genesis Rewriting

### Definition 2.1 (Substrate Inscriptions and Word Monoid)
Let $\Sigma_{\text{pre}} = \{<, >, a, b\}$. The set of finite sequences over $\Sigma_{\text{pre}}$ forms the free monoid $\Sigma_{\text{pre}}^*$ under concatenation, with identity $\varepsilon$. The grammar the Pre-Genesis profile of `pfp.ebnf` defines the language of well-formed inscriptions:

$$\mathcal{L}_{\text{pre}} = \{ \langle\rangle \} \cup \{ \langle w \rangle \mid w \in \{a, b\}^+ \}$$

### Definition 2.2 (The Flat Inscription Algebra)
A Pre-Genesis inscription $t \in \mathcal{L}_{\text{pre}}$ is one flat bracketed word. A host parser may speak of a root address and a payload span. Those are parser positions, not primitive observations, and the grammar does not observe them. Nesting is not a word of the language:

$$\text{a nested bracket string is refused by every public start.}$$

Any expression the public starts refuse is a syntactic miss. It is not an endogenous rewrite step.

### Definition 2.3 (Observational Equivalence Relation $\approx_n$)
Let $O_n$ be the finite set of observation predicates available to the evaluation regime at stage $n$. Two inscriptions $x, y \in \mathcal{L}_{\text{pre}}$ are observationally equivalent relative to $O_n$ (denoted $x \approx_n y$) if and only if:

$$\forall o \in O_n, \quad o(x) = o(y)$$

1. **Empty Observation Set:** If $O_n = \emptyset$, then for all $x, y \in \mathcal{L}_{\text{pre}}$, $x \approx_n y$ holds vacuously. Under an empty observation set, `<a>` $\approx$ `<ab>`.
2. **Opaque vs Exact-Inscription Convention:**
   - Under the *opaque convention*, one speaks of inscriptions that $\approx_n$ does not separate. If $O_n = \emptyset$, supplying `<a>` after `<>` creates no new internal distinction. The relation does not itself construct a quotient. Forming a quotient is a further host operation.
   - Under the *exact-inscription convention*, state identity is defined by string identity over $\Sigma_{\text{pre}}^*$. Because `"<a>"` $\neq$ `"<>"` in $\Sigma_{\text{pre}}^*$, the strings differ.

### Definition 2.4 (No-Transition Quiescence)
Let $\mathcal{R}$ be the rewrite relation of the Pre-Genesis regime. Prior to Genesis event admission, $\mathcal{R} = \emptyset$. Under an empty transition relation:

$$\forall t \in \mathcal{L}_{\text{pre}}, \quad \not\exists u \in \mathcal{L}_{\text{pre}} \text{ such that } t \to_{\mathcal{R}} u$$

Every well-formed inscription is irreducible by definition. No autonomous step is forced. An operational move requires external supply or explicit rule addition.

### Definition 2.5 (Forced Separation Theorem)
Let $x, y \in \mathcal{L}_{\text{pre}}$ such that $x \approx_n y$ under current observation set $O_n$. If an external task contract $T$ requires distinguishing $x$ from $y$:

1. If a host has already formed classes of $\approx_n$, an operation defined on those classes satisfies $f([x]) = f([y])$. The equivalence does not construct the classes.
2. Therefore, no operation that sees only the current common profile can separate $x$ and $y$.
3. To satisfy task $T$, a host must supply a new observation $o^*$ such that $o^*(x) \neq o^*(y)$. That supply is not an endogenous rewrite.
4. **Non-Uniqueness of Lift:** The required observation $o^*$ is not uniquely determined. Multiple supplied predicates separate $x$ and $y$ (e.g., $o_1$: payload length is $1$; $o_2$: payload contains glyph $b$; $o_3$: payload parity).

### Definition 2.6 (Replay Necessity and Auditor Projection)
Let $\mathcal{H}$ denote the set of execution histories, $\sigma: \mathcal{H} \to \mathcal{S}$ the state mapping, and $\pi: \mathcal{H} \to \mathcal{H}_{\text{partial}}$ an observation projection (e.g., observing only the single most recent turn).

If there exist histories $h_1, h_2 \in \mathcal{H}$ such that $\pi(h_1) = \pi(h_2)$ but $\sigma(h_1) \neq \sigma(h_2)$, then no auditor evaluating solely through $\pi$ can determine the true regime state for every history. The theorem requires enough information for the answer to be constant on the visible report fibers. Full append-only retention is a custody choice, not a mathematical necessity. A sufficient report can replace the raw history when the answer descends through that report.

---

## 3. Comprehensive Rewriting Diagrams

The diagrams are host-side sketches. Refusal and certificate packets drawn in them, including `<<refusal>...>`, `<<cert>...>`, and `ERR_*` labels, are not words of the Pre-Genesis profile of `pfp.ebnf`. "Quotient" in a box means the observational relation. The diagram does not construct a quotient object. PG1 in these diagrams is no step, not the self-transition `<> → <>`. PG4–PG6 are externally supplied comparisons and lifts, not inscription rewrites.

### Diagram 3.1: Pre-Genesis Intake and Quiescent Evaluation Flow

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

### Diagram 3.2: Observational Equivalence and Forced Lift Branching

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

## 4. Comprehensive Strategy Inventory (PG1 through PG8)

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

### Strategy PG1: Ground Token Quiescence
- **Target Stratum:** Stratum 0 (Ground State).
- **Trigger Precondition:** The host is looking at `<>` and the declared transition relation is empty.
- **Pattern:** `<>`, with no enabled step.
- **Host reading:** There is no successor. $\neg\exists y,\; \langle\rangle \to y$. That is quiescence. It is not the self-transition $\langle\rangle \to \langle\rangle$, which would already be an admitted step.
- **Operational Invariant:** The host does not synthesize a next token. The inscription stays `<>` because no step fires.

---

### Strategy PG2: Lexical Boundary Firewall
- **Target Stratum:** Stratum 1 (Lexical Monoid).
- **Trigger Precondition:** Ingress inscription contains glyphs outside $\Sigma_{\text{pre}} = \{<, >, a, b\}$.
- **Redex Pattern:** Inscription $w \in \Sigma^*$ containing character $c \notin \Sigma_{\text{pre}}$.
- **Rewrite Rule:**
  $$w \quad \xrightarrow{\text{PG2}} \quad \langle\langle\text{refusal}\rangle \langle\text{errlexicalglyph}\rangle \langle c \rangle\rangle$$
- **Operational Invariant:** The host refuses the string. It does not guess a token mapping. The nested packet in the display above is a host label, not a word of the Pre-Genesis profile of `pfp.ebnf`.

---

### Strategy PG3: Non-Nesting Flatness Enforcement
- **Target Stratum:** Stratum 1 (Syntax Inscription).
- **Trigger Precondition:** Ingress term attempts recursive boundary nesting (e.g., `<<>>` or `<<a>>`).
- **Redex Pattern:** $\langle \dots \langle \dots \rangle \dots \rangle$.
- **Rewrite Rule:**
  $$\langle u \langle v \rangle w \rangle \quad \xrightarrow{\text{PG3}} \quad \langle\langle\text{refusal}\rangle \langle\text{errnestedboundary}\rangle\rangle$$
- **Operational Invariant:** The host refuses a nested string. That refusal is a parse miss under the Pre-Genesis profile of `pfp.ebnf`, not a rewrite the alphabet performs. The nested refusal packet below is a host label, not a grammar word.

---

### Strategy PG4: Observational Comparison under Empty Context
- **Target Stratum:** Stratum 2 (Epistemic State).
- **Trigger Precondition:** A host compares two inscriptions $x, y \in \mathcal{L}_{\text{pre}}$ when the supplied observation set $O_n$ is empty.
- **Supplied operation, not an inscription rewrite:** $\operatorname{compare}(x, y)$ with $O_n = \emptyset$.
- **Host label:**
  $$\operatorname{compare}(x, y) \quad \text{recorded as} \quad \langle\langle\text{equiv}\rangle \langle x \rangle \langle y \rangle \langle\text{vacuous}\rangle\rangle$$
- **Operational Invariant:** Records regime-relative equivalence. It does not assert string equality, and it does not construct a quotient.

---

### Strategy PG5: Host-Supplied Separation
- **Target Stratum:** Stratum 2 (Epistemic State).
- **Trigger Precondition:** An external task contract $T$ requires distinct answers for $x \approx_n y$.
- **Supplied operation, not an inscription rewrite:** the host chooses $\operatorname{distinguish}(x, y)$ where $x \approx_n y$.
- **Host label:**
  $$\operatorname{distinguish}(x, y) \quad \text{recorded as} \quad \langle\langle\text{lift}\rangle \langle o^* \rangle \langle\langle x \rangle \langle o^*(x) \rangle\rangle \langle\langle y \rangle \langle o^*(y) \rangle\rangle\rangle$$
  where the supplied $o^*$ satisfies $o^*(x) \neq o^*(y)$.
- **Operational Invariant:** $o^*$ is declared by the host. The protocol records that $o^*$ is not uniquely forced. The alphabet does not select it.

---

### Strategy PG6: Convention Disambiguation
- **Target Stratum:** Stratum 2 (Epistemic State).
- **Trigger Precondition:** A host is asked whether a presentation change is a new state, and no convention has been declared.
- **Supplied operation, not an inscription rewrite:** $\operatorname{is\_new\_state}(t_1, t_2)$.
- **Host label:**
  $$\operatorname{is\_new\_state}(t_1, t_2) \quad \text{recorded as} \quad \langle\langle\text{undecidable\_without\_convention}\rangle \langle\text{opaque\_convention}\rangle \langle\text{exact\_convention}\rangle\rangle$$
- **Operational Invariant:** The host does not give an unhedged binary answer when the answer depends on an undeclared convention. Declaring the convention is an external act.

---

### Strategy PG7: Replay History Ledger Accumulation
- **Target Stratum:** Stratum 3 (Protocol Custody).
- **Trigger Precondition:** A rewrite step transition $t_k \to t_{k+1}$ occurs.
- **Redex Pattern:** Inscription change $(t_k, t_{k+1})$.
- **Rewrite Rule:**
  $$(H_k, t_k \to t_{k+1}) \quad \xrightarrow{\text{PG7}} \quad H_{k+1} = H_k \mathbin{\Vert} \langle\langle\text{step}\rangle \langle k+1 \rangle \langle t_k \rangle \langle t_{k+1} \rangle\rangle$$
- **Operational Invariant:** Keeps enough of the history that the required answer is constant on the fibers of the visible report. Full append-only retention is a provenance choice, not a requirement of the theorem. If a first-match reconstruction is used on a fiber whose answers conflict, it returns the first listed answer. That value is not a certified reconstruction.

---

### Strategy PG8: Quiescent Refusal Routing
- **Target Stratum:** Stratum 3 (Protocol Custody).
- **Trigger Precondition:** A host is asked for an operation the regime has not been given, for example arithmetic. The refusal follows from that missing operation. It does not follow from the choice of glyphs $a$ and $b$.
- **Supplied refusal, not an alphabet law:** $\operatorname{eval}_{\text{arithmetic}}(t)$ where no arithmetic operation has been supplied.
- **Host label:**
  $$\operatorname{eval}_{\text{arithmetic}}(t) \quad \text{recorded as} \quad \langle\langle\text{refusal}\rangle \langle\text{errnoarithmeticcapacity}\rangle\rangle$$
- **Operational Invariant:** The host refuses the unavailable operation and does not invent a result. The nested refusal packet is a host label, not a word of the Pre-Genesis profile of `pfp.ebnf`.

---

## 5. Concrete Worked Rewriting Traces

### Trace 1: Ground Quiescence on `<>`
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

### Trace 2: Forced Separation of `<a>` and `<ab>` under External Task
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

### Trace 3: Quiescent Codebook Enclosure Transformation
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

## 6. Anti-Patterns and Refusal Catalog

| Anti-Pattern ID | Name | Violation Description | Evaluator Error Code |
|---|---|---|---|
| **AP-PG01** | Lexical Alphabet Leakage | Admitting characters outside $\{<, >, a, b\}$. | `ERR_LEXICAL_ALPHABET` |
| **AP-PG02** | Nested Container Defect | Admitting nested brackets `<<>>` violating flat adjacency. | `ERR_NESTING_DISALLOWED` |
| **AP-PG03** | Spontaneous Autonomous Step | Hallucinating a continuation from `<>` with empty relation $\mathcal{R}$. | `ERR_SPONTANEOUS_STEP` |
| **AP-PG04** | Smuggled Counting Multiplicity | Assuming counting semantics prior to declared observation lift. | `ERR_UNLICENSED_COUNTING` |
| **AP-PG05** | One-Turn Certification | Certifying state without verifying full history trace. | `ERR_ONE_TURN_BLINDNESS` |
| **AP-PG06** | Unique Tower Promotion | Promoting an arbitrary separating observation into a uniquely forced law. | `ERR_UNEARNED_UNIQUENESS` |

---

## 7. Claim Hygiene Quadrant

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
