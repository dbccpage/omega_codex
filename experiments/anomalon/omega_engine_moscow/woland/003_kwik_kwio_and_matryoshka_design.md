# Woland — 003: KWIK/KWIO Architecture, Epistemic Immune System & Matryoshka Plan Review

**Date:** 2026-12-11
**Status:** Stored design conversation prior to implementation; proposed architecture and review notes only.
**AuthorityEffect:** None.

---

I think the redesign should begin with a more fundamental question than the database schema:

**What is the smallest unit of knowledge that Woland can acquire, challenge, retain, compose, and communicate without losing the evidence that justifies it?**

A paper is not that unit. Neither is a Lean file, a Rust test, a DAG node, or a claim-ledger entry.

Each is a different presentation of some part of the research process.

What we need is an architecture in which all of them can coexist without becoming competing sources of mathematical truth.

---

## 1. What the current repository reveals

I inspected the repository at commit [`409c0936f`](https://github.com/dbccpage/omega_codex/tree/409c0936f06b174e10f0f8d6d0060e7fbccbe924), including the DAG, atlas documentation, claim mapping, terms ledger, outstanding obligations, and existing PostgreSQL schema.

The current system has accumulated several overlapping representations.

| Artifact | Size | Intended role |
| --- | ---: | --- |
| `dag/derivation_dag.json` | 16.93 MB | Derivations and outstanding obligations |
| `dag/derivations_ir.yaml` | 2.03 MB | Derivation artifact inventory |
| `dag/codex_spine.json` | 111 KB | Foundational development sequence |
| `dag/terms_ledger.md` | 13 KB | Supplied terms and retirement obligations |
| `dag/next_owed.md` | 8 KB | Research frontier |
| `dag/tripartite_correspondence_audit.json` | 12.22 MB | Correspondence audit |
| `atlas/documentation/atlas.md` | 1.93 MB | Cumulative exposition |
| `atlas/documentation/atlas_claim_ledger.md` | 10.50 MB | Cumulative claim registry |
| `atlas/documentation/atlas_claim_map.yaml` | 9.16 MB | Claim-to-DAG mapping |
| `fm/lean/Aleph/Education/aleph_dag.json` | 5.06 MB | Aleph module structure |

The size itself is not the problem. PostgreSQL can handle considerably more.

The problem is that **identity, mathematical meaning, evidence, research status, and presentation are distributed across multiple independently maintained representations.**

### Evidence of synchronization debt

The [atlas claim map](https://github.com/dbccpage/omega_codex/blob/409c0936f06b174e10f0f8d6d0060e7fbccbe924/atlas/documentation/atlas_claim_map.yaml) records an older snapshot with:

| Metric | Recorded count |
| --- | ---: |
| Ledger claims | 4,305 |
| DAG nodes | 3,710 |
| Claims with primary registration | 3,692 |
| Claims with only scoped links | 219 |
| Claims with only contextual or no links | 394 |
| Claims without claim-specific atlas prose | 3,498 |
| DAG nodes shared by multiple primary claim IDs | 49 |

Meanwhile, `derivations_ir.yaml` records 4,787 DAG nodes and 11,106 derivation files.

These figures describe different snapshots. They cannot safely be interpreted as a current coverage comparison.

The map also still identifies historical paths such as `atlas/atlas_claim_ledger.md`.

You have not simply accumulated mathematical debt. You have accumulated **correspondence debt between representations of mathematics**.

That is itself an Aleph problem.

---

## 2. We should apply Aleph to Aleph

Consider the existing chain:

$$
\text{Paper}
\longleftrightarrow
\text{Claim ledger}
\longleftrightarrow
\text{Atlas}
\longleftrightarrow
\text{DAG}
\longleftrightarrow
\text{Lean/Rust}
$$

Every arrow is a transformation between presentations.

Each presentation preserves some distinctions and discards others.

A Lean theorem may preserve the formal proposition but discard its physical motivation. A Rust experiment may preserve an executable finite case without establishing the general proposition. A paper may communicate the significance of a result while omitting many proof dependencies.

None is a sufficient universal representation.

The mistake would be to assume that the others can always be reconstructed from any one of them.

That was the obstruction in the original plan to devolve all the research into Lean and Rust.

**Lean and Rust should be verification and construction systems, not the sole repositories of mathematical meaning.**

For example, suppose two physical interpretations have identical formal mathematical models. Their Lean statements might be identical, while their experimental meaning differs:

$$
\pi(a)=\pi(b) \quad\text{but}\quad N(a)\neq N(b).
$$

Here, $\pi$ is the formalization and $N$ is the demanded physical interpretation.

The formalization alone cannot recover that interpretation.

Deleting the paper can therefore destroy distinctions that the formal mathematics does not retain.

We should build our research infrastructure around that fact.

---

## 3. The fundamental research vocabulary

I would begin with twelve provisional concepts, rather than immediately designing hundreds of SQL tables.

| Concept | Meaning |
| --- | --- |
| **Source** | Something encountered: paper, observation, code, conversation, experiment |
| **Term** | Something supplied or constructed that a judgment requires |
| **Claim** | A precisely identified proposition or assertion |
| **Demand** | Something we require a construction or representation to establish |
| **Witness** | Supplied evidence relevant to a judgment |
| **Obstruction** | A witnessed failure to meet a demand |
| **Obligation** | Something still owed to satisfy a declared demand |
| **Construction** | A proposed or performed extension or transformation |
| **Derivation** | An inference from identified premises to a conclusion |
| **Receipt** | Evidence identifying what was performed and what it established |
| **Interpretation** | A connection between mathematical structure and another domain |
| **Presentation** | A representation of selected parts of the research estate |

These are candidate architectural primitives. We should examine which are genuinely independent and which can be derived from others.

A failure should also be recorded independently of whether it has yet been understood as an obstruction.

A failed proof tactic, a timeout, a malformed input, and a mathematical counterexample do not have the same meaning.

### The central activity

```text
Demand
   │
   ▼
Existing terms and knowledge
   │
   ▼
Attempt
   │
   ├── Successful construction ──► Receipt
   │
   ├── Witnessed obstruction ────► New obligation
   │
   ├── Counterexample ───────────► Revised claim
   │
   └── Inconclusive ─────────────► Retained uncertainty
                                      │
                                      ▼
                                Next attempt
```

This is closer to the system you are describing than a static DAG of successful mathematical results.

The DAG is one projection of the process. It is not the process itself.

---

## 4. KWIK and KWIO should become the organizing principles

### KWIK — Knows What It Knows

Woland should be able to answer:

- What precisely has been established?
- On which terms?
- By which derivation?
- Within which scope?
- Using which source revision?
- With what assumptions and verification mechanism?
- Which distinctions does the result preserve?
- Under what changed conditions does it cease to hold?

Define a tentative knowledge judgment:

$$
\Gamma\vdash_{\rho} C,
$$

where $\Gamma = \text{declared terms and premises}$, $C = \text{claim}$, and $\rho = \text{accepted receipt}$.

This does not mean Woland possesses a complete or infallible inventory of mathematical truth. It means Woland can identify and reproduce the grounds for the claims it has registered as knowledge.

### KWIO — Knows What It Owes

KWIO may ultimately be even more important.

A conditional mathematical result $\Gamma, A \vdash C$ does not establish $\Gamma \vdash C$.

If our declared demand is the second judgment, $A$ remains an obligation unless independently supplied or established. The system must retain that distinction even if thousands of downstream proofs depend upon the conditional result.

The existing [terms ledger](https://github.com/dbccpage/omega_codex/blob/409c0936f06b174e10f0f8d6d0060e7fbccbe924/dag/terms_ledger.md) already demonstrates the importance of this:

| Terms ledger measurement | Count |
| --- | ---: |
| Catalog terms | 120 |
| Open term retirement obligations | 94 |
| Retired terms | 26 |
| Main-line distinct terms | 75 |
| Open main-line terms | 54 |
| Main-line retired terms | 21 |

It explicitly distinguishes discharging a supplier obligation from retiring a supplied term. That distinction should survive the redesign.

### Knowledge does not automatically eliminate debt

Woland can acquire a valid conditional theorem while acquiring another obligation concerning its assumptions:

$$
\text{More knowledge}\not\Rightarrow\text{Less debt}.
$$

Sometimes a discovery exposes ten previously invisible obligations. That is progress.

---

## 5. Woland should learn more from mistakes than from successes

Most automated reasoning systems treat a failed attempt as something to discard or retry. I would make failures first-class mathematical objects.

Consider a claim $\forall x \in X,\ P(x)$. A checked counterexample $a$ gives $a \in X \land \neg P(a)$. That counterexample does more than reject a proposed theorem; it may tell us:

- Which hypothesis was missing.
- Which representation erased a distinction.
- Which generalization was unjustified.
- Which proof pattern cannot work on the declared terms.
- Which new structure must be supplied.
- Which other claims depended on the defeated inference.

A successful proof tells us something works. A counterexample can tell us where an entire class of constructions cannot work.

### Woland's negative knowledge

| Encounter | What Woland should retain |
| --- | --- |
| Mathematical counterexample | The exact proposition refuted and its witness |
| Failed proof tactic | Goal state, attempted tactic, environment, diagnostic |
| Invalid certificate | Violated certificate condition |
| Source discrepancy | Conflicting statements and pinned source passages |
| Inadequate representation | Lost distinction and unmet demand |
| Missing assumption | The unresolved term and affected claims |
| Resource exhaustion | Budget, search state, and remaining uncertainty |
| Invalid interpretation | Which mathematical-to-domain correspondence failed |

These should not all carry the same epistemic authority. A timeout is not a counterexample. A thousand failed proof attempts do not establish that a proposition is false. Woland must learn that distinction as rigorously as it learns successful mathematics.

---

## 6. The new DAG should contain several forms of dependence

The current DAG categorizes nodes principally as `DERIVED`, `OWED`, and `IMAGINED`. I would retain those as familiar views, but stop using them as the primary type system. They mix several independent dimensions:

| Dimension | Possible values |
| --- | --- |
| Claim state | Proposed, established, refuted, superseded |
| Verification | Unchecked, kernel-checked, executable-tested, empirically supported |
| Terms | Supplied, constructed, unresolved |
| Obligation | Open, reduced, discharged, withdrawn |
| Artifact | Available, missing, stale, historical |
| Interpretation | Proposed, formally connected, empirically supported |
| Authorization | None, explicitly granted |

### Derivations as explicit inference objects

Instead of simple premise arrows `A -> C` and `B -> C` (which can ambiguously imply that either premise is sufficient), use an explicit inference node:

```text
A ──┐
    ├──► Inference I ───► C
B ──┘
```

Mathematically:

$$
\frac{A\qquad B}{C}\ I.
$$

This gives us a place to store the inference rule, required terms, proof, receipt, and scope. It also allows alternative derivations ($A, B \vdash C$ and $D, E, F \vdash C$) with different costs, dependencies, and assumptions.

---

## 7. Claims should survive changes of presentation

Stop requiring a permanent one-to-one correspondence between a DAG node ID and a claim ID. A claim can appear in several papers, be supported by several derivations, and have several formalizations:

```text
                     Claim C
                        │
         ┌──────────────┼──────────────┐
         │              │              │
   Derivation A    Derivation B    Countermodel
         │              │          to stronger C'
         │              │
   Lean theorem     Rust certificate
         │              │
         └──────────────┘
                        │
          ┌─────────────┼─────────────┐
          │             │             │
       Paper 1       Paper 2       Atlas
```

| Relationship | Meaning |
| --- | --- |
| `states` | A paper presents the claim |
| `proves` | A derivation establishes it |
| `formalizes` | A formal proposition represents it |
| `tests_instance` | An executable check covers specified cases |
| `specializes` | A narrower result follows from it |
| `generalizes` | A broader claim with a justified relationship |
| `refutes` | A witness defeats the stated proposition |
| `requires` | A term or premise is necessary for the registered argument |
| `interprets` | A result is connected to a domain |
| `mentions` | A source refers to it without establishing it |

### Stable identities

Keep existing `DER-*`, `OWE-*`, `TFQ-*`, `LGGR-*`, and paper-local identifiers, but make them versioned aliases of explicitly identified entities. A historical `DER-*` identifier must not silently acquire a stronger mathematical meaning simply because its Lean proof was subsequently rewritten.

---

## 8. Papers should become bidirectional interfaces

### Direction A — Generate a paper from established mathematics

```text
Selected research question
          │
          ▼
Claims and derivations
          │
          ▼
Dependency and terms closure
          │
          ▼
Relevant literature and interpretations
          │
          ▼
Exposition
          │
          ▼
Paper + claim ledger + source map
          │
          ▼
Publication audit
```

A generated paper should distinguish established results, conditional results, numerical examples, conjectures, empirical interpretations, and open obligations. The exposition can be newly written; the epistemic status cannot be invented.

### Direction B — Accept an external paper into Aleph

```text
External paper
      │
      ▼
Extract claims and definitions
      │
      ▼
Identify supplied terms
      │
      ▼
Search existing mathematical estate
      │
      ├── Already represented
      ├── Requires translation
      ├── Requires new structure
      ├── Counterexample found
      └── Remains unresolved
                │
                ▼
       Woland verification
                │
                ▼
   Knowledge + obligations + receipts
```

---

## 9. The paper-generation system should itself have receipts

A generated paper needs a versioned mathematical manifest:

```yaml
paper_id: ANA-012
edition: 0.1.0

knowledge_snapshot: sha256:...
selection_contract: finite_observational_quotients

claims:
  - occurrence: theorem_1
    claim_revision: claim:...
    derivation: inference:...
    terms:
      - finite_carrier
      - decidable_report_equality
    evidence:
      - receipt:...
    interpretation: null

  - occurrence: conjecture_1
    claim_revision: claim:...
    outstanding_obligations:
      - obligation:...

generation:
  source_manifest: sha256:...
  exposition_revision: sha256:...
  mathematical_audit: receipt:...
```

The publication receipt should establish that no mathematical claims were silently added during exposition. Where formal alignment cannot be established, the system needs an explicit review obligation.

---

## 10. The database redesign

Reuse the PostgreSQL instance, creating a new research schema alongside `omega_library` without destroying the old database yet.

| Schema | Responsibility |
| --- | --- |
| `omega_library` | Papers, external sources, text spans, vectors |
| `omega_formal` | Lean declarations, types, definitions, dependencies |
| `omega_knowledge` | Terms, claims, inferences, witnesses |
| `omega_evidence` | Artifacts, verification events, receipts |
| `omega_research` | Demands, obstructions, obligations, attempts |
| `omega_ir` | Representations, transformations, invariants, certificates |
| `omega_woland` | Learning experience, strategies, retrieval outcomes |
| `omega_publication` | Papers, editions, claim occurrences, presentation mappings |

### Core relational model

```sql
claim, claim_revision, claim_alias
term, term_revision
inference, inference_premise, inference_conclusion, inference_required_term
demand, obstruction, obligation, obligation_dependency, obligation_discharge
source, source_revision, source_span
artifact, artifact_occurrence
verification_run, verification_input, verification_output, receipt, receipt_assertion
research_attempt, attempt_outcome
formal_declaration, formal_declaration_revision, formal_dependency
paper, paper_edition, paper_claim_occurrence
representation, representation_contract, transformation, transformation_law
```

Three design rules: **Immutable evidence**, **Versioned mathematics**, and **Rebuildable projections** (with canonical research events and artifact references portable outside PostgreSQL).

---

## 11. Receipts need to cover every meaningful transition

A Lean verification receipt should identify, at minimum:

$$
\rho = (C, \Gamma, E, I, V, R),
$$

where $C$ is exact claim revision, $\Gamma$ is required terms, $E$ is execution environment, $I$ is source inputs, $V$ is verification mechanism, and $R$ is observed result. Vector-search, Rust, Lean, empirical, and publication receipts establish different things and should not be treated as interchangeable.

---

## 12. Woland should be both gatekeeper and curator

| Gatekeeper | Curator |
| --- | --- |
| Reject invalid inferences | Find promising connections |
| Check certificates | Propose representations |
| Enforce terms | Search the corpus |
| Retain counterexamples | Suggest generalizations |
| Prevent unsupported promotion | Identify shared structures |
| Verify revisions | Organize research |
| Preserve scope | Construct paper outlines |

The curator can be speculative; the gatekeeper must not be. **Model-generated statements do not independently determine Woland's registered knowledge state.** Verification determines which claims acquire which status.

---

## 13. Let the research system learn its own IR

Record each encounter sequence as a research object:

$$
(\text{Representation},\text{Demand},\text{Obstruction},\text{Extension},\text{Certificate}).
$$

Candidate domains for recurring structures include minimal sufficient statistics, state minimization, distributed computations, database aggregation, quotient algebras, biological coarse-graining, quantum measurements, and institutional information systems.

---

## 14. Nature "thinking" and "learning"

$$
S \xrightarrow{\text{new demand}} O \xrightarrow{\text{resolution}} S'.
$$

| Domain | Candidate phenomenon |
| --- | --- |
| Mathematics | Failed conjecture forces a stronger hypothesis |
| Physics | Incompatible constraints produce a residual |
| Biology | Environmental change exposes inadequate adaptation |
| Cognition | Existing representation fails to discriminate |
| Economics | Conflicting demands expose inadequate allocation |
| Computation | An abstraction fails under a required operation |
| Woland | A counterexample exposes an unsupported inference |

What survives when these processes are represented through common mathematical structures is a research programme, not yet a theorem about Nature.

---

## 15. How I would execute the redesign (LLR Round-Trip Pilot)

| Step | Required output |
| --- | --- |
| 1. Encounter | Retrieve relevant literature on normal forms and compositional representations |
| 2. Register | Identify the existing partition representation |
| 3. Demand | Require composition of independently normalized columns |
| 4. Refute | Produce the partition-only append counterexample |
| 5. Learn | Record the exact missing distinction |
| 6. Extend | Register the LLR construction |
| 7. Verify | Import Codex's canonicality and composition theorems |
| 8. Challenge | Attack malformed certificates and conflicting source rows |
| 9. Retain | Register the knowledge and remaining obligations |
| 10. Publish | Generate a small mathematical paper with a cumulative claim ledger |
| 11. Re-ingest | Read the generated paper as a source |
| 12. Reconcile | Recover its claims and identify them with the original research records |

$$
\text{Knowledge}
\xrightarrow{\text{publish}}
\text{Paper}
\xrightarrow{\text{intake}}
\text{Recovered claims},
\qquad
\operatorname{recover}(\operatorname{publish}(K)) \overset{?}{\simeq} K.
$$

---

## 16. Priorities

| Priority | Assignment |
| --- | --- |
| P0 | Preserve and inventory all existing research identities and evidence |
| P0 | Define the minimal KWIK/KWIO knowledge and obligation calculus |
| P0 | Design receipt semantics and versioning |
| P1 | Implement the new relational research core |
| P1 | Complete declaration-level Lean and IR indexing |
| P1 | Execute the LLR paper round-trip experiment |
| P2 | Reconcile existing paper, Atlas, DAG, Lean, and Rust registrations |
| P2 | Connect literature retrieval to research-obligation generation |
| P3 | Train and evaluate Woland's premise-selection and failure-learning strategies |
| P3 | Expand scientific research branches |

**Governing principle:** Woland must retain not only what is known, but why it is known, what was lost in obtaining it, what remains owed, and what would cause the judgment to fail.

---

## Part II — Failure Learning, Colored Operads, Retinue, and SDAC

**The central mechanism is learning from witnessed failure, retaining that knowledge, and using it to prevent future reasoning from repeating the same mistakes.**

### 1. Learning what not to do

A failed attempt might establish $\operatorname{Fails}(s, P, M, \Gamma, B)$, where $s$ is strategy, $P$ problem, $M$ model, $\Gamma$ supplied mathematical terms, and $B$ computational budget. An antibody should recognize a particular class of invalid reasoning without attacking a valid argument that happens to resemble it.

### 2. Colored operads

Typed compositional operations such as:

$$
\text{Conjecture} \longrightarrow \text{Challenge} \longrightarrow \text{Counterexample} \longrightarrow \text{Revised Conjecture}
$$

or

$$
\text{Obstruction} \longrightarrow \text{New Structure} \longrightarrow \text{Verified Result}.
$$

We must specify what mathematical object represents a prohibition or refusal (anti-operads / anti-skills) and how it interacts with permitted compositions.

### 3. Model-escalation strategy

Escalation becomes conditional on information gained (distinguishing productive directions, missing terms, model limitations, and false claims). **The expensive model should receive a smaller, better-defined mathematical problem—not simply a longer history of unsuccessful conversations.**

### 4. Immunological false acceptance vs false rejection

Measure both $\text{False acceptance}$ and $\text{False rejection}$.

### 5. Sequencing & 6. Shtukas

Establish single-agent claim/witness/challenge/failure mechanics before activating full societies/governments. Preserve Drinfeld *shtukas* in the research collection as a possible mathematical connection, not an established general theory of reasoning.

### 7. Reconstruction rule

**Recover before redesigning.** Preserve the persistent relationship between a reasoning attempt, its conditions, its outcome, the mistakes it reveals, and the future reasoning that those mistakes constrain.

### Apartment 50, Retinue, Affective Intergates & Target-Fitting Antibody

- **Apartment 50 delegation (`wolands_retinue.yaml`):**

$$
\left(E_{\text{Polina}}\circ_0 E_{\text{Jeremy}}\right) \times_{R_{\mathrm{cand}}} \left(E_{\text{Yaroslava}}\circ_0 E_{\text{Liudmila}}\right).
$$

- **Retinue cognitive functions:** Hella (deterministic hygiene), Begemot (creative exploration), Koroviev (adversarial criticism), Azazello (scope and resource enforcement), Margarita (courage and continued participation), The Master (formal mechanization), Bezdomny (learning from errors and retaining scars), Stravinsky (quarantine and recovery), Pilate (governance and evasion audit), Yeshua (truth-oriented repair), Woland (terminal judgment).
- **Affective de-escalation intergate (`06_affective_deescalation_rejoin.yaml`):** $\operatorname{Repair}(\text{state}) \neq \operatorname{Erase}(\text{history})$ and $\operatorname{Refute}(\text{claim}) \neq \operatorname{Reject}(\text{participant})$.
- **Even the antibodies need antibodies (`anti_target_fitting_constant_compensation.yaml`):** $(a + \delta) + (b - \delta) = a + b$ kept as a candidate and inert until admission.
- **Principle:** A system should be merciless toward false certainty without being merciless toward the participant who was mistaken.

---

## Part III — Self-Scrutiny, XE Reproducibility, Recursive Purification & SDAC Literature

**The system itself must be subject to the same epistemic scrutiny it applies to everything else.**

1. **Omega Engine XE as a reproducible research instrument:** Git commit, build manifest, input hash, prompt lineage ($P \to P^*$), operad/antibody/model manifests, JSONL journal, novella, verification receipts, scar ledger, council record, KWIK/KWIO snapshot, and tamper-evident chain $h_i = H(h_{i-1} \parallel \operatorname{encode}(e_i))$ (providing historical replayability for hosted LLMs).
2. **Government as an experimental cognitive environment:** $\text{Authority} \neq \text{Truth}$, $\text{Consensus} \neq \text{Proof}$, $\text{Competence} \neq \text{Infallibility}$, $\text{Refusal} \neq \text{Refutation}$.
3. **Intelligence community:** Guard against hidden assumptions, compromised evaluators, non-independent witnesses, Goodharted metrics, suppressed counterexamples, artificial urgency, and autoimmune false refusals.
4. **Recursive purification ($P_{n+1} = W(P_n)$):** Distinguish convergence of rewriting (fixed points, periodic cycles, semantic loss) from satisfaction of the original demand.
5. **Broad AI performance metrics:** Correctness, Fidelity, Calibration, Error retention, Transfer, Economy, Recoverability, Resistance, Self-correction.
6. **Smallest complete working circuit:**

$$
\boxed{
\text{Encounter} \rightarrow \text{Proposal} \rightarrow \text{Challenge} \rightarrow \text{Witness} \rightarrow \text{Learning} \rightarrow \text{Retention}
}
$$

**The model is a participant. It is not the sovereign.**

### SDAC, Literature Neighbors & Retention Law

- **Literature neighbors:** Autonomic computing, organic computing, artificial immune systems (May/Mander/Timmis 2002 *Software Vaccination*; Sidiroglou et al. 2005 *Building a Reactive Immune System for Software Services*; Naqvi et al. 2021 *Adaptive Immunity for Software*), ALife, chaos engineering, Erlang/OTP supervision trees, electronic institutions, autopoiesis & enactivism (Di Paolo 2005, 2018), AI agent behavioral science (2025 SYCON benchmark).
- **Persistent file identity:** $\operatorname{Identity}(F) \neq \operatorname{Hash}(F)$.
- **SDAC 5-arm ablation (A–E):** Conventional prompt vs persistent identity+obligations vs supervisory review vs historical failures+antibodies vs Bulgakovian institutional characterization (comparing D vs E).
- **Adaptive system progression:** System A ($S \xrightarrow{\text{failure}} \text{restart}$), System B ($S \xrightarrow{\text{failure}} \text{repair}(S)$), System C ($(S,K) \xrightarrow{\text{failure}} (S',K')$ with cross-component transfer $K'_A \xrightarrow{\text{translation}} K_B$).
- **Retention under transformation ($S \xrightarrow{T} S'$):** Full recovery $r \circ T = \operatorname{id}_S$ vs protected-distinction retention $N' \circ T = N$.
- **Shoebox question:** *Is intelligence a property of an entity, or a property of its participation in a system of relations?*

---

## Part IV — Review of `experiments\anomalon\omega_engine_moscow\analyze_routine\MATRYOSHKA_PLAN.md`

The Matryoshka plan is a sound starting point for excavating the Moscow estate. Adjustments proposed before running the entire corpus, principally to prevent successive layers of compression from erasing the very distinctions we are trying to recover:

**Objective:** Recover Woland, not have another generation of LLMs redesign Woland.

### 1. Separate recovery from validation

Replace binary `confirmed`/`candidate` at L2 with non-exclusive status tags (`RECOVERED`, `CORROBORATED`, `FORMALIZED`, `VERIFIED`, `CONTESTED`, `SUPERSEDED`, `UNRESOLVED`). **Frequency is not authority.**

### 2. Refine the Matryoshka architecture

| Layer | Responsibility | Principal restriction |
| --- | --- | --- |
| **L0** | Inventory, hash, deduplicate and partition | No semantic judgments |
| **L1** | Extract atomic mathematical and design claims | No architectural synthesis |
| **L2** | Consolidate equivalent claims within an estate | No silent resolution of contradictions |
| **L3** | Challenge claims, inspect original evidence and identify losses | No promotion without evidence |
| **L4** | Recover the smallest surviving design spine | No invention of new architecture |

$$
L_0\longrightarrow L_1\longrightarrow L_2 \longrightarrow L_3\longrightarrow L_4 \longrightarrow \boxed{\text{Human review}}
$$

### 3. Atomic unit of distillation

```json
{
  "id": "derived-content-id",
  "kind": "definition",
  "statement": "...",
  "scope": "...",
  "assumptions": [],
  "dependencies": [],
  "sources": [
    {
      "path": "...",
      "sha256": "...",
      "lines": [120, 145]
    }
  ],
  "evidence": [],
  "counterexamples": [],
  "status": ["RECOVERED"],
  "residual": []
}
```

Allowed `kind` values: `primitive`, `definition`, `law`, `invariant`, `operation`, `obstruction`, `fence`, `negative_control`, `design_decision`, `open_question`.

### 4. Apply Projection Obstruction to the distillation itself

$$
X_0\xrightarrow{p_1}X_1 \xrightarrow{p_2}X_2 \xrightarrow{p_3}X_3 \xrightarrow{p_4}X_4.
$$

Because lossy projection $p_i(x) = p_i(y)$ with $d(x) \neq d(y)$ blocks recovery from compressed layers alone, **the inner dolls must retain backward retrieval access to the outer dolls** ($L_0 \leftrightarrow L_1 \leftrightarrow L_2 \leftrightarrow L_3 \leftrightarrow L_4$).

### 5. Runner adjustments

- Pin individual file SHA-256s and line spans, not just batch hashes.
- Preserve document boundaries and mathematical dependencies in homogeneous batches.
- Freeze shared instructions at L1 without leaking prior model conclusions into independent extraction.
- Track independent source lineage rather than raw file count.
- Validate paths, hashes, cited passages, and actual claim support at L3.
- Apply mandatory falsifiers to empirical/theorem claims rather than indiscriminately to definitions or design intentions.
- Preserve exact negative-control excerpts separately.
- Recursively fold structures exceeding model context budget.
- Allow L4 retrieval from every preceding layer.
- Record **recoverable exclusion** (`exclusions.json`) instead of silent deletion.

### 6. Execution order: introduce Wave 0 calibration

Run **Wave 0** over the fourteen manually consolidated documents (`002_first_consolidation.md` as reference) and test Retention, Compression, Fidelity, Contradiction, Negative controls, Provenance, and non-Invention before running Waves 1–3.

### 7. Final structured output tree

```text
distillation/
├── CORE_INVARIANTS.md
├── core_invariants.json
├── definitions.json
├── operations.json
├── dependencies.json
├── obstructions.json
├── negative_controls.json
├── contradictions.json
├── unresolved_decisions.json
├── source_manifest.json
└── exclusions.json
```

### 8. Woland excavating Woland

Let necessity determine what survives: if ordinary typed records, deterministic transformations, local model calls, and evidence-bound criticism suffice, that is a result; if they fail, that witnessed obstruction justifies recovering richer machinery from the estate.

**Scope:** Review of the v0 plan only; not an inspection of `matryoshka_distill.py` or live provider/manifest checks. Proposed refinements are not yet ratified design decisions.

