Jeremy, **the most useful finds here are Scale-Relationalism’s question about how a system is divided into subsystems, and Memnosis’s recent work on what translations between descriptions preserve.** MACHWERK overlaps substantially with U0’s existing results, but adds a restriction I would not adopt. Relational-Process-Physics currently offers much less than its headline claims suggest.

These four give us enough material to finish this round of searching and return to U0 with a sharper question:

> **When we identify participants, comparisons, and meaningful outcomes, which distinctions have we supplied—and which distinctions does the interaction actually justify?**

I inspected the central definitions and relevant implementations, read the small Relational-Process-Physics paper in full, and ran targeted checks. Memnosis is a large, mixed archive; my assessment emphasizes its recent research drafts rather than treating every historical document as its current position. None of the four inspected checkouts contains Lean code.

## My recommendation at a glance

| Repository | Most useful contribution to U0 | Main limitation | What I would retain |
|---|---|---|---|
| **[Scale-Relationalism](https://github.com/MarcLJLee/scale-relationalism)** | Makes the division into subsystems a subject of investigation; provides small computational studies and records revisions | A successful optimization does not establish a unique division; some interpretations exceed the calculations | The subsystem question, selected experiments, and its practice of recording failed claims |
| **[Memnosis / relationalitaet](https://github.com/Memnosis/relationalitaet)** | Typed translations, explicit losses, higher-order relations, and distinctions between technical observation and experience | The broad threefold organizing scheme remains a proposal; executable checks establish narrower properties | The recent transfer-algebra and observer drafts |
| **[MACHWERK](https://github.com/machwerk-formal-framework/machwerk-relational-physics)** | Explicit contexts and a precise criterion for whether a statement survives projection | Demands complete reconstruction for physical admissibility; several formal definitions need repair | Its context examples as comparisons with U0 |
| **[Relational-Process-Physics](https://github.com/ahorton1188/Relational-Process-Physics)** | A simple executable graph process | The implementation does not establish the claimed geometry, quantum dynamics, or cosmological results | A small counterexample showing that more relations need not mean more differentiated structure |

That ranking concerns usefulness for **your present research**, not a judgment about everything the authors might eventually develop.

---

## 1. Scale-Relationalism: the best new mathematical question

### What I like about its current direction

The repository’s current README explicitly says its initial scale-ratio hypothesis was reduced to an interpretation of established renormalization-group behavior. It also says that, by its own accounting, it has produced no new physics. Later work investigates entanglement, subsystem structure, and possible distinctions between physical models. That makes it relatively easy to separate its calculations from its ambitions. [Current position in the README](https://github.com/MarcLJLee/scale-relationalism/blob/f2987b49459a5eaec91a8489691e8a5f8bbc1cdd/README.md)

The most interesting study for U0 is **Brick 23: does dynamics determine the division into subsystems?**

Ordinarily, a quantum model starts with a decomposition such as

\[
\mathcal H=\mathcal H_1\otimes\mathcal H_2\otimes\cdots.
\]

That decomposition already tells us what the candidate “parts” are. The repository asks whether requiring interactions to be local can help recover a suitable decomposition.

That question reaches one of your recurring concerns: **we often introduce the self, the other, the place, and the comparison before admitting that we have introduced them.** Here, at least one such introduction—the division into parts—is made available for mathematical scrutiny. [Brick 23 discussion](https://github.com/MarcLJLee/scale-relationalism/blob/f2987b49459a5eaec91a8489691e8a5f8bbc1cdd/story/brick_23.md)

### What its calculation actually establishes

The experiment starts with a four-qubit Hamiltonian containing only one-site and two-site terms. It scrambles its representation with a global unitary transformation, then minimizes a measure of interactions involving more than two sites:

\[
\eta(H)=
\frac{\|H_{>2}\|_F^2}{\|H\|_F^2}.
\]

Here \(H_{>2}\) means the terms acting on more than two qubits, and \(\|\cdot\|_F\) is the Frobenius norm.

I reproduced the central numerical behavior:

| Check | Reproduced result |
|---|---:|
| Original representation | \(\eta=0\) |
| Mean over 300 random scramblings | \(0.73918\) |
| Smallest value among those scramblings | \(0.61372\) |
| Optimization from the selected scrambled example | \(0.52719\rightarrow 0.000005386\) |

This supports a useful, limited conclusion: **the objective can guide the calculation toward a representation with almost entirely one-site and two-site interactions.** [Implementation and objective](https://github.com/MarcLJLee/scale-relationalism/blob/f2987b49459a5eaec91a8489691e8a5f8bbc1cdd/experiments/factorization_locality.py#L84-L159)

It does not establish that the original division has been uniquely identified.

### An exact counterexample makes that limitation concrete

The supplied starting Hamiltonian is

\[
H=-\sum_{i=0}^{2}Z_iZ_{i+1}
  -\sum_{i=0}^{3}X_i,
\]

where \(X_i,Z_i\) are Pauli operators acting on site \(i\).

I constructed an explicit unitary transformation giving

\[
H'=-\sum_{i=0}^{2}Z_iZ_{i+1}
   -X_1-X_2-X_3-Z_3.
\]

These two Hamiltonians:

- Have exactly the same spectrum, because they are unitarily related.
- Both have \(\eta=0\).
- Are not related merely by independent changes of basis at each site, a permutation of sites, or transposition.

The last claim has a simple certificate. Collect the magnitudes of the one-site fields. For \(H\), they are

\[
\{1,1,1,1\}.
\]

For \(H'\), they are

\[
\{0,1,1,\sqrt 2\}.
\]

Independent local changes of basis preserve those magnitudes, and permutations only rearrange them. The different multisets therefore distinguish the two presentations under those equivalences.

This is an instance of the Ising-duality issue discussed in the underlying paper, **Cotler, Penington, and Ranard’s “Locality from the Spectrum.”** That paper carefully distinguishes exceptional dual descriptions, genericity arguments, numerical evidence, and the assumptions needed for uniqueness. Its conclusions cannot simply be transferred to every small Hamiltonian. [arxiv.org](https://arxiv.org/html/1702.06142v2?utm_source=chatgpt.com)

The implication for the repository is precise:

> **Minimizing its particular nonlocality score cannot uniquely identify a local presentation, even in its own four-qubit setting.**

Additional assumptions or observables could exclude the alternative. That is exactly the information the present objective lacks.

There is also a narrower problem with the repository’s claim of a *strict* local minimum in every direction. Product unitaries preserve the number of sites on which each term acts, so there are flat directions. I checked these numerically as well. Sampling twelve random directions does not establish the absence of such directions.

### Its observer example needs one correction especially relevant to U0

Brick 21 reproduces some familiar quantum calculations. I obtained its \(1/12\) joint probability in the Frauchiger–Renner example, and its comparison of a coherent joint state with a corresponding mixture. [Cross-perspective implementation](https://github.com/MarcLJLee/scale-relationalism/blob/f2987b49459a5eaec91a8489691e8a5f8bbc1cdd/experiments/cross_perspective.py#L58-L103)

However, the code labels the reduced system state as the friend’s perspective. Those are different constructions.

For

\[
|\Psi\rangle=\frac{|0\rangle_S|0\rangle_F+
                         |1\rangle_S|1\rangle_F}{\sqrt2},
\]

discarding the friend’s record gives

\[
\rho_S=\tfrac12 I.
\]

Conditioning on the friend’s record instead gives

\[
\rho_{S\mid F=0}=|0\rangle\langle0|,
\qquad
\rho_{S\mid F=1}=|1\rangle\langle1|.
\]

The partial trace is a valid calculation. It does not, by itself, represent the participant’s situation after a particular recorded outcome.

For U0, this distinction matters enormously. **A calculation that omits a participant’s record cannot automatically be interpreted as an account of what is present to that participant.** Neither construction, by itself, tells us what the experience feels like.

### What to read

I would read:

1. [Brick 23: subsystem division](https://github.com/MarcLJLee/scale-relationalism/blob/f2987b49459a5eaec91a8489691e8a5f8bbc1cdd/story/brick_23.md), alongside its code.
2. [“Locality from the Spectrum,” especially §§2–4 and §7.5](https://arxiv.org/html/1702.06142v2).
3. [Brick 21: cross-perspective consistency](https://github.com/MarcLJLee/scale-relationalism/blob/f2987b49459a5eaec91a8489691e8a5f8bbc1cdd/story/brick_21.md), with the distinction between reduction and conditioning kept explicit.
4. [Brick 22’s correction of its earlier cosmological argument](https://github.com/MarcLJLee/scale-relationalism/blob/f2987b49459a5eaec91a8489691e8a5f8bbc1cdd/story/brick_22.md). It is a useful example of recognizing that a proposed derivation had assumed its conclusion.

**For U0:** retain the question of how a division is justified. Do not import the claim that locality has already uniquely supplied that division.

---

## 2. Memnosis: read the recent revisions, especially the translation work

This repository requires more care because it contains several stages of a developing project. Its recent notes explicitly qualify claims that remain in older documents.

The November transfer-algebra draft distinguishes a \(3\times3\times3\) address scheme from a mathematical tensor, and an inventory of candidate structures from verified laws. It also states that a universal threefold algebra and broad equivalences between different theories have not been established. [Current transfer-algebra draft](https://github.com/Memnosis/relationalitaet/blob/698522a8a2896a6cece1a241ce7f160946fcb128/forschung/tensor/PAPER_TRINITAERE_MEDIENORDNUNGEN_TRANSFERALGEBRA_2026-11-05.md#L16-L36)

Those revisions are part of the assessment. It would be unfair to quote only the earlier enthusiasm and ignore the later corrections.

### Its useful mathematical question is: what does a translation preserve?

Suppose two descriptions have operations

\[
f_A:A\to A',
\qquad
f_B:B\to B',
\]

with translations

\[
u:A\to B,
\qquad
v:A'\to B'.
\]

Then ask whether

\[
v\circ f_A=f_B\circ u
\]

on the stated domain.

In English: **does translating after the operation agree with operating after the translation?**

The draft also asks for explicit assumptions, losses, inverse conditions, and counterexamples. This is conventional structure-preserving mathematics, but it is a productive way to make broad comparisons answerable. [Transfer criterion and its limitations](https://github.com/Memnosis/relationalitaet/blob/698522a8a2896a6cece1a241ce7f160946fcb128/forschung/tensor/PAPER_TRINITAERE_MEDIENORDNUNGEN_TRANSFERALGEBRA_2026-11-05.md#L69-L110)

Your external-mark experiment already provides one instance: change the written mark and correspondingly change how it is read, and the resulting action is preserved.

The interesting next question would be harder:

> **Does a translation that preserved the old task still preserve what matters after a participant changes the question?**

For example, a timing record and a verbal account might agree perfectly about when “Who?” occurred. Once the performer says, “I sounded like a heckler,” the relevant distinction may concern delivery, intention, or satisfaction. The old translation has not thereby become false. Its domain of adequacy has become visible.

That is a useful connection to the participation prototype.

### Its higher-order example connects directly to your XOR starting point

The newer draft explicitly observes that XOR parity cannot be reconstructed from its pair projections.

Take

\[
R=\{(x,y,z)\in\{0,1\}^3:x\oplus y\oplus z=0\}.
\]

Every pair projection contains all four possible bit pairs. Consequently, the three pair projections are identical to those of the unconstrained set \(\{0,1\}^3\).

Yet the joint structures differ:

- One permits all eight triples.
- The other permits only the four even-parity triples.

**The pair reports lose the joint constraint.**

This gives U0 a useful distinction:

> A primitive cut may have two places. A system of relations need not be determined by its pairwise reports.

It does not require us to privilege three as a universal number. It requires us to check which arity of relation a proposed presentation preserves.

### An older information score demonstrates why the revision matters

An older manuscript proposes

\[
R_I(G)=\sum_{(u,v)\in E}w_{uv}I(u;v)
\]

and an emergence score

\[
E(G)=R_I(G)-\sum_v H(v).
\]

Independent finite checks gave:

| Distribution | Pairwise mutual information | Proposed emergence score, unit weights | Joint entropy |
|---|---:|---:|---:|
| Three independent fair bits | Zero for every pair | \(-3\) | 3 bits |
| Fair \(X,Y\), with \(Z=X\oplus Y\) | Zero for every pair | \(-3\) | 2 bits |
| Five copies of one fair bit, complete graph | One bit for every pair | \(+5\) | 1 bit |

The score misses the exact parity constraint, while repeated copies can inflate it. That is a reason not to reuse the older score as a general measure of emergence. [Older information-theory definitions](https://github.com/Memnosis/relationalitaet/blob/698522a8a2896a6cece1a241ce7f160946fcb128/information-relational.md#L119-L170)

Crucially, the newer paper already recognizes the parity issue. Our calculation corroborates that newer caution; it is not a criticism the current draft has simply ignored.

### What the code and observer work establish

The small typed-path algebra passed **all 24 of its tests**. It checks such things as addresses, compatible paths, composition, and return-path classifications. Its own documentation says that the substantive meanings of the field labels are outside that algebra. [Implementation](https://github.com/Memnosis/relationalitaet/blob/698522a8a2896a6cece1a241ce7f160946fcb128/forschung/tensor/algebra-claude/typalgebra.py) · [Tests](https://github.com/Memnosis/relationalitaet/blob/698522a8a2896a6cece1a241ce7f160946fcb128/forschung/tensor/algebra-claude/tests/test_typalgebra.py)

The later audit adds a particularly useful warning: checking that a path returns to an address is not the same as proving that a mathematical function is invertible. [Algebra audit](https://github.com/Memnosis/relationalitaet/blob/698522a8a2896a6cece1a241ce7f160946fcb128/forschung/tensor/algebra-claude/PAPER_ALGEBRA_SUCHMATRIZEN_3_KLASSEN_V0_1.md#L75-L83)

The observer draft proposes an action–prediction–feedback–revision loop and explicitly distinguishes technical observation from subjective experience. Its proposed numbers of observer roles and skills are architectural choices, not demonstrated consciousness thresholds. [Observer draft, especially §§6–9](https://github.com/Memnosis/relationalitaet/blob/698522a8a2896a6cece1a241ce7f160946fcb128/forschung/minimal-ki/beobachter-v0_1/PAPER.md#L68-L93)

**For U0:** keep the typed translations, explicit losses, and higher-order-relation questions. The recent drafts are substantially more useful than adopting the project’s entire organizing scheme.

---

## 3. MACHWERK: closely related to U0, with an extra requirement I would reject

MACHWERK describes itself as a formal meta-framework rather than a physical theory. Its central concern is when an interpretation can be reconstructed from an observable projection under an explicit context. The repository consists of mathematical prose in TeX and Markdown. [Repository scope](https://github.com/machwerk-formal-framework/machwerk-relational-physics/blob/9f678d20e4859466b3e0a623fef7065cc5fad1fa/README.md)

Its best criterion is familiar from U0:

\[
\Pi_C(u)=\Pi_C(v)
\Longrightarrow
S(u)=S(v).
\]

Here \(C\) is a context, \(\Pi_C\) produces a report, and \(S\) is the statement or question of interest.

This says that \(S\) does not distinguish cases that the report identifies. It is the appropriate condition for answering that question from the report.

### It deliberately demands something stronger

The repository distinguishes this **projection compatibility** from **physical admissibility**. For the latter, it additionally requires unique reconstruction of the underlying relational origin. This is an explicit choice in the framework. [The two conditions](https://github.com/machwerk-formal-framework/machwerk-relational-physics/blob/9f678d20e4859466b3e0a623fef7065cc5fad1fa/formal_core/examples/01_projection_admissibility.tex#L28-L55)

For U0, that extra demand would discard an important success.

Take

\[
U=\{0,1\}^2,\qquad
\Pi(x,z)=x,\qquad
S(x,z)=x.
\]

The report determines \(S\) exactly. It cannot determine \(z\), so it cannot reconstruct the entire input.

There is no failure concerning the question \(S\).

Your rehearsal example makes the same point more naturally. A record may settle whether the lean was delayed. It may leave the performer’s satisfaction unresolved. The second limitation does not invalidate the first answer.

This is where your formulation is more flexible:

> **We can know something about an encounter without knowing everything about it.**

Complete reconstruction is appropriate when complete reconstruction is the task. It should not become a universal admission requirement for meaningful statements.

### The formal core also needs repair

One claimed equivalent definition of the ambiguous domain \(m_3\) is

\[
u\in m_3
\iff
\exists u_1\ne u_2:\Pi(u_1)=\Pi(u_2).
\]

The right-hand side does not mention \(u\). Therefore, one collision anywhere places every input in \(m_3\). [Written definition](https://github.com/machwerk-formal-framework/machwerk-relational-physics/blob/9f678d20e4859466b3e0a623fef7065cc5fad1fa/m3_definition.tex#L24-L35)

For example,

\[
\Pi(a)=\Pi(b)=0,\qquad \Pi(c)=1.
\]

The ambiguous inputs are \(a,b\); \(c\) has a unique origin. The written formula nevertheless includes \(c\).

A suitable pointwise condition would be

\[
u\in m_3
\iff
\exists v\ne u:\Pi(v)=\Pi(u).
\]

The same file defines the domains as subsets of the source but then equates their union with the image \(\Pi(U)\). That also needs a consistent choice of types. These are repairable errors, but they matter for a project presented as a formal core. A Lean port would be useful precisely because it forces such choices to become explicit.

### I would not carry its Bell interpretation into U0

The Bell discussion says that standard Bell formulations assume distinct underlying states produce distinct observables. They do not require that injectivity. [Repository assertion](https://github.com/machwerk-formal-framework/machwerk-relational-physics/blob/9f678d20e4859466b3e0a623fef7065cc5fad1fa/formal_core/boundary_tests/bell_admissibility.tex#L28-L46)

For four binary outcomes,

\[
A_0B_0+A_0B_1+A_1B_0-A_1B_1
=
A_0(B_0+B_1)+A_1(B_0-B_1)
\]

is always \(+2\) or \(-2\). Distinct hidden states can repeat the same outcome assignment without affecting that calculation. Noninjectivity does not remove the relevant constraint. Bell’s original paper identifies locality as the essential issue in its formulation. [journals.aps.org](https://journals.aps.org/ppf/pdf/10.1103/PhysicsPhysiqueFizika.1.195?utm_source=chatgpt.com)

**For U0:** read the [minimal context example](https://github.com/machwerk-formal-framework/machwerk-relational-physics/blob/9f678d20e4859466b3e0a623fef7065cc5fad1fa/formal_core/examples/00_minimal_admissibility_test.md) and the projection-compatibility criterion. They offer a useful comparison. I would preserve U0’s question-relative notion of adequacy rather than adopt MACHWERK’s complete-reconstruction requirement.

---

## 4. Relational-Process-Physics: a graph illustration carrying unsupported physical claims

This is the smallest repository: a short README, a five-page paper, and a ZIP containing one 34-line Python script.

The paper starts with **Process, Distinction, and Composition**, then claims emergent geometry, singularity avoidance, black-hole unitarity, and suppression of vacuum energy. The primitive vocabulary resembles U0, but the paper already supplies graph states, discrete nodes, global update steps, and a composition rule. It does not derive those structures from a typed algebra of primitive difference. [Paper](https://github.com/ahorton1188/Relational-Process-Physics/blob/a693b65c37ba861b9f3a626a90353104935e149a/Emergent%20Spacetime%20and%20Unification%20via%20Discrete%20Relational%20Process%20Algebra.pdf)

### The simulation has a simple exact description

At each update, the code:

1. Connects old nodes that share a neighbor.
2. Adds one new node.
3. Connects that new node to one old node.

Starting from its complete seed graph, the result after every update is:

> **A complete graph on all older nodes, plus the newest node attached by one edge.**

This follows by induction. The closure step turns the previous clique-plus-leaf into a clique; the insertion step adds a fresh leaf.

Thus, after an update with \(N\) total nodes,

\[
E(N)=\binom{N-1}{2}+1,
\]

and, for \(N\ge3\), the graph diameter remains two.

The default run produces edge counts

\[
6\rightarrow7\rightarrow11\rightarrow16\rightarrow22\rightarrow29.
\]

The invariant also held in checks across four seed sizes. [Simulation archive; the same code appears on the paper’s final pages](https://github.com/ahorton1188/Relational-Process-Physics/blob/a693b65c37ba861b9f3a626a90353104935e149a/Emergent%20Spacetime%20and%20Unification%20via%20Discrete%20Relational%20Process%20Algebra.zip)

This is growing cardinality within an elementary graph family. It supplies no evidence for the claimed emergence of a differentiated three-dimensional geometry.

The implementation contains no quantum amplitudes, unitary evolution, curvature, energy functional, or calculation of a cosmological residual. Those claims remain proposals external to the simulation.

### A useful U0 counterexample is hiding in the update rule

Apply the closure-and-insertion rule to either:

- A three-node path \(0-1-2\).
- A triangle on the same nodes.

With the same insertion choices, both become the identical triangle with an attached new leaf.

So the rule can **add a node while erasing a distinction between prior graph states**.

This is a clean example of something worth retaining:

> Increasing the number of relations does not establish preservation of the distinctions that were already present.

That is a result about this update rule, not a theorem against all growing graph models or possible quantum extensions.

**For U0:** this repository merits a short note and a link. I would not devote another research round to its physical claims without a substantially stronger formal model.

---

## 5. What these four change about my view of U0

They strengthen three distinctions that should remain explicit in your program.

### A. Adequacy is relative to a question

MACHWERK makes the temptation especially clear: require a complete underlying reconstruction before admitting an interpretation.

Your work already provides a better starting point for participation:

\[
\text{adequate for this question}
\]

can hold while

\[
\text{adequate for every question}
\]

fails.

That permits first-person testimony to contribute something positive. The performer’s account can reveal a distinction absent from the timing sheet without invalidating everything the sheet captured.

It also allows the quiet “I am” to remain outside a comparison until a comparison has actually been introduced. Nothing requires assigning a numerical zero merely because a formalism has a zero available.

### B. The choice of parts deserves scrutiny

Scale-Relationalism supplies the strongest new lead.

A model may say that everything is relational while silently fixing:

- Which parts exist.
- Which interactions count as local.
- Which degrees of freedom belong to an observer.
- Which transformations count as changes of description.
- Which records belong to the same participant over time.

Those choices can sometimes be constrained by mathematics. The four-qubit example also shows why the constraints need not identify a unique answer.

For U0, the question is not limited to quantum tensor factors. It can be asked in the rehearsal:

**What warrants treating these two utterances as revisions by the same participant, these two recordings as presentations of the same take, or these two judgments as answers to the same question?**

An identifier in a data structure can stipulate that connection. A richer model should also make room for the evidence, agreements, and revisions by which participants maintain or challenge it.

### C. A translation can succeed without carrying the whole encounter

Memnosis’s recent work provides a useful language for this.

You and your twin may establish enough correspondence to recognize the joke together. That need not imply an invertible map between your entire experiences.

Likewise, understanding an objection is different from agreeing with it; preserving an action is different from preserving its significance; and preserving a reported distinction is different from establishing identical phenomenal character.

Those are not reasons to abandon formalization. **They are distinctions the formalization should preserve.**

## How I would use this in the Codex prompt we already wrote

I would keep the current participation investigation and add three requirements:

1. **State the supplied division.** Identify which participants, records, questions, and continuity assumptions the finite model takes as given.
2. **State what each translation preserves.** A successful timing translation must not silently become a translation of satisfaction, intention, or felt experience.
3. **Include a competing description.** If two representations satisfy the chosen criterion, preserve that ambiguity unless an additional participant contribution or observable distinguishes them.

I would also add the parity example as a small reference case: pairwise reports can agree completely while a joint constraint differs. That helps prevent the binary primitive from turning into an unsupported assumption that all relational structure is pairwise.

This would sharpen the existing prompt without starting another large campaign.

---

## Verification and limits of this review

The reviewed commits were:

| Repository | Commit |
|---|---|
| MACHWERK | `9f678d20e485` |
| Relational-Process-Physics | `a693b65c37ba` |
| Memnosis / relationalitaet | `698522a8a289` |
| Scale-Relationalism | `f2987b49459a` |

The links above are pinned to those versions.

The checks included the graph simulation and its invariant, Memnosis’s 24-test typed-path suite and finite information examples, Scale-Relationalism’s selected quantum and optimization calculations, and independent mathematical counterexamples. I did not rerun every experiment or the large Memnosis research archive. The numerical checks used the available Python environment rather than reproducing every repository’s exact dependency stack. No repositories were modified.

**My recommendation is to keep three things: question-relative adequacy, translations with explicit losses, and the problem of justifying the division into participants and systems.** These are substantial enough to work on now. The open issue of felt presence remains central: the next mathematical result should help a participant’s contribution change what the model can meaningfully ask, while keeping clear what that result leaves unresolved about the experience itself.