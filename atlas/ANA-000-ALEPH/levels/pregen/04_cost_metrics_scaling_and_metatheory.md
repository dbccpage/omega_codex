# 04 — Cost Metrics, Simplicial Scaling, Non-Forcing, and Metatheoretic Boundaries (Transcripts 01–03)

<!-- markdownlint-configure-file { "MD013": false } -->

**AuthorityEffect:** None.  
**Sources Integrated:** Condensed audio discussions `01` (`../docs/pre_genesis_sources_and_listed_history.md#52-track-01--structure-from-an-external-obstruction`, historical path, not in current tree), `02` (`../docs/pre_genesis_sources_and_listed_history.md#53-track-02--self-assembly-against-a-metatheoretic-cost-account`, historical path, not in current tree), and `03` (`../docs/pre_genesis_sources_and_listed_history.md#54-track-03--irreflexivity-the-effectual-outside-and-choice-cost`, historical path, not in current tree); `../../../../../fm/lean/AnomalonCosmos/Genesis/19L57G1/PresentationRelativity.lean` (historical path, retired/not in current tree).

---

## 1. Minimum Corrective Augmentation: Why 1 Item Fails and 2 Items Succeed

When the external caller supplies two inscriptions—such as `<a>` and `<ab>`—into a regime with no judgment forms or instances, they suffer from observational collapse ([Chapter 01](01_containerless_ground_and_grammar.md#22-challenge-1-supply_no_op-and-observational-collapse)). If the external caller issues a requirement to make the pair internally separable, what is the **minimum corrective augmentation**? (Transcript 01)

1. **Why 1 item fails:** A single-item modification fails for one of two structural reasons:
   - It fails to attach because no underlying judgment form or slot exists to receive it; or
   - If it is a uniform all-tuples rule without an instance, it applies equally to every datum (`<a>` and `<ab>` receive the exact same status), leaving the pair just as collapsed as before (`collapsed_of_no_insts`).
2. **Why 2 items succeed inside that repair language:** Transcript 01 sets the minimum corrective augmentation at **two items** for this declared repair language: one item to introduce a new property (a judgment form / observation column), and a second item to assign that property asymmetrically to one instance rather than the other (a yes-or-no flag distinguishing `<a>` from `<ab>`). That count is not an absolute minimum cost of obtaining a distinction in every language. The lex cost `(2, 1)` named on the declared `R2L` task in [`../paper.md`](../../paper.md) is a minimum under that task's lexicographic cost policy, not a minimum of distinction as such.

---

## 2. Cost Metrics $\mu_1$ vs. $\mu_2$

To select a minimal corrective augmentation among competing repairs, the derivation compares two declared cost measures (Transcript 01; Transcript 02):

| Cost Measure | Definition | Outcome | Structural Consequence |
| --- | --- | --- | --- |
| **$\mu_1$ (standard metric)** | Counts raw number of added items (rule headcount). | **Countably infinite tie class** | A two-item unary mark, a binary link, a self-loop, and a high-arity construction can all tie at cost $2$; counting items alone does not select a unique structure. |
| **$\mu_2$ (refined metric)** | Counts added items **plus** the sum of new form arities (input slot counts). | **Unique unary mark up to isomorphism** | Penalizing higher arity isolates the 1-slot unary mark (arity $1$) as the cheapest separating structure up to relabeling. |

In Transcript 02's debate, Host B compares $\mu_2$'s arity penalty to a least-action or minimal-energy budget, whereas Host A stresses that $\mu_2$ is an externally written budget declaration: without an explicit arity penalty, $\mu_1$ leaves infinitely many tied repairs.

---

## 3. The `2-Rule` and Finite Pair-Separation Closure

Once an active obstruction triggers structure creation, the system iterates under a **two-rule (`2-rule`)** paired with a **pair-separation closure policy** (Transcript 01; Transcript 02):

- **How the `2-rule` operates:** Whenever the regime faces an unresolved obstruction between two items (a gap not separable at the current level), it faces a binary repair path: either resolve the gap using existing structural lines on the current level, or—when no existing predicate separates them—introduce a new observation column / structural dimension to split them.
- **Pair-separation closure and $N(N-1)/2$ bound:** Under the declared pair-separation policy, the system scans a fixed finite set of $N$ entered data points and reissues separation requirements on any still-collapsed pair. At most $\binom{N}{2} = N(N-1)/2$ unordered pairs exist among those $N$ points. Define the unresolved-pair count externally by $U_n = \#\{\{x,y\} : x \neq y,\ x \approx_n y\}$. If every successful repair preserves earlier separations and satisfies $U_{n+1} < U_n$, termination follows within that bound. Without preservation, a later repair can forget a distinction already made, $U_n$ need not fall, and the process can cycle. The bound is not a termination law for an unbounded or forgetful repair language.
- **Fixed-point quiescence:** Once all $\binom{N}{2}$ pairs are separated, no active requirement remains. Having no endogenous demand generator, the regime returns to total stasis—described in Transcript 01 as a "sleeping filing clerk" who stops the moment every paper has a distinct folder, and in Transcript 02 as a "wound-up clock" whose spring unwinds when external supply stops.
- **Automated run bounds and the unresolved horizon:**
  - In the Python experiments discussed in Transcript 01, automated pre-expansion guards were set at **`1,200` nodes** and **`3,000` nodes** to cap runaway expansion.
  - **Closed-system baselines** (no new external supply after initialization) terminated in **`1` to `3` rounds**.
  - Under the **external continuation policy**—where the outside caller injects fresh opaque tokens whenever a fixed point is reached—runs were pushed up to **`15` transition steps**, generating quotient trees spanning thousands of nodes.
  - Behavior beyond the tested finite step bounds remains **explicitly unresolved** (Transcript 01).

---

## 4. Ladder Invariant, Simplicial Scaling, and the Non-Forcing Countermodel

Across Transcripts 01, 02, and 03, the same obstruction pattern—a **complete unfilled boundary** (Transcript 01) or **unfilled parallel boundary** (Transcript 02; Transcript 03)—recurs across dimensions, forming the **ladder invariant** (or ladder of structure):

1. **0D $\to$ 1D:** Two collapsed $0$-dimensional points (dots) form an unfilled $0$-boundary; a $1$-cell (edge) connects and separates them.
2. **1D $\to$ 2D:** Three $1$-cells arranged in a closed triangle frame (Transcript 01), or four $1$-cells forming a square boundary (Transcript 03), enclose an absent interior; a $2$-cell (face) fills the frame.
3. **2D $\to$ 3D:** Four triangular $2$-cells forming a hollow tetrahedron ($K_4$ demonstration complex in Transcript 01 & Transcript 02), or $2$-dimensional faces forming a hollow cube (Transcript 03), enclose an unfilled $3$-volume; a $3$-cell fills the shell.
4. **Topological invariants recognized post-hoc:** On the resulting complex, the hosts note alternating vertex/edge/face/cell counts (Euler characteristic) and the simplicial boundary identity $d^2 = 0$ (boundary of a boundary vanishes) (Transcript 02).

### The Non-Forcing Countermodel (Critical Qualification)

Both Transcript 01 and Transcript 02 insist on a hard caveat against reading geometric necessity into the ladder: higher-cell filling enters by external declaration and is never forced (Transcript 01), or as Transcript 02 quotes the derivation: **"Nothing higher is forced."**

- A complete unfilled boundary is an obstruction only relative to an external declaration; the higher-dimensional cell does not materialize automatically from the lower-dimensional graph.
- In Transcript 02, the grown internal state contains **no $2$-cell data at all** on its own: every higher cell ($2$-cell triangle, $3$-cell tetrahedron) enters only by an explicit external declaration, and even the integer orientation conventions of the simplicial boundary operator (one sign convention vs. its opposite, both yielding $d^2 = 0$) are separately declared by the host rather than forced by the underlying graph.
- The Lean 4 development includes an explicit **non-forcing countermodel** demonstrating that declarations carry substantive external content and that boundaries do not fill themselves (Transcript 01; Transcript 02).

---

## 5. Emergence vs. Metatheoretic Cost Accounting (Transcript 02)

Audio Transcript 02 stages a direct debate between two readings of the Greenfield Derivation:

- **Autonomous-assembly reading (Host B):** Views the seed `<>` plus the `2-rule`, $\mu_2$, and the ladder invariant as demonstrating how graphs, boundaries, and topological invariants can be systematically assembled from a minimal starting mark once provoked by external challenges.
- **Metatheoretic cost-accounting reading (Host A):** Treats the seed `<>` as **plotted dirt rather than DNA**: unlike an oak seed carrying instructions to metabolize water and sunlight, `<>` contains zero step logic, zero metrics, and zero drivers. Every capability carries an explicit **metatheoretic cost bill**:
  - A persistent logical carrier costs a declared state shape;
  - A single-valued transition step costs an invariance principle;
  - Unique minimal separation costs the $\mu_2$ arity-sum budget;
  - Higher-dimensional fillings and boundary orientations cost explicit host declarations.

### Lean 4 Refusals of Backward Physical and Quantum Projections

Transcript 02 records that when the derivation authors attempted to map internal obstructions directly onto physical or quantum-mechanical frameworks, the Lean 4 checker refused every ungrounded projection:

- **Refused targets:** Phase-fiber interference, LGGR holonomy curvature obstructions, and CPTP trace-norm defects.
- **Reason for refusal:** The discrete finite system contains integers and finite graphs—no density operators, quantum channels, or continuous manifolds. Transcript 02 invokes the source rule that identity claims are keyed to the laws actually checked in the formal system, not to structural resemblance.

---

## 6. Effectual Outside Dichotomy and Scope of "No Outside"

In Transcript 03, the relationship between the external metatheory and the internal kernel is governed by the **effectual outside dichotomy**:

> **"Whatever changes an operational result already differs inside the represented support."**

- **Basketball referee analogy (Transcript 03):** While play runs uninterrupted, a referee appears external to the players and ball. The moment the referee blows the whistle and alters ball position or play state, "its outsideness has entered the books": the effect of the rule now resides inside the represented operational record. Conversely, anything that alters no operational result carries no operational authority in the kernel.
- **Scope check on `absolute_no_outside_unformulable`:** The condensed record of track 03 (§5.4 (`../docs/pre_genesis_sources_and_listed_history.md#54-track-03--irreflexivity-the-effectual-outside-and-choice-cost`, historical path, not in current tree)) reports the label `absolute_no_outside_unformulable` for the claim that an absolute external vantage is unformulable inside the calculus. In the verified Lean source `PresentationRelativity.lean` (historical path, retired/not in current tree) (lines 57–58), the module explicitly states: *"The module does not turn `ABSOLUTE_NO_OUTSIDE_UNFORMULABLE` into a theorem that an absolute outside is either present or absent."* Accordingly, `absolute_no_outside_unformulable` is recorded here as a **transcript-reported label** whose strong metaphysical reading is expressly excluded by `PresentationRelativity.lean`'s scope header.

---

## 7. Successive-State Time and Conjecture F1

Transcript 03 closes by examining whether **time** (a successive-state transition model with a current state and a unique next state) emerges from static obstruction resolution:

1. **Three unearned conditions for successive-state time:** Lean 4 analysis shows that static logic and 3D cell geometry derive **none** of the three components needed for a flow of time:
   - A **persistent carrier** enduring from moment to moment;
   - A **single-valued next function** selecting one definite successor state;
   - An **individuating order** separating before from after.
   All three must be externally declared.
2. **Determinism against invariance (symmetry breaking):** Standing in a completely symmetric desert gives no internal reason to step north rather than south. Moving from static symmetry to an oriented next-state transition requires an external **symmetry-breaking choice**.
3. **Conjecture F1 (choice-cost conservation):** Transcript 03 presents **Conjecture F1**, which states that reaching an oriented difference requires spending at least **one irreducible external symmetry-breaking act (choice) per broken symmetry generator**. Every orientation and every temporal transition carries a metatheoretic choice toll. (As its name indicates, F1 is flagged as a conjecture in Transcript 03, not an unconditionally verified Lean theorem.)

---

## 8. Claim-Hygiene Summary

1. **What this chapter supports:** A faithful synthesis of Transcripts 01–03 covering 1- vs. 2-item corrective augmentation inside the declared repair language, $\mu_1$ infinite ties vs. $\mu_2$ arity-weighted uniqueness under that declared cost policy, the `2-rule`, and an $N(N-1)/2$ bound when the population is finite and repairs strictly decrease the unresolved-pair count (`1–3` round closed baselines, `1,200`/`3,000` guards, `15`-step continuation trees), the simplicial ladder and non-forcing countermodel, Lean 4 refusals of backward QM/holonomy/CPTP projections, the effectual outside dichotomy, and the three unearned conditions of successive-state time plus Conjecture F1.
2. **What it does not support:** Treating `absolute_no_outside_unformulable` as a mechanized theorem (`PresentationRelativity.lean` line 57 explicitly excludes it), treating Conjecture F1 as established, or claiming unbounded behavior beyond the tested finite step depth.
3. **Narrowest defensible claim:** Under `AuthorityEffect: None`, every step of structural complexity in `19L57G1`—cost metric selection, higher-cell filling, boundary orientation, persistent carrier, and successor ordering—requires explicit external declaration or choice rather than emerging autonomously from `<>`.
4. **Next test needed:** Examine how decision memory, citation order, and write-authority boundaries operate on finite histories in [Chapter 05](05_decision_memory_authority_and_handoff.md).

---

[Previous: Chapter 03 — Primitive Difference, Cut, and Non-Transitivity](03_primitive_difference_cut_and_non_transitivity.md) · [Index](README.md) · [Next: Chapter 05 — Decision Memory, Authority Boundaries, and Cosmos Handoff](05_decision_memory_authority_and_handoff.md)
