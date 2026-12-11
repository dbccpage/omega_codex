# ANA-001 — `S(n)` Definition, Review Corrections, and Applications

**AuthorityEffect:** None.  
**Review Basis:** Main commit `370f215ab3a57705c43fc4b6fc60e21d65e5dc09` (source review only; no Lean rebuild was executed for this note; corresponding file paths and declaration names verified on local checkout).  
**Primary Companion Files:** [`paper.md`](../paper.md) · [`ANA-001_Sn.md`](ANA-001_Sn.md) · [`paper_claim_ledger.md`](../paper_claim_ledger.md) · [`dag/derivations/05_mssn_sn/README.md`](../../../../../dag/derivations/05_mssn_sn/README.md)

This note integrates the broader mathematical formulation of `S(n)`, five corrections to an earlier review (which conflated stage index, report capacity, alphabet size, and expression length), concrete mathematical/physics/agentic applications, source-version drift notes across `ANA-001-SN`, and the specification for the next mathematical slice.

---

## 1. What the Current Sources Call `S(n)`

`S(n)` is an **obstruction-guided development of presentations**:

- At each stage, a specified demand is tested against the available distinctions and operations.
- A lawful repair or extension must meet that demand while preserving the prior commitments required by the stated `Terms`.
- Minimality concerns the permitted alternatives and a declared resource measure; a numerical function measuring least extension cost can then be attached to this development.

Both [`ANA-001_Sn.md` §1](ANA-001_Sn.md#1-what-sn-means-here) and [`dag/derivations/05_mssn_sn/README.md`](../../../../../dag/derivations/05_mssn_sn/README.md) support a stage-indexed presentation tower with associated measurements while recording that historical stage labels have not yet been matched to a single canonical numerical sequence of forced glyph costs.

### Chapter Assignments (`ANA-000`–`ANA-002`)

| Identifier | Current Role | Primary Source |
| --- | --- | --- |
| `ANA-000` | Pre-Genesis and what supplies the initial interfaces and `Terms` | [`../../ANA-000-PREGEN/paper.md`](../../ANA-000-PREGEN/paper.md) |
| `ANA-001` | `S(n)`: reporting demands, capacity, lawful extensions, counting, and arithmetic constructions | [`../paper.md`](../paper.md) |
| `ANA-002` | `MSS-N`: the separately organized 101-row specification atlas | [`../../ANA-002-MSSN/paper.md`](../../ANA-002-MSSN/paper.md) |

### Fixed Notation

To keep objects separate across levels, distinguish:

$$P_n = \text{presentation at stage } n,$$

$$g_n = \text{number of available glyph types at that stage},$$

$$\delta_n = \text{number of new glyph types introduced by a particular extension}.$$

When glyphs are retained across a step,

$$g_{n+1} = g_n + \delta_n.$$

A stage $P_n$ carries its grammar, operations, readout, and retained commitments; its glyph count $g_n$ is one measurement of $P_n$. If a convention writes $S(n) = g(P_n)$ for numerical glyph stock, the presentations themselves must keep a separate symbol ($P_n$), and every formula must specify whether it concerns the presentation, its total stock, its latest increment, or the length of its expressions.

---

## 2. Five Corrections to the Earlier `S(n)` Review

### A. Its unary–binary comparison changes the resource being counted

Comparing $S_{\mathrm{unary}}(n) = n$ with $S_{\mathrm{binary}}(n) = \lceil \log_2 n \rceil$ conflates different questions and cost measures:

| Question | Resource Being Minimized | Appropriate Result |
| --- | --- | --- |
| Distinguish $n$ answers using one glyph per answer | Alphabet size | At least $n$ glyph types (`g1_exact_threshold`) |
| Distinguish $n$ answers using fixed-width binary words | Number of bit positions | At least $\lceil \log_2 n \rceil$ positions for $n \ge 1$ |
| Distinguish arbitrarily many answers using longer delimited words | Alphabet size | A fixed two-glyph alphabet suffices for the supplied encoders |

The alphabet in row 2 still has two glyph types; $\lceil \log_2 n \rceil$ counts word length, not glyph types. In [`SnArithmetic.lean`](../lean4/SnArithmetic.lean) (`g3_binary_width_lower_bound`),

$$2^L < n \implies \text{no injective encoding } \operatorname{Fin}(n) \to (\operatorname{Fin}(L) \to \mathrm{Bool}),$$

which is a lower bound; establishing an attained optimum requires also supplying $n$ distinct words at the first adequate width. Conversely, [`Anomalon.lean`](../../../../../experiments/0_u0_u1_genesis_results/0_jeremys_insanity/cosmos/Anomalon.lean) (`listRep_injective`, `one_glyph_words_exceed_identity_capacity`) shows that a single glyph with distinguishable finite lengths ($a, aa, aaa$) yields an injective report map while violating `HasCapacity id`. A minimum depends on the grammar, the reader, and the resource being charged; one sequence does not refute the other.

### B. The cost-one theorem establishes one transition

In [`SnArithmetic.lean`](../lean4/SnArithmetic.lean) (`ch03_counting_forces_minimal_lift`), one step has

$$g_{\mathrm{old}} = n + 1, \qquad \text{demand} = \text{distinguish } n + 2 \text{ inputs},$$

and establishes within its declared `HasCapacity id` / `LawfulLift` class that

$$\delta_{\min} = 1, \qquad g_{\mathrm{new}} = n + 2.$$

That single-step result does not by itself assemble a single global cumulative profile $S_{\mathrm{Ch03}}(n+1) = n+1$; doing so requires fixing an indexing convention, an initial stage, and coherent transition assembly. Likewise, `repCount_tower` ($\operatorname{repCount}(\operatorname{tower}(n)) = n$) characterizes the consecutive preserved repertoire and does not minimize encodings across arbitrary grammars.

### C. Minimization must fix the actual starting presentation

Quantifying existentially over both $S$ and $S'$ subject only to $S.g = n$ allows swapping out the obstructed starting report for a different report with the same numeric budget. Consider the finite 3-case task recovering $\nu$ while preserving the old report $q$:

| Case | Old Report $q$ | Required Answer $\nu$ |
| --- | --- | --- |
| $a$ | $0$ | $0$ |
| $b$ | $1$ | $0$ |
| $c$ | $1$ | $1$ |

- From the actual $q$ (two realized values), any refinement preserving $q$ keeps $a$ separate from $\{b, c\}$ and resolving $\nu$ must split $b$ from $c$, requiring three realized values (added slot cost `1`).
- If minimization may pick a fresh budget-`2` starting presentation, choosing $q_{\mathrm{start}} = \nu$ removes the obstruction before lifting, making the identity lift cost `0`.

Similarly, replacing a discrimination condition by $S'.g \ge n$ is inadequate because a large alphabet paired with a constant report distinguishes nothing; budget counts connect to discrimination only under an explicit capacity policy.

### D. Zero glyph cost can accompany new report information

In [`Anomalon.lean`](../../../../../experiments/0_u0_u1_genesis_results/0_jeremys_insanity/cosmos/Anomalon.lean), `zeroCost_can_gain_report_information` keeps $g = 2$ and $E = \mathrm{Bool}$ while changing $q(x) = \mathrm{false}$ to $q'(x) = x$, preserving the old constant report via a forgetting map and resolving a task the old report failed:

$$\boxed{\text{zero added glyphs does not imply zero new report information}.}$$

New glyphs, new report distinctions, and new observation procedures/tools cannot be conflated into one unit; the glyph ledger does not price a new observation procedure when the output alphabet size is unchanged.

### E. A numerical sequence is underdetermined, not ruled out mathematically

Current sources do not single out one sequence independent of policy choices, yet once the initial presentation, demands, permitted operations, and cost measure are fixed, a numerical sequence is well-defined (and fixed parameters may be suppressed in notation). The open point is which parameter choices are forced by prior stages: [`tfq_0510_sn_two_boxed_laws.md`](../../../../../dag/derivations/05_mssn_sn/tfq_0510_sn_two_boxed_laws.md) treats the two boxed governing laws as design requirements taking continuation requests and response grammars as inputs, with no general enforcing Lean statement or checker yet.

---

## 3. Two-Layer General Formulation

### The Local Report Problem

For a given task, supply $q : X \to E$ and $\nu : X \to Y$ on a comparison domain $X$ whose provenance is part of the `Terms` (later stages switching domains must supply the corresponding transport maps). Define adequacy and witnessed obstruction by:

$$\operatorname{Adequate}(q, \nu) \iff \forall x, y,\; q(x) = q(y) \implies \nu(x) = \nu(y),$$

$$\operatorname{Obs}(q, \nu) \iff \exists x, y,\; q(x) = q(y) \land \nu(x) \neq \nu(y),$$

matching `Obstruction` and `Resolves` in [`SnArithmetic.lean`](../lean4/SnArithmetic.lean). A refinement $q' : X \to E'$ preserves $q$ when there exists $p$ with $q = p \circ q'$, and resolves $\nu$ when $\nu$ is constant on every $q'$-fiber. Constructively, the equality-kernel quotient serves as the realized-report interface; total decoders on unused elements of an oversized codomain remain a separate obligation ([`ANA-001_Sn.md` §8](ANA-001_Sn.md#8-report-boundaries-and-factorization)).

### The Associated Minimum

Fix the starting presentation $P$, demand $\nu$, permitted response class $\mathcal A$, and cost $c : \mathcal A \to \mathbb N$, and define in $\mathbb N \cup \{\infty\}$ (with $\inf \varnothing = \infty$):

$$\boxed{m_{\mathcal A, c}(P, \nu) = \inf \left\{ c(L) : L : P \rightsquigarrow P',\; L \in \mathcal A,\; P' \text{ resolves } \nu \right\}.}$$

| Value | Required Evidence |
| --- | --- |
| $0$ | An admissible resolving response of cost $0$ |
| $k > 0$ | A resolving response of cost $k$ plus a proof that every admissible resolving response has cost $\ge k$ |
| $\infty$ | A proof that no admissible resolving response exists |

Exhausting a finite search budget without finding a witness establishes none of these three values; operationally, *unresolved within budget* stays a distinct status. This aligns with `EvolutionStep` (`eliminate`, `minimalLift`, `stuck`) in [`Anomalon.lean`](../../../../../experiments/0_u0_u1_genesis_results/0_jeremys_insanity/cosmos/Anomalon.lean). Attaching $n \mapsto m_{\mathcal A_n, c}(P_n, \nu_n)$ gives the local step profile, whereas minimizing total cost across complete permitted paths is a distinct path-level problem because equal immediate costs can lead to unequal downstream costs ([`ANA-001_Sn.md` §8](ANA-001_Sn.md#8-report-boundaries-and-factorization)).

---

## 4. Mathematical Applications

1. **Graph coloring for pairwise separation:** When a demand specifies pairs $D(x, y) \implies q(x) \neq q(y)$ (for finite symmetric, irreflexive $D$), a valid finite report is a proper coloring and the minimum width is the chromatic number. [`Anomalon.lean`](../../../../../experiments/0_u0_u1_genesis_results/0_jeremys_insanity/cosmos/Anomalon.lean) establishes `faithful_iff_proper`, `single_edge_minimum_two` (width `2`), and `c5_minimum_three` (a 5-cycle needs only `3` report values, showing that case count alone loses demand structure).
2. **Coarsest canonical refinement:** For finite $X$, $q^\star(x) = (q(x), \nu(x))$ preserves $q$ and resolves $\nu$. For any $r$ with $q = f \circ r$ and $\nu = g \circ r$, $q^\star = (f, g) \circ r$, forcing $|\operatorname{im} r| \ge |\operatorname{im}(q, \nu)|$. In the 3-case example $(a, b, c)$ above, $(q, \nu)$ takes `3` values and attains the bound, while actually obtaining $\nu(x)$ from an instrument or computation remains an operational obligation.
3. **Structural minimality on the arithmetic ladder:** The ladder $\mathbb N \to \mathbb Z \to \mathbb Z[i] \to \mathbb Q(i)$ ([`ANA-001_Sn.md` §6](ANA-001_Sn.md#6-arithmetic-extensions-driven-by-specific-demands)) adjoins solutions to $a + x = b$, $x^2 + 1 = 0$, and $a \cdot z = b$ ($a \neq 0$) with characterizing extension maps in their comparison classes. Because all four carriers admit finite-word encodings over fixed alphabets, their algebraic distinctions persist even at zero fresh-glyph cost.

---

## 5. Physics Application: Observability and Required Measurements

In [`tfq_0526_sn_e20_observer_completion.md`](../../../../../dag/derivations/05_mssn_sn/tfq_0526_sn_e20_observer_completion.md) (E20), take $V = \mathbb Q^3$, $q(x_1, x_2, x_3) = x_1$, and $I(x) = x_1 + x_2 + x_3$. The states $x = (0,0,0)$ and $y = (0,1,0)$ satisfy $q(x) = q(y) = 0$ while $I(x) = 0 \neq 1 = I(y)$. Adjoining $q'(x) = (x_1, I(x))$ preserves $q$ and resolves $I$; under linear scalar-coordinate cost, `1` coordinate is necessary and sufficient. More generally,

$$\ker(V/B \to W/q(B)) \cong K / (K \cap B), \qquad K = \ker q,$$

separating measurement-blind directions from directions already equated modulo $B$. E20 is recorded as a written mathematical example with no Lean or Rust verification in that strand; physical applications must additionally supply the link between mathematical readouts and physical instruments (including noise/resolution terms).

---

## 6. Agentic AI Application: Task-Relative Observability and Justified Interface Extension

Suppose an agent issues a database write and receives `Timeout` in both scenarios: (1) committed with lost reply vs. (2) never committed. Every deterministic post-processing function satisfies $q(x) = q(y) \implies h(q(x)) = h(q(y))$, so re-prompting or re-parsing `Timeout` cannot separate the two histories ([`ANA-001_Sn.md` §8](ANA-001_Sn.md#8-report-boundaries-and-factorization)). Repair requires querying a distinguishing transaction record even if the output type remains Boolean. Three engineering consequences follow:

1. **Separate computational difficulty from missing information:** More search/compute helps only when the existing report already separates the required answers; a witnessed collision requires changing observations or revising the task.
2. **Evaluate an ensemble by its joint report:** Given agents with reports $q_1, \dots, q_m$, form $q_{\mathrm{joint}}(x) = (q_1(x), \dots, q_m(x))$; the ensemble resolves $\nu$ iff $\nu$ is constant on $q_{\mathrm{joint}}$-fibers, so redundant agents add headcount without refining fibers.
3. **Certify preservation across tool or schema changes** ([`tfq_0519_sn_protected_answer_transport.md`](../../../../../dag/derivations/05_mssn_sn/tfq_0519_sn_protected_answer_transport.md)), keeping glyph, observation, memory, runtime, and tool costs distinct:

| Claim | Required Evidence |
| --- | --- |
| Old records remain recoverable | Recovery map on the old image |
| Protected old answers remain correct | Compatibility of the answer maps |
| New demand is resolved | Adequacy or a resolving witness |
| Later operations preserve behavior | Compatibility of transition maps |

---

## 7. Source-Version Drift and Next Mathematical Slice

### Recorded Source-Version Discrepancies

1. **Suite generation alignment:** [`../paper.md`](../paper.md), [`ANA-001_Sn.md`](ANA-001_Sn.md), and the header of [`../lean4/SnArithmetic.lean`](../lean4/SnArithmetic.lean) assign `ANA-001` to `S(n)`. The integrated library is pinned to `leanprover/lean4:v4.35.0`. Under all four first-admission terms, `first_four_terms_force_second_distinct_report` forces two distinct reports `r1 ≠ r0`, with the retained report still labelled `cZero` and the renewed report labelled `cOne`. The one-element carrier `cm_fa_drop_report_only_singleton` fails only the report term; retain, distinct, and renew hold. The empty carrier `cm_fa_drop_report_empty` fails both the report term and the renew term. `cm_fa_drop_retain_external` fails only retain and does not state that `T_report` of the empty carrier equals itself. `cm_fa_drop_distinct_rebind` and `cm_fa_drop_renew_one_shot` each fail only that one term on a one-element carrier. Those names are theorems in [`../lean4/SnArithmetic.lean`](../lean4/SnArithmetic.lean).
2. **Analytic-content boundary:** [`../lean4/MirrorWitnessTransport.lean`](../lean4/MirrorWitnessTransport.lean) explicitly makes no analytic GRH claim. By contrast, [`../paper.md` §7](../paper.md#7-a-signed-prime-sum-at-modulus-one) (and [`signed_sum_audit.md`](signed_sum_audit.md)) is a separate classical analytic appendix invoking an imported critical-line result (not derived from `S(n)`, using Mathlib/`Classical.choice` outside the `Init`-only `S(n)` scope, and unaudited in this note).

### Next Mathematical Slice to Demand

1. **Fix notation across `ANA-001`:** Distinguish $P_n$, $g_n$, $\delta_n$, and $m_{\mathcal A, c}$ explicitly. The `SnArithmetic.lean` header already assigns `ANA-001` to `S(n)` on `leanprover/lean4:v4.35.0`.
2. **Define a certified demand-response record:** Starting presentation, demand, permitted responses, preservation terms, resolving witness, and lower-bound certificate.
3. **Connect each obstruction to its own repair:** Supply transport from the actually obstructed presentation to the repaired canonical presentation (`Q-02`).
4. **Assemble a finite multi-stage development:** Track domain changes, demand transport, and retained obligations across steps (`Q-03`, [`ANA-001_Sn.md` §11](ANA-001_Sn.md#11-next-questions-to-settle)), targeting the certified local optimality statement:

$$\boxed{\text{This obstruction, at this presentation, is resolved by this lawful extension, and every cheaper permitted response fails.}}$$

---

## 8. Claim-Hygiene Summary

1. **What this note supports:** Under the inspected sources at commit `370f215ab3a57705c43fc4b6fc60e21d65e5dc09` and the verified local paths/declarations, `S(n)` is faithfully framed as an obstruction-guided development of presentations $(P_n, g_n, \delta_n)$ with demand-relative minimization $m_{\mathcal A, c}(P, \nu)$ fixed at the actual starting presentation $P$, reconciling the five ambiguities in the earlier review and distinguishing the `Init`-only `S(n)` suite from §7's separate analytic appendix.
2. **What it does not support:** Executing or rebuilding `ANA-001-SN/lean4/`, auditing §7's imported critical-line proof, closing open obligations `Q-01..Q-07` or `TFQ-0510` / `TFQ-0526` (E20 Lean/Rust checks), or deriving one unparametrized global glyph-stock sequence across arbitrary grammars.
3. **Narrowest defensible claim:** Separating presentation $P_n$, glyph stock $g_n$, increment $\delta_n$, word length, and observation procedures reconciles the cited `SnArithmetic.lean` / `Anomalon.lean` / `ANA-001_Sn.md` results without altering any theorem statements or archive receipts.
4. **Next test needed:** Build [`../lean4/`](../lean4/lakefile.lean) (`lake build`) and [`Anomalon.lean`](../../../../../experiments/0_u0_u1_genesis_results/0_jeremys_insanity/cosmos/Anomalon.lean), and formalize the certified demand-response record (`Q-02` / `Q-03`) tying obstructed starting stages to their canonical repairs.
