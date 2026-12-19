The three source exports (`ir_discussion_v001a.md`, `ir_discussion_v001b.pdf`, and `ir_discussion_v001c.md`) were deduplicated into [ir_discussion_v001.md](ir_discussion_v001.md) (739,451 bytes, 23,458 lines; 55.5% size reduction) and deleted after coverage verification. Terminology note: per repository `AGENTS.md`, "terms" replaces "admission" in newly written prose; historical formal labels and table entries retain their original wording until their own rename pass.

Their mathematical content is consolidated below into **one master theorem ledger, one counterexample ledger, and verified core-only Lean 4.33.0 modules** (both standalone at [lean/](lean/) and integrated into ANA-666 at [lean4/One/3.3.IrLedgerCore.lean](../../atlas/papers/000_anomalon_cosmos/ANA-666-ONE-AND-ALEPH/lean4/One/3.3.IrLedgerCore.lean) and [3.4.IrLedgerCounterexamples.lean](../../atlas/papers/000_anomalon_cosmos/ANA-666-ONE-AND-ALEPH/lean4/One/3.4.IrLedgerCounterexamples.lean)).

The research has developed three substantially different mathematical branches. They should not be conflated into a single foundational theorem:

1. **Minus One:** What must be admitted for composition and comparison to become possible?
2. **Witnessed distinction and arithmetic:** What structure is forced by particular operational demands?
3. **Aleph IR:** What distinctions must survive composition, forgetting and subsequent lifting?

The third branch contains the most immediately useful results for the One and Aleph program.

# 1. Deduplicated research architecture

```text
MINUS ONE
│
├── Local oriented records
├── Witnessed gluing
├── Contraction and normal forms
│
├── Operational exhaustion
│   ├── Blocking
│   ├── Discharge
│   ├── Paired exhaustion
│   ├── Additive arithmetic
│   └── Extremal exhaustion monoid
│
└── Comparison networks
    ├── Relational transport
    ├── Witness identity
    ├── Global realizability
    ├── Witness-preserving composition
    │
    └── ALEPH IR
        ├── Admitted demands
        ├── Compositional contexts
        ├── Maximal sound congruence
        ├── Minimal semantic memory
        ├── Canonical normal forms
        ├── Forgetting
        └── Lift receipts
```

The physical experiments involving ships, Bell and interference should remain applications and reconstruction targets, rather than premises of the general mathematics.

---

# 2. Master theorem ledger

The following IDs are proposed consolidation identifiers, not existing repository theorem names.

**PROVED** here means that a mathematical argument is available in [ir_discussion_v001.md](ir_discussion_v001.md) or follows directly from the stated definitions. For items verified mechanically in Lean 4.33.0 (`import Init`, zero Mathlib, zero `sorry`, zero custom axioms), see Section 10.

## A. Minus One — primitive structure

| ID | Result | Status | Priority |
| --- | --- | --- | --- |
| M01 | Local admissibility does not determine cross-record incidence | PROVED, conditional; Lean-verified | High |
| M02 | Explicit binary port gluing suffices to represent finite traces | PROVED; Lean-verified | High |
| M03 | Orientation distinguishes traversal from comparison | PROVED, conditional; Lean-verified | High |
| M04 | Independent polarity is unnecessary for the two-record experiment | PROVED, restricted | Medium |
| M05 | Exclusive coherent contraction terminates | PROVED (measure form Lean-verified) | High |
| M06 | Contraction has a unique normal form up to isomorphism | PROVED under locked rules (Newman's Lemma Lean-verified) | High |
| M07 | Subdivision-invariant readouts `F : P → Y` (arbitrary codomain set `Y`, not only cancellative monoids) cannot recover arbitrary raw record-count ratios `n/m` of independently refinable homogeneous chains (ratios of preserved invariants `β, R` are not excluded) | PROVED | High |
| M08 | Blocking alone does not force arithmetic (overlaps with `E01`) | PROVED (see `E01`, `C04`) | High |
| M09 | Cycle-rank survival: `β₁(P)` is subdivision-invariant and `β₁(J_k(A,B)) = k - 1` for `k ≥ 1` distinct witnessed cross-gluings (including parallel edges; fails at `k = 0`) | PROVED in source | High |
| M10 | Reversal-count invariance: `R(P)` (sum over gluing edges of `[s(u)=s(v)]`) is subdivision-invariant and separates coherent `L_+` (`R = 0`) from comparison `L_-` (`R = 2`) | PROVED in source | High |
| M11 | Consistent relative ratios require two capabilities absent from the primitive: (i) coupled (non-independent) refinement, and (ii) compositional comparison closure | PROVED in source | High |

These results compress much of the original Omega research relay.  

### M01 — The hidden incidence obstruction

Consider two local records:

\[
r_1=(p_1,q_1),\qquad r_2=(p_2,q_2).
\]

Two presentations:

\[
A=\{r_1,r_2\}
\]

\[
B=\{r_1,r_2;\ q_1\sim p_2\}.
\]

Their local record types are identical. Only \(B\) admits the explicitly glued composite trace.

Therefore:

\[
\boxed{\text{Local admissibility does not determine composition.}}
\]

**Counterpoint:** If a common carrier with element identity has already been admitted, composition can be expressed by

\[
G(x,y)\land G(y,z).
\]

The missing incidence has already been supplied through the shared variable \(y\).

The paper should preserve this distinction. It should not claim that ordinary binary relations are mathematically incapable of composition.

### M03 — Orientation obstruction

Two records admit two distinct loop constructions:

\[
L_+:
\quad q_1\sim p_2,\quad q_2\sim p_1
\]

\[
L_-:
\quad p_1\sim p_2,\quad q_1\sim q_2.
\]

After forgetting orientation:

\[
F(L_+)\cong F(L_-).
\]

Before forgetting orientation:

\[
L_+\not\cong L_-.
\]

Orientation is necessary **relative to the demand that traversal and comparison remain distinguishable**.

This is an excellent small Projection Obstruction example.

### Revised primitive

The operational signature can be compressed to:

\[
\boxed{
\text{Oriented two-port records}
+
\text{witnessed binary gluing}
}
\]

Under this restricted interpretation, admissibility can be represented by record existence, while local opposition can be represented by ordered ports.

This is not yet a proof of absolute foundational minimality.

---

# 3. Operational arithmetic

This is a separate mathematical development and deserves its own section or companion paper.

| ID | Result | Status |
| --- | --- | --- |
| E01 | Blocking admits a finite Boolean quotient (duplicates `M08`; see `C04`) | PROVED; `C04` Lean-verified |
| E01b | Repaired coherent blocking minimality (`B_coh`): 1 role-reversing gluing suffices for `B`; 2 parallel coherent gluings is minimal for `B_coh` (see `C05`) | PROVED in source; `C05` Lean-verified |
| E02 | Monotone saturation cannot distinguish arbitrary parallel multiplicities | PROVED, conditional |
| E03 | Local discharge creates unbounded distinguishability | PROVED |
| E03b | Decrement threshold / Myhill–Nerode unbounded linear distinguishability under repeated local decrement | PROVED, conditional (external repetition) |
| E04 | Paired exhaustion characterizes equal deterministic depths | PROVED, conditional |
| E05 | Exhaustion spectra compose by Minkowski addition | PROVED; associative/extrema Lean-verified |
| E05b | Path exhaustion spectrum `E(H_n) = {⌊n/2⌋, …, n−1}` and cascade-contraction witness | PROVED in source (corrections in Round 8) |
| E06 | Minimum and maximum exhaustion depths are additive | PROVED; Lean-verified |
| E07 | Minimum and maximum induce distinct scalar quotients | PROVED |
| E08 | Exact joint extremal quotient is \(I_*\) (independent of `E10`) | PROVED in source; closure Lean-verified |
| E09 | \(I_*\) is not finitely generated (independent of `E10`) | PROVED; Lean-verified |
| E10 | Every exhaustion spectrum is an integer interval (checked on 4,800 small presentations in Sprint 2; unproved) | CONJECTURE |
| E11 | Multiplication is forced by the primitive | NOT ESTABLISHED |

## E05 — Exhaustion spectrum theorem

Let

\[
\mathcal E(P)
\]

be the set of lengths of complete admissible discharge traces of a normalized finite presentation \(P\).

For independent disjoint union:

\[
\boxed{
\mathcal E(A\sqcup B)
=

\mathcal E(A)+\mathcal E(B)
}
\]

where the right-hand side is Minkowski addition:

\[
U+V=\{u+v:u\in U,\ v\in V\}.
\]

Define:

\[
d_-(P)=\min\mathcal E(P),
\qquad
d_+(P)=\max\mathcal E(P).
\]

Both are additive:

\[
d_\pm(A\sqcup B)
=

d_\pm(A)+d_\pm(B).
\]

## E08 — Exact extremal quotient

Define:

\[
v(P)=(d_-(P),d_+(P)).
\]

The source establishes the candidate quotient:

\[
\boxed{
\mathcal P/{\equiv_v}
\cong
(I_*,+)
}
\]

where

\[
I_*=
\{(0,0)\}
\cup
\{(a,b)\in\mathbb N^2:1\leq a\leq b\}.
\]

Every element \((1,m)\) is indecomposable. Consequently:

\[
\boxed{I_*\text{ is not finitely generated.}}
\]

This is stronger than simply recovering an additive natural-number quotient. Order-dependent exhaustion produces a second, distinct additive invariant. [ir_discussion_v001.md](ir_discussion_v001.md)

### Essential counterpoints

| Claim | Correction |
| --- | --- |
| Blocking forces arithmetic | False: a Boolean blocking quotient suffices. |
| Port gluing generates paired exhaustion | Paired move synchronization must be explicitly admitted. |
| The image includes \((0,1)\) | Impossible: minimum depth zero implies terminality. |
| Exhaustion depth is always unique | False: examples have spectrum \(\{1,2\}\). |
| Extremal values determine the full spectrum | Open interval conjecture. |
| Addition forces multiplication | Not established. |

The paper should describe this as **arithmetic characterized through operational exhaustion**, not arithmetic derived from absolutely nothing.

---

# 4. Comparison networks and witness identity

This is the bridge from Minus One to Aleph IR.

| ID | Result | Status |
| --- | --- | --- |
| W01 | Global realizability implies closed-walk survival | PROVED; Lean-verified |
| W02 | Partial-bijection / deterministic transport admits holonomy fixed-point equivalence \(\Gamma(\mathcal N)\cong\operatorname{Fix}(H_u)\) and finite obstruction count \(\delta_u=\lvert X_u\rvert-\lvert\operatorname{Fix}(H_u)\rvert\) | PROVED; fixed-point equivalence Lean-verified |
| W03 | Spanning-tree uniqueness suffices for global descent | PROVED; Lean-verified |
| W04 | Closed-walk survival does not imply global realizability for arbitrary relations | PROVED; `C09`/`C10` Lean-verified |
| W05 | Path dependence and global nonrealizability are independent | PROVED |
| W06 | Ordinary relational composition forgets repeated-variable identity | PROVED; Lean-verified |
| W07 | Support-indexed witness relations restore coherent composition | PROVED; Lean-verified |
| W08 | Natural-join composition is associative | PROVED; Lean-verified |
| W09 | Endpoint projection is exact iff compatible overlap witnesses exist | PROVED; Lean-verified |
| W10 | Required witness memory is unbounded (compare against Freuder 1982 CSP local consistency before claiming novelty) | PROVED with qualified hierarchy |
| W11 | Coherent witness preservation forces probabilities or amplitudes | NOT ESTABLISHED |

The source also organizes transport obstructions into the **Four Levels of Comparison** hierarchy ([ir_discussion_v001.md](ir_discussion_v001.md)): (1) deterministic binary/bijective holonomy, (2) classical mixtures of globally consistent assignments, (3) locally consistent non-global assignments (e.g., PR-box / `C09` / `C10`), and (4) quantum correlations.

## W03 — Spanning-tree uniqueness theorem

Let a finite connected comparison network have local state sets \(X_v\) and edge relations

\[
R_{uv}\subseteq X_u\times X_v.
\]

Let \(x\in X_u\) survive every closed walk based at \(u\).

Suppose a spanning tree rooted at \(u\) has unique reachable states from \(x\):

\[
\forall v,\qquad
|R_{\pi_v}(x)|\leq1.
\]

Then \(x\) extends to a unique global section.

This isolates the precise boundary between deterministic transport and potentially incompatible witnesses.

## W06 — What relational composition forgets

Ordinary relational composition evaluates:

\[
\exists x_1,\ldots,x_{n-1},
\quad
\bigwedge_{i=1}^{n}R_i(x_{i-1},x_i).
\]

But if a walk revisits a vertex, the two occurrences can receive different witness values.

The ordinary composite does not necessarily enforce:

\[
v_i=v_j
\Longrightarrow
x_i=x_j.
\]

This is the information-loss mechanism.

**The problem is not merely that intermediate states are forgotten. It is that their bindings are forgotten.**

## W07 — Witness-preserving composition

For a walk \(w\), define its support:

\[
S(w)=\{v:v\text{ occurs in }w\}.
\]

Retain the relation:

\[
W(w)=
\left\{
\sigma\in\prod_{v\in S(w)}X_v:
\sigma\text{ satisfies every traversed edge}
\right\}.
\]

Then composition is natural join:

\[
\boxed{
W(A\star B)=W(A)\bowtie W(B)
}
\]

with equality enforced on shared variables.

Under these static relational semantics, order and repeated traversal can be forgotten because conjunction is commutative and idempotent. Witness bindings cannot generally be forgotten.

### Critical counterexample: obstruction without cycles

The earlier Gemini result claimed that incompatible witnesses require positive cycle rank.

The subsequent four-vertex tree counterexample refutes this.

Consequently:

\[
\boxed{
\text{Witness incompatibility does not require topological cycles.}
}
\]

This correction matters. It separates the general Projection Obstruction program from a theory based exclusively on holonomy or curvature.

---

# 5. Aleph IR — the central theorem

This is where I would concentrate the next Lean implementation.

The general theorem subsumes much of the relational research and answers the original IR question:

> Exactly which distinctions may a representation forget without invalidating its stated demands?

## A01 — Least compositional semantic memory

Let \(S\) be an algebra with admitted operations.

Let \(\mathcal D\) be a family of admitted observations:

\[
d:S\to Y_d.
\]

Let \(\mathcal C\) contain all unary polynomial contexts generated by the admitted operations and parameters.

Define:

\[
a\equiv_{\mathcal D}b
\iff
\forall d\in\mathcal D,\
\forall C\in\mathcal C,\quad
d(C(a))=d(C(b)).
\]

### Theorem

\[
\boxed{
\equiv_{\mathcal D}
\text{ is the largest congruence preserving }
\mathcal D.
}
\]

Therefore:

\[
Q_{\mathcal D}=S/{\equiv_{\mathcal D}}
\]

is the coarsest sound compositional representation.

For every sound surjective representation

\[
q:S\twoheadrightarrow R,
\]

there is a unique factorization

\[
\boxed{\pi=h\circ q}
\]

where

\[
\pi:S\twoheadrightarrow Q_{\mathcal D}.
\]

This is the correct universal property.

### Proof outline

Equality under all contextual observations defines an equivalence relation. Context composition establishes stability under every admitted operation. Conversely, every demand-preserving congruence must preserve every contextual observation, so it is contained in \(\equiv_{\mathcal D}\).

This theorem is not specific to Lean, Rust, relational algebra, graph IRs or the Omega Engine.

It gives a semantic specification for **any compositional IR**.

---

## A02 — Exact obstruction certificate

A proposed encoding \(q\) is unsound precisely when there exist:

\[
a,b\in S,\quad
C\in\mathcal C,\quad
d\in\mathcal D
\]

such that

\[
\boxed{
q(a)=q(b)
\quad\land\quad
d(C(a))\neq d(C(b)).
}
\]

This should become a standard Aleph obstruction receipt.

```text
ObstructionReceipt
    source_a
    source_b
    equal_encoding
    distinguishing_context
    distinguishing_demand
    unequal_results
```

The receipt certifies that a particular compression is invalid. It need not contain enough information to repair that compression.

## A03 — Demand monotonicity

For two demand families:

\[
\boxed{
\Theta_{\mathcal D_1\cup\mathcal D_2}
=

\Theta_{\mathcal D_1}
\cap
\Theta_{\mathcal D_2}
}
\]

assuming the admitted context algebra remains fixed.

Consequently:

- Adding demands refines the quotient.
- Removing demands permits coarsening.
- Adding admissible operations can introduce new distinguishing contexts.
- Removing operations can permit further compression.

This is the correct algebraic basis for demand-relative Lift and Forget.

---

# 6. Canonical normal forms

The relational specialization gives several concrete constructions for Aleph IR.

Let \(\Omega\) be a finite assignment universe.

Let \(K\) be the admitted test contexts and \(\mathcal M\) the admitted composable modules.

Define:

\[
L=
\left\{
C\cap D_1\cap\cdots\cap D_n:
C\in K,\ D_i\in\mathcal M
\right\}.
\]

## A04 — Restricted-context quotient

For witness relations \(A,B\subseteq\Omega\),

\[
A\equiv_L B
\iff
\forall E\in L,\quad
[A\cap E\neq\varnothing]
=

[B\cap E\neq\varnothing].
\]

This is the largest equivalence preserving the admitted tests under all allowed compositions.

## A05 — Hitting-profile normal form

Define:

\[
\Phi_L(A)=
\{E\in L:A\cap E\neq\varnothing\}.
\]

Then:

\[
\boxed{
A\equiv_L B
\iff
\Phi_L(A)=\Phi_L(B)
}
\]

This is a canonical semantic normal form.

## A06 — Maximal saturated representative

For each point define:

\[
\sigma_L(x)=\{E\in L:x\in E\}.
\]

Then:

\[
\operatorname{Sat}_L(A)=
\{x:\sigma_L(x)\subseteq\Phi_L(A)\}.
\]

The saturation satisfies:

\[
A\subseteq\operatorname{Sat}_L(A),
\]

\[
\Phi_L(\operatorname{Sat}_L(A))=\Phi_L(A),
\]

\[
\operatorname{Sat}_L^2=\operatorname{Sat}_L.
\]

It is the unique maximal representative of its observational equivalence class. Minimal representatives need not be unique.

## A07 — Observable-region theorem

Even unrestricted composition cannot recover distinctions outside the admitted observation domain.

Define:

\[
U_K=\bigcup_{C\in K}C.
\]

When arbitrary intersection modules are available:

\[
\boxed{
A\equiv B
\iff
A\cap U_K=B\cap U_K.
}
\]

Full recovery occurs precisely when

\[
U_K=\Omega.
\]

This is a particularly useful result for IR design: increasing compositional power does not automatically repair an incomplete observation interface.

### Three normal-form targets

| Normal form | Representation | Property |
| --- | --- | --- |
| Profile NF | \(\Phi_L(A)\) | Canonical observable signature |
| Saturated NF | \(\operatorname{Sat}_L(A)\) | Unique maximal representative |
| Generator NF | Family of minimal representatives | Canonical family, not necessarily unique element |

None of these results establishes computational efficiency. A semantic normal form can be exponentially expensive to construct.

---

# 7. Lift receipts — the final major result

The final discussion introduces a distinction that the One and Aleph program should retain permanently:

**Refining an equivalence relation is not the same as reconstructing information that has already been destroyed.**

## A08 — Lift-Receipt Theorem

Suppose a presentation \(X\) has been compressed into

\[
\pi_X:S_X\twoheadrightarrow Q.
\]

Only a receipt \(\rho(X)\) has survived alongside \(Q\).

A new evidence datum \(\kappa\) demands the refinement

\[
\operatorname{Ref}_{\kappa}(X)
=
S_X/
\left(
\ker\pi_X\cap\eta_{X,\kappa}
\right),
\]

where \(\eta_{X,\kappa}\) is a congruence preserving the new demands.

A correct reconstructive Lift exists exactly when:

\[
\boxed{
\begin{aligned}
\rho(X)&=\rho(X'),\\
\kappa(X)&=\kappa(X')
\end{aligned}
\Longrightarrow
\operatorname{Ref}_{\kappa}(X)
\cong_Q
\operatorname{Ref}_{\kappa}(X').
}
\]

Here \(\cong_Q\) means isomorphism preserving the operations, observations and projection to \(Q\).

In other words, the information retained must determine the required refined presentation up to the appropriate isomorphism. [ir_discussion_v001.md](ir_discussion_v001.md)

_Prototype script bug recorded in source audit:_ DeepSeek's prototype Python Lift-Receipt isomorphism checker incorrectly applied the carrier permutation `φ` to observable output values ([ir_discussion_v001.md](ir_discussion_v001.md)), allowing false identifications of nonisomorphic observable structures; the bug must not be carried into implementation.

## Consequences

| ID | Consequence |
| --- | --- |
| A09 | An obstruction certificate need not be a repair certificate. |
| A10 | Destructive forgetting can eliminate future Lift capability. |
| A11 | Lift may require enlarging the retained carrier. |
| A12 | No fixed finite receipt budget guarantees arbitrary future recovery over unbounded presentations. |
| A13 | Internal reducedness does not certify external adequacy. |
| A14 | Future-demand-relative receipt equivalence characterizes sufficient memory. |

Two qualifications should be added before formalization:

- The existence of a well-defined reconstructive Lift does not establish an effective reconstruction algorithm.
- Universal future demands require a common evidence interface. Predicates on different hidden carriers cannot simply be identified without specifying how they correspond.

---

# 8. The corrected Lift/Forget architecture

I would replace the ambiguous Lift/Forget formulations scattered throughout the historical documents with the following distinctions.

| Operation | Meaning |
| --- | --- |
| **Forget** | Pass to a coarser adequate quotient. |
| **Refine** | Introduce a finer congruence on a retained carrier. |
| **Lift** | Reconstruct or introduce a presentation supporting newly admitted demands. |
| **Receipt** | Retained information sufficient for a declared reconstruction obligation. |
| **Obstruction** | Witness that the current presentation is inadequate. |
| **Refusal** | Evidence that the requested reconstruction is not determined by available information. |

This prevents several errors in the earlier discussions:

\[
\Theta(\operatorname{Inv}(\theta))=\theta
\]

when every invariant Boolean observation is admitted. That construction is therefore not a nontrivial Lift.

Similarly,

\[
\psi\longmapsto\psi\cap\Theta_{\mathcal D}
\]

restores distinctions. It is not genuine information-destroying Forget.

The distinction should be explicit in the Omega Engine implementation.

---

# 9. Consolidated counterexample ledger

These should be preserved as Lean regression theorems, not buried in historical conversations.

| ID | Counterexample | Refutes |
| --- | --- | --- |
| C01 | Two records with and without cross-record gluing | Local records determine composition |
| C02 | Shared variable in ordinary carrier semantics | Ternary incidence is universally necessary |
| C03 | Coherent versus comparison loop | Orientation can always be forgotten |
| C04 | Boolean blocking quotient | Blocking alone forces arithmetic |
| C05 | Single same-role gluing | Two gluings are universally necessary for blocking |
| C06 | Saturation of parallel multiplicities | Monotone contraction detects all multiplicities |
| C07 | Exhaustion spectrum \(\{1,2\}\) | Exhaustion has unique depth |
| C08 | Impossible extremal pair \((0,1)\) | All ordered natural pairs are realizable |
| C09 | Four-vertex tree | Coherence obstruction requires cycles |
| C10 | \(K_4\) with three-color inequality relations | Closed-walk survival implies global realizability |
| C11 | Complete two-vertex relation | Ambiguity implies global failure |
| C12 | Galilean comparison model | Comparison alone forces Lorentz geometry |
| C13 | Euclidean comparison model | Comparison alone forces Minkowski signature |
| C14 | Finite unweighted relational network | Coherent witnesses force quantum amplitudes |
| C15 | Incomplete observable region | Unrestricted composition recovers all information |
| C16 | Nonunique minimal generators | Every semantic class has a unique smallest representative |
| C17 | Same receipt, nonisomorphic refinements | Every witnessed obstruction admits reconstructive Lift |

The counterexamples are as important as the positive theorems. They prevent subsequent research agents from repeatedly attempting derivations that have already failed.

---

# 10. Verified Lean 4 integration

Pure core Lean 4.33.0 (`import Init`, **zero Mathlib**, **zero `sorry`**, **zero `admit`**, **zero custom axioms**) formalizations now verify the highest-priority ledger theorems (`M01–M03`, `M05–M06`, `E05–E06`, `E08–E09`, `W01–W03`, `W06–W09`, `A01–A14`) and counterexample regression checks (`C01`, `C03–C05`, `C07–C11`, `C15–C17`, plus Part 4's 3-history Clock vs Spin witness):

1. **Standalone package:** [lean/](lean/) (`lake build` exit 0, 14 jobs; `lake env lean Aleph/AxiomAudit.lean` exit 0, 56 principals in `{propext, Classical.choice, Quot.sound}` or empty).
2. **Integrated ANA-666 modules:**
   - [lean4/One/3.3.IrLedgerCore.lean](../../atlas/papers/000_anomalon_cosmos/ANA-666-ONE-AND-ALEPH/lean4/One/3.3.IrLedgerCore.lean) (`namespace One.IrLedger`, `lake env lean -DwarningAsError=true` exit 0)
   - [lean4/One/3.4.IrLedgerCounterexamples.lean](../../atlas/papers/000_anomalon_cosmos/ANA-666-ONE-AND-ALEPH/lean4/One/3.4.IrLedgerCounterexamples.lean) (`namespace One.IrLedgerCounterexamples`, `lake env lean -DwarningAsError=true` exit 0)
   - [lean4/One.lean](../../atlas/papers/000_anomalon_cosmos/ANA-666-ONE-AND-ALEPH/lean4/One.lean) (`lake build One` exit 0, 43 jobs; all 56 new `#print axioms` principals depend only on subsets of `{propext, Classical.choice, Quot.sound}`, zero `sorryAx`).

| Ledger ID | Verified Lean theorem (`One.IrLedger.*` / `One.IrLedgerCounterexamples.*`) |
| --- | --- |
| M01 / C01 | `Foundation.local_records_do_not_determine_incidence` / `c01_local_records_not_composition` |
| M02 | `Foundation.gluing_represents_finite_chain` |
| M03 / C03 | `Foundation.orientation_forget_obstruction`, `Foundation.forget_orientation_equal` / `c03_orientation_obstruction` |
| M05 | `Foundation.contraction_terminates_of_measure` |
| M06 | `Foundation.newman_confluent`, `Foundation.unique_normal_form_of_confluent` |
| C04 / E01 | `c04_boolean_blocking_quotient` |
| C05 / E01b | `c05_single_role_reversing_gluing_irreducible` |
| E05 / E06 | `Exhaustion.isMin_minkowski`, `Exhaustion.isMax_minkowski`, `Exhaustion.minkowski_assoc` |
| C07 | `c07_non_unique_exhaustion_depth` |
| E08 / E09 / C08 | `Exhaustion.Istar_add_closed`, `Exhaustion.Istar_indecomposable`, `Exhaustion.extremal_monoid_not_finitely_generated` / `c08_zero_one_not_in_Istar` |
| W01 | `Comparison.global_section_implies_closed_walk_survival` |
| W02 | `Comparison.bijective_holonomy_fixed_point_equiv` |
| W03 | `Comparison.spanning_tree_unique_descent` |
| W06 | `Comparison.naive_does_not_enforce_binding_equality` |
| W07 | `Comparison.W_concat` |
| W08 | `Comparison.natural_join_assoc` |
| W09 | `Comparison.endpoint_projection_exact_iff`, `Comparison.endpoint_projection_shared_overlap_exact_iff` |
| C09 | `c09_four_vertex_tree_no_global_section` |
| C10 | `c10_k4_three_color_closed_walk_no_global` |
| C11 | `c11_ambiguous_transport_globally_realizable` |
| A01 | `IR.equivD_equivalence`, `IR.equivD_congr`, `IR.equivD_maximal`, `IR.sound_surjective_factorization` |
| A02 | `IR.unsound_iff_obstruction` (`ObstructionReceipt`) |
| A03 | `IR.equivD_union` |
| A04 / A05 | `IR.profile_complete_invariant` |
| A06 | `IR.subset_sat`, `IR.profile_sat`, `IR.sat_idem`, `IR.sat_unique_maximal` |
| A07 / C15 | `IR.equivL_unrestricted`, `IR.full_recovery_iff` / `c15_incomplete_observable_region` |
| C16 | `c16_non_unique_minimal_generators` |
| A08 / C17 | `IR.lift_exists_iff_receipt_sufficient` / `c17_same_receipt_noniso_refinements` |
| A09 | `IR.obstruction_does_not_imply_repair` |
| A10 | `IR.receipt_coarsening_can_destroy_lift` |
| A11 | `IR.lift_requires_larger_carrier` |
| A12 | `IR.pigeonhole`, `IR.no_fixed_finite_receipt_budget` |
| A13 | `IR.internal_reducedness_not_external_adequacy` |
| A14 | `IR.receipt_equiv_characterizes_sufficiency` |
| Part 4 witness | `p4_three_history_clock_spin_underdetermination` |

For any future migration into `fm/lean/Aleph`, preserve the existing `fm/lean/Aleph` owners (`One.Kernel`, `One.FaithfulNormalization`, `MinusOne`) and avoid parallel duplication.

---

# 11. What belongs in the One and Aleph paper

The paper does not need to reproduce all three historical research trajectories.

I would retain five central mathematical results.

| Section | Central result |
| --- | --- |
| 1. Admission | Local records do not determine shared incidence. |
| 2. Composition | Witness-preserving composition requires coherent bindings. |
| 3. Forget | The maximal sound congruence determines the least compositional memory. |
| 4. Normal form | Contextual observation profiles characterize canonical semantic representations. |
| 5. Lift | Reconstructive refinement is possible exactly when retained receipts determine it. |

Operational exhaustion can be a separate section or companion paper. The physical reconstruction program can then use these results without making the foundational paper dependent on deriving relativity or quantum mechanics.

# 12. The central mathematical statement

The entire discussion can be compressed into two complementary conditions.

**Forget:**

\[
\boxed{
q(a)=q(b)
\Longrightarrow
\forall d,C,\quad d(C(a))=d(C(b)).
}
\]

**Lift:**

\[
\boxed{
\text{Equal retained information}
\Longrightarrow
\text{isomorphic required refinements}.
}
\]

The first determines what can be discarded now.

The second determines what must be retained for later.

Together they give the One and Aleph program a precise, demand-relative theory of representational information loss and reconstruction.

---

# 13. What remains open

| Question | Status |
| --- | --- |
| Absolute minimality of Minus One | Open |
| General exhaustion interval conjecture | Open |
| Operational necessity of multiplication | Open |
| Efficient computation of minimal semantic quotients | Open |
| Efficient receipt construction for future demands | Open |
| Derivation of Lorentzian geometry from the primitive | Open |
| Derivation of quantum amplitudes from witness coherence | Open |
| Novelty relative to universal algebra, automata theory and relational algebra | **AUDITED (Part 4)** — see Section 14 (`A01` confirmed `REDISCOVERED` as Słomiński syntactic congruence; `A04–A14` specializations / elementary factorization / counting; `W10` to be checked against Freuder 1982 CSP local consistency) |

---

# 14. Part 4 — Post-Lift-Receipt Continuation (Novelty Audit & Relativistic Quantum / Dirac Scope)

Recorded from [ir_discussion_v001.md](ir_discussion_v001.md) (Part 4).

## 14.1 Dual Validity vs Novelty Audit

Every substantive result carries two independent verdicts: **Validity** (proved/checked/false/unresolved) and **Novelty** (established/rediscovered/extension/candidate novel/unknown). A Lean proof establishes validity only, not originality.

| Result | Validity | Novelty verdict |
| --- | --- | --- |
| `A01` General compositional-memory theorem (\(\Theta_{\mathcal D} = \operatorname{Syn}(R_{\mathcal D})\)) | Lean-verified | **REDISCOVERED** (Słomiński syntactic congruence, universal algebra) |
| `A04–A07` Restricted-context quotient, profiles, saturation, observable region | Lean-verified | **ESTABLISHED** specialization |
| `A08–A14` Lift-Receipt existence, budget bounds, insufficiency | Lean-verified | **ESTABLISHED** elementary factorization / pigeonhole |
| `W06–W08` Support-indexed witness relations / natural join | Lean-verified | **ESTABLISHED** (CSP / relational database theory) |
| `W10` Unbounded remembered-vertex hierarchy | Proved in source | Prior art unresolved — compare against Freuder (1982) CSP local consistency |
| `C09` Four-vertex star tree, \(\beta = 0\), closed-walk survival without global section | Lean-verified | Candidate specific witness |
| Carrierless internal discovery without global carrier/tables | Unresolved | Open |

## 14.2 Program Split and Comparison–Recognition Signature

- **Engineering program (Omega Engine / Aleph / Woland):** judged on benchmarks for obstruction detection, safe forgetting, refinement, independent verification, and sufficient receipts; originality of underlying algebra is secondary.
- **Theoretical program ("Two Ships, One Comparison"):** kept separate from Woland; starts without assumed spacetime, clock, metric, Hilbert space, probability, or external observer.
- **Comparison vs recognition signature:** \(C : X \to X \to R\), \(S : R \to \mathrm{Prop}\), preserving `R` rather than collapsing `C` into `P(x,y) := S(C(x,y))`. Qualifications: type-parametric (roles prescribed) and total-function assumption may need weakening.

## 14.3 Three-Round Hadamard Interferometer / Clock–Phase–Spin / Dirac Investigation

- **Round 1 (Two Hadamard interferometers + Bell):** CHSH value \(S = 1 + \sqrt{2} \in (2, 2\sqrt{2}]\) is representable by ordinary QM on classical spacetime; defeats local classical hidden histories, not QM on classical spacetime. Adversarial fixes: outcome projectors are \((I + aZ)/2\) for \(a \in \{-1, +1\}\); single CHSH \(S \le 2\) does not establish locality; quantum switch / indefinite causal order not established as minimal next demand.
- **Round 2 (Joint clock `T` and quantum/spin `Q` records):** Minimal 3-history flat-spacetime witness `(G_c, G_s, G_r)` (circular motion vs inertial straight motion at `v = √5/3 c, γ = 3/2`, and lab rest) shows \(\ker T \not\subseteq \ker Q\) and \(\ker Q \not\subseteq \ker T\) (`p4_three_history_clock_spin_underdetermination` Lean-verified including 2-element minimality). Curved-spacetime Dirac equation supplies an established countermodel distinguishing proper time, relative phase, Thomas–Wigner spin holonomy, and Levi-Civita curvature. Adversarial qualifications: distinct spatial endpoints require endpoint-frame convention; Thomas–Wigner precession occurs at zero curvature; equal quantum records hold only for the restricted spin experiment.
- **Round 3 (Compatibility of `(T, P, W)`):** Conditional on the semiclassical positive-energy propagator factorization \(U(G) = e^{-i m c^2 T(G)/\hbar} W(G)\), the compatibility relation is
  \[
  e^{iP} = e^{-i\omega_m \Delta T}\,\Xi(W_1, W_2), \qquad \omega_m = mc^2/\hbar,
  \]
  making \((\Delta T = 0,\, W_1 W_2^{-1} = I,\, P = \pi)\) jointly unrealizable under the restricted controls, illustrated by a 1+1D two-arm twin witness (`γ = 2`, `T = 2πħ/(mc²)`).
- **Adversarial physical verdict (established physics, not a discovery):** (1) the propagator factorization is a semiclassical model, not an exact general solution for arbitrary accelerated histories; (2) orthogonal spin states eliminate unprojected interference, not conditional projected interference; (3) `T = 2πħ/(mc²) ≈ 8.1×10⁻²¹ s` for an electron makes the instantaneous-boost semiclassical limit questionable; (4) "curvature cannot repair the incompatibility" is **not established**. The open target identified is reconstructing phase-accumulation rates (`mc²/ħ`) from comparisons alone.

**Scope and limitations:** This consolidated ledger integrates the verified core-only Lean 4.33.0 proofs listed in Section 10 and the Part 4 novelty and physics audits. Results not marked Lean-verified remain `PAPER_PROOF`, `CONJECTURE`, `OPEN`, or `ESTABLISHED_PHYSICS` as labeled. No derivation of relativity, quantum amplitudes, the Dirac equation, or Bell correlations from a single primitive is claimed.
