---
doc: paper.md
status: published_living_document
authority_effect: None
document_class: MONOGRAPH
paper_id: "ANA-080-DDC"
paper_key: "finite_obstruction_calculus/021_discrete_deformation_calculus"
source_id: "SRC-FOC-021"
legacy_ids:
  - "oe_010_dda_trace_calculus"
  - "OE-010"
series: "finite_obstruction_calculus / 021_discrete_deformation_calculus"
date: "2026-10-03"
version: "1.0.3"
extraction_source: "008_omega_engine_master.md lines 15594-16804 (v0.1.0); consolidated into DDC v1.0.3"
---

<div align="center">

# Discrete Deformation Calculus

A Finite Trace Calculus for Obstruction Handling

**Author:** Jeremy H. Carroll **Version:** 1.0.3
**Date:** 2026-10-03

Text: CC BY 4.0 · Code: PolyForm Noncommercial 1.0.0

</div>

> **Lineage and consolidation note.** This manuscript consolidates
> `discrete_deformation_calculus.md` (v1.0.3, 2026-10-03) as the canonical
> successor to the v0.1.0 extraction `oe_010_dda_trace_calculus.md`
> (`008_omega_engine_master.md` lines 15594–16804, 2026-07-28; canonical of
> duplicate D3). `AuthorityEffect: None`.

## Abstract

The Discrete Deformation Calculus (DDC) records what a finite computation did
to a declared obstruction. Each step emits one letter from
$\mathcal{A}_{\mathrm{DDC}} = \{E, R, C, I, \Lambda, D, M, T\}$: exact repair,
residual projection, context exposure, integration, licensed lift, descent,
typed refusal and terminalization. A step carries a receipt, and a tape is the
hash-chained sequence of receipts. Diagnostics come from CODA-FOC: $\Phi_1$ is
the weighted $\ell^1$ distance of a residual to the image of $d_0$, and
$\Gamma_2 = \lVert d_1 x \rVert_1$ is its face-closure defect.

This version states the letter laws as a finite-control transition system over unbounded data and proves its
tape results in Lean 4 without Mathlib. Every proved or computed claim is
bound to a Lean declaration, a Python test or a written proof shipped in this
package; the rest are typed as open problems or positioning. The main results are these. Only a
descent with a loss ledger or a licensed lift can lower $\Phi_1$ or $\Gamma_2$.
Consequently an open obstruction ($\Gamma_2 > 0$) never reaches a terminal
without such a priced move. The tape C·R·E·D·I·T is lawful exactly when each
of its six steps satisfies its law. A lawful one starts from
$\Phi_1 = \Gamma_2 = 0$, and without a loss ledger at D it is not lawful.
Every step the paper admits satisfies the deposited historical comparison
laws on the same abstract state; no deployed-runtime equivalence is claimed. A lawful tape is replay
evidence; it is never authority.

## 0. Scope and nonclaims

```text
DDC does not prove that reality is discrete or that the universe is a cochain complex.
DDC does not prove quantum mechanics, continuum physics, consciousness, semantic truth,
autonomous self-modification, or global topology.

DDC is not authority. A DDC tape is replay evidence; a receipt is bounded verification
data; a terminal is a routing terminal. No authorization is conferred.

"All problems are obstruction problems" is a programme thesis, not a theorem.
"The universe is not very creative" is motivation, not runtime mathematics.
```

Every diagnostic in this paper is taken on a declared finite carrier with a
declared detector. Claims about trace equivalence, normal forms, detector
adequacy in general, and lift minimality remain open (§13).

## Part I — The calculus

## 1. Definition

**Definition 1.1** (OE010-09). A *DDC regime* is a finite carrier, declared
coboundary maps $d_0, d_1$ with $d_1 d_0 = 0$, a detector that measures
$\Phi_1$ and $\Gamma_2$, and a terminal policy. A *step* is a letter from
$\mathcal{A}_{\mathrm{DDC}}$, the state after it, and the witnesses it carries.
A *tape* is a finite sequence of steps; it is *lawful* when every step
satisfies its letter's step law (§7) and the control laws (§10).

Carrier, ZeroRel, Observer, Witness, Residual, Quotient, CompletionLaw and
AuthorityEffect are used in their CODA sense; this paper relies only on the
ones it defines in this section and in §3 (OE010-02).

The letters classify the role a step played in the life of an obstruction:

```text
context exposure · exact repair · residual projection · integration
licensed lift · descent · typed refusal · terminalization
```

## 2. Core invariant

DDC does not only classify obstruction states. It classifies what each
computation did to an obstruction:

$$\boxed{\text{DDC is a typed calculus of what a computation did to an obstruction.}}$$

A status system says *pass*, *fail* or *unknown*. DDC asks which finite
operation occurred: did it expose a carrier, repair a defect, project a
residual, integrate a receipt, license a lift, descend with loss, refuse, or
terminalize? This lets error handling be compared across domains without
claiming that the domains share an ontology.

## 3. Cochain window and diagnostics

When a cochain regime is declared, every execution window is

$$C^0 \xrightarrow{d_0} C^1 \xrightarrow{d_1} C^2, \qquad d_1 \circ d_0 = 0.$$

| Object | Runtime reading |
|--|------|
| $C^0$ | vertex variables, potentials, repair parameters |
| $C^1$ | edge defects, claim gaps, local residuals |
| $C^2$ | face and loop closure defects |

The convention is adapter-conditional: a prompt, a patch or an agent trace does
not have $C^\bullet$, $d_0$, $d_1$, $\Phi_1$ or $\Gamma_2$ until a carrier, a
comparison map, a repair image and a detector have been declared.

**Definition 3.1** (FOC diagnostics). For a residual $x \in C^1$ with positive
edge weights $w$,
$\Phi_1(x) = \min_{\varphi} \sum_e w_e \lvert x_e - (d_0\varphi)_e \rvert$ and
$\Gamma_2(x) = \lVert d_1 x \rVert_1$. The class of $x$ is *ActiveClosureFailure*
when $\Gamma_2 > 0$, otherwise *ExactRepair* when $\Phi_1 = 0$, otherwise
*ClosedResidual*. A positive $\Gamma_2$ dominates (witness dominance).

**Proposition 3.2** (DDC-TAPE-11). On a finite graph, $\Phi_1$ is attained
at a potential determined by a spanning forest whose edges are all tight.
Enumerating spanning forests therefore computes $\Phi_1$ exactly.

*Proof.* Fix one vertex potential to zero in each connected component.
Positive weights bound each edge difference on an objective sublevel set;
paths in a spanning forest then bound every remaining potential. Apply
compactness to the real extension; a minimum is attained. The objective is
piecewise linear on finitely many polyhedral regions. The minimizing face in
one such region is nonempty and bounded, so it contains a vertex of that
region. At such a vertex, independent
tight constraints $x_e = \varphi_v - \varphi_u$ fix $\varphi$. Independent
incidence rows form a forest, and fixing $\varphi$ needs one spanning each
component. A minimizing vertex determined by a spanning forest has rational
coordinates, so the optimum is also attained over the rationals. $\square$

`cochain.phi1` implements the enumeration and refuses as `BUDGET_UNKNOWN` above a
declared subset budget; `test_cochain.py::test_phi1_is_gauge_invariant_and_matches_brute_force_on_small_grids`
checks it against an integer search. `cochain.phi1_certificate` also returns a
dual witness: a flow $y$ with $d_0^{\top} y = 0$ and $\lvert y_e \rvert \le w_e$
whose value $\langle y, x \rangle$ equals the primal objective. Dual vertices
set $y_e = \pm w_e$ off a spanning forest and solve the forest edges by
conservation, so the same enumeration finds them, and strong duality is
checked rather than assumed
(`test_cochain.py::test_phi1_certificates_close_the_duality_gap_exactly`).
Every $\Phi_1$ in the demos is measured through this certificate.

A fixed forest representative need not minimize this objective. For the
complete graph on $a<b<c<d$, orient all six edges increasingly and put $-1$
on each. The forest rooted at $a$ leaves the three other edges at $-1$, so
the recorded residual norm is 3, while $\Phi_1=2$. Both representatives have
the same quotient class. Chapter 2 distinguishes these quantities.

**Theorem 3.3** (OE010-01, DDC-TAPE-10). Over $\mathbb{Q}$ with the standard
inner product, $C^1 = \operatorname{im} d_0 \oplus \operatorname{im} d_1^{\top}
\oplus \mathcal{H}^1$ with $\mathcal{H}^1 = \ker d_1 \cap \ker d_0^{\top}$.
Write $x = x_E + x_C + x_H$. Then $\Gamma_2(x) > 0$ exactly when $x_C \neq 0$,
and $\Phi_1(x) = 0$ exactly when $x_C = 0$ and $x_H = 0$.

*Proof.* Set $U=\operatorname{im}d_0$ and $V=\operatorname{im}d_1^{\top}$.
The chain law gives $U\perp V$, and
$(U\oplus V)^\perp=\ker d_0^{\top}\cap\ker d_1=\mathcal H^1$.
Finite-dimensional positive definiteness gives the unique orthogonal direct
sum $C^1=U\oplus V\oplus\mathcal H^1$. The defining linear systems have
rational coefficients, so their unique projected vectors are rational.
Now $d_1$ kills $x_E$ because $d_1 d_0 = 0$ and kills $x_H$ by definition.
On $\operatorname{im} d_1^{\top}$ it is injective: $d_1 d_1^{\top}\psi = 0$
implies $\lVert d_1^{\top}\psi \rVert^2 = \langle \psi, d_1 d_1^{\top}\psi
\rangle = 0$. So $d_1 x = d_1 x_C$ vanishes only when $x_C = 0$. $\Phi_1(x) = 0$
means $x \in \operatorname{im} d_0$, which by the direct sum means
$x_C = x_H = 0$. $\square$

The subscripts name Hodge components, not letters. The letter E acts on the
exact component; the co-exact component is what $\Gamma_2$ sees; the harmonic
component is the closed residual. `cochain.hodge_split` computes the split
exactly and `test_cochain.py::test_hodge_split_is_orthogonal_and_matches_the_classes`
checks the theorem on four complexes.

## 4. The alphabet

Every state transition or structural modification in a DDC regime emits
exactly one letter.

| Letter | Name | Runtime meaning | Must not claim |
|---|----|--------|--------|
| `E` | Exact repair | removes a defect that lies in $\operatorname{im} d_0$ | semantic truth, global correctness, authority |
| `R` | Residual projection | records the residual class; keeps $\Phi_1$ and $\Gamma_2$ | resolution |
| `C` | Context exposure | declares or splits the carrier, window or boundary | repair or authority |
| `I` | Integration | appends a receipt to the hash-chained tape | promotion |
| `Λ` | Structural lift | extends the carrier under a licence | arbitrary growth or automatic promotion |
| `D` | Descent | re-indexes or coarsens with a declared loss ledger | lossless transport unless witnessed |
| `M` | Typed refusal | refuses an invalid, unwitnessed or out-of-budget request | failure of the product |
| `T` | Terminalization | closes the tape on a routing terminal | authority |

```text
DDC records how an obstruction was handled, not whether the world is true.
```

## 5. Step receipts

Every admitted abstract step produces a deterministic record of the supplied
states, carrier labels and witness flags, linked to the previous record.
These flags are hypotheses about evidence presence; they do not authenticate
a receipt, a loss ledger, a licence or detector adequacy. Direct construction
of `State` likewise does not certify its diagnostics.

`measure` computes exact diagnostics. Passing a carrier map to `run_tape`
recomputes the initial and successor diagnostics, checks that R changes the
cochain by a coboundary, and binds topology and positive weights into the
tape genesis digest. Without that map, replay checks only the abstract laws.
The Lean theorems concern those laws, not an authenticated runtime. The record is:

```json
{
  "step_index": 2,
  "before_digest": "sha256 of the canonical before-state",
  "after_digest": "sha256 of the canonical after-state",
  "carrier_before": "two_triangles",
  "carrier_after": "two_triangles",
  "class_before": "ExactRepair",
  "class_after": "ExactRepair",
  "phi_before": "0", "phi_after": "0",
  "gamma_before": "0", "gamma_after": "0",
  "witness": {
    "receipt": false,
    "loss_ledger": false,
    "lift_licence": false,
    "reason": null
  },
  "control_after": "Open",
  "routing_terminal": null,
  "authority_effect": "None"
}
```

The integration tape chains receipts as
$h_{t+1} = \mathrm{SHA256}(t : h_t : \alpha : \mathrm{json}(r_t))$ with canonical
JSON (sorted keys, exact rationals as strings, floats refused). Production
receipts add a trace identifier, detector and terminalizer versions, protected
distinctions, and references to loss ledgers and lift requests. No receipt
stores raw user text by default. Tamper evidence assumes the collision
resistance of SHA-256 and an independently retained head and length (DDC-I-02).
Unanchored replay checks internal consistency only; a rewritten or truncated
history can remain internally consistent.

## 6. Diagnostic and runtime crosswalk

| DDC term | Runtime term | Diagnostic meaning | Routing |
|----|---|----|------|
| closure defect | $\Gamma_2$ | $d_1 x \neq 0$ | `Repair` or `Refusal`; never `CheckPassed` |
| irreducible residual | $\Phi_1$ | quotient mass, $\Phi_1 > 0$ | `RequiresLift` or residual terminal |
| exact class | `ExactRepair` | $\Phi_1 = 0$, $\Gamma_2 = 0$ | `CheckPassed` within the declared scope |
| open defect | `ActiveClosureFailure` | $\Gamma_2 > 0$ | `Repair` or `Refusal` |
| stabilized survivor | `ClosedResidual` | $\Phi_1 > 0$, $\Gamma_2 = 0$ | residual terminal or `RequiresLift` |

The four axes stay separate:

```text
DiagnosticClass ≠ RoutingTerminal ≠ ExtensionStatus ≠ AuthorityStatus.
```

Letters are not terminals. `CheckPassed` on the routing axis is not a licence:
this package adopts `F_term: REFUSED` as its explicit unlicensed-terminal
policy. This is a policy definition, not an application of an external theorem.

## 7. The laws

The eight candidate laws of the first draft are now step and control laws of
a finite-control transition system (Definition 10.1). The comparison
columns below refer exclusively to the deposited `engineLaw` and
`engine_violations` specifications, retained from repository commit
`e4a1214bb3e47570b0f74ecc9117c98f27a26b5e`. Their names are historical.
No theorem here establishes parity with a deployed Rust implementation;
claims about later runtime changes require a separate pinned conformance check.

1. **Trace typing** (OE010-03). Every letter carries its input class, output
   class, required witness and refusal condition, and every lawful step
   satisfies its letter's step law (`Ddc.well_typed_step`).
2. **Terminal absorption** (OE010-10). After `T` no letter is admitted, so `T`
   is the last letter of a lawful tape (`Ddc.lawful_T_is_last`).
3. **Refusal absorption unless lifted** (DDC-TAPE-01). After `M` only `C`
   (changed scope), `Λ` (licensed lift) or `T` may follow.
4. **Lift trigger.** `Λ` needs a licence and a trigger: the state before it is
   a `ClosedResidual` or its detector is inadequate. A trigger is not a licence.
5. **Integration requires a receipt.** `I` without a receipt is refused.
6. **Descent requires a loss ledger.** `D` without a loss ledger is refused.
7. **Exact repair discharges.** `E` needs an exact class before it, leaves the
   carrier unchanged, and leaves $\Phi_1 = \Gamma_2 = 0$ and a zero defect after
   it. A gauge repair cannot cross classes (Chapter 1), so `E` is never a
   disguised class change.
8. **Context exposure is not repair.** `C` changes the carrier and never lowers
   $\Phi_1$ or $\Gamma_2$. Hiding an obstruction by re-scoping has to be priced
   as `D` or `Λ`.

The step laws, compared with the deposited historical specification:

| Letter | Step law | Deposited comparison | Additional paper law |
|--|------|------|------|
| `E` | same carrier; after $\Phi_1 = \Gamma_2 = 0$ | yes (`ExactRepairLeftResidual`) | before class exact; zero defect after; adequate detector |
| `R` | same carrier; $\Phi_1$ unchanged | yes (`ResidualProjectionChangedMass`) | $\Gamma_2$ unchanged; adequate detector |
| `C` | carrier changes | yes (`CarrierUnchangedUnderRestructure`) | $\Phi_1$ and $\Gamma_2$ do not fall (Law 8) |
| `I` | state unchanged | yes (`InertOpMutatedState`) | receipt present (Law 5) |
| `Λ` | carrier changes | yes | licence and trigger (Law 4) |
| `D` | carrier changes | yes | loss ledger (Law 6) |
| `M` | state unchanged | yes | reason from the closed vocabulary |
| `T` | state unchanged; $\Gamma_2 = 0$ | yes (`TerminalizedOpenResidual`) | adequate detector |

**Theorem 7.1** (DDC-TAPE-03). Every step admitted by the paper laws satisfies
the deposited comparison laws, represented on the abstract state (`engineLaw` in
Lean, `engine_violations` in Python). The comparison is defined by the local source bytes; the theorem
does not execute Rust or assert correspondence with its current version. Lean:
`Ddc.paper_refines_engine`; Python:
`test_automaton.py::test_paper_laws_refine_the_engine_laws_on_every_step`.

## 8. Five minimal demos

Each demo is measured on a declared complex and replayed through the laws by
`code/ddc/demos.py`. Unlawful variants are kept as falsifiers.
`test_fsm_and_demos.py::test_every_demo_reaches_its_stated_verdict` pins every
verdict below.

**Demo 1 — boundary cancellation** (two triangles sharing an edge). An exact
defect is registered, repaired and sealed: `C·R·E·T`, routing `CheckPassed`.
A defect with circulation around one face ($\Gamma_2 = 1$) ends in a typed
refusal: `C·R·M`. Its falsifier `C·R·E·T` is refused at `E`, because the class
before `E` is not exact.

**Demo 2 — local green, global red** (a filled triangle with value 1 on every
edge). Each edge is locally consistent, yet $d_1 x = 3$, so $\Gamma_2 = 3$ and
$\Phi_1 = 3$. The lawful tape is `C·R·M`. Appending `T` is refused
(`TerminalizedOpenResidual`): a refusal does not license a seal.

**Demo 3 — stabilized survivor** (a hollow square with a unit defect on one
edge; $\Phi_1 = 1$, $\Gamma_2 = 0$). `C·R·T` seals on the residual terminal. A
licensed lift that adds capacity away from the cycle, `C·R·Λ·T`, re-measures
$\Phi_1 = 1$: the survivor persists, as Chapter 5 proves it must. Without a
licence the record is `C·R·M·T` with `REFUSED_REQUIRES_LIFT`. Two falsifiers:
a lift without a licence is refused, and a lift that attaches a face bounding
the cycle turns the survivor into $\Gamma_2 = 1$, after which `T` is refused.

**Demo 4 — detector collapse** (a constant detector reports zero on the
survivor). The lawful tape is `C·M` with `REFUSED_DETECTOR_INADEQUATE`; `C·M·T`
is refused (`BlindDetector`), because a collapsing detector is how false green
enters. A licensed detector lift, `C·Λ·T`, re-measures $\Phi_1 = 1$ and seals
honestly on the residual terminal.

**Demo 5 — descent with loss** (a path of four edges carrying
$(1, 2, \tfrac{3}{2}, \tfrac{1}{4})$, coarsened to two edges). With a loss ledger
the tape `D·I·T` books loss $\tfrac{7}{4}$ and seals. Without one, `D` is
refused (`MissingLossLedger`), and the lawful record is `M·T` with
`REFUSED_MISSING_LOSS_LEDGER`.

## 9. Runtime context and verification ceiling

The Rust crate `omega_discrete_deformation_calculus` is related runtime
context. Names in `docs/claim_code_map.yaml` are informational pointers, not
self-contained evidence of current engine conformance. This deposit proves
refinement only of its own historical comparison specification. It supplies
no authenticated licence evaluator and no test of the deployed Rust system.

## Part II — The eight letters

| Chapter | Letter | Central result | Claim IDs |
|---|---|------------|-----------|
| [1](#chapter-1) | `E` | gauge repair discharges an exact defect and cannot cross classes | `DDC-E-01`–`05` |
| [2](#chapter-2) | `R` | projection keeps the class, with one coordinate per independent cycle | `DDC-R-01`–`06` |
| [3](#chapter-3) | `C` | exposure changes the carrier and never lowers the diagnostics | `DDC-C-01`–`06` |
| [4](#chapter-4) | `I` | the receipt tape only grows and every letter enters the chain | `DDC-I-01`–`04` |
| [5](#chapter-5) | `Λ` | a lift preserves norms; an extending lift cannot exactify a non-exact residual | `DDC-L-01`–`04`, `DDC-TAPE-09` |
| [6](#chapter-6) | `D` | a descent is lossless exactly when the dropped tail is zero | `DDC-D-01`–`04` |
| [7](#chapter-7) | `M` | a refusal leaves the state unchanged and names a reason | `DDC-M-01`–`04` |
| [8](#chapter-8) | `T` | the abstract seal needs $\Gamma_2 = 0$ and adequate detection; continuation policy is a separate guard | `DDC-T-01`–`06` |


## Chapter 1 — Letter E: exact repair {#chapter-1}

E removes a defect that lies in the image of $d_0$. It is the *exact* part of
the Hodge split, not the co-exact part; the first draft of this chapter had
the two reversed.

### 1.1 Definition

Let $K = (V, E, F)$ be a finite oriented 2-complex with

$$(d_0 \varphi)(u \to v) = \varphi(v) - \varphi(u), \qquad
(d_1 x)(f) = \sum_{e \in \partial f} [f : e]\, x(e),$$

where $[f : e] \in \{-1, 1\}$ is the orientation of $e$ in the boundary of $f$.
A defect $x \in C^1(K; \mathbb{Q})$ is *exact-repairable* when
$x \in \operatorname{im} d_0$, equivalently $\Phi_1(x) = 0$.

**Proposition 1.1** (DDC-E-01). An exact defect has a potential $\varphi$
with $d_0 \varphi = x$, unique up to adding one constant on each connected
component. `ExactRepairSolver` finds it by breadth-first integration from one
gauge vertex per component.

*Proof.* Two potentials of the same defect differ by $\psi$ with
$d_0 \psi = 0$, that is, $\psi$ is constant along every edge and hence on every
component. $\square$

The repair is $x \mapsto x - d_0 \varphi = 0$.

### 1.2 Step law

E keeps the carrier, starts from an exact class, and leaves
$\Phi_1 = \Gamma_2 = 0$ and a zero defect with an adequate detector. The
historical comparison model's `verify_step` checks the carrier and the exact class after the step
(`ExactRepairLeftResidual`); the class before the step, the zero defect and
the detector are checked only by this package (residual R-DDC-02).

### 1.3 Receipt

`ExactRepairReceipt` records `success`, `input_norm`, `residual_norm`,
`gauge_vertex`, `potential`, the repaired defect (`repaired`, all zeros on
success), `error` and `authority_effect = "None"`.

### 1.4 Results

**Theorem 1.2** (DDC-E-02). If $d_0 \varphi = x$ then $x - d_0 \varphi = 0$.
Lean: `Ddc.E_gauge_repair_discharges`.

**Theorem 1.3** (DDC-E-03). A gauge move $x \mapsto x - d_0 \varphi$ changes
neither $d_1 x$ nor whether $x$ is exact. Consequently no gauge repair can
cross a class: a defect that is closed but not exact, or open, stays so.
Lean: `Ddc.E_gauge_preserves_closure`, `Ddc.E_gauge_preserves_exactness`,
over an abstract complex with additive $d_0, d_1$ and $d_1 d_0 = 0$.

**Theorem 1.4** (DDC-E-04). A defect with non-zero circulation around any
cycle of the declared 1-skeleton is not in $\operatorname{im} d_0$, and E
refuses it with `REFUSED_NON_ZERO_CURL`. The name is kept for wire
compatibility; its meaning is exactly "not in $\operatorname{im} d_0$". Lean
example: `Ddc.E_triangle_open_not_exact` (every edge of a filled triangle
carries 1). Tests: `test_exact_repair.py::test_exact_repair_refusal_non_zero_curl`,
`test_letter_modules.py::test_exact_repair_refuses_any_cycle_with_circulation`.

**Theorem 1.5** (DDC-E-05). Exact repair is idempotent: repairing the
repaired (zero) defect again changes nothing. Lean: `Ddc.E_repair_idempotent`.

The orthogonality of the exact part to the harmonic part is Theorem 3.3 of the
spine.

### 1.5 Falsifiers

- Demo 1 applies `E` to an open defect; the step is refused because the class
  before `E` is not exact (`ExactRepairFromNonExactClass`).
- A class-crossing edit (an open state rewritten to zero) passes the historical comparison model
  but not the paper (`test_automaton.py::test_engine_checks_less_than_the_paper`).

### 1.6 Nonclaims

```text
E does not claim semantic truth or the correctness of external code or models.
E is a local algebraic gauge adjustment on a declared carrier.
No authorization is conferred.
```

## Chapter 2 — Letter R: residual projection {#chapter-2}

Not every defect can or should be removed. R records what remains, keeping
its class, so that an unrepaired residual is never silently discarded or
averaged away.

### 2.1 Definition

Over $\mathbb{Q}$ with the standard inner product the 1-cochains split as
$C^1 = \operatorname{im} d_0 \oplus \operatorname{im} d_1^{\top} \oplus
\mathcal{H}^1$ (spine, Theorem 3.3).

**Proposition 2.1** (DDC-R-01). Every defect splits uniquely into exact,
co-exact and harmonic parts. The first draft named only two parts, which is
correct only when there are no faces. Evidence: spine Theorem 3.3,
`cochain.hodge_split`, `test_cochain.py::test_hodge_split_is_orthogonal_and_matches_the_classes`.

R's canonical representative subtracts the coboundary of the potential that
matches the defect on a spanning forest. What remains is supported on the
edges outside the forest: one value per independent cycle.

**Proposition 2.2** (DDC-R-06). The register has $b_1 = |E| - |V| + c$
coordinates for a graph with $c$ components. They are the circulations of the
defect around the fundamental cycles, and all of them vanish exactly when the
defect is exact. The first draft handled a single cycle only.
`GraphResidualProjector` covers any finite graph, and `ResidualProjector`
keeps the single-cycle case. Tests:
`test_letter_modules.py::test_graph_projector_keeps_one_coordinate_per_independent_cycle`,
`test_cochain.py::test_a_hollow_cycle_carries_a_closed_residual`.

### 2.2 Step law

R keeps the carrier, $\Phi_1$ and $\Gamma_2$, with an adequate detector. The
historical comparison model checks the carrier and $\Phi_1$ (`ResidualProjectionChangedMass`); the
$\Gamma_2$ clause is paper-only (residual R-DDC-03).

### 2.3 Receipt

`ResidualProjectionReceipt` records the raw, exact and residual norms, both
components, the status (`RESIDUAL_RETAINED` or `EXACT_TENSION_ONLY`), the
cycle coordinates and `authority_effect = "None"`.

These norms are unweighted $\ell^1$ norms of the recorded vectors, rather
than certificates of $\Phi_1$. A fixed forest representative may have norm
strictly greater than the quotient minimum. For example, on the increasingly
oriented complete graph with vertices $a<b<c<d$ and value $-1$ on all six
edges, the forest rooted at $a$ retains $(-1,-1,-1)$ on $bc,bd,cd$. Its norm
is 3; the potential $(0,-1,-1,-2)$ attains objective 2 and a dual witness
certifies $\Phi_1=2$. Test:
`test_publication_regressions.py::test_forest_register_norm_is_not_the_quotient_minimum`.
R preserves the quotient distance because its difference is exact, regardless
of whether its representative attains the minimum.

`evaluate_xi_tie_break` compares a secondary exact score only after equal
primary diagnostics. It checks the supplied diagnostic values and makes no
claim to authenticate or remeasure the candidates.

### 2.4 Results

**Theorem 2.3** (DDC-R-02). The canonical R move is a gauge move, so it keeps
$\Gamma_2$ and exactness; a lawful R step keeps the class. Lean:
`Ddc.R_gauge_move_is_lawful`, `Ddc.R_keeps_diagnostics`, `Ddc.R_keeps_class`.

**Proposition 2.4** (DDC-R-03). The defect is conserved edge by edge: the
exact component plus the residual component equals the raw defect. Test:
`test_letter_modules.py::test_projection_conserves_the_defect`.

**Proposition 2.5** (DDC-R-04). Projecting the representative again returns
it unchanged. Test:
`test_letter_modules.py::test_graph_projector_keeps_one_coordinate_per_independent_cycle`.

**Proposition 2.6** (DDC-R-05). Terminalizing an unchanged non-exact state never yields
`CheckPassed`. A closed residual is sealed only on the residual terminal, and
an open one not at all (spine, Theorem 11.7). Test:
`test_automaton.py::test_run_tape_stops_at_the_first_unlawful_step_and_chains_receipts`.

### 2.5 Falsifiers

- An R step that lowers $\Gamma_2$ is refused (`ResidualProjectionChangedClosure`).
- An R step that moves $\Phi_1$ is refused by the paper and the historical comparison model
  (`ResidualProjectionChangedMass`).

The abstract step law compares diagnostics only. Equal norms do not identify
quotient classes: on a hollow triangle, (1,0,0) and (−1,0,0) have equal
diagnostics but different circulation. `GraphResidualProjector` subtracts an
actual coboundary; `run_tape(..., carriers=...)` checks that stronger condition.
A booked descent can subsequently change a non-exact state into an exact one.

### 2.6 Nonclaims

```text
R does not resolve the defect and does not claim that a retained residual will vanish.
R binds unresolved residual mass into the tape. No authorization is conferred.
```

## Chapter 3 — Letter C: context exposure {#chapter-3}

Evaluations are local. C restricts the ambient carrier to a window and
exposes every edge that straddles it, so that external dependencies become
declared boundary conditions instead of hidden entanglement.

### 3.1 Definition

For a finite graph $K = (V, E)$ and a window $V_W \subseteq V$, the internal
edges are those with both ends in $V_W$. The boundary interface
$\partial_E W$ is the set of edges with exactly one end in $V_W$. C maps a
cochain $c$ to $(c|_W, c|_{\partial_E W})$.

### 3.2 Step law

C changes the carrier and never lowers $\Phi_1$ or $\Gamma_2$ (Law 8). The
historical comparison model checks the carrier change (`CarrierUnchangedUnderRestructure`); the
monotonicity clause is paper-only (residual R-DDC-04). Hiding an obstruction
by choosing a smaller window is scope laundering; it has to be priced as a
descent with a loss ledger or a licensed lift.

### 3.3 Receipt

`ContextExposureReceipt` records the window, the internal and boundary edges,
both restricted cochains, the status `CONTEXT_EXPOSED` and
`authority_effect = "None"`.

### 3.4 Results

**Proposition 3.1** (DDC-C-01). The internal edges, the boundary edges and
the remaining edges partition $E$. Test:
`test_context_exposure.py::test_context_window_disjoint_partition`.

**Proposition 3.2** (DDC-C-02). An edit supported on the internal edges
leaves the boundary cochain unchanged. Test:
`test_letter_modules.py::test_exposure_is_read_only_and_internal_edits_keep_the_boundary`.

**Proposition 3.3** (DDC-C-03). Two exposures that agree on every shared edge
glue to a unique cochain on the union of their exposed edges; `glue` refuses
when a shared edge disagrees. Test:
`test_letter_modules.py::test_context_exposure_glues_agreeing_windows_uniquely`.

**Proposition 3.4** (DDC-C-04). Exposure is read-only: it returns
restrictions and never alters the ambient cochain. Test as for DDC-C-02.

**Theorem 3.5** (DDC-C-05). The boundary of an intersection of windows lies
in the union of their boundaries. Lean: `Ddc.C_boundary_of_intersection`;
test: `test_letter_modules.py::test_boundary_of_an_intersection_lies_in_the_union_of_boundaries`.

**Theorem 3.6** (DDC-C-06). A lawful C step changes the carrier and never
lowers $\Phi_1$ or $\Gamma_2$. Lean: `Ddc.C_is_not_repair`,
`Ddc.C_changes_carrier`.

### 3.5 Falsifiers

- A C step that lowers $\Gamma_2$ is refused (`ContextExposureLoweredObstruction`).
- A C step that leaves the carrier unchanged is refused by paper and historical comparison model.

### 3.6 Nonclaims

```text
C does not claim that a window is complete or that unexposed values are trivial.
C is not repair. No authorization is conferred.
```

## Chapter 4 — Letter I: integration {#chapter-4}

No progress counts until it is committed. I appends a receipt to an
append-only, hash-chained tape and changes nothing else.

### 4.1 Definition

The tape at step $t$ is $T_t = [r_0, \dots, r_{t-1}]$. With
$h_0 = \mathrm{SHA256}(\text{genesis root})$, the receipt for letter
$\alpha \in \{E, R, C, I, \Lambda, D, M, T\}$ is chained as

$$h_{t+1} = \mathrm{SHA256}\big(t : h_t : \alpha : \mathrm{json}(r_t)\big).$$

Every letter enters the chain, I included; the first draft's letter set left
I out. The index, the previous head (64 hex digits) and the letter cannot
contain the separator, so the preimage parses uniquely. Payloads are
canonical JSON with exact rationals written as strings, and floats are refused.

### 4.2 Step law

I leaves the state unchanged and carries a receipt (Law 5). The historical comparison model checks
the unchanged state (`InertOpMutatedState`); the receipt clause is paper-only
(residual R-DDC-05).

### 4.3 Receipt

`TapeEntry` records `index`, `prev_hash`, `letter`, the canonical `payload` and
`current_hash`.

### 4.4 Results

**Theorem 4.1** (DDC-I-01). The tape only grows: a tape is a prefix of every
later tape, and the receipts of a replay are a prefix of the receipts of any
extension of it. Lean: `Ddc.I_commit_prefix`, `Ddc.I_receipts_prefix`.

**Proposition 4.2** (DDC-I-02). A broken hash or predecessor link is
located by `first_broken_index`. Replacing a final entry and rehashing it,
rewriting a suffix, or truncating the tape can leave a consistent chain.
`verify_integrity(checkpoint)` compares with an independently retained
genesis hash, head hash and length; under SHA-256 collision resistance it
detects these changes. A checkpoint obtained from the suspect tape supplies
no authentication. A final checkpoint detects a mismatch but does not locate
the original first alteration. Tests:
`test_review_regressions.py::test_tape_checkpoint_detects_rehashed_replacement_and_truncation`.

**Proposition 4.3** (DDC-I-03). Replaying the same steps from the same state
reproduces every state and the same head hash. Tests:
`test_automaton.py::test_replay_is_deterministic`, and the pinned heads in
`test_fsm_and_demos.py`.

**Proposition 4.4** (DDC-I-04). A step that fails its law is not committed:
replay stops before recording it. Lean: `Ddc.I_needs_receipt`; test:
`test_automaton.py::test_run_tape_stops_at_the_first_unlawful_step_and_chains_receipts`.

### 4.5 Falsifiers

- An I step without a receipt is refused (`MissingReceipt`).
- An I step that alters the state is refused by paper and historical comparison model.

### 4.6 Nonclaims

```text
I does not claim semantic authority or that committed steps are optimal.
I provides deterministic commitment; historical integrity needs a trusted checkpoint.
No authorization is conferred.
```

## Chapter 5 — Letter Λ: structural lift {#chapter-5}

When an obstruction cannot be handled on the current carrier, ad hoc
expansion would launder authority. Λ is licensed carrier expansion: it needs a
licence, and it needs a trigger that makes a lift the right move. A trigger is
not a licence.

### 5.1 Definition

The lift pads with zeros: $\iota : \mathbb{Q}^n \hookrightarrow
\mathbb{Q}^{n+k}$, $\iota(x)_i = x_i$ for $i \le n$ and $0$ otherwise.

### 5.2 Step law

Λ changes the carrier, carries a licence, and starts from a `ClosedResidual`
or from an inadequate detector (Law 4). The historical comparison model checks the carrier change;
the licence and the trigger are paper-only (residual R-DDC-05). The first
draft did not state the trigger.

### 5.3 Receipt

`LiftReceipt` records the initial and extended dimensions, the licence, the
lifted vector, the trigger, `success`, `error` (`REFUSED_UNLICENSED_LIFT`,
`REFUSED_LIFT_TRIGGER` or `INVALID_NEGATIVE_EXPANSION`) and
`authority_effect = "None"`.

The auxiliary `FiniteLambdaLedger` stores exact nonnegative diagnostic rows
and checks endpoint matching, adjacency, non-final `is_descent` flags and the
final `is_valid` flag. Both flags must be actual booleans; the row sequence is
snapshotted. They remain assumptions, rather than checked preservation or
licence certificates. This consistency gate does not execute the external
Rust `require_descent_step` or `require_valid` methods and establishes no
current contract conformance. It also does not impose a resolved final
endpoint on a nonempty ledger; that condition needs a separate policy.

### 5.4 Results

**Theorem 5.1** (DDC-L-01). Zero-padding preserves the $\ell^1$ norm, and
every inner product among old vectors. Lean: `Ddc.L_pad_preserves_l1`; test:
`test_letter_modules.py::test_lift_trigger_law_and_norm_preservation`.

**Proposition 5.2** (DDC-L-02). A lawful Λ carries a licence and a trigger.
Lean: `Ddc.L_needs_licence_and_trigger`.

**Proposition 5.3** (DDC-L-03). The new coordinates are orthogonal to the
image of $\iota$, since their supports are disjoint.

**Proposition 5.4** (DDC-L-04). An unlicensed or untriggered lift fails
closed and returns the original vector. Tests:
`test_structural_lift.py::test_unlicensed_lift_refusal`,
`test_letter_modules.py::test_lift_trigger_law_and_norm_preservation`.

**Theorem 5.5** (DDC-TAPE-09). Let
$K_0$ sit in $K_1$ with restriction maps that commute with $d_0$, and let
$x'$ on $K_1$ restrict to $x$ on $K_0$. If $x'$ is exact on $K_1$, then $x$
is exact on $K_0$. So a non-exact residual stays non-exact under every lift
that extends it. Lean: `Ddc.L_cannot_exactify`.

*Proof.* If $x' = d_0 \varphi$ then
$x = \rho_1(d_0 \varphi) = d_0(\rho_0 \varphi)$. $\square$

Demo 3 shows both halves. A lift that adds capacity away from the cycle keeps
$\Phi_1 = 1$, and the survivor is sealed on the residual terminal. A lift that
attaches a face bounding the cycle turns the survivor into an open defect
($\Gamma_2 = 1$) that `T` may not seal.

### 5.5 Falsifiers

- A lift without a licence is refused (`UnlicensedLift`).
- A lift from an exact or an open, adequately detected state is refused
  (`LiftWithoutTrigger`).

### 5.6 Nonclaims

```text
Λ does not grant unbounded or continuous expansion and does not resolve a survivor.
Λ requires an explicit discrete licence. No authorization is conferred.
```

## Chapter 6 — Letter D: descent {#chapter-6}

Moving to a coarser carrier discards distinctions. D does not claim that the
coarse state is faithful; it books exactly what was lost.

### 6.1 Definition

With $\pi : \mathbb{Q}^{n+k} \to \mathbb{Q}^n$ keeping the first $n$
coordinates and $\iota$ the zero-padding inclusion, the loss vector is
$x - \iota(\pi(x))$ (the dropped tail) and the loss scalar is its $\ell^1$ norm
$L(x) = \sum_{i > n} \lvert x_i \rvert$.

### 6.2 Step law

D changes the carrier and carries a loss ledger (Law 6). The historical comparison model checks the
carrier change; the ledger clause is paper-only (residual R-DDC-05). D is one
of the two letters that may lower $\Phi_1$ or $\Gamma_2$ (spine,
Theorem 11.6), which is why its loss must be booked.

### 6.3 Receipt

`DescentReceipt` records the source and target dimensions, the coarse vector,
the loss vector, the loss scalar, `is_lossless`, the status (`LOSSLESS_DESCENT`
or `DESCENT_WITH_LOSS`) and `authority_effect = "None"`. `ledger_entry` is the
ledger a D step carries.

### 6.4 Results

**Proposition 6.1** (DDC-D-01). The loss is non-negative (a sum of absolute
values; in Lean a natural number).

**Theorem 6.2** (DDC-D-02). The descent is lossless exactly when every
dropped coordinate is zero, that is, when $x \in \iota(\mathbb{Q}^n)$. Lean:
`Ddc.D_lossless_iff`, `Ddc.l1_eq_zero_iff`.

**Theorem 6.3** (DDC-D-03). Projecting twice is projecting once. Lean:
`Ddc.D_projection_idempotent`.

**Proposition 6.4** (DDC-D-04). A non-zero loss can never produce a
`LOSSLESS_DESCENT` receipt, and a lawful D carries its ledger. Lean:
`Ddc.D_needs_ledger`; tests: `test_descent.py::test_descent_with_positive_loss`,
`test_letter_modules.py::test_descent_books_its_ledger`.

### 6.5 Falsifiers

- Demo 5 without a ledger: `D` is refused (`MissingLossLedger`), and the
  lawful record is `M·T` with `REFUSED_MISSING_LOSS_LEDGER`.
- CREDIT without a ledger at D is not lawful (spine, Theorem 11.8).

### 6.6 Nonclaims

```text
D does not claim lossless projection unless the loss is zero.
D does not permit unrecorded loss of distinctions. No authorization is conferred.
```

## Chapter 7 — Letter M: typed refusal {#chapter-7}

The ability to refuse is co-equal with the ability to deform. M is a lawful
refusal outcome: it leaves the state unchanged, names its reason and moves
control to `Refused`. It does not seal the tape; a later C, Λ or T still needs
its own law and control check.

### 7.1 Definition

A request is a letter, a locus, an alleged witness and a cost. Grounding is
checked at intake, before admission; witness and budget are checked on the
tape as M.

### 7.2 Step law

M leaves the state unchanged and carries a reason from the closed vocabulary
below. The historical comparison model checks the unchanged state (`InertOpMutatedState`). It
carries its reason as a free string
(`dda_alphabet::StepOutcome::RefusedToExecute`), so this vocabulary is owned by
the paper (residual R-DDC-05). After M, only `C`, `Λ` or `T` may follow
(spine, Theorem 11.3).

### 7.3 The refusal vocabulary

Intake refusals are recorded before admission and never enter the tape
(`enters_ddc_trace` is false):

| Code | Meaning |
|---|---|
| `REFUSED_UNTYPED` | the request or its defect is not typed on the declared carrier |
| `REFUSED_UNGROUNDED_LOCUS` | the locus is not in the declared carrier |
| `ADAPTER_INADEQUATE` | the adapter cannot represent the request |

In-trace reasons carried by M:

| Code | Raised when |
|---|---|
| `REFUSED_INVALID_WITNESS` | the witness is missing or does not verify |
| `REFUSED_BUDGET_EXHAUSTED` | the cost exceeds the remaining budget |
| `REFUSED_NON_ZERO_CURL` | E was requested for a defect not in $\operatorname{im} d_0$ |
| `REFUSED_UNLICENSED_LIFT` | Λ was requested without a licence |
| `REFUSED_LIFT_TRIGGER` | Λ was requested without a Law 4 trigger |
| `REFUSED_MISSING_LOSS_LEDGER` | D was requested without a loss ledger |
| `REFUSED_MISSING_RECEIPT` | I was requested without a receipt |
| `REFUSED_REQUIRES_LIFT` | a closed survivor needs a lift that is not licensed |
| `REFUSED_DETECTOR_INADEQUATE` | the detector cannot certify the diagnostics |
| `REFUSED_OPEN_OBSTRUCTION` | an open obstruction ($\Gamma_2 > 0$) cannot be sealed |

The first draft used both `MissingLossLedger` and SCREAMING_CASE codes, and
listed the ungrounded locus both as an intake refusal and as an M reason. It
is an intake refusal.

### 7.4 Results

**Theorem 7.1** (DDC-M-01). A lawful M leaves the state unchanged and names a
reason, and it moves the control to `Refused`. Lean: `Ddc.M_preserves_state`,
`Ddc.M_refuses`.

**Proposition 7.2** (DDC-M-02). An ungrounded locus is refused at intake and
never enters the tape. Test:
`test_letter_modules.py::test_ungrounded_locus_is_an_intake_refusal_that_never_enters_the_tape`.

**Proposition 7.3** (DDC-M-03). A missing or invalid witness yields
`REFUSED_INVALID_WITNESS`. Test: `test_typed_refusal.py::test_refusal_invalid_witness`.

**Proposition 7.4** (DDC-M-04). A cost above the remaining budget yields
`REFUSED_BUDGET_EXHAUSTED`. Test: `test_typed_refusal.py::test_refusal_budget_exhausted`.

### 7.5 Falsifiers

- An M step without a reason, or with a reason outside the vocabulary, is
  refused (`MissingRefusalReason`).
- An M step that alters the state is refused by paper and historical comparison model.

### 7.6 Nonclaims

```text
M is not a system failure. It is a typed, lawful refusal that preserves state.
No authorization is conferred.
```

## Chapter 8 — Letter T: terminalization {#chapter-8}

A recursive evaluation needs a halting law that prevents infinite expansion
and self-certification. T closes a tape on a routing terminal when the
declared terminal policy allows it, subject to the sealing conditions below.

### 8.1 Definition

`CanContinue_n` is the conjunction of the nine conjuncts named by the historical comparison model
(`omega_discrete_deformation_calculus::oeprmalg2::CONTINUATION_CONJUNCTS`):

1. an outstanding obligation exists;
2. a higher obligation witness exceeds it;
3. the next carrier is declared;
4. the adapter is sound (its loss ledger is booked);
5. the detector is adequate;
6. any lift is minimal and licensed;
7. the old skeleton is preserved;
8. budget is available;
9. no GTLA continuation refusal was issued.

The first draft's three-condition form (positive budget, unresolved residual,
strict progress) is a weakening. It is conjuncts 8 and 1, plus the progress
guard of spine Theorem 11.6.

### 8.2 Step law

T leaves the state unchanged, requires $\Gamma_2 = 0$, and requires an
adequate detector. The historical comparison model checks the unchanged state and $\Gamma_2 = 0$
(`TerminalizedOpenResidual`); the detector clause is paper-only (residual
R-DDC-05). After T nothing is admitted.

### 8.3 Verdicts

The abstract Lean T law does not include `CanContinue_n`; its theorem
concerns only the conjunction itself. `TerminalizationEvaluator.evaluate`
accepts optional `continuation_facts`. After the open/blind-state guards, if all nine hold it returns
`CAN_CONTINUE`; if one fails, an open or blind state still cannot seal, and
a closed positive residual receives `HALTED_CONTINUATION_POLICY`. These
booleans are supplied assumptions, not independently verified facts.

Without `continuation_facts`, the separate residual/budget/lookback policy
returns one of the following. Its simple-policy tests do not establish
the nine-fact policy for a deployed system:

| Verdict | When | Routing |
|---|---|---|
| `SEAL_REFUSED_OPEN_OBSTRUCTION` | $\Gamma_2 > 0$ | not terminal; the tape ends in M |
| `SEAL_REFUSED_DETECTOR_INADEQUATE` | blind detector | not terminal; the tape ends in M |
| `LOCAL_GREEN_FOR_SCOPE` | zero residual | `CheckPassed` inside the declared scope |
| `HALTED_OUT_OF_BUDGET` | closed residual, budget spent | residual terminal |
| `HALTED_STAGNANT_PROGRESS` | no progress over the lookback window | residual terminal |

Every receipt records `authority_terminal = "F_term:REFUSED"`. A local green
licenses nothing: refusal on the authorization axis is an explicit package
policy, not an inferred external theorem. The first draft emitted a terminal verdict for an out-of-budget
open obstruction; that verdict now routes to M (`REFUSED_OPEN_OBSTRUCTION`).

### 8.4 Results

**Proposition 8.1** (DDC-T-01). If every charged step costs at least
$\varepsilon > 0$ from an initial budget $B_0$, at most
$\lfloor B_0 / \varepsilon \rfloor$ charged steps occur. This is a conditional
theorem with a one-line proof: the budget is non-negative and falls by
$\varepsilon$ per step.

**Proposition 8.2** (DDC-T-02). Under the simple policy, a zero residual with $\Gamma_2 = 0$ and an
adequate detector yields `LOCAL_GREEN_FOR_SCOPE` and records the unlicensed
authority terminal.
Tests: `test_terminalization.py::test_terminal_local_green`,
`test_letter_modules.py::test_terminal_evaluator_refuses_to_seal_open_or_blind_states`.

**Proposition 8.3** (DDC-T-03). A non-decreasing residual over the lookback
window halts with `HALTED_STAGNANT_PROGRESS`. Test:
`test_terminalization.py::test_terminal_stagnant_progress`.

**Theorem 8.4** (DDC-T-04). T seals: the control becomes `Terminalized` and
admits nothing. Lean: `Ddc.T_seals`, `Ddc.terminal_absorbing`.

**Theorem 8.5** (DDC-T-05). A lawful T leaves the state unchanged, has
$\Gamma_2 = 0$ and an adequate detector, and lands on the exact or the closed
class. Lean: `Ddc.T_never_seals_open`, `Ddc.T_routing`.

**Theorem 8.6** (DDC-T-06). `CanContinue_n` holds exactly when all nine
conjuncts hold, and each conjunct is a strict boolean, never an integer. Lean:
`Ddc.canContinue_iff`; test:
`test_letter_modules.py::test_can_continue_is_the_conjunction_of_the_nine_named_conjuncts`.

### 8.5 Falsifiers

- Demo 2 appends `T` to an open refusal: refused (`TerminalizedOpenResidual`).
- Demo 4 appends `T` under a blind detector: refused (`BlindDetector`).

### 8.6 Nonclaims

T does not mint global authority and never emits an unscoped green verdict.
A terminal receipt records a conditional terminal-policy decision. No
authorization is conferred.

## Part III — Tapes

## 10. The tape automaton

**Definition 10.1.** A tape runs from a control state `Open`, `Refused` or
`Terminalized` and an abstract data state. A step is admitted when the control
admits its letter and the letter's step law holds. `T` moves the control to
`Terminalized`, `M` to `Refused`, and `C` or `Λ` after a refusal back to
`Open`. `Terminalized` admits nothing; `Refused` admits only `C`, `Λ` and `T`.
Replay stops at the first unlawful step, which is not recorded. The Python
automaton is `code/ddc/automaton.py`; the Lean one is `Ddc.run` in
`lean4/Ddc/Law.lean`. They state the same laws. The Lean model represents supplied
$\Phi_1, \Gamma_2$ by $\mathbb{N}$ values; the laws use only equality, order and zero
tests, which the non-negative rationals of the Python model share.

## 11. Tape theorems

Every theorem below is proved in `lean4/` with no axiom outside
{`propext`, `Quot.sound`} (`lean4/axiom_report.txt`) and checked on examples
in `code/tests/`.

**Theorem 11.1** (OE010-03, composition). If replay of $t_1$ succeeds,
replaying $t_1 t_2$ equals replaying $t_2$ from that successful endpoint.
If $t_1$ fails, the concatenated replay fails as well. The empty tape is the identity
(`Ddc.run_append`, `Ddc.lawful_append`, `Ddc.lawful_nil`). Lawful tapes
therefore form the morphisms of a category whose objects are control-state
pairs.

**Theorem 11.2** (OE010-10, terminal absorption). No step is admitted after
`T` (`Ddc.terminal_absorbing`, `Ddc.lawful_T_is_last`).

**Theorem 11.3** (DDC-TAPE-01, refusal absorption). After `M` only `C`, `Λ` or
`T` is admitted (`Ddc.refusal_absorbing`).

**Theorem 11.4** (DDC-TAPE-02, well-typed steps). Every step of a lawful tape
satisfies its letter's step law at the state it was taken from
(`Ddc.well_typed_step`).

**Theorem 11.5** (OE010-04, no authority). Every receipt a replay emits
carries `AuthorityEffect.none`, although the type has a second value
(`Ddc.authority_effect_none`); the receipt tape only grows
(`Ddc.receipts_prefix`).

**Theorem 11.6** (OE010-17, no free decrease). If a lawful step lowers
$\Phi_1$ or $\Gamma_2$, its letter is `D` or `Λ` (`Ddc.no_free_decrease`).

*Proof sketch.* `E` starts from $\Phi_1 = \Gamma_2 = 0$; `R` keeps both; `C`
cannot lower either; `I`, `M` and `T` leave the state unchanged. $\square$

**Theorem 11.7** (DDC-TAPE-04, open obstructions need a priced move). From a
state with $\Gamma_2 > 0$ and a non-terminal control, a lawful tape with no `D`
and no `Λ` keeps $\Gamma_2 > 0$ and never terminalizes
(`Ddc.open_needs_priced_move`). This is witness dominance at the level of
tapes: an open obstruction reaches a seal only through a booked loss or a
licensed lift. `test_automaton.py::test_open_obstruction_is_never_sealed_without_a_priced_move`
checks it by exhaustive reachability on a 32-state abstraction.

**Theorem 11.8** (CREDIT). The mnemonic "CREDIT" names the tape
C·R·E·D·I·T; it is only a mnemonic.

- (DDC-TAPE-05) CREDIT is lawful iff each of its six steps satisfies its law
  (`Ddc.credit_lawful_iff`).
- (DDC-TAPE-06) A lawful CREDIT starts from $\Phi_1 = \Gamma_2 = 0$
  (`Ddc.credit_starts_exact`): `E` needs an exact class, `R` keeps the
  diagnostics and `C` cannot lower them, so the residual was exact before `C`.
- (DDC-TAPE-07) Without a loss ledger at `D` it is not lawful
  (`Ddc.credit_needs_ledger`).
- (DDC-TAPE-08) It is realizable (`Ddc.credit_realizable`; Python:
  `demos.credit`, an exact defect on a hollow triangle repaired and then
  booked down to one edge).

CREDIT is therefore the exact-repair tape with a booked descent. It is not a
route for dissolving an obstruction.

**Theorem 11.9** (OE010-16, driver soundness). The §12 driver never proposes
`T` on an open or blind state, proposes `E` only on an exact class, and
proposes `Λ` only with a Law 4 trigger (`Ddc.driver_never_seals_open`,
`Ddc.driver_repairs_only_exact`, `Ddc.driver_lift_trigger`).

## 12. The §23 driver

The first draft generated tapes with a state machine whose table swapped two
classes: it tagged `ActiveClosureFailure` with $\Phi_1 > 0$ and
`ClosedResidual` with $\Gamma_2 > 0$. The corrected driver (OE010-16) proposes:

| Class of the current state | Letters the driver may propose |
|------|------|
| `ExactRepair` ($\Phi_1 = 0$, $\Gamma_2 = 0$) | `E` then `T`; `I` |
| `ClosedResidual` ($\Phi_1 > 0$, $\Gamma_2 = 0$) | `R`, `Λ` (Law 4), `T` to the residual terminal; `I` |
| `ActiveClosureFailure` ($\Gamma_2 > 0$) | `R`, `C`, `D`, `M`; `I`; never `T` |
| detector inadequate | `Λ`, `M`, `C`; `I` |

The four drivers of the first draft read as follows under the laws.
`C·R·E·I·T` (autopoietic) is lawful on an exact defect. `C·R·M·T` (refusal) is
lawful when the refused state has $\Gamma_2 = 0$; on an open state the lawful
record is `C·R·M`. `C·R·Λ·I·T` (self-examination) is lawful from a closed
survivor with a licence when the lifted state has $\Gamma_2 = 0$. `D·I·T`
(allopoietic) is lawful with a loss ledger when the target has $\Gamma_2 = 0$.
The residual-progress guard of the first draft is Theorem 11.6.

## 13. Open laws

These remain open. Bounded checks are recorded as computed fixtures, never as
proofs.

- **Trace equivalence** (DDC-OPEN-01). When do two tapes denote the same
  handling: same terminal, same diagnostic effect, same receipts, same loss
  ledger, same carrier endpoint? No equivalence is defined here.
- **Normal forms** (DDC-OPEN-02). Whether finite tapes reduce to forms such as
  `C·R·E·I·T`, `C·R·M·T`, `C·R·Λ·I·T` and `D·I·T`. No universal normal form is
  assumed.
- **Detector adequacy in general.** Demo 4 covers the constant detector; the
  empty carrier, acyclic collapse, shape-only verifiers and all-green or
  all-open terminalizers remain future fixtures, not results.
- **Separation from rewriting logic**, **lift minimality** and **universal
  obstruction completeness** are research questions (Part IV).

Composition (Theorem 11.1) and the non-authority invariant (Theorem 11.5),
open in the first draft, are now proved.

## 14. Deformations of the window

**Proposition 14.1** (OE010-05). A deformation
$d_i \mapsto d_i + \mu_i$ keeps the window a complex iff
$(d_1 + \mu_1)(d_0 + \mu_0) = 0$, i.e. iff
$d_1 \mu_0 + \mu_1 d_0 + \mu_1 \mu_0 = 0$ (the Maurer–Cartan condition).

*Proof.* Expand and use $d_1 d_0 = 0$. $\square$

`cochain.deformation_obstruction` computes the left-hand side exactly;
`test_cochain.py::test_maurer_cartan_obstruction_detects_unlawful_deformations`
shows a zero deformation passing and a single-entry bump failing.

## Part IV — Positioning

Part IV maps the research neighbourhood. Its statements are positioning, not
verified literature conclusions; no external citation is upgraded to a result.

## 15. Research agenda

Six modules steer further work, each recast as a directed attack rather than
a validation request.

| Module | Question | Relevance to DDC |
|---|------|------|
| A. Higher categories and operads | Which structures model finite control loops without unpriced coherence? | may supply composition laws for tapes; not proof that DDC is an operad |
| B. Sparse $\ell^1$ cochains | How stable are quotient obstructions under perturbation? | diagnostic engines for $\Phi_1$ and $\Gamma_2$ |
| C. Sheaf obstruction | Which Čech or cellular frameworks separate local consistency from global coherence? | detectors for local-green, global-red failures, once covers are declared |
| D. Verified rewriting | How can compiler passes be receipt-preserving operations? | concrete software examples for `E`, `D`, `M`, `T` |
| E. Finite shadows of continua | How can infinite objects be admitted only through finite shadows or oracles? | continuum claims route to `OracleNeeded` |
| F. Prior art and negative results | Has anyone typed the role a computation plays in an obstruction's life? | tests the novelty statement |

Every result from these modules is to be classified as an established
finite-hypothesis theorem, a plausible formalization target, an analogy, a
likely category error, or unsupported; with the exact construction, the
missing adapter data, the smallest demo and the likely counterexample.

## 16. Prior art and the rewriting-logic objection

Five traditions are closest (DDC-POS-01).

- **Rewriting logic and Maude** is the strongest computational neighbour: it
  specifies systems by labelled, potentially conditional rules $t \to t'$
  modulo equations. Such a specification can include obstruction diagnostics,
  witness conditions and receipt fields. DDC supplies one declared combination
  of these choices; this paper proves no separation in expressive power.
- **Constructor Theory** states physics through possible and impossible
  transformations; it is a philosophical analogy with no operation ledger or
  cochain quotient.
- **Structural realism** aligns with the representation-first stance but is
  not mathematical support by itself.
- **Hypergraph rewriting** treats evolution as rule application; its physical
  claim is empirical, not runtime verification.
- **Coalgebra** gives behaviour and observation semantics, a promising target
  for trace semantics, without a cochain obstruction calculus.

Adjacent fields supply candidate law sources: trace monoids and abstract
rewriting (normal forms, confluence), operational semantics and effect
systems (typed letters), provenance semirings and proof-carrying code
(receipts), event structures (concurrency), double categories and string
diagrams (transport), cellular sheaves and chain homotopy (trace
equivalence), discrete Morse theory (cancellation), CEGAR and abstract
interpretation (detector adequacy), and equality saturation (repair search).

The sharpest objection is "DDC is rewriting logic with labels". The concrete
contribution evaluated here is the selected policy: obstruction diagnostics
(§3), typed step guards (§7), chained records (§5), declared licence and ledger
conditions (Laws 4 and 6), refusal control (Theorem 11.3), and terminal
absorption (Theorem 11.2). Theorem 11.5 proves that emitted receipt fields say
`none`; authorization remains outside the model. These choices do not prove
that rewriting logic cannot express DDC. A formal translation and a prior-art
review of the combination remain open.

## 17. Novelty statement

Unsafe: "DDC is a theory of everything", "every process is obstruction
elimination", "representation is all that exists".

Defensible programme claim (DDC-POS-02): DDC formalizes a finite operation
ledger in which every structure-creating, obstruction-exposing,
obstruction-eliminating, obstruction-carrying or obstruction-refusing event is
a typed step with a replayable record that confers no authorization. What may be
distinctive is the combination of six parts:

1. finite cochain diagnostics;
2. typed letters recording what a step did to an obstruction;
3. replayable receipts;
4. proof-assistant and runtime counterparts;
5. machine-readable governance boundaries;
6. a firewall that stops successful representation becoming trusted action.

This stays a programme claim until the prior-art review of Module F is
complete.

## 18. Risks and fences

| Risk | Fence |
|---|--------|
| Universality becomes tautology | an obstruction needs a declared carrier, protected distinction, detector, witness or refusal rule, and terminalizer; DDC must say when it returns `NoRule`, `DetectorInadequate` or `OracleNeeded` |
| "The universe is not creative" needs a negative result | DDC tests whether domains reuse the same letters; it does not prove that no new structure exists |
| The word "algebra" overclaims | the constructed object is a typed trace calculus with proved tape laws; equivalence and normal forms stay open |
| Continuum smuggling | continuum objects need finite shadows, completion receipts or oracle interfaces, else `OracleNeeded` |
| Authority laundering | receipts record conditional decisions; authorization is outside this model. Theorem 11.5 establishes only the constant receipt field |
| Detector inadequacy | a blind detector cannot seal (`BlindDetector`); authority-sensitive uses need a declared adequacy record |

## 19. Prior-art questions

The standing question for literature search: *has any theory defined an
operation alphabet whose symbols classify the role a finite computation played
in an obstruction's life, rather than recording that a transition occurred?*
Compare against rewriting logic, trace monoids, operational semantics, effect
systems, proof-carrying code, provenance semirings, event structures, double
categories, string diagrams, cellular sheaves, chain homotopy, deformation
complexes, discrete Morse theory, process calculi, higher rewriting,
coalgebra, Constructor Theory, hypergraph rewriting and ontic structural
realism. For each, classify and return the construction, the finite
hypotheses, the missing adapter data, the smallest demo and the likely
counterexample. If DDC is rewriting logic with labels, say exactly why; if
not, name the minimal formal object that separates them.

## 20. Final position

DDC is a finite typed trace calculus for obstruction-handling operations. Its
product value is that it records what kind of finite operation was performed
on an obstruction, not only whether a system passed. Its research value is a
possible substrate-independent operation ledger linking cochain obstruction,
rewriting, proof-carrying traces, provenance and authority firewalls. The
warning stands: do not sell the universe; prove trace equivalence, detector
adequacy and the separation from rewriting logic first.

```text
DDC tape = replay evidence · DDC receipt = bounded verification data
DDC terminal = routing terminal · DDC authority = None
```

## 21. Residuals

| ID | Residual | Route |
|--|--------|-----|
| R-DDC-01 | This version's new mathematics: the tape automaton and Part III | discharged here |
| R-DDC-02 | The historical comparison model's `E` law admits class-crossing edits; the paper requires an exact class before `E` | historical comparison gap; resolved in governance contracts; Rust parity separate |
| R-DDC-03 | The historical comparison model's `R` law does not fix $\Gamma_2$ | historical comparison gap; resolved in governance contracts; Rust parity separate |
| R-DDC-04 | The historical comparison model does not enforce Law 8 (no scope laundering by `C`) | historical comparison gap; resolved in governance contracts; Rust parity separate |
| R-DDC-05 | The historical comparison model does not check Laws 3–6, the refusal vocabulary or detector adequacy at step level | historical comparison gap; resolved in governance contracts; Rust parity separate |
| R-DDC-06 | $\Phi_1$ needed a dual witness, not only a primal potential | discharged here: `cochain.phi1_certificate` |
| R-DDC-07 | Proposition 3.2 and Theorem 3.3 have written proofs only; mechanizing them needs linear algebra beyond core Lean | Lean: a later version |

## Appendices

See [`docs/appendices.md`](docs/appendices.md) for the fenced v1.0.3 versions
of the legacy v0.1.0 appendices and worked extensions (former §§18–19 and §§21–22):

| Appendix | Topic | Claim IDs |
|---|---|---|
| [A](docs/appendices.md#a-candidate-adapter-zx-diagrams-to-cochains) | Candidate ZX-to-cochain adapter (not core DDC) | `DDC-OPEN-03` |
| [B](docs/appendices.md#b-observer-gauges-and-dual-witnesses) | Observer gauges and dual witnesses (leaves $\mathbb{Q}$ at $\sqrt{2}$) | `DDC-OPEN-04` |
| [C](docs/appendices.md#c-worked-trajectories) | Worked trajectories: trajectory recording, projection-context congruence, Newton–Leibniz exact $\mathbb{Q}$ tape | `OE010-06`, `OE010-07`, `OE010-08` |
| [D](docs/appendices.md#d-spectral-sequences-skills-and-operads) | Spectral sequences, skill objects, meta-skills, and coloured operads (programme definitions, open) | `OE010-11`–`OE010-15` |

## References

See [`docs/references.md`](docs/references.md). Companion records:
[`paper_claim_ledger.md`](paper_claim_ledger.md) and
[`paper_change_log.md`](paper_change_log.md).

---

# Consolidated Reference Companion (Foundations, Laws, Ledger, Simplicial Semantics & Levels 01–08)

**AuthorityEffect:** `None`. Consolidated from `levels/00`–`03` and `levels/levels_01_to_08_ddc_operators.md`.

---

# 00: Discrete Deformation Calculus (DDC) Foundations & Core Invariants

**AuthorityEffect:** None. Replay evidence and bounded trace records only; no authorization is conferred.

---

## 1. Abstract & Core Thesis

The **Discrete Deformation Calculus (DDC)** records what a finite computation did to a declared obstruction. Rather than evaluating whether external prose or model output is true, DDC tracks state transformations through deterministic, machine-verifiable step receipts committed to cryptographic Merkle execution tapes.

$$\boxed{\textbf{DDC is a typed calculus of what a computation did to an obstruction.}}$$

A conventional status system states only *pass*, *fail*, or *unknown*. DDC asks which finite operational step occurred:
- Did it expose a boundary carrier?
- Did it execute an exact gauge repair?
- Did it project an unresolved residual?
- Did it commit an immutable integration receipt?
- Did it license a structural lift?
- Did it perform a scale descent with an explicit loss ledger?
- Did it emit a typed boundary refusal?
- Did it close on a routing terminal?

This architecture allows error handling and obstruction dynamics to be formally compared across heterogeneous domains without claiming that the domains share an underlying ontology.

---

## 2. Epistemic Posture & Scope Boundaries

> **DDC Epistemic Nonclaims:**
> 1. DDC does **not** prove that physical reality is discrete, or that the universe is a cochain complex.
> 2. DDC does **not** prove quantum mechanics, continuum physics, consciousness, semantic truth, autonomous self-modification, or global topology.
> 3. DDC is **not** authority. A DDC tape is replay evidence; a receipt is bounded verification data; a terminal is a routing terminal. No authorization is conferred.
> 4. *"All problems are obstruction problems"* is an overarching programme thesis, not a mathematical theorem.
> 5. *"The universe is not very creative"* is philosophical motivation, not runtime mathematics.

Every diagnostic in DDC is taken on a declared finite carrier with a declared detector. Claims about trace equivalence, normal forms, detector adequacy in general, and lift minimality remain open research problems.

---

## 3. Mathematical Foundations: The Cochain Window & FOC Diagnostics

When a cochain regime is declared, every computational window is modeled as a 2-stage cochain complex:

$$C^0 \xrightarrow{d_0} C^1 \xrightarrow{d_1} C^2, \qquad d_1 \circ d_0 = 0$$

| Object | Simplicial / Topological Reading | Software & Runtime Reading |
| :---: | :--- | :--- |
| **$C^0$** | 0-chains / vertex potentials | Vertex variables, gauge potentials, local repair parameters |
| **$C^1$** | 1-cochains / edge flows | Edge defects, claim gaps, local residual evaluations |
| **$C^2$** | 2-cochains / face boundaries | Face, cycle, and loop closure defects |

### 3.1 Calculus of Obstruction and Descent (FOC) Diagnostics
For a residual defect $x \in C^1$ with strictly positive edge weights $w \in \mathbb{Q}_{>0}^E$:

1. **Obstruction Mass ($\Phi_1$):**  
   The weighted $\ell^1$ quotient distance of $x$ to the coboundary image $\operatorname{im}(d_0)$:
   $$\Phi_1(x) := \min_{\varphi \in C^0} \sum_{e \in E} w_e \lvert x_e - (d_0 \varphi)_e \rvert$$
2. **Face-Closure Defect ($\Gamma_2$):**  
   The $\ell^1$ norm of the boundary coboundary evaluation:
   $$\Gamma_2(x) := \lVert d_1 x \rVert_1 = \sum_{f \in F} \lvert (d_1 x)_f \rvert$$

### 3.2 Diagnostic Classification
- **`ExactRepair`:** $\Phi_1(x) = 0$ and $\Gamma_2(x) = 0$. The defect lies completely in $\operatorname{im}(d_0)$.
- **`ClosedResidual` (Stabilized Survivor):** $\Phi_1(x) > 0$ and $\Gamma_2(x) = 0$. The defect is a non-trivial 1-cocycle ($x \in \ker d_1 \setminus \operatorname{im} d_0$).
- **`ActiveClosureFailure` (Open Obstruction):** $\Gamma_2(x) > 0$. The defect exhibits non-zero curl across 2-cells. **Witness Dominance:** A positive $\Gamma_2 > 0$ dominates diagnostic classification.

---

## 4. Spanning Forest Duality & Exact Rational Computation

**Proposition (DDC-TAPE-11):** On a finite graph, $\Phi_1$ is attained at a potential $\varphi$ determined by a spanning forest whose edges are all tight. Enumerating spanning forests computes $\Phi_1$ exactly over $\mathbb{Q}$ without floating-point approximations.

**Strong Duality Certificate:** The exact dual problem seeks a flow $y \in \mathbb{Q}^E$ satisfying:
$$d_0^\top y = 0, \qquad \lvert y_e \rvert \le w_e \quad (\forall e \in E)$$
maximizing $\langle y, x \rangle$. By linear programming duality, $\max \langle y, x \rangle = \Phi_1(x)$. The dual optimal solution sets $y_e = \pm w_e$ off the spanning forest and solves the forest edges by flow conservation. Strong duality is verified on every computation.

---

## 5. Discrete Hodge Decomposition over $\mathbb{Q}$

**Theorem (OE010-01, DDC-TAPE-10):** Over $\mathbb{Q}$ with the standard inner product:
$$C^1 = \operatorname{im} d_0 \oplus \operatorname{im} d_1^\top \oplus \mathcal{H}^1, \qquad \mathcal{H}^1 := \ker d_1 \cap \ker d_0^\top$$
Writing $x = x_E + x_C + x_H$:
1. $\Gamma_2(x) > 0 \iff x_C \neq 0$ (the co-exact component is what $\Gamma_2$ measures).
2. $\Phi_1(x) = 0 \iff x_C = 0 \text{ and } x_H = 0$ ($x$ is purely exact).

The letter `E` acts solely on the exact component $x_E$; `R` isolates the harmonic survivor $x_H$; and `C` exposes boundaries that isolate $x_C$.

---

## 6. The Four-Axis Separation Law

To prevent semantic conflation, DDC strictly segregates state along four independent axes:

$$\boxed{\textbf{DiagnosticClass} \neq \textbf{RoutingTerminal} \neq \textbf{ExtensionStatus} \neq \textbf{AuthorityStatus}}$$

1. **DiagnosticClass:** Mathematical property of the state vector ($\Phi_1, \Gamma_2$).
2. **RoutingTerminal:** Engine control state (e.g. `CheckPassed`, `RequiresLift`, `Refused`).
3. **ExtensionStatus:** Status under the 12 extension audit conditions ($M_k \to M_{k+1}$).
4. **AuthorityStatus:** Sovereign governance effect (strictly `AuthorityEffect: None` across all computational steps).

---

# 01: DDC Runtime Laws, Tape Theorems & Verification Demos

**AuthorityEffect:** None. Transition system laws, Lean 4 tape theorems, and minimal finite verification benchmarks only; no authorization is conferred.

---

## 1. The Eight Runtime Laws of DDC

Every valid DDC execution tape is governed by a finite-control transition system obeying eight formal laws:

1. **Law 1 (Trace Typing — OE010-03):**  
   Every letter carries its input class, output class, required witnesses, and refusal conditions. Every lawful step satisfies its letter's step law (`Ddc.well_typed_step`).
2. **Law 2 (Terminal Absorption — OE010-10):**  
   After `T` no letter is admitted. `T` is strictly the terminal element of a lawful tape (`Ddc.lawful_T_is_last`, `Ddc.terminal_absorbing`).
3. **Law 3 (Refusal Absorption — DDC-TAPE-01):**  
   Following refusal `M`, only `C` (change scope), `Λ` (licensed lift), or `T` (terminalize) may follow (`Ddc.refusal_absorbing`). Retrying unpriced operations is prohibited.
4. **Law 4 (Lift Trigger Law):**  
   Letter `Λ` requires both a valid discrete licence and an audited trigger: the pre-state must be a `ClosedResidual` or have an inadequate detector (`Ddc.L_needs_licence_and_trigger`).
5. **Law 5 (Integration Requires Receipt):**  
   Letter `I` requires an explicit, cryptographically verifiable step receipt (`Ddc.I_needs_receipt`).
6. **Law 6 (Descent Requires Loss Ledger):**  
   Letter `D` requires an explicit loss ledger $L_{\text{adapter}}$ accounting for all dropped coordinates and computed loss scalar $L(x)$ (`Ddc.D_needs_ledger`).
7. **Law 7 (Exact Repair Discharges):**  
   Letter `E` requires an exact pre-state ($\Phi_1 = 0, \Gamma_2 = 0$), preserves the carrier, and produces an all-zero defect vector and $\Phi_1 = \Gamma_2 = 0$. A gauge repair cannot cross classes (`Ddc.E_gauge_repair_discharges`).
8. **Law 8 (Context Exposure Is Not Repair):**  
   Letter `C` modifies the carrier and never decreases $\Phi_1$ or $\Gamma_2$ (`Ddc.C_changes_carrier`, `Ddc.C_is_not_repair`). Hiding an obstruction by window shrinking is prohibited as scope laundering.

### Refinement of Historical Comparison Laws (Theorem 7.1, DDC-TAPE-03)
Every step admitted by the canonical paper laws strictly refines the deposited historical comparison specifications (`engineLaw` in Lean, `engine_violations` in Python):
- Historical models permitted class-crossing edits under `E` and lacked the $\Gamma_2$ invariance fence under `R`.
- DDC paper laws enforce strict pre-condition checks and multi-axis invariants (`Ddc.paper_refines_engine`).

---

## 2. Tape Automaton & Formal Tape Theorems

**Definition 10.1 (Tape Automaton):** A tape runs from a control state in $\{\text{Open}, \text{Refused}, \text{Terminalized}\}$ over an abstract data state. `T` moves control to `Terminalized`; `M` moves control to `Refused`; `C` or `Λ` transitions `Refused` back to `Open`. Replay stops deterministically at the first unlawful step.

### Lean 4 Tape Theorems (Zero Axioms outside `propext`, `Quot.sound`)

| Claim ID | Theorem Name | Formal Lean 4 Declaration | Core Content & Meaning |
| :--- | :--- | :--- | :--- |
| **OE010-03** | Composition Law | `Ddc.run_append`<br>`Ddc.lawful_append`<br>`Ddc.lawful_nil` | Replaying $t_1 t_2$ equals replaying $t_2$ from the end of $t_1$. Lawful tapes form the morphisms of a category. |
| **OE010-10** | Terminal Absorption | `Ddc.terminal_absorbing`<br>`Ddc.lawful_T_is_last` | `Terminalized` control admits no further operations; `T` is the unique terminal letter. |
| **DDC-TAPE-01** | Refusal Absorption | `Ddc.refusal_absorbing` | After `M`, the tape admits only $\{C, \Lambda, T\}$. |
| **DDC-TAPE-02** | Well-Typed Steps | `Ddc.well_typed_step` | Every step in a lawful tape satisfies its letter law. |
| **OE010-04** | Sovereign Authority Invariant | `Ddc.authority_effect_none` | Every emitted step receipt unconditionally carries `AuthorityEffect: None`. |
| **OE010-17** | No Free Decrease | `Ddc.no_free_decrease` | If a lawful step decreases $\Phi_1$ or $\Gamma_2$, its letter is strictly `D` or `Λ`. |
| **DDC-TAPE-04** | Open Obstructions Need Priced Moves | `Ddc.open_needs_priced_move` | From $\Gamma_2 > 0$, any lawful tape without `D` and without `Λ` preserves $\Gamma_2 > 0$ and never seals. |
| **OE010-16** | Driver Soundness | `Ddc.driver_never_seals_open`<br>`Ddc.driver_repairs_only_exact`<br>`Ddc.driver_lift_trigger` | Algorithmic driver never proposes `T` on open/blind states, proposes `E` only on exact states, and requires Law 4 triggers for `Λ`. |

### The C·R·E·D·I·T Tape Theorems
The canonical sequence `C·R·E·D·I·T` is governed by four exact theorems:
1. **DDC-TAPE-05 (Equivalence):** CREDIT is lawful if and only if each of its six constituent steps satisfies its letter law (`Ddc.credit_lawful_iff`).
2. **DDC-TAPE-06 (Exact Start):** A lawful CREDIT tape must start from $\Phi_1 = 0, \Gamma_2 = 0$ (`Ddc.credit_starts_exact`).
3. **DDC-TAPE-07 (Mandatory Ledger):** Omitting the loss ledger at step `D` renders the entire CREDIT tape unlawful (`Ddc.credit_needs_ledger`).
4. **DDC-TAPE-08 (Realizability):** CREDIT is realizable on finite complexes (e.g. `demos.credit`, repairing an exact defect on a triangle and booking loss to one edge) (`Ddc.credit_realizable`).

---

## 3. The Five Minimal Finite Verification Demos

The DDC test suite pins runtime behavior across five minimal canonical complexes (`code/ddc/demos.py`, `test_fsm_and_demos.py`):

```mermaid
graph TD
  D1["Demo 1: Boundary Cancellation<br>Two Triangles<br>C -> R -> E -> T (CheckPassed)"]
  D2["Demo 2: Curvature Obstruction<br>Filled Triangle (Gamma2 = 3)<br>C -> R -> M (Refused)"]
  D3["Demo 3: Stabilized Survivor<br>Hollow Square (Phi1 = 1)<br>C -> R -> T (Residual Terminal)"]
  D4["Demo 4: Detector Collapse<br>Constant Zero Detector<br>C -> M (Refused)"]
  D5["Demo 5: Scale Descent With Loss<br>4-Edge to 2-Edge Path<br>D -> I -> T (Loss = 7/4)"]
```

### Demo 1 — Boundary Cancellation (Two Triangles Sharing an Edge)
- **Carrier:** Two oriented triangles sharing an internal edge $e_{\text{shared}}$.
- **Lawful Path:** $C \longrightarrow R \longrightarrow E \longrightarrow T \implies$ routes to `CheckPassed` ($\Phi_1 = 0, \Gamma_2 = 0$).
- **Falsifier:** Supplying an edge flow with non-zero curl around one face ($\Gamma_2 = 1$) causes `E` to be rejected as `ExactRepairFromNonExactClass`, forcing the lawful tape $C \longrightarrow R \longrightarrow M$.

### Demo 2 — Local Green, Global Red (Filled Triangle)
- **Carrier:** A single 2-simplex with 1-cochain value $1$ on all three boundary edges.
- **Topology:** Each edge is locally consistent, yet $(d_1 x)(f) = 3$. Hence $\Gamma_2 = 3$ and $\Phi_1 = 3$.
- **Lawful Path:** $C \longrightarrow R \longrightarrow M$ with reason `REFUSED_NON_ZERO_CURL`.
- **Falsifier:** Attempting to append `T` is rejected as `TerminalizedOpenResidual`. A refusal does not license a terminal seal.

### Demo 3 — Stabilized Survivor (Hollow Square)
- **Carrier:** A 1-skeleton 4-cycle with no interior 2-cell, carrying a unit defect on one edge ($\Phi_1 = 1, \Gamma_2 = 0$).
- **Lawful Path:** $C \longrightarrow R \longrightarrow T \implies$ lawfully seals on `ResidualTerminal`.
- **Licensed Lift:** A licensed capacity lift away from the cycle, $C \longrightarrow R \longrightarrow \Lambda \longrightarrow T$, re-measures $\Phi_1 = 1$ and seals on `ResidualTerminal`.
- **Falsifiers:** An unlicensed lift is rejected (`UnlicensedLift`). Attaching a bounding 2-cell creates an open defect ($\Gamma_2 = 1$), blocking `T`.

### Demo 4 — Detector Collapse (Blind Detector)
- **Carrier:** Hollow square with unit survivor, evaluated by a defective detector that unconditionally reports zero.
- **Lawful Path:** $C \longrightarrow M$ with reason `REFUSED_DETECTOR_INADEQUATE`.
- **Falsifier:** Attempting to seal $C \longrightarrow M \longrightarrow T$ is rejected as `BlindDetector`. A licensed detector lift $C \longrightarrow \Lambda \longrightarrow T$ restores measurement and seals honestly.

### Demo 5 — Descent with Loss (Path Coarsening)
- **Carrier:** A 4-edge path carrying defect $(1, 2, 3/2, 1/4)$, projected to a 2-edge path.
- **Lawful Path:** $D \longrightarrow I \longrightarrow T$ with an audited loss ledger booking loss scalar $L(x) = 7/4$.
- **Falsifier:** Executing $D$ without a loss ledger is refused (`MissingLossLedger`), forcing the tape $M \longrightarrow T$ with reason `REFUSED_MISSING_LOSS_LEDGER`.

---

## 4. Deformation of the Window (Maurer–Cartan Invariant)

**Proposition 14.1 (OE010-05):** A deformation of the coboundary operators $d_0 \mapsto d_0 + \mu_0$ and $d_1 \mapsto d_1 + \mu_1$ preserves chain complex exactness ($(d_1 + \mu_1) \circ (d_0 + \mu_0) = 0$) if and only if the Maurer–Cartan perturbation condition is satisfied:

$$d_1 \mu_0 + \mu_1 d_0 + \mu_1 \mu_0 = 0$$

`cochain.deformation_obstruction` computes this obstruction tensor over $\mathbb{Q}$, verifying that arbitrary or untested operator shifts are rejected by the calculus.

---

## 5. Epistemic Scope & Nonclaims

```text
DDC runtime laws govern finite trace validity on declared complexes.
They do not prove that physical reality is discrete or continuous.
A lawful tape is replay evidence; it confers no authorization.
```

---

# 02: DDC Complete Claim Ledger & Mechanization Map

**AuthorityEffect:** None. Complete claim ledger, formal Lean 4 declarations, and Python test bindings only; no authorization is conferred.

---

## 1. Epistemic Status Vocabulary

Every claim in the Discrete Deformation Calculus is assigned an explicit, un-promoted epistemic status:

- **Definition:** Declared mathematical construct, convention, or notation.
- **Finite Theorem:** Mechanized in Lean 4 without Mathlib axioms (strictly using $\{`propext`, `Quot.sound`\}$), or verified by an exact finite proof over $\mathbb{Q}$ and bound to a unit test.
- **Conditional Theorem:** Mathematically proved strictly under stated finite assumptions.
- **Computed Fixture:** Exact numerical or algebraic result verified for explicitly supplied finite data.
- **Model Consequence:** Follows within a declared software architecture or simulation harness.
- **Positioning:** Grounding relative to adjacent academic literature; not claimed as an empirical result.
- **Scope:** Operational boundary or domain delimiter.
- **Open Problem:** Stated conjecture or unproven research direction; zero proof or empirical validity is claimed.

---

## 2. Complete Claim Ledger & Mechanization Map

### Part I — The Calculus & Topological Invariants

| Claim ID | Epistemic Status | Formal Statement | Lean 4 Declaration | Python Test / Proof Binding |
| :--- | :--- | :--- | :--- | :--- |
| **OE010-01** | Finite theorem | Over $\mathbb{Q}$, $C^1 = \operatorname{im} d_0 \oplus \operatorname{im} d_1^\top \oplus \mathcal{H}^1$ with $\mathcal{H}^1 = \ker d_1 \cap \ker d_0^\top$. | Written proof; `cochain.hodge_split` | `test_cochain.py::test_hodge_split_is_orthogonal_and_matches_the_classes` |
| **OE010-02** | Scope | CODA primitives are used strictly in their defined sense. | Scope definition | Monograph §1, §3 |
| **OE010-03** | Finite theorem | Replay composes; empty tape is identity; lawful tapes form a category. | `Ddc.run_append`<br>`Ddc.lawful_append`<br>`Ddc.lawful_nil` | `test_automaton.py::test_lawful_append` |
| **OE010-04** | Finite theorem | Every emitted step receipt unconditionally carries `AuthorityEffect: None`. | `Ddc.authority_effect_none` | `test_automaton.py::test_run_tape_stops_at_the_first_unlawful_step_and_chains_receipts` |
| **OE010-05** | Finite theorem | A deformation preserves complex exactness iff Maurer–Cartan condition vanishes ($d_1 \mu_0 + \mu_1 d_0 + \mu_1 \mu_0 = 0$). | Written proof; `cochain.deformation_obstruction` | `test_cochain.py::test_maurer_cartan_obstruction_detects_unlawful_deformations` |
| **OE010-09** | Definition | DDC regime, step, tape, and lawfulness definitions. | `Ddc.run`<br>`Ddc.stepLaw` | `code/ddc/automaton.py` |
| **OE010-10** | Finite theorem | Terminal absorption: nothing is admitted following terminalization letter `T`. | `Ddc.terminal_absorbing`<br>`Ddc.lawful_T_is_last` | `test_automaton.py::test_terminal_and_refusal_absorption` |
| **DDC-TAPE-10** | Finite theorem | $\Gamma_2 > 0 \iff x_C \neq 0$; $\Phi_1 = 0 \iff x_C = 0 \land x_H = 0$. | Written proof | `test_cochain.py::test_hodge_split_is_orthogonal_and_matches_the_classes` |
| **DDC-TAPE-11** | Finite theorem | $\Phi_1$ on a finite graph is attained at a spanning-forest potential; exact over $\mathbb{Q}$. | Dual witness optimization | `test_cochain.py::test_phi1_is_gauge_invariant_and_matches_brute_force_on_small_grids`<br>`test_cochain.py::test_phi1_certificates_close_the_duality_gap_exactly` |
| **DDC-TAPE-03** | Finite theorem | Every paper-lawful step refines the deposited historical comparison specification. | `Ddc.paper_refines_engine` | `test_automaton.py::test_paper_laws_refine_the_engine_laws_on_every_step` |

---

### Part II — The Operational Letters ($\mathcal{A}_{\mathrm{DDC}}$)

| Claim ID | Epistemic Status | Formal Statement | Lean 4 Declaration | Python Test / Proof Binding |
| :--- | :--- | :--- | :--- | :--- |
| **DDC-E-01** | Finite theorem | Exact defect has potential unique up to one constant per component. | Spanning tree potential | `test_letter_modules.py::test_exact_potentials_are_unique_up_to_a_constant_per_component` |
| **DDC-E-02** | Finite theorem | Repairing with a potential of the defect leaves zero. | `Ddc.E_gauge_repair_discharges` | `test_exact_repair.py::test_exact_repair_cycle_zero_curl` |
| **DDC-E-03** | Finite theorem | Gauge moves preserve $d_1 x$ and exactness; cannot cross classes. | `Ddc.E_gauge_preserves_closure`<br>`Ddc.E_gauge_preserves_exactness` | `test_exact_repair.py::test_gauge_preserves_diagnostics` |
| **DDC-E-04** | Finite theorem | Defect not in $\operatorname{im} d_0$ is refused with `REFUSED_NON_ZERO_CURL`. | `Ddc.E_triangle_open_not_exact` | `test_exact_repair.py::test_exact_repair_refusal_non_zero_curl` |
| **DDC-E-05** | Finite theorem | Exact repair is idempotent. | `Ddc.E_repair_idempotent` | `test_exact_repair.py::test_exact_repair_idempotent` |
| **DDC-R-01** | Finite theorem | Unique three-way Hodge split into exact, co-exact, and harmonic components. | Direct sum decomposition | `test_cochain.py::test_hodge_split_is_orthogonal_and_matches_the_classes` |
| **DDC-R-02** | Finite theorem | Canonical `R` move preserves $\Gamma_2$, $\Phi_1$, and diagnostic class. | `Ddc.R_gauge_move_is_lawful`<br>`Ddc.R_keeps_diagnostics`<br>`Ddc.R_keeps_class` | `test_letter_modules.py::test_graph_projector_keeps_one_coordinate_per_independent_cycle` |
| **DDC-R-03** | Finite theorem | Exact component plus residual component equals raw defect. | Defect conservation | `test_letter_modules.py::test_projection_conserves_the_defect` |
| **DDC-R-04** | Finite theorem | Residual projection is idempotent. | Coordinate projection | `test_letter_modules.py::test_graph_projector_keeps_one_coordinate_per_independent_cycle` |
| **DDC-R-05** | Finite theorem | Terminalizing an unchanged non-exact state cannot yield `CheckPassed`. | Residual terminal seal | `test_automaton.py::test_run_tape_stops_at_the_first_unlawful_step_and_chains_receipts` |
| **DDC-R-06** | Finite theorem | Register has $b_1$ cycle coordinates, all zero iff defect is exact. | Betti number computation | `test_cochain.py::test_a_hollow_cycle_carries_a_closed_residual` |
| **DDC-C-01** | Finite theorem | Internal, boundary, and external edges partition edge set disjointly. | Set partition proof | `test_context_exposure.py::test_context_window_disjoint_partition` |
| **DDC-C-02** | Finite theorem | Internal edits leave boundary interface cochain invariant. | Boundary immobility | `test_letter_modules.py::test_exposure_is_read_only_and_internal_edits_keep_the_boundary` |
| **DDC-C-03** | Finite theorem | Agreeing exposures glue uniquely; disagreement is refused. | Sheaf gluing property | `test_letter_modules.py::test_context_exposure_glues_agreeing_windows_uniquely` |
| **DDC-C-04** | Finite theorem | Exposure is strictly read-only; never mutates ambient cochain. | Projection immobility | `test_context_exposure.py::test_exposure_is_read_only` |
| **DDC-C-05** | Finite theorem | $\partial_E(W_1 \cap W_2) \subseteq \partial_E W_1 \cup \partial_E W_2$. | `Ddc.C_boundary_of_intersection` | `test_letter_modules.py::test_boundary_of_an_intersection_lies_in_the_union_of_boundaries` |
| **DDC-C-06** | Finite theorem | Lawful `C` modifies carrier and never lowers $\Phi_1$ or $\Gamma_2$ (Law 8). | `Ddc.C_is_not_repair`<br>`Ddc.C_changes_carrier` | `test_automaton.py::test_context_exposure_cannot_lower_defect` |
| **DDC-I-01** | Finite theorem | Tape and replay receipts grow monotonically (prefix growth). | `Ddc.I_commit_prefix`<br>`Ddc.I_receipts_prefix`<br>`Ddc.receipts_prefix` | `test_automaton.py::test_replay_is_deterministic` |
| **DDC-I-02** | Model consequence | Checkpoint verification detects tail truncation, rehashed replacement, and corruption. | Preimage resistance | `test_review_regressions.py::test_tape_checkpoint_detects_rehashed_replacement_and_truncation` |
| **DDC-I-03** | Finite theorem | Replay is completely deterministic, head hash included. | Deterministic replay | `test_automaton.py::test_replay_is_deterministic`<br>`test_fsm_and_demos.py` |
| **DDC-I-04** | Finite theorem | Unlawful steps are not committed; `I` requires an explicit receipt. | `Ddc.I_needs_receipt` | `test_automaton.py::test_run_tape_stops_at_the_first_unlawful_step_and_chains_receipts` |
| **DDC-L-01** | Finite theorem | Zero-padding inclusion preserves $\ell^1$ norm and old inner products. | `Ddc.L_pad_preserves_l1` | `test_letter_modules.py::test_lift_trigger_law_and_norm_preservation` |
| **DDC-L-02** | Finite theorem | Lawful `Λ` strictly requires both an explicit licence and a Law 4 trigger. | `Ddc.L_needs_licence_and_trigger` | `test_letter_modules.py::test_lift_trigger_law_and_norm_preservation` |
| **DDC-L-03** | Finite theorem | Newly introduced coordinates are orthogonal to image of lift. | Disjoint support proof | `test_letter_modules.py::test_new_lift_coordinates_are_orthogonal_to_the_old_image` |
| **DDC-L-04** | Finite theorem | Unlicensed or untriggered lift fails closed, returning original vector. | Fail-closed security | `test_structural_lift.py::test_unlicensed_lift_refusal` |
| **DDC-TAPE-09** | Finite theorem | Commuting extension: lifted residual exact $\implies$ pre-lift residual exact. Extending lift cannot exactify non-exact residual. | `Ddc.L_cannot_exactify` | `test_letter_modules.py::test_lift_cannot_exactify_a_non_exact_residual` |
| **DDC-D-01** | Finite theorem | Loss scalar $L(x) \ge 0$. | `Ddc.loss` | `test_letter_modules.py::test_loss_is_never_negative` |
| **DDC-D-02** | Finite theorem | Descent is lossless iff dropped tail coordinates are all zero. | `Ddc.D_lossless_iff`<br>`Ddc.l1_eq_zero_iff` | `test_descent.py::test_lossless_descent_iff_dropped_zero` |
| **DDC-D-03** | Finite theorem | Projecting twice equals projecting once ($\pi \circ \pi = \pi$). | `Ddc.D_projection_idempotent` | Projection idempotent |
| **DDC-D-04** | Finite theorem | Non-zero loss never yields `LOSSLESS_DESCENT`; lawful `D` carries ledger. | `Ddc.D_needs_ledger` | `test_descent.py::test_descent_with_positive_loss`<br>`test_letter_modules.py::test_descent_books_its_ledger` |
| **DDC-M-01** | Finite theorem | Lawful `M` leaves state unchanged, names a closed reason, and transitions control to `Refused`. | `Ddc.M_preserves_state`<br>`Ddc.M_refuses` | `test_typed_refusal.py::test_refusal_preserves_state` |
| **DDC-M-02** | Definition | Ungrounded locus is an intake refusal and never enters the execution tape. | Pre-admission gate | `test_letter_modules.py::test_ungrounded_locus_is_an_intake_refusal_that_never_enters_the_tape` |
| **DDC-M-03** | Computed fixture | Missing witness produces `REFUSED_INVALID_WITNESS`. | Refusal mapping | `test_typed_refusal.py::test_refusal_invalid_witness` |
| **DDC-M-04** | Computed fixture | Cost above budget produces `REFUSED_BUDGET_EXHAUSTED`. | Budget gate | `test_typed_refusal.py::test_refusal_budget_exhausted` |
| **DDC-T-01** | Conditional theorem | Per-step charge $\ge \varepsilon > 0 \implies \le \lfloor B_0 / \varepsilon \rfloor$ charged steps. | Bounded descent | `test_letter_modules.py::test_budget_bounds_the_number_of_charged_steps` |
| **DDC-T-02** | Computed fixture | Zero residual, $\Gamma_2 = 0$, adequate detector yields `LOCAL_GREEN_FOR_SCOPE` with unlicensed authority terminal. | Simple terminal policy | `test_terminalization.py::test_terminal_local_green`<br>`test_letter_modules.py::test_terminal_evaluator_refuses_to_seal_open_or_blind_states` |
| **DDC-T-03** | Computed fixture | Non-decreasing residual over lookback window halts with `HALTED_STAGNANT_PROGRESS`. | Stagnation detector | `test_terminalization.py::test_terminal_stagnant_progress` |
| **DDC-T-04** | Finite theorem | `T` seals: control becomes `Terminalized` and admits nothing. | `Ddc.T_seals`<br>`Ddc.terminal_absorbing` | `test_automaton.py::test_terminal_absorbing` |
| **DDC-T-05** | Finite theorem | Lawful `T` keeps state, requires $\Gamma_2 = 0$, adequate detector, lands on exact or closed class. | `Ddc.T_never_seals_open`<br>`Ddc.T_routing` | `test_automaton.py::test_t_never_seals_open_obstruction` |
| **DDC-T-06** | Finite theorem | `CanContinue_n` holds iff all 9 conjuncts hold; conjuncts are strict booleans. | `Ddc.canContinue_iff` | `test_letter_modules.py::test_can_continue_is_the_conjunction_of_the_nine_named_conjuncts`<br>`test_review_regressions.py::test_explicit_continuation_facts_gate_terminal_admission` |

---

### Part III — Tape Laws & The C·R·E·D·I·T Sequence

| Claim ID | Epistemic Status | Formal Statement | Lean 4 Declaration | Python Test / Proof Binding |
| :--- | :--- | :--- | :--- | :--- |
| **DDC-TAPE-01** | Finite theorem | After refusal `M`, only letters in $\{C, \Lambda, T\}$ are admitted. | `Ddc.refusal_absorbing` | `test_automaton.py::test_terminal_and_refusal_absorption` |
| **DDC-TAPE-02** | Finite theorem | Every step of a lawful tape satisfies its letter law. | `Ddc.well_typed_step` | Trace step induction |
| **OE010-17** | Finite theorem | Only `D` or `Λ` may lower $\Phi_1$ or $\Gamma_2$ (no free decrease). | `Ddc.no_free_decrease` | `test_automaton.py::test_no_free_decrease` |
| **DDC-TAPE-04** | Finite theorem | From $\Gamma_2 > 0$, any lawful tape without `D` or `Λ` keeps $\Gamma_2 > 0$ and never terminalizes. | `Ddc.open_needs_priced_move` | `test_automaton.py::test_open_obstruction_is_never_sealed_without_a_priced_move` |
| **DDC-TAPE-05** | Finite theorem | CREDIT tape is lawful iff each of its six steps satisfies its letter law. | `Ddc.credit_lawful_iff` | Tape conjunction proof |
| **DDC-TAPE-06** | Finite theorem | A lawful CREDIT tape must start from $\Phi_1 = 0, \Gamma_2 = 0$. | `Ddc.credit_starts_exact` | `test_automaton.py::test_credit_is_lawful_only_from_an_exact_start` |
| **DDC-TAPE-07** | Finite theorem | CREDIT without a loss ledger at `D` is not lawful. | `Ddc.credit_needs_ledger` | `test_fsm_and_demos.py::test_credit_needs_an_exact_start_and_a_booked_descent` |
| **DDC-TAPE-08** | Finite theorem | CREDIT is realizable on finite complexes. | `Ddc.credit_realizable` | `demos.credit` |
| **OE010-16** | Finite theorem | Algorithmic driver never proposes `T` on open/blind states, `E` off exact, or `Λ` without a trigger. | `Ddc.driver_never_seals_open`<br>`Ddc.driver_repairs_only_exact`<br>`Ddc.driver_lift_trigger` | `test_fsm_and_demos.py::test_driver_never_seals_open_or_blind_states_and_repairs_only_exact_ones` |

---

### Part IV — Open Problems & Research Fences

| Claim ID | Epistemic Status | Formal Topic & Research Fence | Current State |
| :--- | :--- | :--- | :--- |
| **DDC-OPEN-01** | Open problem | Trace equivalence: conditions under which two distinct tapes denote identical handling. | Unproved; no equivalence assumed. |
| **DDC-OPEN-02** | Open problem | Normal forms: canonical reduction of finite tapes into standardized sequences. | Unproved; no universal normal form. |
| **DDC-OPEN-03** | Open problem | ZX-to-cochain adapter: $d_1 \circ d_0 = 0$ verification for affine colour term and exact finite shadow of phases. | Candidate adapter; unmechanized. |
| **DDC-OPEN-04** | Open problem | Finite dual certificate for coordinate vs rotation-invariant observer gauges. | Candidate model; open. |
| **OE010-11** | Open problem | Self-maintenance mode relating `C·R·Λ·I·T` to the $E_\infty$ page of a filtration spectral sequence. | Definition proposal; unmechanized. |
| **OE010-12** | Open problem | Formal representation of skill objects as surviving residual classes. | Definition proposal; open. |
| **OE010-13** | Open problem | Meta-skills as persistence invariants across families of carriers. | Definition proposal; open. |
| **OE010-14** | Open problem | Page-by-page spectral sequence account of licensed cell attachments. | Constrained by Demo 3 and Thm 5.5; open. |
| **OE010-15** | Open problem | Coloured operads of skills with loss-ledger composition. | Conceptual architecture; open. |

---

## 3. Epistemic Scope & Nonclaims

```text
The DDC claim ledger records verified finite theorems and explicit open boundaries.
No claim is promoted from a toy test or simulation into a universal mathematical theorem.
No authorization is conferred.
```

---

# 03: DDC Simplicial Semantics, Operational Runes & Sovereign Rust Delegation

**AuthorityEffect:** None. Simplicial semantics, algebraic invariants, and native Rust math delegation only; no authorization is conferred.

---

## 1. Simplicial & Homotopy Semantics of the 8 Operational Runes

In addition to the finite cochain boundary window reading ($C^0 \to C^1 \to C^2$), the Discrete Deformation Calculus (DDC) alphabet $\mathcal{A}_{\mathrm{DDC}} = \{C, R, E, I, \Lambda, D, M, T\}$ formalizes discrete transformations on simplicial complexes and cellular topologies:

| Rune | Operation | Simplicial & Homotopy Semantics | Invariant Enforced |
| :---: | :--- | :--- | :--- |
| **`C`** | **Contraction** | Homotopy retraction $f: X \to Y$ with $Y \subset X$ | Non-increasing dimension $\|Y\| \le \|X\|$; defect non-expansion. |
| **`R`** | **Refinement** | Barycentric or stellar subdivision of simplicial cells | Preserves Euler characteristic $\chi(X) = \chi(X')$. |
| **`E`** | **Extension** | Adjunction of cells or simplices along declared boundaries | Strict boundary matching $\partial e \subset X$. |
| **`I`** | **Inclusion** | Subcomplex embedding $\iota: A \hookrightarrow X$ | Monic morphism; carrier injectivity. |
| **`Λ`** | **Gauge Shift** | Coordinate reparameterization or basis transformation | Invariance of cohomological classes $[\omega] \in H^*(X)$. |
| **`D`** | **Differential** | Coboundary operator $\delta: C^k \to C^{k+1}$ | Exact nilpotence $\delta^2 = 0$; cochain boundary exactness. |
| **`M`** | **Multiplication** | Discrete cup product $\smile: H^p \times H^q \to H^{p+q}$ | Associativity and graded commutativity. |
| **`T`** | **Transport** | Parallel transport along discrete connections | Holonomy preservation across closed loops. |

---

## 2. The Eight Classical Algebraic Invariant Laws

Every discrete execution trace on simplicial complexes obeys eight fundamental algebraic laws:

1. **Law of Exact Nilpotence:**  
   The coboundary operator $\delta$ satisfies $\delta \circ \delta = 0$ identically in exact rational arithmetic over $\mathbb{Q}$.
2. **Law of Contractivity:**  
   Contraction operations must monotonically decrease or preserve the residual norm: $\|\omega_{t+1}\| \le \|\omega_t\|$.
3. **Law of Carrier Honesty:**  
   Indices, vertex coordinates, and boundary evaluations must reside strictly within declared carrier complex boundaries.
4. **Law of Homotopy Equivalence:**  
   Retractions and structural deformations must preserve fundamental topological invariants, specifically Betti numbers $b_k$.
5. **Law of Finite Operational Closure:**  
   Every operational trace must terminate deterministically within a finite number of discrete steps ($n \le N_{\max}$).
6. **Law of Zero-Float Firewall:**  
   All metric calculations, eigenvalues, residuals, and duality bounds are computed in exact rational arithmetic ($\mathbb{Q}$); floating-point types are strictly forbidden.
7. **Law of Trace Replayability:**  
   Given an initial state $S_0$ and operational rune sequence $w \in \mathcal{A}_{\mathrm{DDC}}^*$, the final state $S_n$ is bit-for-bit reproducible across all execution environments.
8. **Law of Dual Certification:**  
   Any state claimed to attain minimal residual must supply an explicit rational dual certificate vector $y^*$ with zero duality gap.

---

## 3. Sovereign Rust Math Delegation

Under the Clean Architecture rules of the repository, Python orchestrates high-level workflow pipelines, documentation verification, and testing harnesses, while all zero-allocation combinatorial contractions, simplicial boundary reductions, and linear programming calculations are delegated to sovereign native Rust crates under `omega_engine/crates_rs/`:

- **`omega_discrete_deformation_calculus`**:  
   High-performance, zero-allocation processing of operational rune traces, state transitions, and step receipt generation.
- **`omega_solvers`**:  
   Exact rational Simplex and Interior Point linear programming solvers for dual witness certificate extraction without floating-point drift.
- **`omega_homology`**:  
   Boundary matrix reductions, Smith Normal Form calculations, and discrete Hodge Laplacians over $\mathbb{Q}$.
- **`omega_linear_algebra`**:  
   Shape-pure matrix and tensor operations enforcing strict dimension purity.

---

## 4. Claim Hygiene Quadrant

1. **What this supports:**
   - Simplicial homotopy and cellular topological semantics for the 8-letter DDC alphabet.
   - The eight classical algebraic invariant laws governing discrete cochain transformations.
   - Architectural division of labor delegating exact computations to sovereign native Rust crates.
2. **What this does not support:**
   - Does not establish continuum limits or real differential manifolds.
   - Does not license unverified authority escalation (`AuthorityEffect: None`).
3. **The narrowest defensible claim:**
   - DDC provides a mathematically consistent, typed discrete operational trace calculus whose exact rational operations are realized through native Rust crates.
4. **Next test needed:**
   - Run the sovereign Rust crate tests via:
     `cargo test --manifest-path omega_engine/crates_rs/omega_wdp/src/ddc/Cargo.toml`

---

# DDC Levels 01–08 — Consolidated Operational Letters

**AuthorityEffect:** None. Consolidated operator specifications for `E, R, C, I, Λ, D, M, T` (with YAML frontmatter stripped).

---

# DDC Level 01: Letter E — Exact Repair

**AuthorityEffect:** None. Local algebraic gauge adjustment and coboundary elimination only; no external authorization is conferred.  
**Operational Level:** Level 01 (`E`)  
**Mathematical Subspace:** $\operatorname{im}(d_0) \subset C^1(K; \mathbb{Q})$  
**Diagnostic Precondition:** $\Phi_1(x) = 0$ and $\Gamma_2(x) = 0$ (`ExactRepair`)  
**Post-Condition State:** Discharged ($x' = 0$) with zero curl ($d_1 x' = 0$)  
**Governing Laws:** Law 7 (Exact Repair Monotonicity & Discharge), Zero-Curl Fencing  
**Rust Crate Definition:** [`DdcOp::ExactRepair`](../../../../../omega_engine/crates_rs/omega_wdp/src/ddc/dda_alphabet.rs#L38)  

---

## 1. Schematic & Architectural Flow

![Level 01: Exact Repair](images/ddc_01_e_exact_repair.svg)

---

## 2. Mathematical Definition & Potential Integration

Letter `E` acts exclusively on exact 1-cochains within the discrete Hodge decomposition over $\mathbb{Q}$:

$$C^1(K; \mathbb{Q}) = \operatorname{im} d_0 \oplus \operatorname{im} d_1^\top \oplus \mathcal{H}^1$$

`E` removes a defect that lies entirely in the coboundary image $\operatorname{im}(d_0)$. It does not alter or resolve the co-exact component $x_C \in \operatorname{im} d_1^\top$ or the harmonic survivor $x_H \in \mathcal{H}^1$.

Let $K = (V, E, F)$ be a finite oriented 2-complex with coboundary operators:

$$(d_0 \varphi)(u \to v) = \varphi(v) - \varphi(u), \qquad (d_1 x)(f) = \sum_{e \in \partial f} [f : e]\, x(e)$$

where $[f : e] \in \{-1, 1\}$ denotes the orientation of edge $e$ in the boundary of 2-cell $f$. A 1-cochain defect $x \in C^1(K; \mathbb{Q})$ is *exact-repairable* if and only if $x \in \operatorname{im} d_0$, which is equivalent to $\Phi_1(x) = 0$ and $\Gamma_2(x) = 0$.

### Proposition 1.1 (DDC-E-01: Potential Integration)
An exact defect $x$ possesses a 0-cochain potential $\varphi \in C^0(K; \mathbb{Q})$ satisfying $d_0 \varphi = x$, unique up to adding an independent constant on each connected component of $K$.

*Proof.* Let $\varphi_1, \varphi_2 \in C^0$ be two potentials satisfying $d_0 \varphi_1 = x$ and $d_0 \varphi_2 = x$. By linearity of $d_0$:
$$d_0(\varphi_1 - \varphi_2) = d_0 \varphi_1 - d_0 \varphi_2 = x - x = 0$$
For every oriented edge $e = (u \to v) \in E$:
$$(d_0(\varphi_1 - \varphi_2))(u \to v) = (\varphi_1 - \varphi_2)(v) - (\varphi_1 - \varphi_2)(u) = 0 \implies (\varphi_1 - \varphi_2)(v) = (\varphi_1 - \varphi_2)(u)$$
Hence $\varphi_1 - \varphi_2$ is constant along every edge and therefore constant across every connected component of $K$. $\square$

The solver [`ExactRepairSolver`](/atlas/archive/020_finite_obstruction_calculus/070_witnessed_difference_programme/docs/03_deletion_and_archive/source_archive/discrete_deformation_calculus_package/code/ddc/exact_repair.py) deterministically recovers $\varphi$ by breadth-first integration outward from designated gauge roots $\varphi(v_0) = 0$ across spanning forest edges $T \subset K$. The repair transformation:

$$x \mapsto x - d_0 \varphi = 0$$

completely discharges local coboundary tension while leaving the underlying topological 2-complex $K$ invariant.

---

## 3. Transition Fences & Rust Gate Enforcement

The governance contract [`exact_repair_operator.contract.yaml`](../../../../../omega_engine_governance/contracts/contracts_omega_engine_crates/mathematics/discrete_deformation_algebra/exact_repair_operator.contract.yaml) and the sovereign Rust verification engine [`op_verification.rs`](../../../../../omega_engine/crates_rs/omega_wdp/src/ddc/op_verification.rs#L265-L287) enforce strict fail-closed gates:

1. **Carrier Invariance:** $K' = K$. Edges, vertices, and faces are never modified by $E$. Enforced in Rust by:
   ```rust
   if !before.same_carrier(after) {
       return Err(OpViolation::FixedCarrierOpChangedCarrier { op: step.op });
   }
   ```
2. **Pre-State Exactness:** The pre-transition state must belong strictly to the `Exact` diagnostic class ($\Phi_1 = 0, \Gamma_2 = 0$). Class-crossing edits from `ClosedResidual` or `Open` are refused:
   ```rust
   if before_diag.classification != DegreeTrichotomy::Exact || before_diag.gamma != 0 {
       return Err(OpViolation::ExactRepairFromNonExactClass);
   }
   ```
3. **Zero-Curl / Zero-Defect Post-State:** The post-transition state must be fully discharged with an all-zero defect vector:
   ```rust
   if after_diag.classification != DegreeTrichotomy::Exact || after_diag.gamma != 0 {
       return Err(OpViolation::ExactRepairLeftResidual {
           phi_after: after_diag.phi,
           gamma_after: after_diag.gamma,
       });
   }
   if after.residual.iter().any(|&b| b) {
       return Err(OpViolation::ExactRepairLeftDefect);
   }
   ```
4. **Detector Adequacy:** The evaluating detector must be adequate (non-blind). If blind:
   ```rust
   if !before.adequate {
       return Err(OpViolation::BlindDetector);
   }
   ```
5. **Idempotence:** Re-applying $E$ to a repaired state is an exact identity no-op ($E(E(x)) = E(x) = 0$).

### Refinement Over Historical Models
Historical comparison models verified only carrier retention and post-step exactness (`ExactRepairLeftResidual`). Canonical DDC asserts pre-condition exactness, post-condition zeroing, and detector adequacy, making fraud and class-crossing mathematically impossible.

---

## 4. Step Receipt Wire Format (RFC 8785 JSON)

Every successful Level 01 execution produces a machine-verifiable `ExactRepairReceipt`:

```json
{
  "operation": "E",
  "status": "EXACT_REPAIR_DISCHARGED",
  "paper_id": "DDC-E",
  "step_index": 2,
  "carrier_nodes": 4,
  "carrier_edges": 3,
  "defect_norm_before": "5",
  "defect_norm_after": "0",
  "gauge_vertex": "v0",
  "potential_witness": {
    "v0": "0",
    "v1": "2",
    "v2": "-1",
    "v3": "5"
  },
  "repaired": [0, 0, 0],
  "error": null,
  "step_sha256": "0x4a8fe071b7e190334812a83c79e61204d8bb1a48c908311f930e123681324792",
  "authority_effect": "None"
}
```

---

## 5. Formal Theorems, Rust Delegation & Mechanization

| Claim ID | Formal Statement | Lean 4 Theorem | Rust Crate Test | Python Binding |
| :--- | :--- | :--- | :--- | :--- |
| **DDC-E-01** | Exact defect has unique potential up to component constants. | Solved via spanning tree | [`op_verification.rs::honest_exact_repair_verifies`](../../../../../omega_engine/crates_rs/omega_wdp/src/ddc/op_verification.rs#L559) | `test_exact_repair.py::test_exact_repair_on_trees` |
| **DDC-E-02** | If $d_0 \varphi = x$, then $x - d_0 \varphi = 0$. | `Ddc.E_gauge_repair_discharges` | [`op_verification.rs::lying_exact_repair_is_rejected`](../../../../../omega_engine/crates_rs/omega_wdp/src/ddc/op_verification.rs#L578) | `test_exact_repair.py::test_exact_repair_discharges` |
| **DDC-E-03** | Gauge move $x \mapsto x - d_0 \varphi$ preserves $d_1 x$ and exactness; cannot cross classes. | `Ddc.E_gauge_preserves_closure`<br>`Ddc.E_gauge_preserves_exactness` | [`op_verification.rs::exact_repair_from_non_exact_class_is_rejected`](../../../../../omega_engine/crates_rs/omega_wdp/src/ddc/op_verification.rs#L569) | `test_exact_repair.py::test_gauge_preserves_diagnostics` |
| **DDC-E-04** | Non-zero circulation on any cycle $\implies x \notin \operatorname{im}(d_0)$; refused with `REFUSED_NON_ZERO_CURL`. | `Ddc.E_triangle_open_not_exact` | [`op_verification.rs::partial_repair_to_a_survivor_is_not_an_exact_repair`](../../../../../omega_engine/crates_rs/omega_wdp/src/ddc/op_verification.rs#L614) | `test_exact_repair.py::test_exact_repair_refusal_non_zero_curl` |
| **DDC-E-05** | Exact repair is idempotent: repairing zero leaves zero. | `Ddc.E_repair_idempotent` | [`op_verification.rs::exact_repair_may_not_restructure_the_carrier`](../../../../../omega_engine/crates_rs/omega_wdp/src/ddc/op_verification.rs#L647) | `test_exact_repair.py::test_exact_repair_idempotent` |

### Lean 4 Proof Kernel
[`lean4/Ddc/ExactRepair.lean`](/atlas/archive/020_finite_obstruction_calculus/070_witnessed_difference_programme/docs/03_deletion_and_archive/source_archive/discrete_deformation_calculus_package/lean4/Ddc/ExactRepair.lean):
```lean
theorem Ddc.E_gauge_repair_discharges :
  ∀ (x : C¹), is_exact x → (x - d₀ (solve_potential x)) = 0
```

### Sovereign Rust Test Bindings
- [`omega_engine/crates_rs/omega_wdp/src/ddc/op_verification.rs`](../../../../../omega_engine/crates_rs/omega_wdp/src/ddc/op_verification.rs):
  - `honest_exact_repair_verifies()`: Verifies valid coboundary potential discharge ($\Phi_1 = 0 \to \Phi_1 = 0$).
  - `exact_repair_from_non_exact_class_is_rejected()`: Asserts that non-zero curl halts with `OpViolation::ExactRepairFromNonExactClass`.
  - `lying_exact_repair_is_rejected()`: Asserts that an unchanged defect is rejected with `OpViolation::ExactRepairLeftDefect`.
  - `partial_repair_to_a_survivor_is_not_an_exact_repair()`: Proves that a stabilized survivor ($\Phi_1 > 0, \Gamma_2 = 0$) cannot be claimed as an exact repair.
  - `exact_repair_may_not_restructure_the_carrier()`: Asserts `OpViolation::FixedCarrierOpChangedCarrier` on unpermitted carrier mutation.

### Python Reference Test Bindings
- [`code/tests/test_exact_repair.py`](/atlas/archive/020_finite_obstruction_calculus/070_witnessed_difference_programme/docs/03_deletion_and_archive/source_archive/discrete_deformation_calculus_package/code/tests/test_exact_repair.py):
  - `test_tree_potential_integration_discharges_defect()`: Validates exact vanishing on tree.
  - `test_curl_defect_refused_as_non_exact()`: Validates fail-closed refusal on non-zero curl.
  - `test_exact_repair_idempotent()`: Validates idempotence.

---

## 6. Falsifiers & Counterexamples

- **Non-Exact Pre-State Refusal (Demo 1):** Applying `E` to an open defect ($\Gamma_2 > 0$) causes immediate refusal as `OpViolation::ExactRepairFromNonExactClass`.
- **Lying Claim Rejection:** Claiming repair without zeroing the defect vector is caught by `OpViolation::ExactRepairLeftDefect`.
- **Class-Crossing Edit Rejection:** Rewriting an open or harmonic state directly to zero without gauge descent passes historical comparison models but fails DDC canonical validation (`test_automaton.py::test_engine_checks_less_than_the_paper`).

---

## 7. Epistemic Scope & Nonclaims

```text
E does not claim semantic truth or global correctness of external models or code.
E is a local algebraic gauge adjustment on a declared carrier.
No authorization is conferred.
```

---

# DDC Level 02: Letter R — Residual Projection

**AuthorityEffect:** None. Topological harmonic projection, quotient coordinate tracking, and defect conservation only; no external authorization is conferred.  
**Operational Level:** Level 02 (`R`)  
**Mathematical Subspace:** $\mathcal{H}^1(K; \mathbb{Q}) \cong \ker(d_1) / \operatorname{im}(d_0)$  
**Diagnostic Invariants:** $\Gamma_2(R(x)) = \Gamma_2(x)$, $\Phi_1(R(x)) = \Phi_1(x)$, three-way diagnostic class preservation  
**Defect Decomposition:** $x = x_E + x_R$ where $x_E \in \operatorname{im}(d_0)$ and $x_R \in \mathcal{H}^1$  
**Tie-Break Gate:** Secondary metric $\Xi$ admissible only under primary diagnostic equality  
**Rust Crate Definition:** [`DdcOp::ResidualProjection`](../../../../../omega_engine/crates_rs/omega_wdp/src/ddc/dda_alphabet.rs#L40)  

---

## 1. Schematic & Architectural Flow

![Level 02: Residual Projection](images/ddc_02_r_residual_projection.svg)

---

## 2. Mathematical Definition & Hodge Splitting

Not every defect can or should be eliminated. Letter `R` records what remains of an obstruction while strictly preserving its diagnostic class, preventing unresolved residuals from being silently erased, disguised, or averaged away.

Over $\mathbb{Q}$ with the standard inner product, the 1-cochain space splits into three mutually orthogonal subspaces:

$$C^1 = \operatorname{im} d_0 \oplus \operatorname{im} d_1^\top \oplus \mathcal{H}^1, \qquad \mathcal{H}^1 = \ker d_1 \cap \ker d_0^\top$$

### Proposition 2.1 (DDC-R-01: Unique Three-Way Split)
Every 1-cochain defect $x \in C^1$ splits uniquely into exact ($x_E$), co-exact ($x_C$), and harmonic ($x_H$) parts:
- When no faces are declared ($C^2 = 0$), $x_C = 0$ and the decomposition collapses to two parts ($x = x_E + x_H$).
- Along an oriented simple cycle $\gamma = (e_1, e_2, \ldots, e_k)$ of length $k$, the mean circulation is calculated deterministically as:
  $$c_H = \frac{1}{k} \sum_{j=1}^k x(e_j)$$
  yielding the exact deviation $x_E(e_j) = x(e_j) - c_H$ (with $\sum_j x_E(e_j) = 0$) and harmonic residual $x_R(e_j) = c_H$.
- [`cochain.hodge_split`](/atlas/archive/020_finite_obstruction_calculus/070_witnessed_difference_programme/docs/03_deletion_and_archive/source_archive/discrete_deformation_calculus_package/code/ddc/cochain.py) computes this decomposition exactly over $\mathbb{Q}$.

### Canonical Representative & First Betti Number Register
The canonical representative of `R` subtracts the coboundary of a potential matching the defect on a spanning forest $T \subseteq E$. What remains is supported entirely on the chords $E \setminus T$:

### Proposition 2.2 (DDC-R-06: Independent Cycle Coordinates)
For a graph $K = (V, E)$ with $c$ connected components, the residual register possesses exactly:

$$b_1 = |E| - |V| + c$$

coordinates. These coordinates represent the circulations of the defect around the fundamental cycles of the graph with respect to $T$. All $b_1$ coordinates vanish if and only if the defect is exact. [`GraphResidualProjector`](/atlas/archive/020_finite_obstruction_calculus/070_witnessed_difference_programme/docs/03_deletion_and_archive/source_archive/discrete_deformation_calculus_package/code/ddc/residual_projection.py) implements this canonical projection for arbitrary finite graphs.

---

## 3. Transition Fences & Rust Gate Enforcement

The governance contracts [`residual_projection.contract.yaml`](../../../../../omega_engine_governance/contracts/contracts_omega_engine_crates/mathematics/discrete_deformation_algebra/residual_projection.contract.yaml) and [`tie_r.contract.yaml`](../../../../../omega_engine_governance/contracts/contracts_omega_engine_crates/mathematics/discrete_deformation_algebra/tie_r.contract.yaml), together with [`op_verification.rs`](../../../../../omega_engine/crates_rs/omega_wdp/src/ddc/op_verification.rs#L288-L309), enforce strict conservation:

1. **Carrier Invariance:** The carrier complex $K$ remains identical ($K' = K$):
   ```rust
   if !before.same_carrier(after) {
       return Err(OpViolation::FixedCarrierOpChangedCarrier { op: step.op });
   }
   ```
2. **Mass Invariance ($\Phi_1$):** `R` is a projection, not a repair; it must not move $\Phi_1$:
   ```rust
   if before_diag.phi != after_diag.phi {
       return Err(OpViolation::ResidualProjectionChangedMass {
           phi_before: before_diag.phi,
           phi_after: after_diag.phi,
       });
   }
   ```
3. **Closure Invariance ($\Gamma_2$):** `R` does not alter face closure defects:
   ```rust
   if before_diag.gamma != after_diag.gamma {
       return Err(OpViolation::ResidualProjectionChangedClosure {
           gamma_before: before_diag.gamma,
           gamma_after: after_diag.gamma,
       });
   }
   ```
4. **Detector Adequacy:** Projection requires an adequate (non-blind) detector:
   ```rust
   if !before.adequate {
       return Err(OpViolation::BlindDetector);
   }
   ```
5. **$\Xi$ Secondary Tie-Break Precondition:**  
   Secondary metric $\Xi$ is admissible to select between candidate paths $A$ and $B$ **only** under strict equality of primary diagnostics:
   $$\Phi_1(\text{cand}_A) = \Phi_1(\text{cand}_B) \quad \land \quad \Gamma_2(\text{cand}_A) = \Gamma_2(\text{cand}_B)$$
   If primary diagnostics differ, $\Xi$ cannot override primary worsening, as verified by [`omega_discrete_deformation_calculus/src/mub_cochain.rs`](../../../../../omega_engine/crates_rs/omega_wdp/src/ddc/mub_cochain.rs).

---

## 4. Step Receipt Wire Format (RFC 8785 JSON)

Every successful Level 02 projection emits a machine-verifiable `ResidualProjectionReceipt`:

```json
{
  "operation": "R",
  "status": "RESIDUAL_RETAINED",
  "paper_id": "DDC-R",
  "step_index": 1,
  "raw_norm": "3",
  "exact_norm": "0",
  "residual_norm": "3",
  "phi1": "3",
  "gamma2": "0",
  "carrier_nodes": 3,
  "carrier_edges": 3,
  "independent_cycles": 1,
  "fundamental_circulations": [
    "3"
  ],
  "step_sha256": "0x51c72f10b2efd147bb063cf4da1ef5223ab8179269ef5049b736b04e67d264f3",
  "authority_effect": "None"
}
```

---

## 5. Formal Theorems, Rust Delegation & Mechanization

| Claim ID | Formal Statement | Lean 4 Theorem | Rust Crate Test | Python Binding |
| :--- | :--- | :--- | :--- | :--- |
| **DDC-R-01** | Unique orthogonal Hodge split into exact, co-exact, and harmonic parts. | Mechanized in `Ddc` algebra | [`mub_cochain.rs::tests`](../../../../../omega_engine/crates_rs/omega_wdp/src/ddc/mub_cochain.rs) | `test_cochain.py::test_hodge_split_is_orthogonal` |
| **DDC-R-02** | Canonical R move is a gauge move: preserves $\Gamma_2$, $\Phi_1$, and diagnostic class. | `Ddc.R_gauge_move_is_lawful`<br>`Ddc.R_preserves_gamma2` | [`op_verification.rs::residual_projection_that_repairs_is_rejected`](../../../../../omega_engine/crates_rs/omega_wdp/src/ddc/op_verification.rs#L670) | `test_letter_modules.py::test_graph_projector_keeps_one_coordinate` |
| **DDC-R-03** | Defect conservation edge-by-edge: $x_{\text{exact}}(e) + x_{\text{residual}}(e) = x_{\text{raw}}(e)$. | Exact rational arithmetic | [`op_verification.rs::tests`](../../../../../omega_engine/crates_rs/omega_wdp/src/ddc/op_verification.rs) | `test_residual_projection.py::test_mixed_harmonic_and_exact_defect` |
| **DDC-R-04** | Projecting the canonical representative again returns it identically unchanged (idempotence). | Fixed-point verification | [`op_verification.rs::tests`](../../../../../omega_engine/crates_rs/omega_wdp/src/ddc/op_verification.rs) | `test_letter_modules.py::test_graph_projector_keeps_one_coordinate` |
| **DDC-R-05** | Terminalizing an unchanged non-exact state never yields `CheckPassed`. | Sealed on residual terminal | [`op_verification.rs::a_survivor_may_legitimately_terminalize`](../../../../../omega_engine/crates_rs/omega_wdp/src/ddc/op_verification.rs#L630) | `test_automaton.py::test_run_tape_stops_at_unlawful_step` |
| **DDC-R-06** | Register has $b_1 = |E| - |V| + c$ coordinates vanishing iff exact. | Spanning tree duality | [`degree_tower.rs::tests`](../../../../../omega_engine/crates_rs/omega_wdp/src/ddc/degree_tower.rs) | `test_cochain.py::test_a_hollow_cycle_carries_a_closed_residual` |

### Lean 4 Proof Kernel
[`lean4/Ddc/ResidualProjection.lean`](/atlas/archive/020_finite_obstruction_calculus/070_witnessed_difference_programme/docs/03_deletion_and_archive/source_archive/discrete_deformation_calculus_package/lean4/Ddc/ResidualProjection.lean):
```lean
theorem Ddc.R_preserves_gamma2 : ∀ (x : C¹), Γ₂ (R x) = Γ₂ x
```

### Sovereign Rust Test Bindings
- [`omega_engine/crates_rs/omega_wdp/src/ddc/op_verification.rs`](../../../../../omega_engine/crates_rs/omega_wdp/src/ddc/op_verification.rs):
  - `residual_projection_that_repairs_is_rejected()`: Asserts that an `R` step which moves $\Phi_1$ fails as `OpViolation::ResidualProjectionChangedMass`.
- [`omega_engine/crates_rs/omega_wdp/src/ddc/mub_cochain.rs`](../../../../../omega_engine/crates_rs/omega_wdp/src/ddc/mub_cochain.rs):
  - `test_xi_hierarchy_refuses_primary_worsening_even_if_xi_improves()`: Asserts primary diagnostic dominance over secondary metric.
  - `test_xi_tie_precondition_requires_primary_diagnostic_tie()`: Asserts strict precondition enforcement.

### Python Reference Test Bindings
- [`code/tests/test_residual_projection.py`](/atlas/archive/020_finite_obstruction_calculus/070_witnessed_difference_programme/docs/03_deletion_and_archive/source_archive/discrete_deformation_calculus_package/code/tests/test_residual_projection.py):
  - `test_pure_harmonic_defect()`: Validates pure circulation retention.
  - `test_mixed_harmonic_and_exact_defect()`: Validates conservation of defect sum.
  - `test_xi_tie_break_success_and_equality()`: Validates $\Xi$ tie-breaking under equal diagnostics.

---

## 6. Falsifiers & Counterexamples

- **Closure Modification Refusal:** An `R` step that lowers or alters $\Gamma_2$ is rejected as `OpViolation::ResidualProjectionChangedClosure`.
- **Mass Shift Refusal:** An `R` step that modifies $\Phi_1$ is rejected as `OpViolation::ResidualProjectionChangedMass`.
- **Quotient Non-Conflation:** On a hollow triangle, vectors $(1, 0, 0)$ and $(-1, 0, 0)$ have identical norm $\Phi_1 = 1, \Gamma_2 = 0$, but opposite circulations. `GraphResidualProjector` distinguishes them via actual coboundary subtraction.

---

## 7. Epistemic Scope & Nonclaims

```text
R does not resolve the defect and does not claim that a retained residual will vanish.
R binds unresolved residual mass into the tape.
No authorization is conferred.
```

---

# DDC Level 03: Letter C — Context Exposure

**AuthorityEffect:** None. Boundary complex declaration, carrier restriction, and sheaf partitioning only; no external authorization is conferred.  
**Operational Level:** Level 03 (`C`)  
**Carrier Transformation:** $K \mapsto K'$ where $K \subset K'$ or explicit window declaration $V_W \subseteq V$  
**Edge Partition:** $E = E_W \sqcup \partial_E W \sqcup E_{\mathrm{ext}}$  
**Governing Laws:** Law 8 (Anti-Scope-Laundering Carrier Monotonicity), Read-Only Immobility  
**Refusal Fence:** `OpViolation::ContextExposureLoweredObstruction` if $\Phi_1(c_{\text{after}}) < \Phi_1(c_{\text{before}})$ or $\Gamma_2(c_{\text{after}}) < \Gamma_2(c_{\text{before}})$  
**Rust Crate Definition:** [`DdcOp::ContextExposure`](../../../../../omega_engine/crates_rs/omega_wdp/src/ddc/dda_alphabet.rs#L42)  

---

## 1. Schematic & Architectural Flow

![Level 03: Context Exposure](images/ddc_03_c_context_exposure.svg)

---

## 2. Mathematical Definition & Sheaf Partitioning

All computational evaluations are local. Letter `C` restricts an ambient carrier complex to an explicit observation window and isolates every straddling edge, transforming external dependencies into declared boundary interfaces rather than hidden topological entanglement.

Let $K = (V, E)$ be a finite oriented graph, and let $V_W \subseteq V$ denote a declared subcomplex window. We define:
- **Internal Edges ($E_W$):** The set of edges with both endpoints contained within $V_W$:
  $$E_W := \{ (u \to v) \in E \mid u \in V_W \land v \in V_W \}$$
- **Boundary Interface ($\partial_E W$):** The set of edges with exactly one endpoint contained within $V_W$:
  $$\partial_E W := \{ (u \to v) \in E \mid (u \in V_W \land v \notin V_W) \lor (u \notin V_W \land v \in V_W) \}$$
- **External Edges ($E_{\mathrm{ext}}$):** The set of edges with neither endpoint in $V_W$.

Letter `C` constructs a restricted cochain space $C^1(W)$ supported entirely on $E_W \sqcup \partial_E W$.

### Proposition 3.1 (DDC-C-01: Disjoint Edge Partition)
The edge set partitions strictly into internal, boundary, and external components:
$$E = E_W \sqcup \partial_E W \sqcup E_{\mathrm{ext}}$$
with pairwise empty intersections. `ContextExposure.expose_window` computes this triple deterministically.

---

## 3. Transition Fences & Rust Gate Enforcement

The governance contract [`context_embedding_operator.contract.yaml`](../../../../../omega_engine_governance/contracts/contracts_omega_engine_crates/mathematics/discrete_deformation_algebra/context_embedding_operator.contract.yaml) and [`op_verification.rs`](../../../../../omega_engine/crates_rs/omega_wdp/src/ddc/op_verification.rs#L350-L358) enforce strict anti-scope-laundering fences:

1. **Carrier Restructure Mandate:** `C` must actually change the declared carrier:
   ```rust
   if before.same_carrier(after) {
       return Err(OpViolation::CarrierUnchangedUnderRestructure { op: step.op });
   }
   ```
2. **Law 8: Anti-Scope-Laundering Carrier Monotonicity:**  
   Declaring context or exposing boundaries cannot magically solve an obstruction. Neither $\Phi_1$ nor $\Gamma_2$ may decrease across a `C` transition:
   ```rust
   if after_diag.phi < before_diag.phi || after_diag.gamma < before_diag.gamma {
       return Err(OpViolation::ContextExposureLoweredObstruction);
   }
   ```
3. **Read-Only Context Immobility:** Edges outside the declared window cannot be silently modified or deleted.

---

## 4. Step Receipt Wire Format (RFC 8785 JSON)

Every successful Level 03 window exposure emits a machine-verifiable `ContextExposureReceipt`:

```json
{
  "operation": "C",
  "status": "CONTEXT_EXPOSED",
  "paper_id": "DDC-C",
  "step_index": 0,
  "window_nodes": [
    "v0",
    "v1",
    "v2"
  ],
  "internal_edges": 2,
  "boundary_edges": 1,
  "external_edges": 0,
  "boundary_interface": [
    "e2"
  ],
  "phi1_before": "2",
  "phi1_after": "2",
  "step_sha256": "0x3e17b8192a54ce0819fa281b99a0b3874cd9e89b21f358a9cc2459bb01e0854a",
  "authority_effect": "None"
}
```

---

## 5. Formal Theorems, Rust Delegation & Mechanization

| Claim ID | Formal Statement | Lean 4 Theorem | Rust Crate Test | Python Binding |
| :--- | :--- | :--- | :--- | :--- |
| **DDC-C-01** | Edge set partitions uniquely into internal, boundary, and external sets. | Disjoint union verified | [`op_verification.rs::tests`](../../../../../omega_engine/crates_rs/omega_wdp/src/ddc/op_verification.rs) | `test_context_exposure.py::test_partition` |
| **DDC-C-02** | Exposing context does not decrease $\Phi_1$ or $\Gamma_2$ (Law 8). | `Ddc.C_monotonicity` | [`op_verification.rs::tests`](../../../../../omega_engine/crates_rs/omega_wdp/src/ddc/op_verification.rs) | `test_context_exposure.py::test_no_scope_laundering` |
| **DDC-C-03** | A `C` step leaving the carrier identical is rejected as a fake restructure. | Structural change required | [`op_verification.rs::restructuring_op_that_restructures_nothing_is_rejected`](../../../../../omega_engine/crates_rs/omega_wdp/src/ddc/op_verification.rs#L737) | `test_automaton.py::test_carrier_unchanged` |

### Lean 4 Proof Kernel
[`lean4/Ddc/ContextExposure.lean`](/atlas/archive/020_finite_obstruction_calculus/070_witnessed_difference_programme/docs/03_deletion_and_archive/source_archive/discrete_deformation_calculus_package/lean4/Ddc/ContextExposure.lean):
```lean
theorem Ddc.C_monotonicity : ∀ (s s' : State), C_step s s' → s'.phi ≥ s.phi ∧ s'.gamma ≥ s.gamma
```

### Sovereign Rust Test Bindings
- [`omega_engine/crates_rs/omega_wdp/src/ddc/op_verification.rs`](../../../../../omega_engine/crates_rs/omega_wdp/src/ddc/op_verification.rs):
  - `restructuring_op_that_restructures_nothing_is_rejected()`: Asserts that emitting `C` without changing carrier topology triggers `OpViolation::CarrierUnchangedUnderRestructure`.

---

## 6. Falsifiers & Counterexamples

- **Scope Laundering Rejection:** Claiming that declaring an observation window resolved an obstruction is rejected as `OpViolation::ContextExposureLoweredObstruction`.
- **Identity Restructure Rejection:** An alleged `C` step with unchanged carrier segments is rejected as `OpViolation::CarrierUnchangedUnderRestructure`.

---

## 7. Epistemic Scope & Nonclaims

```text
C does not alter boundary tension or resolve defects.
C partitions the carrier into explicit internal and boundary components.
No authorization is conferred.
```

---

# DDC Level 04: Letter I — Integration

**AuthorityEffect:** None. Append-only cryptographic commitment and replay evidence only; no external authorization is conferred.  
**Operational Level:** Level 04 (`I`)  
**Data Structure:** Append-Only Cryptographic Merkle Tape  
**Serialization Standard:** RFC 8785 Canonical JSON  
**Chaining Hash Function:** SHA-256 ($h_{t+1} = \mathrm{SHA256}\big(t : h_t : \alpha : \mathrm{json}(r_t)\big)$)  
**Governing Laws:** Law 1 (Receipt Determinism), Law 5 (Receipt Requirement for Integration), State Immobility  
**Rust Crate Definition:** [`DdcOp::Integration`](../../../../../omega_engine/crates_rs/omega_wdp/src/ddc/dda_alphabet.rs#L44)  

---

## 1. Schematic & Architectural Flow

![Level 04: Integration](images/ddc_04_i_integration.svg)

---

## 2. Mathematical Definition & Cryptographic Merkle Chaining

No computational progress counts until it is immutably committed. Letter `I` appends a machine-verifiable step receipt to an append-only, cryptographic hash-chained tape and mutates nothing else in the underlying state.

Let the execution tape at step $t$ be the ordered sequence $T_t = [r_0, \dots, r_{t-1}]$. Given the genesis digest:

$$h_0 = \mathrm{SHA256}(\text{genesis root})$$

the cryptographic hash chain for any letter $\alpha \in \{E, R, C, I, \Lambda, D, M, T\}$ is extended by:

$$h_{t+1} = \mathrm{SHA256}\big(t : h_t : \alpha : \mathrm{json}(r_t)\big)$$

where $\mathrm{json}(r_t)$ is canonical RFC 8785 JSON.

### Proposition 4.1 (DDC-I-01: Hash-Chain Determinism & Non-Repudiation)
If two tapes $T$ and $T'$ have identical initial digests $h_0 = h_0'$ and identical receipt sequences, their rolling heads coincide at every step:
$$\forall t, \quad h_t = h_t'$$
Under the collision resistance of SHA-256, it is computationally infeasible to produce two distinct receipt sequences yielding identical tape heads. [`ExecutionTape`](/atlas/archive/020_finite_obstruction_calculus/070_witnessed_difference_programme/docs/03_deletion_and_archive/source_archive/discrete_deformation_calculus_package/code/ddc/integration_tape.py) and [`DdcTrace`](../../../../../omega_engine/crates_rs/omega_wdp/src/ddc/dda_trace.rs) enforce this determinism.

---

## 3. Transition Fences & Rust Gate Enforcement

The governance contract [`dda_trace_cochain.contract.yaml`](../../../../../omega_engine_governance/contracts/contracts_omega_engine_crates/mathematics/discrete_deformation_algebra/dda_trace_cochain.contract.yaml) and [`op_verification.rs`](../../../../../omega_engine/crates_rs/omega_wdp/src/ddc/op_verification.rs#L312-L321) enforce strict tape fences:

1. **State Immobility:** Letter `I` is an inert ledger append; it must not mutate the underlying cochain state:
   ```rust
   if before != after {
       return Err(OpViolation::InertOpMutatedState { op: step.op });
   }
   ```
2. **Law 5: Integration Requires Receipt:**  
   Every integration step requires an explicit, cryptographically verifiable receipt witness:
   ```rust
   if let Some(w) = witness {
       if !w.receipt {
           return Err(OpViolation::MissingReceipt);
       }
   }
   ```
3. **Strict Append-Only Monotonicity:** Past tape entries can never be rewritten, deleted, or reordered.

---

## 4. Step Receipt Wire Format (RFC 8785 JSON)

Every successful Level 04 ledger integration emits a machine-verifiable `IntegrationReceipt`:

```json
{
  "operation": "I",
  "status": "STEP_INTEGRATED",
  "paper_id": "DDC-I",
  "step_index": 3,
  "appended_operation": "E",
  "target_receipt_hash": "0x4a8fe071b7e190334812a83c79e61204d8bb1a48c908311f930e123681324792",
  "chain_head_before": "0x12a9ef45b...",
  "chain_head_after": "0x98bc4310e...",
  "step_sha256": "0x89ab12cd34ef567890123456789abcdef0123456789abcdef0123456789abcde",
  "authority_effect": "None"
}
```

---

## 5. Formal Theorems, Rust Delegation & Mechanization

| Claim ID | Formal Statement | Lean 4 Theorem | Rust Crate Test | Python Binding |
| :--- | :--- | :--- | :--- | :--- |
| **DDC-I-01** | Deterministic rolling SHA-256 chain uniquely identifies trace history. | `Ddc.I_tape_extension` | [`dda_trace.rs::tests`](../../../../../omega_engine/crates_rs/omega_wdp/src/ddc/dda_trace.rs) | `test_integration_tape.py::test_hash_chain` |
| **DDC-I-02** | An integration step that mutates cochain state is rejected (Immobility). | Inert state theorem | [`op_verification.rs::ledger_append_that_mutates_is_rejected`](../../../../../omega_engine/crates_rs/omega_wdp/src/ddc/op_verification.rs#L689) | `test_automaton.py::test_inert_op_mutated_state` |
| **DDC-I-03** | Missing receipt witness halts execution as `MissingReceipt` (Law 5). | Receipt requirement | [`op_verification.rs::tests`](../../../../../omega_engine/crates_rs/omega_wdp/src/ddc/op_verification.rs) | `test_automaton.py::test_missing_receipt` |

### Lean 4 Proof Kernel
[`lean4/Ddc/Integration.lean`](/atlas/archive/020_finite_obstruction_calculus/070_witnessed_difference_programme/docs/03_deletion_and_archive/source_archive/discrete_deformation_calculus_package/lean4/Ddc/Integration.lean):
```lean
theorem Ddc.I_preserves_state : ∀ (s s' : State), I_step s s' → s' = s
```

### Sovereign Rust Test Bindings
- [`omega_engine/crates_rs/omega_wdp/src/ddc/op_verification.rs`](../../../../../omega_engine/crates_rs/omega_wdp/src/ddc/op_verification.rs):
  - `ledger_append_that_mutates_is_rejected()`: Asserts that if cochain state changes across an `I` step, it is rejected with `OpViolation::InertOpMutatedState`.
- [`omega_engine/crates_rs/omega_wdp/src/ddc/dda_trace.rs`](../../../../../omega_engine/crates_rs/omega_wdp/src/ddc/dda_trace.rs):
  - Validates Merkle rolling digest extension and canonical byte serialization.

---

## 6. Falsifiers & Counterexamples

- **Mutating Integration Rejection:** Attempting to disguise state modification under an `I` rune fails as `OpViolation::InertOpMutatedState`.
- **Witnessless Integration Rejection:** Attempting an `I` step without an attached cryptographic step receipt is caught by `OpViolation::MissingReceipt`.

---

## 7. Epistemic Scope & Nonclaims

```text
I commits step records to a Merkle tape; it does not evaluate validity.
I preserves cochain state identically.
No authorization is conferred.
```

---

# DDC Level 05: Letter Λ — Structural Lift

**AuthorityEffect:** None. Licensed discrete carrier expansion, dimension extension, and structural capacity embedding only; no external authorization is conferred.  
**Operational Level:** Level 05 (`Λ`)  
**Mathematical Mapping:** $\iota : \mathbb{Q}^n \hookrightarrow \mathbb{Q}^{n+k}$ (Zero-Padding Inclusion)  
**Norm Invariance:** $\|\Lambda(v)\|_1 = \|v\|_1$  
**Governing Laws:** Law 4 (Trigger Law for Structural Lift), `LicensedLiftGate` Three-Witness Mandate  
**Licensing Gate:** Mandatory Licensed Context Extension (LCE) and explicit trigger verification  
**Rust Crate Definition:** [`DdcOp::Lift`](../../../../../omega_engine/crates_rs/omega_wdp/src/ddc/dda_alphabet.rs#L49)  

---

## 1. Schematic & Architectural Flow

![Level 05: Structural Lift](images/ddc_05_lambda_structural_lift.svg)

---

## 2. Mathematical Definition & Non-Exactness Persistence

When an obstruction cannot be resolved on the active carrier complex, unconstrained or arbitrary expansion would launder authority. Letter `Λ` represents licensed carrier expansion: it strictly requires both a valid discrete licence and an audited trigger condition. **A trigger alone does not constitute a licence.**

Let $\iota : \mathbb{Q}^n \hookrightarrow \mathbb{Q}^{n+k}$ denote the zero-padding canonical inclusion mapping:

$$\iota(x)_i = \begin{cases} x_i & \text{if } 1 \le i \le n \\ 0 & \text{if } n < i \le n + k \end{cases}$$

Because newly appended coordinates are strictly zero, the $\ell^1$ norm is invariant:

$$\|\Lambda(v)\|_1 = \|v\|_1$$

### Proposition 5.1 (DDC-Λ-01: Non-Zero Defect Persistence)
If a defect $v \in \mathbb{Q}^n$ is non-zero ($v \neq 0$), then its zero-padded lift $\Lambda(v) \in \mathbb{Q}^{n+k}$ is non-zero with strictly identical $\ell^1$ norm:
$$\|\Lambda(v)\|_1 = \|v\|_1 > 0$$
Zero-padding cannot magically resolve or dissipate an existing obstruction.

---

## 3. Transition Fences & Rust Gate Enforcement

The governance contract [`quotient_transport.contract.yaml`](../../../../../omega_engine_governance/contracts/contracts_omega_engine_crates/mathematics/discrete_deformation_algebra/quotient_transport.contract.yaml), [`licensed_lift_gate.rs`](../../../../../omega_engine/crates_rs/omega_wdp/src/ddc/licensed_lift_gate.rs), and [`op_verification.rs`](../../../../../omega_engine/crates_rs/omega_wdp/src/ddc/op_verification.rs#L359-L374) enforce strict structural fences:

1. **Carrier Restructure Mandate:** `Λ` must alter the carrier topology:
   ```rust
   if before.same_carrier(after) {
       return Err(OpViolation::CarrierUnchangedUnderRestructure { op: step.op });
   }
   ```
2. **Explicit Lift Licence Mandate:** Structural expansion without an audited licence is halted:
   ```rust
   if !w.lift_licence {
       return Err(OpViolation::UnlicensedLift);
   }
   ```
3. **Law 4: Trigger Law for Structural Lift:**  
   `Λ` may be proposed **only** from a closed residual / stabilized survivor ($\Phi_1 > 0, \Gamma_2 = 0$) or when evaluating on an inadequate detector (`!before.adequate`):
   ```rust
   let is_closed = before_diag.classification == DegreeTrichotomy::StabilizedSurvivor
       || (before_diag.classification != DegreeTrichotomy::Exact && before_diag.gamma == 0);
   if !(is_closed || !before.adequate) {
       return Err(OpViolation::LiftWithoutTrigger);
   }
   ```
4. **Three-Witness Triad ([`LicensedLiftGate`](../../../../../omega_engine/crates_rs/omega_wdp/src/ddc/licensed_lift_gate.rs)):**  
   Every licensed lift must supply:
   - **Obstruction Witness:** Certified non-zero obstruction on active carrier.
   - **Preservation Witness:** Proof that key survivor invariants are retained under embedding.
   - **Non-Destruction Witness:** Mathematical proof that expansion introduces no uncontrolled divergence.

---

## 4. Step Receipt Wire Format (RFC 8785 JSON)

Every successful Level 05 structural lift emits a machine-verifiable `LiftReceipt`:

```json
{
  "operation": "Λ",
  "status": "STRUCTURAL_LIFT_APPLIED",
  "paper_id": "DDC-Λ",
  "step_index": 2,
  "carrier_nodes_before": 3,
  "carrier_nodes_after": 4,
  "dimension_before": 3,
  "dimension_after": 4,
  "norm_before": "2",
  "norm_after": "2",
  "trigger_class": "CLOSED_RESIDUAL",
  "license_id": "LIC-2026-09-30-TRIANGLE-EXT",
  "step_sha256": "0x56a1b2c3d4e5f60718293a4b5c6d7e8f90123456789abcdef0123456789abcde",
  "authority_effect": "None"
}
```

---

## 5. Formal Theorems, Rust Delegation & Mechanization

| Claim ID | Formal Statement | Lean 4 Theorem | Rust Crate Test | Python Binding |
| :--- | :--- | :--- | :--- | :--- |
| **DDC-Λ-01** | Zero-padding inclusion preserves $\ell^1$ norm: $\|\Lambda(v)\|_1 = \|v\|_1$. | `Ddc.Lambda_norm_invariant` | [`tests/finite_lambda_ledger_integration.rs`](../../../../../omega_engine/crates_rs/tests/omega_wdp/ddc_finite_lambda_ledger_integration.rs) | `test_structural_lift.py::test_zero_padding` |
| **DDC-Λ-02** | Structural lift requires explicit trigger ($\Gamma_2 = 0, \Phi_1 > 0$ or blind) (Law 4). | Trigger gate theorem | [`op_verification.rs::tests`](../../../../../omega_engine/crates_rs/omega_wdp/src/ddc/op_verification.rs) | `test_automaton.py::test_lift_without_trigger` |
| **DDC-Λ-03** | Structural lift requires discrete licence; otherwise `UnlicensedLift`. | Licensing firewall | [`licensed_lift_gate.rs::tests`](../../../../../omega_engine/crates_rs/omega_wdp/src/ddc/licensed_lift_gate.rs) | `test_automaton.py::test_unlicensed_lift` |

### Lean 4 Proof Kernel
[`lean4/Ddc/StructuralLift.lean`](/atlas/archive/020_finite_obstruction_calculus/070_witnessed_difference_programme/docs/03_deletion_and_archive/source_archive/discrete_deformation_calculus_package/lean4/Ddc/StructuralLift.lean):
```lean
theorem Ddc.Lambda_norm_invariant : ∀ (v : Vector ℚ n), norm₁ (lift_vector v k) = norm₁ v
```

### Sovereign Rust Test Bindings
- [`omega_engine/crates_rs/omega_wdp/src/ddc/licensed_lift_gate.rs`](../../../../../omega_engine/crates_rs/omega_wdp/src/ddc/licensed_lift_gate.rs):
  - Validates full three-witness certificate verification before issuing lift permits.
- [`omega_engine/crates_rs/tests/omega_wdp/ddc_finite_lambda_ledger_integration.rs`](../../../../../omega_engine/crates_rs/tests/omega_wdp/ddc_finite_lambda_ledger_integration.rs):
  - `finite_lambda_ledger_integration_accepts_declared_three_step_sequence()`: Tests declared lift sequences.
  - `finite_lambda_ledger_integration_refuses_broken_middle_link()`: Tests fail-closed integrity when witness link is broken.

---

## 6. Falsifiers & Counterexamples

- **Unlicensed Expansion Rejection:** Expanding dimension without an explicit `lift_licence` halts as `OpViolation::UnlicensedLift`.
- **Premature Lift Rejection:** Attempting to lift an exact state or unverified open state without a valid trigger halts as `OpViolation::LiftWithoutTrigger`.

---

## 7. Epistemic Scope & Nonclaims

```text
Λ embeds state into a higher-dimensional carrier complex.
Λ does not resolve obstructions and does not confer operational authority.
No authorization is conferred.
```

---

# DDC Level 06: Letter D — Scale Descent

**AuthorityEffect:** None. Scale dimension reduction and loss accounting only; no external authorization is conferred.  
**Operational Level:** Level 06 (`D`)  
**Mathematical Mapping:** $\pi : \mathbb{Q}^{n+k} \twoheadrightarrow \mathbb{Q}^n$ ($n \le n+k$)  
**Dropped Tail Vector:** $\Delta_{\mathrm{tail}}(x) := x - \iota(\pi(x)) = (0, \ldots, 0, x_{n+1}, \ldots, x_{n+k})^\top \in \mathbb{Q}^k$  
**Loss Scalar:** $L(x) := \|\Delta_{\mathrm{tail}}(x)\|_1 = \sum_{j=n+1}^{n+k} |x_j|$  
**Governing Laws:** Law 6 (Descent Loss Ledger Mandate), Idempotence ($\pi \circ \pi = \pi$)  
**Rust Crate Definition:** [`DdcOp::Descent`](../../../../../omega_engine/crates_rs/omega_wdp/src/ddc/dda_alphabet.rs#L51)  

---

## 1. Schematic & Architectural Flow

![Level 06: Scale Descent](images/ddc_06_d_descent.svg)

---

## 2. Mathematical Definition & Dimension Truncation

Transitioning to a coarser carrier discards distinctions. Letter `D` does not claim that the coarse representation remains faithful to the fine state; rather, it books exactly what was lost into an audited loss ledger.

Let $\pi : \mathbb{Q}^{n+k} \to \mathbb{Q}^n$ denote the canonical coordinate projection keeping the first $n$ coordinates:

$$\pi(x) = (x_1, \dots, x_n)$$

With $\iota : \mathbb{Q}^n \hookrightarrow \mathbb{Q}^{n+k}$ denoting the zero-padding canonical inclusion, we define:
- **Loss Vector:** The dropped tail of the vector:
  $$\Delta_{\text{tail}}(x) := x - \iota(\pi(x)) = (0, \dots, 0, x_{n+1}, \dots, x_{n+k})$$
- **Loss Scalar:** The $\ell^1$ norm of the dropped tail:
  $$L(x) := \|\Delta_{\text{tail}}(x)\|_1 = \sum_{j=n+1}^{n+k} |x_j|$$

### Proposition 6.1 (DDC-D-01: Norm Decomposition & Idempotence)
For every $x \in \mathbb{Q}^{n+k}$:
1. $\|x\|_1 = \|\pi(x)\|_1 + L(x)$.
2. $\pi$ is idempotent: $\pi(\pi(x)) = \pi(x)$ on $\mathbb{Q}^n$.
3. $L(\pi(x)) = 0$.

[`ScaleDescent`](/atlas/archive/020_finite_obstruction_calculus/070_witnessed_difference_programme/docs/03_deletion_and_archive/source_archive/discrete_deformation_calculus_package/code/ddc/descent.py) and [`degree_tower.rs`](../../../../../omega_engine/crates_rs/omega_wdp/src/ddc/degree_tower.rs) compute this projection and ledger deterministically over $\mathbb{Q}$.

---

## 3. Transition Fences & Rust Gate Enforcement

The governance contract [`transport_loss_ledger.contract.yaml`](../../../../../omega_engine_governance/contracts/contracts_omega_engine_crates/mathematics/discrete_deformation_algebra/transport_loss_ledger.contract.yaml) and [`op_verification.rs`](../../../../../omega_engine/crates_rs/omega_wdp/src/ddc/op_verification.rs#L375-L384) enforce strict loss accounting:

1. **Carrier Restructure Mandate:** `D` must actually reduce or change the carrier segment:
   ```rust
   if before.same_carrier(after) {
       return Err(OpViolation::CarrierUnchangedUnderRestructure { op: step.op });
   }
   ```
2. **Law 6: Descent Requires Loss Ledger:**  
   Scale descent is unlawful unless accompanied by an explicit, booked `loss_ledger`:
   ```rust
   if let Some(w) = witness {
       if !w.loss_ledger {
           return Err(OpViolation::MissingLossLedger);
       }
   }
   ```
3. **No Unledgered Descent:** Dropping coordinates without booking loss is classified as data corruption and halted immediately.

---

## 4. Step Receipt Wire Format (RFC 8785 JSON)

Every successful Level 06 scale descent emits a machine-verifiable `DescentReceipt`:

```json
{
  "operation": "D",
  "status": "SCALE_DESCENT_APPLIED",
  "paper_id": "DDC-D",
  "step_index": 4,
  "fine_dim": 4,
  "coarse_dim": 3,
  "fine_norm": "5",
  "coarse_norm": "3",
  "loss_scalar": "2",
  "loss_ledger_id": "LOSS-2026-09-30-TETRA-TO-TRI",
  "step_sha256": "0x7890abcdef1234567890abcdef1234567890abcdef1234567890abcdef123456",
  "authority_effect": "None"
}
```

---

## 5. Formal Theorems, Rust Delegation & Mechanization

| Claim ID | Formal Statement | Lean 4 Theorem | Rust Crate Test | Python Binding |
| :--- | :--- | :--- | :--- | :--- |
| **DDC-D-01** | $\ell^1$ norm splits additively: $\|x\|_1 = \|\pi(x)\|_1 + L(x)$. | Exact arithmetic split | [`degree_tower.rs::tests`](../../../../../omega_engine/crates_rs/omega_wdp/src/ddc/degree_tower.rs) | `test_descent.py::test_norm_decomposition` |
| **DDC-D-02** | Projection is idempotent: $\pi(\pi(x)) = \pi(x)$ with zero subsequent loss. | `Ddc.Descent_idempotent` | [`degree_tower.rs::tests`](../../../../../omega_engine/crates_rs/omega_wdp/src/ddc/degree_tower.rs) | `test_descent.py::test_idempotence` |
| **DDC-D-03** | Scale descent without an explicit loss ledger halts as `MissingLossLedger` (Law 6). | Loss ledger requirement | [`op_verification.rs::tests`](../../../../../omega_engine/crates_rs/omega_wdp/src/ddc/op_verification.rs) | `test_automaton.py::test_missing_loss_ledger` |

### Lean 4 Proof Kernel
[`lean4/Ddc/Descent.lean`](/atlas/archive/020_finite_obstruction_calculus/070_witnessed_difference_programme/docs/03_deletion_and_archive/source_archive/discrete_deformation_calculus_package/lean4/Ddc/Descent.lean):
```lean
theorem Ddc.Descent_idempotent : ∀ (v : Vector ℚ (n + k)), project_vector (project_vector v) = project_vector v
```

### Sovereign Rust Test Bindings
- [`omega_engine/crates_rs/omega_wdp/src/ddc/op_verification.rs`](../../../../../omega_engine/crates_rs/omega_wdp/src/ddc/op_verification.rs):
  - Asserts `OpViolation::MissingLossLedger` if `loss_ledger` witness is absent.
  - Asserts `OpViolation::CarrierUnchangedUnderRestructure` if `D` does not alter carrier dimensions.
- [`omega_engine/crates_rs/omega_wdp/src/ddc/degree_tower.rs`](../../../../../omega_engine/crates_rs/omega_wdp/src/ddc/degree_tower.rs):
  - Validates dimension reduction maps between simplex complexes.

---

## 6. Falsifiers & Counterexamples

- **Unbooked Loss Rejection:** Truncating dimension without an explicit loss ledger is rejected as `OpViolation::MissingLossLedger`.
- **Identity Descent Rejection:** Emitting `D` while preserving the exact carrier dimensions halts as `OpViolation::CarrierUnchangedUnderRestructure`.

---

## 7. Epistemic Scope & Nonclaims

```text
D projects state into a coarser carrier and books the loss into an audited ledger.
D does not claim that the coarse representation preserves fine-grained dynamics.
No authorization is conferred.
```

---

# DDC Level 07: Letter M — Typed Refusal

**AuthorityEffect:** None. First-class operational refusal, typed halt, and state preservation only; no external authorization is conferred.  
**Operational Level:** Level 07 (`M`)  
**Core Invariant:** Identity on underlying state ($s' = s$, proved in `Ddc.M_preserves_state`)  
**Refusal Vocabulary:** Closed, audited refusal taxonomy (Intake vs. In-Trace)  
**Governing Laws:** Law 3 (Refusal Absorption Law)  
**Permitted Next Operations:** Only $\{C, \Lambda, T\}$ may follow a typed refusal  
**Rust Crate Definition:** [`DdcOp::Refusal`](../../../../../omega_engine/crates_rs/omega_wdp/src/ddc/dda_alphabet.rs#L53), [`RefusalReason`](../../../../../omega_engine/crates_rs/omega_wdp/src/ddc/dda_alphabet.rs)  

---

## 1. Schematic & Architectural Flow

![Level 07: Typed Refusal](images/ddc_07_m_typed_refusal.svg)

---

## 2. Mathematical Definition & Co-Equality of Refusal

In the Discrete Deformation Calculus, **the ability to refuse is co-equal with the ability to deform**. A refusal is not an unexpected crash, panic, or unhandled exception; it is a first-class, machine-verifiable operational transition that freezes the active state and records an audited reason on the cryptographic tape.

A computational request consists of a target letter, a locus in the carrier complex, an alleged witness, and an operational cost. DDC enforces a strict two-stage firewall:
1. **Intake Refusals:** Evaluated prior to admission; never entered onto the cryptographic execution tape (`enters_ddc_trace = false`).
2. **In-Trace Refusals (`M`):** Evaluated and committed onto the execution tape when an admitted operation cannot proceed lawfully.

### Theorem Ddc.M_preserves_state (State Preservation)
A typed refusal emits an auditable receipt but leaves the underlying mathematical cochain state strictly unchanged:

$$\forall s \in \text{State}, \quad \text{step}(s, M) \implies s' = s$$

Formally mechanized in Lean 4 as `Ddc.M_preserves_state`.

---

## 3. Transition Fences & Rust Gate Enforcement

The governance contract [`mutation_operator.contract.yaml`](../../../../../omega_engine_governance/contracts/contracts_omega_engine_crates/mathematics/discrete_deformation_algebra/mutation_operator.contract.yaml) and [`op_verification.rs`](../../../../../omega_engine/crates_rs/omega_wdp/src/ddc/op_verification.rs#L322-L332) enforce strict refusal gates:

1. **State Immobility:** Emitting `M` cannot mutate cochain data:
   ```rust
   if before != after {
       return Err(OpViolation::InertOpMutatedState { op: step.op });
   }
   ```
2. **Canonical Reason Requirement:** An `M` step must declare a recognized, audited refusal reason:
   ```rust
   if let Some(w) = witness {
       match &w.reason {
           Some(r) if crate::dda_alphabet::RefusalReason::from_str_code(r).is_some() => {}
           _ => return Err(OpViolation::MissingRefusalReason),
       }
   }
   ```
3. **Law 3: Refusal Absorption Law:**  
   Once in a refused control state, retrying the refused operation without altering scope, evidence, or obtaining a licensed extension is forbidden. Only restructuring or terminalization $\{C, \Lambda, T\}$ may be evaluated:
   ```rust
   if in_refused_state && !matches!(op, DdaOp::ContextExposure | DdaOp::Lift | DdaOp::Terminalize) {
       return Err(OpViolation::RefusalAbsorbing);
   }
   ```

---

## 4. Step Receipt Wire Format (RFC 8785 JSON)

Every successful Level 07 typed refusal emits a machine-verifiable `RefusalReceipt`:

```json
{
  "operation": "M",
  "status": "OPERATION_REFUSED",
  "paper_id": "DDC-M",
  "step_index": 1,
  "attempted_operation": "E",
  "reason_code": "REFUSED_NON_ZERO_CURL",
  "reason_description": "Exact repair requested on a 1-cochain defect with non-zero face boundary circulation",
  "cochain_state_frozen": true,
  "permitted_next_operations": [
    "C",
    "Λ",
    "T"
  ],
  "step_sha256": "0x9876fedcba0987654321fedcba0987654321fedcba0987654321fedcba098765",
  "authority_effect": "None"
}
```

---

## 5. Formal Theorems, Rust Delegation & Mechanization

| Claim ID | Formal Statement | Lean 4 Theorem | Rust Crate Test | Python Binding |
| :--- | :--- | :--- | :--- | :--- |
| **DDC-M-01** | Typed refusal leaves mathematical cochain state strictly identical ($s' = s$). | `Ddc.M_preserves_state` | [`op_verification.rs::refusal_is_vacuously_verified_but_must_not_mutate`](../../../../../omega_engine/crates_rs/omega_wdp/src/ddc/op_verification.rs#L700) | `test_typed_refusal.py::test_state_preservation` |
| **DDC-M-02** | Retrying a refused operation without altered scope or licence halts (Law 3). | Refusal absorption | [`op_verification.rs::tests`](../../../../../omega_engine/crates_rs/omega_wdp/src/ddc/op_verification.rs) | `test_automaton.py::test_refusal_absorption` |
| **DDC-M-03** | Missing canonical refusal reason code is rejected as `MissingRefusalReason`. | Refusal code audit | [`op_verification.rs::tests`](../../../../../omega_engine/crates_rs/omega_wdp/src/ddc/op_verification.rs) | `test_automaton.py::test_missing_refusal_reason` |

### Lean 4 Proof Kernel
[`lean4/Ddc/TypedRefusal.lean`](/atlas/archive/020_finite_obstruction_calculus/070_witnessed_difference_programme/docs/03_deletion_and_archive/source_archive/discrete_deformation_calculus_package/lean4/Ddc/TypedRefusal.lean):
```lean
theorem Ddc.M_preserves_state : ∀ (s s' : State), M_step s s' → s' = s
```

### Sovereign Rust Test Bindings
- [`omega_engine/crates_rs/omega_wdp/src/ddc/op_verification.rs`](../../../../../omega_engine/crates_rs/omega_wdp/src/ddc/op_verification.rs):
  - `refusal_is_vacuously_verified_but_must_not_mutate()`: Asserts that an `M` step leaving state identical passes, but any mutation under `M` fails as `OpViolation::InertOpMutatedState`.

---

## 6. Falsifiers & Counterexamples

- **State Mutation Under Refusal:** Altering state while emitting `M` fails as `OpViolation::InertOpMutatedState`.
- **Uncoded Refusal Rejection:** Emitting `M` without a valid recognized `reason_code` halts as `OpViolation::MissingRefusalReason`.
- **Illegal Post-Refusal Transition:** Attempting an unlicenced `E` or `R` after `M` without `C` or `Λ` is halted by `OpViolation::RefusalAbsorbing`.

---

## 7. Epistemic Scope & Nonclaims

```text
M records typed operational refusals and halts execution without panic.
M preserves cochain state identically.
No authorization is conferred.
```

---

# DDC Level 08: Letter T — Terminalization

**AuthorityEffect:** None. Trace closure, routing terminal evaluation, and sovereign authority firewall only; no external authorization is conferred.  
**Operational Level:** Level 08 (`T`)  
**State Role:** Immutable Terminal Absorption Sink  
**Governing Laws:** Law 2 (Terminal Absorption Law), 4-Axis Separation Firewall  
**Continuation Predicate:** `CanContinue_n` (9-way conjunct evaluation)  
**Authority Firewall:** $F_{\mathrm{term}} : \text{REFUSED}$ — Routing verdict confers zero sovereign authority  
**Rust Crate Definition:** [`DdcOp::Terminalize`](../../../../../omega_engine/crates_rs/omega_wdp/src/ddc/dda_alphabet.rs#L56), [`non_authority.rs`](../../../../../omega_engine/crates_rs/omega_wdp/src/ddc/non_authority.rs)  

---

## 1. Schematic & Architectural Flow

![Level 08: Terminalization](images/ddc_08_t_terminalization.svg)

---

## 2. Mathematical Definition & Halting Fences

Recursive evaluation regimes require an explicit halting law to prevent infinite expansion, self-certification loops, and unearned termination. Letter `T` seals an execution tape on a designated routing terminal when the declared terminal policy permits it, subject to strict mathematical non-openness fences.

Once a trace reaches terminal state `T`, execution enters an immutable absorption sink governed by **Law 2 (Terminal Absorption Law)**:

$$\boxed{\textbf{Law 2: Once a trace reaches terminal state T, no further mutation may touch the active trace.}}$$

Formally proved in Lean 4 as `Ddc.terminal_absorbing`:

$$\forall \operatorname{op} \in \mathcal{A}_{\mathrm{DDC}}, \quad \operatorname{step}\big(\operatorname{Terminal}(s), \operatorname{op}\big) = \operatorname{Terminal}(s)$$

---

## 3. Transition Fences & Rust Gate Enforcement

The governance contract [`dda_packets.contract.yaml`](../../../../../omega_engine_governance/contracts/contracts_omega_engine_crates/mathematics/discrete_deformation_algebra/dda_packets.contract.yaml), [`non_authority.rs`](../../../../../omega_engine/crates_rs/omega_wdp/src/ddc/non_authority.rs), and [`op_verification.rs`](../../../../../omega_engine/crates_rs/omega_wdp/src/ddc/op_verification.rs#L333-L347) enforce strict terminalization gates:

1. **State Immobility:** Letter `T` seals the trace without mutating cochain state:
   ```rust
   if before != after {
       return Err(OpViolation::InertOpMutatedState { op: step.op });
   }
   ```
2. **The Trichotomy Terminal Firewall:**  
   `Exact` ($\Phi_1 = 0, \Gamma_2 = 0$) and `ClosedSurvivor` ($\Phi_1 > 0, \Gamma_2 = 0$) may legitimately terminalize. An `Open` residual ($\Gamma_2 > 0$) may **never** terminalize:
   ```rust
   if after_diag.gamma != 0 {
       return Err(OpViolation::TerminalizedOpenResidual {
           gamma: after_diag.gamma,
       });
   }
   ```
   *Rationale:* A survivor is an irreducible-but-coherent topological obstruction—a valid terminal state. An open residual indicates boundary tension that has not been tracked or closed.
3. **Detector Adequacy:** Terminalization requires an adequate (non-blind) detector:
   ```rust
   if !before.adequate {
       return Err(OpViolation::BlindDetector);
   }
   ```
4. **Law 2: Terminal Absorption Law:**  
   Subsequent mutation steps on a terminalized trace are halted:
   ```rust
   if is_terminal {
       return Err(OpViolation::TerminalAbsorbing);
   }
   ```
5. **The Sovereign Non-Authority Invariant ([`non_authority.rs`](../../../../../omega_engine/crates_rs/omega_wdp/src/ddc/non_authority.rs)):**  
   Every verified trace and terminal receipt explicitly asserts:
   ```rust
   pub fn authority_effect(&self) -> AuthorityEffect {
       AuthorityEffect::None
   }
   ```
   A terminalized execution certifies internal mathematical consistency under declared boundaries, but **never confers operational authority**.

---

## 4. Step Receipt Wire Format (RFC 8785 JSON)

Every successful Level 08 terminalization emits a machine-verifiable `TerminalReceipt`:

```json
{
  "operation": "T",
  "status": "TRACE_TERMINALIZED",
  "paper_id": "DDC-T",
  "step_index": 5,
  "terminal_code": "EXACT_REPAIR_DISCHARGED",
  "total_steps": 5,
  "final_phi1": "0",
  "final_gamma2": "0",
  "tape_hash": "0x3f5c91b8a72e...",
  "step_sha256": "0x1234567890abcdef1234567890abcdef1234567890abcdef1234567890abcdef",
  "authority_effect": "None"
}
```

---

## 5. Formal Theorems, Rust Delegation & Mechanization

| Claim ID | Formal Statement | Lean 4 Theorem | Rust Crate Test | Python Binding |
| :--- | :--- | :--- | :--- | :--- |
| **DDC-T-01** | Terminal state is strictly absorbing: $\operatorname{step}(\operatorname{Term}(s), \operatorname{op}) = \operatorname{Term}(s)$ (Law 2). | `Ddc.terminal_absorbing` | [`op_verification.rs::tests`](../../../../../omega_engine/crates_rs/omega_wdp/src/ddc/op_verification.rs) | `test_terminalization.py::test_absorption` |
| **DDC-T-02** | Open residual ($\Gamma_2 > 0$) cannot terminalize; rejected as `TerminalizedOpenResidual`. | `Ddc.T_trichotomy_firewall` | [`op_verification.rs::terminalizing_an_open_residual_is_rejected`](../../../../../omega_engine/crates_rs/omega_wdp/src/ddc/op_verification.rs#L716) | `test_automaton.py::test_terminalized_open_residual` |
| **DDC-T-03** | Stabilized survivor ($\Gamma_2 = 0, \Phi_1 > 0$) may legitimately terminalize. | Survivor terminalization | [`op_verification.rs::a_survivor_may_legitimately_terminalize`](../../../../../omega_engine/crates_rs/omega_wdp/src/ddc/op_verification.rs#L630) | `test_terminalization.py::test_survivor_terminal` |
| **DDC-T-04** | Terminal receipt asserts `AuthorityEffect::None` unconditionally. | Sovereign Non-Authority | [`op_verification.rs::verified_trace_threads_state_and_still_mints_nothing`](../../../../../omega_engine/crates_rs/omega_wdp/src/ddc/op_verification.rs#L753) | `test_terminalization.py::test_authority_none` |

### Lean 4 Proof Kernel
[`lean4/Ddc/Terminalization.lean`](/atlas/archive/020_finite_obstruction_calculus/070_witnessed_difference_programme/docs/03_deletion_and_archive/source_archive/discrete_deformation_calculus_package/lean4/Ddc/Terminalization.lean):
```lean
theorem Ddc.terminal_absorbing : ∀ (s : State) (op : DdcOp), step (Terminal s) op = Terminal s
```

### Sovereign Rust Test Bindings
- [`omega_engine/crates_rs/omega_wdp/src/ddc/op_verification.rs`](../../../../../omega_engine/crates_rs/omega_wdp/src/ddc/op_verification.rs):
  - `terminalizing_an_open_residual_is_rejected()`: Asserts that an open residual ($\Gamma_2 > 0$) fails to terminalize with `OpViolation::TerminalizedOpenResidual`.
  - `terminalizing_exact_is_allowed()`: Validates that exact state ($\Phi_1 = 0, \Gamma_2 = 0$) seals cleanly.
  - `a_survivor_may_legitimately_terminalize()`: Asserts that a coherent topological survivor ($\Phi_1 > 0, \Gamma_2 = 0$) seals lawfully without failure.
  - `verified_trace_threads_state_and_still_mints_nothing()`: Proves that a verified, terminalized trace still yields `AuthorityEffect::None`.
- [`omega_engine/crates_rs/tests/omega_wdp/gtoc5_authority_firewall.rs`](../../../../../omega_engine/crates_rs/tests/omega_wdp/gtoc5_authority_firewall.rs):
  - Asserts that production sources cannot call authority or promotion constructors.

---

## 6. Falsifiers & Counterexamples

- **Open Boundary Sealing Rejection:** Attempting to terminalize an unclosed boundary ($\Gamma_2 > 0$) fails as `OpViolation::TerminalizedOpenResidual`.
- **Post-Terminal Mutation Rejection:** Attempting any operation on an already-terminalized trace halts under `OpViolation::TerminalAbsorbing`.
- **Authority Laundering Attempt:** Asserting operational standing from a verified trace is rejected by `non_authority.rs`.

---

## 7. Epistemic Scope & Nonclaims

```text
T seals an execution trace upon reaching a designated routing terminal.
T certifies that mathematical stopping conditions are satisfied within the declared window.
T does not confer operational authority (AuthorityEffect::None).
```
