# Omega Engine — The Symbol Game Codex (Audited & Corrected)

**AuthorityEffect:** None.
**Status:** Audited working note reconciling earlier exploratory examples and conversation transcripts against three Lean 4 source files.
**Primary Lean Sources:**

- [`SymbolGame.lean`](../../../../atlas/ANA-004-SYMBOLGAME/lean/SymbolGame.lean) — 13,140 lines; 0 `sorry`, 0 custom `axiom`.
- [`Rewriting.lean`](../../../../atlas/ANA-004-SYMBOLGAME/lean/Rewriting.lean) — 929 lines; 0 `sorry`, 0 custom `axiom` (note: per [`paper.md`](../../../../atlas/ANA-004-SYMBOLGAME/paper.md), 2 of 31 theorems depend on `Classical.choice`: `PFP.Rewriting.diagonal_refused_under_irreflexive` and `SymbolGame.Grammar.suffixes_sound`; the module is not choice-free).
- [`Protocol.lean`](../../../../atlas/ANA-004-SYMBOLGAME/lean/Protocol.lean) (formerly `PFP.lean`; byte-identical 10,635 lines) — 193 lines mentioning `sorry` (open `sorry` proof obligations in several namespaces) and 1 declared `axiom` (`PFP.S41.ModeEntered` at line 9058). In this document, only `sorry`-free declarations in `PFP.lean` / `Protocol.lean` are cited as checked theorems; open `sorry` items are fenced explicitly.

---

## 0. Scope, Terms, and Four-Axis Discipline

This document audits and corrects the original exploratory notes in this file:

1. The symbolic physics allegory ("The Higgs Field" and "Standard Model & Supersymmetry").
2. The LinkedIn LP-solver response, Prompts 1 & 2, and the Gemini 3.6 Pro reply (2026-08-11).
3. The definite-integral example ($\int_0^{10} x\,dx = 50$), the singular integral ($\int_0^{10} \frac{dx}{x-5}$), and the follow-up Gemini reply.
4. The ChatGPT 12152026 architecture notes (separation of concerns, compressed operad token counts, workflows, terminal routing, rewriting, and modes).
5. The finite linear specification notes, minimal context extension, and the contradictory "$O(1)$ 4-Step Prompt Compiler Pipeline" section.

**Terminology (Terms and Receipts):**

- A result has force only on **terms** (`SymbolGame.Terms`, `SymbolGame.lean:310`): the declared inputs, carrier, observation map, and checks shared between parties. Existing Lean identifiers that still contain the word `admission` / `admit` (e.g., `LAWVERE.AdmissionBoundary`, `admitDatum`, `admission_precedes_measurement_phi1`, `unadmitted_form_refused`) are cited verbatim.
- A **receipt** records what was actually checked against the terms. Neither prose claims nor balanced prompt packets mint authority (`SymbolGame.PromptWire.Symbolic.no_packet_authority`, `SymbolGame.lean:2986`).
- Four axes are kept distinct throughout: **(a) formal distinction**, **(b) structural obstruction**, **(c) operational specification**, and **(d) performed witnessing**.

---

## 1. Symbolic Physics Allegory ("The Higgs Field" & "Standard Model / Supersymmetry")

**Audit verdict:** The original "Genesis Sequence" (`Ψ₀ OP Ψ₀ = N`, `N OP N = L`, `L OP L = C`, `C = L || F₀`, `F₀ -> F₁`, `L ⊗ F₁ = Δ`, `Mass ∝ Area(Δ)`) and the two physics prompt strings are **speculative narrative notation (`EvidenceLevel.F0`)**, not mathematical or physical derivations (`SymbolGame.Template.SingleSlot.speculativeIdeasAreNotTheorems`, `SymbolGame.lean:4651`).

### 1.1 Five Failures and Concrete Counterexamples

1. **Self-commutativity contradiction (`Ψ₀ OP Ψ₀ = N`, "the void operates on itself, failing to commute").**
   - *Mathematical error:* For any binary operation $\mathrm{OP} : S \times S \to S$ and any element $x \in S$, reflexivity gives $x \mathbin{\mathrm{OP}} x = x \mathbin{\mathrm{OP}} x$. Non-commutativity ($x \mathbin{\mathrm{OP}} y \neq y \mathbin{\mathrm{OP}} x$) requires two distinct elements $x \neq y$. Using "failure to commute on itself" to generate the first distinction is circular.
   - *Counterexample:* Even in maximally non-commutative settings — matrix multiplication ($M \cdot M = M \cdot M$), Lie brackets ($[X, X] = 0 = [X, X]$), or left projection ($x \mathbin{\mathrm{OP}} y = x$) — an element always commutes with itself.
   - *Lean anchor:* `SymbolGame.Template.StandardBase.opSemantics` (`SymbolGame.lean:4849`) assigns `OP` only the default meaning `syntacticBinaryOperator` and forbids 8 unlicensed meanings (including multiplication, tensor product, boundary, coboundary, causality, and physical transition). `PFP.Rewriting.quiescent` and `forcedLift` (`Rewriting.lean:72–74`) require an explicit separating test $f$ with $f(x) \neq f(y)$ before lifting out of quiescence. Ungrounded-origin regress maps to `RefusalCode.carrierRegress` under DDC Class `M` (`PFP.S6.infinite_regress_gets_carrier_regress`, `PFP.lean:624`).

2. **Cycle-to-face conflation (`C = L || F₀`, `F₀ -> F₁` "pops open").**
   - *Structural error:* A closed 1-cycle (`C2`) is strictly distinct from a filled 2-face (`F1`). A loop cannot "pop" into a 2-cell without explicitly supplying a 2-cell in the carrier definition.
   - *Lean anchor:* `SymbolGame.Template.StandardBase.MSS0Level.cycle_is_not_face` (`SymbolGame.lean:4946`) and `face_requires_declared_two_cell` (`SymbolGame.lean:4979`). In `PFP.S2` (`K0_CHORD_SQUARE`, `PFP.lean:243–246`), the 1-cycle `z = [0, 0, 1, 1, 1]` satisfies `d1_cycle_z_zero` and remains an open $H_1$ cycle until a separate 2-cell `f1` is explicitly attached and independently checked (`PFP.S2`–`PFP.S5`).

3. **Simplicial product dimension mismatch (`L ⊗ F₁ = Δ`).**
   - *Mathematical error:* In simplicial topology, the product of a 1-simplex $\Delta^1$ (2 vertices) and a 2-simplex $\Delta^2$ (3 vertices) is the 3-dimensional triangular prism $\Delta^1 \times \Delta^2$ (6 vertices, triangulated into three 3-simplices), not a 2-simplex $\Delta^2$.

4. **Physical and spin-statistics counterexamples (`Mass ∝ Area(Δ)`, massless = photon, massive = fermion, Higgs = quantum of `F₀ -> F₁`).**
   - *Counterexample A (massive bosons):* The $W^\pm$ ($\approx 80.4\text{ GeV}$), $Z^0$ ($\approx 91.2\text{ GeV}$), and Higgs $H^0$ ($\approx 125\text{ GeV}$) are massive bosons. Spin-statistics (boson vs. fermion) does not coincide with zero vs. nonzero mass.
   - *Counterexample B (massless non-photons):* Gluons are massless gauge bosons subject to color confinement, not freely coasting photons.
   - *Counterexample C (combinatorial area cannot distinguish mass hierarchies):* Without an explicit metric and coupling map, every abstract 2-simplex has identical combinatorial data (3 vertices, 3 edges, 1 face). An unweighted `Area(Δ)` cannot separate the electron ($0.511\text{ MeV}$) from the top quark ($173\text{ GeV}$, ratio $\approx 3.4 \times 10^5$).
   - *Lean anchor:* In `SymbolGame.Template.StandardBase`, `MSS0Level.M1` ("Mass") is a topological lock bundling `(LockStructure, ObstructionClass, ConstraintInvariant)` (`mass_requires_lock_obstruction_invariant`, `SymbolGame.lean:5007`), not physical inertial mass. `import_requires_explicit_mapping` (`SymbolGame.lean:4888`) blocks importing continuous physics, Lie algebras, or differential geometry without an explicit mapping from the 38 primitives.

5. **Wire dialect violations and unverified physics prompt strings.**
   - Original prompt A (`Ψ₀ OP Ψ₀ = N ...`) uses Unicode glyphs, spaces, `=`, `||`, and `->`.
   - Original prompt B (`G E0 V0 M0 OP ...` and the "Standard Model & Supersymmetry" string) uses spaces and bare tokens outside angle brackets.
   - Neither parses under canonical uppercase G38 (`SymbolGame.glyph_universe_count`, `SymbolGame.lean:53`: exactly 38 characters `0–9`, `A–Z`, `<`, `>`, no whitespace; `wire_dialects_remain_explicit`, `SymbolGame.lean:113`), nor under strict packets (`SymbolGame.Packets.word_controls`, `SymbolGame.lean:13131`), nor under the lowercase `SymbolGame.Grammar` productions in `Rewriting.lean`.
   - Writing symbolic labels (`WB`, `ZB`, `H0`, `M1S`) does not derive, constrain, or check Standard Model or Supersymmetry structure (`SymbolGame.PromptWire.Symbolic.no_packet_authority`, `SymbolGame.lean:2986`).

### 1.2 Corrected Narrow Formulation (Lean-Backed MSS-0 Hierarchy Only)

Keep the symbolic hierarchy strictly inside its declared type definitions, separate from particle physics:

| Level | Lean Identifier | Declared Meaning in `SymbolGame.lean` | Required Witness / Fence |
| --- | --- | --- | --- |
| 1 | `MSS0Level.N` | 0-simplex (`Node`) | Explicit carrier element |
| 2 | `MSS0Level.L` | 1-simplex (`Edge`) | Explicit endpoints |
| 3 | `MSS0Level.C2` | Closed 1-chain loop (`Cycle`) | Distinct from `F1` (`cycle_is_not_face`) |
| 4 | `MSS0Level.F1` | 2-simplex (`Face`) | Declared `TwoCell` (`face_requires_declared_two_cell`) |
| 5 | `MSS0Level.M1` | Topological lock (`Mass`) | `LockStructure`, `ObstructionClass`, `ConstraintInvariant` |
| 6 | `MSS0Level.H1` | Recursive locus (`SelfModel`) | Declared `RecursiveEquivalence` |

Concrete finite example in Lean: `PFP.S2` (`K0_CHORD_SQUARE`, `PFP.lean:243–246`) checks $d_1 z = 0$ (`d1_cycle_z_zero`) and $d_1 d_2 = 0$ (`d1_d2_zero`) over exact integers (`ArithmeticDomain.exactInteger`). Attaching `f1` and sealing a receipt remain unverified until independent replay completes (`PFP.S5.genesis_receipt_claim_hygiene_no_math_verification`, `PFP.lean:517`).

---

## 2. LP Primal–Dual Certificate Prompting & Constrained Decoding

### 2.1 Scope Error in the Original LinkedIn Comparison

The original LinkedIn post challenged LLMs to **synthesize a general Python LP solver** evaluated on benchmark instances. Original Prompts 1 and 2 instead **hard-code the solution (`try<x=2,y=2>`), objective (`hit<10>`), and dual multipliers (`2*ub1+ub2`) of one 2-variable LP**. That tests *certificate formatting and step checking* on a single instance, not general algorithm synthesis or solver performance.

**Verified math of the example LP:** Maximize $3x + 2y$ subject to:

- `ub1`: $x + y \le 4$
- `ub2`: $x \le 2$
- `ub3`: $y \le 3$
- `nn`: $x \ge 0,\ y \ge 0$

Check:

- Primal feasibility at $(x, y) = (2, 2)$: $2+2 = 4 \le 4$, $2 \le 2$, $2 \le 3$, $2 \ge 0$, $2 \ge 0$. Objective: $3(2) + 2(2) = 10$.
- Dual feasibility with $\lambda = (\lambda_1, \lambda_2, \lambda_3) = (2, 1, 0) \ge 0$:
  $$2(x+y) + 1(x) + 0(y) = 3x + 2y \le 2(4) + 1(2) + 0(3) = 10.$$
- By weak LP duality, for every feasible $(x, y)$, $3x + 2y \le 10$, and $(2, 2)$ attains $10$. Therefore $(2, 2)$ is optimal with objective value $10$.

**Syntax and dialect notes on the original text:**

- The original alphabet line omitted separators (`A–Z`, `0–9`, `< >`).
- Original Prompt 1 omitted the closing `>` for the outer `lp<` block.
- This human-readable `<tag>` DSL is **not** canonical G38 (`SymbolGame.parse` rejects lowercase letters, operators, and whitespace; see `SymbolGame.lean:53, 113`).

### 2.2 Two Logical Gaps in Original Prompts 1 & 2 (with Counterexamples)

1. **Missing primal feasibility check.** Neither Prompt 1 nor Prompt 2 verifies that `try` satisfies `ub1`, `ub2`, `ub3`, and `nn`.
   - *Counterexample 1 (infeasible point matching dual bound):* On the exact same LP with the valid dual bound `2*ub1 + ub2 => 3x + 2y <= 10`, substitute `try<x=4, y=-1>`. Its objective is $3(4) + 2(-1) = 10$, matching `hit<10>`, yet $(4, -1)$ violates `ub2` ($4 \not\le 2$) and `nn` ($-1 \not\ge 0$).
   - *Counterexample 2 (infeasible LP):* Add `ub4<x <= -1>` alongside `nn<x>=0, y>=0>`. The feasible set is empty, yet `2*ub1 + ub2 => 3x + 2y <= 10` and `hit<10>` for `try<x=2, y=2>` still match, falsely emitting `qed<try=opt>`.
   - *Lean anchor:* `Margarita.certified_optimality` (`SymbolGame.lean:10415`) requires an attaining potential on the declared carrier plus weak duality. `PFP.S57` (`repairGuidance Gate.G3_WITNESS`, `PFP.lean:5220`) states: *"Recompute the certificate and check feasibility before matching objective values."*

2. **Missing dual multiplier sign check ($\lambda_i \ge 0$).** Adding $\le$-inequalities with negative multipliers reverses inequality direction.
   - *Counterexample:* Given `ub1<x <= 10>`, `ub2<x <= 2>`, `nn<x >= 0>`, an unchecked combination `2*ub2 - 1*ub1` produces LHS $2x - x = x$ and naive RHS $2(2) - 10 = -6$, falsely deriving `x <= -6` (refuted by feasible $x = 1$).

### 2.3 Corrected Complete Primal–Dual Candidate Packet

- Human-readable DSL candidate packet; host replay is required before accepting optimality.

```text
lp<
  max<3x+2y>
  var<x,y>
  ub1<x+y<=4>
  ub2<x<=2>
  ub3<y<=3>
  nn<x>=0,y>=0>
  try<x=2,y=2>
  check_primal<
    ub1<2+2=4<=4>
    ub2<2<=2>
    ub3<2<=3>
    nn<2>=0,2>=0>
  >
  hit<3*2+2*2=10>
  dual_proof<
    check_dual_signs<lam1=2>=0,lam2=1>=0,lam3=0>=0>
    use<2*ub1+1*ub2+0*ub3>
    lhs<2*(x+y)+1*x=3x+2y>
    rhs<2*4+1*2=10>
    derive<3x+2y<=10>
  >
  candidate_status<PRIMAL_DUAL_MATCH_PENDING_HOST_CHECK>
>
```

### 2.4 Audit of the Historical Gemini 3.6 Pro Response (2026-08-11)

Six claims in that response are false or unsupported against mathematics and the Lean sources:

| Original Claim | Audit Verdict & Counterexample | Lean Source Anchor |
| --- | --- | --- |
| "`proof< use<...> derive<...> >` forces a strict $C^0 \to C^1 \to C^2$ cochain progression." | **False metaphor.** Nested angle brackets define no coboundary operators $d_0, d_1$ and no nilpotency law $d_1 \circ d_0 = 0$. | `FiniteQM.CochainComplex` (`SymbolGame.lean:10173`); `PFP.S2.d1_d2_zero` (`PFP.lean:246`) |
| "Attention is trapped inside `proof< ... >`; it cannot leak context." | **False about causal Transformers.** Self-attention at token $t$ attends over all prior tokens $1 \dots t$; in fact `use<2*ub1+ub2>` must read `ub1` and `ub2` declared outside `proof<`. Contrast runtime KV-cache/logit masking in Mode 03 (`PFP.S38`, where real-valued masking theorems remain `DRAFT`). | `PFP.S38.rule3_no_post_hoc_bypass` (`PFP.lean:8461`) |
| "If `use` does not equal `derive`, the proof block fails to close." | **False.** *Counterexample:* `proof< use<2*ub1+ub2> derive<3x+2y<=999> > qed<try=opt>` has balanced brackets yet is mathematically invalid. Only an external checker can reject it. | `PFP.S19.fix_pfp01_mut_01_off_by_one`, `fix_pfp01_mut_03_false_certainty` (`PFP.lean:2638–2662`); `no_packet_authority` (`SymbolGame.lean:2986`) |
| "Local green becomes global green." | **False in general.** Four distinct countermodels show local agreement or per-stage checks fail to establish global validity. | `SymbolGame.RouteFixture.current_report_not_stable` (`SymbolGame.lean:493`); `BQNF.unextended_scalar_mean_insufficient` (`SymbolGame.lean:11480`); `towerEval_union_still_misses_global_diagonal` (`SymbolGame.lean:12365`); `PFP.S57.verify_successors` (`PFP.lean:5023`) |
| "'Forced Adjunction' and '87.5% bullshit reduction'." | **Category error & unsubstantiated figure.** Tag syntax defines no categories, functors, or natural bijection (`PrimitiveRealizationObligation` is open). No benchmark or receipt in the three Lean files supports `87.5%`. | `PrimitiveRealizationObligation` (`SymbolGame.lean:5042`); `general_efficacy_not_established` (`SymbolGame.lean:8631`); `efficacy_not_established` (`SymbolGame.lean:2630`) |
| "Probability of wrong code drops to near zero; BQNF mapped into latent space." | **Unbounded overclaim & category confusion.** Unmasked softmax assigns positive probability to every token; lexical/syntactic pass is independent of semantic verification. `BQNF` is a relational view-maintenance state-extension contract retaining `(SUM, COUNT)` to maintain `AVG`, not an LLM latent-space mapping. | `candidate_verification_independent_of_lexical_pass` (`SymbolGame.lean:8928`); `BQNF.ExtendedState` (`SymbolGame.lean:11436–11680`) |

---

## 3. Definite Integration, Singularity Classification, and Cauchy Principal Value

### 3.1 Audit of the $\int_0^{10} x\,dx = 50$ Example

1. **Unsubstantiated empirical claim and false physical-impossibility claim:** No receipt supports a "massive risk" that LLMs answer $\sum_{i=0}^{10} i = 55$ for $\int_0^{10} x\,dx$, and plain text `carrier<x:R, cont>` cannot prevent an unmasked model from emitting `hit<55>`. Moreover, the example pre-supplies both `try<F(x)=(x^2)/2>` and `hit<50>`.
2. **Missing derivative check $F'(x) = f(x)$:**
   - *Counterexample:* Replacing `try<F(x)=(x^2)/2>` and `hit<50>` with `try<F(x)=x^2>` and `hit<100>` passes `use<F(10)-F(0)>` → `derive<10^2 - 0^2>` → `derive<100 - 0>` → `qed<try=hit>` while returning the wrong integral ($100 \neq 50$) because $F'(x) = 2x \neq x$. A valid FTC check must verify both continuity/integrability of $f$ on $[a,b]$ and $F'(x) = f(x)$ on $(a,b)$ (with continuity of $F$ on $[a,b]$), not only $F(b) - F(a)$.
3. **Category error ("up-functor lift"):** Antidifferentiation (defined up to an additive constant on each connected interval) is not defined as a functor between categories in this DSL.
4. **Substrate mismatch with exact-rational Lean specs:** `SymbolGame.Operad.Compressed.layer0RingConstraint` (`SymbolGame.lean:8686`) requires an exact field or polynomial ring ("no continuous reals R"), and `import_requires_explicit_mapping` (`SymbolGame.lean:4888`) gates continuous imports. Declaring `x : R` therefore designates an **external classical real-analysis domain**, not a native exact-rational Symbol Game carrier.

### 3.2 Audit of the $\int_0^{10} \frac{dx}{x-5}$ Singularity Analysis

**Critical mathematical error — simple pole mislabeled as "essential singularity":**

The original text called $x = 5$ an "essential singularity" four times while calling it a "pole" in Route 2. In complex and real analysis, $f(z) = \frac{1}{z-5}$ has a **simple pole (pole of order 1)** at $z = 5$: its Laurent expansion about $z = 5$ has only one negative-power term ($a_{-1} = 1$, $a_{-k} = 0$ for all $k \ge 2$, residue $1$). An essential singularity requires infinitely many nonzero negative-power Laurent terms (such as $e^{1/(z-5)}$).

**Three counterexamples showing why singularity type and symmetric excision matter:**

1. **True essential singularity (no finite Cauchy Principal Value):** Let $h(x) = e^{1/(x-5)}$ on $[0, 10]$. For $x \in [0, 5-\epsilon]$, $0 < e^{1/(x-5)} < 1$, so $0 < \int_0^{5-\epsilon} h(x)\,dx \le 5$. For $t = x - 5 \in [\epsilon, 5]$, $e^{1/t} > \frac{1}{2t^2}$, so
   $$\int_{5+\epsilon}^{10} e^{1/(x-5)}\,dx > \int_{\epsilon}^{5} \frac{dt}{2t^2} = \frac{1}{2\epsilon} - \frac{1}{10} \to +\infty \quad (\epsilon \to 0^+).$$
   No finite symmetric Cauchy Principal Value exists.
2. **Even-order pole (no finite Cauchy Principal Value):** Let $g(x) = \frac{1}{(x-5)^2}$ on $[0, 10]$. For $0 < \epsilon < 5$,
   $$\int_0^{5-\epsilon} \frac{dx}{(x-5)^2} + \int_{5+\epsilon}^{10} \frac{dx}{(x-5)^2} = \left(\frac{1}{\epsilon} - \frac{1}{5}\right) + \left(\frac{1}{\epsilon} - \frac{1}{5}\right) = \frac{2}{\epsilon} - \frac{2}{5} \to +\infty \quad (\epsilon \to 0^+).$$
3. **Asymmetric excision of the simple pole (value depends on cutoff ratio):** Excising $[5-\epsilon, 5+c\epsilon]$ with $c > 0$ and $0 < \epsilon < \min(5, 5/c)$ gives
   $$\int_0^{5-\epsilon} \frac{dx}{x-5} + \int_{5+c\epsilon}^{10} \frac{dx}{x-5} = (\ln \epsilon - \ln 5) + (\ln 5 - \ln(c\epsilon)) = -\ln c.$$
   For any real number $r$, choosing $c = e^{-r}$ yields $r$. The value $0$ holds **only** under the symmetric cutoff $c = 1$, canceling $\ln \epsilon - \ln \epsilon = 0$ *before* taking $\epsilon \to 0^+$ (never splitting $\lim(\ln\epsilon - \ln\epsilon)$ into $-\infty + \infty$).

**Additional source and governance corrections:**

- **Finite rational $\Phi_1$ vs. $\infty$:** In `SymbolGame.lean` (`Margarita.classify`, `SymbolGame.lean:10430`) and `PFP.lean` (`PFP.S8.CochainValue := Rat`, `PFP.lean:820`), $\Phi_1$ is a finite exact rational (`Rat`). Divergence of an improper real integral must be recorded as a typed refusal (`REFUSED_NON_INTEGRABLE_POLE` / `nonDescent`), not `phi_1<infinity>`.
- **Removed dead external link & unformalized terms:** The original external local-filesystem link to `018_presentation_change_calculus.md` does not exist on disk and has been removed. The labels `DDA Law 3`, `DDA Law 7`, `C -> R -> M -> T`, `C -> D -> E -> I -> T`, `AutoP`, and `Symmetry Hunter` are not formalized in `SymbolGame.lean`, `Rewriting.lean`, or `PFP.lean` (`SymbolGame.lean:28` notes that complete PFP, CODA, and DDC runtimes remain outside that module's proof scope). Only `DDCClass.m` (`PFP.S6`), typed refusal, and `nonDescent_iff` (`Rewriting.lean:765`) appear in those three files.
- **Rebuttal to Gemini Response 2:** A trace tape string does not verify mathematical descent (`PFP.S5.genesis_receipt_claim_hygiene_no_math_verification`, `PFP.lean:517`), and a prompt DSL is not a "type-checker for the latent space" without an external host checker.
- **Recovery / escalation question answered from Lean:** Upon a Class `M` refusal, execution halts (`PFP.S6.pathological_state_arrests`, `PFP.lean:658`). Re-entry from quarantine requires an explicit exact repair certificate and dual-witness sign-off (`PFP.S28.next_test_blocks_without_certificate`, `PFP.lean:6794`), not autonomous silent rewriting. Replacing standard Riemann/Lebesgue integration on $[0, 10]$ with symmetric Cauchy Principal Value on $[0, 10]\setminus\{5\}$ changes the **terms** of the question (`SymbolGame.Terms`) and is not licensed by failure of Route 1 (`LAWVERE.AdmissionBoundary.old_exhaustion_does_not_imply_arbitrary_license`, `SymbolGame.lean:13070`).

### 3.3 Corrected Route 1 and Route 2 DSL Encodings

- External classical real-analysis domain; syntax below is illustrative, not G38.

**Route 1 — Refusal of standard improper integral on $[0, 10]$:**

```text
int<
  domain_tag<EXTERNAL_CLASSICAL_REAL_ANALYSIS>
  carrier<x:[0,10], standard_riemann_or_lebesgue>
  var<x>
  map<f(x)=1/(x-5)>
  bound<0,10>
  obstruction<
    locus<x=5>
    type<simple_pole_order_1>
    laurent_principal_part<1/(x-5)>
    one_sided_divergences<left:-infinity, right:+infinity>
  >
  refusal<
    class<DDC_M_TYPED_REFUSAL>
    reason<standard_improper_integral_diverges_at_simple_pole<x=5>>
  >
  terminal<REFUSED_NON_INTEGRABLE_POLE>
>
```

**Route 2 — Explicit change of terms to symmetric Cauchy Principal Value:**

```text
int<
  domain_tag<EXTERNAL_CLASSICAL_REAL_ANALYSIS>
  carrier<x:[0,10] \ {5}, symmetric_excision>
  var<x>
  map<f(x)=1/(x-5)>
  bound<0,10>
  terms_change<
    mode<cauchy_principal_value_symmetric>
    excise<x=5>
    cutoff<0 < eps < 5>
    split<[0, 5-eps] U [5+eps, 10]>
    note<asymmetric cutoff [5-eps, 5+c*eps] yields -ln(c), not 0>
  >
  candidate_antiderivative<F(x)=ln|x-5|, domain: R \ {5}>
  check_derivative<F'(x)=1/(x-5) on [0,5-eps] and [5+eps,10]>
  hit<0>
  proof_candidate<
    use<lim_{eps->0+} ((F(5-eps)-F(0)) + (F(10)-F(5+eps)))>
    derive<lim_{eps->0+} ((ln(eps)-ln(5)) + (ln(5)-ln(eps)))>
    cancel_before_limit<lim_{eps->0+} 0>
    derive<0>
  >
  terminal<PENDING_HOST_CHECK_UNDER_CPV_TERMS>
>
```

**Section 3 Claim Hygiene Summary:**

1. **Supports:** Distinguishing a non-integrable simple pole under standard integration (Route 1) from a symmetric Cauchy Principal Value defined on explicitly modified terms (Route 2).
2. **Does not support:** That raw LLM completions enforce these distinctions without an external parser/evaluator, or that `DDA Law 3/7` are proved in the three Lean files.
3. **Narrowest defensible claim:** For $f(x) = 1/(x-5)$ on $[0, 10]$, the standard improper integral diverges at the simple pole $x=5$, whereas the symmetric Cauchy Principal Value equals $0$ under $0 < \epsilon < 5$ with pre-limit cancellation.
4. **Next test needed:** Add an external symbolic/interval verifier check testing both `1/(x-5)` (symmetric vs. asymmetric cutoff) and `1/(x-5)^2` (divergence under symmetric cutoff).

---

## 4. PFP Architecture, Compressed Operad Metrics, Workflows, and Rewriting

Reconciliation of the ChatGPT 12152026 notes against `SymbolGame.lean`, `Rewriting.lean`, and `PFP.lean`:

### 4.1 Separation of Concerns & Host Authority

- **Confirmed in Lean:** Model-generated continuation flags carry no execution authority. `PromptSchema.V2.ProcessIntegrity` (`SymbolGame.lean:3848, 4071`) includes `should_continue` inside a payload carrying `AuthorityEffect.none`, and `PFP.S57.acceptance_is_host_supplied` (`PFP.lean:5201`) keeps acceptance host-supplied.
- **Note on external links:** The original GitHub blob links to `anomalon` YAML files lie outside the three audited Lean files and are not re-verified here.

### 4.2 Compressed Operad Token Records (`18,162` vs. `1,270`)

- **Confirmed arithmetic:** Across `sampleDenominator = 7` stored pilot records (`pilot_004`–`pilot_010`), `baselineInputTokensTotal = 18162`, `compressedInputTokensTotal = 1270`, and exact rational ratio `18162/1270 = 14.3007874016×` (`SymbolGame.Operad.Compressed.compression_ratio_gt_14`, `SymbolGame.lean:8600`; `PFP.S56.empirical_baseline_ratio_of_input_token_totals`, `PFP.lean:4818`).
- **Mandatory Lean fences omitted in the original notes:**
  1. `stored_summary_does_not_authenticate_provider` (`SymbolGame.lean:8622`).
  2. `freshProviderReplay = false` and `general_efficacy_not_established` (`SymbolGame.lean:8631`; `PFP.S56.empirical_baseline_general_efficacy_not_established`, `PFP.lean:4828`).
  3. **Counterexample (`pilot_008`):** The historical lexical classifier accepted empty output (a zero-output seed arm recorded `passed = true`). Therefore `lexical_pass_not_semantic_verification` (`SymbolGame.lean:8657`) and `candidate_verification_independent_of_lexical_pass` (`SymbolGame.lean:8928`).
  4. `refusal_elimination_not_established` and `float_drift_elimination_not_established` (`SymbolGame.lean:8640, 8645`).
  5. **Cost-accounting scope:** Input token totals omit output tokens (`PFP.S18.token_total_includes_output`, `PFP.lean:2211`) and fixed/per-use overhead (`SymbolGame.Cost.Ledger`, `SymbolGame.lean:822`).

### 4.3 Workflow Stage Graph (`PFP.S57`)

The original diagram omitted `VERIFY → REPAIR`, `VERIFY → RECORD`, and `RepairBudget`. The exact 6-stage graph declared in `PFP.S57` (`PFP.lean:5023–5028, 5142`) is:

```text
P0_MINE_OPERAD -> P1_DERIVE -> P2_VERIFY
                                 |-- accepted                     -> P4_CHALLENGE
                                 |-- repairable_candidate_defect  -> P3_REPAIR -> P2_VERIFY (budgeted)
                                 |-- checked_terminal_refusal     -> P5_RECORD
                                 |-- checker_or_infra_defect      -> P5_RECORD

P4_CHALLENGE
  |-- survives                                  -> P5_RECORD
  |-- genuine_obstruction_and_budget_remains    -> P3_REPAIR -> P2_VERIFY (budgeted)
  |-- unresolved                                -> P5_RECORD
```

Checked (`sorry`-free) anchors: `verify_successors` (`PFP.lean:5023`), `repair_successor_unique` (`PFP.lean:5026`), `challenge_successors` (`PFP.lean:5028`), `no_repair_without_budget` (`PFP.lean:5142`). Note: `entry_reaches_terminal`, `certificate_excludes_verdict`, and `repair_carries_only_failed_gates` in `PFP.S57` currently remain open `sorry` obligations in `PFP.lean` and are not cited as proved.

### 4.4 Terminal Routing Separation (`PFP.S8`, `Margarita`, `SymbolGame.ReplayResult`)

The original note conflated `OpenObstruction` with `Refusal` (`OpenObstruction → Refusal`). The Lean sources keep them disjoint:

- **`PFP.S8.TerminalStatus` (`PFP.lean:1014`, `sorry`-free):** `Exact`, `StabilizedSurvivor`, `OpenObstruction`, and `Refused` are pairwise disjoint (`terminal_status_disjoint`). Also `digest_does_not_establish_authenticity` (`PFP.lean:984`, `sorry`-free). *Open `sorry` fence:* `exact_requires`, `stabilized_requires`, `open_requires`, `refused_on_typed_refusal`, and `seal_only_after_checks` in `PFP.S8` currently contain `sorry` in `PFP.lean`.
- **`Margarita.GateState` (`SymbolGame.lean:10424`):** `exact`, `stabilizedSurvivor`, `openObstruction`, and `unverified`. By `unverified_iff` (`SymbolGame.lean:10466`), negative $\Phi_1$ or negative curvature $\Gamma_2$ classifies as `unverified`.
- **`SymbolGame.ReplayResult` (`SymbolGame.lean:397`):** `verified`, `obstruction`, and `budgetUnknown` — confirming that running out of budget is distinct from a mathematical obstruction.

### 4.5 Rewriting and Boundary Wire Fences (`Rewriting.lean` & `PromptWire.Symbolic`)

Checked theorems: `PFP.Rewriting.lossless` (`Rewriting.lean:125`), `noCollision` (`Rewriting.lean:146`), `newman` (`Rewriting.lean:175`), `cancel` (`Rewriting.lean:197`), `outside` (`Rewriting.lean:209`), `missingRefuses` (`Rewriting.lean:246`), `pass` (`Rewriting.lean:267`), and `nonDescent_iff` (`Rewriting.lean:765`). Four mandatory fences apply:

1. **Dialect separation:** Lowercase `mss-boundary-v1` wire (`<<p><v1><<q><s0>><<c><s1>>>`) is **not** canonical uppercase G38 (`wire_dialects_remain_explicit`, `SymbolGame.lean:113`).
2. **Flat pre-genesis grammar:** `PFP.Rewriting.inscription` rejects nested `<<` (`PFP.Rewriting.flat`, `Rewriting.lean:64`).
3. **Syntax is not semantic role verification:** Role correctness requires an external predicate (`SymbolGame.PromptWire.Symbolic.RoleAssignmentsVerified`, `SymbolGame.lean:2990`), and no packet grants authority (`no_packet_authority`, `SymbolGame.lean:2986`).
4. **Confluence is not semantic preservation:** `newman` establishes joins under decreasing weight and local confluence, not preservation of future observations. Partial-step refusals are observable and absorbing (`PFP.Rewriting.refusal_separates`, `Rewriting.lean:734`; `path_preserves_future`, `Rewriting.lean:746`).

### 4.6 Mode List Reconciliation (`PFP.S36`)

All eight mode IDs cited in the original notes match `PFP.S36` (`allModes_length`, `PFP.lean:8086`, 20 modes total), with contract coverage distinguished below:

| Mode ID | `PFP.S36` Name | Dedicated Contract in `PFP.lean`? |
| --- | --- | --- |
| 01 | Hieroglyphics & Glyph Alphabets | Yes (`PFP.S34`, `PFP.S35`) |
| 04 | Epistemic Antibody Injections | Manifest entry only |
| 05 | Skill Injection & Operad Morphisms | Yes (`PFP.S39`) |
| 07 | S(n) Permutation & Braid Equivariance | Manifest entry only |
| 09 | Lean 4 Proof Kernel Elaboration | Yes (`PFP.S42`) |
| 13 | Normal Form Confluent Chase | Yes (`PFP.S47`) |
| 14 | Fail-Closed Typed Refusal | Manifest entry only |
| 19 | Genesis First-Cut `<arb>` Marking | Manifest entry only |

---

## 5. Finite Linear Specifications, Minimal Context Extension, and Compiler Claims

### 5.1 Finite-Dimensional Linear Specification (over a Field $K$, e.g., $\mathbb{Q}$)

Let $A : V \to W$ and $Q : V \to Z$ be $K$-linear maps between finite-dimensional vector spaces over a field $K$. Given the specification $Ax = b$ and requested answer $Qx$, the exact trichotomy is:

| Condition | Diagnosis | Lean / Proof Witness |
| --- | --- | --- |
| $b \notin \operatorname{im} A$ | Inconsistent requirements | Solution set $\{x \in V : Ax = b\} = \emptyset$ |
| $b \in \operatorname{im} A$ and $\ker A \not\subseteq \ker Q$ | Underdetermined answer | Pick $x_0$ with $Ax_0 = b$ and $v \in \ker A \setminus \ker Q$; then $x_1 = x_0 + v$ satisfies $Ax_1 = b$ and $Qx_1 \neq Qx_0$, witnessing `SymbolGame.Obstructs A Q x_0 x_1` (`SymbolGame.lean:211`; `obstruction_excludes_decoder`, `SymbolGame.lean:266`) |
| $b \in \operatorname{im} A$ and $\ker A \subseteq \ker Q$ | Determinate answer (lawful forgetting) | `SymbolGame.FiberConstant A Q` (`SymbolGame.lean:214`); unique decoder on realized image (`unique_realized_decoder_iff`, `SymbolGame.lean:235`) |

Finite fixture in Lean: `SymbolGame.LinearFixture` (`SymbolGame.lean:370–382`) checks `requested_sum_already_determined`, `requested_x_obstructed`, and `supplied_value_determines_x`.

**Scope counterexamples (outside field-linear equations):**

- *Over $\mathbb{Z}$:* $2x = 1$ has a solution over $\mathbb{Q}$ ($1 \in \operatorname{im}_{\mathbb{Q}} A$) but no integer solution.
- *Nonlinear / inequality constraints:* $x^2 = 1$ over $\mathbb{Q}$ has a 0-dimensional solution set $\{-1, +1\}$ yet $Q(x) = x$ is underdetermined; $x^2 \le 0$ over $\mathbb{R}$ uniquely determines $Q(x) = x = 0$ without a rank-1 linear equation.

### 5.2 Minimal Context Extension (Formal Lower Bound & Counterexamples)

- **Task:** Given consistent $Ax = b$ ($b \in \operatorname{im} A$) and linear query $Q : V \to Z$, determine $Qx$ uniquely using additional linear constraints $Cx = d$.
- **Comparison class:** All $K$-linear maps $C : V \to K^k$ paired with externally supplied values $d \in K^k$ (`SymbolGame.Terms`) such that $[A; C]x = [b; d]$ remains consistent.
- **Cost measure:** Number of scalar linear constraints $k = \dim(K^k)$.

**Lower bound and attainment:**

$$k_{\min} = \dim Q(\ker A).$$

*Proof:* Restricting $C$ to $\ker A$ gives $\dim(\ker A \cap \ker C) = \dim \ker(C|_{\ker A}) \ge \dim \ker A - k$. If $\ker A \cap \ker C \subseteq \ker Q$, then $\ker A \cap \ker C \subseteq \ker(Q|_{\ker A})$, so $\dim \ker(Q|_{\ker A}) \ge \dim \ker A - k$. By rank-nullity,
$$\dim Q(\ker A) = \dim \ker A - \dim \ker(Q|_{\ker A}) \le k.$$
Conversely, selecting a basis of $Q(\ker A)$ of size $k_{\min}$, extending to separating linear functionals $\ell_1, \dots, \ell_{k_{\min}} \in Z^*$, and setting $C(v) = (\ell_1(Qv), \dots, \ell_{k_{\min}}(Qv))$ attains $k = k_{\min}$ whenever the values $d = Cx$ can be lawfully supplied.

**Two counterexamples tightening the bound:**

1. **Kernel inclusion alone does not preserve consistency.** Take $A(x,y) = x + y$, $b = 4$, $Q(x,y) = x$, and $C(x,y) = (x+y, x)$ with $d = (5, 2)$. Here $\ker A \cap \ker C = \{0\} \subseteq \ker Q$, yet $[A; C]x = [b; d]$ is inconsistent ($x+y=4$ and $x+y=5$). Both $[b; d] \in \operatorname{im}[A; C]$ and $\ker A \cap \ker C \subseteq \ker Q$ are required.
2. **Restricted constraint repertoires can exceed or defeat $k_{\min}$.** Let $V = \mathbb{Q}^3$, $A = 0$, $Q(x,y,z) = x + y$ ($\dim Q(\ker A) = 1$). Over unrestricted linear functionals, $k_{\min} = 1$ via $C(x,y,z) = x + y$. If only single-coordinate queries $\{x, y, z\}$ are permitted, $2$ queries ($x$ and $y$) are needed. If only $\{z\}$ is permitted, $Q$ cannot be determined at all. Compare `SymbolGame.Refinement.target_not_in_V` (`SymbolGame.lean:775`) and `LAWVERE.AdmissionBoundary.old_exhaustion_does_not_imply_arbitrary_license` (`SymbolGame.lean:13070`).

*Note on `Ball<P>`:* `Ball` is undefined in `SymbolGame.lean`, `Rewriting.lean`, and `PFP.lean`. The pipeline is expressed directly using Lean-defined primitives below.

### 5.3 Refutation of the Contradictory "$O(1)$ 4-Step Prompt Compiler Pipeline"

**Internal contradiction in the original file:** The ChatGPT table (original lines 463–470) explicitly corrected four false claims ($O(1)$ validation, $n_\Pi \neq 0$ as ambiguity detection, automatic $[\omega]$ nullification, and zero-residual first-pass correctness). The very next section (original lines 556–618) re-asserted all four verbatim. Those five claims are refuted below:

1. **"$O(1)$ Cohomological Filter / $O(1)$ matrix projection time."**
   - *Counterexample:* Parsing a prompt of length $n$ requires $\Omega(n)$ time (`SymbolGame.parse`, `BoundaryTree.parse`). Pairwise finite collision checking (`SymbolGame.hasCollision`, `SymbolGame.lean:283`) scales as $O(m^2)$ over $m$ rows. Exact rational Gaussian elimination scales polynomially in matrix dimensions and bit-width. $O(1)$ holds only for a fixed-dimension, fixed-bitwidth precompiled test excluding parsing and compilation.

2. **"$n_\Pi(P) = (I - D\Pi(P))\cdot v(P) \neq 0$ detects ambiguity/contradiction and isolates the exact missing variable."**
   - *Undefined operator:* Differential calculus $D\Pi(P)$ is not defined on discrete token strings $\Sigma^*$.
   - *Counterexample A ($n_\Pi \neq 0$, zero ambiguity — lawful forgetting):* On $V = \mathbb{Q}^2$, let $\Pi(x,y) = (x, 0)$, $v = (0, 1)$, and $Q(x,y) = x$. Then $n_\Pi = (I - \Pi)v = (0, 1) \neq 0$, yet $\ker \Pi \subseteq \ker Q$ so $Q$ is completely determined (`LinearFixture.requested_sum_already_determined`, `SymbolGame.lean:370`; `ProjectionFixture.extended_report_still_hides_identity`, `SymbolGame.lean:348`; `all_boolean_demands_iff_injective`, `SymbolGame.lean:714`).
   - *Counterexample B ($n_\Pi = 0$, contradictory or ambiguous):* Under lossless $\Pi = I$ ($n_\Pi = 0$), the system $x = 0 \land x = 1$ is contradictory, and $x + y = 4$ with $Q(x,y) = x$ is ambiguous (`LinearFixture.requested_x_obstructed`, `SymbolGame.lean:373`). See also `LAWVERE.ObstructionSeparation.missing_image_without_projection_obstruction` and `projection_obstruction_without_missing_image` (`SymbolGame.lean:12246–12256`).
   - *Non-uniqueness:* For $x + y = 4$ with $Q(x,y) = x$, supplying $y = 2$, $x - y = 0$, or $2x + 3y = 10$ all determine $x$. There is no unique "exact missing variable."

3. **"Appends only the single missing schema contract to nullify $[\omega]$."**
   - *Counterexample A (multi-dimensional deficit):* $V = \mathbb{Q}^3$, $A = 0$, $Q(x,y,z) = (x, y)$ has $k_{\min} = 2$; no single scalar constraint suffices.
   - *Counterexample B (inconsistency):* If $\{x : Ax = b\} = \emptyset$ (e.g., $x = 0 \land x = 1$), appending any extra constraints $(C, d)$ keeps $\{x : Ax = b \land Cx = d\} = \emptyset$.
   - *Counterexample C (diagonal obstructions persist):* Every finite lift and even the countable union table still miss their own diagonal (`LAWVERE.FiniteLiftAndChain.liftTable_still_misses_new_diag`, `SymbolGame.lean:12313`; `towerEval_union_still_misses_global_diagonal`, `SymbolGame.lean:12365`).
   - *Counterexample D (no fabrication license):* Detecting an obstruction does not license fabricating missing terms (`LAWVERE.AdmissionBoundary.old_exhaustion_does_not_imply_arbitrary_license`, `SymbolGame.lean:13070`).

4. **"Zero-residual execution yields the exact answer on the first pass with zero retries."**
   - *Counterexample:* On a determinate linear system with a unique solution ($x + 2y = 5,\ 3x - y = 1$), a model can still emit an off-by-one answer, sign flip, or unearned certainty (`PFP.S19.fix_pfp01_mut_01_off_by_one`, `fix_pfp01_mut_03_false_certainty`, `PFP.lean:2638–2662`), or empty output accepted by a weak lexical filter (`candidate_verification_independent_of_lexical_pass`, `SymbolGame.lean:8928`). Zero projection residual implies existence of a unique decoder (`unique_realized_decoder_iff`), not error-free evaluation without host replay.

5. **"Exponential API token usage vs. single-pass execution."**
   - A single-turn prompt is not exponential in token usage. Conversely, PFP workflows incur legend/codebook overhead and bounded `REPAIR`/`CHALLENGE` turns (`SymbolGame.Cost.Ledger`, `SymbolGame.lean:822`; `PFP.S57`), and fewer steps do not automatically cost less (`SymbolGame.RouteFixture.shorter_route_costs_more`, `SymbolGame.lean:551`: 1-step route costs `5` while 2-step route costs `2`).

### 5.4 Corrected Checked-Compilation & Verification Pipeline

```text
Raw Prompt P
  -> Parse / Compile into declared dialect & schema (cost depends on |P|)
  -> Check consistency & protected-demand determinacy (A, b, Q; or finite hasCollision)
       |-- Inconsistent (b ∉ im A)            -> Typed Refusal (certificate)
       |-- Underdetermined (ker A ⊄ ker Q)    -> Request Terms extension (k_min = dim Q(ker A)
       |                                         under unrestricted linear functionals)
       |                                         OR record OpenObstruction / Refusal
       |-- Determinate (b ∈ im A, ker A ⊆ ker Q) -> Dispatch candidate generation (P1_DERIVE)
                                                      -> Independent Host Verification (P2_VERIFY)
                                                      -> P4_CHALLENGE / budgeted P3_REPAIR
                                                      -> P5_RECORD (ReplayResult receipt)
```

| Aspect | Unchecked Free-Form Prompting | Checked PFP / Symbol Game Pipeline |
| --- | --- | --- |
| **Parsing & Checking Cost** | Variable; unparsed prose | Variable in prompt size, row count, and bit-width (`O(1)` only for fixed precompiled checks) |
| **Ambiguity / Consistency** | Implicit; model may guess | Checked relative to declared `(A, b, Q)` or finite `hasCollision`; lawful forgetting allowed |
| **Missing Information** | Model may invent defaults | Requests externally supplied `Terms` (or emits refusal/open obstruction) |
| **Correctness Assurance** | None beyond model output | Independent host replay (`ReplayResult`), bounded `P3_REPAIR`, `P4_CHALLENGE` |
| **Token / Step Cost** | Depends on prompt/retries | Includes legend/codebook and bounded repair/challenge overhead (`Cost.Ledger`) |

---

## 6. Master Audit & Counterexample Ledger

| ID | Original Claim (Location) | Failure Class | Concrete Counterexample / Witness | Lean Anchor |
| --- | --- | --- | --- | --- |
| F01 | `Ψ₀ OP Ψ₀ = N`, "failing to commute" (§1) | Reflexivity contradiction | $x \mathbin{\mathrm{OP}} x = x \mathbin{\mathrm{OP}} x$ even for matrices, Lie brackets, left projection | `opSemantics` (`SymbolGame.lean:4849`); `quiescent` (`Rewriting.lean:72`) |
| F02 | `C = L \|\| F₀`, `F₀ -> F₁` "pops open" (§1) | Type conflation (`C2` vs `F1`) | `K0_CHORD_SQUARE` has $d_1 z = 0$ with no filled 2-cell until attached | `cycle_is_not_face` (`SymbolGame.lean:4946`); `d1_cycle_z_zero` (`PFP.lean:243`) |
| F03 | `L ⊗ F₁ = Δ` (§1) | Dimension error | $\Delta^1 \times \Delta^2$ is a 3D prism (6 vertices), not a 2-simplex | — (simplicial topology) |
| F04 | Massive = fermion, massless = photon, `Mass ∝ Area(Δ)` (§1) | Physics / spin-statistics error | Massive bosons $W^\pm, Z^0, H^0$; confined massless gluons; $e$ vs $t$ mass ratio | `mass_requires_lock_obstruction_invariant` (`SymbolGame.lean:5007`); `import_requires_explicit_mapping` (`SymbolGame.lean:4888`) |
| F05 | Higgs / SM / SUSY strings are valid Symbol Game prompts (§1) | Dialect violation & no authority | Unicode, spaces, `=`, `\|\|`, `->` rejected by G38 parser | `glyph_universe_count` (`SymbolGame.lean:53`); `no_packet_authority` (`SymbolGame.lean:2986`) |
| F06 | LP Prompts 1 & 2 refute "can't write a solver" (§2) | Category error | Hard-coded `(2,2)`, `10`, `(2,1,0)` for one 2-variable LP | — (problem statement comparison) |
| F07 | LP Prompts 1 & 2 establish optimality without feasibility or $\lambda \ge 0$ (§2) | Missing premises | `(4,-1)` hits `10` violating `ub2`/`nn`; `ub4: x <= -1` makes LP infeasible; `2*ub2 - ub1` gives `x <= -6` | `certified_optimality` (`SymbolGame.lean:10415`) |
| F08 | Gemini 1: "$C^0 \to C^1 \to C^2$" & "attention trapped in `proof<`" (§2) | False math / Transformer claim | Causal self-attention reads `ub1, ub2` declared before `proof<`; no $d_1 \circ d_0 = 0$ | `CochainComplex` (`SymbolGame.lean:10173`); `rule3_no_post_hoc_bypass` (`PFP.lean:8461`) |
| F09 | Gemini 1: invalid `derive` fails to close; "local green = global green" (§2) | False soundness claim | Balanced `derive<3x+2y<=999>`; `RouteFixture`; `BQNF`; `towerEval` | `current_report_not_stable` (`SymbolGame.lean:493`); `unextended_scalar_mean_insufficient` (`SymbolGame.lean:11480`) |
| F10 | Gemini 1: "Forced Adjunction", `87.5%`, "near zero wrong code" (§2) | Unsubstantiated figure / hype | No receipt for `87.5%`; `pilot_008` empty text got lexical `passed = true` | `general_efficacy_not_established` (`SymbolGame.lean:8631`); `candidate_verification_independent_of_lexical_pass` (`SymbolGame.lean:8928`) |
| F11 | Integral example omits $F'(x) = f(x)$ and uses `x:R` (§3) | Missing premise & substrate mismatch | `F(x) = x^2` yields `hit<100>` ($\neq 50$) while satisfying `F(10)-F(0) = 100` | `layer0RingConstraint` (`SymbolGame.lean:8686`) |
| F12 | `1/(x-5)` at $x=5$ called "essential singularity"; `phi_1<infinity>` (§3) | Wrong singularity class & domain | Simple pole ($a_{-1}=1, a_{-k}=0$ for $k\ge 2$); $e^{1/(x-5)}$ and $1/(x-5)^2$ have no finite CPV; asymmetric cutoff yields $-\ln c$ | `Margarita.classify` (`SymbolGame.lean:10430`); `PFP.S8.CochainValue` (`PFP.lean:820`) |
| F13 | Gemini 2: trace tape establishes descent; dead external local link (§3) | Unverified claim / broken link | Trace strings are unverified data; Route 1 refusal does not license Route 2 terms change | `genesis_receipt_claim_hygiene_no_math_verification` (`PFP.lean:517`); `next_test_blocks_without_certificate` (`PFP.lean:6794`) |
| F14 | Stored `14.30×` ratio cited without benchmark/lexical fences (§4) | Omitted scope fence | `pilot_008` empty seed arm got lexical `passed = true`; omits output tokens | `lexical_pass_not_semantic_verification` (`SymbolGame.lean:8657`); `token_total_includes_output` (`PFP.lean:2211`) |
| F15 | Workflow diagram omits `VERIFY -> REPAIR/RECORD`; `OpenObstruction -> Refusal` (§4) | Spec drift / conflation | `PFP.S57` routes `P2_VERIFY` to `{P4, P3, P5}`; `PFP.S8` keeps all 4 statuses disjoint | `verify_successors` (`PFP.lean:5023`); `terminal_status_disjoint` (`PFP.lean:1014`) |
| F16 | Rewriting wire treated as G38; confluence treated as semantic fidelity (§4) | Dialect / soundness gap | `parse "a" = none`; `inscription` rejects `<<`; partial-step refusal separates futures | `wire_dialects_remain_explicit` (`SymbolGame.lean:113`); `flat` (`Rewriting.lean:64`); `refusal_separates` (`Rewriting.lean:734`) |
| F17 | Minimal extension stated without consistency, repertoire, or cost terms (§5) | Incomplete theorem conditions | `d=(5,2)` inconsistent despite trivial kernel; coordinate-only repertoire requires 2 vs $k_{\min}=1$ | `target_not_in_V` (`SymbolGame.lean:775`); `old_exhaustion_does_not_imply_arbitrary_license` (`SymbolGame.lean:13070`) |
| F18 | "$O(1)$ prompt compiler" re-asserting four previously refuted claims (§5) | Internal contradiction & false bounds | Parsing $\Omega(n)$; $n_\Pi \neq 0$ with lawful forgetting; $n_\Pi = 0$ with ambiguity; $k_{\min}=2$ needs $>1$ constraint; single-step costs more than 2-step | `has_collision_iff` (`SymbolGame.lean:283`); `missing_image_without_projection_obstruction` (`SymbolGame.lean:12246`); `shorter_route_costs_more` (`SymbolGame.lean:551`) |

---

## 7. Claim Hygiene & Lean Source Crosswalk

### 7.1 Four-Item Claim Hygiene Summary

1. **What this document supports:** Concrete counterexamples, mathematical corrections, dialect/syntax fixes, and source-checked reconciliations between the original exploratory codex notes and the three cited Lean 4 files (`SymbolGame.lean`, `Rewriting.lean`, and the `sorry`-free subset of `PFP.lean`).
2. **What this document does not support:** Physical claims about the Higgs field, Standard Model, or Supersymmetry; general empirical claims about LLM accuracy, latency, token savings, or refusal elimination; completeness of the open `sorry` theorems or `PFP.S41.ModeEntered` in `PFP.lean`; or verification of external GitHub/YAML files outside the three cited Lean modules.
3. **Narrowest defensible claim:** Within the audited scope of `SymbolGame.lean`, `Rewriting.lean`, and the `sorry`-free declarations of `PFP.lean`, the original codex contains 18 documented false claims, missing premises, dialect mismatches, or internal contradictions (F01–F18), each repaired or fenced above with explicit terms and counterexamples.
4. **Next test needed:** Run standalone Lean compilation on any future edits to the cited modules, close or remove the open `sorry` obligations cited in §4.3–4.4 if full formal proofs on `PFP.S8`/`PFP.S57` are needed, and run a fresh host-checked benchmark (separating lexical format from semantic correctness and counting input + output tokens) before making empirical prompting claims.

### 7.2 Lean Source Crosswalk

| Source File | Proof Status (Inspected) | Representative Declarations Cited Here |
| --- | --- | --- |
| [`SymbolGame.lean`](../../../../atlas/ANA-004-SYMBOLGAME/lean/SymbolGame.lean) | 0 `sorry`, 0 custom `axiom` | `glyph_universe_count`, `wire_dialects_remain_explicit`, `Obstructs`, `FiberConstant`, `unique_realized_decoder_iff`, `obstruction_excludes_decoder`, `has_collision_iff`, `Terms`, `LinearFixture`, `ProjectionFixture`, `ReplayResult`, `current_report_not_stable`, `shorter_route_costs_more`, `all_boolean_demands_iff_injective`, `target_not_in_V`, `Cost.Ledger`, `no_packet_authority`, `RoleAssignmentsVerified`, `opSemantics`, `import_requires_explicit_mapping`, `cycle_is_not_face`, `face_requires_declared_two_cell`, `mass_requires_lock_obstruction_invariant`, `PrimitiveRealizationObligation`, `speculativeIdeasAreNotTheorems`, `ForbiddenWord`, `compression_ratio_gt_14`, `stored_summary_does_not_authenticate_provider`, `general_efficacy_not_established`, `lexical_pass_not_semantic_verification`, `layer0RingConstraint`, `candidate_verification_independent_of_lexical_pass`, `CochainComplex`, `certified_optimality`, `unverified_iff`, `unextended_scalar_mean_insufficient`, `missing_image_without_projection_obstruction`, `projection_obstruction_without_missing_image`, `liftTable_still_misses_new_diag`, `towerEval_union_still_misses_global_diagonal`, `old_exhaustion_does_not_imply_arbitrary_license`, `word_controls` |
| [`Rewriting.lean`](../../../../atlas/ANA-004-SYMBOLGAME/lean/Rewriting.lean) | 0 `sorry`, 0 custom `axiom` (`Classical.choice` on `diagonal_refused_under_irreflexive` and `suffixes_sound`) | `flat`, `quiescent`, `forcedLift`, `lossless`, `noCollision`, `newman`, `cancel`, `outside`, `missingRefuses`, `pass`, `refusal_separates`, `path_preserves_future`, `nonDescent_iff`, `supply_preserves_state`, `unadmitted_form_refused`, `diagonal_refused_under_irreflexive`, `sealGenesis_blocks_unsatisfied` |
| [`Protocol.lean`](../../../../atlas/ANA-004-SYMBOLGAME/lean/Protocol.lean) (formerly `PFP.lean`) | Mixed: cited items below are `sorry`-free; open `sorry` obligations exist elsewhere (incl. `PFP.S8.{exact_requires, stabilized_requires, open_requires, refused_on_typed_refusal, seal_only_after_checks}`, `PFP.S57.{entry_reaches_terminal, certificate_excludes_verdict, repair_carries_only_failed_gates}`, `PFP.S28.permit_reentry_iff_exact_repair_and_dual_witness`); 1 declared axiom `PFP.S41.ModeEntered` | `d1_cycle_z_zero`, `d1_d2_zero`, `genesis_receipt_claim_hygiene_no_math_verification`, `infinite_regress_gets_carrier_regress`, `pathological_state_arrests`, `terminal_status_disjoint`, `digest_does_not_establish_authenticity`, `token_total_includes_output`, `fix_pfp01_mut_01_off_by_one`, `fix_pfp01_mut_03_false_certainty`, `admission_precedes_measurement_phi1`, `empirical_baseline_ratio_of_input_token_totals`, `empirical_baseline_general_efficacy_not_established`, `verify_successors`, `repair_successor_unique`, `challenge_successors`, `no_repair_without_budget`, `acceptance_is_host_supplied`, `next_test_blocks_without_certificate`, `allModes_length`, `rule3_no_post_hoc_bypass` |
