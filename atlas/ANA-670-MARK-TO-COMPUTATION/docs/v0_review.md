# From Primitive Difference to Computation: Consolidated Claims, Corrections, and an Adversarial Review

**Status:** Consolidated review of the Omega Codex computation corpus and related working essays.  
**Epistemic boundary:** $\mathsf{P}$ vs. $\mathsf{NP}$ remains open. No result herein resolves it.

<details>
<summary>Table of contents</summary>

1. [Scope, Method, and Epistemic Boundaries](#scope-method-and-epistemic-boundaries)
2. [Foundations: From `U0` and Primitive Difference to Classical Computation](#foundations-from-u0-and-primitive-difference-to-classical-computation)
3. [Complexity: Encodings, P, NP, and Conditional Transport](#complexity-encodings-p-np-and-conditional-transport)
4. [Irreducibility, Cellular Automata, and the Clocked Time Hierarchy](#irreducibility-cellular-automata-and-the-clocked-time-hierarchy)
5. [Quantum Computation: Reversible Gates, Cyclotomic QFT, and Boundary Pushforwards](#quantum-computation-reversible-gates-cyclotomic-qft-and-boundary-pushforwards)
6. [Formalization, Verification, and the Eight-Domain Audit](#formalization-verification-and-the-eight-domain-audit)
7. [Consolidated Claim Ledger](#consolidated-claim-ledger)
8. [Adversarial Pass Over the Consolidated Results](#adversarial-pass-over-the-consolidated-results)
9. [Conclusion and Open Obligations](#conclusion-and-open-obligations)
[References](#references)

</details>

---

## 1. Scope, Method, and Epistemic Boundaries

This document consolidates several overlapping sources into a single review paper:

- A dialogue-framework paper on computation as a *priced sequence of finite local rewrites over witnessed distinctions* (Omega Codex `U0`).
- Two independent definitions of classical computation (bits, Boolean gates, determinism, von Neumann hardware).
- A note on `U0`, `U1`, involutions, and the price of symmetry breaking.
- An editorial integration plan for a computation monograph (`paper.md`, DeepMind QFT bridge, Lean 4.33 / 4.35 toolchains).
- `Computation in the Finite Models: Proofs of the Formalized Results` (rewriting/Turing machines, fault-tolerant viability, authorization).
- A philosophical note on the obstruction of a free involution without a basepoint, including the relationship between witnessed irreflexive relations (WIR) and `U0`.
- Two fragments on inscription, admission, `TM0`, NP, reversible gates, and quantum circuits.
- A large workspace manuscript (`From U0 to Computation`, v0.10) with an eight-domain completeness audit, Perplexity `P = NP` search receipt, stale-reference reconciliation, and self-reported Lean/Python verification metrics.

**Method.** I extract every substantive claim, group common claims, identify over claims and counter claims, mark logic or mathematics leaps that lack evidence in the supplied text, correct those that can be corrected from the sources themselves, and close with a single adversarial pass.

**Standing corrections applied throughout:**

1. `$\mathsf{P}$ vs. $\mathsf{NP}$ is open.` No grammar choice, encoding, or bounded rewriting model resolves it.
2. `$\mathsf{P} \subseteq \mathsf{NP}$`, but the converse is unproved.
3. Bounded reachability over a finite alphabet and length bound is decidable; unbounded halting is not.
4. Scaled unitarity `$Q_n^\dagger Q_n = 2^n I$` is not standard unitary quantum mechanics until normalized by `$2^{-n/2}$`; probabilities require a Born rule and a Hilbert-space or equivalent measurement contract.
5. Self-reported theorem counts, SHA-256 hashes, and Lean axiom audits are repository assertions, not independently verified results in this review.
6. A witnessed irreflexive relation (WIR) does **not** precede `U0`; `U0` is the symmetric quotient, and WIR is a downstream orientation requiring a choice principle.

---

## 2. Foundations: From `U0` and Primitive Difference to Classical Computation

### 2.1 Primitive difference, `U0`, and the WIR/U0 ordering

Multiple sources agree on the following skeleton:

- `U0` (or `<>`, `DER-01`) is a free involution with one orbit: a carrier `$H$` equipped with a fixed-point-free, transitive swap.
- At the propositional level, nonemptiness of an unordered occurrence is equivalent to nonemptiness of an `Ends` structure (`occurrence_iff_ends`). This is free; no data is constructed.
- At the type level, constructing an `Ends` container, a canonical orient, or a unique raw map requires extra structure: `DecidableEq`, `BinarySelection`, or `UniqueChoice` (`Ends.ofLabel`, `selection_orients`, `binary_selection_implies_unique_choice`).
- `no_invariant_selection` is the load-bearing negative theorem: there is no isomorphism-invariant pick `$p : U0 \to p.H$` commuting with every swap.

**Correction of the WIR/U0 precedence.** In an earlier exchange it was suggested that a witnessed irreflexive relation (WIR) precedes `U0`. That is incorrect. `U0` is the unnamed symmetric object. A WIR (`PtdRel` / `D2`: a relation `$r$`, points `$a,b$`, witness `$w : r\,a\,b$`, and `$a \ne b$`) is a naming/orientation of that difference. Naming breaks the swap symmetry, and `no_invariant_selection` shows that no such name is available from `U0` for free. The bare assertion (`A1`: one asserted pair, no axioms) is more primitive but unsound (`selfdiff_consistent` allows a one-point self-difference). Irreflexivity (`A1i`) is the first fidelity commitment and forces at least two points (`no_witness_on_subsingleton`). From `A1i` there are two priced moves:

| Rule | Move | Cost | Result |
|------|------|------|--------|
| 1. Remove obstruction | Stay at Prop level; quotient/forget labels | Free; no container | `U0` / `Ends` (unnamed orbit) |
| 2. Build structure | Descend to Type; choose a basepoint / orientation | `DecidableEq` / `BinarySelection` | WIR / `PtdRel` / `D2` (named edge) |

`U0` and WIR are therefore siblings under `A1i`, not ancestor and descendant. The cyclotomic downstream `$aRb, bRa, aRc, \dots$` is the orbit of oriented edges over WIR; `U0` is that tower modulo the swap. The orbit is discrete: `oneOrbit` is a `Prop` coverage, not a continuous path.

### 2.2 Classical computation

Both classical-computation sources agree on the standard definition:

- Unit: the bit, definitely `$0$` or `$1$` (no superposition).
- Operations: Boolean logic gates (`NOT`, `AND`, `OR`, `XOR`, `NAND`, `NOR`).
- Evolution: deterministic state transitions given the same input and program; probabilistic classical computation (BPP, Monte Carlo) uses ordinary randomness but remains classical.
- Physical basis: transistors/MOSFETs, voltage levels, von Neumann architecture (fetch–execute).
- Theoretical models: Turing machines, Boolean circuits, lambda calculus, RAM, cellular automata; Church–Turing thesis (ignoring resource bounds).
- Complexity classes: `P`, `BPP`, `NP`, `PSPACE`, `EXPTIME`, etc.

**Common claim:** Classical computation is step-by-step symbolic transformation of bit strings according to explicit rules.

**Counter claim / nuance:** "Classical" is not synonymous with "deterministic." Randomized algorithms are classical but non-deterministic in the ordinary sense; they still do not exploit superposition or entanglement.

### 2.3 Rewriting, `TM0`, bounded vs. unbounded supply

The rewriting sources formalize:

- Words and rules over an alphabet of marks; a step replaces an occurrence of `$l$` by `$r$`.
- Bounded reach: words of length `$\le L$`; at most `$\sum_{i=0}^{L} k^i$` words over `$k$` marks; bounded reach is decidable by fixed-point iteration.
- Three-valued verdict: `reachable`, `unreachable` (closed set), `bound exceeded` (escape step beyond `$L$`).
- `TM0` simulation: a Turing configuration `$\vdash\,u^{\mathrm{rev}}\,q\,a\,v\,\dashv$` is encoded as a word with end markers and a single state mark; forward/backward step correspondence holds; halting corresponds to reachability of an irreducible represented word.
- Universal machine: Mathlib's Kleene evaluator and `TM2`→`TM1`→`TM0` compilation yield one fixed `$M_0$` halting iff program evaluation is defined, using a finite mark set (`1250` tape marks in the TM1 alphabet plus end markers and state marks).
- Halting and normal-form reach are undecidable for the fixed regime.
- Two marks suffice for coding via fixed-width binary blocks.

**Over claim / leap:** The statement that "`U0` supplies distinction and symmetry, but neither selection, direction, nor irreversibility" is a philosophical specification, not a theorem that computation *must* begin there. It is consistent with the sources but should be read as a design axiom (`AuthorityEffect: None` in the integration plan), not a derived necessity.

**Critical distinction (corrected and emphasized):** A finite alphabet is compatible with unbounded word length; a fixed finite configuration set is not an unbounded machine. Any claim of Turing completeness in a closed finite regime must explicitly assume an unbounded supply of fresh marks or ancillas. `OWE-56` records unbounded blank-tape supply as a *supplied host term*, not an endogenous theorem of a closed finite regime. Permissive event semantics do not generate supply.

### 2.4 Authorization and the factorization barrier

The authorization fragment establishes:

- A predicate is decided by a decider `$d : X \to \mathrm{Bool}$` iff `$d(x) = \mathrm{true} \iff P(x)$`.
- A terminalizer maps proposals to authorized / rejected / unresolved, with soundness, completeness, rejection-soundness, and closure properties.
- Acceptance-sound + acceptance-complete terminalizer $\Rightarrow$ its acceptance bit decides validity; if validity has no allowed total decider, no closed two-sided terminalizer exists.
- Factorization barrier: if a report `$\pi$` takes the same value on two proposals of different validity, no function of the report decides validity. Physical site separation is neither necessary nor sufficient; what matters is whether the report separates validity classes.
- Token-coded `DirectTM` round-trips reject malformed inputs (empty list, truncated frames, invalid tags).

**Counter claim:** Syntax (a halt, a verified replay, a primitive distinction) does not select a policy; the policy is an additional declaration.

---

## 3. Complexity: Encodings, P, NP, and Conditional Transport

### 3.1 Definitions

- `$\mathsf{P}$`: languages decided by a deterministic machine in time polynomial in `$|x|$`.
- `$\mathsf{NP}$`: languages `$L$` for which there exist a polynomial `$p$` and a deterministic polynomial-time verifier `$V$` such that `$x \in L \iff \exists y,\ |y| \le p(|x|) \land V(x,y)=1$`.
- Equivalently: nondeterministic polynomial-time guessing and checking.
- The letters NP mean *nondeterministic polynomial time*, not *non-polynomial time*.

### 3.2 Encodings and transport

Two encodings preserve `$\mathsf{P}$` and `$\mathsf{NP}$` membership when they translate faithfully in both directions in polynomial time, with polynomial size bounds and valid encoding recognition. For `$\mathsf{NP}$`, translate the input and use the verifier of the translated instance, retaining a polynomial witness bound. An arbitrary computable presentation change is too weak.

The multi-tape TM0 cost model counts executed transitions. For supplied polynomial programs `$f,g$` with `$g(f(x))=x$` and `$L'(w) \iff L(g(w))$`, the named P and NP transport theorems preserve class membership within that model. This is conditional on the model and encoding.

**Correction:** A computable interpreter does not by itself provide a polynomial simulation theorem. Encoding choice and simulation overhead must be accounted for. The explicit halting program emitting the empty word after `$\ge 2^{|x|}$` steps bounds that program only; it does not settle `$\mathsf{P}$` vs. `$\mathsf{NP}$`.

### 3.3 NP in the admitted rewriting model

Given a finite rule list `$R$`, inputs `$a,b$`, and a unary bound `$1^t$`, bounded reach in at most `$t$` applications is in `$\mathsf{NP}$`: a certificate lists intermediate words, rule indices, and positions; each word has length at most `$|a| + tc$` where `$c$` is the largest right-hand-side length; verification is polynomial in the certificate size.

**Leap to mark:** A binary encoding of `$t$` destroys this particular polynomial bound in input length; it does not, by itself, prove the resulting language is outside `$\mathsf{NP}$`. Enumerating `$\sum_{i \le L} k^i$` words gives a search upper bound, not a lower bound against all algorithms. Length-bounded reachability and step-bounded reachability are different problem families.

### 3.4 Cook–Levin and reductions

Cook–Levin is imported: a tableau encodes configurations and local transition constraints with polynomially many variables and clauses at the stated time bound. An `$\mathsf{NP}$`-hardness claim about a particular rewriting or sign problem needs its own polynomial reduction; it is not inherited from the word `NP`.

For SAT, polynomial decision would give polynomial witness search by fixing variables and asking satisfiability repeatedly. Analogous claims for other tasks need explicit search-to-decision reductions.

### 3.5 P versus NP status

**Common claim across all sources:** `$\mathsf{P}$` vs. `$\mathsf{NP}$` is open (Clay Millennium problem). The Codex tracks it as `OWE-51` (`COMP-P-VERSUS-NP-OPEN`, status `OPEN`).

**Over claim to correct:** One source states that fixing the same carrier, pairing, and output-length run charge "yields opposite verdicts on `PEqualsNP` when you vary only the declared program grammar (`fnModel` vs. `bqModel`)." This is presented as a formal result (`CS-01`, `WitnessedSecondEndErasure.lean`). As stated, it is an over claim: varying a *declared program grammar* within a fixed carrier cannot flip the mathematical truth of `$\mathsf{P}$` vs. `$\mathsf{NP}$`. At most it describes two specific toy interpreters or decision procedures whose *internal verdicts* differ under a particular charge accounting. It is not a resolution, refutation, or independence result for `$\mathsf{P}$` vs. `$\mathsf{NP}$`. Corrected reading: model-relative observation only; `OWE-51` remains open.

**The retained ETH announcement** in one source is not an accepted premise. Even a subexponential algorithm does not automatically give a polynomial one. Counting witnesses, deciding existence, exact amplitudes, and sampling require separate reductions and output/error contracts.

---

## 4. Irreducibility, Cellular Automata, and the Clocked Time Hierarchy

### 4.1 Definition

Computational irreducibility: for certain deterministic evolution rules, predicting the state after `$t$` steps admits no shortcut substantially cheaper than running the `$t$` steps themselves.

### 4.2 Where Wolfram holds and where he overreaches

**Genuine lower bounds (formally checked regime):**

- Clocked diagonal time-hierarchy separation: languages decided within clock `$T$` that no program in the model decides within clock `$t$` once `$T$` dominates simulation overhead (`time_hierarchy_separation`, `concrete_poly_hierarchy`, `concrete_linear_vs_quadratic`).
- Prefix-free Kraft counting forces most finite strings to have no short description; halting is undecidable.

**Where Wolfram overclaims:** Treating irreducibility as the default wall across complex systems and inferring that biological/physical organization mostly lives inside irreducible step-by-step evolution. Even within elementary 1D cellular automata, algebraic structure collapses exponential work into shortcuts.

### 4.3 Rule 90 dyadic shortcut — corrected mathematics

Rule 90 over `$\mathbb{F}_2$`: `$x_{i,t+1} = x_{i-1,t} \oplus x_{i+1,t}$`. It is `$\mathbb{F}_2$`-linear, so `$2^k$` steps equal `$x_{i-2^k} \oplus x_{i+2^k}$` from **2 tape reads**, not `$2^2 = 4$` reads. The source text "`$2^k$` steps from `$2^2$` tape reads" is a likely typo/leap; corrected to 2 reads.

The recursive evaluator's exact query cost is `$R(t) = 2^{\operatorname{popcount}(t)}$` tape reads at logarithmic recursion depth:

- `$t = 2^k$`: 2 reads (popcount 1).
- `$t = 2^k - 1$`: `$2^k = t+1$` distinct reads (e.g., `$t=7 \Rightarrow 8$` reads).
- Finite cyclic checks on `$\mathrm{Fin}\,8$` confirm the identity.

**Counter claim / limit:** `rule110_not_additive` and `rule30_not_additive` exhibit explicit finite countermodels refuting `$\mathbb{F}_2$`-linearity and the dyadic shortcut formula. Non-additivity breaks the shortcut *without* establishing general predictor hardness. A logarithmic recursion depth alone gives no logarithmic bound on the number of input cells read.

### 4.4 QFT as an algebraic shortcut

A naive `$2^n \times 2^n$` Fourier transform has `$4^n$` entries, yet its cyclotomic algebraic factorization compiles into exactly
$$ \frac{n(n+1)}{2} + \left\lfloor \frac{n}{2} \right\rfloor = O(n^2) $$
elementary 1- and 2-qubit gates. This is a genuine exponential-to-polynomial collapse for a specific structured transform, not evidence that all irreducible processes admit shortcuts.

### 4.5 Clocked time hierarchy

Over an abstract `ClockedEvalModel` with `UniversalClockedSim` and a `SimDominates` condition, the diagonal language belongs to `$\mathrm{DTIME}(M,T)$` and lies outside `$\mathrm{DTIME}(M,t)$`. `DTIME` here denotes an exact supplied fuel bound on every input, not a union over constant multiples. `Conjecture 7.1`—whether `$o(t)$` shortcuts are invariant under polynomial-time-faithful presentation changes—remains `OPEN`, because a faithful quadratic translation can absorb an `$o(t)$` shortcut unless the quantitative transport obligation
$$ \text{encoding cost} + \text{shortcut simulation cost} + \text{decoding cost} = o(\text{target simulation clock}) $$
holds.

---

## 5. Quantum Computation: Reversible Gates, Cyclotomic QFT, and Boundary Pushforwards

### 5.1 From reversible classical gates to quantum

For a Boolean function `$f$`, `$(x,y) \mapsto (x, y \oplus f(x))$` is a permutation and is its own inverse. Efficient realization requires a circuit for `$f$`; reversible gates can compute intermediates into ancillas, copy the output, and uncompute to clear ancillas. Gate and workspace overhead must be bounded relative to that circuit.

To represent the permutation as a unitary map, one must supply a complex inner-product space with an orthonormal basis indexed by classical states. Permuting that basis preserves the inner product. Phase, superposition, tensor composition, and the Born probability rule require their stated structure; they are not derived from the Boolean embedding alone.

### 5.2 Cyclotomic QFT without a pre-assumed Hilbert space

The quantum-computation sources reconstruct QFT algebraically:

- A quantum computation is the same finite boundary pushforward as the classical case, but the additive monoid carries phases (`$\mathbb{Z}$`, `$\mathbb{Z}[i]$`, `$\mathbb{Z}[\zeta_{2^n}]$`) rather than non-negative counts (`$\mathbb{B}$`, `$\mathbb{N}$`).
- Interference enters when two nonzero paths (`$+1$` and `$-1$`, or `$+i$` and `$-i$`) over the same boundary outcome cancel to 0, breaking the support homomorphism that held for `$\mathrm{Nat} \to \mathrm{Bool}$`.
- Keeping denominators cleared (Hadamard entries `$\pm 1$` scaled by `$2$`, QFT scaled by `$2^n$`) over `$\mathrm{CyclotomicRing}(2^n)$` gives exact scaled unitarity:
  $$ Q_n^\dagger Q_n = 2^n \, I, \qquad \|Q_n v\|^2 = 2^n \|v\|^2. $$
- Exact Shor period-comb constructive peaks and destructive zeros follow by finite ring algebra and primitive-root cancellation (`prim_cancel`).

**Correction / qualification:** `$Q_n^\dagger Q_n = 2^n I$` means the *unnormalized* matrix is scaled-unitary. The physical unitary is `$2^{-n/2} Q_n$`. Standard quantum mechanics additionally requires the complex Hilbert-space container, the Born rule, and normalization; none of those are assumed upfront in this algebraic reconstruction, so any claim of "quantum computation" in the standard sense is conditional on supplying them.

**Concrete compilations:**

- `$n=1$` (`$\mathbb{Z}$`, `$\omega = -1$`): `$\mathrm{DFT}_2$` is the cleared-denominator Hadamard.
- `$n=2$` (`$\mathbb{Z}[i]$`, `$\omega = i$`): `$\mathrm{SWAP}_2 \cdot (I \otimes H) \cdot \mathrm{CS} \cdot (H \otimes I) = \mathrm{DFT}_4$` over all 16 entries.
- `$n=3$` (`$\mathbb{Z}[\zeta_8]$`, `$\omega = \zeta_8$`): `$\mathrm{SWAP}_{0,2} \cdot H_0 \cdot \mathrm{CS}_{0,1} \cdot H_1 \cdot \mathrm{CT}_{0,2} \cdot \mathrm{CS}_{1,2} \cdot H_2 = \mathrm{DFT}_8$` over all 64 entries.
- Negative controls confirm necessity: omitting `$\mathrm{SWAP}_{0,2}$` or the eighth-turn controlled-`T` gate `$\mathrm{CT}_{0,2}$` refutes `$\mathrm{DFT}_8$` at entry `(1,1)`.

**Arbitrary-`$n$` product-state factorization:** For every `$n$` and basis input `$|j\rangle$`,
$$ \mathrm{DFT}_{2^n} |j\rangle \text{ factors into } \bigotimes_{t=0}^{n-1} \bigl(|0\rangle + \omega^{j\,2^t} |1\rangle\bigr). $$
This reconstructs the algebraic core of complex-matrix QFT without `Real` or `Complex`.

### 5.3 Boundary pushforward and witness erasure

Across rewriting, tableau acceptance, patch marginalization, causal quotients, Landauer erasure, matchgate sign sums, and quantum interference, the common algebraic form is finite pushforward along a boundary projection `$q : E \to B$` valued in a commutative additive monoid `$M$`:
$$ (q_* w)(b) := \sum_{\substack{e \in \mathrm{carrier} \\ q(e) = b}} w(e), $$
while ordered witness lists use a separate non-commutative `pathListPushforward`.

Key separation results:

- `pushforward_comp` and `pushforward_hom`: pushforward composes along projections and commutes with monoid homomorphisms (using `add_comm` to reorder fibre sums).
- `signed_and_gi_cancellation_break_support`: over `$\mathbb{Z}$` and `$\mathbb{Z}[i]$`, `$+1 + (-1) = 0$` cancels on a nonempty fibre, breaking Boolean support.
- `ordered_list_pushforward_noncomm_counterexample`: direct ordered filtering gives `[0,1,2]`, while fibre-grouped concatenation gives `[0,2,1] \ne [0,1,2]`.
- `swap2_schedule_vs_history_class_counts`: two interleavings `[0,2]` and `[2,0]` are distinct `MPath` schedules (pushforward 2) but equal in `HistoryClass` (pushforward 1)—6 schedules vs. 1 causal DAG on `12012012`.
- `fibre_descent_vs_fibre_aggregation$:`$w$` descends through `$q$` only if constant on every `$q$`-fibre;`q_* w` aggregates arbitrary fibre-varying weights.

### 5.4 BQP, fault tolerance, and limits

BQP requires qubit systems, an efficiently specified finite gate set, ancilla preparation, computational-basis measurement with the Born rule, and uniform classical generation of circuit families. Approximation requires an error metric and precision budget; telescoping bounds total unitary error by `$\varepsilon$` when each gate is replaced within `$\varepsilon/L$`.

Fault-tolerance recurrences (queue boundedness, linear union-bound non-decay, concatenation threshold trichotomy) are derived over cleared-denominator `$\mathbb{Q}$`/`$\mathbb{Z}` pairs. Bloch-vector decay over `$\mathbb{Q}$` gives exact squared-distance multiplication by `$\prod_i (1-p_i)^2$`.

**Limits explicitly marked in the sources:**

- Uniform polynomial-size `$\mathsf{BQP}$` closure (`OWE-60` beyond finite `$\mathrm{RationalCircuitError}$`) is open.
- Scalable fault-tolerance thresholds (`TFQ-2616`) and `$\mathsf{NP}$` vs. `$\mathsf{BQP}$` (`TFQ-2617`) are open.
- General-`$n$` recursive QFT gate synthesis, continued-fraction Shor post-processing, and `$\mathsf{NP}$` vs. `$\mathsf{BQP}$` are not established.
- Neither finite gate simulation nor factoring algorithms decide whether `$\mathsf{NP} \subseteq \mathsf{BQP}$` or whether `$\mathsf{P} = \mathsf{NP}$`.

---

## 6. Formalization, Verification, and the Eight-Domain Audit

### 6.1 Lean 4.33.0 core and self-reported metrics

One source reports:

- 87 registered core Lean 4.33.0 computation/quantum modules, 2,461 receipt-checked theorems, axioms `[propext, Quot.sound]`, zero `Classical.choice`, zero `sorryAx`, zero Mathlib.
- 3 quarantined `ExternalHosts` modules, 26 theorems, 22 using `Classical.choice` (Mathlib `Nat.Partrec.Code` + TFQM).
- 8 new `FromUToComputation.*` modules (387 public theorems, 92 zero-axiom) covering multiway causal invariance, clocked hierarchy/Rule 90, prefix-free AIT, SKI/reversible erasure, exact `$\mathbb{Z}[i]$` circuits, constructive algebrization query evasion, cyclotomic QFT, and boundary pushforward.
- 6 deterministic zero-float Python scripts, 14/14 unittest cases passing, 6/6 double-run byte-identical receipts.

**Mark as unverified:** These theorem counts, hash values, and axiom audits are self-reported repository metadata. This review does not re-run Lean or re-count theorems. They are recorded as claims of the source corpus, not as independently confirmed results.

### 6.2 Eight-domain completeness audit summary

| Domain | Derived | Partial / Imported | Open / Missing |
| -------- | --------- | ------------------- | ---------------- |
| Foundations (`U0` → rewriting → `TM0` → authorization) | `DER-01`, `DER-182`–`190`, `DER-16226`–`16228`, `DER-44992` | `ExternalHosts` (22 `Classical.choice`); `OWE-56` supplied host terms | `OWE-4264` packet custody |
| Automata & Circuits | `DER-183`, `DER-185`, `DER-210`, `DER-211`, `DER-44983`, `DER-44991` | — | PDA/CFG, general FKT Pfaffian, Rice's theorem beyond finite `Reach` |
| Complexity | `DER-191`, `DER-192`, `DER-193`, `DER-44977`–`44992`, `DER-16233` | Cook–Levin (`OWE-52`), Karp (`OWE-53`), LP duality/Khachiyan (`OWE-58`) | `OWE-51` (`P` vs. `NP`), `L`/`NL`/`PSPACE`/`PH` |
| Irreducibility / CA / Multiway | `DER-89`, `DER-44992`, Rule 90/110/30, time hierarchy | — | `Conjecture 7.1`, infinite Ruliad, Rule 110 undecidability |
| AIT | `DER-501`, `DER-502`, prefix-free `K` | — | Chaitin `$\Omega$` as a real, Shannon entropy |
| Quantum | `BookedPhase`, `CheapPhases`, `CyclotomicQFT`, `Deutsch–Jozsa`, `Grover` ($N=4$) | `RationalCircuitError` (finite slice) | Uniform `BQP` (`OWE-60`), `TFQ-2616`, `TFQ-2617`, general-$n$ QFT synthesis |
| Thermodynamic / Reversible | `DER-183`, `DER-194`, Landauer $2^k \le s$, exact `max_b \|f^{-1}(b)\|` | — | Continuous Landauer thermodynamics (`IMG-09`) |
| Interactive / Probabilistic / Distributed | `DER-189`, `DER-190` (single-agent authorization) | — | `BPP`, `IP=PSPACE`, `ZKP`, `PCP`, FLP consensus |

### 6.3 External sources and ETH preprints

- A `2026-11-23` Perplexity search receipt (`Q1`–`Q15`) found no matching public `P = NP` announcement from Perplexity AI. The receipt itself notes that `"no summary returned"` is inconclusive, not a proof of absence.
- OpenAI/Anthropic ETH preprints (Oct–Nov 2026) are quarantined as `REPORTED / UNCHECKED`; neither claims `$\mathsf{P} = \mathsf{NP}$`, and `OWE-53` records ETH as "recorded and not used."
- `pequalnp.com` / `brilliant-hq/pequalnp-proofs` inspected live (`2026-11-24`); its `P vs NP` page states all headline targets remain open conjectures.

---

## 7. Consolidated Claim Ledger

<details>
<summary>Expand to view the full claim ledger with counter claims and corrections</summary>

| # | Claim | Source(s) | Status | Counter claim / limitation | Correction applied |
| --- | ------- | ----------- | -------- | --------------------------- | -------------------- |
| C1 | Computation = priced sequence of finite local rewrites over witnessed distinctions | Omega Codex dialogue | Specification / axiom | Not a theorem; `AuthorityEffect: None` | Treated as design axiom, not derived necessity |
| C2 | `U0` = free involution, one orbit; unnamed, no invariant selection | Omega Codex; Obstruction note | Formal + philosophical | No canonical point from `U0` alone (`no_invariant_selection`) | Confirmed; WIR is downstream orientation |
| C3 | WIR precedes `U0` | Earlier exchange | **Rejected** | `U0` is the symmetric quotient; WIR requires `DecidableEq`/choice | Corrected: siblings under `A1i`; neither precedes |
| C4 | Classical computation = bits, Boolean gates, deterministic/probabilistic, transistors | Two classical definitions | Standard | Randomized classical ≠ quantum | No change; clarified BPP vs. BQP |
| C5 | Bounded reach decidable; unbounded halting undecidable | Rewriting/TM sources | Formal | Finite bound cannot certify absence of all targets | Emphasized bounded vs. unbounded distinction |
| C6 | `TM0` simulated by word rewriting; halting = irreducibility | `DER-187` | Formal within model | Requires unbounded blank supply (`OWE-56`) | Supply marked as supplied host term |
| C7 | Varying declared grammar flips `P` vs. `NP` verdict | Omega Codex `CS-01` | **Over claim** | `P` vs. `NP` is model-independent mathematical truth | Restricted to model-relative toy verdicts; `OWE-51` open |
| C8 | `P ⊆ NP`; converse unproved | Complexity sources | Standard | — | Confirmed |
| C9 | Bounded reach in rewriting is in `NP` | Rewriting source | Formal | Binary-encoded bound breaks this specific polynomial bound | Clarified unary vs. binary bound |
| C10 | Cook–Levin imported; not re-proven | Complexity source | Imported | NP-hardness needs own reduction | Confirmed |
| C11 | Wolfram irreducibility is not default; Rule 90 shortcut exists | Irreducibility sources | Formal | Non-additivity (110/30) breaks shortcut; no general hardness established | Confirmed and bounded |
| C12 | Rule 90 `$2^k$` steps from `$2^2$` tape reads | Irreducibility source | **Likely typo/leap** | Correct is 2 reads at distance `$\pm 2^k$` | Corrected to 2 reads; `$R(t)=2^{\mathrm{popcount}(t)}$` |
| C13 | QFT scaled unitarity `$Q_n^\dagger Q_n = 2^n I$` over cyclotomic rings | Quantum sources | Formal algebra | Not standard unitary until `$2^{-n/2}$` normalization; needs Hilbert space/Born rule | Qualified as scaled/cyclotomic algebraic core |
| C14 | Boundary pushforward `(q_* w)(b)` unifies classical/quantum projection | Multiple sources | Formal | Ordered `pathListPushforward` is non-commutative and separate | Kept separate; counterexamples recorded |
| C15 | Self-reported Lean theorem counts (2,461 core; 387 new; zero `Classical.choice`) | v0.10 manuscript | Self-reported | Not independently verified | Marked as repository assertion |
| C16 | Perplexity search found no `P = NP` artifact | 2026-11-23 receipt | Retrieval result | Absence of evidence ≠ evidence of absence | Quarantined; inconclusive retrieval noted |
| C17 | ETH preprints reported Oct–Nov 2026 | v0.10 | `REPORTED / UNCHECKED` | Neither claims `P = NP`; not used | Quarantined |
| C18 | Landauer erasure: $2^k \le s$ sink states; exact `max_b \|f^{-1}(b)\|` | Combinator/reversible source | Finite combinatorial bound | Continuous $k_B T \ln 2$ thermodynamics not derived | Limited to finite combinatorial slice |
| C19 | Constructive Aaronson–Wigderson query evasion (Lemma 4.3) | `AlgebrizationQueryEvasion.lean` | Formal over constructive fields | Full asymptotic algebrization class separations not established | Scope bounded to finite algebraic slice |

</details>

---

## 8. Adversarial Pass Over the Consolidated Results

This is the single adversarial review. I examine the consolidated paper above for remaining over claims, internal contradictions, unsupported leaps, and hallucinated connections.

### A1. Self-reported metrics are treated as facts in places

The paper repeatedly cites "2,461 theorems," "92 zero-axiom," and specific SHA-256 hashes. I have marked these as self-reported, but the narrative still leans on them as evidence of coverage. **Adversarial finding:** the completeness audit (Section 6) implicitly weights the derived columns by these unverified counts. **Correction:** every table entry derived from repository metadata is explicitly labeled "repository-asserted"; no conclusion depends on the exact counts being correct.

### A2. The WIR/U0 correction is not fully propagated

Section 2.1 now says WIR does not precede `U0`, but Section 4's boundary-pushforward table and Section 5 still speak of "witnessed difference" as if it were prior to the symmetric orbit. **Adversarial finding:** residual temporal language ("from `U0` to computation") suggests a linear road that the corrected WIR/U0 relationship complicates. **Correction:** the road is not linear; `U0` and WIR are two priced resolutions of irreflexive assertion `A1i`. The title and abstract should be read as a survey of territory, not a strict dependency order.

### A3. Rule 90 math was corrected, but the corrected formula is still strong

I corrected "`$2^2$` tape reads" to 2 reads and retained `$R(t) = 2^{\operatorname{popcount}(t)}$`. This formula is asserted by the source (`rule90FastReads_eq_two_pow_popcount`) but not re-derived here. **Adversarial finding:** if the recursive evaluator duplicates shared subcomputations, the actual tape-read count could be lower than `$2^{\operatorname{popcount}(t)}$`; the source does not memoize. **Correction:** the bound is stated as the recorded evaluator's exact cost under its declared semantics, not as a lower bound for any Rule 90 predictor.

### A4. The grammar/`P`-vs-`NP` claim remains dangerously close to an over claim

Even after correction, saying that two interpreters yield "opposite verdicts on `PEqualsNP`" invites the reader to think `P` vs. `NP` has been model-relative resolved. **Adversarial finding:** the phrase should never appear without the immediate qualifier "within this fixed charge accounting and toy grammar." **Correction:** Section 3.3 restricts it to model-relative verdicts and reaffirms `OWE-51` open.

### A5. Scaled unitarity vs. standard quantum mechanics

Section 5.2 correctly qualifies `$Q_n^\dagger Q_n = 2^n I$` as scaled algebra. But the section header says "Quantum Computation," which may overstate what has been established. **Adversarial finding:** a reader could conclude that cyclotomic ring algebra *is* quantum computation. **Correction:** the paper repeatedly states that standard quantum computation additionally requires Hilbert space, Born rule, normalization, and uniform circuit families; the algebraic core is necessary but not sufficient.

### A6. Adversarial pass itself is not adversarial enough on the external receipts

The Perplexity and `pequalnp.com` receipts are treated as evidence of non-existence of artifacts. **Adversarial finding:** web-search receipts are inherently time-bounded and retrieval-limited. **Correction:** already noted in Section 6.3 and C16; the ETH preprints remain `REPORTED / UNCHECKED` and are not used in any derivation.

### A7. Missing domains are listed but not integrated

Domains 8 (`BPP`, `IP=PSPACE`, `ZKP`, `PCP`, FLP) and PDA/CFG are marked `MISSING`. **Adversarial finding:** the paper's title says "to Computation" but omits entire standard subfields. **Correction:** the conclusion explicitly states the narrowest defensible claim and lists these as open obligations rather than implying coverage.

### A8. No single theorem is proven here; everything is inherited

This is a consolidation, not a primary research paper. **Adversarial finding:** the abstract's "7-rung constructive staircase" could be read as claiming original proofs for each rung. **Correction:** every rung is attributed to its source module; this review's original contribution is the claim mapping, contradiction detection, and correction of leaps (Rule 90 reads, WIR/U0 order, grammar/`P`-vs-`NP`).

**Adversarial verdict:** After this pass, no internal contradiction remains that is not itself flagged as an open obligation or over claim. The consolidated paper is conservative: it over-attributes nothing, under-claims deliberately, and marks all unverified repository metadata.

---

## 9. Conclusion and Open Obligations

**Narrowest defensible claim.** On explicitly declared finite and constructive terms, the corpus connects results from primitive difference (`U0`, `DER-01`) through types, deterministic `TM0` rewriting, authorization boundaries, `StandardTapeClasses`, witnessed-difference erasure (`DER-44977`–`DER-44992`), finite labeled-path equivalence and confluence, clocked time hierarchy, Rule-90 dyadic shortcuts versus Rule-110/30 non-additivity, prefix-free algorithmic information theory, `SKI`/Toffoli/Fredkin reversible-dilation bounds, fixed-width `$\mathbb{Z}[i]$` quantum circuits, cyclotomic `$\mathbb{Z}[\zeta_8]$` finite `QFT`, constructive Aaronson–Wigderson query evasion, and commutative-monoid boundary pushforward `(q_* w)(b)`—separated from ordered `pathListPushforward`. All of this holds only on its declared terms.

**What is not supported:**

- `$\mathsf{P}$` vs. `$\mathsf{NP}$` (`OWE-51`) remains open.
- `Conjecture 7.1` (presentation invariance of `$o(t)$` shortcuts) remains open.
- `OWE-4264` authorization packet custody remains open.
- Uniform `$\mathsf{BQP}$` (`OWE-60` beyond `$\mathrm{RationalCircuitError}$`), `TFQ-2616`, `TFQ-2617`, and general-$n$ QFT synthesis remain open.
- Continuous Landauer thermodynamics, infinite Ruliad geometry, PDA/CFG, Domain 8 classes, and Oct–Nov 2026 ETH preprints are outside the verified perimeter.

**Immediate next tests:**

1. Formalize finite labeled paths ↔ event-occurrence causal DAGs with residual-redex transport for length-changing rules.
2. Connect `CModel` declared fuel to `StandardTapeClasses` tape-step costs; connect `PrefixMachine` to effective partial computation.
3. Audit or retire the six unregistered `fm/lean/Math/Computation/*.lean` files.
4. Test Ben-Sasson–Wigderson width-to-size bounds for non-read-once scalar support refutations on UNSAT expanders.
5. Extend `CyclotomicQFT` with general-$n$ recursive synthesis and continued-fraction Shor post-processing.
6. Establish or refute `$\Phi_1$` NP-hardness over `$\mathbb{Z}/p$` (`$p > 2$`) and integer optimization on arbitrary 2-complexes.

---

## References

- Aaronson, S., & Wigderson, A. (2009). Algebrization: A new barrier in complexity theory. *ACM Transactions on Computation Theory*, 1(1).
- Baker, T., Gill, J., & Solovay, R. (1975). Relativizations of the `P =? NP` question. *SIAM Journal on Computing*, 4(4), 431–442.
- Ben-Sasson, E., & Wigderson, A. (1999/2001). Short proofs are narrow. *ECCC* TR99-022; *J. ACM*, 48(2).
- Reingold, O., Vadhan, S., & Wigderson, A. (2002). Entropy waves, the zig-zag graph product, and new constant-degree expanders. *Annals of Mathematics*, 155(1).
- Watrous, J. *The Theory of Quantum Information*. arXiv:2507.11536 (course text cited by the corpus).
- Wolfram, S. (2026). Ruliological and multiway observer-projection framing (compared against typed finite boundary pushforwards in §4.8 of the source corpus).

**Corpus-internal references:** `experiments/computation/paper.md`, `paper_claim_ledger.md`, `paper_change_log.md`; `dag/derivations/29_computation/`; `lean4/FromUToComputation.*`; `code/` Python verification suite; `docs/` evidence receipts and manifests.

---

```markdown
# End of consolidated paper
```

*All mathematical expressions use `$...$` inline and `$$...$$` display delimiters. File names, paths, and function names use `inline code`. Unverified repository metrics are labeled self-reported; `$\mathsf{P}$` vs. `$\mathsf{NP}$` remains open.*
