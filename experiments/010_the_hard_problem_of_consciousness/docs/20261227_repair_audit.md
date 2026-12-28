---
title: "ANA000000004 Repair Audit — Cohomological Obstruction & the Hard Problem"
date: 2026-12-27
status: "Repair audit and receipt for the 2026-12-27 update"
base: "omega_codex main 8ea21e31ae (re-pinned at start of this pass)"
---

# ANA000000004 — Forensic Audit, Repairs, and Run Receipt (2026-12-27)

This document records: (i) verification of a supplied forensic critique
against the actual source in this folder, flaw by flaw, with evidence
classes; (ii) the repairs applied; (iii) the verbatim run receipt for
the repaired module `consciousness_code/consciousness_v2.py`; and
(iv) fences — what the repaired claims do **not** establish.

**Inventory note (the critique's file names vs. this folder).** The
critique named six files. Their actual locations in this folder are:

| Critique name | Actual path (relative to the ANA000000004 folder) |
|---|---|
| `consciousness.py` | `SOLUTIONS/consciousness_code/consciousness.py` (42,828 B) |
| `quantum_presheaf.py` | `SOLUTIONS/consciousness_code/quantum_presheaf.py` (33,487 B) |
| `h1_monotonicity_theorem.md` | `SOLUTIONS/consciousness_code/h1_monotonicity_theorem.md` (19,332 B) |
| `consciousness-cohomological-obstruction.md` | `SOLUTIONS/consciousness-cohomological-obstruction.md` (20,180 B; already RETRACTED 2026-02-16) |
| `ANA000000004-SOLUTION` | `ANA000000004-SOLUTION-…md` at folder root (7,824 B) **and** a duplicate at `SOLUTIONS/ANA000000004-SOLUTION-…md` (7,966 B; bodies identical apart from frontmatter/blank lines — the same repairs were applied to both) |
| `ANA000000004-PROBLEM` | `ANA000000004-PROBLEM-…md` at folder root (6,747 B) |

The critique's line citations were written against a different revision
(e.g. it cites `build_recurrent` at lines 117–156 and
`integrated_information` at 378–484; in the current source they are at
149–209 and 687–761). Every claim below was re-verified at the current
lines; where only the citation drifted, that is stated. Remaining folder
files (`proof_engine.py`, `predict_sign_wall.py`, `run_*.py`,
`test_consciousness.py`, `edge-inconsistency-functional.md`,
`global-compatibility-filtration-dags.md`,
`sign_problem_sheaf_formulation.md`, `conservative_tone.md`,
`draft_arxiv_paper.md`) were **not** audited in this pass. (Noted in
passing: `edge-inconsistency-functional.md` already names the functional
honestly, as an edge-inconsistency functional.)

**Environment finding.** Both original Python modules import the
external package `anomalon_kernel`, which is not part of this
repository; neither imports standalone here
(`ModuleNotFoundError: No module named 'anomalon_kernel'`). The original
code therefore could not be executed in this pass; claims about it are
verified by code inspection and by exact arithmetic on its formulas,
and are labelled as such.

---

## 1. Per-flaw verdicts

Evidence classes: **code-inspection** (read at the cited lines),
**recomputed** (executed in this pass), **analytic** (proof/algebra by
hand), **supplied-unverified** (taken from the critique, not checked).

### Flaw 1 — `h1_obstruction()` is $\|\delta^0\rho\|_1$, not $H^1$. **VERIFIED** (code-inspection + analytic)

`quantum_presheaf.py:485–546`: `coboundary_norm()` sums
$\|\mathrm{res}(\rho_b) - \rho_a\|_1$ over covering edges and
`h1_obstruction()` divides by $2|E|$ — literally the normalized
0-coboundary norm. $H^1 = \ker\delta^1/\operatorname{im}\delta^0$ is
never formed; $\operatorname{im}\delta^0 = B^1$ represents $0 \in H^1$.
`h1_monotonicity_theorem.md` Definitions 1–2 make the same
identification in print. In the retracted paper's §6.1, the "3-node
cycle" $a \prec b \prec c \prec a$ violates poset antisymmetry, and its
1-cochain $\omega = \delta^0\rho$ has loop sum
$(\rho_b-\rho_a)+(\rho_c-\rho_b)+(\rho_a-\rho_c) = 0$, i.e.
$[\omega] = 0$; the reported $0.344$ is a $B^1$ artifact.
*Fairness note:* the PROBLEM statement (Layer 3) writes
$H^1 = \ker\delta^1/\operatorname{im}\delta^0$ correctly; the
misidentification lives in the solution, the paper, and the code.

### Flaw 2 — Three gaps in `h1_monotonicity_theorem.md`. **VERIFIED** (code-inspection of the proof text + recomputed witness)

(a) *Lemma 1's fixed witness.* Lemma 1 fixes
$\rho_{e_1} = |0\cdots 0\rangle\langle 0\cdots 0|$ and asserts the
(NAT)-violating cross-term on that state is nonzero. The CNOT
counterexample (env-controlled CNOT, $\Lambda_{a_0} = \mathrm{id}$)
violates (NAT) but acts trivially on $|00\rangle$: recomputed in
`consciousness_v2.py` Test 1 — after applying the channel, the reduced
state still equals $\rho_{e_0}$ (trace distance $< 10^{-12}$), while on
the repaired witness $|01\rangle$ the globally-extended defect is
exactly $0.5 > 0$. Lemma 2's existential witness is never substituted
into Lemma 1. (The paper's separate concrete instance,
$U = e^{-i\pi X\otimes X/4}$, does act nontrivially on $|00\rangle$;
the gap is in Lemma 1's general inference, not in that instance.)
(b) *No global extension.* The proof works on the two-event subposet
and asserts locality; it never constructs a $\Delta_0(\rho) = 0$
0-cochain on all of $N$ extending the witness. Theorem 1R's repair
(subsystem realization + $\Omega = \sigma \otimes \tau_{\mathrm{rest}}$)
is in the paper's new Repair Note.
(c) *Signs.* As rendered, Proposition 3's stated bound carries a minus
sign (false; its own triangle-inequality proof gives plus), the proof
display writes $D^\Lambda = \Lambda_a(D) - \mathcal{E}(\rho_b)$ where
the definition of $\mathcal{E}$ forces $+$, and Theorem 2's
strict-inclusion display writes the classically correlated mixture
with a minus between its two terms. All three corrected in place
(Proposition 3R in the Repair Note).

### Flaw 3 — `build_recurrent()` ≡ `build_feedforward()`. **VERIFIED** (code-inspection + analytic + the paper's own data)

`consciousness.py:149–209`: the "recurrent connections" loop adds
step-$(t{+}1) \to$ step-$(t{+}2)$ edges that the first loop already
added all-to-all; the "skip connections" $t \to t{+}2$ are implied by
transitive closure and are not Hasse covers. After
`_transitive_closure`, the returned poset is identical to
`build_feedforward(n_layers = n_steps, width = width)` (lines 101–146).
Forensic confirmation in the retracted paper's §5.2 table:
Feedforward $c{=}0.5$ and Recurrent $p{=}0.2, c{=}0.5$ both report
$(H^1, \Phi_Q) = (0.065, 0.314)$; Feedforward $c{=}0.9$ and Recurrent
$p{=}0.3, c{=}0.9$ both report $(0.047, 0.314)$. Recurrence was never
tested.

### Flaw 4 — $\Phi_Q$ purity heuristic. **VERIFIED** (code-inspection + exact arithmetic on the source formula; module not executable here)

`consciousness.py`: `_extract_probability_distribution` (line 486),
`_kl_divergence` (505) and `_von_neumann_entropy` (527 — in fact a
Rényi-2/purity proxy despite its name) are defined and exported in
`__all__` (lines 1157–1159) but **never called**. The used quantity is
`qi = max(0, parent_info + child_info) * (1 + max(0, hs_divergence))`
(`_pairwise_quantum_information`, ~line 647), and
$\Phi_Q = \min_{\text{cuts}} / \max_{\text{total}}$ in
`integrated_information` (687–761). Exact arithmetic on that formula:
the uncoupled product example ($\rho_a = |0\rangle\langle 0|$,
$\rho_b = |01\rangle\langle 01|$, restriction $|0\rangle\langle 0|$)
gives parent_info $= 0.5$, child_info $= 0.75$, hs $= 0.5$, so
$qi = 1.25 \times 1.5 = 1.875$; with a single bipartition
$\min = \max$, hence $\Phi_Q = 1.0$ for a state with zero mutual
information. The Bell example gives parent_info $= 0$, child_info
$= 0.75$, hs $= 0$, so $qi = 0.75$ — maximal entanglement scores
$2.5\times$ *below* the product state. Because `anomalon_kernel` is
absent from this repo these numbers are recomputed from the formula,
not by executing the original module; the formula leaves no room for a
different outcome.

### Flaw 5 — Tautological Born rule / broken `DecoherenceFunctional`. **VERIFIED** (code-inspection + analytic)

`quantum_presheaf.py`: `born_probability` (388) returns $|T|^2$ by
definition; `sorkin_third_order` (408–443) evaluates
$|t_a{+}t_b{+}t_c|^2 - |t_a{+}t_b|^2 - |t_a{+}t_c|^2 - |t_b{+}t_c|^2
+ |t_a|^2 + |t_b|^2 + |t_c|^2 \equiv 0$ for all
$(t_a, t_b, t_c) \in \mathbb{C}^3$, so `sorkin_satisfied` /
`born_rule_derived` (derived at lines 842–894) test a tautology.
`initial_state` is a stored field (line 318, passed at 793) and is
never read by `evaluate` or any other computation. The link overlap
$\mathrm{Tr}(\rho_a \rho_b)$ is truncated to the top-left
$d \times d$ corner with $d = \min(d_a, d_b)$ (~lines 343–352), which
is not unitary-invariant. `measure_test` sets
`total_probability=1.0` by hand (line 887).

### Flaw 6 — Binding vs. consciousness contradiction. **VERIFIED** (text + code-inspection)

SOLUTION Step 4/5 and the PROBLEM require $H^1 \ne 0$ for
consciousness, while `binding_assessment` (`consciousness.py:779`)
scores binding by `qp.is_consistent(...)` — zero restriction tears,
i.e. $\|\delta^0\rho\| = 0$ on the same presheaf with the same
coboundary. One scalar cannot be simultaneously maximized and zeroed.
Resolution (Repair §2): the two uses are different objects —
pairwise overlap consistency $B = 1 - \Delta_0^{\mathrm{overlap}}$
(binding) vs. global non-factorizability $CF / H^1_{quot}$ — which can
hold at once ($B = 1$, $CF = 1$ on the Specker 3-cycle).

### Flaw 7 — $\Phi \propto H^1$ and $\Phi = \|\mathrm{Ran}_K(D) - D\|$. **VERIFIED** (grep + analytic + recomputed)

No Kan extension exists in either module (no occurrence of
`Ran_K`/`Lan_K`/Kan outside prose). Both directions of the claimed
equivalence fail: Bell state in a single maximal context —
$\Phi_{QMI} = 2$ bits, $CF = 0$ (acyclic cover); PR-box / singlet
across a spacelike CHSH cut — $CF = 1$ (PR) resp. $\sqrt 2 - 1$
(singlet; recomputed by LP in v2 Test 3:
$0.4142135623730949$ vs $\sqrt2 - 1 = 0.41421356237309515$) with zero
causal signalling across the cut.

### Flaw 8 — Dimension-cap non-functoriality. **VERIFIED** (code-inspection)

The retracted paper (§2, §3) defines $d(x) = \min(|\mathrm{past}(x)|, 8)$
with a maximally-mixed fallback when $d(a) \nmid d(b)$; the code
switched to `1 << min(max(1, past), 3)` (`local_dimension`, ~line 205)
so dimensions divide, but `restriction` (~line 243) silently returns
$\rho_x$ itself when $d_y \ge d_x$ (wrong dimension, no error), and
`partial_trace` (139–165) always traces out the last tensor factor —
restriction is a function of *dimensions*, not of *which* subsystems
were dropped, so incomparable predecessors receive formally identical
restrictions and
$\mathrm{res}_{b\to a} \circ \mathrm{res}_{c\to b} = \mathrm{res}_{c\to a}$
is not guaranteed by the construction. Repaired by subsystem
realization (v2 `SubsystemPresheaf`), where functoriality is definitional.

### Flaw 9 — Unimplemented comonads; feedforward $b_1 > 0$. **VERIFIED** (grep + recomputed)

No `Cofree`, `Store`, or `build_experience_comonad` exists in either
module, although SOLUTION Step 6 maps code to them. And undirected
Hasse-graph $b_1$ does not separate feedforward from recurrent:
width-2, 3-layer all-to-all feedforward has $|V| = 6$, $|E| = 8$,
$b_1 = 8 - 6 + 1 = 3 > 0$ (recomputed). The repaired separator is
dynamical ($\Phi_{dyn}$, interventional on the folded mechanism), not
undirected-topological.

### Flaw 10 — Zombie "refutation" is circular. **VERIFIED** (logical analysis)

Chalmers' hypothesis concedes $N_Z = N_C$, $Q_Z = Q_C$, hence identical
$H^1$; the argument eliminates zombies only given the bridge premise
$\text{Conscious} \iff H^1 \ne 0$, which is the Hard Problem restated.
$H^1 \ne 0 \Rightarrow$ conscious is additionally refuted by
non-conscious contextual systems (frustrated spin triangle, passive
Bell test: $CF > 0$, $\Phi_{dyn} = 0$). Downgraded in place (SOLUTION
and PROBLEM banners) to an explicit bridge hypothesis; the
Doerig et al. unfolding argument is answered only at the cost of
causal-structure realism (interventional $\Phi_{dyn}$ distinguishes a
recurrent mechanism from its unrolled feedforward twin; passive I/O
does not), which is stated as a cost, not hidden.

**Critique items that did not survive verification:** none of the ten
flaws failed. Two qualifications: the critique's line numbers belong
to a different revision (substance re-verified at current lines), and
its Test 1 inline expectation "defect $= 0.25$" was itself wrong —
see §3.

---

## 2. Repairs applied

1. **Rename.** $H^1_{\mathrm{norm}}$ → $\Delta_0$ (0-coboundary defect)
   in the monotonicity paper (Repair Note + in-place sign fixes +
   Lemma 1 superseded marker), in both SOLUTION copies, the PROBLEM,
   and the retracted paper's Repair Addendum. Original Python modules
   are **not** edited in substance; each carries a SUPERSEDED header
   (the folder's existing practice is header notices, cf. the
   retraction), and the repaired implementation is
   `consciousness_code/consciousness_v2.py`.
2. **Theorem 1R** (monotonicity paper, Repair Note): $\Delta_0$
   monotonicity ⟺ (NAT) for **subsystem-realized** presheaves, with
   the global-consistent-extension necessity proof. The frozen
   Theorem 1 for arbitrary presheaves is downgraded to *open as
   stated*. **Proposition 3R**: sign-corrected bound with $+$.
3. **True $H^1$** (v2): quotient norm $H^1_{quot}$ via LP (tree
   triviality, coboundary annihilation, holonomy lower bound; twisted
   3-cycle $= 1/3$) and Abramsky–Brandenburger contextual fraction
   $CF$ via LP (Specker: $B = 1$ at all $\eta$,
   $CF(\eta) = \max(0, 1 - \frac32\eta)$, sharp transition
   $\eta_c = 2/3$; CHSH: $CF = \sqrt2 - 1$).
4. **$\Phi$ repaired** (v2): exact von Neumann QMI MIP (product $0$,
   Bell $2$ bits); bidirectional $\Phi_{dyn}$ on folded Markov
   networks (feedforward $\equiv 0$ at any width; recurrent ring
   $0.5310$; split-brain $0$ globally, $0.5310$ per hemisphere);
   explicit finite Kan gap $\Phi_{Kan}$ for enriched poset functors.
5. **Three independent axes** replace the single scalar:
   binding $B$, true $H^1/CF$, dynamical $\Phi_{dyn}$. The
   "full structural integration" cell ($B \approx 1$, $CF > 0$,
   $\Phi_{dyn} > 0$) is a *proposed necessary-condition candidate*,
   not an identity with consciousness.
6. **Philosophy reset** (banners in PROBLEM/SOLUTION): no deduction of
   qualia from structure is claimed anywhere in the repaired text;
   what the mathematics contributes is (a) failure of the "single
   global classical section" assumption ($B = 1$ with $CF > 0$), and
   (b) the binding/irreducibility distinction made precise. Comonads
   are implemented (v2 Test 6) as syntax for indexicality/retention
   only.
7. **Revised falsifiable predictions** (replacing PROBLEM predictions
   1/2/5): (i) anesthesia — $CF$-like quantities should show a sharp
   threshold in noise level where $\Delta_0$ decays smoothly;
   (ii) unfolding — interventional perturbational complexity should
   separate recurrent mechanisms from I/O-identical unrolled
   feedforward twins; (iii) dissociation — misbinding states should
   show $B < 1$ while bound-but-irreducible states show
   $B \approx 1 \wedge CF > 0$. Open frontier: characterize the
   channel class under which $H^1_{quot}$/$CF$ (not just $\Delta_0$)
   are monotone.

---

## 3. Run receipt — `consciousness_v2.py`

Command: `python3 consciousness_v2.py` in
`SOLUTIONS/consciousness_code/`. Environment: Python 3.12.3,
numpy 1.26.4, scipy 1.11.4 (system site-packages; no installs).
Exit code 0. Verbatim stdout of the final version:

```text
PASS Test 1: CNOT refutes Lemma 1 fixed |00>, Repaired Global Extension proves Theorem 1R.
PASS Test 2: H^1_quot(exact)=0.0e+00, H^1_quot(twisted loop)=0.3333, H^1_quot(chain)=0.0e+00.
PASS Test 3: Specker 3-cycle exact Binding=1.0 & sharp CF(eta)=max(0, 1-1.5*eta) + CHSH CF=sqrt(2)-1.
PASS Test 4: QMI(product)=0, QMI(Bell)=2.0, Phi_dyn(FF)=0, Phi_dyn(Recurrent)>0, Phi_dyn(Split)=0.
PASS Test 5: Physical DecoherenceFunctional uses rho0 and detects non-bilinear I_3 != 0.
PASS Test 6: Store and CausalCofree satisfy comonad laws.
ALL 6 ADVERSARIAL RED-TEAM SUITES PASSED.
```

Recomputed values behind the asserts (this pass): Test 1 defect after
the CNOT channel $= 0.5$ exactly (edges $(0,1)$ and $(1,3)$ each
contribute trace distance $2.0$; $(2{+}2)/(2\cdot 4)$); $\Phi_{dyn}$:
feedforward $0.0$, recurrent ring $0.5310044064107182$
($= 1 - H_2(0.1)$), split-brain global $1.14\times 10^{-15}$ (float
residue, asserted $< 10^{-9}$ — **not** an exact zero), hemisphere
$0.5310044064107189$; Specker $CF$: $\eta = 0, 0.2, 0.4, 2/3, 0.8, 1$
→ $1.0, 0.7, 0.4, {\approx}0\ (1.1\times10^{-16}), 0, 0$, matching
$\max(0, 1 - 1.5\eta)$; CHSH $CF = 0.4142135623730949$.

**Assert correction made during the run (justification).** The
supplied Test 1 carried the inline comment "Exact: 2.0/(2*4) = 0.25"
and asserted `defect > 0.24`. Recomputation shows the defect is
$0.5$: the comment counted only edge $(0,1)$, but replacing
$\rho_1$ also changes edge $(1,3)$, whose restriction target is the
new $\rho_1$ while $\mathrm{res}(\rho_3)$ is unchanged — a second
trace-distance-$2$ term. The assert was strengthened to
`|defect − 0.5| < 1e-9` with the derivation in a comment. No other
assert was changed; no test was weakened.

---

## 4. Fences — what is not established

- **LP numbers are floating-point LP results** (HiGHS via
  `scipy.optimize.linprog`), not exact rational verification. Where
  the audit says "exact" for $CF(\eta)$ or $H^1_{quot} = 1/3$, it
  means the LP output matches the independently derived analytic
  value to the asserted tolerance ($10^{-6}$–$10^{-9}$).
- **Test 1's print label** ("…proves Theorem 1R") is the supplied
  suite's wording: the test is a finite *witness* of the 1R
  construction on one diamond poset, not a proof of 1R. The proof is
  the analytic argument in the monotonicity paper's Repair Note.
- **$\Phi_{Kan}$** is implemented (`kan_extension_gap_poset`) but the
  red-team suite does not assert a nonzero value for it; on
  order-monotone $D$ the gap is $0$ by construction. It is delivered
  as an implementation, not as a verified discriminator.
- **Theorem 2** (semilocalizable classification) is retained as a
  cited result [ESW02]; only its display sign was corrected.
  The monotonicity paper's §6 computational table
  (`proof_engine.py` runs) was not re-executed in this pass:
  status **supplied**.
- **Nothing here is a theorem about phenomenal consciousness.** The
  three-axis signature is a falsifiable structural candidate. The
  folder's remaining unaudited files (listed in the inventory note)
  may contain further instances of the corrected claims; propagating
  this audit to them is a separate pass.
