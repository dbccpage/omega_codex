# Local Green, Global Red

Jeremy H. Carroll

A local evaluator can accept a trace while a global evaluator rejects it. The monograph starts with the signed difference between those verdicts, then asks what can be recovered from the reports that produced them. It follows that question across finite stages, linear measurements, and streaming histories. The final chapter uses one chord-square to distinguish the existence of a repair, its minimum cost, and the observations needed to choose an edit.

Use the [claim ledger](paper_claim_ledger.md) for the terms and evidence of each result and the [change log](paper_change_log.md) for its publication history. The [Lean and Rust corpus guide](lean4/README.md) maps the proof modules and gives replay commands. Each chapter retains its source volume’s version and evidence boundaries.

### Contents

1. [Volume I — Evaluated Path Kernels for Composed Agent Reliability](#volume-i)
2. [Volume II — Organizational Evaluator Gluing](#volume-ii)
3. [Volume III — A Finite Evaluator Overlay Across Six System Roles](#volume-iii)
4. [Volume IV — Finite-Stage Solvability and Completion-Relative Obstruction](#volume-iv)
5. [Volume V — Detection and Recovery in Finite Linear Evaluation Models](#volume-v)
6. [Volume VI — Blind Spots Under Nonlinear Aggregation and Adjoint Probing](#volume-vi)
7. [Volume VII — Positive-Extension Projection Residuals, Observer-Fiber Minimax Floors, and Witnessed Composition](#volume-vii)
8. [Volume VIII — Online Streaming Discovery, Prefix Admissibility, and Runtime Gluing](#volume-viii)
9. [Volume IX — Distinction, Composition, and the Cost of Repair](#volume-ix)

<a name="volume-i"></a>

## Volume I — Evaluated Path Kernels for Composed Agent Reliability

**Author:** Jeremy H. Carroll

**Date:** 2026-10-15

**Version:** 1.2.5

**DOI:** [10.5281/zenodo.22881911](https://zenodo.org/records/22881911) records version 1.2.4. This text does not assign a new DOI. Lineage / previous version: [10.5281/zenodo.20675803](https://doi.org/10.5281/zenodo.20675803).

### Abstract

A composed system can pass each local check yet fail its end-to-end test. For
binary local verdicts \(E_1,E_2\) and global verdict \(E_g\), define the
evaluator gluing defect

\[
\Delta_E=E_g-E_1E_2\in\{-1,0,1\}.
\]

We prove finite sample identities, a conditional composition theorem for
weighted path sums, and its residual when evaluator judgments do not factor.
We characterize the summaries that retain defect information and show how a
carrier collision can place a globally failing trace in a locally green class.
Python, Lean 4, and notebook companions are included. The benchmarks are
proposed testbeds; no benchmark result or population-level claim is reported.

### 1. Finite setup

Let \(\mathsf S\) be a finite set of states. For \(a,b\in\mathsf S\), let
\(\Omega(a,b)\) be a finite set of recorded trajectories from \(a\) to \(b\).
Each trajectory has a non-negative weight \(w(\gamma)\) and a binary evaluator
\(E(\gamma)\in\{0,1\}\). The evaluated path kernel is

\[
Z_E(b\mid a)
  =\sum_{\gamma\in\Omega(a,b)}E(\gamma)w(\gamma).
\]

The action-weighted instance uses
\(w(\gamma)=\exp[-\beta\mathcal A(\gamma)]\) with \(\beta\ge0\).
Section 6 adds proposal, cost, and risk factors. All sums in this paper are
finite.

Suppose a trajectory from \(a\) to \(c\) is considered in two stages, with a
declared boundary state \(b\):

\[
\gamma=\gamma_2\star\gamma_1,\qquad
\gamma_1:a\to b,\quad\gamma_2:b\to c.
\]

Write \(E_1=E(\gamma_1)\), \(E_2=E(\gamma_2)\), and
\(E_g=E(\gamma_2\star\gamma_1)\). The local joint verdict is
\(L=E_1E_2\).

### 2. The evaluator defect

#### 2.1 Definition and normal forms

Define

\[
\Delta_E(\gamma_2,\gamma_1)=E_g-E_1E_2.
\]

Because \(E_g,L\in\{0,1\}\), exactly one of three cases occurs:

| Name | \(\Delta_E\) | Local joint verdict | Global verdict |
|---|---:|---:|---:|
| negative gluing defect (NGD) | \(-1\) | \(1\) | \(0\) |
| zero defect residual (ZDR) | \(0\) | \(0\) or \(1\) | same as \(L\) |
| positive gluing defect (PGD) | \(+1\) | \(0\) | \(1\) |

Thus “local green, global red” is precisely the NGD case. One instance,
\((E_1,E_2,E_g)=(1,1,0)\), is already a counterexample to the implication
\(E_1=E_2=1\Rightarrow E_g=1\).

#### 2.2 Five-trace example

This worked example records the absolute local and global verdicts so that the
defect can be recomputed, rather than reporting only a pass-rate total.

| Trace | \(E_1\) | \(E_2\) | \(L=E_1E_2\) | \(E_g\) | \(\Delta_E\) | Kind |
|---:|---:|---:|---:|---:|---:|---|
| 1 | 1 | 1 | 1 | 1 | 0 | ZDR |
| 2 | 1 | 1 | 1 | 0 | -1 | NGD |
| 3 | 1 | 1 | 1 | 0 | -1 | NGD |
| 4 | 1 | 0 | 0 | 0 | 0 | ZDR |
| 5 | 0 | 1 | 0 | 0 | 0 | ZDR |

For these five traces,

\[
\mathrm{LPR}=3/5,\quad
\mathrm{GPR}=1/5,\quad
\overline{\Delta}_E=-2/5,\quad
\mathrm{NGD}=2/5.
\]

The numbers are a computed fixture, not an empirical estimate.

#### 2.3 Exact sample identities

For a nonempty sample of \(N\) traces, let \(n_-,n_+,n_0\) be the NGD, PGD,
and ZDR counts. Let

\[
\mathrm{LPR}=\frac1N\sum_i L_i,\qquad
\mathrm{GPR}=\frac1N\sum_i E_{g,i},\qquad
\mathrm{EGD}=\frac{n_-+n_+}{N}.
\]

Summing \(E_{g,i}-L_i=\Delta_{E,i}\) gives

\[
\mathrm{GPR}-\mathrm{LPR}
 =\overline{\Delta}_E
 =\frac{n_+-n_-}{N}.
\]

The trichotomy gives

\[
n_-+n_++n_0=N,\qquad
\mathrm{EGD}=\frac{n_-+n_+}{N}.
\]

Consequently,

\[
2n_+=N\,\mathrm{EGD}+\sum_i\Delta_{E,i},\qquad
2n_-=N\,\mathrm{EGD}-\sum_i\Delta_{E,i}.
\]

The rates alone determine the mean signed defect. With \(N\) fixed,
LPR and GPR determine the signed balance \(n_+-n_-\), but not the absolute defect
count \(n_-+n_+\). A sample containing one NGD and one PGD has zero signed
defect while retaining two pointwise discrepancies.

Global failures split into two disjoint classes:

\[
\#\{E_g=0\}=n_-+\#\{L=0,E_g=0\}.
\]

The NGD count falls strictly below the global-failure count exactly when
some record fails both the local product and the global test. The guard
in H2a explicitly requires such a record. If all local products pass,
every global failure is an NGD and the two counts are equal.

### 3. Conditional kernel composition

Let \(\mathsf B\subseteq\mathsf S\) be a declared intermediate slice. Exact
composition uses three hypotheses.

- **G1, boundary-slice bijection.** Concatenation and splitting give a
  bijection

  \[
  \Omega(a,c)\;\cong\;
  \bigsqcup_{b\in\mathsf B}
  \bigl(\Omega(b,c)\times\Omega(a,b)\bigr).
  \]

  Thus every \(\gamma\in\Omega(a,c)\) has exactly one representation
  \((b,\gamma_2,\gamma_1)\), and conversely every compatible segment pair in
  the displayed dependent disjoint union concatenates to an admitted global
  path. No compatible pair is omitted or duplicated.
- **G2, multiplicative weight.**
  \(w(\gamma_2\star\gamma_1)=w_2(\gamma_2)w_1(\gamma_1)\).
  For action weights this follows from
  \(\mathcal A(\gamma_2\star\gamma_1)
    =\mathcal A(\gamma_2)+\mathcal A(\gamma_1)\).
- **G3, evaluator factorization.**
  \(E_g(\gamma_2\star\gamma_1)=E_2(\gamma_2)E_1(\gamma_1)\).

**Theorem 1 (evaluated path-kernel composition).** Under G1–G3,

\[
Z_E(c\mid a)
=\sum_{b\in\mathsf B}Z_{E_2}(c\mid b)Z_{E_1}(b\mid a).
\]

**Proof.** G1 reindexes the global finite sum by the unique boundary and the
two segment paths. G2 and G3 factor each summand:

\[
\begin{aligned}
Z_E(c\mid a)
&=\sum_{b\in\mathsf B}
  \sum_{\gamma_2,\gamma_1}
  E_g(\gamma_2\star\gamma_1)
  w(\gamma_2\star\gamma_1)\\
&=\sum_{b\in\mathsf B}
  \sum_{\gamma_2,\gamma_1}
  E_2(\gamma_2)w_2(\gamma_2)
  E_1(\gamma_1)w_1(\gamma_1)\\
&=\sum_{b\in\mathsf B}
  Z_{E_2}(c\mid b)Z_{E_1}(b\mid a).
\end{aligned}
\]

The theorem is sufficient, not biconditional: an aggregate equality can hold
through cancellation even when G3 fails pointwise.

Three obligations stay distinct.

1. **Type equivalence.** Given splitting and concatenation data,
   `C1c_g1_set_isomorphism` is an equivalence of types. It does not audit an
   external path list.
2. **Faithful finite enumeration.** Lists used as \(\Omega(a,b)\) must
   contain each admitted path once. That correspondence is a further
   hypothesis when the lists are generated rather than supplied as the
   original finite sets.
3. **Factorization of the weighted sum.**
   `C1d_raw_kernel_composition_under_G1_G2_G3` is an identity for a sum over
   a generated list of segment pairs. It does not by itself require that
   list to enumerate the original path set exactly once.

Even a valid G1 bijection permits a bad enumeration.
`g1_allows_duplicate_enumeration` counts the only path twice by repeating
the boundary. `kernel_on_matching_corpus` transfers the sum to a separate
list when the lists agree up to permutation, including multiplicities.

A different failure occurs when concatenation itself loses the split. The pairs
\(((\mathtt{go}),(\mathtt{left},\mathtt{stop}))\) and
\(((\mathtt{go},\mathtt{left}),(\mathtt{stop}))\) are distinct, and both
concatenate to \((\mathtt{go},\mathtt{left},\mathtt{stop})\). The sum of
their weights counts that recorded path twice. The set of recorded paths
contains it once.

### 4. Residual decomposition

Assume G1 and G2, but do not assume G3. Substituting
\(E_g=E_1E_2+\Delta_E\) gives the exact identity

\[
Z_E(c\mid a)
=\sum_{b\in\mathsf B}Z_{E_2}(c\mid b)Z_{E_1}(b\mid a)
+R_E(c,a),
\]

where

\[
R_E(c,a)=
\sum_{b,\gamma_2,\gamma_1}
\Delta_E(\gamma_2,\gamma_1)
w_2(\gamma_2)w_1(\gamma_1).
\]

The residual is signed. Hence \(R_E=0\) says that the weighted sum vanishes;
it does not say \(\Delta_E=0\) for every pair.

If the global weight also fails to factor, write

\[
w_g=w_1w_2+\Delta_w.
\]

Then each global contribution expands as

\[
E_gw_g
=E_1E_2w_1w_2
+\Delta_Ew_1w_2
+E_1E_2\Delta_w
+\Delta_E\Delta_w.
\]

This is the fully corrected two-channel bookkeeping identity. The Lean
development checks the abstract integer-weight expansion. The displayed
real-exponential instance is not a Lean real-analysis theorem.

The expansion is algebraic in \(\Delta_E\in\{-1,0,1\}\) and a finite weight
defect. A realizable Boolean global verdict also requires
\(E_g=E_1E_2+\Delta_E\in\{0,1\}\). The four-term identity still names the
terms when that sum leaves \(\{0,1\}\); those inputs are not realizable
evaluator defects. `four_term_contribution` checks the algebraic ranges and
does not add that Boolean gate.

![Finite defect diagnostics and model curves](../../dag/derivations/09_information/lggr_i_p2_synthetic_figures/original_capture/publication_replay/figure_lggr_phase_boundary.png)

### 5. Information retained by a dashboard

The finite Boolean model permits sharper statements than a two-rate summary.
The claim identifiers below match the Lean root module and the claim ledger.

1. **E3–E4.** Local pass count alone does not determine the global pass count,
   NGD count, or signed defect. A quotient that remembers only the local
   verdict cannot carry \(E_g\) or \(\Delta_E\).
2. **E5–E8.** NGD, PGD, and ZDR have the normal forms in Section 2.
   EGD is NGD plus PGD, while the signed defect is PGD minus NGD.
3. **E9–E11.** LPR and GPR do not determine EGD. EGD together with the mean
   signed defect reconstructs the oriented defect rates. With the sample size we
   recover the corresponding counts, and NGD count is bounded
   by the local-pass count.
4. **E12–E16.** The pair \((L,E_g)\) carries the defect packet
   \((\Delta_E,\mathrm{kind})\). The packet alone does not recover the two
   absolute verdicts in every case. A nonzero defect does determine both.
   The information loss is at zero defect, where joint acceptance and joint
   rejection share \(\Delta_E=0\). The packet plus either absolute verdict
   recovers the other. All four local/global verdict pairs occur, while
   the defect packet has three classes. A single Boolean key cannot
   distinguish all four pairs. Lean
   `E13_defect_packet_non_sufficiency` is the counterexample to universal
   recovery from the defect packet.
5. **E17–E18.** A collision under an observed carrier becomes a zero-relation
   in the induced quotient, and global failures partition into NGD and
   local-red/global-red traces.

These are statements about information in finite records. They do not assess
whether the evaluators themselves are semantically adequate.

#### 5.1 Bounds retained by the two pass counts

Suppose a sample of size \(N\) retains only the local-pass count
\(l=\sum_i L_i\) and the global-pass count \(g=\sum_i E_{G,i}\). Let
\(n_-\) be the NGD count and let \(n_-+n_+\) be the EGD count. Then

\[
\max(0,l-g)\le n_-\le\min(l,N-g)
\]

and

\[
|l-g|\le n_-+n_+\le\min(l+g,2N-l-g).
\]

Each endpoint pair is attained by a corresponding contingency table
\((k,n_-,n_+,N-k-n_--n_+)\), where \(k\) is the joint-acceptance count.
In particular, \(N=100\) and \(l=g=80\) force signed defect zero while still
allowing NGD counts from 0 to 20 and even EGD counts from 0 to 40.
Identical 80% pass rates are compatible with disagreement on 40 traces.

`E11_ngd_bounded_by_local_pass_count` proves only the coarser inequality
\(n_-\le l\). In `lean4/LGGR/EvaluatedPathKernels.lean`, `sample_contingency` relates sample
counts to the four cells. `ngd_bounds` and `egd_bounds` give the inequalities,
`ngd_feasible_iff` characterizes the feasible NGD counts and
`sharp_defect_endpoints` proves simultaneous attainment. As `egd_parity`
shows, the disagreement count has the parity of the sum of the margins.
The matching Python control is `defect_bounds`. The numerical example is not an executed
benchmark.

### 6. Proposal-weighted paths

Let a proposal mechanism assign non-negative mass \(P_\theta(\gamma)\), with
cost \(C(\gamma)\) and risk \(R(\gamma)\). One useful finite kernel is

\[
Z_\theta(b\mid a)=
\sum_{\gamma\in\Omega(a,b)}
E(\gamma)P_\theta(\gamma)
\exp[-\lambda C(\gamma)-\mu R(\gamma)],
\]

where \(\lambda,\mu\ge0\). A recorded path may have
\(P_\theta(\gamma)=0\). Zero proposal mass is not the absence of an admitted
path: the path remains in \(\Omega\), and it contributes nothing to a
proposal-weighted sum. The implementation accepts
\(0\le P_\theta(\gamma)\le 1\). For the displayed proposal–cost–risk kernel, G2
is ensured by additive cost and risk under concatenation. At fixed penalties,
equality of the combined weighted cost is sufficient; requiring factorization
for all independently variable nonnegative penalties forces the separate
additive identities. The implementation keeps three modes distinct:
action weight, proposal-cost-risk weight, and their hybrid.

For two-stage composition, add:

- **G4, proposal factorization.**
  \(P_\theta(\gamma_2\star\gamma_1)
   =P_\theta(\gamma_2)P_\theta(\gamma_1)\).

Under G1–G4, the proof of Theorem 1 applies to the proposal-weighted
contribution. The evaluator residual in this mode uses the same proposal,
cost, and risk weight as the kernel. This extension is conditional on the
declared factorization; it does not claim that an arbitrary language-model
proposal distribution has that property.

### 7. Two conditional engineering models

#### 7.1 Active support density

Let \(C(\alpha)\) denote capability and \(D(\alpha)\) defect probability in a
declared model with active-support parameter \(\alpha\in[0,1]\). Define

\[
S(\alpha)=C(\alpha)(1-D(\alpha)).
\]

If \(C,D\) are differentiable, then

\[
S'(\alpha)=C'(\alpha)(1-D(\alpha))-C(\alpha)D'(\alpha).
\]

An interior optimum satisfies

\[
C'(\alpha^\ast)(1-D(\alpha^\ast))
=C(\alpha^\ast)D'(\alpha^\ast).
\]

A strict change of sign from positive to negative at \(\alpha^\ast\) is a
sufficient single-crossing condition for the claimed reversal. The calculus
does not derive that condition from primitive assumptions, and a boundary
optimum need not satisfy the interior equation.

#### 7.2 Product and mixture aggregation

Let \(\mathcal W\) be a nonempty finite candidate set and let each expert score
be non-negative. Define

\[
D_{\mathrm{PoE}}=\sum_{\eta\in\mathcal W}\prod_e p_e(\eta).
\]

The normalized Product of Experts is defined only under the common-support
condition \(D_{\mathrm{PoE}}>0\), equivalently when at least one candidate has
strictly positive score from every expert. Under that condition,

\[
p_{\mathrm{PoE}}(W)
=\frac{\prod_e p_e(W)}
       {D_{\mathrm{PoE}}}.
\]

If \(p_e(W)\propto e^{-J_e(W)}\), its energy is additive up to the
normalization constant. A zero from any hard expert forces that candidate's
numerator, and hence its normalized probability when
\(D_{\mathrm{PoE}}>0\), to zero. If the experts have no common positive-support
candidate, the denominator is zero and the normalized distribution is
undefined. A Mixture of Experts instead forms a weighted sum. The resulting
false-accept/false-reject tradeoff is an engineering interpretation, not a
general dominance theorem.

### 8. Carrier collisions

Let \(\pi:\Omega\to P\) record only a finite packet. An evaluator is
packet-bounded when it has the form \(e\circ\pi\). If
\(\pi(\gamma)=\pi(\gamma')\), every packet-bounded evaluator gives the same
verdict on the pair. Therefore, if a target verdict differs on a packet
fiber, no packet-bounded evaluator realizes that target exactly.

For two local carriers, let
\(\Pi(\gamma_2,\gamma_1)=(\pi_2(\gamma_2),\pi_1(\gamma_1))\).
The local product is constant on a \(\Pi\)-fiber under the hypothesis

\[
E_1=e_1\circ\pi_1,\qquad E_2=e_2\circ\pi_2.
\]

Only then does \(\Pi(\gamma)=\Pi(\gamma')\) imply \(L(\gamma)=L(\gamma')\).
Lean `I3_local_product_invariant` assumes that form by construction: each
local evaluator is applied to its own carrier value. The hypothesis is not
automatic. An evaluator that reads information outside its declared packet
need not stay invariant on that packet's fibers. On the collapsed-carrier
demo, `outside_packet_product` reads the raw stage bits. The two traces share
one joint packet and their packet-bounded local product agrees, while the
outside-packet product does not.

If a fiber is locally green under that hypothesis but contains two different
global verdicts, one member has \(\Delta_E=-1\). Any downstream map applied
only after \(\Pi\) preserves the collision. Conversely, when \(E_g\) is
constant on every fiber, the diagnostic pair \((L,E_g)\) descends to the
packet quotient.

#### 8.1 Product failure is not a report obstruction

Write \(L=E_1E_2\) and \(\Delta_E=E_G-L\). A nonzero defect says that this
particular product decoder failed at that trace. A report obstruction says
that every decoder of the supplied report fails somewhere.

On the one-element carrier \(X=\{\alpha\}\) with
\(E_1(\alpha)=E_2(\alpha)=1\) and \(E_G(\alpha)=0\),

\[
\Delta_E(\alpha)=-1.
\]

The constant decoder \(d(r)=0\) still recovers \(E_G\). There is no second
point in the fiber, so there is no report-fiber obstruction. A nonzero
defect is not by itself a fiber obstruction.

| Condition | Meaning |
|---|---|
| \(\Delta_E(x)\ne 0\) | The product prediction fails at \(x\). |
| \(\forall x,\Delta_E(x)=0\) | The product prediction succeeds everywhere. |
| \(E_G=d\circ\pi\) | Some report-only decoder succeeds everywhere. |
| \(\pi(a)=\pi(b)\) and \(E_G(a)\ne E_G(b)\) | No report-only decoder succeeds everywhere. |

#### 8.2 The diagnostic quotient

The map \((L,E_G)\mapsto\Delta_E\) sends four absolute verdict classes to
three defect values. It identifies joint acceptance \((L,E_G)=(1,1)\) with
joint rejection \((0,0)\). Both have defect zero.

| \(L\) | \(E_G\) | \(\Delta_E\) | Classification |
|---:|---:|---:|---|
| 0 | 0 | 0 | Joint rejection |
| 0 | 1 | \(+1\) | PGD |
| 1 | 0 | \(-1\) | NGD |
| 1 | 1 | 0 | Joint acceptance |

The defect alone cannot reconstruct the absolute verdicts in every case.
A nonzero defect does determine both: \(\Delta_E=-1\) is local acceptance
with global rejection, and \(\Delta_E=+1\) is local rejection with global
acceptance. The information loss is exactly at zero defect. Lean
`E13_defect_packet_non_sufficiency` supplies the counterexample to universal
recovery from the defect packet. The colliding examples are the two
zero-defect classes.

These statements explain a finite information ceiling. They neither identify
the correct packet nor prove that any deployed packet has the required
collision. The falsification protocol in Section 9 was not executed.

### 9. Falsification protocol

The main empirical hypothesis is prospective:

> Features available before terminal execution may predict held-out global
> failure better when they include historical defect structure than when they
> include local pass rates alone.

A valid test must:

1. declare the local and global evaluators before data collection;
2. show that local evaluators are neither constant nor tautological;
3. identify a genuine intermediate cut;
4. freeze all predictor features before the terminal evaluator runs;
5. separate training tasks from held-out tasks;
6. report NGD, PGD, ZDR, EGD, and ordinary global-failure rates;
7. compare against a local-pass-only baseline; and
8. retain failed and refused traces rather than conditioning them away.

Same-trace NGD cannot serve as an advance predictor on a locally green trace,
because there \(\mathrm{NGD}=1-E_g\). That equality is accounting after the
outcome, not prediction before it.

SWE-bench, tau-bench, OSWorld, WebArena, and AgentBench are possible sources
of multi-step tasks [1–5]. They do not natively instantiate the evaluator
split used here; an experiment must define and justify it.

### 10. Executable evidence

The Python module implements the finite data structures, defect metrics,
weight modes, composition checks, expert models, and observed detector
warnings. The tests include invalid-input refusal, mutation injection,
cancellation fixtures, and headless execution of all notebooks.

The [Volume I Lean modules](lean4/README.md#reading-order-and-mathematical-provenance) prove the Boolean trichotomy, sample-count
identities, integer-weight composition and residual identities, diagnostic
quotient results, detector count identities, and carrier-collision theorems.
The last namespace groups the paper results by ledger ID.
`docs/lean_claim_map.md` states the exact mechanization boundary.

Neither a Python test nor a Lean build supplies the empirical observations
required by Section 9.

### 11. Conclusion

The central calculation is small:
\(\Delta_E=E_g-E_1E_2\). Its value is that it separates three questions that
a local pass rate conflates: whether local checks passed, whether the global
check passed, and whether those verdicts agree under composition. Under an
explicit path decomposition and factorization hypotheses, evaluated path
kernels compose. With factored weights, the signed residual measures the
net change in the sum. Opposite discrepancies can cancel even when
pointwise factorization fails. The two oriented counts reveal that loss.

The result is a finite diagnostic calculus. Its next scientific step is a
prospective, held-out experiment with independently justified evaluators.

### References

1. C. E. Jimenez et al., “SWE-bench: Can Language Models Resolve Real-World
   GitHub Issues?” arXiv:2310.06770, 2023.
2. S. Yao et al., “tau-bench: A Benchmark for Tool-Agent-User Interaction in
   Real-World Domains.” arXiv:2406.12045, 2024.
3. T. Xie et al., “OSWorld: Benchmarking Multimodal Agents for Open-Ended
   Tasks in Real Computer Environments.” arXiv:2404.07972, 2024.
4. S. Zhou et al., “WebArena: A Realistic Web Environment for Building
   Autonomous Agents.” arXiv:2307.13854, 2023.
5. X. Liu et al., “AgentBench: Evaluating LLMs as Agents.”
   arXiv:2308.03688, 2023.
6. R. A. Jacobs, M. I. Jordan, S. J. Nowlan, and G. E. Hinton,
   “Adaptive Mixtures of Local Experts,” Neural Computation 3(1), 79–87,
   1991. doi:10.1162/neco.1991.3.1.79.
7. G. E. Hinton, “Training Products of Experts by Minimizing Contrastive
   Divergence,” Neural Computation 14(8), 1771–1800, 2002.
   doi:10.1162/089976602760128018.
8. J. Hansen and R. Ghrist, “Toward a Spectral Theory of Cellular Sheaves,”
   Journal of Applied and Computational Topology 3, 315–358, 2019.
   doi:10.1007/s41468-019-00038-7.

<a name="volume-ii"></a>

## Volume II — Organizational Evaluator Gluing

**Author:** Jeremy H. Carroll

**Paper ID:** LGGR II

**Date:** 2026-10-15

**Version:** 1.3.2

**DOI:** [10.5281/zenodo.22882042](https://doi.org/10.5281/zenodo.22882042). Lineage: [10.5281/zenodo.20674787](https://doi.org/10.5281/zenodo.20674787).

### Abstract

Local checks need not compose into a global check. We study this gap in a
finite Boolean model with local evaluators, a global evaluator, and their
signed disagreement. The negative value is exactly the local-green/global-red
configuration. A weak representation that recovers the global verdict does
not imply evaluator factorization. Given that recovery, equality of the
stored bit with the local product is equivalent to factorization.
Agreement includes joint rejection. Three supplied flags separately
describe governance readiness. The global evaluator descends to the
joint carrier quotient exactly when it is constant on each class.
Lean checks these results. Python supplies executable examples.

### 1. The composition problem

While Part I formalizes evaluated path kernels for composed agent workflows
under proposal-weighted trajectories, Part II studies the organizational
gluing boundary, separating evaluator factorization, representation sufficiency,
and governance prerequisites under Conway-style organizational interfaces.

Suppose a workflow crosses an interface. Each local unit has a Boolean
evaluator

\[
E_i:X\to\{0,1\},
\]

and the composed outcome has a Boolean evaluator

\[
E_G:X\to\{0,1\}.
\]

For a trace \(x\), write

\[
L(x)=\prod_{i=1}^{n}E_i(x), \qquad
\Delta_E(x)=E_G(x)-L(x).
\]

Because both terms are Boolean,

\[
\Delta_E(x)\in\{-1,0,1\}.
\]

Lean evidence: claim-ledger row **M1**.

The four pairs of Boolean values have the following readings.

- \((E_G,L)=(0,1)\) gives \(\Delta_E=-1\): every local evaluator
  passes and the global evaluator fails.

- \((E_G,L)=(0,0)\) gives \(\Delta_E=0\): agreement at failure.

- \((E_G,L)=(1,1)\) gives \(\Delta_E=0\): agreement at success.

- \((E_G,L)=(1,0)\) gives \(\Delta_E=1\): a global pass despite a
  local failure. This value means only \(E_G=1\) and \(L=0\).

The implementation name for \(\Delta_E=1\) is positive gluing defect. A
compatibility alias may still spell the same integer. That alias does not
interpret the value.

Thus zero defect means agreement, not success. This small distinction prevents
the phrase “global green” from silently replacing the equation
\(E_G=L\).

![Truth table and boundary model](https://github.com/dbccpage/omega_codex/raw/5eb6fab6adefea30ec142e2a336baf157911a226/atlas/papers/000_anomalon_cosmos/ANA-091-LGGR-II/public_export/figure_1_organizational_cut_architecture.png)

### 2. Exact finite results

#### 2.1 Local green and global red

**Proposition 1.** For Boolean \(E_G\) and \(L\),

\[
\Delta_E=-1 \quad\Longleftrightarrow\quad E_G=0\ \text{and}\ L=1.
\]

**Proof.** There are four Boolean pairs. Direct evaluation gives defects
\(0,1,-1,0\) for \((E_G,L)=(0,0),(1,0),(0,1),(1,1)\), respectively. Only
\((0,1)\) gives \(-1\), which yields the proposition.

Lean evidence: claim-ledger row **M2**.

#### 2.2 Weak representation does not imply factorization

Let \(R(x)=(r_1(x),r_2(x),r_3(x))\) be a supplied Boolean report.
Weak recovery at \(x\) means \(r_3(x)=E_G(x)\). Storing the global bit
directly makes this true by construction. The first two coordinates need
not equal the local bits. This condition alone puts no restriction on
\(E_G(x)\) relative to the local product.

**Proposition 2.** Weak sufficiency, an owner flag, and temporal coherence do
not imply evaluator factorization.

**Witness.** Take

\[
E_1=1,\quad E_2=1,\quad E_G=0,\quad
R=(1,1,0),\quad G_{\mathrm{auth}}=G_{\mathrm{time}}=1.
\]

The representation recovers \(E_G\), but
\(E_G=0\ne1=E_1E_2\). Hence \(\Delta_E=-1\).

Lean evidence: claim-ledger row **M3**.

Define *product sufficiency* by requiring the recovered global coordinate to
equal the local product. Under weak sufficiency this is exactly evaluator
factorization:

\[
R_3=E_1E_2 \quad\Longleftrightarrow\quad E_G=E_1E_2.
\]

The Python census evaluates this equivalence on every 8-bit Boolean boundary.
Lean evidence: claim-ledger row **M4**.

There are two different quantifiers here. Recovery at one record makes
no claim about the others. If the third bit recovers the verdict at
**every** record, projection onto that bit gives a decoder for the whole
report. The converse fails. For \(R(x)=(x,1,1-x)\) and \(E_G(x)=x\), the
first bit works and the third bit always fails. Lean checks both directions
of this comparison in `uniform_recovery_gives_decoder` and
`decoder_without_third_bit_recovery`.

A decoder for the report also need not compute the local AND. The witness
in **M3** exhibits this distinction. Without weak recovery, even **M4**
can fail. Change the stored bit in that witness to 1. It now equals the
local AND while the global verdict remains 0.

#### 2.3 Zero defect can be uninformative

On a finite nonempty sample, call the observation *product agreement* when
the complete local product equals the global evaluator on every sampled
trace:

\[
L(x)=E_G(x)\ \text{for every sampled }x
\quad\Longrightarrow\quad
\Delta_E(x)=0\ \text{on the sample}.
\]

That observation does not reveal provenance. Model A sets \(E_1=E_G\) and
\(E_2=1\). Model B, on \(\{0,1\}\times\{0,1\}\), sets \(E_1=a\), \(E_2=b\),
and \(E_G=a\wedge b\). Restrict Model B to the two inputs with
\(b=1\). Setting \(E_G=a\) in Model A then gives identical verdict triples
on both inputs. The observations cannot distinguish these constructions.

Copying \(E_G\) into only one local validator is not enough for the
observation: if another validator fails on a trace where \(E_G=1\), then the
complete product is zero and the premise above fails. Conversely, a copied
validator together with passing peer validators does make the product equal
\(E_G\). The Lean theorem recorded in row **M7** checks the product identity
and the exact condition for a copied bit. The defect vanishes if and only
if \(E_G=0\) or all peers pass. The Python method
`observed_product_agreement` checks the complete product on the supplied
nonempty sample, including the failing-peer counterexample. The older name
`is_aligned_validator_collapsing` is a compatibility alias and does not
establish collapse.

Zero defect also occurs when \(E_G=L=0\), so it cannot by itself certify a
passing outcome. Lean checks the counterexample recorded in row **M6**.

#### 2.4 When sums of defects leave the range

Three legal defect values need not have a legal sum:

\[
(-1)+(-1)+(-1)=-3\notin\{-1,0,1\}.
\]

Thus unrestricted sums need not represent one Boolean defect (**M5**).
The example supplies no rule for assigning a defect to each channel.
In a compatible chain with \(d(a,b)=a-b\), the intermediate bits cancel,
so \(d(a,b)+d(b,c)+d(c,e)=d(a,e)\). Lean checks this identity in
`orgDelta_telescope`.

The Python package includes Shapley attribution as an optional descriptive
alternative for a user-supplied coalitional value function. That computation
is an implementation feature, not part of the Lean result.

### 3. The carrier-class obstruction

The previous propositions use only Boolean arithmetic. A second question is
whether the global evaluator depends solely on the local information retained
at a boundary.

Let a composed trace be \(c=(a,b)\), with local carrier maps
\(\pi_1:A\to P\) and \(\pi_2:B\to Q\). Define

\[
J(c)=(\pi_1(a),\pi_2(b)).
\]

Two traces are locally indistinguishable when their joint carriers agree. Let
\(A\times B/{\sim_J}\) be the quotient by this relation.

**Theorem 3 (carrier mixing blocks factorization).** If traces \(c,c'\) satisfy

\[
J(c)=J(c') \qquad\text{and}\qquad E_G(c)\ne E_G(c'),
\]

then there is no function

\[
F:((A\times B)/{\sim_J})\to\{0,1\}
\]

such that \(F([x])=E_G(x)\) for every trace \(x\).

**Proof.** Equality \(J(c)=J(c')\) gives \([c]=[c']\) in the quotient. Any
function on quotient classes must therefore satisfy \(F([c])=F([c'])\).
If it represented \(E_G\), this would give \(E_G(c)=E_G(c')\), contrary to
the hypothesis.

Lean evidence: claim-ledger row **M8**. Its only nonlogical dependency in the
axiom census is the standard quotient soundness principle `Quot.sound`.

For this consequence, assume the local evaluators are carrier-local: there are
functions \(e_1:P\to\{0,1\}\) and \(e_2:Q\to\{0,1\}\) such that the two local
verdicts are \(e_1(\pi_1(a))\) and \(e_2(\pi_2(b))\). Equality of joint carriers
then transports both local verdicts.

If both local evaluators pass on one trace of the mixed pair, they
also pass on the other trace. Since the global Boolean values
differ, one of the traces has global value zero and hence defect \(-1\). Lean
checks this consequence in row **M9**. Local acceptance matters here.
When the product is always false, a mixed pair has defects 0 and +1
(`mixing_without_local_green`). The Python checks are
`quotient_factor_table` and `negative_defect_witness`.

\newpage

### 4. Organizational interpretation

For an organizational boundary, the local evaluators may represent unit-level
acceptance tests and \(E_G\) an end-to-end outcome test. We record three
Boolean prerequisites:

\[
G_{\mathrm{rep}},\qquad G_{\mathrm{auth}},\qquad G_{\mathrm{time}}.
\]

- \(G_{\mathrm{rep}}\): the boundary record retains the information required
  by its declared checks.
- \(G_{\mathrm{auth}}\): an identified owner has both power to change the
  interface and accountability for the global evaluator.
- \(G_{\mathrm{time}}\): local and global verdicts refer to the same declared
  evaluation interval.

The package defines governance readiness as their conjunction:

\[
G=G_{\mathrm{rep}}\wedge G_{\mathrm{auth}}\wedge G_{\mathrm{time}}.
\]

These flags are supplied assertions. They are not, by themselves, witnesses
that the owner, the representation, and the time interval belong to the same
system. Lean defines the conjunction as
`governancePrerequisitesSatisfied` in `lean4/LGGR/JointCarriers.lean` and retains
`certifiedClosurePossible` as a compatibility abbreviation.

The implication \(G\Rightarrow G_{\mathrm{auth}}\) is conjunction elimination,
with Lean evidence recorded under definition row **D1**. Conversely, an owner
flag alone does not imply \(G\); Lean supplies explicit assignments with
\(G_{\mathrm{rep}}=0\) or \(G_{\mathrm{time}}=0\).

Four predicates stay separate. *Agreement* means the local product equals
the global verdict, that is \(\Delta_E=0\). *Governance readiness* is \(G\).
*Passing agreement* means agreement, governance readiness, and \(E_G=1\).
Checked agreement means agreement together with \(G\). It permits both outcomes.
Joint failure \(E_G=L=0\) with all three flags true is
agreement without passing agreement.

| \(L\) | \(E_G\) | \(G\) | agreement | passing agreement |
| --- | --- | --- | --- | --- |
| 0 | 0 | 1 | 1 | 0 |
| 1 | 1 | 1 | 1 | 1 |
| 1 | 0 | 1 | 0 | 0 |
| 0 | 1 | 1 | 0 | 0 |
| 1 | 1 | 0 | 1 | 0 |

The package-local Boolean examples in `lean4/LGGR/JointCarriers.lean`
check the first two rows: joint failure is checked agreement and is not
passing agreement, and the passing row is passing agreement. These definitions
do not follow from the weak representation of Section 2.2, and they do not
turn the model into an empirical certification procedure.

#### 4.1 Pairwise intersection is not a global repair

The opened owner of pairwise-versus-global obstruction is
`experiments/ana_000_to_cog_war_asi/lean4/PairwiseGlobalObstruction.lean`.
Its theorems `pairs_satisfiable`, `singleton_projections_full`, and
`no_global_assignment` concern Boolean constraints \(a=b\), \(b=c\), and
\(c\neq a\): each pair has a satisfying assignment, and no assignment
satisfies all three. ANA-006 claim-ledger row IK-CLM-0217 names those three
theorems. The action sets below are not that theorem.

As an organizational specialization inside this package, take the action sets
\(\{a,b\}\), \(\{b,c\}\), and \(\{c,a\}\). Each set is nonempty, each pair
intersects, and the triple intersection is empty.
`organizational_joint_repair_example` reports that pattern, and
`JointRepairExample` in `lean4/LGGR/JointCarriers.lean` checks the same
finite pattern on `Fin 3`. Neither is a new foundation, and neither
authorizes an action. The ANA-004 README describes a related pairwise-overlap
claim and names a Lean file that was not opened for this repair, so this
section does not rely on that file.

![Governance conditions and finite audit matrix](https://github.com/dbccpage/omega_codex/raw/5eb6fab6adefea30ec142e2a336baf157911a226/atlas/papers/000_anomalon_cosmos/ANA-091-LGGR-II/public_export/figure_2_case_studies_defect_matrix.png)

\newpage

### 5. Executable evidence

#### 5.1 Python

`code/python/organizational_gluing_core.py` implements the finite data model, the
defect arithmetic, governance conjunction, observed product agreement,
diagnostic records, and Shapley calculation. Evaluator callbacks accept only exact
Python `bool` values: numeric stand-ins such as `0`, `1`, `0.0`, and `1.0` are
rejected. Valid verdicts are encoded as integer (0/1) values in defect
records. Constructors also reject inconsistent records.

The twelve break-and-recover tests cover nine fault families:

1. non-Boolean local and global verdicts;
2. missing ownership or one-sided ownership;
3. malformed boundary tokens;
4. an observed-product-agreement check, including a failing peer;
5. a zero-defect claim without adequacy evidence;
6. an additive range overflow;
7. the weak-sufficiency counterexample;
8. a temporal mismatch; and
9. an attempted evidence-level escalation.

Each mutation must meet its intended guard before the corrected input is
accepted. Across the two production modules, the release gate separately
requires at least 95 percent line/statement coverage and 95 percent branch
coverage.

#### 5.2 Lean 4

The [joint-carrier module](lean4/LGGR/JointCarriers.lean) contains the Boolean statements
**M1–M7**, the joint-carrier results **M8–M9**, the governance and
agreement definitions **D1–D2**, and the finite intersection example **J1**.
The variables encode supplied verdicts and flags. The proofs do not
validate the people, processes or actions represented by those inputs.
See the [corpus guide](lean4/README.md) for the declarations and build command.

#### 5.3 Notebook and figures

The single public notebook begins with the four-line truth table, introduces
the governance conditions, lets a reader vary all seven Boolean inputs with
widgets, draws the defect landscape, and finishes with counterexamples and a
bad-input recovery exercise. A pytest case executes every cell headlessly.
The publication figures are regenerated by `code/python/generate_figures.py` under
the non-interactive Matplotlib backend.

### 6. Scope

The paper establishes finite mathematical and implementation claims only. Its
included scenarios are illustrative Boolean assignments; they are not audits,
predictions, or findings about any organization. Version 1.3.2 does not mint
a DOI and does not add an authority calculus. Governance flags remain
supplied assertions.

### 7. Related work

The local-to-global vocabulary follows the broad gluing perspective used by
Abramsky and Brandenburger, while the mathematical object here is a much
simpler Boolean evaluator model. The organizational reading is compatible
with Conway's observation that communication structure shapes designed
systems. Shapley attribution appears only as a standard optional analysis of
a declared coalitional value function.

### References

1. Abramsky, S., and Brandenburger, A. “The Sheaf-Theoretic Structure of
   Non-Locality and Contextuality.” *New Journal of Physics* 13 (2011),
   113036. [doi:10.1088/1367-2630/13/11/113036](https://doi.org/10.1088/1367-2630/13/11/113036)
2. Conway, M. E. “How Do Committees Invent?” *Datamation* 14(4) (1968),
   28–31. [Author-hosted scan](https://melconway.com/Home/pdf/committees.pdf).
3. Shapley, L. S. “A Value for n-Person Games.” In *Contributions to the
   Theory of Games II*, Annals of Mathematics Studies 28, 307–318. Princeton
   University Press, 1953.
   [doi:10.1515/9781400881970-018](https://doi.org/10.1515/9781400881970-018)

<a name="volume-iii"></a>

## Volume III — A Finite Evaluator Overlay Across Six System Roles

**Author:** Jeremy H. Carroll  
**Date:** 2026-10-15  
**Version:** 1.5.3  
**License:** CC-BY-4.0  

### Abstract

Two checks can pass separately while their composition fails. For binary local
verdicts $e_1,e_2$ and a binary verdict $e_g$ on the composite, the signed
evaluator defect

$$
\Delta_E=e_g-e_1e_2
$$

is $-1$ precisely in the local-green/global-red case
$(e_1,e_2,e_g)=(1,1,0)$. This paper shows how the same finite diagnostic can be
used across six distinct system roles without treating it as a new layer or
changing its mathematics. The main results are elementary but useful:
the defect has a three-way sign classification; finite sums obey an exact
global-minus-local identity; cancellation of a total defect does not imply
pointwise agreement; and an evaluator cannot descend to a quotient if it
assigns different verdicts to equivalent carrier elements.
Lean checks integer sums, quotient descent and transport on
realized images. The real-valued weighted-kernel result is conditional
on the composition hypotheses inherited from LGGR I [8].

### 1. Why this matters

A composed system is often inspected by several specialists: one checks the
mathematical carrier, another checks representation transport, another fixes
the observation scale, and another evaluates an integrated run. Their jobs are
different, but each can ask the same concrete question:

> Did the verdict on the composite agree with the product of the verdicts on
> its two parts?

Writing that discrepancy down prevents a locally successful pipeline from
being summarized by a single misleading green status. The Python guards check the input formats described below.

### 2. Scope

The results concern finite binary evaluations and declared integer or real
weights. They do not establish reliability for an arbitrary agent,
organization, software stack, or physical system. A zero observed defect is
sample-relative and can also be produced by an empty sample or an
uninformative evaluator. The proof for the real exponential kernel is conditional and appears
in prose. Lean checks its integer list counterpart. The six-role
interpretation is a recording convention, not an empirical adequacy result,
and the related-work comparisons do not identify this model with another
theory. These are the standing caveats for every result below.

### 2.1 One compositional failure

Consider a byte-order mismatch. Let the domain be the integers \(0,\ldots,2^{16}-1\). The producer encodes \(x=256a+b\) as the big-endian pair \(p(x)=(a,b)\). The consumer reads a pair as a little-endian integer \(c(a,b)=a+256b\). Both maps are injective on the pairs they use. Their direct composition is not the identity: \(258=256\cdot 1+2\) is encoded as \((1,2)\) and decoded as \(513\). Direct agreement holds exactly when \(a=b\), so \(256\) of the \(65536\) domain values pass and the failure fraction is \(255/256\). The transport \(\tau(a,b)=(b,a)\) reverses the two bytes. On this domain, \(c\circ\tau\circ p\) is the identity, so every transported value passes.

The same picture separates three situations.

1. **Incompatible transport of two injective encodings.** Here \(p\) and the little-endian reading are both injective, and the failure is the missing transport. Reversing the bytes repairs every value in this finite domain.
2. **Fiber obstruction.** A report can identify states that require different answers. If \(x\sim y\) while the required verdicts differ, that verdict function cannot descend to the quotient. That is Theorem 3. It is not the same fact as a missing byte swap.
3. **Numerical collapse of a nonzero quantity to float zero.** With binary64 rounding to nearest, computing \(\exp(-1000)\) or squaring the computed value of \(\exp(-500)\) produces zero. Those float zeros are not verified kernel equalities, and they are not exact mathematical zeros.

For maps $p:X\to R$ and $q:X\to S$, a transport
$\tau:p(X)\to q(X)$ satisfying $q(x)=\tau(p(x))$ for all $x$ **exists**
exactly when $p(x)=p(y)$ implies $q(x)=q(y)$. Necessity follows by applying
$\tau$. For sufficiency, assign $q(x)$ to the report $p(x)$. The implication
makes the answer independent of the representative. Such a transport is
invertible exactly when the converse implication holds too, because then the
same construction works in reverse. These statements concern the realized
images, so neither requires an extension to unused reports.

A particular candidate must still satisfy the equation. For example, take
both encodings to be the Boolean identity. The fibers agree, yet negation
sends each input to the wrong value. Lean checks the two existence criteria
and this counterexample in `transport_exists_iff`, `invertible_transport_iff`
and `equal_fibers_do_not_validate_chosen_transport`.

The arithmetic identities `direct_agreement_iff` and `transport_repairs`
hold on all naturals. Injectivity needs bounded digits. For example, the
unbounded pairs $(0,256)$ and $(1,0)$ both give 256 in big-endian arithmetic.
For bounded bytes, `direct_pass_iff` lists precisely the diagonal words,
`byte_order_counts` counts them without duplicates, and
`byte_transport_roundtrip` covers every 16-bit word.
The independent Python scan in `code/python/byte_order_transport.py` enumerates
the same domain. The fraction describes that enumeration, not a sampled
failure rate.

### 3. Finite evaluator calculus

#### 3.1 Verdict triples

An evaluated boundary consists of a triple

$$
v=(e_1,e_2,e_g)\in\{0,1\}^3,
$$

where $e_1$ and $e_2$ are local verdicts and $e_g$ is the verdict after
composition. Define

$$
\Delta_E(v)=e_g-e_1e_2.
$$

Because $e_1e_2,e_g\in\{0,1\}$, the defect lies in
$\{-1,0,1\}$.

#### 3.2 Sign classification

**Proposition 1.** Every verdict triple has defect in
$\{-1,0,1\}$:

$$
\begin{array}{ccl}
\Delta_E=-1 &:& \text{local green, global red},\\
\Delta_E=0  &:& \text{the composite verdict equals the local product},\\
\Delta_E=1  &:& \text{local product red, global verdict green}.
\end{array}
$$

**Proof.** Both $e_g$ and $e_1e_2$ are binary, so their difference has one of
the three displayed values. $\square$

The bit restriction matters. Without it $(0,1,n)$ gives any integer $n$.
Zero includes both $(0,0,0)$ and $(1,1,1)$. Replacing $\Delta_E$ by $|\Delta_E|$ is useful for
magnitude summaries but loses the direction of disagreement.

#### 3.3 A one-trace counterexample

**Proposition 2.** Local success does not imply composite success.

**Proof.** Choose $(e_1,e_2,e_g)=(1,1,0)$. Then both local verdicts pass, the
composite verdict fails, and

$$
\Delta_E=0-(1)(1)=-1.
\qquad\square
$$

This is an existence result. It says that compositional success needs
additional hypotheses; it does not estimate how often the failure occurs.

### 4. From one trace to a finite sample

Let $v_i=(e_{1i},e_{2i},e_{gi})$ for $i=1,\ldots,n$ and define

$$
G=\sum_{i=1}^n e_{gi},\qquad
L=\sum_{i=1}^n e_{1i}e_{2i},\qquad
D=\sum_{i=1}^n\Delta_E(v_i).
$$

**Theorem 1.** For every finite sample,

$$
G-L=D.
$$

**Proof.** Substitute the definition of $\Delta_E$ and use finite
distributivity:

$$
\sum_i(e_{gi}-e_{1i}e_{2i})
=\sum_i e_{gi}-\sum_i e_{1i}e_{2i}.
\qquad\square
$$

#### 4.1 Cancellation and disagreement count

**Proposition 3.** $D=0$ does not imply
$\Delta_E(v_i)=0$ for every $i$.

**Proof.** The two triples $(0,1,1)$ and $(1,1,0)$ have defects $1$ and $-1$.
Their sum is zero although neither defect is zero. $\square$

To distinguish signed cancellation from total agreement, define the positive and negative defect counts:

$$
N_+ = \#\{i : \Delta_E(v_i) = 1\}, \qquad N_- = \#\{i : \Delta_E(v_i) = -1\}.
$$

Then the total signed defect and the total disagreement count satisfy:

$$
D = N_+ - N_-, \qquad M = N_+ + N_- = \sum_{i=1}^n |\Delta_E(v_i)|.
$$

While $D=0$ allows interior cancellations ($N_+ = N_- > 0$), $M=0$ is strictly equivalent to pointwise agreement $\Delta_E(v_i)=0$ on every item of the observed sample. Absolute disagreement \(M=N_-+N_+\) and the signed balance \(D=N_+-N_-\) are the finite forms of Volume I's `E7_egd_decomposition` and `E8_signed_defect_balance`. `E6_egd_zero_iff_all_zdr` is the corresponding statement that absolute disagreement vanishes only when every observed item agrees. This paper cites those names and does not copy that library. For nonnegative weights $w_i \ge 0$, the weighted sum $\sum_i w_i |\Delta_E(v_i)| = 0$ forces agreement only on the positive-weight support. A zero weight does not force agreement at that observation. This is why the implementation reports both the signed defect sum $D$ and the disagreement count $M$, alongside the pointwise defect list.


#### 4.2 Worked five-trace example

Consider:

| trace | $e_1$ | $e_2$ | $e_g$ | $\Delta_E$ |
|---:|---:|---:|---:|---:|
| 1 | 1 | 1 | 1 | 0 |
| 2 | 1 | 1 | 0 | -1 |
| 3 | 1 | 1 | 0 | -1 |
| 4 | 0 | 1 | 0 | 0 |
| 5 | 0 | 0 | 0 | 0 |

The totals are $G=1$, $L=3$, and $D=-2$, hence $1-3=-2$. The companion
Python test and Lean theorem compute the same integers. Volume I uses
different local bits in rows 4 and 5. Each of those rows still has local
product zero and global verdict zero in both volumes.

### 5. Evaluated path kernels

Let $A,B,C$ be finite state sets. For a role profile $r$, let
$\Gamma_r(b,a)$ be the finite set of admitted paths from $a$ to $b$, with
cost $C_r(\gamma)$ and evaluator $E_r(\gamma)\in\{0,1\}$. For
$\lambda\ge 0$, define

$$
Z_r(b\mid a)
=\sum_{\gamma\in\Gamma_r(b,a)}
E_r(\gamma)\exp[-\lambda C_r(\gamma)].
$$

For proposal-weighted paths, an additional nonnegative proposal mass is
multiplied into each summand.

A quantity can be mathematically admissible without being float-representable. Costs, proposal masses, and the decay are checked for a nonnegative sign in the original exact domain, including integers, `Fraction`, and `Decimal`, before conversion to float. The rational \(-1/10^{400}\) is negative, but its binary64 image is \(-0.0\), and \(-0.0<0\) is false, so a sign test after conversion would admit it. A positive admissible weight can also leave the float range: \(\exp(-1000)\) and \(\exp(-500)^2\) are float zeros. Structural status `EXACT_HYPOTHESES_HOLD` is separate from the float statuses `NUMERICAL_AGREEMENT`, `NUMERICAL_UNDERFLOW`, `NUMERICAL_OVERFLOW`, `NUMERICAL_UNRESOLVED`, and `NUMERICAL_DISAGREEMENT`. Underflow is a refusal. A float zero is not rewritten as an exact mathematical zero, and closeness of \(0\) to \(10^{-15}\) is not kernel agreement.

The composition hypotheses are:

- **G1:** composition is a bijection
  $$
  \bigsqcup_{b\in B}\Gamma_r(c,b)\times\Gamma_r(b,a)
  \longrightarrow \Gamma_r(c,a).
  $$
  Thus every admitted composite has one compatible segment pair, and every
  compatible pair produces exactly one admitted composite.
  The entry \(Z_r(c\mid a)\) binds the declared source \(a\) and target \(c\).
  The joins \(a_0\to b\to c\) and \(a_1\to b\to c\) can both be compatible and
  still not be the single entry \(Z_r(c\mid a_0)\).
- **G2:** cost is additive across that decomposition;
- **G3:** the evaluator factorizes across the boundary;
- **G4:** proposal mass factorizes across the boundary when proposal weights
  are used.

\medskip

**Theorem 2 (conditional on G1--G4).** Under G1--G3, and also G4 in
the proposal-weighted case,

$$
Z_r(c\mid a)=\sum_{b\in B}Z_r(c\mid b)Z_r(b\mid a).
$$

**Proof.** Reindex the finite sum over $\Gamma_r(c,a)$ along the G1 bijection.
It becomes a sum over the displayed disjoint union of all compatible segment
pairs. G2 replaces each composite cost by the sum of its segment costs, so the
exponential is a product. G3 replaces each composite verdict by the product
of its segment verdicts, and G4 does the same for proposal mass when present.
Finite distributivity then turns, for each $b$, the sum over the Cartesian
product into $Z_r(c\mid b)Z_r(b\mid a)$. Summing those products over $b$ gives
the displayed identity. $\square$

When G3 is not assumed, the composite summand retains $E_r(\gamma_2\circ\gamma_1)$
while the product of segment partition functions produces $E_r(\gamma_2)E_r(\gamma_1)$.
Under G1, G2, and G4 when proposal weights are used, the same reindexing argument
yields the exact discrepancy identity:

$$
Z_r(c\mid a)-\sum_{b\in B} Z_r(c\mid b)Z_r(b\mid a) = \sum_{\text{compatible pairs}} w_r(\gamma_2,\gamma_1) \left[ E_r(\gamma_2\circ\gamma_1) - E_r(\gamma_2)E_r(\gamma_1) \right],
$$

where $w_r(\gamma_2,\gamma_1)=\exp[-\lambda(C_r(\gamma_2)+C_r(\gamma_1))]$ (multiplied
by proposal masses when applicable). The evaluated partition-function discrepancy is
thus directly the weighted sum of local evaluator defects $\Delta_E(\gamma_2,\gamma_1)$.

Lean checks a finite integer identity for the supplied lists of
contributions. Reordering the flattened products preserves the sum.
The converse fails. For the single group with lists [1] and [1,1], the
product list is [1,1]. The composite list [0,2] has the same sum but
different entries. Thus zero residual cannot certify factorization or
a bijection of paths. The Python integer check requires exact list equality.
The separate Python path audit checks G1–G4 on the supplied records and
reports numerical status separately. The real exponential theorem remains
outside the Lean proof.

### 6. Quotient descent and carrier mixing

Let $X$ be a finite carrier with equivalence relation $\sim$, quotient map
$q:X\to X/{\sim}$, and evaluator $E:X\to\{0,1\}$.

**Theorem 3.** A function
$\bar E:X/{\sim}\to\{0,1\}$ satisfying $\bar E(q(x))=E(x)$ for every $x\in X$
exists if and only if

$$
x\sim y\Longrightarrow E(x)=E(y).
$$

Moreover, when such $\bar E$ exists, it is unique.

**Proof.** ($\Longrightarrow$) If $x\sim y$, then $q(x)=q(y)$. Applying $\bar E$ gives
$E(x)=\bar E(q(x))=\bar E(q(y))=E(y)$.
($\Longleftarrow$) Define $\bar E([x])=E(x)$ for each equivalence class $[x]\in X/{\sim}$.
The condition $x\sim y\implies E(x)=E(y)$ ensures $\bar E$ is well-defined.
By construction, $\bar E(q(x))=E(x)$ for all $x\in X$.
Uniqueness follows from the surjectivity of the quotient projection $q$:
if $\bar E'$ also satisfies $\bar E'(q(x))=E(x)$ for all $x$, then for every $[x]\in X/{\sim}$, $\bar E'([x])=\bar E'(q(x))=E(x)=\bar E([x])$. $\square$

**Corollary 3.1.** If equivalent elements receive different
verdicts, the evaluator does not descend to the quotient.


Lean proves existence and uniqueness in `quotient_descent_iff` for
an arbitrary setoid. The obstruction concerns the particular evaluator.
It transfers to the signed defect if the local product is constant on
each class, since then subtracting it preserves any difference in global
verdicts. Without that condition, a class can contain $(0,1,0)$ and
$(1,1,1)$. Their global verdicts differ but both defects are zero.
See `defect_eq_iff_global_eq` and `mixed_global_with_constant_defect`.

### 7. The six-role overlay

The overlay attaches the same record

$$
(r,\;e_1,\;e_2,\;e_g,\;\Delta_E,\;\text{context})
$$

to six role profiles. The role changes the context fields that must be
declared; it does not change the defect formula.

| role profile | question asked before comparing verdicts |
|---|---|
| finite obstruction | Are carrier, degree, comparison map, quotient gauge, and replay data declared? |
| foundations | Is this a diagnostic record rather than a decision record? |
| representation | Do the operation and transport witness match? |
| observer | Were both scores computed in the same observation envelope? |
| continuum shadow | Is a finite calculation being kept distinct from a limit statement? |
| action and alignment | Is residual feedback routed as feedback rather than relabeled as success? |

Lean checks that the list covers the six constructors without duplicates.
The table gives suggested checks for each role. Python validates the role
name, nonempty key/value pairs and a supplied status label. It does not
test whether those pairs answer the role-specific questions. A caller
can label a record `schema_validated` without supplying trace evidence.
The `evidence_backed` property always returns false.

#### 7.1 Observation envelope

**Proposition 4.** For the declared score
$S_w(R)=wR$, changing $w$ can change the score of the same residual.

**Proof.** Take $R=1$, $w=1$, and $w'=2$. Then
$S_w(R)=1\ne2=S_{w'}(R)$. $\square$

For integer inputs, equality of the two scores is equivalent to
$(w-w')R=0$. Thus changing the weight changes the score exactly when
the residual is nonzero. The example alone supplies no rule for
comparing observation contexts.

#### 7.2 Preserving verdicts under transport

**Proposition 5 (fixed verdicts).** If a later stage leaves the verdict
triple $(e_1,e_2,e_g)$ unchanged, it leaves $\Delta_E$ unchanged. Equal
verdict triples need not identify the same observation because the carrier, the transport, and
the context may still differ.

**Proof.** $\Delta_E$ is a function of that triple. Substituting the same
arguments gives the same value. Equal triples do not identify the underlying
observations. $\square$

**Proposition 6 (transport of the defect).** Let $f:X\to Y$. If the three
evaluators on $Y$ commute with $f$, then $\Delta_E$ commutes with $f$: for
every supplied $x\in X$,

$$
\Delta_E^Y(f(x))=\Delta_E^X(x).
$$

**Proof.** Commutation means that each of the three verdicts at $f(x)$ equals
the corresponding verdict at $x$. Substitute those binary values into
$\Delta_E$. $\square$

### 8. What is recorded

The implementation computes the signed difference from three supplied
bits. The role overlay can attach descriptive context. Whether the
context suffices to compare carriers, transport rules or observation
scales remains a separate question. The pointwise list records disagreements
even if they cancel. The byte swap is one specific repair. No general
repair algorithm or cochain complex is defined.

### 9. Reproducible implementation

The declarations are in [DescentAndTransport.lean](lean4/LGGR/DescentAndTransport.lean)
and are available through `import LGGR.DescentAndTransport`. See the
[corpus build and audit instructions](lean4/README.md).

### 10. Falsifiability

The model is directly testable. Any of the following would refute a stated
result or expose an implementation mismatch:

1. a binary verdict triple produces a defect outside $\{-1,0,1\}$;
2. a finite sample violates $G-L=D$;
3. the implementation accepts a non-binary verdict;
4. a quotient evaluator is produced despite two equivalent elements receiving
   different verdicts;
5. the implementation reports G1, G2, G3, or G4 as satisfied although the
   concrete path records violate the corresponding condition, or
6. the byte-order scan gives a different count from the bounded proof.

A failed hypothesis places the record outside the theorem’s applicable case; it
does not refute the conditional theorem. Mathematical counterexamples,
implementation discrepancies, and environmental reproducibility failures are
distinct outcomes.

A nonconstant output sample cannot certify correctness. On the two
Boolean inputs, negation produces both outputs and is always wrong for
the identity task. Lean checks this in `varying_output_can_be_always_wrong`.
A task-specific adequacy result remains open.

### 11. Related work

Weighted automata provide the standard algebraic setting for finite paths with
semiring-valued weights. Kleisli's construction and Moggi's computational use
of monads explain why effectful composition is naturally expressed through
Kleisli arrows. The sheaf-theoretic account of contextuality by Abramsky and
Brandenburger is a nearby local-to-global obstruction language, but this paper
does not identify its binary evaluator defect with contextuality or sheaf
cohomology. Contract-based design supplies a neighboring language for
assumption-sensitive composition. Recent cellular-sheaf work on distributed
multi-agent coordination and system identification studies richer dynamical
and topological settings; the present contribution is only a finite,
replayable evaluator overlay.

### 12. Conclusion

The signed discrepancy $\Delta_E=e_g-e_1e_2$ depends on the supplied
verdicts. Its sum records the net difference in pass counts. Opposite
errors can cancel, so the pointwise list carries additional information.
To decide whether a verdict or defect can be recovered from a quotient,
check constancy of that specific quantity on each class.

### References

1. H. Kleisli, “Every standard construction is induced by a pair of adjoint
   functors,” *Proceedings of the American Mathematical Society* 16(3),
   544--546 (1965).
   [doi:10.1090/S0002-9939-1965-0177024-4](https://doi.org/10.1090/S0002-9939-1965-0177024-4)
2. E. Moggi, “Notions of computation and monads,” *Information and
   Computation* 93(1), 55--92 (1991).
   [doi:10.1016/0890-5401(91)90052-4](https://doi.org/10.1016/0890-5401(91)90052-4)
3. M. Droste, W. Kuich, and H. Vogler, eds., *Handbook of Weighted
   Automata*, Springer (2009).
   [doi:10.1007/978-3-642-01492-5](https://doi.org/10.1007/978-3-642-01492-5)
4. S. Abramsky and A. Brandenburger, “The sheaf-theoretic structure of
   non-locality and contextuality,” *New Journal of Physics* 13, 113036
   (2011). [doi:10.1088/1367-2630/13/11/113036](https://doi.org/10.1088/1367-2630/13/11/113036)
5. A. Benveniste et al., “Contracts for system design,” *Foundations and
   Trends in Electronic Design Automation* 12(2--3), 124--400 (2018).
   [doi:10.1561/1000000053](https://doi.org/10.1561/1000000053)
6. T. Hanks et al., “Distributed Multi-agent Coordination over Cellular
   Sheaves” (2025). [arXiv:2504.02049](https://arxiv.org/abs/2504.02049)
7. N. Anwer, H. Riess, and M. Hale, “Multi-Agent System Identification with
   Nonlinear Sheaf Diffusion” (2026). [arXiv:2605.11204](https://arxiv.org/abs/2605.11204)
8. J. H. Carroll, “Local Green, Global Red I: Evaluated Path Kernels for
   Composed Agent Reliability,” preprint (2026).
   [doi:10.5281/zenodo.20675803](https://doi.org/10.5281/zenodo.20675803)

<a name="volume-iv"></a>

## Volume IV — Finite-Stage Solvability and Completion-Relative Obstruction

**Author:** Jeremy H. Carroll

**Date:** 2026-10-15

**Version:** 0.2.0

### Abstract

Evaluator agreements across finite stages of an inverse system need not imply the existence of a solution in the original carrier. On a finite chain, one element of the last stage pulls back along the transition maps to a nonempty compatible thread. The general statement that a cofiltered inverse limit of nonempty finite sets is nonempty is cited from Stacks Tag 086J. Thread existence does not imply realization by an element of the original carrier: in an explicit $2$-adic arithmetic family, the congruence $3x+1 \equiv 0 \pmod{2^n}$ admits an exact solution $x_n = -\sum_{k=0}^{n-1}(-2)^k$ at every stage $n$ and forms a compatible thread, yet no integer satisfies all stages simultaneously because $2^n \mid 3x+1$ for all $n \ge 1$ forces $x = -1/3 \notin \mathbb{Z}$. The unique solution lives in the completion $\mathbb{Z}_2$. Image faithfulness gives a valid original preimage of a completed demand exactly when some preimage exists (`valid_reflection_iff`). The definitional unfolding `reflection_descent_criterion` does not show that a preimage meets the original demand, and neither statement is the pointwise equivalence of the two predicates. Injectivity of the reflection map is not required. For a finite list of families, Lean proves a maximum-overlap bound, that full overlap yields a common element, and that the defined primal and dual integer expressions agree. The identity of that integer with the $L^1$ simplex minimum is a manuscript argument. It is not a Lean theorem and not a semidefinite program. The statement that the Mittag–Leffler condition implies $R^1 \varprojlim A_n = 0$ is cited from Stacks Tag 07KV. It is not applied to the finite Heisenberg image history or to the nondirected branching diagram.

---

### 1. Problem and Relation to the LGGR Series

The foundational papers in this series address evaluator composition over a fixed finite observation presentation:

- **LGGR I** [1] examines sample identities, weighted path-kernel composition, and carrier collisions under binary evaluator defects.
- **LGGR II** [2] establishes the organizational composition of boundary owners, distinguishing definitional sufficiency from true factorization and identifying quotient-level boundary defects.
- **LGGR III** [3] layers this defect across six explicit system roles under finite sums and quotient descent.
- **LGGR V** [4] characterizes linear observation blind spots, showing that full interface coverage can leave an undetected subspace $\ker Q$ whenever $\operatorname{im} D \cap \ker Q \neq \{0\}$.
- **LGGR VI** [5] establishes that downstream nonlinear post-processing cannot recover directions already erased by an observation operator $Q$.

Each of those results operates on a single, fixed stage of observation. **LGGR IV** addresses an orthogonal mathematical question:

> *Can a system appear solvable across an unbounded tower of finite observation stages, while admitting no solution in the original carrier—even though a valid solution emerges after completion?*

When an engineered system or formal evaluator is subjected to progressively refined testing stages $\pi_n: X \to X_n$, one observed outcome is that every finite stage passes: for every $n$, there exists a state $x_n$ satisfying the $n$-th requirement. If these requirements are mutually compatible, one might hope that a global state $x \in X$ exists satisfying the requirements across all stages simultaneously.

This paper establishes that such an inference is invalid in general:

1. **Local Green**: Every finite refinement stage $n$ admits a valid witness.
2. **Global Red in the Original Carrier**: No element in the original carrier $X$ satisfies all stages.
3. **Completion Green**: A valid global witness exists in a completion $\widehat{X}$.

We show that solving a problem in the completion does not retroactively solve the problem in the original carrier. We formalize this distinction through a reflection image criterion and clarify the homological boundary where lifting obstructions vanish.

---

### 2. Finite-Stage Descent and the Moving-Witness Criterion

Let $X$ denote a state space, and let $I$ be a directed index set. Consider an inverse system of quotient or observation projections:

\[
\{\pi_i: X \longrightarrow X_i\}_{i \in I}.
\]

We formalize what it means for a defect or property to factor through a finite stage.

#### Definition 2.1 (Finite Descent)

Let $D: X \to Y$ be an evaluation or defect function. We say that $D$ has **finite descent** through the family $\{\pi_i\}_{i \in I}$, denoted $\operatorname{FinDesc}(D)$, if there exists an index $i \in I$ and a function $d_i: X_i \to Y$ such that

\[
D = d_i \circ \pi_i.
\]

When $D = d_i \circ \pi_i$, any two states $x, y \in X$ that agree at stage $i$ (that is, $\pi_i(x) = \pi_i(y)$) must satisfy $D(x) = D(y)$. The failure of finite descent is characterized by the following criterion.

#### Theorem 2.1 (Moving-Witness Collision Criterion)

Let $X$ and $Y$ be sets with $Y$ nonempty, and let $\{\pi_i: X \to X_i\}_{i \in I}$ be a family of surjective observation maps. A defect $D: X \to Y$ fails to have finite descent through $\{\pi_i\}_{i \in I}$ if and only if for every stage $i \in I$, there exists a pair of states $x_i, y_i \in X$ such that

\[
\pi_i(x_i) = \pi_i(y_i) \quad \text{and} \quad D(x_i) \neq D(y_i).
\]

*Proof.*

- $(\implies)$ If $\operatorname{FinDesc}(D)$ fails, then for every $i \in I$, no function $d_i: X_i \to Y$ satisfies $D = d_i \circ \pi_i$. Because each $\pi_i$ is surjective, a function $d_i: X_i \to Y$ satisfying $D = d_i \circ \pi_i$ exists if and only if $D$ is constant on the fibers of $\pi_i$ (that is, $\pi_i(x) = \pi_i(y) \implies D(x) = D(y)$ for all $x, y \in X$). Without surjectivity, fiber constancy only defines $d_i$ on the image $\operatorname{im} \pi_i \subseteq X_i$, requiring an extension to $X_i \setminus \operatorname{im} \pi_i$ using $Y \neq \emptyset$. Under surjectivity (or extension), the failure of factorization implies that for every $i \in I$, some fiber contains at least two points on which $D$ takes different values: that is, states $x_i, y_i \in X$ with $\pi_i(x_i) = \pi_i(y_i)$ and $D(x_i) \neq D(y_i)$.
- $(\impliedby)$ Conversely, if such a pair $(x_i, y_i)$ exists for every $i \in I$, then no function $d_i: X_i \to Y$ can satisfy both $d_i(\pi_i(x_i)) = D(x_i)$ and $d_i(\pi_i(y_i)) = D(y_i)$, since $\pi_i(x_i) = \pi_i(y_i)$ forces $d_i(\pi_i(x_i)) = d_i(\pi_i(y_i))$ whereas $D(x_i) \neq D(y_i)$. Hence no stage $i$ factors $D$, and $\operatorname{FinDesc}(D)$ is false. $\square$

The Lean development formalizes this equivalence for a finite complete state list, using one default output value to extend a stage map off its image (`LggrIV.finite_notFinDesc_iff_collisions`). It does not treat an arbitrary non-enumerated carrier as a separate theorem.

#### Remark 2.1 (Moving Witnesses vs. Fixed Collisions)

The pairs $(x_i, y_i)$ depend on the stage $i$. If the projective family $\{\pi_i\}_{i \in I}$ is **jointly separating**—meaning that for every pair $x \neq y$ in $X$, there exists some index $j \in I$ such that $\pi_j(x) \neq \pi_j(y)$—then no *fixed* pair $(x, y)$ can satisfy $\pi_i(x) = \pi_i(y)$ for all $i \in I$. Thus, failure of finite descent in a separating system is necessarily driven by moving witnesses: as the stage $i$ deepens, the colliding pair $(x_i, y_i)$ must shift.

#### Remark 2.2 (Three questions, and a moving witness)

Finite observation descent, compatible-thread existence, and original-carrier realization are three different questions.

1. Finite observation descent asks whether a demand $D$ factors through some single stage map $\pi_i$.
2. Compatible-thread existence asks whether the inverse limit of the stage sets contains a thread.
3. Original-carrier realization asks whether that thread, or a completed witness, is the image of an element of the original carrier that meets the original demand.

Eventual pairwise separation is not uniform finite descent. Let $D(x)$ be the predicate $x = 0$ on $\mathbb{Z}$, and let $\pi_n(x) = x \bmod 2^n$. The family is jointly separating: if $x \neq y$, then some $\pi_n$ separates them. The moving pair $x_n = 0$ and $y_n = 2^n$ satisfies $\pi_n(x_n) = \pi_n(y_n)$ while $D(x_n) \neq D(y_n)$, so descent fails at every stage. The quantifiers do not commute. The statement $\forall x \neq y\, \exists n\, (\pi_n(x) \neq \pi_n(y))$ does not yield $\exists n\, \forall x \neq y\, (\pi_n(x) \neq \pi_n(y))$.

---

### 3. A Non-Obstruction Theorem for Finite Repair Fibers

Before demonstrating how global solvability can fail, we establish a structural regime where failure does not arise: namely, when the repair sets at each finite stage are finite and nonempty.

Let $(I, \le)$ be a directed partially ordered set. An inverse system of sets over $I$ consists of sets $\{S_i\}_{i \in I}$ together with transition maps $f_{ij}: S_j \to S_i$ for all $i \le j$, satisfying $f_{ii} = \operatorname{id}_{S_i}$ and $f_{ik} = f_{ij} \circ f_{jk}$ for all $i \le j \le k$.

The inverse limit is the set of compatible threads:

\[
\varprojlim_{i \in I} S_i = \left\{ (s_i)_{i \in I} \in \prod_{i \in I} S_i \;\middle|\; \forall i \le j,\; s_i = f_{ij}(s_j) \right\}.
\]

#### Theorem 3.1 (Finite Fiber Coherence; Stacks Tag 086J)

Let $(I, \le)$ be a directed partially ordered set, and let $\{S_i, f_{ij}\}$ be an inverse system of sets. If each $S_i$ is **finite and nonempty**, then the inverse limit is nonempty:

\[
\varprojlim_{i \in I} S_i \neq \emptyset.
\]

*Proof.*
Equip each finite set $S_i$ with the discrete topology. Because $S_i$ is finite, it is compact and Hausdorff. By Tychonoff's theorem, the product $\prod_{i \in I} S_i$ is compact and Hausdorff. For each pair $i \le j$, the condition $E_{ij} = \{(s_k) \in \prod S_k \mid s_i = f_{ij}(s_j)\}$ is a closed subset.

For any finite subset of indices $J \subseteq I$, choose an upper bound $m \in I$ such that $j \le m$ for all $j \in J$. Since $S_m$ is nonempty, choose $s_m \in S_m$ and set $s_j = f_{jm}(s_m)$ for $j \in J$. This shows that any finite intersection $\bigcap_{i \le j \in J} E_{ij}$ is nonempty. By the finite intersection property of compact spaces,

\[
\varprojlim_{i \in I} S_i = \bigcap_{i \le j} E_{ij} \neq \emptyset. \quad \square
\]

The Lean companion formalizes only the finite-chain case (`LggrIV.finite_chain_limit_nonempty`): one element of the last stage, pulled back along a finite list of transition functions, yields a nonempty compatible thread. Tag 086J remains a classical citation, and the topological compactness argument above is cited from the classical literature.

#### Corollary 3.1 (Non-Obstruction for Finite Diagnostic Repair)

Suppose an evaluator pipeline defines for each stage $i$ a set of valid repairs $R_i \subseteq X_i$. If each $R_i$ is finite and nonempty, and transition maps preserve validity ($f_{ij}(R_j) \subseteq R_i$), then there exists a coherent global repair sequence $(r_i)_{i \in I} \in \varprojlim R_i$.

Consequently, an obstruction between finite-stage solvability and global thread existence requires infinite fibers at the finite stages, whereas an obstruction between thread existence and original-carrier descent persists even when all finite repair sets are singletons.

#### Remark 3.2 (Four regimes)

The following regimes are not the same statement.

| Regime | Indexing | What can fail | What this deposit uses |
| --- | --- | --- | --- |
| Finite directed chain | a finite chain, which is directed | nothing about thread existence, once a top element is given | `finite_chain_limit_nonempty`: one top element pulls back to a nonempty thread. Finiteness of the fibers is not used. |
| Finite nondirected branching | a root and two incomparable leaves | the leaf demands may have empty intersection | the diagram below, a finite compatibility obstruction. The poset is not directed, so Stacks Tag 086J and Stacks Tag 07KV do not apply. |
| Infinite countable abelian tower | the natural numbers | a derived-limit class may obstruct a compatible lift | Stacks Tag 07KV, as a citation. No nonzero $R^1 \varprojlim$ is claimed for the finite examples in this paper. |
| Compatible thread versus original carrier | the thread may exist in the completion | the thread need not come from the original carrier | Propositions 4.1–4.2 and Theorem 4.1. The Aleph theorems named in Remark 4.4 are cited and are not reimplemented here. |

**Branching diagram.** Let $K$ be a group with identity $1_K$ and an element $c \neq 1_K$. Index a root and two leaves, with the leaves incomparable. The left leaf forces the root fiber $\{1_K\}$. The right leaf forces the root fiber $\{c\}$. The intersection is empty. Each branch fiber is nonempty, and the obstruction is the empty intersection. This is a finite compatibility obstruction. It is not a Mittag–Leffler failure and not a derived-limit certificate.

**Finite Heisenberg images.** On $H_3(\mathbb{Z}/2^m\mathbb{Z})$ with $m = 3$ and $\kappa(x,y,z) = (2x, 2y, 4z)$, the image sizes at depths $k = 0, \ldots, 6$ are

\[
\operatorname{image\_size}(m, k) = 2^{2\max(m-k, 0) + \max(m-2k, 0)},
\]

hence $[512, 32, 4, 1, 1, 1, 1]$. The list contracts and then the last two inspected sizes agree. That is an observation of initial contraction followed by stabilization on the inspected stages. It is not a proof of Mittag–Leffler failure, and it is not a proof of eventual stabilization beyond the inspected range. The stationary image is the identity, so the same tower continued as a directed system would meet the Mittag–Leffler condition. A caller-supplied flag is not accepted as a witness of either failure or eventual stabilization.

---

### 4. The Explicit $3x+1 \equiv 0 \pmod{2^n}$ Arithmetic Counterexample

We now construct an elementary arithmetic inverse system that illustrates the triple phenomenon:
$$\boxed{ \text{finite-stage green} \;+\; \text{original-carrier red} \;+\; \text{completion green} }$$

#### 4.1 System Definition

Let the original carrier be the ring of integers:

\[
X = \mathbb{Z}.
\]

For each integer $n \ge 1$, let the $n$-th observation stage be the residue ring:

\[
X_n = \mathbb{Z}/2^n\mathbb{Z},
\]

with canonical projection $\pi_n: \mathbb{Z} \to \mathbb{Z}/2^n\mathbb{Z}$ given by $\pi_n(x) = x \bmod 2^n$. The transition maps $f_{nm}: \mathbb{Z}/2^m\mathbb{Z} \to \mathbb{Z}/2^n\mathbb{Z}$ for $m \ge n$ are the standard quotient projections.

The goal at each stage $n$ is to satisfy the linear affine congruence:

\[
3x + 1 \equiv 0 \pmod{2^n}.
\]

#### 4.2 Finite-Stage Solvability (Local Green)

For each $n \ge 1$, define the integer:

\[
x_n = -\sum_{k=0}^{n-1} (-2)^k.
\]

#### Proposition 4.1 (Exact Finite-Stage Solution)

For every $n \ge 1$, the integer $x_n$ satisfies:

\[
3x_n + 1 = (-2)^n.
\]

In particular, $2^n \mid (3x_n + 1)$, so $\pi_n(x_n)$ is an exact solution in $\mathbb{Z}/2^n\mathbb{Z}$.

*Proof.*
Recall the geometric series identity for any real or algebraic variable $t$:
\[
(1 - t)\sum_{k=0}^{n-1} t^k = 1 - t^n.
\]
Setting $t = -2$, we obtain $1 - t = 1 - (-2) = 3$. Therefore:
\[
3 \sum_{k=0}^{n-1} (-2)^k = 1 - (-2)^n.
\]
Multiplying through by $-1$:
\[
3 \left( -\sum_{k=0}^{n-1} (-2)^k \right) = (-2)^n - 1.
\]
Substituting the definition $x_n = -\sum_{k=0}^{n-1} (-2)^k$:
\[
3x_n = (-2)^n - 1 \iff 3x_n + 1 = (-2)^n.
\]
Because $(-2)^n = (-1)^n 2^n$, the term $3x_n + 1$ is an exact multiple of $2^n$:
\[
3x_n + 1 \equiv 0 \pmod{2^n}. \quad \square
\]

#### Proposition 4.2 (Compatibility Across Stages)

The sequence of residues $(\pi_n(x_n))_{n \ge 1}$ forms a compatible thread in $\varprojlim \mathbb{Z}/2^n\mathbb{Z}$.

*Proof.*
For any $n \ge 1$:
\[
x_{n+1} - x_n = -\sum_{k=0}^n (-2)^k - \left( -\sum_{k=0}^{n-1} (-2)^k \right) = -(-2)^n.
\]
Since $-(-2)^n = (-1)^{n+1} 2^n$, we have $x_{n+1} \equiv x_n \pmod{2^n}$. Thus, under the projection $f_{n,n+1}: \mathbb{Z}/2^{n+1}\mathbb{Z} \to \mathbb{Z}/2^n\mathbb{Z}$,
\[
f_{n,n+1}(\pi_{n+1}(x_{n+1})) = \pi_n(x_n). \quad \square
\]

The first four terms of this sequence illustrate the progression:

- $n = 1$: $x_1 = -1 \implies 3(-1) + 1 = -2 \equiv 0 \pmod 2$.
- $n = 2$: $x_2 = -(1 - 2) = 1 \implies 3(1) + 1 = 4 \equiv 0 \pmod 4$.
- $n = 3$: $x_3 = -(1 - 2 + 4) = -3 \implies 3(-3) + 1 = -8 \equiv 0 \pmod 8$.
- $n = 4$: $x_4 = -(1 - 2 + 4 - 8) = 5 \implies 3(5) + 1 = 16 \equiv 0 \pmod{16}$.

Every finite observation stage evaluates to zero defect (Local Green).

#### Proposition 4.3 (Original-carrier repair cost)

For $n \ge 1$ the executable stage solution is the integer

\[
x_n = \frac{(-2)^n - 1}{3},
\]

the same value as $-\sum_{k=0}^{n-1}(-2)^k$. Define

\[
c_n = \frac{2^n - (-1)^n}{3}.
\]

`abs_x_formula` states $3|x_n| = 2^n - (-1)^n$. `repairCost_eq_abs` states $c_n = |x_n|$. `repair_cost_minimum` states $|x_n| \le |x_n + k\, 2^n|$ for every integer $k$. The identity $3x_n + 1 = (-2)^n$ is the existing theorem `finite_stage_identity`. Every other integral solution of the stage congruence differs from $x_n$ by a multiple of $2^n$, so $c_n$ is the least absolute value at stage $n$.

A Python loop for $n = 1, \ldots, 19$ checks the stage congruence, the equality $|x_n| = c_n$, the inequality $2|x_n| \le 2^n$, and the comparison of $|x_n|$ with $|x_n + k\, 2^n|$ for each $k \in \{-10, \ldots, 10\}$. That loop does not prove minimality for every $n$. The Lean theorems do.

#### 4.3 Original-Carrier Failure (Global Red)

#### Theorem 4.1 (Impossibility of an Integral Global Solution)

There exists no integer $x \in \mathbb{Z}$ such that

\[
3x + 1 \equiv 0 \pmod{2^n} \quad \text{for all } n \ge 1.
\]

*Proof.*
Suppose there exists $x \in \mathbb{Z}$ satisfying $3x + 1 \equiv 0 \pmod{2^n}$ for all $n \ge 1$. This implies that $2^n$ divides the fixed integer $3x + 1$ for every positive integer $n$:

\[
\forall n \ge 1, \quad 2^n \mid (3x + 1).
\]

In the integers, the only element divisible by $2^n$ for all $n \ge 1$ is $0$. Therefore:

\[
3x + 1 = 0 \implies x = -\frac{1}{3}.
\]

However, $-1/3 \notin \mathbb{Z}$. Thus no such integer exists. $\square$

#### Remark 4.4 (Sign relative to the cited third thread)

`fm/lean/Math/FiniteToContinuum/DyadicDualThreads.lean` defines `third` and `thirdThread`. `third_spec` states that $(3 \cdot \mathrm{third}\, n) \bmod 2^n = 1 \bmod 2^n$, the congruence class of $+1/3$. Proposition 4.1 gives $3x_n + 1 = (-2)^n$, so $3x_n \equiv -1 \pmod{2^n}$, the class of $-1/3$. The two threads are not the same thread. Because $3$ is a unit modulo $2^n$, each congruence has a unique residue, and the canonical residue of $x_n$ equals the canonical residue of $-\mathrm{third}\, n$. Python checks that residue comparison for $n = 1, \ldots, 12$ by searching residues. The check does not execute Lean and does not construct $\mathbb{Z}_2$.

`fm/lean/Aleph/1.2.0.0.17.DyadicThreadTopologyPrices.lean` does not name $x_n$. This package cites, and does not reimplement,

- `intThread_injective`: integer threads with the same dyadic residues are equal;
- `not_isIntegerThread_thirdThread`: `thirdThread` is not an integer thread;
- `dyadic_nonattainment`: every finite prefix criterion of `thirdThread` is attained by an integer thread, the infinite conjunction is not, and no attainable common refinement meets all of the finite criteria.

That last statement is the compatible-thread versus original-carrier distinction for the $+1/3$ thread. The sign comparison above is a reading of `third_spec` together with `finite_stage_identity`. It is not an identification proved in the Aleph file, and it is not an identification proved in this package's Lean file.

#### Remark 4.5 (One rational torsion witness)

Let $\omega = [-1/3]$ in $\mathbb{Q}/\mathbb{Z}$. Then $3\omega = [-1] = 0$, while $\omega \neq 0$ and $2\omega = [-2/3] \neq 0$. Python checks these three comparisons on the representative $-1/3$. This is a witness for this class. It is not a classification of $\mathbb{Z}_2/\mathbb{Z}$. The Lean file of this deposit does not construct $\mathbb{Z}_2$.

#### 4.4 Completion Solvability (Completion Green)

The inverse limit of the finite residue rings $\mathbb{Z}/2^n\mathbb{Z}$ defines the ring of $2$-adic integers:

\[
\mathbb{Z}_2 = \varprojlim_{n \ge 1} \mathbb{Z}/2^n\mathbb{Z}.
\]

There is a canonical injective ring homomorphism $\eta: \mathbb{Z} \to \mathbb{Z}_2$ mapping an integer to its coherent sequence of residues $(\pi_n(x))_{n \ge 1}$.

#### Classical record 4.3 (existence and uniqueness in the 2-adic completion)

This argument is cited from standard $2$-adic analysis [9].

In $\mathbb{Z}_2$, the equation $3x + 1 = 0$ has a unique solution:

\[
x_\infty = -\frac{1}{3} \in \mathbb{Z}_2.
\]

Moreover, the thread $(\pi_n(x_n))_{n \ge 1}$ converges $2$-adically to $x_\infty$.

*Proof.*
The prime $2$ does not divide $3$. In the ring $\mathbb{Z}_2$, an element is a unit if and only if its residue modulo $2$ is nonzero. Since $3 \equiv 1 \pmod 2$, $3$ is a unit in $\mathbb{Z}_2$. Hence the linear equation $3x + 1 = 0$ has the unique solution $x = -3^{-1} = -1/3$.

The sequence of partial sums $x_n = -\sum_{k=0}^{n-1} (-2)^k$ satisfies:
\[
|x_n - x_\infty|_2 = \left| -\frac{1 - (-2)^n}{3} - \left(-\frac{1}{3}\right) \right|_2 = \left| \frac{(-2)^n}{3} \right|_2 = \frac{1}{2^n} \xrightarrow{n \to \infty} 0.
\]
Thus $x_n \to -1/3$ in $\mathbb{Z}_2$. $\square$

---

### 5. Completion-Relative Versus Original-Carrier Repair

The arithmetic example illustrates the structural hazard of completion laundering: an evaluator observing passing checks at every stage $n$ concludes that the system is locally valid everywhere, and a solver operating on the completion finds an exact limit point $-1/3 \in \mathbb{Z}_2$. However, if the operational system requires a solution in $\mathbb{Z}$, the system remains red.

#### 5.1 The Reflection Image Criterion

Let $X$ be an arbitrary carrier space, and let $\eta: X \to \widehat{X}$ denote a map into a completion or limit. Let $R_X$ be the predicate of valid states in the original carrier, and let $R_{\widehat{X}}$ be the predicate in the completion.

Image faithfulness is the hypothesis that, for every $y$ in the completion,

\[
\bigl(\exists x,\; R_X(x) \wedge \eta(x) = y\bigr)
\;\Longleftrightarrow\;
\bigl(R_{\widehat{X}}(y) \wedge \exists x,\; \eta(x) = y\bigr).
\]

#### Criterion 5.1 (Image-faithful reflection)

Assume image faithfulness. If $R_{\widehat{X}}(y)$ holds, then a valid original preimage of $y$ exists if and only if some preimage exists. This is `LggrIV.valid_reflection_iff`. The hypothesis does not require $\eta$ to be injective. The theorem is not the pointwise equivalence $R_X(x) \leftrightarrow R_{\widehat{X}}(\eta(x))$ for each $x$.

The predicate `ReflectionDescent` is defined to be $R_{\widehat{X}}(\hat{r}) \wedge \exists x,\; \eta(x) = \hat{r}$. The theorem `reflection_descent_criterion` is `rfl` applied to that definition. Unfolding the definition does not prove that an original-carrier preimage satisfies the original demand. That direction is the faithfulness hypothesis inside `valid_reflection_iff`.

When no preimage exists, $\hat{r}$ is a completion-only witness.

#### Proposition 5.4 (Elementary simplex minimum)

Let $U$ be a finite set and let $T_1, \ldots, T_B$ be nonempty subsets of $U$, with $B \ge 1$. Write $\Delta(U)$ for the set of functions $\rho: U \to \mathbb{R}$ with $\rho(u) \ge 0$ and $\sum_u \rho(u) = 1$. For nonempty $T \subseteq U$ and $\rho(T) > 0$, write $\rho_T$ for the conditional distribution of $\rho$ on $T$. Then

\[
\|\rho - \rho_T\|_1 = 2\bigl(1 - \rho(T)\bigr).
\]

If $\rho(T) = 0$, the $L^1$ distance from $\rho$ to the probability measures supported on $T$ is $2$, which is the same number. Summing over the branches,

\[
\sum_{b=1}^{B} \|\rho - \rho_{T_b}\|_1 = 2\Bigl(B - \sum_{b=1}^{B} \rho(T_b)\Bigr).
\]

The primal value is therefore

\[
J^* = \min_{\rho \in \Delta(U)} 2\Bigl(B - \sum_b \rho(T_b)\Bigr) = 2\Bigl(B - \max_{\rho \in \Delta(U)} \sum_b \rho(T_b)\Bigr).
\]

For each $u \in U$ let $k(u) = \#\{b : u \in T_b\}$ and let $k^* = \max_u k(u)$. Then $\sum_b \rho(T_b) = \sum_u \rho(u)\, k(u)$. On the simplex a convex combination of the numbers $k(u)$ is at most $k^*$, and a Dirac mass at a maximizing point attains $k^*$. Hence

\[
J^* = 2(B - k^*).
\]

No group law and no semidefinite constraint is used. `overlap_dual_residual` proves three integer facts: the maximum overlap is at most the length of the list, the defined primal and dual integer expressions agree, and a nonempty list with overlap equal to the length has a common element. It does not quantify over $\Delta(U)$. The Python certificate checks explicit rational inequalities for one feasible dual point on a concrete instance. A general semidefinite program is not established, and a general non-abelian derived-limit correspondence is not established.

#### 5.2 The Completion Residual

For a general completion, a completion-only witness is the membership failure below. Criterion 5.1, not this display, is what connects a preimage to the original demand.

\[
\operatorname{Res}_{\text{refl}}(\hat{r}) = \hat{r} \notin \operatorname{im}(\eta).
\]

When $X$ and $\widehat{X}$ possess abelian group structures and $\eta: X \hookrightarrow \widehat{X}$ is an injective homomorphism, the obstruction can be packaged additively as a non-trivial coset in the quotient group:

\[
[\hat{r}] \in \widehat{X} / \operatorname{im}(X).
\]

In our $2$-adic example, the element $-1/3 \in \mathbb{Z}_2$ defines a nonzero residual class in the quotient group $\mathbb{Z}_2 / \mathbb{Z}$.

#### 5.3 Operational Rule: No Completion Laundering

We state the operational discipline required to prevent invalid claim promotion:

> **Principle of No Completion Laundering**: Demonstrating that every finite refinement stage $n$ admits a witness, or demonstrating that a coherent witness exists in a completion $\widehat{X}$, does not establish the existence of a solution in the original carrier $X$. A completed witness cannot be promoted to an operational certificate unless its reflection descent $\hat{r} \in \operatorname{im}(\eta)$ is explicitly verified.

---

### 6. Scope and Non-Claims

To ensure claim hygiene, we explicitly fence the interpretive boundaries of this paper:

1. **Diagnostic Geometry, Not Physics or Ontology**: The divergence between $\mathbb{Z}$ and $\mathbb{Z}_2$ is a property of projective limits and metric completions. It does not model physical spacetime quantization, ontological emergence, or quantum measurement.
2. **Representation Limits**: The existence of moving-witness collisions under $\neg \operatorname{FinDesc}(D)$ reflects the lossiness of finite stages, not an inherent defect in the underlying mathematical reality.
3. **No Continuum Extrapolation**: Passing a countable sequence of finite tests provides evidence only for those tests. It does not authorize unverified assertions about continuous limits.
4. **Finite examples are not derived-limit failures**: The Heisenberg image list in Remark 3.2 and the nondirected branching diagram are not certificates of Mittag–Leffler failure and are not claims of a nonzero $R^1 \varprojlim$. Tags 086J and 07KV require a directed index, which the branching poset does not have.
5. **No general SDP and no classification of $\mathbb{Z}_2/\mathbb{Z}$**: Proposition 5.4 is elementary simplex arithmetic. Remark 4.5 is one rational class. Neither row classifies $\mathbb{Z}_2/\mathbb{Z}$ or certifies a moment matrix.

---

### Appendix: Derived Limits and the Mittag–Leffler Vanishing Theorem

In this appendix, we place the lifting obstruction into the standard framework of homological algebra. We clarify the role of the Mittag–Leffler condition, correcting a common misconception regarding the derived inverse limit $R^1 \varprojlim$.

#### A.1 The Inverse System Exact Sequence

Let $0 \to A_n \xrightarrow{\iota_n} B_n \xrightarrow{p_n} C_n \to 0$ be a sequence of short exact sequences of abelian groups, compatible with transition maps:

```text
0 ---> A_{n+1} ---> B_{n+1} ---> C_{n+1} ---> 0
         |              |              |
         v              v              v
0 --->   A_n   --->   B_n   --->   C_n   ---> 0
```

Applying the left-exact inverse limit functor $\varprojlim$ yields the standard six-term exact sequence:

\[
0 \longrightarrow \varprojlim A_n \longrightarrow \varprojlim B_n \longrightarrow \varprojlim C_n \xrightarrow{\;\delta\;} R^1 \varprojlim A_n \longrightarrow R^1 \varprojlim B_n \longrightarrow R^1 \varprojlim C_n \longrightarrow 0.
\]

Here, $R^1 \varprojlim A_n$ denotes the first derived limit of the inverse system $\{A_n\}$.

#### A.2 The Lifting Obstruction Class

Suppose we are given a compatible sequence of target requirements $(c_n) \in \varprojlim C_n$.

- At each finite stage $n$, surjectivity of $p_n$ ensures that there exists some $b_n \in B_n$ lifting $c_n$ (Finite-Stage Green).
- However, the choices of $b_n$ may not be compatible under transition maps: $f_{n,n+1}(b_{n+1})$ need not equal $b_n$.
- The connecting homomorphism $\delta: \varprojlim C_n \to R^1 \varprojlim A_n$ maps the compatible family $(c_n)$ to an obstruction class:

\[
\omega = \delta((c_n)) \in R^1 \varprojlim A_n.
\]

By exactness of the sequence, the compatible family $(c_n)$ lifts to a global coherent element $(b_n) \in \varprojlim B_n$ if and only if $\omega = 0$.

#### A.3 The Mittag–Leffler Condition (Stacks Tag 07KV, Tag 0597)

#### Definition A.1 (Mittag–Leffler Condition)

An inverse system of abelian groups $\{A_n, f_{nm}\}$ satisfies the **Mittag–Leffler (ML) condition** if for every $n$, the descending chain of images

\[
\operatorname{im}(f_{n, n+k}) \subseteq A_n \quad (k \ge 0)
\]

eventually stabilizes: that is, there exists $k_0$ such that for all $k \ge k_0$, $\operatorname{im}(f_{n, n+k}) = \operatorname{im}(f_{n, n+k_0})$.

#### Theorem A.1 (Mittag–Leffler Vanishing; Stacks Tag 07KV)

If $\{A_n\}$ is an inverse system of abelian groups indexed by the natural numbers that satisfies the Mittag–Leffler condition, then:

\[
R^1 \varprojlim A_n = 0.
\]

*Proof.* See Stacks Project, Tag 07KV. $\square$

The Lean companion does not formalize Tag 07KV. `overlap_dual_residual` is integer arithmetic on a finite list of families: the maximum overlap is at most the length, the defined primal and dual integer expressions agree, and full overlap of a nonempty list yields a common element. The identity $J^* = 2(B-k^*)$ is Proposition 5.4. The Heisenberg sizes and the branching diagram of Remark 3.2 are not Mittag–Leffler failures, and this deposit does not claim a nonzero $R^1 \varprojlim$ for either finite example. Tag 07KV remains a classical citation for countable directed towers of abelian groups.

#### Corollary A.1 (Vanishing of the Lifting Obstruction)

If the kernel system $\{A_n\}$ satisfies the Mittag–Leffler condition, then every compatible family $(c_n) \in \varprojlim C_n$ lifts to a compatible family $(b_n) \in \varprojlim B_n$.

#### Remark A.1 (Correction to the Role of Mittag–Leffler)

The Mittag–Leffler condition does *not* create an obstruction; rather, it ensures the *absence* of a lifting obstruction ($R^1 \varprojlim A_n = 0$). Consequently, coherent lifting failure (Local Green, Global Red in an abelian tower) can occur only when the kernel transition system $\{A_n\}$ fails the Mittag–Leffler condition.

#### A.4 The Direct Arithmetic Bridge: $R^1 \varprojlim (2^n \mathbb{Z}) \cong \mathbb{Z}_2 / \mathbb{Z}$

The derived-limit exact sequence of Section A.1 applies directly to the paper's primary arithmetic system. For each $n \ge 1$, consider the short exact sequence of abelian groups:

\[
0 \longrightarrow 2^n \mathbb{Z} \longrightarrow \mathbb{Z} \longrightarrow \mathbb{Z}/2^n \mathbb{Z} \longrightarrow 0,
\]

equipped with standard inclusion homomorphisms on the submodules $2^n \mathbb{Z}$, identity transitions on the constant tower $\mathbb{Z}$, and modular reductions on the residue rings $\mathbb{Z}/2^n \mathbb{Z}$.

Evaluating the projective limits:
1. $\varprojlim 2^n \mathbb{Z} = \bigcap_{n \ge 1} 2^n \mathbb{Z} = \{0\}$.
2. The constant tower $\{\mathbb{Z}, \operatorname{id}\}$ satisfies the Mittag–Leffler condition (its transition images are identically $\mathbb{Z}$), hence $\varprojlim \mathbb{Z} = \mathbb{Z}$ and $R^1 \varprojlim \mathbb{Z} = 0$.
3. $\varprojlim \mathbb{Z}/2^n \mathbb{Z} = \mathbb{Z}_2$ (the ring of $2$-adic integers).

Substituting these evaluations into the six-term derived limit exact sequence yields:

\[
0 \longrightarrow 0 \longrightarrow \mathbb{Z} \xrightarrow{\;\eta\;} \mathbb{Z}_2 \xrightarrow{\;\delta\;} R^1 \varprojlim (2^n \mathbb{Z}) \longrightarrow 0.
\]

Consequently, as abelian groups:

\[
R^1 \varprojlim (2^n \mathbb{Z}) \cong \mathbb{Z}_2 / \mathbb{Z}.
\]

The connecting homomorphism $\delta: \mathbb{Z}_2 \to R^1 \varprojlim (2^n \mathbb{Z})$ is the canonical quotient projection modulo the embedded integers $\eta(\mathbb{Z})$.

In our arithmetic system, the unique $2$-adic solution $x_\infty = -1/3 \in \mathbb{Z}_2$ does not lie in the image of $\mathbb{Z}$. Therefore:

\[
\delta(x_\infty) = [-1/3] \neq 0 \in R^1 \varprojlim (2^n \mathbb{Z}).
\]

Thus, on the cited classical sequence, the completion residual $\hat{r} \notin \operatorname{im}(\eta)$ and the class $\delta(x_\infty) \neq 0$ are the same reading of $-1/3 \notin \mathbb{Z}$. This deposit's Lean file does not construct $\mathbb{Z}_2$. Remark 4.5 records the separate rational-arithmetic witness $3\omega = 0$, $\omega \neq 0$, and $2\omega \neq 0$ for $\omega = [-1/3]$ in $\mathbb{Q}/\mathbb{Z}$. That witness is not a classification of $\mathbb{Z}_2/\mathbb{Z}$, and it is not extended to the finite Heisenberg or branching examples.

At the level of finite representatives, the chosen stage solutions $(x_n)_{n \ge 1}$ satisfy the step discrepancies:
\[
x_n - x_{n+1} = (-2)^n \in 2^n \mathbb{Z}.
\]
If these step discrepancies were trivialized by compatible kernel corrections $k_n \in 2^n \mathbb{Z}$, the corrected sequence $x_n' = x_n - k_n$ would stabilize to a single integer $x \in \mathbb{Z}$ satisfying $3x + 1 \equiv 0 \pmod{2^n}$ for all $n \ge 1$, which is ruled out by Theorem 4.1.

*Note on quotient topology:* The isomorphism $R^1 \varprojlim (2^n \mathbb{Z}) \cong \mathbb{Z}_2 / \mathbb{Z}$ is an algebraic group isomorphism. Because $\mathbb{Z}$ is dense in $\mathbb{Z}_2$ under the $2$-adic metric, the quotient does not carry a Hausdorff metric; non-zero cosets admit representatives arbitrarily close to $0$ in metric distance. This separation reinforces Criterion 5.1: finite-stage or metric proximity cannot substitute for exact reflection descent into the original operational carrier.

---

### References

1. Carroll, J. H. *Local Green, Global Red I: Evaluated Path Kernels for Composed Agent Reliability.* Zenodo preprint, 2026. DOI: <https://doi.org/10.5281/zenodo.22881911>.
2. Carroll, J. H. *Local Green, Global Red II: Organizational Evaluator Gluing.* Zenodo preprint, 2026. DOI: <https://doi.org/10.5281/zenodo.22882042>.
3. Carroll, J. H. *Local Green, Global Red III: A finite evaluator overlay across six system roles.* Zenodo preprint, 2026.
4. Carroll, J. H. *Local Green, Global Red V: Linear Observation Blind Spots and Kernel Intersections.* Zenodo preprint, 2026.
5. Carroll, J. H. *Local Green, Global Red VI: Nonlinear Aggregation and Adjoint Probing.* Zenodo preprint, 2026.
6. The Stacks Project Authors. *Tag 086J: Inverse limits of finite nonempty sets.* <https://stacks.math.columbia.edu/tag/086J>.
7. The Stacks Project Authors. *Tag 07KV: Derived inverse limits and the Mittag–Leffler condition.* <https://stacks.math.columbia.edu/tag/07KV>.
8. The Stacks Project Authors. *Tag 0597: Mittag–Leffler systems of sets.* <https://stacks.math.columbia.edu/tag/0597>.
9. Koblitz, N. *p-adic Numbers, p-adic Analysis, and Zeta-Functions.* Graduate Texts in Mathematics, vol. 58, Springer, 1984.
10. Weibel, C. A. *An Introduction to Homological Algebra.* Cambridge Studies in Advanced Mathematics, vol. 38, Cambridge University Press, 1994.

<a name="volume-v"></a>

## Volume V — Detection and Recovery in Finite Linear Evaluation Models

**Author:** Jeremy H. Carroll

### Abstract

Consider a finite system of sites connected by directed interfaces. Each interface carries a non-expansive linear translation, and each evaluator observes a subset of interface defects through non-expansive linear measurements. We establish four principal conclusions. First, every evaluator score is bounded above by the total defect mass. Second, all evaluators score zero exactly when every interface defect lies in the joint kernel of that interface's watchers. Third, complete interface coverage does not ensure soundness: an explicit construction with three component sites, three overlap sites, six interfaces, and three evaluators has an identically zero score vector while its total defect mass can equal any prescribed $R > 0$. Consequently, no finite-valued function of the maximum evaluator score can uniformly upper-bound the true defect on this system. Fourth, trivial joint kernels at every interface are sufficient but not necessary for soundness, because coupling among realizable interface defects can eliminate otherwise invisible directions. The finite-dimensional quantitative recovery bound is proved in prose by compactness. Lean 4 formalizes the specified abstract observer statements and edge-level identities; rational repair identities include squared Euclidean quantities, while the real infima and square roots are established by the written proofs. The results apply only when a concrete evaluation system instantiates the stated finite linear model.

**Series:** `001_finite_obstruction_calculus / 001_local_green_global_red_foundational_series / lggr_v_local_green_global_red`  
**Paper ID:** `lggr_v_local_green_global_red`  
**Date:** 2026-10-15  
**Version:** 1.3.2  
**Claim Ledger:** [Volume V](paper_claim_ledger.md#volume-v)  
**Change Log:** [Volume V](paper_change_log.md#volume-v)  
**License:** CC-BY-4.0

---

### Why this matters

A dashboard can test every interface and still miss inconsistency if its measurements discard the relevant directions. This note makes that observation precise in a finite linear model. A fixed covered system admits assignments with the same all-zero score vector and arbitrarily large hidden defect mass.

Soundness depends on whether any nonzero realizable defect is invisible to all measurements. The note also gives a coupled system in which individually incomplete measurements jointly rule out hidden defects. Applications must specify the linear model and measurements to which these results are being applied.

### 1. The objects

Let $X$ and $E$ be finite sets of sites and interfaces, and let $A$ be a finite nonempty set of evaluators. Here “finite” refers to these index sets. The state spaces are real normed vector spaces; they need not be finite-dimensional unless explicitly stated. Assignments are unrestricted unless a state bound is specified.

* A finite set of **sites** and a finite set of directed **interfaces** between them. Each site $x$ carries a real normed vector space $F(x)$ (its state space), and each interface $e$ from site $a$ to site $b$ carries a linear map $r_e : F(b)\to F(a)$ with $\lVert r_e v\rVert\le\lVert v\rVert$ (a lossy translation of $b$'s state into $a$'s terms).
* An **assignment** $s$ gives each site a state $s(x)\in F(x)$. The **defect** of $s$ at interface $e=(a,b)$ is
  $$\Delta(s)_e := r_e\,s(b) - s(a) \in F(a),$$
  the disagreement between what $b$ claims (translated) and what $a$ holds. The **global inconsistency** is the total defect mass
  $$I(s) := \sum_e \lVert\Delta(s)_e\rVert .$$
  $I(s)=0$ means the assignment is globally consistent ("Global Green"); $I(s)>0$ is "Global Red".
  If site states are bounded by $\lVert s(x)\rVert \le B$, then because translations are contractive ($\lVert r_e v\rVert\le\lVert v\rVert$), each defect satisfies $\lVert\Delta(s)_e\rVert \le \lVert r_e s(b)\rVert + \lVert s(a)\rVert \le 2B$, yielding the contractivity bound
  $$I(s) \le 2B |E|.$$
  In particular, producing arbitrarily large global inconsistency requires an unbounded family of assignments.
* An evaluator $\alpha \in A$ is a pair: a set $E^\alpha \subseteq E$ of interfaces it watches, and for each watched interface a linear measurement $q_e^\alpha : F(a)\to V_e^\alpha$ into some normed space, with $\lVert q_e^\alpha v\rVert\le\lVert v\rVert$ (measurements do not amplify). Its **score** is
  $$J^\alpha(s) := \sum_{e\in E^\alpha}\bigl\lVert q_e^\alpha(\Delta(s)_e)\bigr\rVert .$$
  $J^\alpha(s)=0$ is "Local Green" for $\alpha$; the family is **All-Green** when every evaluator scores zero.
* The **blind spot** of interface $e$ is the set $K_e$ of defect values that *every* watcher of $e$ measures as zero (the intersection of the measurements' kernels). An unwatched interface's blind spot is everything.

That is the entire setup. An application of this note must name its sites, interfaces, state spaces, translation maps, evaluators, and measurements; if it cannot, the theorems below say nothing about it.

### 2. Monitoring is one-way

**Theorem 1 (evaluators cannot create inconsistency).** For every assignment $s$ and every evaluator $\alpha$: $J^\alpha(s)\le I(s)$. In particular, a globally consistent system makes every evaluator report green.

*Proof sketch.* Each measured term is at most the true term because measurements do not amplify; then a sum over some interfaces is at most the sum over all. $\blacksquare$

The useful direction would be the converse — do green evaluators certify a consistent system? Everything below is about exactly when that converse holds.

### 3. The exact mechanism of false green

**Theorem 2 (All-Green, characterized).** The family is All-Green at $s$ **if and only if** at every interface, the defect lies in that interface's blind spot: $\Delta(s)_e\in K_e$ for all $e$.

*Proof.* Each score is a finite sum of nonnegative terms, so it vanishes exactly when every measured term vanishes. Since measurement codomains are normed spaces, a measured term has zero norm exactly when its measured vector is zero. Requiring this for every evaluator is precisely $\Delta(s)_e\in K_e$ for every interface. The unwatched case imposes no condition. $\blacksquare$

So "all evaluators green" does not, without further assumptions, imply no defect; it means "no defect *outside the blind spots*". Whether that is reassuring depends entirely on the blind spots, which brings us to:

**Theorem 3 (false green with full coverage, at any severity).** There is an explicit system — three component sites $u_0, u_1, u_2$ and three overlap sites $x_{01}, x_{12}, x_{20}$ (six sites total) connected by six directed interfaces $e_{01}^0 = (x_{01}, u_0)$, $e_{01}^1 = (x_{01}, u_1)$, $e_{12}^1 = (x_{12}, u_1)$, $e_{12}^2 = (x_{12}, u_2)$, $e_{20}^2 = (x_{20}, u_2)$, and $e_{20}^0 = (x_{20}, u_0)$, state spaces $\mathbb R^3$ with the $\ell^1$ norm, identity translations $r_e = I_3$ — and three evaluators $\alpha \in \{0, 1, 2\}$ that jointly watch *every* interface, such that for every number $R>0$ there is an assignment $s_R$ with:

* every evaluator scores exactly zero (All-Green), and
* $I(s_R) = R$.

The six-site construction is explicit: for any amplitude $\lambda \in \mathbb R$, define the assignment $s^{(\lambda)}$ by setting $s^{(\lambda)}(u_i) = \lambda e_i$ for each component site $i \in \{0, 1, 2\}$, where $e_i$ is the standard basis vector in $\mathbb R^3$, and $s^{(\lambda)}(x_{ij}) = 0$ on all overlap sites. On each interface into component site $u_i$, the defect is $\Delta(s^{(\lambda)})_e = r_e s^{(\lambda)}(u_i) - s^{(\lambda)}(x_{ij}) = \lambda e_i$. Evaluator $i \in \{0, 1, 2\}$ watches the two interfaces incident to component site $u_i$ via the measurement $q^i$ that deletes coordinate $i$. Because the defects at those interfaces point precisely along coordinate $i$, each evaluator measures zero: $J^i(s^{(\lambda)}) = 0$. The global inconsistency is
$$I(s^{(\lambda)}) = \sum_{e} \lVert\Delta(s^{(\lambda)})_e\rVert_1 = 6 \lVert\lambda e_i\rVert_1 = 6 |\lambda|.$$
Setting $s_R := s^{(R/6)}$ gives the severity-indexed assignment with $I(s_R) = 6(R/6) = R$ and All-Green score vector $(0, 0, 0)$.

*Why this construction uses overlap sites (not a minimality claim).* On a literal bidirected three-site triangle without overlap sites, interfaces between sites $u$ and $v$ in opposite directions have defects $s(v) - s(u) = -(s(u) - s(v))$. Opposite defects are negatives of each other; requiring them to lie along different coordinate axes forces them to vanish. Introducing the three overlap sites $x_{ij}$ with $s(x_{ij}) = 0$ decouples the interfaces. Setting the overlap states to zero makes both interfaces at component $u_i$ carry the same defect $\lambda e_i$. This realizes the required hidden directions without the opposite-edge constraint of the literal bidirected triangle; it does not make all six defects independent. Six sites are used for this construction, with no minimality claim.

**Theorem 4 (no recovery function).** Over the fixed system of Theorem 3, there is **no finite-valued function** $f : \mathbb{R}_{\ge 0} \to \mathbb{R}_{\ge 0}$ with
$$I(s)\ \le\ f\Bigl(\max_\alpha J^\alpha(s)\Bigr)\quad\text{for all assignments }s ;$$
and in the stronger **joint** form, no finite-valued function $F : \mathbb{R}_{\ge 0}^3 \to \mathbb{R}_{\ge 0}$ of the full score vector with
$$I(s)\ \le\ F\bigl(J^0(s),\,J^1(s),\,J^2(s)\bigr)\quad\text{for all assignments }s .$$
The finite-valued qualification excludes the vacuous extended-real bound $F\equiv+\infty$. Every fixed finite rescaling of the zero score vector still leaves that vector compatible with arbitrarily large hidden defect mass. This conclusion uses unrestricted assignments; on a state-bounded family, the bound $I(s)\le 2B|E|$ from §1 remains available. Aggregating, weighting, or post-processing that vector cannot manufacture a finite uniform upper bound.

*Proof.* Suppose such a function $f$ (or $F$) exists. Evaluating the bound on the family of assignments $s_R$ from Theorem 3 with $R > 0$, we have $J^\alpha(s_R) = 0$ for all $\alpha \in \{0, 1, 2\}$, so $\max_\alpha J^\alpha(s_R) = 0$ and the score vector is $(0, 0, 0)$. The bound requires $R = I(s_R) \le f(0)$ (or $R \le F(0, 0, 0)$) for every $R > 0$. Taking $R = f(0) + 1$ (or $F(0, 0, 0) + 1$) produces an immediate contradiction since $f(0) < \infty$. $\blacksquare$

### 4. What actually restores soundness — and what does not

For an interface $e=(a(e),b(e))$, define the assignment and defect spaces by
$$C^0:=\prod_{x\in X}F(x),\qquad
C^1:=\prod_{e\in E}F(a(e)).$$
The linear defect operator $D: C^0\to C^1$ is
$$(Ds)_e=r_e s(b(e))-s(a(e)).$$
Equip $C^1$ with the sum norm
$$\lVert\omega\rVert_{1,E}:=\sum_{e\in E}\lVert\omega_e\rVert_{F(a(e))}.$$
Thus $I(s)=\lVert Ds\rVert_{1,E}$. Write $K:=\prod_{e\in E}K_e$.

**Soundness Criterion.** All-Green implies $I(s)=0$ for every assignment $s\in C^0$ if and only if
$$\operatorname{im}D\cap K=\{0\}.$$

*Proof.* By Theorem 2, All-Green is equivalent to $Ds\in K$. Every such defect also belongs to $\operatorname{im}D$, and $I(s)=0$ exactly when $Ds=0$. Thus soundness says that $\operatorname{im}D\cap K$ contains no nonzero vector. Both spaces contain zero, giving the stated equality. $\blacksquare$

The criterion concerns realizable defects. The sufficient condition in Theorem 5 makes all ambient blind spots trivial; Theorem 6 shows how coupling can give soundness without that stronger condition. The relation to the formalization's seminormed hypotheses is recorded in §6.

Let $Q$ stack all the individual linear measurements of defect cochains. Then $\ker Q=K$, and the soundness criterion is injectivity of $Q$ on $\operatorname{im}D$. This is the familiar null-space criterion for linear observation; compare [2]. The present note expresses it for composed interface evaluation, gives explicit covered and coupled examples, and supplies accompanying formal proof artifacts.

**Theorem 5 (a sufficient condition).** If every interface is watched and every interface's blind spot is trivial ($K_e=\{0\}$ — the watchers of each interface *jointly* separate all states, though no single watcher need do so), then All-Green implies $I(s)=0$.

This corresponds to the special case where the ambient product $\prod_e K_e = \{0\}$ is trivial, so its intersection with $\operatorname{im} D$ is automatically $\{0\}$ regardless of the system's coupling.

**Theorem 6 (the condition is not necessary).** Trivial blind spots are not required for soundness. There is a second explicit system — one shared site under two others, with *zero maps* as translations, so that both interface defects are forced to be the same vector $v \in \mathbb R^2$ — monitored by two evaluators with coordinate projections $q^0(v) = v_1$ and $q^1(v) = v_2$ (whose blind spots are the coordinate axes $K_0 = \{0\} \times \mathbb R$ and $K_1 = \mathbb R \times \{0\}$). Each evaluator has a full line as its blind spot, yet All-Green still forces $I(s)=0$: the shared defect $v$ must satisfy $q^0(v) = v_1 = 0$ and $q^1(v) = v_2 = 0$, forcing $v = (0, 0) = 0$. Here $\prod_e K_e \ne \{0\}$, but structural *coupling* ensures $\operatorname{im} D \cap \prod_e K_e = \{0\}$. Coupling between interfaces can compensate for individual blindness.

*Proof.* Let every site carry $\mathbb R^2$ with its $\ell^1$ norm. Take sites $\{a_0,a_1,b\}$, interfaces $e_i=(b,a_i)$, and zero translations. For every assignment $s$, both interface defects equal $-s(b)$, independently of $s(a_0)$ and $s(a_1)$. Evaluator 0 watches $e_0$ and measures the first coordinate; evaluator 1 watches $e_1$ and measures the second. Their blind spots are respectively $\{0\}\times\mathbb R$ and $\mathbb R\times\{0\}$, so both are nontrivial and every interface is watched. If both scores vanish, both coordinates of $s(b)$ vanish. Hence both defects vanish and $I(s)=0$. This demonstrates soundness despite nontrivial blind spots on both interfaces. $\blacksquare$

The design consequence cuts both ways. A family failing the Theorem 5 condition is not automatically unsound — but proving it sound then requires an argument about the specific coupling, and Theorem 3 shows what happens when nobody makes that argument.

**Remark (Raw inconsistency and distance to the repair image).** The raw inconsistency is $I(s)=\lVert Ds\rVert_{1,E}$. For an arbitrary defect cochain $\omega\in C^1$, define its distance to the image of the allowed repair operator by
$$\Phi(\omega):=\inf_{t\in C^0}\lVert\omega-Dt\rVert_{1,E},$$
the infimal residual under adjustments of site states $t$. Exactness means $\omega\in\operatorname{im}D$ and implies $\Phi(\omega)=0$. The converse requires closedness of the image in the chosen norm; it holds for the finite-dimensional diagonal image in the example below but is not asserted for arbitrary normed fibers. A positive value of $\Phi$ excludes even approximation by repairs.

**Proposition (finite-dimensional quantitative recovery; proved in prose).** If the realizable defect space $Y=\operatorname{im}D$ is finite-dimensional and soundness holds, there is a constant $C>0$, depending on the fixed system and measurements, such that
$$I(s)\le C\max_{\alpha\in A}J^\alpha(s)\quad\text{for all }s\in C^0.$$
*Proof.* Put
$$p(\omega):=\max_{\alpha\in A}\sum_{e\in E^\alpha}\lVert q_e^\alpha(\omega_e)\rVert.$$
If $Y\ne\{0\}$, the continuous function $p$ is positive on the compact unit sphere of $Y$, so its minimum $m$ there is positive. Homogeneity gives $\lVert\omega\rVert_{1,E}\le p(\omega)/m$ on $Y$; take $C=1/m$. If $Y=\{0\}$, the bound is immediate, for example with $C=1$. $\blacksquare$

This is a proved finite-dimensional result, not Lean-mechanized in this deposit. The expression $\inf_{s:I(s)=1}\max_\alpha J^\alpha(s)$ is used only when $Y\ne\{0\}$; otherwise its constraint set is empty. The floating-point helper `compute_recovery_constant` instead uses ambient edgewise injectivity, singular values, and norm-conversion factors. It need not detect recovery supplied only by coupling and does not compute this compact-sphere optimum.

Crucially, these represent two entirely distinct failure modes:

1. **Raw Inconsistency / False Green:** The three-patch witness of Theorem 3 has $I(s_R) = R > 0$, but because its defect is generated by an actual section $s_R$, $\Delta(s_R) \in \operatorname{im} D$, and hence $\Phi(\Delta(s_R)) = 0$ by definition.
2. **Quotient Inconsistency / Non-Exact Defect:** On the coupled system of Theorem 6 with scalar states, the defect operator $Ds = (-\alpha, -\alpha)$ has diagonal image $\operatorname{im} D = \{(-\alpha, -\alpha) : \alpha \in \mathbb R\}$. The test cochain $\omega = (1, -1)$ cannot arise as $\Delta(s)$ for any section at all: $\omega \notin \operatorname{im} D$. For this cochain,
$$\Phi(\omega)\ =\ \inf_{\alpha \in \mathbb R} \bigl(|1 + \alpha| + |-1 + \alpha|\bigr)\ =\ 2\ >\ 0,$$
Indeed, for every real $\alpha$,
$$|1+\alpha|+|\alpha-1|\ge |(1+\alpha)-(\alpha-1)|=2,$$
and $\alpha=0$ attains two (machine-checked by `repair_mass_ge_two`, `repair_mass_attained`, and `omega_not_exact`).

**Lemma (Infimal Minkowski repair distances).** Let the scalar coupled repair image be $\{(-\alpha,-\alpha):\alpha\in\mathbb R\}$ and let $\omega=(1,-1)$. The residual is $r(\alpha)=(1+\alpha,\alpha-1)$. For $p\in\{1,2,\infty\}$ set
$$\Phi_p(\omega)=\inf_{\alpha\in\mathbb R}\|r(\alpha)\|_p.$$
Then $\Phi_1(\omega)=2$, $\Phi_2(\omega)=\sqrt{2}$, and $\Phi_\infty(\omega)=1$. The value $2$ is attained at every $\alpha\in[-1,1]$. The values $\sqrt{2}$ and $1$ are attained only at $\alpha=0$.

*Proof.* For $\alpha\in[-1,1]$ one has $1+\alpha\ge 0$ and $1-\alpha\ge 0$, so
$$\|r(\alpha)\|_1=(1+\alpha)+(1-\alpha)=2.$$
For $\alpha>1$ the sum is $2\alpha>2$. For $\alpha<-1$ the sum is $-2\alpha>2$. Thus the infimum is $2$, attained exactly on $[-1,1]$. The inequality $\ge 2$ is the comparison already used for $\Phi$; the attainment set is new.

Next,
$$\|r(\alpha)\|_2^2=(1+\alpha)^2+(\alpha-1)^2=2\alpha^2+2=2(\alpha^2+1)\ge 2,$$
with equality if and only if $\alpha=0$. The square root is increasing on $[0,\infty)$, so
$$\|r(\alpha)\|_2=\sqrt{2}\,\sqrt{\alpha^2+1}\ge\sqrt{2},$$
with equality only at $\alpha=0$.

If $\alpha\ge 0$, then $\|r(\alpha)\|_\infty\ge|1+\alpha|=1+\alpha\ge 1$, so equality forces $\alpha=0$. If $\alpha\le 0$, then $\|r(\alpha)\|_\infty\ge|\alpha-1|=1-\alpha\ge 1$, so equality forces $\alpha=0$. At $\alpha=0$, $\|r(0)\|_\infty=\max(1,1)=1$.

The chain $1\le\sqrt{2}\le 2$ is therefore the chain of these three infima. Evaluating the three norms only at $\alpha=0$ gives upper bounds on the infima. The matching lower bounds are the three calculations above. The $\ell^1$ identity and the squared $\ell^2$ identity are rational. The symbol $\sqrt{2}$ names the positive square root of the proved square $2$; the real square-root conclusion is proved above and has no separate Lean declaration here. $\blacksquare$

The lemma is one cochain and one diagonal repair line. The next lemma keeps that image and replaces the single residual by the residual of an arbitrary scalar pair. Neither lemma computes a quotient distance for a general norm or a non-diagonal image. The rational content — the $\ell^1$ attainment interval, the squared Euclidean identity and its unique minimizer, and the $\ell^\infty$ identity — is `MinkowskiRepair.r2_l1_iff`, `MinkowskiRepair.r2_l2_sq_iff`, and `MinkowskiRepair.r2_linf_iff` in `lean4/LGGR/RationalProjections.lean`. `quotient_attained_minkowski_chain` still evaluates the three norms only at $\alpha=0$ and does not prove these infima. The positive square roots name the proved squares. The pointwise comparison $\|r(\alpha)\|_\infty\le\|r(\alpha)\|_2\le\|r(\alpha)\|_1$ does not by itself name the infima. No dashboard margin, sheaf, or observation map is added.

**Lemma (Minkowski distances of a stated scalar cochain).** Let the scalar coupled repair image remain $\{(-\alpha,-\alpha):\alpha\in\mathbb R\}$. Let $\omega=(a,b)$ with $a,b\in\mathbb R$, and let the residual be $r(\alpha)=(a+\alpha,\,b+\alpha)$. For $p\in\{1,2,\infty\}$ set
$$\Phi_p(\omega)=\inf_{\alpha\in\mathbb R}\|r(\alpha)\|_p.$$
Then
$$\Phi_1(\omega)=|a-b|,\qquad\Phi_2(\omega)=\frac{|a-b|}{\sqrt{2}},\qquad\Phi_\infty(\omega)=\frac{|a-b|}{2}.$$
Let $m=\min(a,b)$ and $M=\max(a,b)$. The value $|a-b|$ is attained at every $\alpha\in[-M,-m]$. The values $|a-b|/\sqrt{2}$ and $|a-b|/2$ are attained only at $\alpha=-(a+b)/2$. In particular $\Phi_p(\omega)=0$ if and only if $a=b$, in which case the only attaining repair is $\alpha=-a$ and $\omega$ lies on the repair image. The pair $(a,b)=(1,-1)$ is the preceding lemma.

Evaluating the three norms at the zero repair $\alpha=0$ produces $\|(a,b)\|_p$. Each such number is only an upper bound on $\Phi_p(\omega)$. It equals $\Phi_1(\omega)$ if and only if $ab\le 0$, and it equals $\Phi_2(\omega)$ or $\Phi_\infty(\omega)$ if and only if $b=-a$.

*Proof.* For the $\ell^1$ norm and every real $\alpha$,
$$|a+\alpha|+|b+\alpha|\ge|(a+\alpha)-(b+\alpha)|=|a-b|.$$
Set $t=-\alpha$. If $m\le t\le M$, then $t$ lies between $a$ and $b$, so the sum equals $|a-b|$. If $t>M$, then $t>a$ and $t>b$, and
$$|a-t|+|b-t|=2t-(a+b)=|a-b|+2(t-M),$$
using $a+b=m+M$ and $|a-b|=M-m$. If $t<m$, the same expansion gives $|a-b|+2(m-t)$. Thus the infimum is $|a-b|$, attained exactly for $t\in[m,M]$, that is for $\alpha\in[-M,-m]$.

For the Euclidean norm,
$$\|r(\alpha)\|_2^2=(a+\alpha)^2+(b+\alpha)^2=2\alpha^2+2(a+b)\alpha+a^2+b^2=2\left(\alpha+\frac{a+b}{2}\right)^2-\frac{(a+b)^2}{2}+a^2+b^2.$$
The constant term equals $(a-b)^2/2$, because
$$-\frac{(a+b)^2}{2}+a^2+b^2=\frac{-(a^2+2ab+b^2)+2a^2+2b^2}{2}=\frac{(a-b)^2}{2}.$$
Hence
$$\|r(\alpha)\|_2^2=2\left(\alpha+\frac{a+b}{2}\right)^2+\frac{(a-b)^2}{2}.$$
The squared shift is nonnegative and vanishes only at $\alpha=-(a+b)/2$. The square root is increasing on $[0,\infty)$, so
$$\|r(\alpha)\|_2\ge\frac{|a-b|}{\sqrt{2}},$$
with equality only at that repair.

For the supremum norm, set $\delta=|a-b|/2$. Then
$$\max(|a-t|,|b-t|)\ge\frac{|a-t|+|b-t|}{2}\ge\delta.$$
At $t=(a+b)/2$ both absolute values equal $\delta$, so the maximum equals $\delta$. Suppose the maximum equals $\delta$. Then $t$ lies in both $[a-\delta,a+\delta]$ and $[b-\delta,b+\delta]$. If $a\le b$, these intervals are $[a-\delta,(a+b)/2]$ and $[(a+b)/2,b+\delta]$, whose intersection is the singleton $\{(a+b)/2\}$. The case $b\le a$ is symmetric. Hence $\Phi_\infty(\omega)=\delta=|a-b|/2$, attained only at $\alpha=-(a+b)/2$.

The three formulas give the chain $\Phi_\infty(\omega)\le\Phi_2(\omega)\le\Phi_1(\omega)$. They vanish simultaneously exactly when $a=b$.

The zero-repair residual is $r(0)=(a,b)$, so $\|(a,b)\|_p\ge\Phi_p(\omega)$. For $p=1$, the repair $\alpha=0$ lies in $[-M,-m]$ if and only if $m\le 0\le M$, equivalently $ab\le 0$; then $|a|+|b|=|a-b|$. If $ab>0$, then $\alpha=0$ lies outside that interval and $|a|+|b|>|a-b|$. For $p\in\{2,\infty\}$ the only attaining repair is $\alpha=0$ if and only if $a+b=0$. If $a+b\ne 0$, the zero-repair value is strictly larger than the infimum. $\blacksquare$

The lemma is every cochain in $\mathbb R^2$ and the same diagonal repair line. It does not compute a quotient distance for a norm other than $p\in\{1,2,\infty\}$, a non-diagonal image, a third component, or a vector-valued fiber. The rational content is `MinkowskiRepair.diag_l1_iff`, `MinkowskiRepair.diag_l2_sq_iff`, and `MinkowskiRepair.diag_linf_iff` in `lean4/LGGR/RationalProjections.lean`. The symbol $|a-b|/\sqrt{2}$ names the positive square root of the proved square $(a-b)^2/2$. The declaration `quotient_attained_minkowski_chain` still evaluates a residual only at $\alpha=0$, and for a general pair that evaluation is the upper bound above, not the infimum. No dashboard margin, sheaf, or observation map is added. The next lemma leaves this diagonal image and computes the same three distances on one stated non-diagonal line.

**Lemma (Minkowski distances on one non-diagonal line).** Let the repair image be $\{(-\alpha,-2\alpha):\alpha\in\mathbb R\}$, the line through the origin in the direction $(-1,-2)$. It is not the diagonal. Let $\omega=(a,b)$ with $a,b\in\mathbb R$, and let the residual be $r(\alpha)=(a+\alpha,\,b+2\alpha)$. For $p\in\{1,2,\infty\}$ set
$$\Phi_p(\omega)=\inf_{\alpha\in\mathbb R}\|r(\alpha)\|_p.$$
Then
$$\Phi_1(\omega)=\frac{|2a-b|}{2},\qquad\Phi_2(\omega)=\frac{|2a-b|}{\sqrt{5}},\qquad\Phi_\infty(\omega)=\frac{|2a-b|}{3}.$$
The attainment sets are the singletons
$$A_1(\omega)=\left\{-\frac{b}{2}\right\},\qquad A_2(\omega)=\left\{-\frac{a+2b}{5}\right\},\qquad A_\infty(\omega)=\left\{-\frac{a+b}{3}\right\}.$$
Thus $\Phi_1$ is attained only at $\alpha=-b/2$, $\Phi_2$ only at $\alpha=-(a+2b)/5$, and $\Phi_\infty$ only at $\alpha=-(a+b)/3$. The three distances vanish if and only if $b=2a$, in which case $\omega$ lies on the image and the only attaining repair is $\alpha=-a$. The three attainment sets coincide if and only if $b=2a$. Since $2<\sqrt{5}<3$, the coefficients satisfy $1/3<1/\sqrt{5}<1/2$, so $\Phi_\infty(\omega)\le\Phi_2(\omega)\le\Phi_1(\omega)$, and any two of the three distances agree if and only if $b=2a$. The pair $(a,b)=(1,-1)$ gives $\Phi_1=3/2$, $\Phi_2=3/\sqrt{5}$, and $\Phi_\infty=1$, with attainment sets $\{1/2\}$, $\{1/5\}$, and $\{0\}$. Those are not the diagonal values of the preceding lemmas.

Evaluating the three norms at the zero repair $\alpha=0$ produces $\|(a,b)\|_p$. Each such number is only an upper bound on $\Phi_p(\omega)$. It equals $\Phi_1(\omega)$ if and only if $b=0$, it equals $\Phi_2(\omega)$ if and only if $a+2b=0$, and it equals $\Phi_\infty(\omega)$ if and only if $a+b=0$.

*Proof.* For every real $\alpha$,
$$|2a-b|=|2(a+\alpha)-(b+2\alpha)|\le 2|a+\alpha|+|b+2\alpha|\le 2\bigl(|a+\alpha|+|b+2\alpha|\bigr).$$
The second inequality is an equality if and only if $b+2\alpha=0$. When $b+2\alpha=0$, the first inequality is an equality for every $a$. Thus
$$\|r(\alpha)\|_1\ge\frac{|2a-b|}{2},$$
with equality only at $\alpha=-b/2$. At that repair the residual is $(a-b/2,\,0)$, whose $\ell^1$ norm is $|2a-b|/2$.

For the Euclidean norm,
$$\|r(\alpha)\|_2^2=(a+\alpha)^2+(b+2\alpha)^2=5\alpha^2+2(a+2b)\alpha+a^2+b^2=5\left(\alpha+\frac{a+2b}{5}\right)^2-\frac{(a+2b)^2}{5}+a^2+b^2.$$
The constant term equals $(2a-b)^2/5$, because
$$-\frac{(a+2b)^2}{5}+a^2+b^2=\frac{-(a^2+4ab+4b^2)+5a^2+5b^2}{5}=\frac{4a^2-4ab+b^2}{5}=\frac{(2a-b)^2}{5}.$$
Hence
$$\|r(\alpha)\|_2^2=5\left(\alpha+\frac{a+2b}{5}\right)^2+\frac{(2a-b)^2}{5}.$$
The squared shift is nonnegative and vanishes only at $\alpha=-(a+2b)/5$. The square root is increasing on $[0,\infty)$, so
$$\|r(\alpha)\|_2\ge\frac{|2a-b|}{\sqrt{5}},$$
with equality only at that repair.

For the supremum norm, set $\delta=|2a-b|/3$. The same linear combination gives
$$|2a-b|\le 2|a+\alpha|+|b+2\alpha|\le 3\max\bigl(|a+\alpha|,|b+2\alpha|\bigr),$$
so $\|r(\alpha)\|_\infty\ge\delta$. At $\alpha=-(a+b)/3$,
$$a+\alpha=\frac{2a-b}{3},\qquad b+2\alpha=-\frac{2a-b}{3},$$
and the maximum equals $\delta$. Suppose the maximum equals $\delta$. Then both inequalities above are equalities, so $|a+\alpha|=|b+2\alpha|=\delta$ and $|2x+y|=2|x|+|y|$ for $x=a+\alpha$ and $y=-(b+2\alpha)$. For real numbers, $|u+v|=|u|+|v|$ if and only if $uv\ge 0$. Taking $u=2x$ and $v=y$ gives $xy\ge 0$, hence $(a+\alpha)(b+2\alpha)\le 0$. Two real numbers of equal absolute value whose product is at most zero are negatives of each other, so $a+\alpha=-(b+2\alpha)$, that is $\alpha=-(a+b)/3$. Thus $\Phi_\infty(\omega)=\delta$, attained only at that repair.

Since $2<\sqrt{5}<3$, the coefficients $1/3$, $1/\sqrt{5}$, and $1/2$ are strictly ordered. The three formulas therefore give $\Phi_\infty(\omega)\le\Phi_2(\omega)\le\Phi_1(\omega)$, and any two of the distances agree if and only if $b=2a$. They vanish simultaneously exactly when $b=2a$. In that case each stated attainment point equals $-a$, and $r(-a)=(0,0)$. Conversely, if the three singletons are equal, then $-b/2=-(a+b)/3$, so $b=2a$.

The zero-repair residual is $r(0)=(a,b)$, so $\|(a,b)\|_p\ge\Phi_p(\omega)$. Each infimum is attained at exactly one repair, so equality holds if and only if that repair is $\alpha=0$. For $p=1$ this says $b=0$. For $p=2$ it says $a+2b=0$. For $p=\infty$ it says $a+b=0$. If the corresponding linear condition fails, the zero-repair value is strictly larger than the infimum. $\blacksquare$

The lemma is every cochain in $\mathbb R^2$ and this one line. The line is not the image of the scalar coupled operator. The lemma does not compute a quotient distance for a norm other than $p\in\{1,2,\infty\}$, a second direction, a third component, or a vector-valued fiber. The rational content is `MinkowskiRepair.skew_l1_iff`, `MinkowskiRepair.skew_l2_sq_iff`, and `MinkowskiRepair.skew_linf_iff` in `lean4/LGGR/RationalProjections.lean`. The symbol $|2a-b|/\sqrt{5}$ names the positive square root of the proved square $(2a-b)^2/5$. The declaration `quotient_attained_minkowski_chain` still evaluates a diagonal residual only at $\alpha=0$. No dashboard margin, sheaf, or observation map is added.

For the companion discussion, see §7.4.12 of the anchor manuscript, in the v6.3 release cited as [1]. False green (Theorem 3) and irreparable red reflect distinct structural failures: raw inconsistency in the presence of unobserved directions versus unreachability in the quotient geometry. Raw section defects belong to $\operatorname{im}D$; a positive quotient distance instead identifies a cochain that remains separated from that fixed repair image. Changing the allowed repair operator is a different problem.

### 5. What this note does *not* claim

* Nothing here is about any particular AI system, evaluation suite, or organization. The theorems constrain the *shape* of composed evaluation; whether a real evaluation stack instantiates the setup — and with which kernels — is an empirical modeling question each application must answer and document.
* The results are worst-case and exact, not average-case or statistical. They show green scores *can* be uninformative, and exactly when; they do not show any particular green dashboard *is*.
* No result here authorizes or forbids any action. A theorem about evaluator blind spots is an input to judgment, not a substitute for it.
* The severity number $I(s)$ is one declared diagnostic (a sum of interface norms). Other diagnostics make other choices; the companion anchor paper [1] states the axioms under which this additive form is forced.

### 6. The machine-checked evidence

[ObserverVisibility](lean4/LGGR/ObserverVisibility.lean) checks the observer statements, and [RationalProjections](lean4/LGGR/RationalProjections.lean) checks the explicit rational repair calculations. See the [claim ledger](paper_claim_ledger.md#volume-v) for the Mathlib build command and scope. The graph realization remains a separate argument in §3.

All declarations below have the prefix `ObserverVisibility.`. Where a subnamespace is specified, append it before the declaration name.

**Theorem 1**

- `tally_le_rawNorm`
- `localGreen_of_globalGreen`

**Theorem 2**

- `allGreen_iff_kernel`

**Master Soundness Criterion**

- `master_soundness_iff`

**Theorem 3 — subnamespace `ThreePatch`**

- `three_patch_witness`
- `rawNorm_scaled`
- `scaledDefect_is_section_defect`

**Theorem 4 — subnamespace `ThreePatch`**

- Maximum-score form: `no_recovery_modulus`
- Full-score-vector form: `vector_no_recovery_modulus`

**Theorem 5**

- `rawNorm_eq_zero_of_allGreen`
- Coverage consequence: `coverage_of_jointTrivial`

**Theorem 6 — subnamespace `Coupled`**

- `full_coverage`
- `joint_kernel_nontrivial`
- `allGreen_forces_zero`

**Quotient-distance remark — subnamespace `QuotientWitness`**

- `repair_mass_ge_two`
- `repair_mass_attained`
- `omega_not_exact`

**Repair lemmas — namespace `MinkowskiRepair` in `RationalProjections.lean`**

- Diagonal repair: `diag_l1_iff`, `diag_l2_sq_iff`, `diag_linf_iff`.
- The pair $(1,-1)$: `r2_l1_iff`, `r2_l2_sq_iff`, `r2_linf_iff`.
- Skew repair: `skew_l1_iff`, `skew_l2_sq_iff`, `skew_linf_iff`, `skew_pair_values`.
- Zero-repair, vanishing, and coincident-attainment identities: `diag_zero_l1_iff`, `diag_zero_l2_iff`, `diag_zero_linf_iff`, `diag_vanish_iff`, `skew_vanish_iff`, `skew_points_coincide_iff`, `skew_zero_l1_iff`, `skew_zero_l2_iff`, `skew_zero_linf_iff`.

These 19 reported declarations are over `Rat`. Euclidean identities concern squares. The real-valued infimum and square-root statements in §4 are proved in prose. The finite-dimensional recovery proposition also has a written proof and no Lean declaration here.

The `CycleBlindSpot`, `Redundancy`, `NonlinearEvaluation`, and `MinkowskiQuotient` developments in `ObserverVisibility.lean` are supplementary. Their historical labels “Theorem 7”, “Theorem 7-prime”, and “Redundancy Corollary” do not refer to numbered results in this manuscript, whose numbered theorems are 1–6. They remain available without enlarging the current paper's claims.

Theorems 1, 2, and 5 are proved over arbitrary finite interface sets, seminormed state spaces, and contractive measurements. The Master Soundness Criterion additionally assumes `hnorm_zero` on the supplied realizable set; for arbitrary cochain subsets $S$ it establishes $S \cap K \subseteq \{0\}$, and its intersection-equals-singleton form $S \cap K = \{0\}$ uses $0 \in S$ (such as $S = \operatorname{im} D$). Theorems 3, 4, and 6 are the explicit finite systems described, with their exact constants. For Theorem 3, the Lean declarations cover the edge-level defect calculations described below. The six-site graph realization follows from the explicit assignment and calculation in §3. The exact Python replay checks the resulting edge-cochain arithmetic; it does not independently reconstruct the graph incidence operator.

*Formalization boundary for Theorem 3.* The per-edge realization declaration listed above formalizes the algebraic identity $v=v-0$ on edge-indexed vectors. It does not encode the graph incidence operator or the six site objects. The graph realization used in this note is established by the explicit assignment and calculation in §3.

At unit amplitude, the six-interface example has defect mass $I(s^{(1)})=6$ and score vector $(J^0(s^{(1)}), J^1(s^{(1)}), J^2(s^{(1)})) = (0, 0, 0)$. The full exact-arithmetic replays — the unit-amplitude assignment, the scaled family $I(s^{(\lambda)})=6\lvert\lambda\rvert$, the coupled system of Theorem 6, and the repair-mass minimum of the Remark — are in `code/python/lgr_replay.py`, with every constant pinned by exact rational equality in `code/python/tests/test_lgr_replay.py`.

### 7. Provenance

This note extracts and restates observer-visibility results from §7.4 of the author's anchor manuscript, Projection Obstruction for Factorized States. The corresponding Zenodo release is v6.3 Pre-Print, issued on 4 September 2026, with version DOI [10.5281/zenodo.22289548](https://doi.org/10.5281/zenodo.22289548) [1]. The concept DOI [10.5281/zenodo.18896776](https://doi.org/10.5281/zenodo.18896776) identifies the anchor's version family.

This note presents its mathematical statements and proof arguments directly. The accompanying Lean sources and their recorded provenance are identified in §6. The distinction there between abstract formalization and the six-site graph realization applies throughout.

Nothing in this note depends on the anchor's quantum-mechanical or differential-geometric material.

No external funding. No conflicts of interest.

### References

[1] Carroll, J. H. (2026). Projection Obstruction Anchor: Product Projections and Exact Short-Time Defect Bounds. v6.3 Pre-Print. Zenodo. https://doi.org/10.5281/zenodo.22289548.

[2] Boyd, S. (2008). Observability and state estimation. EE263, Lecture 19, Stanford University, especially slides 19–5 to 19–7 and 19–17. https://ee263.stanford.edu/archive/observ.pdf.

<a name="volume-vi"></a>

## Volume VI — Blind Spots Under Nonlinear Aggregation and Adjoint Probing

**Author:** Jeremy H. Carroll

**Date:** 2026-10-15

**Version:** 0.1.1

### Abstract

Let a finite family of evaluators be represented by one stacked real matrix

\[
Q:\mathbb{R}^{d}\longrightarrow\mathbb{R}^{m}.
\]

The local report is \(Qx\). Any deterministic rule applied only after this
report—thresholding, voting, ranking, or another nonlinear map—receives the
same input on states \(x\) and \(y\) whenever \(Qx=Qy\). It therefore cannot
separate them. In particular, a rule that accepts the zero report also accepts
every state in \(\ker Q\).

The positive result is equally small. The Gram operator
\(H=Q^{\mathsf T}Q\) vanishes exactly on \(\ker Q\). Centered directional
evaluations of the quadratic energy \(f(x)=\tfrac12\lVert Qx\rVert_2^2\)
recover pairings with \(Hx\); averaging over the full sign cube recovers
\(Hx\) itself. These facts give a finite, testable account of observation
blind spots and adjoint probes. The package includes a self-contained Python
implementation, Lean proofs of the rational Gram identity and the two probe
identities, two executable notebooks, and an injected watcher mutation that
must be detected and then recovered.

### 1. The picture before the notation

Consider

\[
Q=\begin{bmatrix}1&0\end{bmatrix}.
\]

The evaluator sees the horizontal coordinate and ignores the vertical one.
Every state \((0,t)\) produces the report \(0\), regardless of \(t\). Sending
that report through a majority vote or a complicated ranking model does not
reveal the missing coordinate: the downstream rule still receives \(0\).

Here \(Q^{\mathsf T}Q(x_1,x_2)=(x_1,0)\). The vertical axis is exactly
the kernel. Every nonzero horizontal component produces a visible response.

### 2. Observation-only decisions

Let \(Q\in\mathbb{R}^{m\times d}\). The stacked report of a state
\(x\in\mathbb{R}^{d}\) is

\[
O(x)=Qx.
\]

A deterministic postprocessor is any function
\(A:\mathbb{R}^{m}\to\mathcal V\), where \(\mathcal V\) is a set of verdicts.
No continuity, linearity, or monotonicity is assumed.

#### Theorem 1: postprocessing invariance

If \(Qx=Qy\), then

\[
A(Qx)=A(Qy).
\]

**Proof.** Substitute the equal arguments into the function \(A\). \(\square\)

The theorem is elementary, but it locates the information boundary precisely:
nonlinearity after observation cannot reconstruct a coordinate discarded by
observation.

#### Corollary 1: zero-preserving aggregation

Suppose a distinguished verdict \(\mathsf{green}\in\mathcal V\) satisfies
\(A(0)=\mathsf{green}\). Then every \(x\in\ker Q\) receives
\(\mathsf{green}\).

This includes a threshold rule, unanimous voting on zero local scores, and a
\(k\)-of-\(n\) rule when all local scores vanish. It says nothing about rules
that inspect the original state or make an additional observation.

#### Theorem 2: the accepted cylinder

Assume \(Q\neq 0\) and \(\tau\geq 0\). Let \(\sigma_{\min}^{+}(Q)\) be its least positive
singular value. If

\[
\lVert Qx\rVert_2\leq \tau,
\]

then

\[
\operatorname{dist}(x,\ker Q)
\leq \frac{\tau}{\sigma_{\min}^{+}(Q)}.
\]

**Proof.** Write \(x=k+u\) using the orthogonal decomposition
\(\mathbb R^d=\ker Q\oplus(\ker Q)^\perp\). Then \(Qx=Qu\), and the singular
value bound on \((\ker Q)^\perp\) gives

\[
\lVert Qx\rVert_2=\lVert Qu\rVert_2
\geq \sigma_{\min}^{+}(Q)\lVert u\rVert_2.
\]

Because \(\lVert u\rVert_2=\operatorname{dist}(x,\ker Q)\), division yields
the result. \(\square\)

This singular-value argument is cited from classical Euclidean matrix analysis [1].
The package does not mechanize real singular
values in Lean 4, and the floating-point helper `cylinder_radius` is not this
argument. The zero operator is excluded because it has no positive singular
value and its accepted set is all of \(\mathbb R^d\).

### 3. The adjoint signal

Define

\[
H=Q^{\mathsf T}Q.
\]

#### Theorem 3: Gram kernel identity

For every finite real matrix \(Q\),

\[
\ker H=\ker Q.
\]

Consequently,

\[
Hx\neq 0\quad\Longleftrightarrow\quad Qx\neq 0.
\]

The classical real-matrix sentence
\(\operatorname{range}(H)=(\ker Q)^\perp\)
is recorded here and is not part of the mechanized statement.

**Proof.** If \(Qx=0\), then \(Hx=Q^{\mathsf T}Qx=0\). Conversely, if
\(Hx=0\), then

\[
0=x^{\mathsf T}Hx=x^{\mathsf T}Q^{\mathsf T}Qx
=\lVert Qx\rVert_2^2,
\]

so \(Qx=0\). Thus the kernels agree. \(\square\)

Lean formalizes that identity for every finite rational matrix (`lean4/LGGR/GramProbes.lean` [3]), together with the
equivalent statement that the Gram response is nonzero exactly on detectable
states. The further sentence \(\operatorname{range}(H)=(\ker Q)^\perp\), which
uses the orthogonal complement of a real kernel, is outside the rational Lean
formalization.

This result does not make a hidden state visible: if \(x\in\ker Q\), then
\(Hx=0\). It identifies the response produced by a state that already has a
detectable component and supplies an operator for selecting visible probe
directions.

### 4. Two-query and sign probes

Set

\[
f(x)=\frac12\lVert Qx\rVert_2^2=\frac12x^{\mathsf T}Hx.
\]

#### Theorem 4: centered directional identity

For every \(c>0\) and direction \(d\),

\[
\frac{f(x+cd)-f(x-cd)}{2c}=d^{\mathsf T}Hx.
\]

**Proof.** Expand both quadratic forms. The \(x^{\mathsf T}Hx\) and
\(c^2d^{\mathsf T}Hd\) terms cancel; symmetry of \(H\) leaves
\(2c\,d^{\mathsf T}Hx\) in the numerator. \(\square\)

Thus two evaluations of \(f\) measure one pairing with the adjoint signal.

#### Theorem 5: full sign-cube recovery

Let \(\delta\) range uniformly over \(\{-1,+1\}^{d}\), and define

\[
\widehat g(\delta)
=\left(\frac{f(x+c\delta)-f(x-c\delta)}{2c}\right)\delta.
\]

Then

\[
\mathbb E_{\delta}[\widehat g(\delta)]=Hx.
\]

**Proof.** Theorem 4 gives

\[
\widehat g(\delta)=\delta\delta^{\mathsf T}Hx.
\]

Across the full sign cube, diagonal products are \(1\), while each
off-diagonal product is \(+1\) for half the signs and \(-1\) for half. Hence
\(\mathbb E[\delta\delta^{\mathsf T}]=I\), which establishes the identity.
\(\square\)

For the row \(Q=(1,-1)\) and input \(x=(1,0)\), the Gram response is
\((1,-1)\). The two equal-sign probes contribute zero, while each opposite-sign
probe contributes \((2,-2)\). The average over all four is exact. Repeating
an equal-sign probe would return zero forever. Uniform random sampling
gives an unbiased estimate with possible sampling error. No
optimization-rate or live-model claim follows from this finite identity. The
construction is related to simultaneous perturbation methods [2].

### 5. Executable falsification

The reference fixture uses

\[
Q_0=\begin{bmatrix}1&0\end{bmatrix},
\qquad
k=\begin{bmatrix}0\\1\end{bmatrix}.
\]

It checks three ordered facts:

1. baseline: \(Q_0k=0\);
2. break: replacing the second matrix entry by \(0.25\) makes the observation
   nonzero;
3. recovery: restoring the entry to zero restores \(Q_0k=0\).

The test is useful because it demonstrates that the check can fail for a targeted bad
input. It is one finite falsifier, not an estimate of mutation-detection power.

The Python package also validates dimensions and finite values, computes SVD
bases and cylinder radii, evaluates zero-preserving aggregators, runs Gram
power iteration, generates both figures, and rejects malformed probe inputs.

### 6. What Lean mechanizes

`lean4/LGGR/GramProbes.lean` formalizes these statements.

1. Deterministic postprocessing preserves an equality of observations.
2. Zero-preserving postprocessing accepts a state with the zero observation.
3. Where a `GramSystem` assumes the kernel identity, hidden states are exactly
   the zero Gram response, and a detectable state has nonzero Gram response.
4. For every finite rational matrix, the Gram response is zero exactly when
   the observation is zero.
5. The centered two-query derivative equals the Gram pairing for every nonzero
   rational step.
6. The average of that probe over the full sign cube recovers each coordinate
   of the Gram response.

The Euclidean cylinder bound in Theorem 2 and the orthogonal-range statement in
Theorem 3 are classical real-matrix results outside the rational Lean formalization.
Exact rational Python checks call the shipped Fraction functions on the paper
fixture and on one nonsingular step. See the [claim map](docs/lean_claim_map.md) for counterexamples and dependencies.

### 7. Learning path

The original release described two interactive notebooks. This atlas checkout contains the Python core and Lean source. To explore the limits of recovery, compare the full cube average with `single_sign_can_miss`, then use `zero_step_fails` to check where the centered identity needs a nonzero step.

### 8. Disposition of the former omnibus

The former manuscript combined the finite theorems above with cached or live
language-model experiments, repository fixtures, distributed communication,
Byzantine behavior, transformer dynamics, Lie-group examples, and sheaf
models. Those subjects require different assumptions and evidence. They are
not absorbed into this paper.

Earlier exploratory prototypes and receipts from the preliminary omnibus lineage
are excluded from this release. `docs/research_program_25_steps.md` assigns each
deferred topic an artifact and an acceptance test. A later paper may cite a
result only after the corresponding steps are satisfied with current evidence.

### 9. Scope

This paper establishes finite real-matrix statements and reports deterministic
fixtures. It does not evaluate a language model, certify a software or social
system, establish convergence of a stochastic optimizer, or demonstrate the
distributed, adversarial, transformer, Lie-group, or sheaf extensions in the
research program.

### 10. Reproduction

From the research program directory, run `(cd lean4 && lake build LGGR.GramProbes)` with Lean 4.35.0. The module uses Lean core only.

### References

1. G. H. Golub and C. F. Van Loan, *Matrix Computations*, fourth edition,
   Johns Hopkins University Press, 2013.
   [doi:10.56021/9781421407944](https://doi.org/10.56021/9781421407944)
2. J. C. Spall, “Multivariate stochastic approximation using a simultaneous
   perturbation gradient approximation,” *IEEE Transactions on Automatic
   Control* 37(3), 332–341, 1992.
   [doi:10.1109/9.119632](https://doi.org/10.1109/9.119632)
3. L. de Moura and S. Ullrich, “The Lean 4 theorem prover and programming
   language,” *Automated Deduction—CADE 28*, Lecture Notes in Computer Science,
   vol. 12699, 625–635, 2021.
   [doi:10.1007/978-3-030-79876-5_37](https://doi.org/10.1007/978-3-030-79876-5_37)

<a name="volume-vii"></a>

## Volume VII — Positive-Extension Projection Residuals, Observer-Fiber Minimax Floors, and Witnessed Composition

**Author:** Jeremy H. Carroll  
**Date:** 23 October 2026  
**Version:** 0.1.0  
**AuthorityEffect:** `None`

### Abstract

Volumes I–VI of the *Local Green, Global Red* (LGGR) series examine when local step verdicts, boundary quotients, finite-stage congruences, or linear observation maps fail to determine a specified global property. The companion study *Bell's Theorem as a Positive-Extension Obstruction* develops quantitative projection residuals for empirical behavior tables and observer-fiber minimax bounds for task prediction under fixed evidence. Volume VII unifies the finite mathematical core of these two lines of work into a single executable and Lean-checked framework. First, we formalize the realized-image decoder-or-collision criterion, its invariance under deterministic postprocessing, the report-only verdict ceiling on colliding pairs, and the exact Boolean evaluator defect partition $\Delta_E = E_g - E_1 E_2 \in \{-1, 0, 1\}$. Second, we derive and machine-check multi-step signed increment telescoping, exhibit the separation between local step admissibility ($|\Delta x_i| \le B$) and cumulative endpoint admissibility ($|x_n - x_0| \le B$), separate `every_prefix` from `endpoint` history queries on excursion traces, and certify the report collision between good and bad histories under unsigned step-magnitude reports. Third, we formalize exact integer-scaled $\ell^1$ primal/dual repair certification on the frustrated 3-cycle, distinguish filled-triangle closure failure ($D_1 h \ne 0$) from exact coboundaries ($h = D_0 x$) and from closed nonexact 1-cochains, and establish repair reflection under left-inverse chain retractions. Fourth, we establish the two-point observer-fiber scalar minimax error floor $\frac{1}{2}(b - a)$ with midpoint attainment for even integer gaps, formalize the $m$-context signed-extension to contextual-fraction packing mass identity $U - R = S - (m - 1)N$, and certify the exact rational separation $CF(p_*) = \frac{19}{64} > 2 N_{\min}(p_*) = \frac{25}{128}$ together with the relative order reversal between $p_*$ and the Mermin isotropic behavior $Q_{5/8}$.

**Keywords:** `local-green-global-red`, `finite-obstruction-calculus`, `evaluated-path-kernels`, `observer-sufficiency`, `decoder-or-collision`, `witness-composition`, `cochain-obstruction`, `l1-duality`, `projection-residuals`, `positive-extensions`, `contextual-fraction`, `recursive-self-improvement`

---

### 1. Introduction and Scope Boundary

A recurring failure mode in multi-stage evaluation and distributed observation is that every local check passes while a declared global requirement fails—or remains undetermined by the retained local reports. Across the LGGR series (Volumes I–VI) and the positive-extension Bell analysis, four mathematically distinct questions arise:

1. **Report-fiber descent and task sufficiency:** Given a carrier $X$, a report map $p : X \to A$, and a target query $q : X \to B$, does $q$ factor through $p$ ($q = D \circ p$ on the realized image $p(X)$), or do there exist colliding states $x, y \in X$ with $p(x) = p(y)$ and $q(x) \ne q(y)$?
2. **Signed transition composition vs. restricted local reports:** When each accepted step $x_{i-1} \to x_i$ satisfies a local step bound $|x_i - x_{i-1}| \le B$, what retained boundary data are required to evaluate the cumulative endpoint bound $|x_n - x_0| \le B$ or the prefix bound $\max_{1 \le k \le n} |x_k - x_0| \le B$?
3. **Linear repair distance vs. cohomological closure:** Given a linear coboundary operator $D_0 : C^0 \to C^1$ and defect $h \in C^1$, what certifies a positive weighted $\ell^1$ repair residual $\Phi(h) = \min_x \|h - D_0 x\|_{1,w} > 0$, when is $h$ a closure failure ($D_1 h \ne 0$) rather than a closed nonexact class ($D_1 h = 0, h \notin \mathrm{im}(D_0)$), and when does a representation map $(F_0, F_1)$ preserve nonrepairability?
4. **Positive-extension projection residuals vs. signed extensions:** Given a finite context-incidence matrix $T$ and empirical behavior $p$, how do total-variation distance to the positive local polytope $\mathcal{L} = T\Delta(\Omega)$, minimum negative mass $N_{\min}(p)$ of normalized signed extensions $Tq = p$, and the contextual fraction $CF(p) = 1 - \max\{\mathbf{1}^\top \gamma : \gamma \ge 0,\, T\gamma \le p\}$ compare across symmetric and general multipartite no-signalling tables?

This manuscript records the exact finite theorems answering each question, maps claims to Lean 4.35.0 declarations with the evidence boundaries specified below in [`lean4/LGGR/FiberBounds.lean`](lean4/LGGR/FiberBounds.lean) and an executable Python test in [`code/python/tests/test_lggr_vii_core.py`](code/python/tests/test_lggr_vii_core.py), and maintains strict non-conflation between these four regimes.

---

### 2. Report-Fiber Sufficiency, Postprocessing Invariance, and Verdict Ceiling

Let $X$ be a carrier of admissible states or histories, $p : X \to A$ a report map, and $q : X \to B$ a protected query.

**Definition 2.1 (Factorization and Collision).**
- The query $q$ *factors through* $p$ (`LggrVII.FactorsThrough p q`) if there exists a decoder $D : A \to B$ such that $\forall x \in X,\ D(p(x)) = q(x)$.
- A pair $(x, y) \in X \times X$ is a *report collision* (`LggrVII.IsCollision p q x y`) if $p(x) = p(y)$ and $q(x) \ne q(y)$.

**Theorem 2.2 (`LggrVII.collision_blocks_factorization`).** *If $(x, y)$ is a report collision for $(p, q)$, then $\neg \mathrm{FactorsThrough}(p, q)$.*

*Proof.* Suppose $D : A \to B$ satisfies $D(p(z)) = q(z)$ for all $z \in X$. Then $q(x) = D(p(x)) = D(p(y)) = q(y)$, contradicting $q(x) \ne q(y)$. $\square$

**Theorem 2.3 (`LggrVII.postprocessing_preserves_collision`).** *For any deterministic postprocessing map $f : A \to A'$, if $(x, y)$ is a report collision for $(p, q)$, then $(x, y)$ is also a report collision for $(f \circ p, q)$.*

*Proof.* From $p(x) = p(y)$, congruence yields $f(p(x)) = f(p(y))$, while $q(x) \ne q(y)$ is unchanged. $\square$

**Theorem 2.4 (`LggrVII.verdict_ceiling_on_collision`).** *Assume $B$ has decidable equality. For any report-only evaluator $E : A \to B$ and any colliding pair $(x, y)$ for $(p, q)$, either $E(p(x)) \ne q(x)$ or $E(p(y)) \ne q(y)$.*

*Proof.* If $E(p(x)) = q(x)$ and $E(p(y)) = q(y)$, then $p(x) = p(y)$ implies $q(x) = E(p(x)) = E(p(y)) = q(y)$, contradicting $q(x) \ne q(y)$. $\square$

**Theorem 2.5 (`LggrVII.evalDefect_partition`).** *For Boolean verdicts $E_1, E_2, E_g \in \{0, 1\}$, define the evaluated path kernel defect $\Delta_E = E_g - E_1 E_2$. Then $\Delta_E \in \{-1, 0, 1\}$, and $\Delta_E = -1$ (`NGD`: local green, global red) if and only if $E_1 = 1 \wedge E_2 = 1 \wedge E_g = 0$.*

---

### 3. Signed Transition Composition and Scope Separation

Let $x_0, x_1, \dots, x_n \in \mathbb{Z}$ be a sequence of configuration states under a step-magnitude rule $|x_i - x_{i-1}| \le B$ with $B \ge 0$.

**Theorem 3.1 (`LggrVII.two_step_telescope`, `LggrVII.three_step_telescope`).** *Signed transition increments telescope exactly:*
$$(x_1 - x_0) + (x_2 - x_1) = x_2 - x_0, \qquad (x_1 - x_0) + (x_2 - x_1) + (x_3 - x_2) = x_3 - x_0.$$

**Theorem 3.2 (`LggrVII.local_steps_do_not_imply_endpoint_bound`).** *For $B = 1$ and the history $(x_0, x_1, x_2) = (0, 1, 2)$, both local transitions satisfy $|x_1 - x_0| \le 1$ and $|x_2 - x_1| \le 1$, whereas the composed endpoint satisfies $|x_2 - x_0| = 2 > 1$.*

**Theorem 3.3 (`LggrVII.every_prefix_strictly_stronger_than_endpoint`).** *Define `EveryPrefixBounded3` on $(x_0, x_1, x_2, x_3)$ by $\max_{k \in \{1, 2, 3\}} |x_k - x_0| \le B$. Then `EveryPrefixBounded3` implies `EndpointBounded` ($|x_3 - x_0| \le B$), whereas the excursion history $(0, 1, 2, 1)$ with $B = 1$ satisfies `EndpointBounded` ($|1 - 0| \le 1$) while violating `EveryPrefixBounded3` at prefix $x_2 = 2$.*

**Theorem 3.4 (`LggrVII.unsigned_report_collision_good_vs_bad`).** *Under the unsigned step-magnitude report $p_{\mathrm{unsigned}}(x_0, x_1, x_2) = (|x_1 - x_0|, |x_2 - x_1|)$ and Boolean endpoint query $q_1(x_0, x_1, x_2) = \mathbf{1}\{|x_2 - x_0| \le 1\}$, the good history $(0, 1, 0)$ and bad history $(0, 1, 2)$ satisfy $p_{\mathrm{unsigned}}(0, 1, 0) = (1, 1) = p_{\mathrm{unsigned}}(0, 1, 2)$ and $q_1(0, 1, 0) = \mathrm{true} \ne \mathrm{false} = q_1(0, 1, 2)$.*

---

### 4. Exact $\ell^1$ Primal/Dual Repair, Cochain Classification, and Retraction Reflection

Consider the 3-vertex, 3-edge oriented triangle with coboundary matrix
$$D_0 = \begin{pmatrix} -1 & 1 & 0 \\ 0 & -1 & 1 \\ -1 & 0 & 1 \end{pmatrix}, \qquad D_0 \begin{pmatrix} x_0 \\ x_1 \\ x_2 \end{pmatrix} = \begin{pmatrix} x_1 - x_0 \\ x_2 - x_1 \\ x_2 - x_0 \end{pmatrix}.$$

**Theorem 4.1 (`LggrVII.triangle_l1_primal_dual_optimality`).** *For the unit-weight 1-cochain $h = (1, 1, 1)^\top$ and dual vector $z = (1, 1, -1)^\top$:*
1. *$z$ annihilates $\mathrm{im}(D_0)$: for all $x_0, x_1, x_2 \in \mathbb{Z}$, $1(x_1 - x_0) + 1(x_2 - x_1) - 1(x_2 - x_0) = 0$.*
2. *Every integer potential $x = (x_0, x_1, x_2)^\top \in \mathbb{Z}^3$ satisfies $\|h - D_0 x\|_1 \ge z^\top h = 1$.*
3. *The potential $x^* = (0, 1, 2)^\top$ attains $\|h - D_0 x^*\|_1 = |1 - 1| + |1 - 1| + |1 - 2| = 1$.*

**Theorem 4.2 (`LggrVII.filled_triangle_closure_vs_budget_exactness`).** *Let $D_1 = \begin{pmatrix} 1 & 1 & -1 \end{pmatrix}$ be the degree-two boundary operator of the filled triangle:*
1. *$D_1(D_0 x) = (x_1 - x_0) + (x_2 - x_1) - (x_2 - x_0) = 0$ for all $x \in \mathbb{Z}^3$ (`valid_complex`).*
2. *For $h = (1, 1, 1)^\top$, $D_1 h = 1 + 1 - 1 = 1 \ne 0$, so $h$ is a **closure failure** on the filled triangle (and a closed nonexact 1-cochain only when the 2-cell is omitted, $D_1 = 0$).*
3. *For the cumulative-budget difference vector $h_{\mathrm{budget}} = (1, 1, 2)^\top$ from $(x_0, x_1, x_2) = (0, 1, 2)$, $D_0(0, 1, 2)^\top = (1, 1, 2)^\top = h_{\mathrm{budget}}$ with $\ell^1$ repair residual $0$. Thus the cumulative-budget drift violation is an **exact coboundary**, not a cohomological obstruction.*

**Theorem 4.3 (`LggrVII.retraction_reflects_repair_and_obstruction`).** *Let $D_S : C_S^0 \to C_S^1$ and $D_T : C_T^0 \to C_T^1$ be repair operators equipped with forward map $F_1 : C_S^1 \to C_T^1$ and backward maps $G_0 : C_T^0 \to C_S^0$, $G_1 : C_T^1 \to C_S^1$ satisfying backward commutation $G_1(D_T y) = D_S(G_0 y)$ for all $y \in C_T^0$ and left-inverse retraction $G_1(F_1 h) = h$ for all $h \in C_S^1$. Then:*
1. *Any target repair $D_T y = F_1 h$ pulls back to a source repair $D_S(G_0 y) = h$.*
2. *If $h$ is nonrepairable in the source ($\forall x \in C_S^0,\ D_S x \ne h$), then $F_1 h$ is nonrepairable in the target ($\forall y \in C_T^0,\ D_T y \ne F_1 h$).*

---

### 5. Observer-Fiber Minimax Floor and Positive-Extension / Contextual-Fraction Separation

#### 5.1 Observer-Fiber Scalar Minimax Error Floor

Let $\mathcal{H}$ be a nonempty finite history carrier, $O : \mathcal{H} \to Y$ a presentation map. For a realized report $y$, take $\mathcal{H}_y = O^{-1}(y)$, and $f : \mathcal{H} \to \mathbb{R}$ a scalar target with fiber spread $W_f(y) = \max_{h \in \mathcal{H}_y} f(h) - \min_{h \in \mathcal{H}_y} f(h)$.

**Theorem 5.1 (`LggrVII.observer_fiber_two_point_minimax`).** *Let $h_0, h_1 \in \mathcal{H}_y$ be two histories in the same observation fiber with integer target values $a = f(h_0) \le b = f(h_1)$. For any integer prediction $z \in \mathbb{Z}$:*
1. $|a - z| + |b - z| \ge b - a$, *so $\max(2|a - z|, 2|b - z|) \ge b - a$.*
2. *When $a + b = 2m$, the midpoint prediction $z = m$ attains $2|a - m| = b - a$ and $2|b - m| = b - a$.*

For integer predictions, `integer_radius_iff` gives the exact radius $\lceil (b-a)/2\rceil$. A floor midpoint attains it. For a randomized prediction with the same law on both histories, integrating the triangle inequality gives a worst expected absolute error of at least $(b-a)/2$. This is half the fiber spread only for a pair attaining the extremes. The expectation argument is separate from the integer Lean proof.

#### 5.2 Positive Extensions, Contextual Fraction, and Signed Negative Mass

Let $T \in \{0, 1\}^{C \times |\Omega|}$ be the incidence matrix of a finite $m$-context measurement scenario where every deterministic assignment $\lambda \in \Omega$ has $\sum_i T_{i,\lambda} = m > 0$. For a normalized nonnegative behavior $p$ ($\sum_i p_i = m$):
- The **signed-extension minimum negative mass** is $N_{\min}(p) = \min\{\mathbf{1}^\top q^- : q = q^+ - q^-,\ q^\pm \ge 0,\ Tq = p,\ \mathbf{1}^\top q = 1\}$.
- The **contextual fraction** is $CF(p) = 1 - \max\{\mathbf{1}^\top \gamma : \gamma \ge 0,\ T\gamma \le p\}$.

**Theorem 5.2 (`LggrVII.contextual_fraction_packing_mass_identity`).** *In an $m$-context scenario scaled by denominator $S > 0$, if the positive part $u$ of a normalized signed extension has total mass $U = S + N$ and the negative-part context marginals $r = T n$ have total mass $R = m N$, then the excess mass satisfies*
$$U - R = S - (m N - N) = S - (m - 1)N,$$
*and any local packing $\gamma \ge 0$ with scaled mass $\Gamma \ge U - R$ satisfies $S - \Gamma \le (m - 1)N$ (corresponding to $CF(p) \le (m - 1) N(q)$).*

The following comparison uses the Python primal and dual checks in `verify_scaled_optima`. The local Lean theorem checks the resulting arithmetic.

**Theorem 5.3 (`LggrVII.ghz_rnd2_cf_gt_two_neg_mass_and_order_reversal`).** *In the three-party, two-setting, two-outcome ($m = 8$) scenario over common denominator $S = 768$, consider the no-signalling mixture*
$$p_* = \frac{1}{6} W + \frac{1}{3} \ell_{63} + \frac{5}{12} G + \frac{1}{12} Q_{5/8}$$
*and the Mermin isotropic behavior $Q_{5/8}$:*
1. *At $p_*$, the certified optimal local packing mass is $\frac{540}{768}$, giving $CF(p_*) = \frac{228}{768} = \frac{19}{64}$, while the certified optimal signed negative mass is $N_{\min}(p_*) = \frac{75}{768} = \frac{25}{256}$.*
2. *Therefore $CF(p_*) - 2 N_{\min}(p_*) = \frac{228 - 150}{768} = \frac{78}{768} = \frac{13}{128} > 0$, refuting the inequality $CF \le 2 N_{\min}$ across general three-party no-signalling behaviors while obeying the 8-context bound $CF(p_*) = \frac{228}{768} \le 7 N_{\min}(p_*) = \frac{525}{768}$.*
3. *At $Q_{5/8}$, $CF(Q_{5/8}) = \frac{1}{4} = \frac{192}{768}$ and $N_{\min}(Q_{5/8}) = \frac{1}{8} = \frac{96}{768}$. Consequently $CF(Q_{5/8}) < CF(p_*)$ whereas $N_{\min}(Q_{5/8}) > N_{\min}(p_*)$, demonstrating that $CF$ and $N_{\min}$ can reverse relative ordering.*

---

### 6. Reproduction and Verification Commands

From this paper directory:

```console
python -m unittest discover -s code/python/tests -v
(cd lean4 && lake build LGGR.FiberBounds)
```

---

### 7. Claim Hygiene Summary

1. **What this paper supports:**
   - Machine-checked Lean 4.35.0 proofs (`LggrVII`) and exact rational Python verifications (`lggr_vii_core.py`) of report-fiber collision non-factorization, postprocessing invariance, report-only verdict ceilings, signed history telescoping and `every_prefix` vs. `endpoint` separation, integer $\ell^1$ triangle primal/dual optimality, chain-retraction repair reflection, two-point observer-fiber minimax bounds, and Python certificate checks for the $CF(p_*) > 2N_{\min}(p_*)$ separation and order reversal.
2. **What this paper does not support:**
   - Quantum realizability of the no-signalling mixture $p_*$ (whose component $G$ is the full-parity box rather than the quantum Mermin endpoint $Q_1$).
   - Any equivalence between cumulative step-budget drift (which is an exact coboundary $h_{\mathrm{budget}} = D_0(0, 1, 2)^\top$) and nonzero cohomology or physical Bell nonlocality.
   - Any general no-go claim for recursive self-improvement when an agent acquires new informative observations that refine its observation fibers.
3. **Narrowest defensible claim:**
   - Within explicitly declared finite carriers, linear cochain complexes, and finite context-incidence matrices, local pass bits and unsigned step magnitudes lose global target distinctions whenever report fibers mix target values; a commuting left inverse suffices to reflect repairability; and on three-party no-signalling tables, contextual fraction $CF$ and signed-extension negative mass $N_{\min}$ satisfy $CF \le (m - 1)N_{\min}$ while separating from $2N_{\min}$ and reversing relative order between $p_*$ and $Q_{5/8}$.
4. **Next test needed:**
   - Determine the tightest scenario-specific constant $c_3 \in [228/75, 7]$ such that $CF(p) \le c_3 N_{\min}(p)$ holds across the full three-party no-signalling polytope, and test whether any quantum-realizable three-qubit behavior achieves $CF(p) > 2 N_{\min}(p)$.

### Anomalon evidence boundary (2026-12-15)

The deposited C-13 theorem proves a mass identity conditional on the packing inequality. The deposited C-14 theorem verifies the arithmetic of supplied optimum values. Full rational optimality is owned by `fm/lean/Math/WitnessedDifference/CfNegativeMassFixtures.lean` at the repository root; its explicit scaled primal/dual vectors are checked by the revised Python companion. The original root Python bridge was retired, so the standalone tests do not replay it. The equal-error midpoint statement requires an even gap. The integer radius theorem covers both parities. A forward map alone need not reflect repairs; the stated left-inverse condition is sufficient, not necessary in every system.

<a name="volume-viii"></a>

## Volume VIII — Online Streaming Discovery, Prefix Admissibility, and Runtime Gluing

**Author:** Jeremy H. Carroll  
**Date:** 24 October 2026  
**Version:** 0.1.0  
**AuthorityEffect:** `None`

### Abstract

We study how report collisions and prefix violations persist in growing traces. Lean checks integer chain and triangle calculations and conditional Boolean verdicts. The Python companion checks rational examples. Historical receipts cover eight benchmark tasks and four monitor scenarios. They leave global correctness on unseen histories open.

**Keywords:** `local-green-global-red`, `online-discovery`, `streaming-monitors`, `prefix-admissibility`, `evaluator-defects`, `cochain-obstruction`, `l1-duality`, `runtime-gluing`, `boundary-sufficiency`, `multi-agent-swarms`

---

### 1. Introduction: Composable LGGG vs. Obstructed LGGR in Running Swarms

In distributed multi-agent systems and staged language-model pipelines, a pervasive failure mode occurs when every intermediate agent, tool, or stage emits a local "pass" verdict, yet the composed end-to-end task fails or violates an unmonitored system invariant. Within the LGGR framework, this phenomenon is formalized as Local Green, Global Red (LGGR), characterized by a negative evaluated path kernel defect $\Delta_E = E_g - \prod_{i=1}^k E_i = -1$ (Negative Global Defect, `NGD`). Conversely, when local checks compose to satisfy the global requirement without hidden boundary failure, the execution exhibits Local Green, Global Green (LGGG), characterized by both $L_k=1$ and $E_{g,k}=1$ (a subset of `ZDR`; joint rejection also has zero defect).

Prior volumes of this series analyzed these phenomena retrospectively:
- Volume I formulated evaluated path kernels and conditional gluing hypotheses ($G_1$–$G_4$) on completed paths.
- Volume II established organizational gluing boundaries and carrier mixing obstructions.
- Volume V and Volume VII characterized linear section defects and positive-extension projection residuals on fixed finite tables.

However, real-world practitioner swarms execute asynchronously. Waiting for complete pipeline execution before detecting failure incurs high latency, squanders model inference budgets, and allows corrupted intermediate representations to propagate through downstream stages. 

Volume VIII addresses the problem of **online streaming discovery**: distinguishing composable LGGG from obstructed LGGR incrementally *while* an agentic swarm is running. We establish:
1. Online detection of report-fiber collisions as soon as an incoming state shares a boundary report with an earlier state but diverges on the required query.
2. Online prefix-by-prefix monitoring of signed state drift, separating `every_prefix` constraints from `endpoint` constraints and permitting early rejection of the prefix requirement.
3. Incremental tracking of directed triangle handoffs as directed edges in a 1-cochain complex, computing the exact rational $\ell^1$ repair distance and dual witness upon cycle closure.
4. An empirical evaluation addressing the Volume I §9 benchmark specification with live OpenRouter models and deterministic offline replay receipts.

The twelve principal mathematical statements have historical Lean 4.35.0 bindings ([`lean4/LGGR/Streaming.lean`](lean4/LGGR/Streaming.lean)) with zero `sorry` and zero custom axioms, and the companion contains finite regression tests ([`code/python/tests/test_lggr_viii_core.py`](code/python/tests/test_lggr_viii_core.py)).

---

### 2. Online Report-Fiber Collisions & Boundary Insufficiency Monotonicity

Let $X$ denote a state carrier of agent execution states or intermediate handoff artifacts. At runtime, an observer or downstream supervisor monitors execution via a streaming report map $p : X \to A$, while the system must satisfy a protected downstream query or integration contract $q : X \to B$.

**Definition 2.1 (Online Collision and Trace Collision).**
- An explicit *report collision* for $(p, q)$ is a pair $(x, y) \in X \times X$ such that $p(x) = p(y)$ and $q(x) \ne q(y)$ (`LggrVIII.IsCollision p q x y`).
- A finite observed execution trace $T : \mathrm{List}\;X$ contains an explicit collision (`LggrVIII.HasCollision p q T`) if $\exists x \in T, \exists y \in T$ such that $\mathrm{IsCollision}(p, q, x, y)$.

**Theorem 2.1 (`LggrVIII.collision_monotonicity`, Claim C-01).** *Let $p : X \to A$ and $q : X \to B$. If an observed trace $T$ contains an explicit collision, then any extended trace $T'$ containing $T$ ($\forall z, z \in T \to z \in T'$) also contains an explicit collision.*

*Proof.* By hypothesis, there exist $x, y \in T$ with $p(x) = p(y)$ and $q(x) \ne q(y)$. Since $T \subseteq T'$, both $x$ and $y$ belong to $T'$. Thus $(x, y)$ remains an explicit collision witness in $T'$. $\square$

Theorem 2.1 establishes that report-fiber collisions are monotone with respect to trace extension: once a boundary summary is revealed to be insufficient on observed states, no subsequent execution steps can remove the observed collision.

**Theorem 2.2 (`LggrVIII.postprocessing_preserves_streaming_collision`, Claim C-02).** *Let $f : A \to A'$ be any deterministic postprocessing function applied to streaming reports. If $T$ contains an explicit collision for $(p, q)$, then $T$ contains an explicit collision for $(f \circ p, q)$.*

*Proof.* Let $x, y \in T$ satisfy $p(x) = p(y)$ and $q(x) \ne q(y)$. By congruence of equality, $f(p(x)) = f(p(y))$, while the ground-truth values $q(x) \ne q(y)$ remain distinct. Hence $(x, y)$ collides under $f \circ p$. $\square$

Theorem 2.2 confirms that downstream filtering, dimensionality reduction, or lossy tokenization of intermediate reports cannot restore boundary sufficiency.

**Theorem 2.3 (`LggrVIII.streaming_verdict_ceiling`, Claim C-03).** *Assume $B$ has decidable equality. For any report-only streaming evaluator $E : A \to B$ and any trace $T$ containing an explicit collision for $(p, q)$, there exists an observed state $x \in T$ such that $E(p(x)) \ne q(x)$.*

*Proof.* Let $x, y \in T$ be a colliding pair ($p(x) = p(y), q(x) \ne q(y)$). If $E(p(x)) = q(x)$, then $E(p(y)) = E(p(x)) = q(x) \ne q(y)$, so $E$ fails on $y$. Conversely, if $E(p(x)) \ne q(x)$, $E$ fails on $x$. In either case, $E$ disagrees with $q$ on at least one realized state. $\square$

---

### 3. Streaming Prefix-by-Prefix Gluing & Evaluator Defect Tracking ($\Delta_E \in \{-1, 0, 1\}$)

In multi-stage execution, local stage evaluators emit Boolean verdicts $E_1, E_2, \dots, E_k \in \{0, 1\}$. The cumulative local prefix pass indicator after $k$ stages is $L_k = \prod_{i=1}^k E_i$. Meanwhile, an independent downstream integration oracle assesses the end-to-end task output, producing $E_{g,k} \in \{0, 1\}$.

**Definition 3.1 (Streaming Evaluator Defect).** The streaming evaluator defect at step $k$ is defined by:
$$\Delta_E = E_{g,k} - L_k \in \mathbb{Z}.$$

**Theorem 3.1 (`LggrVIII.streaming_evalDefect_partition`, Claim C-04).** *For any Boolean prefix pass $L_k$ and global verdict $E_{g,k}$:*
$$\Delta_E \in \{-1, 0, 1\},$$
*and $\Delta_E = -1$ (`NGD`: local green, global red) if and only if $L_k = \mathrm{true} \wedge E_{g,k} = \mathrm{false}$.*

*Proof.* Verified by exhaustive finite Boolean evaluation across all four pairs $(L_k, E_{g,k}) \in \{0, 1\}^2$ (`decide`). $\square$

#### 3.1 Signed Step Telescoping and Online Admissibility

Let $x_0, x_1, \dots, x_n \in \mathbb{Z}$ be configuration states (e.g. cumulative tool resource consumption, memory usage, or safety parameter values). Consecutive transitions have signed step increments $\Delta x_i = x_i - x_{i-1}$.

**Theorem 3.2 (`LggrVIII.streaming_chain_telescoping`, Claim C-05).** *For any initial state $x_0$ and any streaming chain of subsequent transitions $x_1, \dots, x_n$ of arbitrary finite length:*
$$\sum_{i=1}^n (x_i - x_{i-1}) = x_n - x_0.$$

*Proof.* By structural induction on the list of transitions, using linear integer arithmetic (`omega`). $\square$

**Theorem 3.3 (`LggrVIII.online_prefix_strictly_stronger_than_endpoint`, Claim C-06).** *For budget $B \ge 0$, define:*
- $\mathrm{PrefixBounded}(B, H) \iff \forall x \in H,\ |x - x_0| \le B$.
- $\mathrm{EndpointBounded}(B, H) \iff |x_n - x_0| \le B$.

*Then:*
1. $\forall B, H,\ \mathrm{PrefixBounded}(B, H) \implies \mathrm{EndpointBounded}(B, H)$.
2. *For $B = 1$ and excursion history $H = [0, 1, 2, 1]$, $\mathrm{EndpointBounded}(1, H)$ holds ($|1 - 0| \le 1$), whereas $\mathrm{PrefixBounded}(1, H)$ fails ($|2 - 0| = 2 > 1$).*

*Proof.* Part (1) follows because the endpoint $x_n$ belongs to $H$. Part (2) is witnessed by evaluation on $[0, 1, 2, 1]$. $\square$

**Theorem 3.4 (`LggrVIII.prefix_violation_monotonicity`, Claim C-07).** *If a prefix history $H$ violates the budget ($\neg \mathrm{PrefixBounded}(B, H)$), then for any extension $H'$, the concatenated history $H ++ H'$ violates the budget ($\neg \mathrm{PrefixBounded}(B, H ++ H')$).*

*Proof.* By definition, there exists $x \in H$ with $|x - x_0| > B$. For any extension $H'$, $x \in H ++ H'$, so the violation persists. $\square$

The monitor can reject the fixed every-prefix requirement immediately. A later endpoint may still be within budget. The decision to halt execution depends on policy.

**Theorem 3.5 (`LggrVIII.streaming_unsigned_report_collision`, Claim C-08).** *Under the unsigned step-magnitude streaming report $p_{\mathrm{unsigned}}(x_0, \dots, x_n) = [|x_1 - x_0|, \dots, |x_n - x_{n-1}|]$ and endpoint query $q_1(H) = \mathbf{1}\{|x_n - x_0| \le 1\}$, the safe history $[0, 1, 0]$ and excursion history $[0, 1, 2]$ produce identical reports $[1, 1]$ while diverging on $q_1$, forming an explicit collision.*

*Proof.* Direct evaluation yields $p_{\mathrm{unsigned}}([0, 1, 0]) = [1, 1] = p_{\mathrm{unsigned}}([0, 1, 2])$, while $q_1([0, 1, 0]) = \mathrm{true}$ and $q_1([0, 1, 2]) = \mathrm{false}$ (`decide`). $\square$

---

### 4. Streaming 1-Cochain Cycle Closure & Exact Rational $\ell^1$ Dual Witnesses

In collaborative multi-agent swarms, agents exchange pairwise commitments or valuations. We formalize streaming handoffs as directed edges $e = (u, v)$ with weight $w_e > 0$ and observed value $h_e \in \mathbb{Q}$ in a 1-cochain complex.

#### 4.1 The open two-edge chain

Consider an open chain of agent handoffs: Agent A $\to$ Agent B $\to$ Agent C, with handoffs $h_1 = h_{AB}$ and $h_2 = h_{BC}$.

**Theorem 4.1 (`LggrVIII.open_chain_exactness`, Claim C-09).** *For any acyclic streaming chain of 1-cochains $(h_1, h_2) \in \mathbb{Z}^2$:*
1. *The circulation is identically zero: $D_1(h_1, h_2) = 0$.*
2. *The handoff cochain is an exact coboundary under vertex potential $x = (0, h_1, h_1 + h_2)$:*
$$D_0 x = (h_1 - 0, (h_1 + h_2) - h_1) = (h_1, h_2).$$
3. *The $\ell^1$ repair distance vanishes: $\Phi(h) = \|h - D_0 x\|_1 = 0$.*

*Proof.* Direct evaluation and subtraction in $\mathbb{Z}$ (`omega`). $\square$

#### 4.2 Incremental Cycle Closure and Dual Witnesses

When a third edge is recorded as $h_3=h_{AC}$, the oriented traversal A to B to C to A uses that last edge backwards; the circulation operator in the Lean convention is:
$$D_1 h = h_1 + h_2 - h_3.$$

**Theorem 4.2 (`LggrVIII.incremental_cycle_closure_obstruction`, Claim C-10).** *Let $h_1, h_2, h_3 \in \mathbb{Z}$ satisfy $h_1 + h_2 \ne h_3$. Then:*
1. *The circulation is nonzero: $D_1(h_1, h_2, h_3) \ne 0$.*
2. *The dual cochain $z = (1, 1, -1)$ annihilates all coboundaries:*
$$\forall x_0, x_1, x_2 \in \mathbb{Z},\quad 1(x_1 - x_0) + 1(x_2 - x_1) - 1(x_2 - x_0) = 0.$$
3. *For every integer vertex potential $x = (x_0, x_1, x_2) \in \mathbb{Z}^3$, the $\ell^1$ repair residual satisfies:*
$$\|h - D_0 x\|_1 = |h_1 - (x_1 - x_0)| + |h_2 - (x_2 - x_1)| + |h_3 - (x_2 - x_0)| \ge 1.$$

*Proof.* Evaluated using triangle inequality and linear integer arithmetic (`omega`). $\square$

The stronger `LggrVIII.triangle_minimum` proves that the least unweighted sum of absolute residuals over integer potentials equals the absolute circulation. The potential $(0,h_1,h_1+h_2)$ attains it by placing the whole residual on the third edge.

---

### 5. Empirical Multi-Agent Swarm Benchmarks (Volume I §9 Sample & Tests 1–4)

#### 5.1 Volume I §9 Historical sample

Volume I §9 explicitly identified the empirical measurement of NGD, ZDR, and PGD rates across live multi-agent model pipelines as the primary open empirical test of the evaluated path kernel framework. The historical receipt reports a run across $N = 8$ structured programming and specification tasks using OpenRouter model completions (`openai/gpt-4o-mini`, 16 total model completions, well within the 40-completion safety budget).

For each task, an architect subagent emitted a JSON functional specification, and a developer subagent implemented the Python function. Local stage evaluators ($E_1, E_2$) verified schema compliance and syntax validity, while an independent integration oracle ($E_g$) executed automated unit test suites against hidden edge cases.

The historical benchmark receipt ([`receipts/empirical_ngd_benchmark.json`](../../dag/derivations/lggr/08_recorded_receipts/live_benchmarks/empirical_ngd_benchmark.json)) records:
- Sample size: $N = 8$ tasks.
- Local Pass Rate: $\mathrm{LPR} = \frac{8}{8} = 1.0$.
- Global Pass Rate: $\mathrm{GPR} = \frac{8}{8} = 1.0$.
- Negative Global Defect Rate: $\mathrm{NGD\_rate} = \frac{0}{8} = 0.0$.
- Zero Defect Rate: $\mathrm{ZDR\_rate} = \frac{8}{8} = 1.0$.
- Positive Global Defect Rate: $\mathrm{PGD\_rate} = \frac{0}{8} = 0.0$.
- Mean evaluator defect: $\bar{\Delta}_E = 0.0$.
- Partition identity: $1 - \mathrm{GPR} = \mathrm{NGD\_rate} + \mathrm{LRGR\_rate} \implies 0 = 0 + 0$ (verified).

Recorded prompts and completions and a claimed receipt digest are preserved in the JSON. The offline replay recomputes verdict-derived metrics; it does not authenticate provider origin, re-execute completions, or verify the claimed digest. See [`code/python/tests/test_lggr_viii_core.py`](code/python/tests/test_lggr_viii_core.py) (`test_empirical_ngd_pgd_rates`, Claim C-13).

#### 5.2 Tests 1–4 Historical scenarios

We executed four live multi-agent swarm experiments validating online discovery across distinct operational failure modes ([`code/python/tests/test_lggr_viii_core.py`](code/python/tests/test_lggr_viii_core.py), Claim C-14):

1. **Test 1: Online Report-Fiber Collision (`test1_fiber_collision.json`):**
   A multi-stage agent pipeline processed database sorting requests. An intermediate agent emitted an ambiguous summary report `{"key": "user_id", "operation": "sort", "order": "asc"}` for both an arbitrary sort task (Task 1) and a stable-ties requirement sort task (Task 2). Downstream integration succeeded for Task 1 ($E_g = 1$) but failed for Task 2 ($E_g = 0$). `StreamingFiberMonitor` detected the collision at step index 1, recorded a transition from historical `COMPOSABLE_LGGG` to `OBSTRUCTED_LGGR` (now `NO_COLLISION_OBSERVED` to `REPORT_INSUFFICIENT`), and emitted an `online_collision.v1` receipt.

2. **Test 2: Online Prefix vs. Endpoint Excursion (`test2_prefix_breach.json`):**
   A multi-step agent tool chain operated under budget policy `every_prefix` with maximum total drift $B = 5$. Transition increments $\Delta x = [3, 4, -4]$ produced state trajectory $[0, 3, 7, 3]$. At step index 1, cumulative drift reached $S_2 = 7 > 5$. `StreamingAuditMonitor` fired an immediate mid-flight alert (`PREFIX_BUDGET_EXCEEDED`) and transitioned to `OBSTRUCTED_LGGR`, whereas an unmonitored endpoint check would have erroneously reported success ($S_3 = 3 \le 5$).

3. **Test 3: Incremental 1-Cochain Cycle Closure (`test3_cochain_cycle.json`):**
   A cyclic 3-agent review swarm (Agent A $\to$ Agent B $\to$ Agent C $\to$ Agent A) exchanged rational valuations $h_{AB} = 1/2$, $h_{BC} = 1/3$, and $h_{CA} = 1/2$. `StreamingCochainMonitor` verified exactness on edges 0 and 1, then detected cycle closure on edge 2 with circulation defect $D_1 h = 4/3 \ne 0$. The monitor computed the certified exact rational $\ell^1$ repair distance $\Phi(h) = 4/3$ and dual witness $z = [1, 1, 1]$.

4. **Test 4 (`test4_composable_lggg.json`)** retained a tie-preservation flag. The two supplied rows show no collision. Their historical label does not establish global sufficiency or zero evaluator defect.

#### 5.3 Formal Gluing and Defect Theorems

**Theorem 5.1 (`LggrVIII.boundary_sufficient_gluing_certifies_lggg`, Claim C-11).** *Assuming the product identity ($E_g = E_1 \wedge E_2$), if all local stage checks pass ($E_1 = \mathrm{true} \wedge E_2 = \mathrm{true}$), then global integration passes ($E_g = \mathrm{true}$) and the evaluator defect vanishes ($\Delta_E = 0$), certifying composable LGGG.*

*Proof.* Direct truth-table substitution (`decide`). $\square$

**Theorem 5.2 (`LggrVIII.boundary_insufficiency_forces_defect`, Claim C-12).** *If a realized report fiber contains an explicit collision between states $x$ and $y$ that both pass local stage checks ($E_l(x) = E_l(y) = \mathrm{true}$) but disagree on global integration ($E_g(x) \ne E_g(y)$), then at least one branch incurs the LGGR obstruction defect $\Delta_E = -1$ (NGD).*

*Proof.* Since $E_g(x) \ne E_g(y)$ and $E_g \in \{0, 1\}$, exactly one state has $E_g = 0$. For that state, $E_l = 1 \wedge E_g = 0 \implies \Delta_E = 0 - 1 = -1$ (`decide`). $\square$

---

### 6. Proposed runtime checks

Based on the theoretical and empirical results, we outline an architectural pattern for integrating online LGGG vs. LGGR guards into practitioner swarms:

```
                  Incoming Agent / Tool Step
                              │
                              ▼
               ┌──────────────────────────────┐
               │   1. Fiber Collision Guard   │
               │  (StreamingFiberMonitor)     │
               └──────────────┬───────────────┘
                              │ No collision observed
                              ▼
               ┌──────────────────────────────┐
               │    2. Prefix Drift Guard     │
               │  (StreamingAuditMonitor)     │
               └──────────────┬───────────────┘
                              │ Prefix bounded
                              ▼
               ┌──────────────────────────────┐
               │    3. Cochain Cycle Guard    │
               │  (StreamingCochainMonitor)   │
               └──────────────┬───────────────┘
                              │ Circulation = 0
                              ▼
                     No violation observed
```

#### 6.1 Three Guard Layers

1. **Fiber Collision Guard:** Maintains hash maps of intermediate boundary summaries against declared downstream invariants. When two distinct states produce identical reports but diverge downstream, the contract immediately halts or requests summary refinement.
2. **Prefix Drift Guard:** Monitors resource, safety, and token budgets under the `every_prefix` scope. Early halts fire upon the first exceeding transition, preventing wasted downstream inference.
3. **Cochain Cycle Guard:** Tracks circular multi-agent reviews and handoffs. Evaluates coboundary consistency and emits exact rational $\ell^1$ dual witnesses when handoff promises are inconsistent.

---

### 7. Related Work & Discussion

1. **Runtime Verification (RV):** Classical runtime verification focuses on temporal logic properties (LTL/MTL) over linear traces. The LGGR streaming framework complements RV by formalizing fiber-descent insufficiency, evaluator defects $\Delta_E$, and cohomological obstructions over multi-agent handoff graphs.
2. **Evaluated Path Kernels and Monograph Series:** While Volumes I–VII developed foundational mathematical structures, Volume VIII connects these concepts directly to running multi-agent swarms with zero external dependencies and deterministic offline replay.
3. **Multi-Agent Alignment and Consensus:** Traditional Byzantine consensus algorithms assume fault-tolerant message passing on fixed networks. LGGR cochain monitoring provides quantitative $\ell^1$ repair distances and dual certificates of inconsistency without requiring heavy consensus rounds.

---

### 8. Claim Hygiene Summary

In adherence to the Claim Hygiene Rule, we summarize the empirical and theoretical findings of Volume VIII:

1. **What this paper supports:**
   - Supports that report-fiber collisions are monotone under streaming trace extensions and invariant under deterministic postprocessing.
   - Supports that online every-prefix admissibility is strictly stronger than endpoint admissibility, and that prefix budget violations persist monotonically under all continuations.
   - Supports that two-edge chains have exact coboundary potentials and zero $\ell^1$ repair distance, while closing an inconsistent cycle yields nonzero circulation certified by an explicit dual witness.
   - Records that in the tested multi-stage programming tasks ($N = 8$), live OpenRouter model completions achieved $\mathrm{LPR}=1, \mathrm{GPR}=1, \mathrm{NGD}=0, \mathrm{ZDR}=1, \mathrm{PGD}=0$, with verified deterministic offline replay receipts.
   - Supports that runtime monitors detect fiber collisions, prefix budget breaches, and cycle closure defects mid-flight in the declared test scenarios.

2. **What this paper does not support:**
   - Does not support that LLM swarms will never exhibit NGD defects in untested domains or with other prompts.
   - Does not support that discrete mathematical formalizations of toy state chains eliminate physical risks in general autonomous AI deployments.
   - Does not support that report-fiber sufficiency over observed traces ensures sufficiency over unseen states.

3. **Narrowest defensible claim:**
   - Lean checks the listed finite implications and witnesses. The Python implementation and historical receipts cover the stated cases only.

4. **Next test needed:**
   - Execute large-scale adversarial stress tests on multi-agent swarms with diverse tool APIs and complex multi-cycle topologies to measure empirical NGD rates under intentional prompt injection and partial tool failures.

---

### 9. Reproduction and Verification Commands

From the volume directory:

```console
# 1. Run Volume VIII standalone companion Python tests:
python -m unittest discover -s code/python/tests -v

# 2. Build the Volume VIII Lean module:
(cd lean4 && lake build LGGR.Streaming)
```

### Anomalon integration evidence correction (2026-12-15)

The historical N=8 all-pass receipt addresses, but does not resolve, the broader empirical question in Volume I. Zero observed negative defects is not a universal guarantee. Test 4 establishes only absence of a witnessed report collision on two supplied rows; its historical `COMPOSABLE_LGGG` label is not a proof of G1–G4 or of zero evaluator defect. The Python fiber monitor now returns `NO_COLLISION_OBSERVED` until a collision is witnessed; its replay translates historical status labels. Theorem 5.1 assumes the actual product identity, not a Boolean claim of boundary sufficiency. Theorem 5.2 additionally assumes both local passes and distinct global verdicts; a collision alone need not imply NGD. Prefix rejection is permanent for a fixed every-prefix demand on an append-only history; it does not authorize stopping or imply endpoint rejection. The Python cochain monitor is scoped to a simple directed chain of at most two edges and its directed triangle closure, not arbitrary trees or graphs. In that convention the third edge is C to A, hence circulation is the sum of all three signed edge values; with positive weights the optimum is the minimum edge weight times absolute circulation. Lean's integer lower-bound example uses the opposite orientation for the third edge. Unsupported graphs are refused. Historical receipts are unchanged and no fresh provider run is asserted.

<a name="volume-ix"></a>

## Volume IX — Distinction, Composition, and the Cost of Repair

- **Paper ID:** `ANA-098-LGGR-IX`
- **Status:** Volume IX; consolidated exposition of the distinction, composition, and repair tower. Adapted from the foundational ANA-005 manuscript; Volumes I–VIII are companion developments, not logical prerequisites.
- **Source:** [ANA-005-LGGR/paper.md](https://github.com/dbccpage/omega_codex/blob/5eb6fab6adefea30ec142e2a336baf157911a226/atlas/papers/000_anomalon_cosmos/ANA-005-LGGR/paper.md), pinned at `5eb6fab6adefea30ec142e2a336baf157911a226`. Existing DER references and historical verification qualifications are retained.
- **AuthorityEffect:** None.
- **Spine:** [LGGR_MATHEMATICAL_CORE.md](https://github.com/dbccpage/omega_codex/blob/5eb6fab6adefea30ec142e2a336baf157911a226/atlas/papers/000_anomalon_cosmos/ANA-005-LGGR/LGGR_ALEPH/LGGR_MATHEMATICAL_CORE.md). That file is the tower. This paper does not copy it.
- **Ownership map:** [LGGR_ALEPH_INTEGRATION.md](https://github.com/dbccpage/omega_codex/blob/5eb6fab6adefea30ec142e2a336baf157911a226/atlas/papers/000_anomalon_cosmos/ANA-005-LGGR/LGGR_ALEPH/LGGR_ALEPH_INTEGRATION.md).
- **Ledger:** [paper_claim_ledger.md](paper_claim_ledger.md#volume-ix). This pass is [paper_change_log.md](paper_change_log.md#volume-ix).
- **Reading index:** [local_green_global_red_monograph_index.md](https://github.com/dbccpage/omega_codex/blob/5eb6fab6adefea30ec142e2a336baf157911a226/atlas/papers/000_anomalon_cosmos/ANA-005-LGGR/local_green_global_red_monograph_index.md).

The mathematical core already says what this level is. LGGR is not one theorem. It is a tower of questions about the same failure: a local report, a local verdict, a finite stage, or a local repair can be green while the global question stays red. Each later question is the same problem with more structure admitted. The core records where that extra structure starts. This paper keeps the questions in one place and teaches them on one finite example, the binary chord-square.

No theorem below is new. The source manuscript is retained as provenance. Stages A–D restate the three former chord notes and the derivation records they cite. In the original Volume IX editorial pass, declarations were named where their sources were opened. That pass did not compile them. The [standalone chord-square module](lean4/LGGR/ChordSquare.lean) now checks the finite witnesses and the priced-read bound on the terms stated there. The [corpus guide](lean4/README.md#volume-ix-executable-replay) gives the independent Lean and Rust census replay.

<a name="volume-ix-section-1"></a>

### 1. Eight questions, one problem

| Question | Mathematical expression |
| --- | --- |
| Can I distinguish two cases? | $\pi(a) \ne \pi(b)$ |
| Has a necessary distinction been lost? | $\pi(a) = \pi(b) \land N(a) \ne N(b)$ |
| Does my chosen evaluator compose correctly? | $\Delta_E = E_G - \prod_i E_i$ |
| Does any decoder exist? | $N = d \circ \pi$ |
| Can another observation remove the obstruction? | $\rho = (\pi, m)$ |
| What does acquiring that distinction cost? | $\min_m c(m)$, over sufficient instruments |
| Can the underlying structure be repaired? | Existence of an admissible successful edit |
| What does repair cost? | Minimum cost over successful edits |

These are not eight independent ideas. A lost distinction is the obstruction `Aleph.Obstruction.O`: equal report and unequal demand. A chosen product evaluator can fail at a point, which is a nonzero $\Delta_E$, while some other decoder still exists. The core separates those two failures. Universal zero defect for the full local report is a different statement again, and joint rejection is zero defect without acceptance. Decoder existence is `Aleph.Obstruction.Factors`. Absence of an obstructing pair does not build the decoder. The empty source is the core's witness that those refusals come apart.

A further observation is a joint report. `Aleph.Refinement.Joint` keeps the old report and the demanded answer. `joint_least` says that a report through which both factor separates every pair the joint report separates. The file states that this is a separation fact. It assigns no cost.

Repair is a different question from either distinction or decoding. An admissible edit has to be exhibited. Its cost is a minimum over the edits that succeed. Knowing that a minimum exists, or knowing the number it attains, is not the same as possessing a successful edit.

The Boolean defect, the norm, the completion, and the priced read are not supplied by the set-level obstruction. The core lists the first layer at which each becomes unavoidable. This paper uses that boundary and does not rebuild the layers.

<a name="volume-ix-section-2"></a>

### 2. The boundary

Each new question admits extra structure.

- **Cost does not follow from distinction.** `Joint` and `joint_least` do not order reports by price. Separating two cases is not a bill for the instrument that separates them. [PricedRefinement.lean](../../fm/lean/Aleph/0.6.4.0.1.PricedRefinement.lean) declares `least_distinguishing_not_cheapest`. The proof was not read and was not compiled.
- **A norm does not follow from a Boolean evaluator.** $\Delta_E \in \{-1,0,1\}$ is integer arithmetic on Boolean verdicts. Volume V's raw mass and its distance to a repair image need a norm and a repair image. The core says the set-level pattern is only a shadow of that geometry. Volume V is [the finite linear manuscript](#volume-v). Its Lean proofs were not read here.
- **Completion does not imply descent.** A compatible thread in a completion can fail to land in the original carrier. Volume IV is [the completion-relative manuscript](#volume-iv). The dyadic owner on disk is [DyadicThreadTopologyPrices.lean](../../fm/lean/Aleph/1.2.0.0.17.DyadicThreadTopologyPrices.lean), which declares `thirdThread_prefix_indistinguishable`, `not_isIntegerThread_thirdThread`, and `dyadic_nonattainment`. Those proofs were not read and were not compiled. The verification receipt still treats the DER-14703 instantiation as conditional.
- **Local green does not establish global correctness.** A face, a stage, a pairwise constraint, or a local evaluator can pass while the global demand fails. That is the level. The chord-square makes one case explicit. It does not replace the other volumes.

### 3. The chord-square

One graph carries the repair questions. Two triangular faces, `v0–v1–v3` and `v0–v3–v2`, share the chord `v0–v3`.

```text
        v1
       /  \
      /    \
    v0------v3
      \    /
       \  /
        v2
```

Five edges receive labels in $\{0,1\}$, and a mask says which labels may be flipped. A vertex labeling fits the edge labels when the XOR of the labels at each edge's ends equals the edge label. Both face parities are computed in $\mathbb{F}_2$. An outer edge changes only its own face. The chord changes both, so its effect on the parity pair is $(1,1)$.

The comparison class is the subsets of the editable edges. Cost is the size of the subset. [DER-342](../../dag/derivations/03_finite_obstruction/der_342_editable_chord_square.md) records the minimum: zero when both parities vanish; one when an editable edge contributes the nonzero pair; two when that contribution is unavailable but both other contribution types are available; infeasible otherwise. Two flips of the same type cancel, so they can be deleted without changing the parity effect. DER-342 names DER-133 as a parent and pins a source revision. No file whose id is DER-133 was found under `dag/derivations/` in this pass. That parent link stays unresolved.

DER-342 records the census of all $1{,}024$ label-and-mask pairs: $256$ of cost zero, $512$ of cost one, $120$ of cost two, and $136$ infeasible. Those figures are the derivation's record. They were not recomputed here.

#### Stage A — Local repair does not imply global repair

Let the face-parity pair be $s = (1,0)$, and let the chord be the only editable edge.

Flipping the chord adds $(1,1)$:

\[
(1,0) + (1,1) = (0,1)
\]

over $\mathbb{F}_2$. The first face is cleared. The second face, which was flat, is not. Leaving the chord alone clears the second face and leaves the first face red. Each face therefore has its own repair, and no single edit repairs both.

The two statements are different:

\[
\forall i\; \exists e_i:\operatorname{Repairs}_i(e_i)
\]

and

\[
\exists e\; \forall i:\operatorname{Repairs}_i(e).
\]

DER-342 names the characterization `local_false_green_iff`: separate face repair succeeds while the global repair fails exactly when only the chord is editable and the face parities differ. A chord flip changes both face parities and leaves their XOR, the outer parity, fixed. An odd outer parity certifies that no chord edit repairs both faces. The same record says $16$ of the $1{,}024$ pairs are of this local-green, global-red kind. The Lean proof was not read.

#### Stage B — Global improvement can require local regression

Permit one outer edge of the second face as well. A two-edge edit then repairs the graph. One recorded order is

\[
(1,0) \longrightarrow (0,1) \longrightarrow (0,0).
\]

The first step flips the chord. It repairs the originally red face and breaks the face that was flat. The second step flips the newly permitted outer edge and clears the face that the first step broke. DER-342 names this `repair_requires_breaking_flat_face`. Either permitted first flip breaks the initially flat second face. A check that counts nonflat faces can stay at one after the chord flip. A check that demands every originally satisfied constraint to stay satisfied rejects that same step.

Monotonic progress on one local diagnostic is not progress toward a global repair. An algorithm that refuses every locally red intermediate can exclude a repair DER-342 records as feasible. The minimum cost of that repair is two. The Lean proof was not read.

#### Stage C — Knowing the cost does not determine the repair

Hide the chord label. The four outer labels and the editable-edge mask stay visible. The two completions, written $\alpha$ and $\omega$, are the two possible chord bits.

[DER-338](../../dag/derivations/03_finite_obstruction/der_338_hidden_chord_square.md) records `equal_finite_cost_iff`: the two completions have the same finite minimum exactly when the visible side parities differ and each face has an editable outer edge. The common minimum is one. The chord's own permission does not enter that criterion. The same record says the successful edit sets are disjoint (`no_common_edit`), including on every mask, because one edit adds the same parity pair to two completions that already differ in both coordinates.

| | Completion $\alpha$ | Completion $\omega$ |
| --- | ---: | ---: |
| Visible report | Same | Same |
| Face defects | $(1,0)$ | $(0,1)$ |
| Minimum repair cost | $1$ | $1$ |
| Successful edits | $A_\alpha$ | $A_\omega$ |

with $A_\alpha \cap A_\omega = \varnothing$. The observer can know the cost and still have no edit that works for both completions.

One case is enough to see it. Set the label of `e01` to one and the other three visible labels to zero. Permit exactly `e01` and `e32`. Chord label zero gives face parities $(1,0)$, and the unique minimum edit flips `e01`. Chord label one gives $(0,1)$, and the unique minimum edit flips `e32`. If a face has more than one editable outer edge, its minimum may have several single-edge realizations. The two sets stay disjoint.

DER-338 also records `observation_resolves_iff`. When both completions are feasible, a deterministic report-only choice of a minimum edit exists exactly when the report separates the two completions. The same separation criterion applies to choosing any successful edit, not only a minimum one. Reading the chord, or reading either full face parity, supplies a separating bit. A full face parity is the visible side parity XOR the hidden chord, so the chord is recovered by XORing with the known side parity. The outer parity, the XOR of the two full face parities, agrees on both completions. In the equal-cost cases the reported minimum cost also agrees. Those two reports do not select the edit.

The former note recorded a finite check of the $512$ visible-label and permission-mask pairs: both completions feasible in $392$, exactly one feasible in $104$, and neither feasible in $16$. Among the $392$, $144$ had equal minima of one and $248$ had unequal minima. DER-338 states the $144$ equal-cost pairs, the $104$ single-feasible pairs, and the $16$ both-infeasible pairs. It does not, in the statement read here, name $248$ by itself; that count is the note's split of the both-feasible pairs. The note also recorded agreement of a live Lean minimum-edit enumeration with direct Rust vertex-label search on all $1{,}024$ completions. That agreement was not re-run.

#### Stage D — Purchase the missing distinction

Keep the visible labels and the mask fixed, and assume both completions have a repair. Three instruments are offered, each at a fixed positive price, and none of them changes the assignment: the chord label at price $c_0$, and the two full face parities at prices $c_1$ and $c_2$. A deterministic policy may choose the next read from earlier answers. It must finish by returning a minimum edit for the actual completion. Its observation cost is the greater of the two completion-path sums. The least such cost is

\[
C_{\mathrm{obs}}^* = \min(c_0, c_1, c_2).
\]

Every instrument at that price is an optimal first read.

The lower bound is the Stage C fact. The two completions begin with the same visible record. A policy that stops immediately returns one edit for both, and DER-338 says no edit succeeds for both. The first read is therefore paid on both paths and costs at least the cheapest instrument. For attainment, buy any read at that price. The chord label separates the completions directly. Either full face parity separates them as well, because it is the XOR of a known side parity and the chord. Each outcome then has a minimum edit, so the policy can stop.

The prices $3$, $2$, and $1$ give an optimal observation cost of $1$, by reading the cheaper face. On the equal-cost pairs, each completion's minimum edit flips one edge. If that flip costs one in the same unit as the reads,

\[
C_{\mathrm{total}}^* = C_{\mathrm{obs}}^* + 1.
\]

The observation optimum itself charges only reads. The total adds the edit.

[DER-339](../../dag/derivations/03_finite_obstruction/der_339_priced_hidden_chord_square.md) records this as `cheapest_adaptive_policy`, `adaptiveOpt_eq_cheapest`, and `equal_unit_total_optimum`, for both completions feasible. It records $10{,}584$ Rust comparisons and rejects $120$ pairs in which at least one completion has no repair. The former note describes those $10{,}584$ comparisons as $392$ both-feasible pairs at each of $27$ price triples. The Lean proofs were not read, and the search was not re-run.

This is one priced instance. It is not a second theory of observation cost. [DER-340](../../dag/derivations/03_finite_obstruction/der_340_priced_observation.md) already records the finite priced-observation calculus: fixed suites, an adaptive Bellman value, optimal decision trees, and an infeasibility criterion, and it says that record contains $99$ checked Lean theorems. The module it names is [PricedObservation.lean](https://github.com/dbccpage/omega_codex/blob/5eb6fab6adefea30ec142e2a336baf157911a226/fm/lean/Math/InformationTheory/PricedObservation.lean). Those theorems were not read and were not counted again. The chord-square does not rebuild them.

### 4. Owners already on disk

The canonical map is the [integration note](https://github.com/dbccpage/omega_codex/blob/5eb6fab6adefea30ec142e2a336baf157911a226/atlas/papers/000_anomalon_cosmos/ANA-005-LGGR/LGGR_ALEPH/LGGR_ALEPH_INTEGRATION.md). The rows below are files opened in this pass. Opening a file is not a build receipt.

| Owner | File opened | What Volume IX uses it for |
| --- | --- | --- |
| `Aleph.Obstruction` | [0.0.0.0.3.Obstruction.lean](https://github.com/dbccpage/omega_codex/blob/5eb6fab6adefea30ec142e2a336baf157911a226/fm/lean/Aleph/0.0.0.0.3.Obstruction.lean) | `O`, `Factors`, and `O_blocks_factors` were present. A witnessed obstruction blocks a total decoder. The proof was not read. |
| `Aleph.Refinement` | [0.0.0.0.4.Refinement.lean](https://github.com/dbccpage/omega_codex/blob/5eb6fab6adefea30ec142e2a336baf157911a226/fm/lean/Aleph/0.0.0.0.4.Refinement.lean) | `Joint`, `joint_adequate`, `joint_eq_iff`, and `joint_least` were read as statements. No cost is defined there. |
| `Aleph.Relation` | [0.0.0.0.1.Relation.lean](https://github.com/dbccpage/omega_codex/blob/5eb6fab6adefea30ec142e2a336baf157911a226/fm/lean/Aleph/0.0.0.0.1.Relation.lean) | `SameAt`, `CriterionRefines`, `infCriterion`, `supCriterion`, `criterion_bounds_need_not_be_represented`, and `finite_nested_attains_infCriterion` are declared. The proofs were not read. |
| `EvaluatorGluingDefect` | [1.1.0.0.21.EvaluatorGluingDefect.lean](../../fm/lean/Aleph/1.1.0.0.21.EvaluatorGluingDefect.lean) | Boolean $\Delta$ and the count identities, including `universal_zero_defect_factors` and `singleton_factors_despite_defect`. The proofs were not read. |
| `ContextualRepair` | [0.1.3.2.0.ContextualRepair.lean](https://github.com/dbccpage/omega_codex/blob/5eb6fab6adefea30ec142e2a336baf157911a226/fm/lean/Aleph/0.1.3.2.0.ContextualRepair.lean) | `executed_pair_repair` is declared. The body was not read. |
| `RepairWitnesses` | [0.8.2.1.1.RepairWitnesses.lean](../../fm/lean/Aleph/0.8.2.1.1.RepairWitnesses.lean) | `WitnessedExactRepair` is separated from `ExactRepairStatusOnly` by the declarations that were seen. The proofs were not read. |
| `PricedRefinement` | [0.6.4.0.1.PricedRefinement.lean](../../fm/lean/Aleph/0.6.4.0.1.PricedRefinement.lean) | `least_distinguishing_not_cheapest` is the declared split between least refinement and cheapest refinement. The proof was not read. |
| Organizational gluing | [Volume II](#volume-ii) | The product defect and the boundary counterexample. `weak_boundary_sufficiency_does_not_force_factorization`, `boundary_carrier_mixing_blocks_quotient_factorization`, and `boundary_carrier_mixing_forces_lggr` are declared in that volume's Lean sources. The proofs were not read. This is not the constraint triangle below. |

`DyadicThreadTopologyPrices` is cited in §2. Volume I's kernel calculus, Volume V's norm geometry, and Volumes VI–VIII stay in their manuscripts. The [claim crosswalk](https://github.com/dbccpage/omega_codex/blob/5eb6fab6adefea30ec142e2a336baf157911a226/atlas/papers/000_anomalon_cosmos/ANA-005-LGGR/LGGR_ALEPH/LGGR_CLAIM_CROSSWALK.tsv) still has unresolved inventory rows for VI–VIII. The [verification receipt](https://github.com/dbccpage/omega_codex/blob/5eb6fab6adefea30ec142e2a336baf157911a226/atlas/papers/000_anomalon_cosmos/ANA-005-LGGR/LGGR_ALEPH/LGGR_VERIFICATION_RECEIPT.md) says those claims were not verified. This paper does not discharge them.

### 5. Pairwise green is not the action-selection construction

`PairwiseGlobalObstruction` is on disk at [0.4.1.13.9.PairwiseGlobalObstruction.lean](../../fm/lean/Aleph/0.4.1.13.9.PairwiseGlobalObstruction.lean). The namespace is `PairwiseGlobalObstruction`. The three theorems were read.

A point has three Boolean coordinates. The constraints are $a = b$, $b = c$, and $c \ne a$. `pairs_satisfiable` says every pair of those constraints has a solution. `singleton_projections_full` says each constraint meets every value of the coordinates it talks about. `no_global_assignment` says no point satisfies all three. The file prints axioms. It was not compiled here.

That is a pairwise-satisfiable, globally unsatisfiable constraint triangle. It is the owner located for pairwise green and global red on this carrier. It does not talk about sets of successful actions, and it does not say that pairwise intersections of those sets can be nonempty while the triple intersection is empty.

The action-selection formulation was not added. No new obstruction calculus was introduced.

Two other names were checked and were not adopted as that owner. `council_flip` in [0.3.5.3.0.Papers009to014.lean](../../fm/lean/Aleph/0.3.5.3.0.Papers009to014.lean) is a Boolean selector identity. The council arithmetic in [1.1.0.0.201.LggrVIII.lean](../../fm/lean/Aleph/1.1.0.0.201.LggrVIII.lean), including `disagreement_preserving_side_channel_council_vs_collapsing_consensus`, compares integer floors on a fixed example. Neither statement is the action-set obstruction. Their proofs were not read.

The path `fm/lean/Math/CognitiveWarfare/Source/PairwiseGlobalObstruction.lean`, named from the cognitive-warfare migration notes, was absent. The Aleph file above is the source that was read. `dag/derivations/cw_migration/` records DER-10577 against the migration. That derivation file was not used as a proof receipt here.

Organizational evaluator gluing remains Volume II. Council mathematics remains the declarations just named. Neither was extended.

### 6. Not added

- No new obstruction calculus, and no `LGGRExamples` root.
- Priced observation was not rebuilt. DER-340 and `PricedObservation.lean` remain the owners.
- The action-selection witness was not stated as a theorem.
- `Muse001LggrCore.lean`, `Muse002Correspondence.lean`, and `Muse003Criterion.lean` were not promoted. They stay historical, next to [lggr_controls.py](https://github.com/dbccpage/omega_codex/blob/5eb6fab6adefea30ec142e2a336baf157911a226/atlas/papers/000_anomalon_cosmos/ANA-005-LGGR/LGGR_ALEPH/lggr_controls.py) and the verification receipt.
- The recommended later layout, with `code/`, `lean4/`, `evidence/`, and `archive/`, was not carried out.

The chord notes [editable_chord_square.md](https://github.com/dbccpage/omega_codex/blob/5eb6fab6adefea30ec142e2a336baf157911a226/atlas/papers/000_anomalon_cosmos/ANA-005-LGGR/editable_chord_square.md), [hidden_chord_square.md](https://github.com/dbccpage/omega_codex/blob/5eb6fab6adefea30ec142e2a336baf157911a226/atlas/papers/000_anomalon_cosmos/ANA-005-LGGR/hidden_chord_square.md), and [priced_hidden_chord_square.md](https://github.com/dbccpage/omega_codex/blob/5eb6fab6adefea30ec142e2a336baf157911a226/atlas/papers/000_anomalon_cosmos/ANA-005-LGGR/priced_hidden_chord_square.md) point to the original ANA-005 exposition. Their historical ownership and references are unchanged.

---

## Two Rules consolidation — 2027-01-01 (TRC)

Source evidence: the 20-round Symbol Game experiment, frozen at
`22e3409a931efa6075da462b3f92f74f60acf1c1`
(`experiments/sg0/the_two_rules/expedition_i/`, PR #1970):
20 settled rounds, 12 parsed responses, 9 executed finite checks,
3 refused checks, 8 rounds without an executed check.
`AuthorityEffect: None` throughout. The experiment did **not**
establish exhaustiveness of the two rules, a third primitive rule,
or the emergence of GR or QM. Exhaustiveness of R1/R2 remains
**OPEN**.

Canonical owner of the shared mathematics consolidated here:
`fm/lean/Aleph/TwoRulesConsolidation.lean`
(`Aleph.TwoRulesConsolidation`, Lean core only), together with the
pre-existing owners it references and does not restate:
`Aleph.Obstruction` (descent to the realized-report quotient),
`Aleph.Refinement` (`Joint`, `joint_kernel_iff_inter`,
`factors_trans`), `AlephCore.RepairMinimality`
(`demand_change_ne_obstruction_removal`),
`AlephCore.ExecutableObstructionSearch`, and
`FutureFaithfulCompression` (future faithfulness for partial
tables).

### Coverage: two different "local green" phenomena, kept separate

The experiment sharpens, and this paper keeps separate, two
phenomena that must not be merged:

1. **Local green because the conflicting cases remain unobserved**
   (coverage defect). TR-008 and TR-016: every performed comparison
   can be locally green while an unperformed comparison carries
   the obstruction. Status: U (unresolved), owned formally by
   `TwoRulesConsolidation.ObstructionStatus` /
   `tr016_hidden_obstruction`. Absence of an observed witness is
   not a certification of absence; equally, partial coverage does
   not prohibit certification by an independent proof.
2. **Local green despite complete local coverage, with no
   compatible global realization** (gluing defect). This is this
   paper's existing false-green theorem (Vol V §3) and the
   evaluator-gluing / moving-witness material: coverage is total,
   the status is A locally, and the obstruction is global
   (e.g. `bell_local_green_global_red`, `globallyGreen_iff_exact`).

TR-016's "minimum three statuses" claim is therefore scoped: W/A/U
is an epistemic trichotomy for *coverage reporting*, not a third
mathematical phenomenon alongside (1) and (2), and on complete
tables U is empty (TR-018).
