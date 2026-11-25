# prose bundle for atlas/archive/100_lggr/010_lggr_i_evaluated_path_kernels

Part 1. Unique sources: 34.

## `atlas/archive/100_lggr/010_lggr_i_evaluated_path_kernels/lggr_i_evaluated_path_kernels.md`

- original: `atlas/archive/100_lggr/010_lggr_i_evaluated_path_kernels/lggr_i_evaluated_path_kernels.md`
- sha256: `61fc190488b43d777719a5e9aa97d58ea964a3e918040e9908bcc7c336aa43ec`
- words: 2077

```markdown
# Local Green, Global Red I

## Evaluated Path Kernels for Composed Agent Reliability

**Author:** Jeremy H. Carroll

**Date:** 2026-10-15

**Version:** 1.2.4

**DOI:** [10.5281/zenodo.22881911](https://zenodo.org/records/22881911) (lineage / previous version: [10.5281/zenodo.20675803](https://doi.org/10.5281/zenodo.20675803))

## Abstract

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

## 1. Finite setup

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

## 2. The evaluator defect

### 2.1 Definition and normal forms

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

### 2.2 Five-trace example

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

### 2.3 Exact sample identities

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

These formulas show both the value and the limit of aggregate rates. LPR and
GPR determine the signed balance \(n_+-n_-\), but not the absolute defect
count \(n_-+n_+\). A sample containing one NGD and one PGD has zero signed
defect while retaining two pointwise discrepancies.

Global failures split into two disjoint classes:

\[
\#\{E_g=0\}=n_-+\#\{L=0,E_g=0\}.
\]

NGD therefore measures the locally passing part of global failure; it is not
the global-failure rate itself.

## 3. Conditional kernel composition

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

## 4. Residual decomposition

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

![Finite defect diagnostics and model curves](public_export/figure_lggr_phase_boundary.png)

## 5. Information retained by a dashboard

The finite Boolean model permits sharper statements than a two-rate summary.
The claim identifiers below match the Lean root module and the claim ledger.

1. **E3–E4.** Local pass count alone does not determine the global pass count,
   NGD count, or signed defect. A quotient that remembers only the local
   verdict cannot carry \(E_g\) or \(\Delta_E\).
2. **E5–E8.** NGD, PGD, and ZDR have the normal forms in Section 2.
   EGD is NGD plus PGD, while the signed defect is PGD minus NGD.
3. **E9–E11.** LPR and GPR do not determine EGD. EGD together with signed
   defect reconstructs the oriented defect counts, and NGD count is bounded
   by the local-pass count.
4. **E12–E16.** The pair \((L,E_g)\) carries the defect packet
   \((\Delta_E,\mathrm{kind})\). The packet alone does not recover the two
   absolute verdicts, but the packet plus either one does. Three diagnostic
   classes exist, so no single Boolean key can encode the exact diagnostic
   quotient.
5. **E17–E18.** A collision under an observed carrier becomes a zero-relation
   in the induced quotient, and global failures partition into NGD and
   local-red/global-red traces.

These are statements about information in finite records. They do not assess
whether the evaluators themselves are semantically adequate.

## 6. Proposal-weighted paths

Let a proposal mechanism assign non-negative mass \(P_\theta(\gamma)\), with
cost \(C(\gamma)\) and risk \(R(\gamma)\). One useful finite kernel is

\[
Z_\theta(b\mid a)=
\sum_{\gamma\in\Omega(a,b)}
E(\gamma)P_\theta(\gamma)
\exp[-\lambda C(\gamma)-\mu R(\gamma)],
\]

where \(\lambda,\mu\ge0\). For the displayed proposal–cost–risk kernel, G2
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

## 7. Two conditional engineering models

### 7.1 Active support density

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

### 7.2 Product and mixture aggregation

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

## 8. Carrier collisions

Let \(\pi:\Omega\to P\) record only a finite packet. An evaluator is
packet-bounded when it has the form \(e\circ\pi\). If
\(\pi(\gamma)=\pi(\gamma')\), every packet-bounded evaluator gives the same
verdict on the pair. Therefore, if a target verdict differs on a packet
fiber, no packet-bounded evaluator realizes that target exactly.

For two local carriers, let
\(\Pi(\gamma_2,\gamma_1)=(\pi_2(\gamma_2),\pi_1(\gamma_1))\).
The local product is constant on every \(\Pi\)-fiber. If such a fiber is
locally green but contains two different global verdicts, one member has
\(\Delta_E=-1\). Any downstream map applied only after \(\Pi\) preserves the
collision. Conversely, when \(E_g\) is constant on every fiber, the diagnostic
pair \((L,E_g)\) descends to the packet quotient.

These statements explain a finite information ceiling. They neither identify
the correct packet nor prove that any deployed packet has the required
collision.

## 9. Falsification protocol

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

## 10. Executable evidence

The Python module implements the finite data structures, defect metrics,
weight modes, composition checks, expert models, and observed detector
warnings. The tests include invalid-input refusal, mutation injection,
cancellation fixtures, and headless execution of all notebooks.

The nested Lean project formally mechanizes the Boolean trichotomy, sample-count
identities, integer-weight composition and residual identities, diagnostic
quotient results, detector count identities, and carrier-collision theorems.
The root module in the `lean4` directory names the declarations by ledger ID.
`docs/lean_claim_map.md` states the exact mechanization boundary.

Neither a Python test nor a Lean build supplies the empirical observations
required by Section 9.

## 11. Conclusion

The central calculation is small:
\(\Delta_E=E_g-E_1E_2\). Its value is that it separates three questions that
a local pass rate conflates: whether local checks passed, whether the global
check passed, and whether those verdicts agree under composition. Under an
explicit path decomposition and factorization hypotheses, evaluated path
kernels compose. When evaluator factorization fails, the exact signed
residual records the failure, while pointwise counts prevent cancellation
from looking clean.

The result is a finite diagnostic calculus. Its next scientific step is a
prospective, held-out experiment with independently justified evaluators.

## References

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

```

## `atlas/archive/100_lggr/010_lggr_i_evaluated_path_kernels/lggr_i_evaluated_path_kernels.tex`

- original: `atlas/archive/100_lggr/010_lggr_i_evaluated_path_kernels/lggr_i_evaluated_path_kernels.tex`
- sha256: `6be7f5194d4cc188852ecd8e785165a78b766019873a63a4aa7149540ad999a7`
- words: 3059

```tex
% Options for packages loaded elsewhere
\PassOptionsToPackage{unicode}{hyperref}
\PassOptionsToPackage{hyphens}{url}
\PassOptionsToPackage{dvipsnames,svgnames,x11names}{xcolor}
\documentclass[
  11pt,
]{article}
\pdftrailerid{}
\usepackage{xcolor}
\usepackage{amsmath,amssymb}
\setcounter{secnumdepth}{-\maxdimen} % remove section numbering
\usepackage{iftex}
\ifPDFTeX
  \usepackage[T1]{fontenc}
  \usepackage[utf8]{inputenc}
  \usepackage{textcomp} % provide euro and other symbols
\else % if luatex or xetex
  \usepackage{unicode-math} % this also loads fontspec
  \defaultfontfeatures{Scale=MatchLowercase}
  \defaultfontfeatures[\rmfamily]{Ligatures=TeX,Scale=1}
\fi
\usepackage{lmodern}
\ifPDFTeX\else
  % xetex/luatex font selection
\fi
% Use upquote if available, for straight quotes in verbatim environments
\IfFileExists{upquote.sty}{\usepackage{upquote}}{}
\IfFileExists{microtype.sty}{% use microtype if available
  \usepackage[]{microtype}
  \UseMicrotypeSet[protrusion]{basicmath} % disable protrusion for tt fonts
}{}
\makeatletter
\@ifundefined{KOMAClassName}{% if non-KOMA class
  \IfFileExists{parskip.sty}{%
    \usepackage{parskip}
  }{% else
    \setlength{\parindent}{0pt}
    \setlength{\parskip}{6pt plus 2pt minus 1pt}}
}{% if KOMA class
  \KOMAoptions{parskip=half}}
\makeatother
\usepackage{longtable,booktabs,array}
\usepackage{calc} % for calculating minipage widths
% Correct order of tables after \paragraph or \subparagraph
\usepackage{etoolbox}
\makeatletter
\patchcmd\longtable{\par}{\if@noskipsec\mbox{}\fi\par}{}{}
\makeatother
% Allow footnotes in longtable head/foot
\IfFileExists{footnotehyper.sty}{\usepackage{footnotehyper}}{\usepackage{footnote}}
\makesavenoteenv{longtable}
\usepackage{graphicx}
\makeatletter
\newsavebox\pandoc@box
\newcommand*\pandocbounded[1]{% scales image to fit in text height/width
  \sbox\pandoc@box{#1}%
  \Gscale@div\@tempa{\textheight}{\dimexpr\ht\pandoc@box+\dp\pandoc@box\relax}%
  \Gscale@div\@tempb{\linewidth}{\wd\pandoc@box}%
  \ifdim\@tempb\p@<\@tempa\p@\let\@tempa\@tempb\fi% select the smaller of both
  \ifdim\@tempa\p@<\p@\scalebox{\@tempa}{\usebox\pandoc@box}%
  \else\usebox{\pandoc@box}%
  \fi%
}
% Set default figure placement to htbp
\def\fps@figure{htbp}
\makeatother
\setlength{\emergencystretch}{3em} % prevent overfull lines
\providecommand{\tightlist}{%
  \setlength{\itemsep}{0pt}\setlength{\parskip}{0pt}}
% obstruction_preamble.tex — shared house style for ALL papers.
% Engine: pdfLaTeX (portable, no font cache). Injected by pandoc (see makefile).
% pandoc loads fontenc(T1)+inputenc(utf8) before this; hyperref after (so we set
% link colors via pandoc -V flags, not here).

% ---- Fonts & math ----
\IfFileExists{lmodern.sty}{\usepackage{lmodern}}{}   % Latin Modern if present
\usepackage{amsmath,amssymb,amsthm}                  % \mathbb \mathfrak \square ...
\usepackage{microtype}

% ---- Over-wide \boxed kernel statements shrink to fit the text width ----
% A long \boxed{\text{...}} line can exceed \linewidth because \text does not
% line-break in math mode. "max width=\linewidth" scales down ONLY boxes that
% are wider than the text block; short math boxes are left at natural size.
% One place, all papers.
\usepackage{adjustbox}
\let\oboldboxed\boxed
\renewcommand{\boxed}[1]{\adjustbox{max width=\linewidth}{\oboldboxed{#1}}}
\setlength{\emergencystretch}{3em}

% ---- Line breaking for verbatim and code blocks ----
\usepackage{fancyvrb}

% ---- Safe line breaking for typewriter font & long URLs/DOIs ----
\usepackage[htt]{hyphenat}
\usepackage{xurl}
\usepackage[hyphens]{url}


% ---- Flawless fix: literal Unicode (ℓ¹ Φ₁ κ¹ ⊗ →) in TEXT mode ----
% In $...$ these already work; this maps stray text-mode glyphs to math so
% nothing renders blank and you never rewrite source. If a build ever says
% "Unicode character X not set up", add one line here for that glyph.
\usepackage{newunicodechar}
\newcommand{\um}[1]{\ensuremath{#1}}
\newunicodechar{ℓ}{\um{\ell}}
\newunicodechar{Φ}{\um{\Phi}}\newunicodechar{φ}{\um{\varphi}}
\newunicodechar{Ψ}{\um{\Psi}}\newunicodechar{ψ}{\um{\psi}}
\newunicodechar{⇔}{\um{\Leftrightarrow}}
\newunicodechar{Γ}{\um{\Gamma}}\newunicodechar{γ}{\um{\gamma}}
\newunicodechar{Ω}{\um{\Omega}}\newunicodechar{ω}{\um{\omega}}
\newunicodechar{κ}{\um{\kappa}}\newunicodechar{χ}{\um{\chi}}
\newunicodechar{Λ}{\um{\Lambda}}\newunicodechar{λ}{\um{\lambda}}
\newunicodechar{Θ}{\um{\Theta}}\newunicodechar{θ}{\um{\theta}}
\newunicodechar{Δ}{\um{\Delta}}\newunicodechar{δ}{\um{\delta}}
\newunicodechar{Σ}{\um{\Sigma}}\newunicodechar{σ}{\um{\sigma}}
\newunicodechar{Π}{\um{\Pi}}\newunicodechar{π}{\um{\pi}}
\newunicodechar{α}{\um{\alpha}}\newunicodechar{β}{\um{\beta}}
\newunicodechar{ε}{\um{\varepsilon}}\newunicodechar{μ}{\um{\mu}}
\newunicodechar{ρ}{\um{\rho}}\newunicodechar{τ}{\um{\tau}}
\newunicodechar{ν}{\um{\nu}}\newunicodechar{ξ}{\um{\xi}}
\newunicodechar{ζ}{\um{\zeta}}\newunicodechar{η}{\um{\eta}}
\newunicodechar{ℝ}{\um{\mathbb{R}}}\newunicodechar{ℚ}{\um{\mathbb{Q}}}
\newunicodechar{ℤ}{\um{\mathbb{Z}}}\newunicodechar{ℕ}{\um{\mathbb{N}}}
\newunicodechar{ℂ}{\um{\mathbb{C}}}
\newunicodechar{𝒟}{\um{\mathcal{D}}}
\newunicodechar{→}{\um{\to}}\newunicodechar{↦}{\um{\mapsto}}
\newunicodechar{≤}{\um{\leq}}\newunicodechar{≥}{\um{\geq}}
\newunicodechar{≠}{\um{\neq}}\newunicodechar{≈}{\um{\approx}}
\newunicodechar{≅}{\um{\cong}}\newunicodechar{≡}{\um{\equiv}}
\newunicodechar{⊗}{\um{\otimes}}\newunicodechar{⊕}{\um{\oplus}}
\newunicodechar{∘}{\um{\circ}}\newunicodechar{∂}{\um{\partial}}
\newunicodechar{∇}{\um{\nabla}}\newunicodechar{∑}{\um{\sum}}
\newunicodechar{∏}{\um{\prod}}\newunicodechar{∞}{\um{\infty}}
\newunicodechar{⊆}{\um{\subseteq}}\newunicodechar{⊂}{\um{\subset}}
\newunicodechar{⊇}{\um{\supseteq}}\newunicodechar{∈}{\um{\in}}
\newunicodechar{∉}{\um{\notin}}\newunicodechar{∩}{\um{\cap}}
\newunicodechar{∪}{\um{\cup}}\newunicodechar{∖}{\um{\setminus}}
\newunicodechar{∅}{\um{\varnothing}}\newunicodechar{⊥}{\um{\perp}}
\newunicodechar{∀}{\um{\forall}}\newunicodechar{∃}{\um{\exists}}
\newunicodechar{±}{\um{\pm}}\newunicodechar{×}{\um{\times}}\newunicodechar{−}{\um{-}}
\newunicodechar{·}{\um{\cdot}}\newunicodechar{√}{\um{\surd}}
\newunicodechar{⟨}{\um{\langle}}\newunicodechar{⟩}{\um{\rangle}}
\newunicodechar{≪}{\um{\ll}}\newunicodechar{≫}{\um{\gg}}
\newunicodechar{∝}{\um{\propto}}\newunicodechar{≜}{\um{\triangleq}}
\newunicodechar{⇒}{\um{\Rightarrow}}\newunicodechar{⇐}{\um{\Leftarrow}}
\newunicodechar{∧}{\um{\wedge}}\newunicodechar{∨}{\um{\vee}}
\newunicodechar{⟺}{\um{\iff}}\newunicodechar{□}{\um{\square}}
\newunicodechar{⊔}{\um{\sqcup}}\newunicodechar{…}{\dots}\newunicodechar{‖}{\um{\Vert}}
\newunicodechar{▼}{\um{\blacktriangledown}}\newunicodechar{«}{\guillemotleft}\newunicodechar{»}{\guillemotright}
\newunicodechar{─}{--}\newunicodechar{│}{|}\newunicodechar{┌}{+}\newunicodechar{┐}{+}\newunicodechar{┼}{+}
\newunicodechar{═}{=}\newunicodechar{║}{\um{\parallel}}\newunicodechar{̄}{\={}}
\newunicodechar{⟹}{\um{\implies}}\newunicodechar{⟸}{\um{\impliedby}}
\newunicodechar{⁰}{\textsuperscript{0}}\newunicodechar{¹}{\textsuperscript{1}}
\newunicodechar{²}{\textsuperscript{2}}\newunicodechar{³}{\textsuperscript{3}}
\newunicodechar{⁴}{\textsuperscript{4}}\newunicodechar{⁵}{\textsuperscript{5}}
\newunicodechar{⁶}{\textsuperscript{6}}\newunicodechar{⁷}{\textsuperscript{7}}
\newunicodechar{⁸}{\textsuperscript{8}}\newunicodechar{⁹}{\textsuperscript{9}}
\newunicodechar{⁻}{\textsuperscript{-}}\newunicodechar{⁺}{\textsuperscript{+}}
\newunicodechar{ⁿ}{\textsuperscript{n}}
\newunicodechar{₀}{\textsubscript{0}}\newunicodechar{₁}{\textsubscript{1}}\newunicodechar{ᵀ}{\textsuperscript{T}}
\newunicodechar{₂}{\textsubscript{2}}\newunicodechar{₃}{\textsubscript{3}}
\newunicodechar{ₜ}{\textsubscript{t}}\newunicodechar{ₑ}{\textsubscript{e}}\newunicodechar{ₙ}{\textsubscript{n}}

% ---- Geometry & spacing ----
\usepackage{geometry}\geometry{letterpaper,margin=1in}
\setlength{\parindent}{0pt}\setlength{\parskip}{0.55\baselineskip}\linespread{1.04}

% ---- Palette ----
\usepackage{xcolor}
\definecolor{oblink}{HTML}{1A4D8F}\definecolor{obrule}{HTML}{C2CCD6}
\definecolor{obboxbg}{HTML}{F6F8FA}
\definecolor{obproven}{HTML}{1B7F4B}   % PROVEN / DERIVED / STANDARD
\definecolor{obconj}{HTML}{B45309}     % CONJECTURE / OPEN / FALSE
\definecolor{obdef}{HTML}{6B21A8}      % DEFINITION / INTERPRETIVE
\definecolor{obneutral}{HTML}{475569}

% ---- Headings ----
\usepackage{titlesec}
\titleformat{\section}{\Large\bfseries}{\thesection}{0.6em}{}
\titleformat{\subsection}{\large\bfseries}{\thesubsection}{0.6em}{}
\titleformat{\subsubsection}{\normalsize\bfseries}{\thesubsubsection}{0.6em}{}
\titlespacing*{\section}{0pt}{1.4em}{0.5em}
\titlespacing*{\subsection}{0pt}{1.1em}{0.4em}

% ---- Theorem environments (for when you adopt semantic theorems) ----
\theoremstyle{plain}
\newtheorem{theorem}{Theorem}[section]
\newtheorem{lemma}[theorem]{Lemma}
\newtheorem{proposition}[theorem]{Proposition}
\newtheorem{corollary}[theorem]{Corollary}
\newtheorem{conjecture}[theorem]{Conjecture}
\theoremstyle{definition}\newtheorem{definition}[theorem]{Definition}
\theoremstyle{remark}\newtheorem*{remark}{Remark}

% ---- Blockquotes -> one uniform left-ruled callout ----
% pandoc wraps every `>` block (your theorems, Status notes, caveats) in `quote`.
\usepackage{mdframed}
\renewenvironment{quote}{%
  \begin{mdframed}[linewidth=0pt,leftline=true,linecolor=obrule,
    rightline=false,topline=false,bottomline=false,
    innerleftmargin=1em,innerrightmargin=0.8em,innertopmargin=0.5em,
    innerbottommargin=0.5em,skipabove=0.6em,skipbelow=0.6em,
    backgroundcolor=obboxbg]\small}{\end{mdframed}}

% ---- Claim-type tag macro ----
\newcommand{\claimtag}[2]{{\small\sffamily\bfseries\color{#1}[#2]}}

% ---- Inline code / file references -> standard breakable typewriter font ----
\DeclareRobustCommand{\texttt}[1]{%
  \ifmmode
    \mathtt{#1}%
  \else
    {\ttfamily\small\renewcommand{\_}{\symbol{95}\allowbreak}#1}%
  \fi}



% ---- "What this does not claim" box ----
\usepackage[most]{tcolorbox}
\newtcolorbox{nonclaim}{colback=obboxbg,colframe=obrule,boxrule=0.6pt,arc=2pt,
  left=1em,right=1em,top=0.5em,bottom=0.5em,
  title={What this does not claim},fonttitle=\bfseries,
  coltitle=black,colbacktitle=obboxbg}

% ---- Tables ----
\usepackage{booktabs}\renewcommand{\arraystretch}{1.15}
\usepackage{etoolbox}
% Compact tables, and let over-long \mathsf{CamelCase} status identifiers wrap
% inside cells. In math, \mathsf{ContinuumShadowBecomesFakeAuthority} is a single
% unbreakable atom and overruns narrow pandoc columns. Scoped to tables only, we
% re-render \mathsf as a sequence of per-word \mathsf atoms split before each
% interior capital and joined by \allowbreak, so the identifier wraps at the math
% top level (an \allowbreak between atoms IS a legal break in inline math; a text
% \mbox/\seqsplit is not). Also shrink the table font and tighten column padding.
% Body math is untouched; table cells carry only plain ASCII identifiers, so the
% splitter is emoji-safe. One place, all papers.
\let\obmathsforig\mathsf
\ExplSyntaxOn
\tl_new:N \l__obt_run_tl
\int_new:N \l__obt_i_int
\cs_new_protected:Npn \__obt_emit:
  {
    \tl_if_empty:NF \l__obt_run_tl
      {
        \int_compare:nNnT { \l__obt_i_int } > { 1 } { \allowbreak }
        \exp_args:NV \obmathsforig \l__obt_run_tl
        \int_incr:N \l__obt_i_int
        \tl_clear:N \l__obt_run_tl
      }
  }
\cs_new_protected:Npn \obtablesf #1
  {
    \tl_clear:N \l__obt_run_tl
    \int_set:Nn \l__obt_i_int { 1 }
    \tl_map_inline:nn {#1}
      {
        \str_if_eq:eeT { \str_uppercase:n {##1} } {##1}
          { \str_if_eq:eeF { \str_lowercase:n {##1} } {##1} { \__obt_emit: } }
        \tl_put_right:Nn \l__obt_run_tl {##1}
      }
    \__obt_emit:
  }
\ExplSyntaxOff
\AtBeginEnvironment{longtable}{\small\setlength{\tabcolsep}{4pt}\let\mathsf\obtablesf}
\AtBeginEnvironment{tabular}{\let\mathsf\obtablesf}

% ---- Title block polish (pandoc \maketitle) ----
% Title and subtitle both centered under each other. Body metadata stays plain
% roman (never a monospaced identity dump). Public monographs must not put
% internal programme IDs (PO-xxx, GS-xxx, …) in the title line.
\usepackage{titling}
\newcommand{\obsubtitle}{}
% Capture pandoc's \subtitle{...} (provide later is a no-op once this is defined).
\newcommand{\subtitle}[1]{\gdef\obsubtitle{#1}}
\pretitle{\begin{center}\LARGE\bfseries}
\posttitle{%
  \par
  \ifx\obsubtitle\empty\else
    \vskip0.4em
    {\large\itshape \obsubtitle\par}%
  \fi
  \end{center}\vskip0.75em}
\preauthor{\begin{center}\large}\postauthor{\par\end{center}}
\predate{\begin{center}\normalsize}\postdate{\par\end{center}\vskip0.5em\hrule\vskip1em}

% ---- Status-box markers (emoji rendered as text glyphs; one place, all papers) ----
\newunicodechar{§}{\S}
\newunicodechar{–}{--}
\newunicodechar{—}{---}
\newunicodechar{‘}{`}
\newunicodechar{’}{'}
\newunicodechar{“}{``}
\newunicodechar{”}{''}
\newunicodechar{✅}{\um{\checkmark}}
\newunicodechar{⚠}{\textbf{!}}
\newunicodechar{☣}{\um{\boxtimes}}
\newunicodechar{⊣}{\um{\dashv}}
\newunicodechar{🔷}{\textcolor{oblink}{\um{\blacklozenge}}}
\newunicodechar{️}{}
\usepackage{bookmark}
\IfFileExists{xurl.sty}{\usepackage{xurl}}{} % add URL line breaks if available
\urlstyle{same}
\hypersetup{
  colorlinks=true,
  linkcolor={oblink},
  filecolor={Maroon},
  citecolor={oblink},
  urlcolor={oblink},
  pdfcreator={LaTeX via pandoc}}

\author{}
\date{}

\hypersetup{
  pdftitle={Local Green, Global Red I: Evaluated Path Kernels for Composed Agent Reliability},
  pdfauthor={Jeremy H. Carroll},
  pdfsubject={Version 1.2.4; 2026-10-15; preprint; Zenodo lineage DOI 10.5281/zenodo.20675803},
  pdfkeywords={evaluated path kernels, evaluator gluing defect, finite sample identities, Lean 4, reproducible research, composed agents, AI reliability}
}
\begin{document}

\section{Local Green, Global Red I}\label{local-green-global-red-i}

\subsection{Evaluated Path Kernels for Composed Agent Reliability}\label{evaluated-path-kernels-for-composed-agent-reliability}

\textbf{Author:} Jeremy H. Carroll

\textbf{Date:} 2026-10-15

\textbf{Version:} 1.2.4

\textbf{DOI:} \href{https://zenodo.org/records/22881911}{10.5281/zenodo.22881911} (lineage / previous version: \href{https://doi.org/10.5281/zenodo.20675803}{10.5281/zenodo.20675803})

\subsection{Abstract}\label{abstract}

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

\subsection{1. Finite setup}\label{finite-setup}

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

\subsection{2. The evaluator defect}\label{the-evaluator-defect}

\subsubsection{2.1 Definition and normal forms}\label{definition-and-normal-forms}

Define

\[
\Delta_E(\gamma_2,\gamma_1)=E_g-E_1E_2.
\]

Because \(E_g,L\in\{0,1\}\), exactly one of three cases occurs:

\begin{longtable}[]{@{}lrrr@{}}
\toprule\noalign{}
Name & \(\Delta_E\) & Local joint verdict & Global verdict \\
\midrule\noalign{}
\endhead
\bottomrule\noalign{}
\endlastfoot
negative gluing defect (NGD) & \(-1\) & \(1\) & \(0\) \\
zero defect residual (ZDR) & \(0\) & \(0\) or \(1\) & same as \(L\) \\
positive gluing defect (PGD) & \(+1\) & \(0\) & \(1\) \\
\end{longtable}

Thus ``local green, global red'' is precisely the NGD case. One instance,
\((E_1,E_2,E_g)=(1,1,0)\), is already a counterexample to the implication
\(E_1=E_2=1\Rightarrow E_g=1\).

\subsubsection{2.2 Five-trace example}\label{five-trace-example}

This worked example records the absolute local and global verdicts so that the
defect can be recomputed, rather than reporting only a pass-rate total.

\begin{longtable}[]{@{}
  >{\raggedleft\arraybackslash}p{(\linewidth - 12\tabcolsep) * \real{0.1481}}
  >{\raggedleft\arraybackslash}p{(\linewidth - 12\tabcolsep) * \real{0.1481}}
  >{\raggedleft\arraybackslash}p{(\linewidth - 12\tabcolsep) * \real{0.1481}}
  >{\raggedleft\arraybackslash}p{(\linewidth - 12\tabcolsep) * \real{0.1481}}
  >{\raggedleft\arraybackslash}p{(\linewidth - 12\tabcolsep) * \real{0.1481}}
  >{\raggedleft\arraybackslash}p{(\linewidth - 12\tabcolsep) * \real{0.1481}}
  >{\raggedright\arraybackslash}p{(\linewidth - 12\tabcolsep) * \real{0.1111}}@{}}
\toprule\noalign{}
\begin{minipage}[b]{\linewidth}\raggedleft
Trace
\end{minipage} & \begin{minipage}[b]{\linewidth}\raggedleft
\(E_1\)
\end{minipage} & \begin{minipage}[b]{\linewidth}\raggedleft
\(E_2\)
\end{minipage} & \begin{minipage}[b]{\linewidth}\raggedleft
\(L=E_1E_2\)
\end{minipage} & \begin{minipage}[b]{\linewidth}\raggedleft
\(E_g\)
\end{minipage} & \begin{minipage}[b]{\linewidth}\raggedleft
\(\Delta_E\)
\end{minipage} & \begin{minipage}[b]{\linewidth}\raggedright
Kind
\end{minipage} \\
\midrule\noalign{}
\endhead
\bottomrule\noalign{}
\endlastfoot
1 & 1 & 1 & 1 & 1 & 0 & ZDR \\
2 & 1 & 1 & 1 & 0 & -1 & NGD \\
3 & 1 & 1 & 1 & 0 & -1 & NGD \\
4 & 1 & 0 & 0 & 0 & 0 & ZDR \\
5 & 0 & 1 & 0 & 0 & 0 & ZDR \\
\end{longtable}

For these five traces,

\[
\mathrm{LPR}=3/5,\quad
\mathrm{GPR}=1/5,\quad
\overline{\Delta}_E=-2/5,\quad
\mathrm{NGD}=2/5.
\]

The numbers are a computed fixture, not an empirical estimate.

\subsubsection{2.3 Exact sample identities}\label{exact-sample-identities}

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

These formulas show both the value and the limit of aggregate rates. LPR and
GPR determine the signed balance \(n_+-n_-\), but not the absolute defect
count \(n_-+n_+\). A sample containing one NGD and one PGD has zero signed
defect while retaining two pointwise discrepancies.

Global failures split into two disjoint classes:

\[
\#\{E_g=0\}=n_-+\#\{L=0,E_g=0\}.
\]

NGD therefore measures the locally passing part of global failure; it is not
the global-failure rate itself.

\subsection{3. Conditional kernel composition}\label{conditional-kernel-composition}

Let \(\mathsf B\subseteq\mathsf S\) be a declared intermediate slice. Exact
composition uses three hypotheses.

\begin{itemize}
\item
  \textbf{G1, boundary-slice bijection.} Concatenation and splitting give a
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
\item
  \textbf{G2, multiplicative weight.}
  \(w(\gamma_2\star\gamma_1)=w_2(\gamma_2)w_1(\gamma_1)\).
  For action weights this follows from
  \(\mathcal A(\gamma_2\star\gamma_1)
    =\mathcal A(\gamma_2)+\mathcal A(\gamma_1)\).
\item
  \textbf{G3, evaluator factorization.}
  \(E_g(\gamma_2\star\gamma_1)=E_2(\gamma_2)E_1(\gamma_1)\).
\end{itemize}

\textbf{Theorem 1 (evaluated path-kernel composition).} Under G1--G3,

\[
Z_E(c\mid a)
=\sum_{b\in\mathsf B}Z_{E_2}(c\mid b)Z_{E_1}(b\mid a).
\]

\textbf{Proof.} G1 reindexes the global finite sum by the unique boundary and the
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

\subsection{4. Residual decomposition}\label{residual-decomposition}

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

\begin{figure}
\centering
\pandocbounded{\includegraphics[keepaspectratio,alt={Finite defect diagnostics and model curves}]{public_export/figure_lggr_phase_boundary.png}}
\caption{Finite defect diagnostics and model curves}
\end{figure}

\subsection{5. Information retained by a dashboard}\label{information-retained-by-a-dashboard}

The finite Boolean model permits sharper statements than a two-rate summary.
The claim identifiers below match the Lean root module and the claim ledger.

\begin{enumerate}
\def\labelenumi{\arabic{enumi}.}
\tightlist
\item
  \textbf{E3--E4.} Local pass count alone does not determine the global pass count,
  NGD count, or signed defect. A quotient that remembers only the local
  verdict cannot carry \(E_g\) or \(\Delta_E\).
\item
  \textbf{E5--E8.} NGD, PGD, and ZDR have the normal forms in Section 2.
  EGD is NGD plus PGD, while the signed defect is PGD minus NGD.
\item
  \textbf{E9--E11.} LPR and GPR do not determine EGD. EGD together with signed
  defect reconstructs the oriented defect counts, and NGD count is bounded
  by the local-pass count.
\item
  \textbf{E12--E16.} The pair \((L,E_g)\) carries the defect packet
  \((\Delta_E,\mathrm{kind})\). The packet alone does not recover the two
  absolute verdicts, but the packet plus either one does. Three diagnostic
  classes exist, so no single Boolean key can encode the exact diagnostic
  quotient.
\item
  \textbf{E17--E18.} A collision under an observed carrier becomes a zero-relation
  in the induced quotient, and global failures partition into NGD and
  local-red/global-red traces.
\end{enumerate}

These are statements about information in finite records. They do not assess
whether the evaluators themselves are semantically adequate.

\subsection{6. Proposal-weighted paths}\label{proposal-weighted-paths}

Let a proposal mechanism assign non-negative mass \(P_\theta(\gamma)\), with
cost \(C(\gamma)\) and risk \(R(\gamma)\). One useful finite kernel is

\[
Z_\theta(b\mid a)=
\sum_{\gamma\in\Omega(a,b)}
E(\gamma)P_\theta(\gamma)
\exp[-\lambda C(\gamma)-\mu R(\gamma)],
\]

where \(\lambda,\mu\ge0\). For the displayed proposal--cost--risk kernel, G2
is ensured by additive cost and risk under concatenation. At fixed penalties,
equality of the combined weighted cost is sufficient; requiring factorization
for all independently variable nonnegative penalties forces the separate
additive identities. The implementation keeps three modes distinct:
action weight, proposal-cost-risk weight, and their hybrid.

For two-stage composition, add:

\begin{itemize}
\tightlist
\item
  \textbf{G4, proposal factorization.}
  \(P_\theta(\gamma_2\star\gamma_1)
   =P_\theta(\gamma_2)P_\theta(\gamma_1)\).
\end{itemize}

Under G1--G4, the proof of Theorem 1 applies to the proposal-weighted
contribution. The evaluator residual in this mode uses the same proposal,
cost, and risk weight as the kernel. This extension is conditional on the
declared factorization; it does not claim that an arbitrary language-model
proposal distribution has that property.

\subsection{7. Two conditional engineering models}\label{two-conditional-engineering-models}

\subsubsection{7.1 Active support density}\label{active-support-density}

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

\subsubsection{7.2 Product and mixture aggregation}\label{product-and-mixture-aggregation}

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

\subsection{8. Carrier collisions}\label{carrier-collisions}

Let \(\pi:\Omega\to P\) record only a finite packet. An evaluator is
packet-bounded when it has the form \(e\circ\pi\). If
\(\pi(\gamma)=\pi(\gamma')\), every packet-bounded evaluator gives the same
verdict on the pair. Therefore, if a target verdict differs on a packet
fiber, no packet-bounded evaluator realizes that target exactly.

For two local carriers, let
\(\Pi(\gamma_2,\gamma_1)=(\pi_2(\gamma_2),\pi_1(\gamma_1))\).
The local product is constant on every \(\Pi\)-fiber. If such a fiber is
locally green but contains two different global verdicts, one member has
\(\Delta_E=-1\). Any downstream map applied only after \(\Pi\) preserves the
collision. Conversely, when \(E_g\) is constant on every fiber, the diagnostic
pair \((L,E_g)\) descends to the packet quotient.

These statements explain a finite information ceiling. They neither identify
the correct packet nor prove that any deployed packet has the required
collision.

\subsection{9. Falsification protocol}\label{falsification-protocol}

The main empirical hypothesis is prospective:

\begin{quote}
Features available before terminal execution may predict held-out global
failure better when they include historical defect structure than when they
include local pass rates alone.
\end{quote}

A valid test must:

\begin{enumerate}
\def\labelenumi{\arabic{enumi}.}
\tightlist
\item
  declare the local and global evaluators before data collection;
\item
  show that local evaluators are neither constant nor tautological;
\item
  identify a genuine intermediate cut;
\item
  freeze all predictor features before the terminal evaluator runs;
\item
  separate training tasks from held-out tasks;
\item
  report NGD, PGD, ZDR, EGD, and ordinary global-failure rates;
\item
  compare against a local-pass-only baseline; and
\item
  retain failed and refused traces rather than conditioning them away.
\end{enumerate}

Same-trace NGD cannot serve as an advance predictor on a locally green trace,
because there \(\mathrm{NGD}=1-E_g\). That equality is accounting after the
outcome, not prediction before it.

SWE-bench, tau-bench, OSWorld, WebArena, and AgentBench are possible sources
of multi-step tasks {[}1--5{]}. They do not natively instantiate the evaluator
split used here; an experiment must define and justify it.

\subsection{10. Executable evidence}\label{executable-evidence}

The Python module implements the finite data structures, defect metrics,
weight modes, composition checks, expert models, and observed detector
warnings. The tests include invalid-input refusal, mutation injection,
cancellation fixtures, and headless execution of all notebooks.

The nested Lean project formally mechanizes the Boolean trichotomy, sample-count
identities, integer-weight composition and residual identities, diagnostic
quotient results, detector count identities, and carrier-collision theorems.
The root module in the \texttt{lean4} directory names the declarations by ledger ID.
\texttt{docs/lean\_claim\_map.md} states the exact mechanization boundary.

Neither a Python test nor a Lean build supplies the empirical observations
required by Section 9.

\subsection{11. Conclusion}\label{conclusion}

The central calculation is small:
\(\Delta_E=E_g-E_1E_2\). Its value is that it separates three questions that
a local pass rate conflates: whether local checks passed, whether the global
check passed, and whether those verdicts agree under composition. Under an
explicit path decomposition and factorization hypotheses, evaluated path
kernels compose. When evaluator factorization fails, the exact signed
residual records the failure, while pointwise counts prevent cancellation
from looking clean.

The result is a finite diagnostic calculus. Its next scientific step is a
prospective, held-out experiment with independently justified evaluators.

\subsection{References}\label{references}

\begin{enumerate}
\def\labelenumi{\arabic{enumi}.}
\tightlist
\item
  C. E. Jimenez et al., ``SWE-bench: Can Language Models Resolve Real-World
  GitHub Issues?'' arXiv:2310.06770, 2023.
\item
  S. Yao et al., ``tau-bench: A Benchmark for Tool-Agent-User Interaction in
  Real-World Domains.'' arXiv:2406.12045, 2024.
\item
  T. Xie et al., ``OSWorld: Benchmarking Multimodal Agents for Open-Ended
  Tasks in Real Computer Environments.'' arXiv:2404.07972, 2024.
\item
  S. Zhou et al., ``WebArena: A Realistic Web Environment for Building
  Autonomous Agents.'' arXiv:2307.13854, 2023.
\item
  X. Liu et al., ``AgentBench: Evaluating LLMs as Agents.''
  arXiv:2308.03688, 2023.
\item
  R. A. Jacobs, M. I. Jordan, S. J. Nowlan, and G. E. Hinton,
  ``Adaptive Mixtures of Local Experts,'' Neural Computation 3(1), 79--87,

  \begin{enumerate}
  \def\labelenumii{\arabic{enumii}.}
  \setcounter{enumii}{1990}
  \tightlist
  \item
    doi:10.1162/neco.1991.3.1.79.
  \end{enumerate}
\item
  G. E. Hinton, ``Training Products of Experts by Minimizing Contrastive
  Divergence,'' Neural Computation 14(8), 1771--1800, 2002.
  doi:10.1162/089976602760128018.
\item
  J. Hansen and R. Ghrist, ``Toward a Spectral Theory of Cellular Sheaves,''
  Journal of Applied and Computational Topology 3, 315--358, 2019.
  doi:10.1007/s41468-019-00038-7.
\end{enumerate}

\end{document}

```

## `atlas/archive/100_lggr/010_lggr_i_evaluated_path_kernels/lggr_i_evaluated_path_kernels_change_log.md`

- original: `atlas/archive/100_lggr/010_lggr_i_evaluated_path_kernels/lggr_i_evaluated_path_kernels_change_log.md`
- sha256: `e62ebf44380bd154d219e3ed588898159aeae2c7066dd29c5e0a1f9083a2d7ef`
- words: 615

```markdown
# Change log

## Version 1.2.4 — 2026-10-15

- Synchronized publication version (`1.2.4`), release date (`2026-10-15`), and author metadata (`Jeremy H. Carroll`) across the canonical manuscript, LaTeX/PDF build, `README.md`, `zenodo_metadata.json`, `docs/descriptions.md`, and companion ledgers.
- Consolidated the finite witnesses for diagnostic count rows and carrier-kernel rows `I1`–`I7` into the dated release archive `lggr_i_evaluated_path_kernels_2026-10-15.zip`.

## 2026-10-09 — Finite witnesses for the diagnostic count rows

- `EPKMetrics.failure_partition_holds` and `ngd_below_failure_given_both_witnesses` check the global-failure split and the strict NGD gap on finite samples. `code/tests/test_finite_theorem_witnesses.py` calls those functions and the existing metric and carrier checks.
- F4 is a computed fixture on those Python instances. It is not a Lean theorem.

## 2026-10-09 — Finite Python checks for carrier-kernel rows I1–I7

- `code/carrier_kernel_census.py` evaluates the collapsing-carrier demo used by the Lean development: a varying target misses every carrier-bounded evaluator, carrier-bounded verdicts agree on a collision, the local product is constant on that joint class, the mixed locally green pair has defect `-1` and a pass gap of 1, a downstream judge cannot separate the collision, a constant global verdict factors, and the mixed global verdict does not.
- The deposit coverage gate includes this module.

## Version 1.2.3 — 2026-09-15

- Recorded Zenodo publication DOI `10.5281/zenodo.22881911` (record `22881911`)
  in the existing lineage `10.5281/zenodo.20675803`.
- Made the verifier and archive builder reject absolute, escaping,
  non-canonical, symlink, and case-colliding manifest paths.
- Classified the existing prior review report as a historical review of earlier bytes,
  not a review of the rebuilt archive.
- Made G1 explicitly bijective in both directions: global paths correspond to
  the dependent disjoint union of all compatible segment pairs.
- Added the common-support and strictly positive normalization-denominator
  condition for normalized Product of Experts.
- Repaired claim-to-code mappings and split compound H2 and I7 claims so each
  evidence handle matches its stated proposition.
- Replaced the two public notebooks with compact reader-entry and
  reviewer-falsification lessons; supplemental notebooks remain source-only.
- Corrected the residual display to include the additive term
  \(+R_E(c,a)\), while preserving the exact four-term two-channel expansion.
- Made figure PDF metadata fixed and verified delayed two-generation byte
  identity.
- Raised each production module above the separate 95% statement and branch
  coverage floors; the verifier now enforces both metrics independently.
- Added host-schema ClaimIR, explicit Primary and Secondary deposit
  descriptions, and exact Primary-to-Zenodo description parity.
- Rebuilt the document metadata and layout for the dated release surface using
  the byte-exact shared preamble and exactly two pdfLaTeX passes.
- Added the freshly captured theorem-level axiom report to the dated public
  archive contract.

This patch clarifies hypotheses and evidence boundaries; it does not report a
new benchmark result or widen the theorem scope.

## Version 1.2.2 — 2026-09-15

- Rewrote the manuscript around the finite definitions, proofs, and
  falsification protocol; removed historical review narrative.
- Reconciled the claim ledger, claim-to-code map, and Lean map with the
  declarations in the nested package.
- Separated proved finite statements, conditional model consequences, and
  untested empirical hypotheses.
- Selected notebooks 00 and 06 as the two public notebook faces while
  retaining all eight lessons as tested repository supplements.
- Added deterministic document and archive builders, a two-way verifier,
  current Zenodo metadata, and separate publication/code licences.
- Added the 2026-09-15 republication date to every public entry point.

No mathematical theorem or empirical result was added in this editorial
revision.

## Version 1.2.1 — 2026-09-11

- Separated action, proposal-cost-risk, and hybrid residual modes.
- Corrected normalized Product-of-Experts behavior.
- Added strict invalid-mode and coefficient checks.
- Expanded the finite G1 representation and detector-warning tests.

## Earlier development

Versions before 1.2.1 developed the finite defect identities, Python
implementation, Lean modules, figures, and notebook curriculum. Their detailed
engineering history remains in repository history rather than the public
release narrative.

```

## `atlas/archive/100_lggr/010_lggr_i_evaluated_path_kernels/lggr_i_evaluated_path_kernels_claim_ledger.md`

- original: `atlas/archive/100_lggr/010_lggr_i_evaluated_path_kernels/lggr_i_evaluated_path_kernels_claim_ledger.md`
- sha256: `b8a4fc87dd215f306234aacf81fc7fdc37c68b2ed839686a03b4453d26eb5af7`
- words: 1915

```markdown
# Claim ledger

**Paper:** Local Green, Global Red I: Evaluated Path Kernels for Composed Agent Reliability

**Version:** 1.2.4

**Republication date:** 2026-10-15

This ledger records the strongest supported reading of each substantive
claim. The canonical manuscript is lggr_i_evaluated_path_kernels.md.

## Status vocabulary

- **Definition:** notation or a declared model.
- **Finite theorem:** proved for the stated finite Boolean/integer setting.
- **Conditional theorem:** proved only under the listed hypotheses.
- **Computed fixture:** exact output for explicitly supplied data.
- **Model consequence:** algebra inside an explicitly chosen engineering
  model.
- **Empirical hypothesis:** a falsifiable claim not tested by this package.
- **Positioning:** comparison with prior work; not an equivalence theorem.
- **Scope:** a boundary on interpretation.

Python tests check executable counterparts but are not proofs of claims about
deployed systems. Lean declarations prove only their typed statements.

## Core calculus

| ID | Status | Statement | Evidence and conditions |
|---|---|---|---|
| B1 | Finite theorem by counterexample | Local passes do not imply a global pass. | The tuple \((1,1,0)\) has \(\Delta_E=-1\). Lean root declaration B1_local_green_global_red_witness; Python five-trace tests. |
| B2 | Computed fixture | The five traces have LPR \(3/5\), GPR \(1/5\), mean defect \(-2/5\), and NGD \(2/5\). | Lean declarations B2_phone_identity and B2b–B2e; make_five_trace_phone_test and EPKMetrics.compute. |
| B3 | Scope | Trajectories and weights are finite symbolic records with classical non-negative weights. | Model definition. No wavefunction, complex amplitude, or Born rule is used. |
| B4 | Definition | \(Z_E(b\mid a)=\sum_\gamma E(\gamma)w(\gamma)\). | Manuscript Section 1 and EvaluatedPathKernel. The real exponential instance is prose/Python, not Lean real analysis. |
| C1 | Conditional theorem | Under G1–G3, evaluated path kernels compose over the boundary slice. | Manuscript Theorem 1; Lean root declarations C1_kernel_composition_under_G1_G2_G3, C1b, C1c, and C1d. Lean formally mechanizes finite integer-weight forms. Python `test_kernel_composition_theorem_under_g1_g3`. |
| C2 | Definition | G1 is a bijection between global paths and the dependent disjoint union of all compatible segment pairs; G2 is multiplicative weight; G3 is evaluator factorization. | Manuscript Section 3; Lean G1_BoundarySliceDecomposition and C1c_g1_set_isomorphism; Python BoundarySlice.validate_unique_decomposition, including the empty-global/nonempty-segments countermodel. |
| D1 | Definition plus finite range theorem | \(\Delta_E=E_g-E_1E_2\in\{-1,0,1\}\). | Lean D1_delta_trichotomy; calculate_evaluator_defect. |
| D2 | Conditional theorem | Under G1 and G2, \(Z_E=\sum ZZ+R_E\). | Manuscript Section 4; Lean D2_defect_corrected_kernel_identity; Python action residual tests. |
| D3 | Conditional theorem | With weight defect \(\Delta_w\), the contribution has the four-term expansion in Section 4. | Lean D3_fully_corrected_kernel_identity checks the abstract integer expansion. The displayed real exponential specialization is outside this integer theorem. Python `test_four_term_contribution_expansion`. |
| D4 | Finite theorem | Zero signed residual does not imply pointwise zero defect. | One NGD and one PGD cancel. Lean D4_cancellation_not_pointwise_zero; Python cancellation mutation. |

## Finite diagnostic identities

For this table, all claims concern a finite list of binary verdict triples.
Count identities become rate identities after division by a nonzero sample
size.

| ID | Status | Statement | Lean root declaration |
|---|---|---|---|
| E1 | Definition | LPR, GPR, NGD, PGD, ZDR, EGD, RKE, and nRKE are the statistics defined in Section 2 and the code. | E1_ngd_pgd_zdr_partition formally verifies the class partition. |
| E2 | Finite theorem | Global-pass count minus local-pass count equals the signed defect sum. | E2_count_gap_eq_delta_sum. Python `test_e2_count_gap_equals_signed_defect_sum` calls `EPKMetrics.verify_identities`. |
| E3 | Finite theorem | Local-pass count does not determine global passes, NGD, or signed defect. | E3_local_pass_count_does_not_determine_global. Python `test_e3_same_local_count_different_global`. |
| E4 | Finite theorem | The local-only quotient cannot carry \(E_g\) or \(\Delta_E\). | E4_local_dashboard_does_not_carry_global_or_delta. Python `test_e4_same_local_product_different_global`. |
| E5 | Finite theorem | NGD, PGD, and ZDR have the Boolean normal forms shown in Section 2. | E5_defect_class_semantic_normal_forms. Python `test_e5_defect_kind_matches_boolean_classes`. |
| E6 | Finite theorem | EGD count is zero iff every trace is ZDR. | E6_egd_zero_iff_all_zdr. Python `test_e6_egd_zero_iff_all_zdr`. |
| E7 | Finite theorem | EGD count equals NGD plus PGD and complements ZDR. | E7_egd_decomposition. Python `EPKMetrics.verify_identities`. |
| E8 | Finite theorem | Signed defect equals PGD count minus NGD count. | E8_signed_defect_balance. Python `EPKMetrics.verify_identities`. |
| E9 | Finite theorem | LPR and GPR do not determine EGD or the defect partition. | E9_pass_rates_do_not_determine_egd. Python `test_e9_same_pass_counts_different_partition`. |
| E10 | Finite theorem | EGD and signed defect reconstruct NGD and PGD counts. | E10_defect_moment_reconstruction. Python `EPKMetrics.verify_identities`. |
| E11 | Finite theorem | NGD count is bounded by local-pass count. | E11_ngd_bounded_by_local_pass_count. Python `test_e11_ngd_count_is_bounded_by_local_passes`. |
| E12 | Finite theorem | The diagnostic pair \((L,E_g)\) carries the defect packet. | E12_diagnostic_dashboard_factors. Python `test_e12_same_dashboard_same_defect`. |
| E13 | Finite theorem | The defect packet alone does not determine either absolute verdict. | E13_defect_packet_non_sufficiency. Python `test_e13_same_defect_different_verdicts`. |
| E14 | Finite theorem | The packet plus either absolute verdict determines the other. | E14_defect_packet_plus_local_determines_global and source-file dual theorem. Python `test_e14_defect_plus_local_determines_global`. |
| E15 | Finite theorem | Defect-packet equality is equivalent to defect-kind equality. | E15_defect_packet_eq_iff_defect_kind_eq. Python `test_e15_defect_kind_agrees_with_defect_value`. |
| E16 | Finite theorem | No Boolean key exactly represents the three-class diagnostic quotient. | E16_bool_dashboard_cannot_be_exact. Python `test_e16_one_boolean_key_collides`. |
| E17 | Finite theorem | A carrier collision is a zero-relation in the induced carrier quotient. | E17_carrier_collision_induces_zero_relation. Python `test_e17_carrier_collision_agrees` calls `carrier_verdicts_agree`. |
| E18 | Finite theorem | Global failures partition into NGD and local-red/global-red cases. | E18_global_failure_decomposition. Python `test_e18_h2_failure_partition` calls `EPKMetrics.failure_partition_holds`. |

## Conditional engineering models

| ID | Status | Statement | Evidence and limit |
|---|---|---|---|
| F1 | Empirical hypothesis | Pre-terminal historical defect features may improve held-out global-failure prediction over local-pass features alone. | Section 9 protocol. No benchmark run is included. Same-trace NGD is excluded as a predictor because it contains the terminal verdict. |
| F2 | Model consequence | If \(C,D\) are differentiable, \(S=C(1-D)\) has derivative \(S'=C'(1-D)-CD'\); an interior optimum satisfies \(C'(1-D)=CD'\). | Ordinary product rule in prose. Lean activation_derivative_formula checks an integer algebraic shadow, not differentiation over the reals. Python `test_activation_density_first_order_condition`. |
| F3 | Conditional theorem | A strict positive-to-negative single crossing of \(S'\) yields the stated reversal around the crossing. | Assumes the sign pattern. Lean SingleCrossing declarations check the implication in an integer model. The paper does not derive the sign pattern. Python `test_activation_density_curve`. |
| F4 | Computed fixture | On a nonempty finite candidate set, Product-of-Experts energies add under the declared Gibbs/product form. Normalization requires a strictly positive denominator, equivalently a candidate in every expert's positive support. Under that condition, a zero hard factor forces that candidate's normalized probability to zero. | Checked on the declared finite instances by Python ReliabilityModels.normalized_product_of_experts, including the disjoint-support refusal test. Not a Lean theorem. |
| F5 | Positioning | Product and mixture aggregation expose different false-accept/false-reject pressures. | Engineering interpretation, not a dominance theorem; Jacobs et al. (1991) and Hinton (2002). |

## Experiment and implementation

| ID | Status | Statement | Evidence and limit |
|---|---|---|---|
| P1 | Empirical program | Multi-step agent benchmarks can be instrumented with a declared local/global evaluator split. | Section 9. The cited benchmarks do not supply that split automatically. The P prefix avoids collision with structural hypotheses G1–G4. |
| P2 | Computed fixture | Synthetic tables and plots satisfy the finite identities. | generate_figures.py and Python tests. Not sampled deployment data. |
| P3 | Implementation fact | The reference engine implements states, paths, boundaries, defects, metrics, weights, and observed degeneracy warnings. | code/epk_core.py and code/tests. |
| P4 | Scope | Design implications and falsification criteria do not establish deployment reliability. | Sections 5, 9, and 10. |
| P5 | Conditional theorem | Proposal-weighted kernels compose under G1–G4. | Lean P5_proposal_weighted_composition_under_G1_G2_G3_G4; Python proposal/hybrid tests. |
| P6 | Positioning | Cellular-sheaf gluing is adjacent language, not an identification with this defect. | Hansen and Ghrist (2019). No sheaf or cohomology class is constructed here. |

## Evaluator adequacy and modeling boundary

| ID | Status | Statement | Evidence and limit |
|---|---|---|---|
| H1 | Finite counterexamples | Constant or tautological evaluator configurations can force an uninformative zero defect. | DetectorAdequacyGuard warnings and finite Lean examples. Python `test_r5_guard_detects_constant_degeneracies`. A warning is not a certificate of adequacy. |
| H2a | Conditional finite theorem | Under the declared structural detector guard, NGD count is strictly below global-failure count. | Lean H2_structural_guard_implies_ngd_strictly_below_global_failure. The theorem assumes every field of DetectorStructuralGuard. Python `ngd_below_failure_given_both_witnesses` checks the count gap once both witnesses are present. |
| H2b | Finite theorem | Global failures partition into NGD and local-red/global-red cases. | Lean H2b_one_minus_gpr_eq_ngd_add_lrgr and E18_global_failure_decomposition. Python `failure_partition_holds`. |
| H2c | Finite model consequence | If every local product equals one, local-red/global-red and PGD cannot occur, so NGD = EGD = one minus GPR. | Direct specialization of H2b; Python test_vacuous_local_accepts_collapse_defect_counts. This is not an adequacy certificate. |
| H3 | Scope | This package is a research artifact, not operational authorization. | Publication status; not a mathematical theorem. |
| H4 | Scope | Sample proportions and proposal weights have classical finite semantics. | Sections 1 and 6. |
| H5 | Definition | The model begins with declared finite recorded states and paths. | State and TrajectorySegment; no continuous latent state space is inferred. |
| H6 | Positioning | The residual is a finite gluing mismatch, not a cohomology class. | No cochain complex or topological invariant occurs in the construction. |
| H7 | Mechanization status | Lean covers the finite Boolean and integer-weight claims named in docs/lean_claim_map.md. | A current build and axiom report are release checks. Real exponential weights and differentiable activation are outside Lean scope. |

## Carrier quotient

Let \(\pi:\Omega\to P\) be a finite observation carrier and let
\(\Pi\) be the product carrier for a composed pair.

| ID | Status | Statement | Evidence and conditions |
|---|---|---|---|
| I1 | Conditional finite theorem | A target verdict that varies within a \(\pi\)-fiber cannot factor through \(\pi\). | Lean I1_verdict_ceiling. Python `verdict_ceiling_witness` on the collapsing carrier. |
| I2 | Conditional finite theorem | Two realized traces in the same carrier fiber are indistinguishable to every carrier-bounded evaluator. | carrier_kernel_quotient.lean, witness_fabrication_indistinguishable. Python `carrier_verdicts_agree`. The names “witness” and “fabrication” denote supplied predicates, not an automatic semantic classifier. |
| I3 | Finite theorem | The local product is invariant on joint-carrier fibers. | Lean I3_local_product_invariant. Python `composed_local_product` on the demo pair. |
| I4 | Conditional finite theorem | A locally green fiber with mixed global verdicts contains an NGD trace. | Lean I4_green_mixed_forces_negative_defect. Python `negative_defect_trace`. |
| I5 | Conditional finite theorem | For a locally green mixed pair, global-pass count is strictly below local-pass count. | Lean I5_green_mixed_strict_pass_gap. Python `strict_pass_gap`. |
| I6 | Finite theorem | Post-composition cannot separate two already collided carrier records. | Lean I6_no_downstream_refinement. Python `downstream_verdicts_agree`. |
| I7a | Conditional finite theorem | If \(E_g\) is fiber-invariant, the diagnostic pair \((L,E_g)\) descends to the packet quotient. | Lean I7a_diagnostic_pair_factors_when_Eg_invariant. Python `class_factor` on a constant global verdict. |
| I7b | Conditional finite theorem | If \(E_g\) differs on two members of one packet fiber, \(E_g\) itself cannot factor through the packet quotient. | Lean I7b_Eg_no_factor_through_packet_quotient_of_mixed. Python `class_factor` on the mixed demo. This row does not assert non-factorization of every diagnostic component. |

## Open work

1. Mechanize the displayed real-valued exponential specialization.
2. Mechanize the differentiable activation model rather than its integer
   algebraic shadow.
3. Run the prospective held-out benchmark protocol with independently
   justified, non-constant evaluators.
4. Report uncertainty and evaluator-sensitivity analyses for those empirical
   measurements.

No item in this list is presented as completed by the current package.

```

## `atlas/archive/100_lggr/010_lggr_i_evaluated_path_kernels/MANIFEST.sha256`

- original: `atlas/archive/100_lggr/010_lggr_i_evaluated_path_kernels/MANIFEST.sha256`
- sha256: `f4caa4e6850f348ca7d3140807e8e9191cc2cdb425cbc799febebcd357f62c1e`
- words: 162

```text
536f81d7700c529dad308a45ffd62c900568d03ed5a5f2c5aaa2fee3d790c6ba  .gitignore
9e5f1b3c610b9c2da5c313bf81d577a7d1acec686bdb0384edefa6df0f90cd94  LICENSE
78d430850e29228f33758f63df85047d1016367557b02238159a67e8b44b212b  LICENSE-CODE
377b4b2e342d0f09b624fc85ed7dafe2048cc0fc8150a23b14cff286a20f7707  README.md
70f78f190991a3e4799671c48955d85d0104ed0c0d5053991827161f2bbbca18  code/carrier_kernel_census.py
b770fe94f33942e83a4b4a826af621da322be20b71cd55da0dddbf73974bc2c3  code/epk_core.py
4f2592e670e885397d80a8917e8563d549f845b47138ac974153a3e59bd2ed2b  code/generate_figures.py
e343a3979e3366386332c206bbb442232a8fafddf0c04c7edf2066d3ebc89358  code/run_notebook.py
f9fc845909961b87d6d2c7e0fec43a408c04ac58b51ec9e44a720cd764af128f  code/tests/test_carrier_kernel_census.py
fcd90f59973d7bc51c43fd4f3a6f949974dd4187980a43c06122cfc63e3d64d9  code/tests/test_epk_core.py
e1e606f35ef59a0b5e515e908e586f5bac26b6055a39d8c7670fefaaa15e0e63  code/tests/test_epk_v121_regressions.py
b59a6ccc8ea389f0562e99d079ae863d924cda03e4d689fe0fbf251b456b9ac0  code/tests/test_finite_theorem_witnesses.py
cf27e616cb11f00579e3c639d916911e4298f600b93631cfc3c709c1dcd30ec8  code/tests/test_invasive_injections.py
b94b859f52d22b2f173a6007fdc1aea2c33ba0c7394455f2a0866fcfcc34c3b0  code/tests/test_notebooks.py
73530b1a27be9a2de076916d5ac405bb7e3be8a84f253169f6a168a9f9877ddc  code/tests/test_release_surface.py
3cdef21c0c30a578d567a8e2349d3f3d2d4b54c78273a05fdc621174ec181061  docs/claim_code_map.yaml
c71206ee8a506748a3ba349cabc6fefd4914ff6e6cf503738db360507b153f22  docs/claim_ir.yaml
d5491b79df8ee3c21d2c44cd54025634350d41fd5aec842a97b57c88ebfdb53b  docs/descriptions.md
45b624e87a9cb4a843f01aea65c3d389e243d06a0dab05ac5fe0771cd27571bb  docs/keywords.md
1a2b00097c50738c5a43980b23dad741b2d27fdb7c4e95afb57f412db593ac98  docs/lean_claim_map.md
e7f43f9bc9b5150f6b2ec6f2ca2bdaf194fdf1134e23b00e8eeeb09d77e56fce  docs/mutation_audit.md
d287f7c2e779171e9dcf410d82db1d57d22f4cb812e708fae8d841136ee0719e  docs/nonclaims.md
415ea5b77650cbcbc20185e17c5f4e85777a5cffaef48d8946ba55de776b89fe  docs/quick_start.md
1fb9a795c29f75817ecca0b2ebf4b8c91773d34dfed3cc40f16d5aa7370fcbb9  docs/references.md
499af69cc96c68d24c22568598a9bdf5944573dce0edcceda2e2eee5b50d27c8  jupyter_notebooks/00_how_to_read_this_series.ipynb
d7104af6c55bae4eaee3158a308d90392dfda35ca2045e9345daf9834ecd5a02  jupyter_notebooks/06_reviewer_reference_verification.ipynb
e3d294ad5bdd4b2eaee2c991795b76e66e774dca1ae008b99ed42072b219e52d  jupyter_notebooks/NOTEBOOK_PLAN.md
ece39d6bb190b7059816708f43dc149899ed01a566a9a4eae4ec61ef8955853c  jupyter_notebooks/epk_nb.py
37e1b0779ff3e715234ab0de81368f94b627c55326d8678eedeec3080e206a15  lean4/.gitignore
33d15d3ba1fa82213ead724b176cd4c0643a78532dd0ea4282c1dad2dbfcf8eb  lean4/01_local_green_counterexample.lean
46cb89b84053de3048ac1083ec186732d00d30029ece2dac2fa85e1bdc44ca18  lean4/02_delta_partition.lean
aa8ba48eb4138e337714c2d8ff50f13ea8cc3c4bcd47befdbb6c1c77a6bb06e6  lean4/03_kernel_composition.lean
3142e58a5a550a60cec4a6ddafe59b5ab9e7e3be7958f8d5d7daf33f160ee465  lean4/03b_product_of_sums.lean
330d286aefd956358a0a059d3781f9f80815440f62216d9b91ec0af561bc9aa5  lean4/03c_g1_set_isomorphism.lean
0493a3f2d7de33469c240c3e89172700d5e08ca79656a60daea0ec53fcb711db  lean4/04_defect_corrected_kernel.lean
d6b20aa4594ff27c596eb1df431e944f624740bef794e56ad5a6f6bf84dbdeda  lean4/05_proposal_weighted_composition.lean
b8537c1a45b5669aba5e9023c897aab2ffb6bbd3f952722cb338028fdaac5965  lean4/06_activation_density.lean
a27218d2d7bde525a21f8665c9c1d8d5083a0bf744f6717bf76fc46b9d42cbfe  lean4/07_dashboard_insufficiency.lean
df956ccb2c60c954829d5a3ecc8d859fbe5ba7f8770b11e4d3492c6d1edee061  lean4/08_primitive_difference_bridge.lean
cb5cb9a100f12b78ec204e2e60991da2d7496a524513616dc2f89a31ca81544f  lean4/09_defect_class_normal_forms.lean
0d33e82130b7397823f065253f38eb4833053bb1b69ff6aab9834b28949abbf2  lean4/10_egd_zero_gate.lean
0f86440b0792acb1db568a31f1e660bc8f986c0eb09a0c6c53948b9dedf96cee  lean4/11_egd_decomposition.lean
9896afe762875a3b3a129f3cc72a46fa2f3bdb3409a09e713f8762363b515a0a  lean4/12_signed_defect_balance.lean
e7b423f1a7b37ae43949cbf557b3f5e49f4445ad031df4399ff54a064ebb227b  lean4/13_two_rate_dashboard_insufficiency.lean
21fb7acd829b62c72cb352695ae2da57d765071c786f5cd287869240b7950179  lean4/14_defect_moment_reconstruction.lean
2f0ae644b67c4372abe67eddfce636ce70268b2e8eb92c65bb404f8c920c7826  lean4/15_ngd_exposure_decomposition.lean
fb5e2ef49b54b2e927d591e83c09f9e7000488845fe2fb6fb262bc358978e547  lean4/16_diagnostic_quotient_sufficiency.lean
a7aaacd09857f058cf883ec21710b8ee9d45a5f07a248a70053961a70b7bd811  lean4/17_defect_packet_non_sufficiency.lean
236c5158835239fac4305be79be705577182a80c9c823e04c5085981e8cdf74d  lean4/18_defect_packet_one_bit_reconstruction.lean
8f8a34fbbdc404a8e51d247aeba8ac6466bb8ca1840ad36ca928482594790bc3  lean4/19_defect_kind_normal_form.lean
4b740cfdeccd91913f9cda2789c930b15902c5f196276340562fa79840adeca9  lean4/20_bool_dashboard_minimality.lean
0869eecc6941a14259b0718537ef7650bfbd90f175e83bf6ce02f5c9c0c9001e  lean4/21_carrier_kernel_quotient.lean
a5a0df55f51e4886a03d7039a09df6bdd23e756f90f83b8b675069b56d142eb4  lean4/22_detector_adequacy.lean
604679e609fc65e8913206a9f412ace42a24cc2031c113847ff1d7ca0aa96942  lean4/axiom_report.txt
fe1c94f1910b0dfe6fbcb4a5410183d7d9d5d0f42aa20d3e60195f5c15dc5b4e  lean4/core.lean
0fd59c790fbea0ad865301872b0146c5d4f89d1e72ef5898d0b1d9756e6523c2  lean4/lake-manifest.json
7d127372b0ef527c441f350fa7e048286ece5a3b4319e914ed63f063c4b47aeb  lean4/lakefile.lean
3aac669c7a910ec2389f4e4f921b605adf6ebf2d1e0c9b9cd0be4d33f3f5db71  lean4/lean-toolchain
dfd2fe96d17f33468f41c93e45b6a882ecce40eee502ebb0e3b903c952aa5ad0  lean4/lggr_i_evaluated_path_kernels.lean
76d9f9dc1ddd85ad293f026dbb7f0bc3437e169c2d37bee69ea8ba727926bb69  lean4/primitive_difference.lean
61fc190488b43d777719a5e9aa97d58ea964a3e918040e9908bcc7c336aa43ec  lggr_i_evaluated_path_kernels.md
097157ac3e4648090259250f9efd76d8bf26c50920193862cd7fcf5d339d0776  lggr_i_evaluated_path_kernels.pdf
6be7f5194d4cc188852ecd8e785165a78b766019873a63a4aa7149540ad999a7  lggr_i_evaluated_path_kernels.tex
e62ebf44380bd154d219e3ed588898159aeae2c7066dd29c5e0a1f9083a2d7ef  lggr_i_evaluated_path_kernels_change_log.md
b8a4fc87dd215f306234aacf81fc7fdc37c68b2ed839686a03b4453d26eb5af7  lggr_i_evaluated_path_kernels_claim_ledger.md
8d3f8edc8ad090b2316263e0c70a7330dd7d73243aafe7e8d9111079e2412838  public_export/figure_1_lggr_diagnostics.pdf
f8bb1b6c9785bebdea8c215fc73d0f58da331cf2821606bbf223e20136dac47a  public_export/figure_1_lggr_diagnostics.png
8d3f8edc8ad090b2316263e0c70a7330dd7d73243aafe7e8d9111079e2412838  public_export/figure_lggr_phase_boundary.pdf
f8bb1b6c9785bebdea8c215fc73d0f58da331cf2821606bbf223e20136dac47a  public_export/figure_lggr_phase_boundary.png
ebcec4e6915babedbb5f8b7a6c0fbf3f65205e551fa88b270d1bbac342e4b449  public_export/run_notebook.bat
7a9c892b5459efd2e9df7af7b67cc3a53b0cf501386adb037f892df9ed5c017d  public_export/run_notebook.ps1
e4071116023e81f2a4ef54408770782d798fa797937c2f27ebc514bcc2ca8cad  public_export/run_notebook.sh
3d680a3bdfd9df60fda7bdd50202509146842078a18d112ecb72301e75e12f9b  pyproject.toml
392b9a74a70770c61ff4605ad1ec46002c5c147e441c5600fc4ebdcadefa9ad7  scripts/build_deposit_zip.py
0b317744d2c1d034df7a9b6d6c1c3e47d907c572561975403c6f22868386dc73  scripts/build_paper_artifacts.py
cbbba56af6f8f812089182782a825a974249486ec4f04db016a24541e503f30c  scripts/capture_axiom_report.py
e2a8ac43c7abd8b971916d51e68f126798352d1bc0f2f05e3b2764c8176fb6dd  scripts/obstruction-preamble.tex
5dc92c5dc7c921e66c4b1dc7874b737ffe1e3a2942148dbe789dbf115720691c  scripts/regen_sha256sums.py
191bf9e7c2fc9a8bc8b7f2d5b6f221e45e90fb23c28538cb60a0c09d7aa2a533  uv.lock
a2b8f42a841cc154d86dfcfe27edf5ed7b9b673bcf38b8e5c094d67f85e7e0a3  verify_deposit.py
a3f4bfd4774bf850aa9ded3810386d8b939ec0362d79840b833ac5f072cf311d  zenodo_metadata.json

```

## `atlas/archive/100_lggr/010_lggr_i_evaluated_path_kernels/pyproject.toml`

- original: `atlas/archive/100_lggr/010_lggr_i_evaluated_path_kernels/pyproject.toml`
- sha256: `3d680a3bdfd9df60fda7bdd50202509146842078a18d112ecb72301e75e12f9b`
- words: 136

```text
[build-system]
requires = ["setuptools>=61.0"]
build-backend = "setuptools.build_meta"

[project]
name = "epk-core"
version = "1.2.4"
description = "Local Green, Global Red: Evaluated Path Kernels for Composed Agent Reliability"
readme = "README.md"
requires-python = ">=3.11"
license = "Apache-2.0"
authors = [
    { name = "Jeremy H. Carroll" }
]
keywords = [
    "evaluated-path-kernels",
    "agent-reliability",
    "evaluator-gluing-defect",
    "formal-verification",
    "lean4",
    "finite-obstruction-calculus"
]
dependencies = [
    "numpy>=1.24.0",
    "matplotlib>=3.7.0"
]

[project.optional-dependencies]
dev = [
    "pytest>=7.0.0",
    "pytest-cov>=4.0.0",
    "pytest-xdist>=3.0.0",
    "nbclient>=0.8.0",
    "nbformat>=5.9.0",
    "ipywidgets>=8.0.0",
    "pandas>=2.0.0",
    "ipykernel>=6.0.0",
    "tornado>=6.6.1"
]
notebook = [
    "nbclient>=0.8.0",
    "nbformat>=5.9.0",
    "ipywidgets>=8.0.0",
    "pandas>=2.0.0",
    "ipykernel>=6.0.0",
    "tornado>=6.6.1"
]


[tool.setuptools]
package-dir = {"" = "code"}
py-modules = ["epk_core", "generate_figures"]

[tool.pytest.ini_options]
testpaths = ["code/tests"]
pythonpath = ["code"]
addopts = "--dist=loadgroup"
markers = [
    "xdist_group(name): serialize notebook kernels to avoid Windows port races"
]
filterwarnings = [
    "error",
    "ignore:Proactor event loop does not implement add_reader.*:RuntimeWarning:zmq._future"
]

[tool.uv]
constraint-dependencies = ["pillow>=13.0.0"]

```

## `atlas/archive/100_lggr/010_lggr_i_evaluated_path_kernels/README.md`

- original: `atlas/archive/100_lggr/010_lggr_i_evaluated_path_kernels/README.md`
- sha256: `377b4b2e342d0f09b624fc85ed7dafe2048cc0fc8150a23b14cff286a20f7707`
- words: 505

```markdown
# Local Green, Global Red I

## Evaluated Path Kernels for Composed Agent Reliability

Jeremy H. Carroll

Republication version 1.2.4 — 2026-10-15
Zenodo DOI: [10.5281/zenodo.22881911](https://zenodo.org/records/22881911) (lineage / previous version: [10.5281/zenodo.20675803](https://doi.org/10.5281/zenodo.20675803)).

This package studies a finite and directly testable failure mode in composed
systems: two local validators can pass while the end-to-end validator fails.
For binary verdicts, the evaluator defect is

\[
\Delta_E = E_g - E_1E_2 \in \{-1,0,1\}.
\]

The paper derives finite identities for this defect, gives a conditional kernel
composition theorem, and supplies matching Lean 4 and Python artifacts. The
included examples are synthetic. They do not establish a field-wide failure
rate for language-model agents.

## Read and run

- lggr_i_evaluated_path_kernels.md — canonical manuscript.
- lggr_i_evaluated_path_kernels_claim_ledger.md — claim status and evidence.
- docs/lean_claim_map.md — declarations in the nested Lean project.
- code/epk_core.py — reference implementation.
- code/tests/ — unit, falsifier, mutation, and notebook tests.
- jupyter_notebooks/ — eight lessons from first example to reviewer replay.
- public_export/ — generated figures and notebook launchers.

Run the pinned Python checks from this directory:

    uv run --isolated --frozen --extra dev python -m pytest -n 8 \
      code/tests --cov=epk_core --cov=generate_figures \
      --cov=run_notebook --cov-branch --cov-report=term-missing

The pytest configuration keeps notebook kernels in one xdist group to avoid
Windows port-allocation races; the remaining tests still use eight workers.
The deposit verifier checks statement and branch coverage separately, both in
aggregate and for each production module, at a 95% floor.

Run the two public notebooks:

    python code/run_notebook.py

The public archive contains only the entry notebook
00_how_to_read_this_series.ipynb and the falsification notebook
06_reviewer_reference_verification.ipynb. The other six notebooks remain
supplemental lessons in the repository and are exercised by the test suite.

Build the Lean project:

    cd lean4
    lake build

After all source changes are final, refresh the theorem-level Lean report,
build the Markdown-derived TeX/PDF with exactly two pdfLaTeX passes and the
hash-bound shared preamble, then regenerate and verify the deposit:

    python scripts/capture_axiom_report.py
    python scripts/build_paper_artifacts.py
    python scripts/regen_sha256sums.py
    uv run --isolated --frozen --extra dev python verify_deposit.py --lean
    python scripts/build_deposit_zip.py

The default archive is written to
`lggr_i_evaluated_path_kernels_2026-10-15.zip` (pass `--out` for `dist/`).

The verifier checks the pinned file set in both directions, reruns the Python
suite, checks the fresh axiom report, and reproduces the TeX, PDF, and archive
twice. Passing it confirms reproducible package bytes and executable checks;
it is not independent evidence for the empirical hypotheses.

Historical review records under `docs/rt/` bind an earlier archive hash and do
not review the rebuilt archive.

## Mechanization boundary

The Lean development formally mechanizes the finite Boolean and integer-weight theorems
named in docs/lean_claim_map.md. The real exponential specialization of the
path weights and the differentiable activation model are stated and derived
in prose, not mechanized as real analysis.


## Licence

The paper, figures, and documentation are CC BY 4.0 (LICENSE). Python, Lean,
and release tooling are Apache 2.0 (LICENSE-CODE).

## Citation

    @article{carroll2026lggr1,
      author  = {Jeremy H. Carroll},
      title   = {Local Green, Global Red I: Evaluated Path Kernels for
                 Composed Agent Reliability},
      year    = {2026},
      version = {1.2.4},
      doi     = {10.5281/zenodo.22881911},
      url     = {https://zenodo.org/records/22881911},
      note    = {Zenodo version lineage 10.5281/zenodo.20675803}
    }

```

## `atlas/archive/100_lggr/010_lggr_i_evaluated_path_kernels/SHA256SUMS`

- original: `atlas/archive/100_lggr/010_lggr_i_evaluated_path_kernels/SHA256SUMS`
- sha256: `2d6cc983e536b4a17cc3b89041dd864ab13148917956e2bc596e8cb107ad3989`
- words: 164

```text
536f81d7700c529dad308a45ffd62c900568d03ed5a5f2c5aaa2fee3d790c6ba  .gitignore
9e5f1b3c610b9c2da5c313bf81d577a7d1acec686bdb0384edefa6df0f90cd94  LICENSE
78d430850e29228f33758f63df85047d1016367557b02238159a67e8b44b212b  LICENSE-CODE
f4caa4e6850f348ca7d3140807e8e9191cc2cdb425cbc799febebcd357f62c1e  MANIFEST.sha256
377b4b2e342d0f09b624fc85ed7dafe2048cc0fc8150a23b14cff286a20f7707  README.md
70f78f190991a3e4799671c48955d85d0104ed0c0d5053991827161f2bbbca18  code/carrier_kernel_census.py
b770fe94f33942e83a4b4a826af621da322be20b71cd55da0dddbf73974bc2c3  code/epk_core.py
4f2592e670e885397d80a8917e8563d549f845b47138ac974153a3e59bd2ed2b  code/generate_figures.py
e343a3979e3366386332c206bbb442232a8fafddf0c04c7edf2066d3ebc89358  code/run_notebook.py
f9fc845909961b87d6d2c7e0fec43a408c04ac58b51ec9e44a720cd764af128f  code/tests/test_carrier_kernel_census.py
fcd90f59973d7bc51c43fd4f3a6f949974dd4187980a43c06122cfc63e3d64d9  code/tests/test_epk_core.py
e1e606f35ef59a0b5e515e908e586f5bac26b6055a39d8c7670fefaaa15e0e63  code/tests/test_epk_v121_regressions.py
b59a6ccc8ea389f0562e99d079ae863d924cda03e4d689fe0fbf251b456b9ac0  code/tests/test_finite_theorem_witnesses.py
cf27e616cb11f00579e3c639d916911e4298f600b93631cfc3c709c1dcd30ec8  code/tests/test_invasive_injections.py
b94b859f52d22b2f173a6007fdc1aea2c33ba0c7394455f2a0866fcfcc34c3b0  code/tests/test_notebooks.py
73530b1a27be9a2de076916d5ac405bb7e3be8a84f253169f6a168a9f9877ddc  code/tests/test_release_surface.py
3cdef21c0c30a578d567a8e2349d3f3d2d4b54c78273a05fdc621174ec181061  docs/claim_code_map.yaml
c71206ee8a506748a3ba349cabc6fefd4914ff6e6cf503738db360507b153f22  docs/claim_ir.yaml
d5491b79df8ee3c21d2c44cd54025634350d41fd5aec842a97b57c88ebfdb53b  docs/descriptions.md
45b624e87a9cb4a843f01aea65c3d389e243d06a0dab05ac5fe0771cd27571bb  docs/keywords.md
1a2b00097c50738c5a43980b23dad741b2d27fdb7c4e95afb57f412db593ac98  docs/lean_claim_map.md
e7f43f9bc9b5150f6b2ec6f2ca2bdaf194fdf1134e23b00e8eeeb09d77e56fce  docs/mutation_audit.md
d287f7c2e779171e9dcf410d82db1d57d22f4cb812e708fae8d841136ee0719e  docs/nonclaims.md
415ea5b77650cbcbc20185e17c5f4e85777a5cffaef48d8946ba55de776b89fe  docs/quick_start.md
1fb9a795c29f75817ecca0b2ebf4b8c91773d34dfed3cc40f16d5aa7370fcbb9  docs/references.md
499af69cc96c68d24c22568598a9bdf5944573dce0edcceda2e2eee5b50d27c8  jupyter_notebooks/00_how_to_read_this_series.ipynb
d7104af6c55bae4eaee3158a308d90392dfda35ca2045e9345daf9834ecd5a02  jupyter_notebooks/06_reviewer_reference_verification.ipynb
e3d294ad5bdd4b2eaee2c991795b76e66e774dca1ae008b99ed42072b219e52d  jupyter_notebooks/NOTEBOOK_PLAN.md
ece39d6bb190b7059816708f43dc149899ed01a566a9a4eae4ec61ef8955853c  jupyter_notebooks/epk_nb.py
37e1b0779ff3e715234ab0de81368f94b627c55326d8678eedeec3080e206a15  lean4/.gitignore
33d15d3ba1fa82213ead724b176cd4c0643a78532dd0ea4282c1dad2dbfcf8eb  lean4/01_local_green_counterexample.lean
46cb89b84053de3048ac1083ec186732d00d30029ece2dac2fa85e1bdc44ca18  lean4/02_delta_partition.lean
aa8ba48eb4138e337714c2d8ff50f13ea8cc3c4bcd47befdbb6c1c77a6bb06e6  lean4/03_kernel_composition.lean
3142e58a5a550a60cec4a6ddafe59b5ab9e7e3be7958f8d5d7daf33f160ee465  lean4/03b_product_of_sums.lean
330d286aefd956358a0a059d3781f9f80815440f62216d9b91ec0af561bc9aa5  lean4/03c_g1_set_isomorphism.lean
0493a3f2d7de33469c240c3e89172700d5e08ca79656a60daea0ec53fcb711db  lean4/04_defect_corrected_kernel.lean
d6b20aa4594ff27c596eb1df431e944f624740bef794e56ad5a6f6bf84dbdeda  lean4/05_proposal_weighted_composition.lean
b8537c1a45b5669aba5e9023c897aab2ffb6bbd3f952722cb338028fdaac5965  lean4/06_activation_density.lean
a27218d2d7bde525a21f8665c9c1d8d5083a0bf744f6717bf76fc46b9d42cbfe  lean4/07_dashboard_insufficiency.lean
df956ccb2c60c954829d5a3ecc8d859fbe5ba7f8770b11e4d3492c6d1edee061  lean4/08_primitive_difference_bridge.lean
cb5cb9a100f12b78ec204e2e60991da2d7496a524513616dc2f89a31ca81544f  lean4/09_defect_class_normal_forms.lean
0d33e82130b7397823f065253f38eb4833053bb1b69ff6aab9834b28949abbf2  lean4/10_egd_zero_gate.lean
0f86440b0792acb1db568a31f1e660bc8f986c0eb09a0c6c53948b9dedf96cee  lean4/11_egd_decomposition.lean
9896afe762875a3b3a129f3cc72a46fa2f3bdb3409a09e713f8762363b515a0a  lean4/12_signed_defect_balance.lean
e7b423f1a7b37ae43949cbf557b3f5e49f4445ad031df4399ff54a064ebb227b  lean4/13_two_rate_dashboard_insufficiency.lean
21fb7acd829b62c72cb352695ae2da57d765071c786f5cd287869240b7950179  lean4/14_defect_moment_reconstruction.lean
2f0ae644b67c4372abe67eddfce636ce70268b2e8eb92c65bb404f8c920c7826  lean4/15_ngd_exposure_decomposition.lean
fb5e2ef49b54b2e927d591e83c09f9e7000488845fe2fb6fb262bc358978e547  lean4/16_diagnostic_quotient_sufficiency.lean
a7aaacd09857f058cf883ec21710b8ee9d45a5f07a248a70053961a70b7bd811  lean4/17_defect_packet_non_sufficiency.lean
236c5158835239fac4305be79be705577182a80c9c823e04c5085981e8cdf74d  lean4/18_defect_packet_one_bit_reconstruction.lean
8f8a34fbbdc404a8e51d247aeba8ac6466bb8ca1840ad36ca928482594790bc3  lean4/19_defect_kind_normal_form.lean
4b740cfdeccd91913f9cda2789c930b15902c5f196276340562fa79840adeca9  lean4/20_bool_dashboard_minimality.lean
0869eecc6941a14259b0718537ef7650bfbd90f175e83bf6ce02f5c9c0c9001e  lean4/21_carrier_kernel_quotient.lean
a5a0df55f51e4886a03d7039a09df6bdd23e756f90f83b8b675069b56d142eb4  lean4/22_detector_adequacy.lean
604679e609fc65e8913206a9f412ace42a24cc2031c113847ff1d7ca0aa96942  lean4/axiom_report.txt
fe1c94f1910b0dfe6fbcb4a5410183d7d9d5d0f42aa20d3e60195f5c15dc5b4e  lean4/core.lean
0fd59c790fbea0ad865301872b0146c5d4f89d1e72ef5898d0b1d9756e6523c2  lean4/lake-manifest.json
7d127372b0ef527c441f350fa7e048286ece5a3b4319e914ed63f063c4b47aeb  lean4/lakefile.lean
3aac669c7a910ec2389f4e4f921b605adf6ebf2d1e0c9b9cd0be4d33f3f5db71  lean4/lean-toolchain
dfd2fe96d17f33468f41c93e45b6a882ecce40eee502ebb0e3b903c952aa5ad0  lean4/lggr_i_evaluated_path_kernels.lean
76d9f9dc1ddd85ad293f026dbb7f0bc3437e169c2d37bee69ea8ba727926bb69  lean4/primitive_difference.lean
61fc190488b43d777719a5e9aa97d58ea964a3e918040e9908bcc7c336aa43ec  lggr_i_evaluated_path_kernels.md
097157ac3e4648090259250f9efd76d8bf26c50920193862cd7fcf5d339d0776  lggr_i_evaluated_path_kernels.pdf
6be7f5194d4cc188852ecd8e785165a78b766019873a63a4aa7149540ad999a7  lggr_i_evaluated_path_kernels.tex
e62ebf44380bd154d219e3ed588898159aeae2c7066dd29c5e0a1f9083a2d7ef  lggr_i_evaluated_path_kernels_change_log.md
b8a4fc87dd215f306234aacf81fc7fdc37c68b2ed839686a03b4453d26eb5af7  lggr_i_evaluated_path_kernels_claim_ledger.md
8d3f8edc8ad090b2316263e0c70a7330dd7d73243aafe7e8d9111079e2412838  public_export/figure_1_lggr_diagnostics.pdf
f8bb1b6c9785bebdea8c215fc73d0f58da331cf2821606bbf223e20136dac47a  public_export/figure_1_lggr_diagnostics.png
8d3f8edc8ad090b2316263e0c70a7330dd7d73243aafe7e8d9111079e2412838  public_export/figure_lggr_phase_boundary.pdf
f8bb1b6c9785bebdea8c215fc73d0f58da331cf2821606bbf223e20136dac47a  public_export/figure_lggr_phase_boundary.png
ebcec4e6915babedbb5f8b7a6c0fbf3f65205e551fa88b270d1bbac342e4b449  public_export/run_notebook.bat
7a9c892b5459efd2e9df7af7b67cc3a53b0cf501386adb037f892df9ed5c017d  public_export/run_notebook.ps1
e4071116023e81f2a4ef54408770782d798fa797937c2f27ebc514bcc2ca8cad  public_export/run_notebook.sh
3d680a3bdfd9df60fda7bdd50202509146842078a18d112ecb72301e75e12f9b  pyproject.toml
392b9a74a70770c61ff4605ad1ec46002c5c147e441c5600fc4ebdcadefa9ad7  scripts/build_deposit_zip.py
0b317744d2c1d034df7a9b6d6c1c3e47d907c572561975403c6f22868386dc73  scripts/build_paper_artifacts.py
cbbba56af6f8f812089182782a825a974249486ec4f04db016a24541e503f30c  scripts/capture_axiom_report.py
e2a8ac43c7abd8b971916d51e68f126798352d1bc0f2f05e3b2764c8176fb6dd  scripts/obstruction-preamble.tex
5dc92c5dc7c921e66c4b1dc7874b737ffe1e3a2942148dbe789dbf115720691c  scripts/regen_sha256sums.py
191bf9e7c2fc9a8bc8b7f2d5b6f221e45e90fb23c28538cb60a0c09d7aa2a533  uv.lock
a2b8f42a841cc154d86dfcfe27edf5ed7b9b673bcf38b8e5c094d67f85e7e0a3  verify_deposit.py
a3f4bfd4774bf850aa9ded3810386d8b939ec0362d79840b833ac5f072cf311d  zenodo_metadata.json

```

## `atlas/archive/100_lggr/010_lggr_i_evaluated_path_kernels/uv.lock`

- original: `atlas/archive/100_lggr/010_lggr_i_evaluated_path_kernels/uv.lock`
- sha256: `191bf9e7c2fc9a8bc8b7f2d5b6f221e45e90fb23c28538cb60a0c09d7aa2a533`
- words: 18648

```text
version = 1
revision = 5
requires-python = ">=3.11"
resolution-markers = [
    "python_full_version >= '3.14' and sys_platform == 'win32'",
    "python_full_version >= '3.14' and sys_platform == 'emscripten'",
    "python_full_version >= '3.14' and sys_platform != 'emscripten' and sys_platform != 'win32'",
    "python_full_version >= '3.12' and python_full_version < '3.14' and sys_platform == 'win32'",
    "python_full_version >= '3.12' and python_full_version < '3.14' and sys_platform == 'emscripten'",
    "python_full_version >= '3.12' and python_full_version < '3.14' and sys_platform != 'emscripten' and sys_platform != 'win32'",
    "python_full_version < '3.12' and sys_platform == 'win32'",
    "python_full_version < '3.12' and sys_platform == 'emscripten'",
    "python_full_version < '3.12' and sys_platform != 'emscripten' and sys_platform != 'win32'",
]

[manifest]
constraints = [{ name = "pillow", specifier = ">=13.0.0" }]

[[package]]
name = "appnope"
version = "1.0.0"
source = { registry = "https://pypi.org/simple" }
sdist = { url = "https://files.pythonhosted.org/packages/11/f7/a82489c2b6ebe32d3e2831895ae19c77861f0eadf3bb16034484d965dbb2/appnope-1.0.0.tar.gz", hash = "sha256:685db59cb6043c3c2e528adc0b3bce3a5f8d09bcf7492c6ea650d1b7421f3c49", size = 5454, upload-time = "2026-08-20T21:36:13.748Z" }
wheels = [
    { url = "https://files.pythonhosted.org/packages/46/c7/6b687cb0f83d2a51017d47953f2ee430ffad6fec2a8ebc964e0718a33eb1/appnope-1.0.0-py3-none-any.whl", hash = "sha256:6fe0c04218aab65c54c4ff81638cdbf848d89f5653b74d68638a137f200dd16e", size = 4158, upload-time = "2026-08-20T21:36:12.444Z" },
]

[[package]]
name = "asttokens"
version = "3.0.2"
source = { registry = "https://pypi.org/simple" }
sdist = { url = "https://files.pythonhosted.org/packages/25/1e/faf0f247f6f881b98fc4d6d07e14085cb89d13665084e6d6ac1dc2c03d0b/asttokens-3.0.2.tar.gz", hash = "sha256:3ecdbd8f2cc195f53ccada3a613538bb5f9ef6f6869129f13e03c30a677b8fe2", size = 63136, upload-time = "2026-07-12T03:31:49.084Z" }
wheels = [
    { url = "https://files.pythonhosted.org/packages/d4/2b/04b8a15f3a1c77bc79ddf5c73875327f34b4fa75982df2b76e45e402d364/asttokens-3.0.2-py3-none-any.whl", hash = "sha256:9da13157f5b28becde0bd374fc677dcd3c290614264eff096f167c469cd9f933", size = 28702, upload-time = "2026-07-12T03:31:47.542Z" },
]

[[package]]
name = "attrs"
version = "26.1.0"
source = { registry = "https://pypi.org/simple" }
sdist = { url = "https://files.pythonhosted.org/packages/9a/8e/82a0fe20a541c03148528be8cac2408564a6c9a0cc7e9171802bc1d26985/attrs-26.1.0.tar.gz", hash = "sha256:d03ceb89cb322a8fd706d4fb91940737b6642aa36998fe130a9bc96c985eff32", size = 952055, upload-time = "2026-03-19T14:22:25.026Z" }
wheels = [
    { url = "https://files.pythonhosted.org/packages/64/b4/17d4b0b2a2dc85a6df63d1157e028ed19f90d4cd97c36717afef2bc2f395/attrs-26.1.0-py3-none-any.whl", hash = "sha256:c647aa4a12dfbad9333ca4e71fe62ddc36f4e63b2d260a37a8b83d2f043ac309", size = 67548, upload-time = "2026-03-19T14:22:23.645Z" },
]

[[package]]
name = "cffi"
version = "2.1.1"
source = { registry = "https://pypi.org/simple" }
dependencies = [
    { name = "pycparser" },
]
sdist = { url = "https://files.pythonhosted.org/packages/9e/ef/008a1939e372c06329a3fce4279c02f328488f3526744906eeec3da7ad5f/cffi-2.1.1.tar.gz", hash = "sha256:dd31f52ea1086513bb9df30f8fcee9b8918323ae067a3d5b78bc826a000712be", size = 530807, upload-time = "2026-08-03T21:21:18.939Z" }
wheels = [
    { url = "https://files.pythonhosted.org/packages/70/d2/16d99a0c4948febc0ebd133a13b2f688ff7f8cb04da971e1128872ce0c03/cffi-2.1.1-cp311-cp311-macosx_10_15_x86_64.whl", hash = "sha256:c8d2c9fd1f2d16f780d15127abb050d13d1a76c03a4bd87d7e4980e45e511e12", size = 183838, upload-time = "2026-08-03T21:19:29.637Z" },
    { url = "https://files.pythonhosted.org/packages/cd/95/31b535a9f0220ae9f357de4a08d57ce89cb417653c2fd9f075f50822a388/cffi-2.1.1-cp311-cp311-macosx_11_0_arm64.whl", hash = "sha256:398aff33cee2767e3e781d2554c54bd0dff386bb437581e0d8011fde1a942ec1", size = 184168, upload-time = "2026-08-03T21:19:30.764Z" },
    { url = "https://files.pythonhosted.org/packages/ad/5a/4707a0dc1f203f5dde5a907b0d4e3c25d71120241048bd5bc6f1bb9d4e71/cffi-2.1.1-cp311-cp311-manylinux1_i686.manylinux2014_i686.manylinux_2_17_i686.manylinux_2_5_i686.whl", hash = "sha256:154852545011f779917b11c78db2358d095da62a9a172b78ad0a583ee5adc0d0", size = 211805, upload-time = "2026-08-03T21:19:31.867Z" },
    { url = "https://files.pythonhosted.org/packages/ad/66/c19feabb28485b6e0bbaaafa90837a1ef5d302e90f2178bd33f17a49879b/cffi-2.1.1-cp311-cp311-manylinux2014_aarch64.manylinux_2_17_aarch64.whl", hash = "sha256:3311ed60d36f83378794e1009ac6258bafbf81f7888b4caa7b35a521e3f95813", size = 218716, upload-time = "2026-08-03T21:19:32.896Z" },
    { url = "https://files.pythonhosted.org/packages/a7/92/500760486c8baab49a7a8a58ba7fc3355ec3974b454b8a09e528efde9e1d/cffi-2.1.1-cp311-cp311-manylinux2014_ppc64le.manylinux_2_17_ppc64le.whl", hash = "sha256:6e192623c49c94421616a5778fba35cf0d5a8d000650c1967ef4448ee5cdd990", size = 205569, upload-time = "2026-08-03T21:19:34.142Z" },
    { url = "https://files.pythonhosted.org/packages/a5/a7/a67c733254d6e7373f7822f8082d8d6beade791e0cf12a7611f376fa61c7/cffi-2.1.1-cp311-cp311-manylinux2014_s390x.manylinux_2_17_s390x.whl", hash = "sha256:a6e721d4b0e45d5b65e87534470e67b18dcd092c83f68fba09f152b9cbc061af", size = 204907, upload-time = "2026-08-03T21:19:35.174Z" },
    { url = "https://files.pythonhosted.org/packages/f7/a4/4399daaf8f7dfee9d7c3327fdb0426ee041cc63edc358b93911ceb2bfc7a/cffi-2.1.1-cp311-cp311-manylinux2014_x86_64.manylinux_2_17_x86_64.whl", hash = "sha256:34e261f78cb6ceaaa36f42f2613f4380d94d9c759a9c73c769ee6e0247364632", size = 217807, upload-time = "2026-08-03T21:19:36.286Z" },
    { url = "https://files.pythonhosted.org/packages/28/f7/dabe6da2466ecbd82dc62e7342dc6b1065dad990c06f00f0ede9ebf2a0ed/cffi-2.1.1-cp311-cp311-musllinux_1_2_aarch64.whl", hash = "sha256:7225e4514edb64eb6740324353e0da0711954fd8d7da4576755b1c6e09b697cd", size = 221252, upload-time = "2026-08-03T21:19:37.416Z" },
    { url = "https://files.pythonhosted.org/packages/ce/87/616202d8e51342c07d2534c510111c4cc37201775ce8f60802c9335d1edd/cffi-2.1.1-cp311-cp311-musllinux_1_2_i686.whl", hash = "sha256:df913725b79db7bcf03448f36b7bf8815363417d5b58deecf9305e3e30f0f21a", size = 214214, upload-time = "2026-08-03T21:19:38.507Z" },
    { url = "https://files.pythonhosted.org/packages/b4/c6/ab025d75d2c26c19b087c0124e75ee31cb65032f4fe345d356d8c507ab97/cffi-2.1.1-cp311-cp311-musllinux_1_2_x86_64.whl", hash = "sha256:f5cfbc5fe74540d335175b656c725d74d90e3730c626d92575eea35029d9afaa", size = 219408, upload-time = "2026-08-03T21:19:39.809Z" },
    { url = "https://files.pythonhosted.org/packages/db/e2/7e8109f65445bdc673a7b54f02c677de462db75674220fd1335efc8eb598/cffi-2.1.1-cp311-cp311-win32.whl", hash = "sha256:f8ec5e643a9a937f64e1999eb9f75d072263751912dc5cd06d3c85f8f44be7c3", size = 174470, upload-time = "2026-08-03T21:19:41.246Z" },
    { url = "https://files.pythonhosted.org/packages/73/c0/77ba02423c2f7d7091143c45cd49e0e6575c4c1967394bb542bd923a9b74/cffi-2.1.1-cp311-cp311-win_amd64.whl", hash = "sha256:42f6930c31dc7f50732c9ae793c2786c7b6b044195967bbdde40bb9be81c4cc0", size = 185096, upload-time = "2026-08-03T21:19:42.615Z" },
    { url = "https://files.pythonhosted.org/packages/7c/47/9f1f85f9672ceda4984dc6c4f8824e8558992a2972c3d3c81fb8eb28d4ba/cffi-2.1.1-cp311-cp311-win_arm64.whl", hash = "sha256:c7659f22557c5a0bc4855cd635f55edec690cc008a40768527762cb9fb263455", size = 179941, upload-time = "2026-08-03T21:19:43.747Z" },
    { url = "https://files.pythonhosted.org/packages/10/69/43965eccfdead3b9220015fd1320e117be8c6ed01a62ffab76eeb752f5d5/cffi-2.1.1-cp312-cp312-macosx_10_15_x86_64.whl", hash = "sha256:c8c69575568085ba0b1b10c0249d779a214aea6f6522e949a0fc9fb0fcb449d0", size = 184821, upload-time = "2026-08-03T21:19:44.887Z" },
    { url = "https://files.pythonhosted.org/packages/54/7d/16e5a096677b5e313ca80cd5e5170efa3ea44624a82bb111925522da64b1/cffi-2.1.1-cp312-cp312-macosx_11_0_arm64.whl", hash = "sha256:f81b3b8f3d4e343550fa4baa0e479bba9f2d29ce9c2e9b51d1ce1718d7442fcf", size = 184719, upload-time = "2026-08-03T21:19:46.129Z" },
    { url = "https://files.pythonhosted.org/packages/56/e6/8941622732edec876dd17d0453dce07317ae96db34f2ec1436c9d3785986/cffi-2.1.1-cp312-cp312-manylinux1_i686.manylinux2014_i686.manylinux_2_17_i686.manylinux_2_5_i686.whl", hash = "sha256:811bd1e21d32de12efca32393a0ab3f5133b54fce9bd44b8bd77ab07da14bf6a", size = 214799, upload-time = "2026-08-03T21:19:47.218Z" },
    { url = "https://files.pythonhosted.org/packages/44/de/f98430906df1545ffde0d543dd124a7a439bc2cd32b36b9c53f805df7333/cffi-2.1.1-cp312-cp312-manylinux2014_aarch64.manylinux_2_17_aarch64.whl", hash = "sha256:68e62fe11f30d5ca8289242866f0a5291402d8529ca2178ab8afc5c9694ae890", size = 222389, upload-time = "2026-08-03T21:19:48.331Z" },
    { url = "https://files.pythonhosted.org/packages/6a/5b/717f1526b9957b34456313c31645c5b82b8fb5c3fe9e4752999be7128bfc/cffi-2.1.1-cp312-cp312-manylinux2014_ppc64le.manylinux_2_17_ppc64le.whl", hash = "sha256:4a7c934f7360e8cd64fe9efadcbd10c7c6364f531e432b9a4bf5ccbc9e0e8b50", size = 210249, upload-time = "2026-08-03T21:19:49.543Z" },
    { url = "https://files.pythonhosted.org/packages/64/b3/f8aa4f3e34986c7e4ec45072d1b1b9dd295b6b18007b45518d79726dd725/cffi-2.1.1-cp312-cp312-manylinux2014_s390x.manylinux_2_17_s390x.whl", hash = "sha256:3143d81e29e1e20a9ce10901ec369012947876596f75a222235965f2b7ae832e", size = 208775, upload-time = "2026-08-03T21:19:50.918Z" },
    { url = "https://files.pythonhosted.org/packages/b1/db/dceb9dd5b231e1da801793f8acc9f3c52a7e1afe40bb1aae37e02b0faad5/cffi-2.1.1-cp312-cp312-manylinux2014_x86_64.manylinux_2_17_x86_64.whl", hash = "sha256:c1453022f490d2459a11819d83ad1d586e9ff65a12ac3e705ffebd46d3685dcf", size = 221822, upload-time = "2026-08-03T21:19:52.054Z" },
    { url = "https://files.pythonhosted.org/packages/a0/d2/6cd24ae3be000a634109c247d1475d62e5616d0dc78c82770942ec384248/cffi-2.1.1-cp312-cp312-musllinux_1_2_aarch64.whl", hash = "sha256:208f941bb9d18e768138677f0a6d2ce01f590df56043dda1df1535ac57c88517", size = 225232, upload-time = "2026-08-03T21:19:53.109Z" },
    { url = "https://files.pythonhosted.org/packages/cb/52/3fa190537004dd7f0ab860a6dc7c0175b8667f68d1e618a46f5498d30250/cffi-2.1.1-cp312-cp312-musllinux_1_2_x86_64.whl", hash = "sha256:210019b6c7cf07f081b4c54635c8cf744377001350e29cc0f81c4377b4797735", size = 223597, upload-time = "2026-08-03T21:19:54.515Z" },
    { url = "https://files.pythonhosted.org/packages/80/fb/0bb75b7039588c074b37ae99f40d9bfddf990ecb2fbc346ebccd2e56b9be/cffi-2.1.1-cp312-cp312-win32.whl", hash = "sha256:046bfc24911b37851ee1b51aab8bffe713d89c68c6a057b09484ce9fd5f69b4e", size = 175292, upload-time = "2026-08-03T21:19:55.566Z" },
    { url = "https://files.pythonhosted.org/packages/d9/79/615cc094e2fb508cade7de88d3b4f6c4ec2bab695c97bce9153dc65aadf5/cffi-2.1.1-cp312-cp312-win_amd64.whl", hash = "sha256:f53e442b08449d42821fa4a4fba000095af9f62742a500f978a9f557ec44339a", size = 185919, upload-time = "2026-08-03T21:19:56.89Z" },
    { url = "https://files.pythonhosted.org/packages/70/c6/d0ea84713fe46b243a436a18fcd47d639732747e21635c8a27191b06dc30/cffi-2.1.1-cp312-cp312-win_arm64.whl", hash = "sha256:7bde5e4cc5c10140859842b9d383af292b22639a4dffb725314baf45968cef80", size = 180093, upload-time = "2026-08-03T21:19:58.155Z" },
    { url = "https://files.pythonhosted.org/packages/9d/f4/035513d4117049066b4779dc3b7c0c0fdad175fa13731c9f4003f1cd1478/cffi-2.1.1-cp313-cp313-ios_13_0_arm64_iphoneos.whl", hash = "sha256:b5bdfd1c873d4e093aabc0ca84c4ca6dbc4f752afb5c86f146d9742580c9da2e", size = 194248, upload-time = "2026-08-03T21:19:59.399Z" },
    { url = "https://files.pythonhosted.org/packages/76/af/2aeb4dbb5fc41a04161ae9ff1518de7cec08e164f44a8ce6a4cf7fd2cd1d/cffi-2.1.1-cp313-cp313-ios_13_0_arm64_iphonesimulator.whl", hash = "sha256:31348097ff5bbe827ccc41795d4dd099d9f0625e7def00ee653c137a490c2a6c", size = 196908, upload-time = "2026-08-03T21:20:00.746Z" },
    { url = "https://files.pythonhosted.org/packages/a7/46/2e5fdde8555706dd98139a910ca11be02809f3f605ce956f655d0214e100/cffi-2.1.1-cp313-cp313-macosx_10_15_x86_64.whl", hash = "sha256:9d2055050ea716bd38b7f7f1579c275386646b4894c155a3e2f3cd62ed41b7c6", size = 184805, upload-time = "2026-08-03T21:20:02.02Z" },
    { url = "https://files.pythonhosted.org/packages/55/41/4c7042f317b9217502988f0873af87e16ad606dc20f84e546e3e6ce9764c/cffi-2.1.1-cp313-cp313-macosx_11_0_arm64.whl", hash = "sha256:19ee6127ee34de7d83ce3d371ebc5ed91addbdcc39f9ab15ce4eb35a4e534971", size = 184764, upload-time = "2026-08-03T21:20:03.141Z" },
    { url = "https://files.pythonhosted.org/packages/43/1f/1c3d90d91811c8f86ced9ed637956c54bfe5b79ca98fe976d7f8c8979f6b/cffi-2.1.1-cp313-cp313-manylinux1_i686.manylinux2014_i686.manylinux_2_17_i686.manylinux_2_5_i686.whl", hash = "sha256:6a8dddef476fab96d066d578fc88526767b836ab5ab21754e1d5bf3879c31c7c", size = 214722, upload-time = "2026-08-03T21:20:04.377Z" },
    { url = "https://files.pythonhosted.org/packages/37/6f/3b5ce4c3b2192d250f04908f2bfd91ef34552ec8f7716a5d4abdb8d67bb2/cffi-2.1.1-cp313-cp313-manylinux2014_aarch64.manylinux_2_17_aarch64.whl", hash = "sha256:f16c709686a78c727bbbf059f92b0bf41c6fc60deec706d2dc19f529175a6125", size = 222369, upload-time = "2026-08-03T21:20:05.544Z" },
    { url = "https://files.pythonhosted.org/packages/02/10/4b3c75dde3d9663c9e02ba05c2668b954f671d4bbe346413ca8c696b295a/cffi-2.1.1-cp313-cp313-manylinux2014_ppc64le.manylinux_2_17_ppc64le.whl", hash = "sha256:fcd22650c908d7b7da162bbfaab594a1227a15d1643a98c68b122ac642fa2264", size = 210175, upload-time = "2026-08-03T21:20:06.75Z" },
    { url = "https://files.pythonhosted.org/packages/df/62/14f74b9543e605d17701dc797b815958b8bb70b7624ce1b832ddad48ed6c/cffi-2.1.1-cp313-cp313-manylinux2014_s390x.manylinux_2_17_s390x.whl", hash = "sha256:aa9511c62d14da7aacc9b4bf51f3f697a621e83b2d6919008243c3aad168eea3", size = 208670, upload-time = "2026-08-03T21:20:08.04Z" },
    { url = "https://files.pythonhosted.org/packages/95/95/86342356ff5953b3fb06f7ef7c5bee212d45e770abc7218d451b9148313c/cffi-2.1.1-cp313-cp313-manylinux2014_x86_64.manylinux_2_17_x86_64.whl", hash = "sha256:a931079504ecc49efed7744c476a5c343a92fabf66dec2db95edb1b2fdc770e2", size = 221824, upload-time = "2026-08-03T21:20:09.274Z" },
    { url = "https://files.pythonhosted.org/packages/eb/ff/7b3429ff53aafe931ed8a5fc69f481bbef7ba6de87ddcbb63d08f483f613/cffi-2.1.1-cp313-cp313-musllinux_1_2_aarch64.whl", hash = "sha256:a2d7755bef5a12ed488f4ef1f1b69ee9191d7396083b755a5d2295f6edb4768b", size = 225148, upload-time = "2026-08-03T21:20:10.7Z" },
    { url = "https://files.pythonhosted.org/packages/34/34/a95870b9221e09cf4f2ce3178b1a210abdfe63a1bd357da940418d7b8d15/cffi-2.1.1-cp313-cp313-musllinux_1_2_x86_64.whl", hash = "sha256:e0bcb7e0f677f543555d2adff3bf19c05f66cdb4796e5ff602442ab2fe3c4ef7", size = 223564, upload-time = "2026-08-03T21:20:12.165Z" },
    { url = "https://files.pythonhosted.org/packages/70/ea/839b50531021a647fb5e929f72cf97bc1ff702b5472166164b5b6e76b851/cffi-2.1.1-cp313-cp313-win32.whl", hash = "sha256:334644fbac4eff73d985a17a91226df55d0f394160c4cfb880e084c8f7161cac", size = 175263, upload-time = "2026-08-03T21:20:13.559Z" },
    { url = "https://files.pythonhosted.org/packages/60/a6/8b149b2c3f2e11aaa1618ef64500b45f50f22c57a977a4dff1aff1f91042/cffi-2.1.1-cp313-cp313-win_amd64.whl", hash = "sha256:1aa5645c30469b09530c4ebca77ebf8f17618293c58f8549cb1a543a50236e7d", size = 185688, upload-time = "2026-08-03T21:20:14.69Z" },
    { url = "https://files.pythonhosted.org/packages/01/9a/11f687cb39d6a3504060d5242f04f48c735afb4d3d533958a20594890cb2/cffi-2.1.1-cp313-cp313-win_arm64.whl", hash = "sha256:63bbfd5ded17c4840ac07cd8f1c21ba9d9708141f840b324f422f41b207e3973", size = 180078, upload-time = "2026-08-03T21:20:15.917Z" },
    { url = "https://files.pythonhosted.org/packages/d3/7b/d6bbf82b8b96e7391438898c42f5bd96dd02030fd5b64937d248220003e2/cffi-2.1.1-cp314-cp314-ios_13_0_arm64_iphoneos.whl", hash = "sha256:7dbb61fe3a7699468030f71bbe5f8a0e326a151daa91beb11a6fc1f980c55e1c", size = 194064, upload-time = "2026-08-03T21:20:17.148Z" },
    { url = "https://files.pythonhosted.org/packages/94/e6/bcc91b283be94735e268487a054004f0aa19947b6348fa367db53230abc8/cffi-2.1.1-cp314-cp314-ios_13_0_arm64_iphonesimulator.whl", hash = "sha256:f24fb43132a4c6b4cb4eb029492919b2db645be6808d738f244fd146c03c32cb", size = 196720, upload-time = "2026-08-03T21:20:18.268Z" },
    { url = "https://files.pythonhosted.org/packages/d9/99/c4b0c17cacdc9c3b8f280026286a9826d6a208c0f047591a3c3ce99b91fd/cffi-2.1.1-cp314-cp314-macosx_10_15_x86_64.whl", hash = "sha256:d28630f5854ab07ab1fd4aba756de52326c82e6be15d414b12793f1975048b54", size = 184964, upload-time = "2026-08-03T21:20:19.708Z" },
    { url = "https://files.pythonhosted.org/packages/b3/a9/9db617d05d7367c1ad0ab00b3aa6e6f9281edd689b4ee9ea0e5a84e89c97/cffi-2.1.1-cp314-cp314-macosx_11_0_arm64.whl", hash = "sha256:661c298b4821edebead0c91edd2b00374d67ad7c5a1f7a91d4442633b79d6a72", size = 184962, upload-time = "2026-08-03T21:20:20.833Z" },
    { url = "https://files.pythonhosted.org/packages/67/b8/b42132ca113dc567d37684437b46ca1dafc885902b02a110a02d5b511857/cffi-2.1.1-cp314-cp314-manylinux2014_aarch64.manylinux_2_17_aarch64.whl", hash = "sha256:58acb8ab8e295e6c5ea12f888cbb13cf21511ef2a3303a23f4325c29d17fe5c1", size = 222328, upload-time = "2026-08-03T21:20:22.118Z" },
    { url = "https://files.pythonhosted.org/packages/80/10/c5c0cbf0a657aecf59ef511409734230bf556f05a0d6c9eed7aa5c0a0166/cffi-2.1.1-cp314-cp314-manylinux2014_ppc64le.manylinux_2_17_ppc64le.whl", hash = "sha256:456a61fa52d579ebf9df2e9552ead5129855dbaff6c1e5a9b1bc408809bdc062", size = 209985, upload-time = "2026-08-03T21:20:23.401Z" },
    { url = "https://files.pythonhosted.org/packages/d5/6c/bfa0b87b03b9238148beca990292843c9396ba069b54496596594173de7b/cffi-2.1.1-cp314-cp314-manylinux2014_s390x.manylinux_2_17_s390x.whl", hash = "sha256:a4f00aa42f75d6e4595e8866e748cc1705adc0cddfeb2ca86d0d03993d63ba03", size = 208530, upload-time = "2026-08-03T21:20:24.628Z" },
    { url = "https://files.pythonhosted.org/packages/e9/02/4e7d553a7ac4b4238b38b3c1b80d486e9d4436f8d2acbf87a0997fe3f402/cffi-2.1.1-cp314-cp314-manylinux2014_x86_64.manylinux_2_17_x86_64.whl", hash = "sha256:b0431303acaea1089ad4b3e9ce4e6518193def1118d4073ca848635ee4ea2e96", size = 221525, upload-time = "2026-08-03T21:20:25.758Z" },
    { url = "https://files.pythonhosted.org/packages/82/1d/a4aaf9babd75acb4d5f223bff71533bee748dd770a382619a798960ee9ba/cffi-2.1.1-cp314-cp314-musllinux_1_2_aarch64.whl", hash = "sha256:64faea20f4e2613363a1a9b9c7dd73058f3ecd00133a511e72ad7c511658f527", size = 225053, upload-time = "2026-08-03T21:20:26.985Z" },
    { url = "https://files.pythonhosted.org/packages/81/10/5dc0e7bdd18e22107054288283380fc97a06ae3f1656a106908d666a3c88/cffi-2.1.1-cp314-cp314-musllinux_1_2_x86_64.whl", hash = "sha256:5c58fe613dc5e5336357eff555824a314d8e43282600435c8d1cb6a7a2fedd13", size = 223213, upload-time = "2026-08-03T21:20:28.277Z" },
    { url = "https://files.pythonhosted.org/packages/0b/e9/d0061c364cde06ee43168a0d076ac1da512cbc380d44767b844ba34fe2b6/cffi-2.1.1-cp314-cp314-win32.whl", hash = "sha256:1a18a57b58cfb21fc28d72e876acf10eaed67a1ed96226f92af4df681d571c4c", size = 177682, upload-time = "2026-08-03T21:20:44.288Z" },
    { url = "https://files.pythonhosted.org/packages/a7/06/1c3e01e3ba14c39f6d10bfbac52753b7e22259e38088e5cfe1d704918690/cffi-2.1.1-cp314-cp314-win_amd64.whl", hash = "sha256:3222ba5d678f80a030e6afbcc33dc1ae5cb45facabb61cee2c7016b8432fde48", size = 187949, upload-time = "2026-08-03T21:20:45.623Z" },
    { url = "https://files.pythonhosted.org/packages/87/5b/da4e39efe18eeb89cf580ea9cfc66b6a7c3eadb808fc0cc1d3a295cb5a5d/cffi-2.1.1-cp314-cp314-win_arm64.whl", hash = "sha256:ab36d55f9ed2d067327667c2fea18dda018eb628dd6347aa01dda6cf1f5d3836", size = 182947, upload-time = "2026-08-03T21:20:46.955Z" },
    { url = "https://files.pythonhosted.org/packages/23/59/40338bf421c5accea1d45158170c87006ef1cd371b05c077e76476949728/cffi-2.1.1-cp314-cp314t-macosx_10_15_x86_64.whl", hash = "sha256:7750c6449dff7864bb9bb27ddfb0267756189201a3afc911d82b3caacd70dfc3", size = 188504, upload-time = "2026-08-03T21:20:29.495Z" },
    { url = "https://files.pythonhosted.org/packages/7d/47/5ecf1023850036e674c77ec4de86182d309ae344e39e7cba984b7df5d647/cffi-2.1.1-cp314-cp314t-macosx_11_0_arm64.whl", hash = "sha256:0beceaabe56af686895136a2de78db54ecd8e4046b236b8fd6d6cb61389e9bf2", size = 188259, upload-time = "2026-08-03T21:20:31.291Z" },
    { url = "https://files.pythonhosted.org/packages/2a/9c/92934c3bea9f785b23eba304538c0b4d37a2a96d2431eb3a1bc87a11aa19/cffi-2.1.1-cp314-cp314t-manylinux2014_aarch64.manylinux_2_17_aarch64.whl", hash = "sha256:49cbc70e6542d4ccccb936558d1064a8012541e78f821f955cff24e357776c94", size = 223864, upload-time = "2026-08-03T21:20:32.571Z" },
    { url = "https://files.pythonhosted.org/packages/4d/45/ba4c93527bc38616a8bd36488acb69a2212d60486794f0c1f318949bbb76/cffi-2.1.1-cp314-cp314t-manylinux2014_ppc64le.manylinux_2_17_ppc64le.whl", hash = "sha256:e2d65b31f36619cda3999b78b2aa9632e76b78448e7a56fc4240824200e7c4fc", size = 211538, upload-time = "2026-08-03T21:20:33.808Z" },
    { url = "https://files.pythonhosted.org/packages/80/e9/b6ef565e452acb932fb0cb5443f44a78efbd1233e566f02b5a83855e9115/cffi-2.1.1-cp314-cp314t-manylinux2014_s390x.manylinux_2_17_s390x.whl", hash = "sha256:28907ab9bfb6aa13184cfc17c6b8e1023c5ab6fd7076d8c20a35e59fe04f8f29", size = 210688, upload-time = "2026-08-03T21:20:34.974Z" },
    { url = "https://files.pythonhosted.org/packages/9a/95/eff5f0cee78d2eabc7eebffec40d3fc1876b5f3c95582e018bb4b99601f2/cffi-2.1.1-cp314-cp314t-manylinux2014_x86_64.manylinux_2_17_x86_64.whl", hash = "sha256:51b31d1c98274844cfd7838ce00bfc27c7423a4dc00fc0772fc3331c2cc90676", size = 223803, upload-time = "2026-08-03T21:20:36.564Z" },
    { url = "https://files.pythonhosted.org/packages/fa/01/579d39fb8bef00a335a23d83757b44feb24cd6345a2c451b64cb67b9c362/cffi-2.1.1-cp314-cp314t-musllinux_1_2_aarch64.whl", hash = "sha256:5e7cecbaadb83884793e05828cee59b210b24583b9c7425d0ba6a754fe22eb4e", size = 226763, upload-time = "2026-08-03T21:20:37.816Z" },
    { url = "https://files.pythonhosted.org/packages/8d/b0/0b44f47c60b01b57b6e2bbd92343f13a85a1d93bc46ccf6e47e244acd99c/cffi-2.1.1-cp314-cp314t-musllinux_1_2_x86_64.whl", hash = "sha256:25792eac27877609e7bb06d42ff88278a6624fff2ba9bbb523c09616b117e80f", size = 225688, upload-time = "2026-08-03T21:20:38.959Z" },
    { url = "https://files.pythonhosted.org/packages/eb/d2/3b7176cb570a1d3e27faf67b72f591af508036e0d8b2be2ef9af9e8c84bb/cffi-2.1.1-cp314-cp314t-win32.whl", hash = "sha256:8ef53b2de9bcb9197d31854256575d59dbac0cba72ac627bb291ef5eceb74be4", size = 182868, upload-time = "2026-08-03T21:20:40.388Z" },
    { url = "https://files.pythonhosted.org/packages/56/78/31f00c1bcd97c9bbf55f1bfdf5bc809a5de8887473e90bb9960dca825e80/cffi-2.1.1-cp314-cp314t-win_amd64.whl", hash = "sha256:616f097f2fe415bc92a247f02e11f634e1f9e9a83d327e3c915c15089c87869e", size = 194104, upload-time = "2026-08-03T21:20:41.725Z" },
    { url = "https://files.pythonhosted.org/packages/7b/1b/58496f2ed0a35de575250c02a43ab3cc2c04d494a88fed31c1cabc0fd176/cffi-2.1.1-cp314-cp314t-win_arm64.whl", hash = "sha256:ad2c86c495b899d862ea0f4b42891b8713a3bd45dd4105c7fd51c2a72f39f3a5", size = 186402, upload-time = "2026-08-03T21:20:43.042Z" },
    { url = "https://files.pythonhosted.org/packages/c1/8f/9ebe220eab48a093d1a5a5e339ab0dc7316eef3bb04d63c42f0251b61f50/cffi-2.1.1-cp315-cp315-ios_13_0_arm64_iphoneos.whl", hash = "sha256:dddad92b554513a31f272570678ba307fb9f618f05e3d4a5eacafff9eae03e1d", size = 194043, upload-time = "2026-08-03T21:20:48.179Z" },
    { url = "https://files.pythonhosted.org/packages/ff/69/844bad3ece306c4782c2ecb93597035b6690d48704b803914c199da1e8b3/cffi-2.1.1-cp315-cp315-ios_13_0_arm64_iphonesimulator.whl", hash = "sha256:da0e573f9f97159390c89d9f1a9e41908b66d408cc5b58d08cf3847d844c531b", size = 196737, upload-time = "2026-08-03T21:20:49.457Z" },
    { url = "https://files.pythonhosted.org/packages/1b/8a/af668013284634733f02d683458a0728739c7d6ddb5e14cb0c20832266fe/cffi-2.1.1-cp315-cp315-macosx_10_15_x86_64.whl", hash = "sha256:fb92203a88b3d3053034db775110081c49d28be6551923805e039924093761e4", size = 184933, upload-time = "2026-08-03T21:20:50.639Z" },
    { url = "https://files.pythonhosted.org/packages/0c/75/2f5207ff6d1a613133b23a5203cc0c2a628313b5eb3974d7956ae3c57950/cffi-2.1.1-cp315-cp315-macosx_11_0_arm64.whl", hash = "sha256:2ae64be792b8966f2c69538199728b290e34726562896df1e5dc8ffd8d8188e8", size = 185002, upload-time = "2026-08-03T21:20:52.173Z" },
    { url = "https://files.pythonhosted.org/packages/e2/31/9e1313b0a6e30e91b3b3d3fff51ae99c857c07738e3afcce1f7334e1b7ab/cffi-2.1.1-cp315-cp315-manylinux2014_aarch64.manylinux_2_17_aarch64.whl", hash = "sha256:507a24c282e0f42f8ed737cf048572cbf580468da5555764a8331735e9c736b6", size = 222271, upload-time = "2026-08-03T21:20:53.462Z" },
    { url = "https://files.pythonhosted.org/packages/50/e3/f6234a833e6e08c7007003074723c406559eecf9b48dfc97471e5a8eb7a0/cffi-2.1.1-cp315-cp315-manylinux2014_ppc64le.manylinux_2_17_ppc64le.whl", hash = "sha256:246fa40ce8645a614ff682e0b70f37134e460eaf93a775e0cbe3cca585a67a80", size = 209919, upload-time = "2026-08-03T21:20:54.783Z" },
    { url = "https://files.pythonhosted.org/packages/0d/fc/5f74e293fced6edb51af3a46c4ccf6c23c9943774ecb375ddbd522c76add/cffi-2.1.1-cp315-cp315-manylinux2014_s390x.manylinux_2_17_s390x.whl", hash = "sha256:471cee653ae88de62096552e6d24ccb4a5adb8c8c9f10b5054d0122c15bf2779", size = 208529, upload-time = "2026-08-03T21:20:56.066Z" },
    { url = "https://files.pythonhosted.org/packages/44/16/29e6d01b388bef055ecd6ca8244b3f4d336bd09e92d5d892187b9601084e/cffi-2.1.1-cp315-cp315-manylinux2014_x86_64.manylinux_2_17_x86_64.whl", hash = "sha256:aeae0e330c9f6acd681f647d46cefd30c29f93e3392882e792e82080c9691399", size = 221630, upload-time = "2026-08-03T21:20:57.336Z" },
    { url = "https://files.pythonhosted.org/packages/a4/18/fa7f1f6857d5eb88a4ca99ffcbfb7c387a287ccc154c64a73e86314745d7/cffi-2.1.1-cp315-cp315-musllinux_1_2_aarch64.whl", hash = "sha256:42a494cee34437f05546455144f2b5d9ac09b1face62bcfce597d2e521066688", size = 225134, upload-time = "2026-08-03T21:20:58.675Z" },
    { url = "https://files.pythonhosted.org/packages/e0/9f/e8e3dfa04a1b4c241f8c91faacad872b4d4efd051d49764ad4e2fd4b9fea/cffi-2.1.1-cp315-cp315-musllinux_1_2_x86_64.whl", hash = "sha256:cc572dace3f60ef98d7b12ff411d20f5362feb31a0439eab0085bbfd349982d7", size = 223197, upload-time = "2026-08-03T21:20:59.968Z" },
    { url = "https://files.pythonhosted.org/packages/f8/7e/8debeb04f1ab9fe2a6963964cd6f1aaf7192627b83926586a6a4e089c9fa/cffi-2.1.1-cp315-cp315-win32.whl", hash = "sha256:4f42141fc14250de6dde5ee7ea4432be017252d91f19c5ad043c084cea629cac", size = 177683, upload-time = "2026-08-03T21:21:14.901Z" },
    { url = "https://files.pythonhosted.org/packages/e0/31/5158704cc474ab65c1647932e88be78dc0873f47130e253be38bcaf13d01/cffi-2.1.1-cp315-cp315-win_amd64.whl", hash = "sha256:e6e8cff14d6fb0be70a09c0bdc58096f501952d04624ebf867e0e56da2df8960", size = 187897, upload-time = "2026-08-03T21:21:16.108Z" },
    { url = "https://files.pythonhosted.org/packages/cc/4b/b3a2da8570c704ffc0f9762cdc3ec0f02c8573798e0b5cf7f11c82bbb70f/cffi-2.1.1-cp315-cp315-win_arm64.whl", hash = "sha256:27350daa11d4f10c540e6e89dada4c54feb7256ad03e9a4dc075ebad7ba360d1", size = 182935, upload-time = "2026-08-03T21:21:17.271Z" },
    { url = "https://files.pythonhosted.org/packages/d0/ef/5443574510a1207e6f6bc38ba6e1f1de36cb48fef07b2728bb896a21f430/cffi-2.1.1-cp315-cp315t-macosx_10_15_x86_64.whl", hash = "sha256:c26608d2222fb1e94487e4a387d85f13eb55d5ed725cb25a0c589ac4ee60e7bc", size = 188464, upload-time = "2026-08-03T21:21:01.163Z" },
    { url = "https://files.pythonhosted.org/packages/7e/ae/a56fa8c4686ad50e148fcbc8d3ae0d03915ff5c30d795058988c24118cef/cffi-2.1.1-cp315-cp315t-macosx_11_0_arm64.whl", hash = "sha256:4be96343e422f2dfcd12ab5c9f5aebe03f82f737c6bffeca6830b3875cb44aab", size = 188262, upload-time = "2026-08-03T21:21:02.382Z" },
    { url = "https://files.pythonhosted.org/packages/53/b2/6187f46f2912276a3ae284076109cc5c8680482f11f766ccf26db4a86427/cffi-2.1.1-cp315-cp315t-manylinux2014_aarch64.manylinux_2_17_aarch64.whl", hash = "sha256:937c0052c05a31ca1daf18de3158eed4dbfcb9cc107adbea227728d647be701e", size = 223779, upload-time = "2026-08-03T21:21:03.553Z" },
    { url = "https://files.pythonhosted.org/packages/8a/f6/c3ad28bd19f77047a03084424fbd4cbe997303267c14423737324be0385d/cffi-2.1.1-cp315-cp315t-manylinux2014_ppc64le.manylinux_2_17_ppc64le.whl", hash = "sha256:df423d40ee8654634421812bc3b196da3f9bd7d32929da813f8394c4348a5358", size = 211520, upload-time = "2026-08-03T21:21:04.863Z" },
    { url = "https://files.pythonhosted.org/packages/a0/cd/ccac9013a5bd9fd764de118674ab9c805b5ca10c19270d90ee273f8b2240/cffi-2.1.1-cp315-cp315t-manylinux2014_s390x.manylinux_2_17_s390x.whl", hash = "sha256:a730a083190634c65cca36ba5f489531576ebd79bcd5c8e172130f6453127231", size = 210673, upload-time = "2026-08-03T21:21:06.223Z" },
    { url = "https://files.pythonhosted.org/packages/52/86/2976131c639aead931c5bee5aba67e4b09fbeb8018b6f282f70803f923a7/cffi-2.1.1-cp315-cp315t-manylinux2014_x86_64.manylinux_2_17_x86_64.whl", hash = "sha256:363e05fa78e15116c3c32c210ee36884fd6b9afa6d440e47112c3bd511d64cb6", size = 223835, upload-time = "2026-08-03T21:21:07.539Z" },
    { url = "https://files.pythonhosted.org/packages/ac/0c/33a7aeab2f9c76918c52e084beb39c570db3588133412929e8ec06fab90b/cffi-2.1.1-cp315-cp315t-musllinux_1_2_aarch64.whl", hash = "sha256:770de9db11e84213beec501cfcaa013b019820ca881e03344dea5844f7876d94", size = 226705, upload-time = "2026-08-03T21:21:08.774Z" },
    { url = "https://files.pythonhosted.org/packages/e3/26/2cde30fdde421130bfc18f70395731a6e6b2053c6a1978a5258ff04e72fa/cffi-2.1.1-cp315-cp315t-musllinux_1_2_x86_64.whl", hash = "sha256:7da0c5eff80f0197f3b3d1232ec5a682a9325f4ae9016a78f5f5ca35f9ced1f5", size = 225539, upload-time = "2026-08-03T21:21:09.911Z" },
    { url = "https://files.pythonhosted.org/packages/6d/cd/a361394c94b2129d604bb846f624a8e88255a3ee33129c434a00d715e64f/cffi-2.1.1-cp315-cp315t-win32.whl", hash = "sha256:06c72bb76605a4b0cd0aad6930b69d4baf7dd5d806cfc409b824191099700e66", size = 182707, upload-time = "2026-08-03T21:21:11.226Z" },
    { url = "https://files.pythonhosted.org/packages/9b/b5/ba2b299993c26577d529b6ae29841f9e15b9fcf004d65f423f4fcf94ade9/cffi-2.1.1-cp315-cp315t-win_amd64.whl", hash = "sha256:d9c275eaacd24aa73f94ffd6de08fc3f932424d8b6c376f4bed7cde376fe7bc3", size = 193772, upload-time = "2026-08-03T21:21:12.39Z" },
    { url = "https://files.pythonhosted.org/packages/aa/29/35e016098c814cd93de9cd320c66b5bfba14dc6ecedd3cb518fa7c408c69/cffi-2.1.1-cp315-cp315t-win_arm64.whl", hash = "sha256:d18e5ac0f2f03f4f518d3e23db0f0cad7faa1da8620e9c09461d443bbf6e6692", size = 186360, upload-time = "2026-08-03T21:21:13.636Z" },
]

[[package]]
name = "colorama"
version = "0.4.6"
source = { registry = "https://pypi.org/simple" }
sdist = { url = "https://files.pythonhosted.org/packages/d8/53/6f443c9a4a8358a93a6792e2acffb9d9d5cb0a5cfd8802644b7b1c9a02e4/colorama-0.4.6.tar.gz", hash = "sha256:08695f5cb7ed6e0531a20572697297273c47b8cae5a63ffc6d6ed5c201be6e44", size = 27697, upload-time = "2022-10-25T02:36:22.414Z" }
wheels = [
    { url = "https://files.pythonhosted.org/packages/d1/d6/3965ed04c63042e047cb6a3e6ed1a63a35087b6a609aa3a15ed8ac56c221/colorama-0.4.6-py2.py3-none-any.whl", hash = "sha256:4f1d9991f5acc0ca119f9d443620b77f9d6b33703e51011c16baf57afb285fc6", size = 25335, upload-time = "2022-10-25T02:36:20.889Z" },
]

[[package]]
name = "comm"
version = "0.2.3"
source = { registry = "https://pypi.org/simple" }
sdist = { url = "https://files.pythonhosted.org/packages/4c/13/7d740c5849255756bc17888787313b61fd38a0a8304fc4f073dfc46122aa/comm-0.2.3.tar.gz", hash = "sha256:2dc8048c10962d55d7ad693be1e7045d891b7ce8d999c97963a5e3e99c055971", size = 6319, upload-time = "2025-07-25T14:02:04.452Z" }
wheels = [
    { url = "https://files.pythonhosted.org/packages/60/97/891a0971e1e4a8c5d2b20bbe0e524dc04548d2307fee33cdeba148fd4fc7/comm-0.2.3-py3-none-any.whl", hash = "sha256:c615d91d75f7f04f095b30d1c1711babd43bdc6419c1be9886a85f2f4e489417", size = 7294, upload-time = "2025-07-25T14:02:02.896Z" },
]

[[package]]
name = "contourpy"
version = "1.3.3"
source = { registry = "https://pypi.org/simple" }
dependencies = [
    { name = "numpy", version = "2.4.6", source = { registry = "https://pypi.org/simple" }, marker = "python_full_version < '3.12'" },
    { name = "numpy", version = "2.5.2", source = { registry = "https://pypi.org/simple" }, marker = "python_full_version >= '3.12'" },
]
sdist = { url = "https://files.pythonhosted.org/packages/58/01/1253e6698a07380cd31a736d248a3f2a50a7c88779a1813da27503cadc2a/contourpy-1.3.3.tar.gz", hash = "sha256:083e12155b210502d0bca491432bb04d56dc3432f95a979b429f2848c3dbe880", size = 13466174, upload-time = "2025-07-26T12:03:12.549Z" }
wheels = [
    { url = "https://files.pythonhosted.org/packages/91/2e/c4390a31919d8a78b90e8ecf87cd4b4c4f05a5b48d05ec17db8e5404c6f4/contourpy-1.3.3-cp311-cp311-macosx_10_9_x86_64.whl", hash = "sha256:709a48ef9a690e1343202916450bc48b9e51c049b089c7f79a267b46cffcdaa1", size = 288773, upload-time = "2025-07-26T12:01:02.277Z" },
    { url = "https://files.pythonhosted.org/packages/0d/44/c4b0b6095fef4dc9c420e041799591e3b63e9619e3044f7f4f6c21c0ab24/contourpy-1.3.3-cp311-cp311-macosx_11_0_arm64.whl", hash = "sha256:23416f38bfd74d5d28ab8429cc4d63fa67d5068bd711a85edb1c3fb0c3e2f381", size = 270149, upload-time = "2025-07-26T12:01:04.072Z" },
    { url = "https://files.pythonhosted.org/packages/30/2e/dd4ced42fefac8470661d7cb7e264808425e6c5d56d175291e93890cce09/contourpy-1.3.3-cp311-cp311-manylinux_2_26_aarch64.manylinux_2_28_aarch64.whl", hash = "sha256:929ddf8c4c7f348e4c0a5a3a714b5c8542ffaa8c22954862a46ca1813b667ee7", size = 329222, upload-time = "2025-07-26T12:01:05.688Z" },
    { url = "https://files.pythonhosted.org/packages/f2/74/cc6ec2548e3d276c71389ea4802a774b7aa3558223b7bade3f25787fafc2/contourpy-1.3.3-cp311-cp311-manylinux_2_26_ppc64le.manylinux_2_28_ppc64le.whl", hash = "sha256:9e999574eddae35f1312c2b4b717b7885d4edd6cb46700e04f7f02db454e67c1", size = 377234, upload-time = "2025-07-26T12:01:07.054Z" },
    { url = "https://files.pythonhosted.org/packages/03/b3/64ef723029f917410f75c09da54254c5f9ea90ef89b143ccadb09df14c15/contourpy-1.3.3-cp311-cp311-manylinux_2_26_s390x.manylinux_2_28_s390x.whl", hash = "sha256:0bf67e0e3f482cb69779dd3061b534eb35ac9b17f163d851e2a547d56dba0a3a", size = 380555, upload-time = "2025-07-26T12:01:08.801Z" },
    { url = "https://files.pythonhosted.org/packages/5f/4b/6157f24ca425b89fe2eb7e7be642375711ab671135be21e6faa100f7448c/contourpy-1.3.3-cp311-cp311-manylinux_2_27_x86_64.manylinux_2_28_x86_64.whl", hash = "sha256:51e79c1f7470158e838808d4a996fa9bac72c498e93d8ebe5119bc1e6becb0db", size = 355238, upload-time = "2025-07-26T12:01:10.319Z" },
    { url = "https://files.pythonhosted.org/packages/98/56/f914f0dd678480708a04cfd2206e7c382533249bc5001eb9f58aa693e200/contourpy-1.3.3-cp311-cp311-musllinux_1_2_aarch64.whl", hash = "sha256:598c3aaece21c503615fd59c92a3598b428b2f01bfb4b8ca9c4edeecc2438620", size = 1326218, upload-time = "2025-07-26T12:01:12.659Z" },
    { url = "https://files.pythonhosted.org/packages/fb/d7/4a972334a0c971acd5172389671113ae82aa7527073980c38d5868ff1161/contourpy-1.3.3-cp311-cp311-musllinux_1_2_x86_64.whl", hash = "sha256:322ab1c99b008dad206d406bb61d014cf0174df491ae9d9d0fac6a6fda4f977f", size = 1392867, upload-time = "2025-07-26T12:01:15.533Z" },
    { url = "https://files.pythonhosted.org/packages/75/3e/f2cc6cd56dc8cff46b1a56232eabc6feea52720083ea71ab15523daab796/contourpy-1.3.3-cp311-cp311-win32.whl", hash = "sha256:fd907ae12cd483cd83e414b12941c632a969171bf90fc937d0c9f268a31cafff", size = 183677, upload-time = "2025-07-26T12:01:17.088Z" },
    { url = "https://files.pythonhosted.org/packages/98/4b/9bd370b004b5c9d8045c6c33cf65bae018b27aca550a3f657cdc99acdbd8/contourpy-1.3.3-cp311-cp311-win_amd64.whl", hash = "sha256:3519428f6be58431c56581f1694ba8e50626f2dd550af225f82fb5f5814d2a42", size = 225234, upload-time = "2025-07-26T12:01:18.256Z" },
    { url = "https://files.pythonhosted.org/packages/d9/b6/71771e02c2e004450c12b1120a5f488cad2e4d5b590b1af8bad060360fe4/contourpy-1.3.3-cp311-cp311-win_arm64.whl", hash = "sha256:15ff10bfada4bf92ec8b31c62bf7c1834c244019b4a33095a68000d7075df470", size = 193123, upload-time = "2025-07-26T12:01:19.848Z" },
    { url = "https://files.pythonhosted.org/packages/be/45/adfee365d9ea3d853550b2e735f9d66366701c65db7855cd07621732ccfc/contourpy-1.3.3-cp312-cp312-macosx_10_13_x86_64.whl", hash = "sha256:b08a32ea2f8e42cf1d4be3169a98dd4be32bafe4f22b6c4cb4ba810fa9e5d2cb", size = 293419, upload-time = "2025-07-26T12:01:21.16Z" },
    { url = "https://files.pythonhosted.org/packages/53/3e/405b59cfa13021a56bba395a6b3aca8cec012b45bf177b0eaf7a202cde2c/contourpy-1.3.3-cp312-cp312-macosx_11_0_arm64.whl", hash = "sha256:556dba8fb6f5d8742f2923fe9457dbdd51e1049c4a43fd3986a0b14a1d815fc6", size = 273979, upload-time = "2025-07-26T12:01:22.448Z" },
    { url = "https://files.pythonhosted.org/packages/d4/1c/a12359b9b2ca3a845e8f7f9ac08bdf776114eb931392fcad91743e2ea17b/contourpy-1.3.3-cp312-cp312-manylinux_2_26_aarch64.manylinux_2_28_aarch64.whl", hash = "sha256:92d9abc807cf7d0e047b95ca5d957cf4792fcd04e920ca70d48add15c1a90ea7", size = 332653, upload-time = "2025-07-26T12:01:24.155Z" },
    { url = "https://files.pythonhosted.org/packages/63/12/897aeebfb475b7748ea67b61e045accdfcf0d971f8a588b67108ed7f5512/contourpy-1.3.3-cp312-cp312-manylinux_2_26_ppc64le.manylinux_2_28_ppc64le.whl", hash = "sha256:b2e8faa0ed68cb29af51edd8e24798bb661eac3bd9f65420c1887b6ca89987c8", size = 379536, upload-time = "2025-07-26T12:01:25.91Z" },
    { url = "https://files.pythonhosted.org/packages/43/8a/a8c584b82deb248930ce069e71576fc09bd7174bbd35183b7943fb1064fd/contourpy-1.3.3-cp312-cp312-manylinux_2_26_s390x.manylinux_2_28_s390x.whl", hash = "sha256:626d60935cf668e70a5ce6ff184fd713e9683fb458898e4249b63be9e28286ea", size = 384397, upload-time = "2025-07-26T12:01:27.152Z" },
    { url = "https://files.pythonhosted.org/packages/cc/8f/ec6289987824b29529d0dfda0d74a07cec60e54b9c92f3c9da4c0ac732de/contourpy-1.3.3-cp312-cp312-manylinux_2_27_x86_64.manylinux_2_28_x86_64.whl", hash = "sha256:4d00e655fcef08aba35ec9610536bfe90267d7ab5ba944f7032549c55a146da1", size = 362601, upload-time = "2025-07-26T12:01:28.808Z" },
    { url = "https://files.pythonhosted.org/packages/05/0a/a3fe3be3ee2dceb3e615ebb4df97ae6f3828aa915d3e10549ce016302bd1/contourpy-1.3.3-cp312-cp312-musllinux_1_2_aarch64.whl", hash = "sha256:451e71b5a7d597379ef572de31eeb909a87246974d960049a9848c3bc6c41bf7", size = 1331288, upload-time = "2025-07-26T12:01:31.198Z" },
    { url = "https://files.pythonhosted.org/packages/33/1d/acad9bd4e97f13f3e2b18a3977fe1b4a37ecf3d38d815333980c6c72e963/contourpy-1.3.3-cp312-cp312-musllinux_1_2_x86_64.whl", hash = "sha256:459c1f020cd59fcfe6650180678a9993932d80d44ccde1fa1868977438f0b411", size = 1403386, upload-time = "2025-07-26T12:01:33.947Z" },
    { url = "https://files.pythonhosted.org/packages/cf/8f/5847f44a7fddf859704217a99a23a4f6417b10e5ab1256a179264561540e/contourpy-1.3.3-cp312-cp312-win32.whl", hash = "sha256:023b44101dfe49d7d53932be418477dba359649246075c996866106da069af69", size = 185018, upload-time = "2025-07-26T12:01:35.64Z" },
    { url = "https://files.pythonhosted.org/packages/19/e8/6026ed58a64563186a9ee3f29f41261fd1828f527dd93d33b60feca63352/contourpy-1.3.3-cp312-cp312-win_amd64.whl", hash = "sha256:8153b8bfc11e1e4d75bcb0bff1db232f9e10b274e0929de9d608027e0d34ff8b", size = 226567, upload-time = "2025-07-26T12:01:36.804Z" },
    { url = "https://files.pythonhosted.org/packages/d1/e2/f05240d2c39a1ed228d8328a78b6f44cd695f7ef47beb3e684cf93604f86/contourpy-1.3.3-cp312-cp312-win_arm64.whl", hash = "sha256:07ce5ed73ecdc4a03ffe3e1b3e3c1166db35ae7584be76f65dbbe28a7791b0cc", size = 193655, upload-time = "2025-07-26T12:01:37.999Z" },
    { url = "https://files.pythonhosted.org/packages/68/35/0167aad910bbdb9599272bd96d01a9ec6852f36b9455cf2ca67bd4cc2d23/contourpy-1.3.3-cp313-cp313-macosx_10_13_x86_64.whl", hash = "sha256:177fb367556747a686509d6fef71d221a4b198a3905fe824430e5ea0fda54eb5", size = 293257, upload-time = "2025-07-26T12:01:39.367Z" },
    { url = "https://files.pythonhosted.org/packages/96/e4/7adcd9c8362745b2210728f209bfbcf7d91ba868a2c5f40d8b58f54c509b/contourpy-1.3.3-cp313-cp313-macosx_11_0_arm64.whl", hash = "sha256:d002b6f00d73d69333dac9d0b8d5e84d9724ff9ef044fd63c5986e62b7c9e1b1", size = 274034, upload-time = "2025-07-26T12:01:40.645Z" },
    { url = "https://files.pythonhosted.org/packages/73/23/90e31ceeed1de63058a02cb04b12f2de4b40e3bef5e082a7c18d9c8ae281/contourpy-1.3.3-cp313-cp313-manylinux_2_26_aarch64.manylinux_2_28_aarch64.whl", hash = "sha256:348ac1f5d4f1d66d3322420f01d42e43122f43616e0f194fc1c9f5d830c5b286", size = 334672, upload-time = "2025-07-26T12:01:41.942Z" },
    { url = "https://files.pythonhosted.org/packages/ed/93/b43d8acbe67392e659e1d984700e79eb67e2acb2bd7f62012b583a7f1b55/contourpy-1.3.3-cp313-cp313-manylinux_2_26_ppc64le.manylinux_2_28_ppc64le.whl", hash = "sha256:655456777ff65c2c548b7c454af9c6f33f16c8884f11083244b5819cc214f1b5", size = 381234, upload-time = "2025-07-26T12:01:43.499Z" },
    { url = "https://files.pythonhosted.org/packages/46/3b/bec82a3ea06f66711520f75a40c8fc0b113b2a75edb36aa633eb11c4f50f/contourpy-1.3.3-cp313-cp313-manylinux_2_26_s390x.manylinux_2_28_s390x.whl", hash = "sha256:644a6853d15b2512d67881586bd03f462c7ab755db95f16f14d7e238f2852c67", size = 385169, upload-time = "2025-07-26T12:01:45.219Z" },
    { url = "https://files.pythonhosted.org/packages/4b/32/e0f13a1c5b0f8572d0ec6ae2f6c677b7991fafd95da523159c19eff0696a/contourpy-1.3.3-cp313-cp313-manylinux_2_27_x86_64.manylinux_2_28_x86_64.whl", hash = "sha256:4debd64f124ca62069f313a9cb86656ff087786016d76927ae2cf37846b006c9", size = 362859, upload-time = "2025-07-26T12:01:46.519Z" },
    { url = "https://files.pythonhosted.org/packages/33/71/e2a7945b7de4e58af42d708a219f3b2f4cff7386e6b6ab0a0fa0033c49a9/contourpy-1.3.3-cp313-cp313-musllinux_1_2_aarch64.whl", hash = "sha256:a15459b0f4615b00bbd1e91f1b9e19b7e63aea7483d03d804186f278c0af2659", size = 1332062, upload-time = "2025-07-26T12:01:48.964Z" },
    { url = "https://files.pythonhosted.org/packages/12/fc/4e87ac754220ccc0e807284f88e943d6d43b43843614f0a8afa469801db0/contourpy-1.3.3-cp313-cp313-musllinux_1_2_x86_64.whl", hash = "sha256:ca0fdcd73925568ca027e0b17ab07aad764be4706d0a925b89227e447d9737b7", size = 1403932, upload-time = "2025-07-26T12:01:51.979Z" },
    { url = "https://files.pythonhosted.org/packages/a6/2e/adc197a37443f934594112222ac1aa7dc9a98faf9c3842884df9a9d8751d/contourpy-1.3.3-cp313-cp313-win32.whl", hash = "sha256:b20c7c9a3bf701366556e1b1984ed2d0cedf999903c51311417cf5f591d8c78d", size = 185024, upload-time = "2025-07-26T12:01:53.245Z" },
    { url = "https://files.pythonhosted.org/packages/18/0b/0098c214843213759692cc638fce7de5c289200a830e5035d1791d7a2338/contourpy-1.3.3-cp313-cp313-win_amd64.whl", hash = "sha256:1cadd8b8969f060ba45ed7c1b714fe69185812ab43bd6b86a9123fe8f99c3263", size = 226578, upload-time = "2025-07-26T12:01:54.422Z" },
    { url = "https://files.pythonhosted.org/packages/8a/9a/2f6024a0c5995243cd63afdeb3651c984f0d2bc727fd98066d40e141ad73/contourpy-1.3.3-cp313-cp313-win_arm64.whl", hash = "sha256:fd914713266421b7536de2bfa8181aa8c699432b6763a0ea64195ebe28bff6a9", size = 193524, upload-time = "2025-07-26T12:01:55.73Z" },
    { url = "https://files.pythonhosted.org/packages/c0/b3/f8a1a86bd3298513f500e5b1f5fd92b69896449f6cab6a146a5d52715479/contourpy-1.3.3-cp313-cp313t-macosx_10_13_x86_64.whl", hash = "sha256:88df9880d507169449d434c293467418b9f6cbe82edd19284aa0409e7fdb933d", size = 306730, upload-time = "2025-07-26T12:01:57.051Z" },
    { url = "https://files.pythonhosted.org/packages/3f/11/4780db94ae62fc0c2053909b65dc3246bd7cecfc4f8a20d957ad43aa4ad8/contourpy-1.3.3-cp313-cp313t-macosx_11_0_arm64.whl", hash = "sha256:d06bb1f751ba5d417047db62bca3c8fde202b8c11fb50742ab3ab962c81e8216", size = 287897, upload-time = "2025-07-26T12:01:58.663Z" },
    { url = "https://files.pythonhosted.org/packages/ae/15/e59f5f3ffdd6f3d4daa3e47114c53daabcb18574a26c21f03dc9e4e42ff0/contourpy-1.3.3-cp313-cp313t-manylinux_2_26_aarch64.manylinux_2_28_aarch64.whl", hash = "sha256:e4e6b05a45525357e382909a4c1600444e2a45b4795163d3b22669285591c1ae", size = 326751, upload-time = "2025-07-26T12:02:00.343Z" },
    { url = "https://files.pythonhosted.org/packages/0f/81/03b45cfad088e4770b1dcf72ea78d3802d04200009fb364d18a493857210/contourpy-1.3.3-cp313-cp313t-manylinux_2_26_ppc64le.manylinux_2_28_ppc64le.whl", hash = "sha256:ab3074b48c4e2cf1a960e6bbeb7f04566bf36b1861d5c9d4d8ac04b82e38ba20", size = 375486, upload-time = "2025-07-26T12:02:02.128Z" },
    { url = "https://files.pythonhosted.org/packages/0c/ba/49923366492ffbdd4486e970d421b289a670ae8cf539c1ea9a09822b371a/contourpy-1.3.3-cp313-cp313t-manylinux_2_26_s390x.manylinux_2_28_s390x.whl", hash = "sha256:6c3d53c796f8647d6deb1abe867daeb66dcc8a97e8455efa729516b997b8ed99", size = 388106, upload-time = "2025-07-26T12:02:03.615Z" },
    { url = "https://files.pythonhosted.org/packages/9f/52/5b00ea89525f8f143651f9f03a0df371d3cbd2fccd21ca9b768c7a6500c2/contourpy-1.3.3-cp313-cp313t-manylinux_2_27_x86_64.manylinux_2_28_x86_64.whl", hash = "sha256:50ed930df7289ff2a8d7afeb9603f8289e5704755c7e5c3bbd929c90c817164b", size = 352548, upload-time = "2025-07-26T12:02:05.165Z" },
    { url = "https://files.pythonhosted.org/packages/32/1d/a209ec1a3a3452d490f6b14dd92e72280c99ae3d1e73da74f8277d4ee08f/contourpy-1.3.3-cp313-cp313t-musllinux_1_2_aarch64.whl", hash = "sha256:4feffb6537d64b84877da813a5c30f1422ea5739566abf0bd18065ac040e120a", size = 1322297, upload-time = "2025-07-26T12:02:07.379Z" },
    { url = "https://files.pythonhosted.org/packages/bc/9e/46f0e8ebdd884ca0e8877e46a3f4e633f6c9c8c4f3f6e72be3fe075994aa/contourpy-1.3.3-cp313-cp313t-musllinux_1_2_x86_64.whl", hash = "sha256:2b7e9480ffe2b0cd2e787e4df64270e3a0440d9db8dc823312e2c940c167df7e", size = 1391023, upload-time = "2025-07-26T12:02:10.171Z" },
    { url = "https://files.pythonhosted.org/packages/b9/70/f308384a3ae9cd2209e0849f33c913f658d3326900d0ff5d378d6a1422d2/contourpy-1.3.3-cp313-cp313t-win32.whl", hash = "sha256:283edd842a01e3dcd435b1c5116798d661378d83d36d337b8dde1d16a5fc9ba3", size = 196157, upload-time = "2025-07-26T12:02:11.488Z" },
    { url = "https://files.pythonhosted.org/packages/b2/dd/880f890a6663b84d9e34a6f88cded89d78f0091e0045a284427cb6b18521/contourpy-1.3.3-cp313-cp313t-win_amd64.whl", hash = "sha256:87acf5963fc2b34825e5b6b048f40e3635dd547f590b04d2ab317c2619ef7ae8", size = 240570, upload-time = "2025-07-26T12:02:12.754Z" },
    { url = "https://files.pythonhosted.org/packages/80/99/2adc7d8ffead633234817ef8e9a87115c8a11927a94478f6bb3d3f4d4f7d/contourpy-1.3.3-cp313-cp313t-win_arm64.whl", hash = "sha256:3c30273eb2a55024ff31ba7d052dde990d7d8e5450f4bbb6e913558b3d6c2301", size = 199713, upload-time = "2025-07-26T12:02:14.4Z" },
    { url = "https://files.pythonhosted.org/packages/72/8b/4546f3ab60f78c514ffb7d01a0bd743f90de36f0019d1be84d0a708a580a/contourpy-1.3.3-cp314-cp314-macosx_10_13_x86_64.whl", hash = "sha256:fde6c716d51c04b1c25d0b90364d0be954624a0ee9d60e23e850e8d48353d07a", size = 292189, upload-time = "2025-07-26T12:02:16.095Z" },
    { url = "https://files.pythonhosted.org/packages/fd/e1/3542a9cb596cadd76fcef413f19c79216e002623158befe6daa03dbfa88c/contourpy-1.3.3-cp314-cp314-macosx_11_0_arm64.whl", hash = "sha256:cbedb772ed74ff5be440fa8eee9bd49f64f6e3fc09436d9c7d8f1c287b121d77", size = 273251, upload-time = "2025-07-26T12:02:17.524Z" },
    { url = "https://files.pythonhosted.org/packages/b1/71/f93e1e9471d189f79d0ce2497007731c1e6bf9ef6d1d61b911430c3db4e5/contourpy-1.3.3-cp314-cp314-manylinux_2_26_aarch64.manylinux_2_28_aarch64.whl", hash = "sha256:22e9b1bd7a9b1d652cd77388465dc358dafcd2e217d35552424aa4f996f524f5", size = 335810, upload-time = "2025-07-26T12:02:18.9Z" },
    { url = "https://files.pythonhosted.org/packages/91/f9/e35f4c1c93f9275d4e38681a80506b5510e9327350c51f8d4a5a724d178c/contourpy-1.3.3-cp314-cp314-manylinux_2_26_ppc64le.manylinux_2_28_ppc64le.whl", hash = "sha256:a22738912262aa3e254e4f3cb079a95a67132fc5a063890e224393596902f5a4", size = 382871, upload-time = "2025-07-26T12:02:20.418Z" },
    { url = "https://files.pythonhosted.org/packages/b5/71/47b512f936f66a0a900d81c396a7e60d73419868fba959c61efed7a8ab46/contourpy-1.3.3-cp314-cp314-manylinux_2_26_s390x.manylinux_2_28_s390x.whl", hash = "sha256:afe5a512f31ee6bd7d0dda52ec9864c984ca3d66664444f2d72e0dc4eb832e36", size = 386264, upload-time = "2025-07-26T12:02:21.916Z" },
    { url = "https://files.pythonhosted.org/packages/04/5f/9ff93450ba96b09c7c2b3f81c94de31c89f92292f1380261bd7195bea4ea/contourpy-1.3.3-cp314-cp314-manylinux_2_27_x86_64.manylinux_2_28_x86_64.whl", hash = "sha256:f64836de09927cba6f79dcd00fdd7d5329f3fccc633468507079c829ca4db4e3", size = 363819, upload-time = "2025-07-26T12:02:23.759Z" },
    { url = "https://files.pythonhosted.org/packages/3e/a6/0b185d4cc480ee494945cde102cb0149ae830b5fa17bf855b95f2e70ad13/contourpy-1.3.3-cp314-cp314-musllinux_1_2_aarch64.whl", hash = "sha256:1fd43c3be4c8e5fd6e4f2baeae35ae18176cf2e5cced681cca908addf1cdd53b", size = 1333650, upload-time = "2025-07-26T12:02:26.181Z" },
    { url = "https://files.pythonhosted.org/packages/43/d7/afdc95580ca56f30fbcd3060250f66cedbde69b4547028863abd8aa3b47e/contourpy-1.3.3-cp314-cp314-musllinux_1_2_x86_64.whl", hash = "sha256:6afc576f7b33cf00996e5c1102dc2a8f7cc89e39c0b55df93a0b78c1bd992b36", size = 1404833, upload-time = "2025-07-26T12:02:28.782Z" },
    { url = "https://files.pythonhosted.org/packages/e2/e2/366af18a6d386f41132a48f033cbd2102e9b0cf6345d35ff0826cd984566/contourpy-1.3.3-cp314-cp314-win32.whl", hash = "sha256:66c8a43a4f7b8df8b71ee1840e4211a3c8d93b214b213f590e18a1beca458f7d", size = 189692, upload-time = "2025-07-26T12:02:30.128Z" },
    { url = "https://files.pythonhosted.org/packages/7d/c2/57f54b03d0f22d4044b8afb9ca0e184f8b1afd57b4f735c2fa70883dc601/contourpy-1.3.3-cp314-cp314-win_amd64.whl", hash = "sha256:cf9022ef053f2694e31d630feaacb21ea24224be1c3ad0520b13d844274614fd", size = 232424, upload-time = "2025-07-26T12:02:31.395Z" },
    { url = "https://files.pythonhosted.org/packages/18/79/a9416650df9b525737ab521aa181ccc42d56016d2123ddcb7b58e926a42c/contourpy-1.3.3-cp314-cp314-win_arm64.whl", hash = "sha256:95b181891b4c71de4bb404c6621e7e2390745f887f2a026b2d99e92c17892339", size = 198300, upload-time = "2025-07-26T12:02:32.956Z" },
    { url = "https://files.pythonhosted.org/packages/1f/42/38c159a7d0f2b7b9c04c64ab317042bb6952b713ba875c1681529a2932fe/contourpy-1.3.3-cp314-cp314t-macosx_10_13_x86_64.whl", hash = "sha256:33c82d0138c0a062380332c861387650c82e4cf1747aaa6938b9b6516762e772", size = 306769, upload-time = "2025-07-26T12:02:34.2Z" },
    { url = "https://files.pythonhosted.org/packages/c3/6c/26a8205f24bca10974e77460de68d3d7c63e282e23782f1239f226fcae6f/contourpy-1.3.3-cp314-cp314t-macosx_11_0_arm64.whl", hash = "sha256:ea37e7b45949df430fe649e5de8351c423430046a2af20b1c1961cae3afcda77", size = 287892, upload-time = "2025-07-26T12:02:35.807Z" },
    { url = "https://files.pythonhosted.org/packages/66/06/8a475c8ab718ebfd7925661747dbb3c3ee9c82ac834ccb3570be49d129f4/contourpy-1.3.3-cp314-cp314t-manylinux_2_26_aarch64.manylinux_2_28_aarch64.whl", hash = "sha256:d304906ecc71672e9c89e87c4675dc5c2645e1f4269a5063b99b0bb29f232d13", size = 326748, upload-time = "2025-07-26T12:02:37.193Z" },
    { url = "https://files.pythonhosted.org/packages/b4/a3/c5ca9f010a44c223f098fccd8b158bb1cb287378a31ac141f04730dc49be/contourpy-1.3.3-cp314-cp314t-manylinux_2_26_ppc64le.manylinux_2_28_ppc64le.whl", hash = "sha256:ca658cd1a680a5c9ea96dc61cdbae1e85c8f25849843aa799dfd3cb370ad4fbe", size = 375554, upload-time = "2025-07-26T12:02:38.894Z" },
    { url = "https://files.pythonhosted.org/packages/80/5b/68bd33ae63fac658a4145088c1e894405e07584a316738710b636c6d0333/contourpy-1.3.3-cp314-cp314t-manylinux_2_26_s390x.manylinux_2_28_s390x.whl", hash = "sha256:ab2fd90904c503739a75b7c8c5c01160130ba67944a7b77bbf36ef8054576e7f", size = 388118, upload-time = "2025-07-26T12:02:40.642Z" },
    { url = "https://files.pythonhosted.org/packages/40/52/4c285a6435940ae25d7410a6c36bda5145839bc3f0beb20c707cda18b9d2/contourpy-1.3.3-cp314-cp314t-manylinux_2_27_x86_64.manylinux_2_28_x86_64.whl", hash = "sha256:b7301b89040075c30e5768810bc96a8e8d78085b47d8be6e4c3f5a0b4ed478a0", size = 352555, upload-time = "2025-07-26T12:02:42.25Z" },
    { url = "https://files.pythonhosted.org/packages/24/ee/3e81e1dd174f5c7fefe50e85d0892de05ca4e26ef1c9a59c2a57e43b865a/contourpy-1.3.3-cp314-cp314t-musllinux_1_2_aarch64.whl", hash = "sha256:2a2a8b627d5cc6b7c41a4beff6c5ad5eb848c88255fda4a8745f7e901b32d8e4", size = 1322295, upload-time = "2025-07-26T12:02:44.668Z" },
    { url = "https://files.pythonhosted.org/packages/3c/b2/6d913d4d04e14379de429057cd169e5e00f6c2af3bb13e1710bcbdb5da12/contourpy-1.3.3-cp314-cp314t-musllinux_1_2_x86_64.whl", hash = "sha256:fd6ec6be509c787f1caf6b247f0b1ca598bef13f4ddeaa126b7658215529ba0f", size = 1391027, upload-time = "2025-07-26T12:02:47.09Z" },
    { url = "https://files.pythonhosted.org/packages/93/8a/68a4ec5c55a2971213d29a9374913f7e9f18581945a7a31d1a39b5d2dfe5/contourpy-1.3.3-cp314-cp314t-win32.whl", hash = "sha256:e74a9a0f5e3fff48fb5a7f2fd2b9b70a3fe014a67522f79b7cca4c0c7e43c9ae", size = 202428, upload-time = "2025-07-26T12:02:48.691Z" },
    { url = "https://files.pythonhosted.org/packages/fa/96/fd9f641ffedc4fa3ace923af73b9d07e869496c9cc7a459103e6e978992f/contourpy-1.3.3-cp314-cp314t-win_amd64.whl", hash = "sha256:13b68d6a62db8eafaebb8039218921399baf6e47bf85006fd8529f2a08ef33fc", size = 250331, upload-time = "2025-07-26T12:02:50.137Z" },
    { url = "https://files.pythonhosted.org/packages/ae/8c/469afb6465b853afff216f9528ffda78a915ff880ed58813ba4faf4ba0b6/contourpy-1.3.3-cp314-cp314t-win_arm64.whl", hash = "sha256:b7448cb5a725bb1e35ce88771b86fba35ef418952474492cf7c764059933ff8b", size = 203831, upload-time = "2025-07-26T12:02:51.449Z" },
    { url = "https://files.pythonhosted.org/packages/a5/29/8dcfe16f0107943fa92388c23f6e05cff0ba58058c4c95b00280d4c75a14/contourpy-1.3.3-pp311-pypy311_pp73-macosx_10_15_x86_64.whl", hash = "sha256:cd5dfcaeb10f7b7f9dc8941717c6c2ade08f587be2226222c12b25f0483ed497", size = 278809, upload-time = "2025-07-26T12:02:52.74Z" },
    { url = "https://files.pythonhosted.org/packages/85/a9/8b37ef4f7dafeb335daee3c8254645ef5725be4d9c6aa70b50ec46ef2f7e/contourpy-1.3.3-pp311-pypy311_pp73-macosx_11_0_arm64.whl", hash = "sha256:0c1fc238306b35f246d61a1d416a627348b5cf0648648a031e14bb8705fcdfe8", size = 261593, upload-time = "2025-07-26T12:02:54.037Z" },
    { url = "https://files.pythonhosted.org/packages/0a/59/ebfb8c677c75605cc27f7122c90313fd2f375ff3c8d19a1694bda74aaa63/contourpy-1.3.3-pp311-pypy311_pp73-manylinux_2_26_aarch64.manylinux_2_28_aarch64.whl", hash = "sha256:70f9aad7de812d6541d29d2bbf8feb22ff7e1c299523db288004e3157ff4674e", size = 302202, upload-time = "2025-07-26T12:02:55.947Z" },
    { url = "https://files.pythonhosted.org/packages/3c/37/21972a15834d90bfbfb009b9d004779bd5a07a0ec0234e5ba8f64d5736f4/contourpy-1.3.3-pp311-pypy311_pp73-manylinux_2_27_x86_64.manylinux_2_28_x86_64.whl", hash = "sha256:5ed3657edf08512fc3fe81b510e35c2012fbd3081d2e26160f27ca28affec989", size = 329207, upload-time = "2025-07-26T12:02:57.468Z" },
    { url = "https://files.pythonhosted.org/packages/0c/58/bd257695f39d05594ca4ad60df5bcb7e32247f9951fd09a9b8edb82d1daa/contourpy-1.3.3-pp311-pypy311_pp73-win_amd64.whl", hash = "sha256:3d1a3799d62d45c18bafd41c5fa05120b96a28079f2393af559b843d1a966a77", size = 225315, upload-time = "2025-07-26T12:02:58.801Z" },
]

[[package]]
name = "coverage"
version = "7.16.0"
source = { registry = "https://pypi.org/simple" }
sdist = { url = "https://files.pythonhosted.org/packages/d1/f5/deb1a27aa20746c0278ac998c4179e272004699b2d33959ce020c5ac1615/coverage-7.16.0.tar.gz", hash = "sha256:077f0964087883176ff6ab9b074694cae29f8c708273b13ca62c183c6ed716cd", size = 945620, upload-time = "2026-08-28T21:54:37.74Z" }
wheels = [
    { url = "https://files.pythonhosted.org/packages/53/d2/c76bf165ff01664ca8b1ca7f2b2b5f311353d3959dbac1187dd21c6cc7f8/coverage-7.16.0-cp311-cp311-macosx_10_9_x86_64.whl", hash = "sha256:22d8802827404be32f5a4d6ddc037f6fa0074b7d06702c0224cb598def8b665d", size = 223019, upload-time = "2026-08-28T21:51:02.021Z" },
    { url = "https://files.pythonhosted.org/packages/16/7d/a47cebf71cb789b6e25de07035d350bff110d02f9c28bf32f92b4c818874/coverage-7.16.0-cp311-cp311-macosx_11_0_arm64.whl", hash = "sha256:a739bf08cdca0fad51b73322e4fade0102dd87794e278450b5ee87ef827954db", size = 223524, upload-time = "2026-08-28T21:51:03.632Z" },
    { url = "https://files.pythonhosted.org/packages/51/b3/42e46d7e247ba33758156a0cc88dc64715f7e7b04640fbe430c4da437ab1/coverage-7.16.0-cp311-cp311-manylinux1_i686.manylinux_2_28_i686.manylinux_2_5_i686.whl", hash = "sha256:f99d12f8234c00b88b8077fedf288b25c77f746de312053b7db90fa756ecbdb3", size = 253934, upload-time = "2026-08-28T21:51:05.365Z" },
    { url = "https://files.pythonhosted.org/packages/9a/27/ade10badacc00076854f0c5086fcf8975bb1a379d5288b587509e6ee9763/coverage-7.16.0-cp311-cp311-manylinux1_x86_64.manylinux_2_28_x86_64.manylinux_2_5_x86_64.whl", hash = "sha256:7cae7715afa51dd7c9c42e6603bb46daf424c3449fdf06519cc658aa8d46e2e4", size = 255846, upload-time = "2026-08-28T21:51:06.922Z" },
    { url = "https://files.pythonhosted.org/packages/c5/50/38e5d8cf45af5db7419e9580bba4017113f8f1e2697cb6c52213bf7e7e40/coverage-7.16.0-cp311-cp311-manylinux2014_aarch64.manylinux_2_17_aarch64.manylinux_2_28_aarch64.whl", hash = "sha256:55957d350452017f523b9b03ffac078f9a214e23c04a3d0a674569203550c719", size = 257953, upload-time = "2026-08-28T21:51:08.51Z" },
    { url = "https://files.pythonhosted.org/packages/9b/bb/2f44b99723d0306095dacdf90f994631e299ff8f087a384b42ecc2d1ccb9/coverage-7.16.0-cp311-cp311-manylinux2014_ppc64le.manylinux_2_17_ppc64le.manylinux_2_28_ppc64le.whl", hash = "sha256:b670bd5fa93d9b6855b2837217b45a90863118e2de5e9e033aebd46d07cd08d3", size = 259915, upload-time = "2026-08-28T21:51:10.155Z" },
    { url = "https://files.pythonhosted.org/packages/ab/7d/3f1c312944d88b2d3cae8af72007c15dcf5f92bda6da6d433c2d5f050ee7/coverage-7.16.0-cp311-cp311-manylinux_2_31_riscv64.manylinux_2_39_riscv64.whl", hash = "sha256:fe5aa402d02318db2f41e471320b2ecca6085b8f595a034c037085732e49c04a", size = 254028, upload-time = "2026-08-28T21:51:11.845Z" },
    { url = "https://files.pythonhosted.org/packages/7e/f6/52a7e26baeeca7f3114b15da5e840bebcfe6491eb234f6922d33c79ee8fc/coverage-7.16.0-cp311-cp311-musllinux_1_2_aarch64.whl", hash = "sha256:fddd26ed9a2527a7e23f7e4c1fd0734c4a5b45f77b261da1c536b20a7d2e6f0c", size = 255648, upload-time = "2026-08-28T21:51:13.614Z" },
    { url = "https://files.pythonhosted.org/packages/c2/d1/0673e78d9ca29d56f663623791338647753c673f0bc964e860086da07bce/coverage-7.16.0-cp311-cp311-musllinux_1_2_i686.whl", hash = "sha256:b2af58ecdcec37fe633d4865fccbc8c00d8aa3b31c099bcacb2720c9a0be6ab9", size = 253708, upload-time = "2026-08-28T21:51:15.19Z" },
    { url = "https://files.pythonhosted.org/packages/6c/23/b74c87828369059415b20884b6f48260f049bff750d6eb454be8554732ab/coverage-7.16.0-cp311-cp311-musllinux_1_2_ppc64le.whl", hash = "sha256:a3cd34b9025d62180ce2b5dae8a985bfa6cb8c05ecd57fd34ffc1ff751b5a74d", size = 257479, upload-time = "2026-08-28T21:51:16.988Z" },
    { url = "https://files.pythonhosted.org/packages/a9/b4/09e172472c45a956e226dddf82d449f245764208b7cea47b32a73df955a3/coverage-7.16.0-cp311-cp311-musllinux_1_2_riscv64.whl", hash = "sha256:ebaf39dd13f8af65fe5f0316b81046228ef4d91d3c3766192b418753649896d6", size = 253428, upload-time = "2026-08-28T21:51:18.803Z" },
    { url = "https://files.pythonhosted.org/packages/62/22/e378e4f7ffa290ea4775b34e319fa182640bba650a2c6781af791b66b79a/coverage-7.16.0-cp311-cp311-musllinux_1_2_x86_64.whl", hash = "sha256:5dad64d9c17cb1983adef07998e6e2e1cf870a156f1ea80f81ce1970f4c545ce", size = 254337, upload-time = "2026-08-28T21:51:20.785Z" },
    { url = "https://files.pythonhosted.org/packages/51/6f/9a6ca653d86e46c3383a905f726a28bcf7bb2528088794d30a53687b381c/coverage-7.16.0-cp311-cp311-win32.whl", hash = "sha256:38b8e1e73750b8965d1154ed733f5303acd4e24ee2d5ee872bb1bfab744a31ce", size = 225103, upload-time = "2026-08-28T21:51:22.685Z" },
    { url = "https://files.pythonhosted.org/packages/08/0c/6d4627be89ac02f579d88806875a5d6e328c59d7d79c594643c7a4460ef6/coverage-7.16.0-cp311-cp311-win_amd64.whl", hash = "sha256:cc12e5e32acdd62fe5895939695579560639853219288519685c75b7e968d63a", size = 225577, upload-time = "2026-08-28T21:51:24.334Z" },
    { url = "https://files.pythonhosted.org/packages/f2/3d/d7be38564d00a17775426685776b4bf18e8a6048a085eccf65d75eb0fa5a/coverage-7.16.0-cp311-cp311-win_arm64.whl", hash = "sha256:17fc3628f99812fec24f40092af34c1c73274d331babab3d1d768a75de650cf7", size = 225126, upload-time = "2026-08-28T21:51:26.101Z" },
    { url = "https://files.pythonhosted.org/packages/bc/9c/8d2688694f53dc0b0f0e4783c7eb3c4bb1e79beaf1411879f6dabedf4607/coverage-7.16.0-cp312-cp312-macosx_10_13_x86_64.whl", hash = "sha256:d1c77c3579ac42798f8b7eed6d3dd258debacca32c8753fc8a1f6eaf1db644f5", size = 223194, upload-time = "2026-08-28T21:51:27.767Z" },
    { url = "https://files.pythonhosted.org/packages/ca/11/f002163dd688aa3fa49ac6a424b7c2705c7fcf80fba18ec9f586d77827ca/coverage-7.16.0-cp312-cp312-macosx_11_0_arm64.whl", hash = "sha256:1f81cb1554c3712e41649ed5dc98656b50b958e4da12f0f5adb681ce3db92831", size = 223553, upload-time = "2026-08-28T21:51:29.46Z" },
    { url = "https://files.pythonhosted.org/packages/81/65/f9d469e97c4554372a710650a109004a2434dfc56f577142e5d6057fa0cc/coverage-7.16.0-cp312-cp312-manylinux1_i686.manylinux_2_28_i686.manylinux_2_5_i686.whl", hash = "sha256:6e701938ec9081d3e400a0c9a9a8ae0f7ca44214741daeac4454b1c6ef6dbd19", size = 255054, upload-time = "2026-08-28T21:51:31.54Z" },
    { url = "https://files.pythonhosted.org/packages/95/29/dd89fd39af1a3b6e9a9c3eddeaf03f6376ba517d43d6cbf8b519177e2a10/coverage-7.16.0-cp312-cp312-manylinux1_x86_64.manylinux_2_28_x86_64.manylinux_2_5_x86_64.whl", hash = "sha256:719a3feb6220dd32ed932d4c3676d17fb8739e2643b29c0e7c3af400ff80ac44", size = 257790, upload-time = "2026-08-28T21:51:33.374Z" },
    { url = "https://files.pythonhosted.org/packages/0a/64/208d26cedc525d6b5db9c492cf9130784c42d9eb08d22badaa7b806005ad/coverage-7.16.0-cp312-cp312-manylinux2014_aarch64.manylinux_2_17_aarch64.manylinux_2_28_aarch64.whl", hash = "sha256:87771ecf986cff55e87413238cd5e4f54d949c2074bd6fc1657d26a56314ee24", size = 258904, upload-time = "2026-08-28T21:51:35.096Z" },
    { url = "https://files.pythonhosted.org/packages/1f/98/28e2752aa9a8baee5798edade9c95602ca200f4e7eeb503eb64df42e5921/coverage-7.16.0-cp312-cp312-manylinux2014_ppc64le.manylinux_2_17_ppc64le.manylinux_2_28_ppc64le.whl", hash = "sha256:47d5e1fc0b321c8308a2aacee0497c435b08acaa629b7059798fdf6fc3006352", size = 261165, upload-time = "2026-08-28T21:51:36.744Z" },
    { url = "https://files.pythonhosted.org/packages/eb/77/fa6ae699a0ea2bc12acb38a85d96b786fea0f833c12b5756056350e0e547/coverage-7.16.0-cp312-cp312-manylinux_2_31_riscv64.manylinux_2_39_riscv64.whl", hash = "sha256:01b18b8a6c9cec8d5f45550e2501426ed982cf2c35016b0acd2ba9b5d8b2fb06", size = 255416, upload-time = "2026-08-28T21:51:38.495Z" },
    { url = "https://files.pythonhosted.org/packages/89/c8/5ee46d1de7d34cb00ba08b5c50da1971114dbc09ca9898ccc32975ec74dd/coverage-7.16.0-cp312-cp312-musllinux_1_2_aarch64.whl", hash = "sha256:32c56b5b47c50635081445ac404dd08c2d591b9c837c22570aa9e182c3b42cd4", size = 256825, upload-time = "2026-08-28T21:51:40.27Z" },
    { url = "https://files.pythonhosted.org/packages/15/f6/d59e1c0693ad48855fe20169fbf6ee5befefe5887a7fabf5f0bcb464a2dc/coverage-7.16.0-cp312-cp312-musllinux_1_2_i686.whl", hash = "sha256:6ad3bbad240ab937512156bc944fdee63ac4dd34a7558a3094548fd4c1150c02", size = 254970, upload-time = "2026-08-28T21:51:43.136Z" },
    { url = "https://files.pythonhosted.org/packages/df/7b/b51bbe05b3a7565927fccfb1be42b8b3c1f4ab15e53d91b303e9923969aa/coverage-7.16.0-cp312-cp312-musllinux_1_2_ppc64le.whl", hash = "sha256:4c1f16d5555a195295d0dc9c902612270e3dfed6a11f3bf7bc470b7b6a79ed3c", size = 259039, upload-time = "2026-08-28T21:51:44.983Z" },
    { url = "https://files.pythonhosted.org/packages/fa/04/d513f816456a8a43c1859abe88a37d01d7d2515b6c3e24ebb3c9b1dd44ec/coverage-7.16.0-cp312-cp312-musllinux_1_2_riscv64.whl", hash = "sha256:f6c9c21a8bf0d19788f3c5f3e020c90317a0a63ef60521b376003801e21250fb", size = 254539, upload-time = "2026-08-28T21:51:46.733Z" },
    { url = "https://files.pythonhosted.org/packages/dc/54/5542190ceb97e0d1333a4ce0c8f95b2ef2efe790f1ad018a4b61766f849e/coverage-7.16.0-cp312-cp312-musllinux_1_2_x86_64.whl", hash = "sha256:06f20145a9eb5bf1fd1dde3c0bc2af2e7c22135ab07ca6284d6ada7cc3904c4e", size = 256410, upload-time = "2026-08-28T21:51:48.363Z" },
    { url = "https://files.pythonhosted.org/packages/ee/28/78643f361ff6bb5b2ade90f8bfc8395fe9ca367a18c101f8991215b4c65b/coverage-7.16.0-cp312-cp312-win32.whl", hash = "sha256:916cf8d25c1ce148f7eceb1d45afc9724841200110adc4e53250391852debd91", size = 225239, upload-time = "2026-08-28T21:51:50.22Z" },
    { url = "https://files.pythonhosted.org/packages/67/61/8e76b36c36b1a033dc933dd2480db96b04ce3be975793ce3fad122e7174d/coverage-7.16.0-cp312-cp312-win_amd64.whl", hash = "sha256:78f8b56261d608be102c62edd3a60b66bcd0b581f3f86fdcabaf8b8d95adc950", size = 225775, upload-time = "2026-08-28T21:51:51.912Z" },
    { url = "https://files.pythonhosted.org/packages/c8/f3/bb4787a4b81c1792ca69b502f5f730dbbb609f73fed552ab074c6b92cb8b/coverage-7.16.0-cp312-cp312-win_arm64.whl", hash = "sha256:577c2ac8c0036f6f8edd3a7783a9e67302b17771d1abf0fd2ed246e3158be51b", size = 225159, upload-time = "2026-08-28T21:51:53.667Z" },
    { url = "https://files.pythonhosted.org/packages/54/c5/e62c87f4799d1e3647d5b2ae16ea1d12205d72fde1ea8529e13fe050f678/coverage-7.16.0-cp313-cp313-macosx_10_13_x86_64.whl", hash = "sha256:1545c52ce756b8a97007f439a220297f1cd72a2cbbcdffccdf1c1f70e74f9a42", size = 223215, upload-time = "2026-08-28T21:51:55.628Z" },
    { url = "https://files.pythonhosted.org/packages/89/e9/5e62fda9397175fb206f75368b6e85da06d831c181b6d0f67ca073cd2f89/coverage-7.16.0-cp313-cp313-macosx_11_0_arm64.whl", hash = "sha256:0598aadae641f30a0796b75b45c0b9c5de8619bd5cfb251bb0cc254e86e6dd13", size = 223585, upload-time = "2026-08-28T21:51:57.355Z" },
    { url = "https://files.pythonhosted.org/packages/b9/40/bede08621b1ba67e88c4d3336c22b52cb7911ff1fa4ef055344b6670e58a/coverage-7.16.0-cp313-cp313-manylinux1_i686.manylinux_2_28_i686.manylinux_2_5_i686.whl", hash = "sha256:4080ad6bad9f14690e6b2104f5e8d137ccc65a4b5427a36662090637d4bd16d5", size = 254575, upload-time = "2026-08-28T21:51:59.233Z" },
    { url = "https://files.pythonhosted.org/packages/12/d8/ab0bdaa45dfd6b8cbf1a3ec548fdf827684b1997f9724375c5b3e89144fb/coverage-7.16.0-cp313-cp313-manylinux1_x86_64.manylinux_2_28_x86_64.manylinux_2_5_x86_64.whl", hash = "sha256:e9883a2f8206ce3af59117dc278e5d043fea06912bca3f199816129e5e2de354", size = 257172, upload-time = "2026-08-28T21:52:01.015Z" },
    { url = "https://files.pythonhosted.org/packages/1d/bb/135de81784bbd7dfedcab2b92b03d71d75b09b0815b42d6dabb052def5a6/coverage-7.16.0-cp313-cp313-manylinux2014_aarch64.manylinux_2_17_aarch64.manylinux_2_28_aarch64.whl", hash = "sha256:984e5430fc6f858385009e92549955157d79335b1f3e13e1031e0f89d1284261", size = 258410, upload-time = "2026-08-28T21:52:02.76Z" },
    { url = "https://files.pythonhosted.org/packages/ad/72/ce44ecc062fb2e43d9447bb76154d091c2139232f20c125297c4b58f4c6a/coverage-7.16.0-cp313-cp313-manylinux2014_ppc64le.manylinux_2_17_ppc64le.manylinux_2_28_ppc64le.whl", hash = "sha256:b1374099dd1ad0d31fbb6c95d00a56a3c5e85fb3343dca14fc12f78323a2b42a", size = 260539, upload-time = "2026-08-28T21:52:04.821Z" },
    { url = "https://files.pythonhosted.org/packages/e7/c4/9389c36a41e59406ca2bba493807c2294d2e5186a7e9ebcc2e63a0f2a711/coverage-7.16.0-cp313-cp313-manylinux_2_31_riscv64.manylinux_2_39_riscv64.whl", hash = "sha256:34d8686bce035c8465b318a8c2890e69ba14a00801a27f4eb6bdc97c23944d87", size = 254756, upload-time = "2026-08-28T21:52:06.68Z" },
    { url = "https://files.pythonhosted.org/packages/ad/0f/7762447b15e01fb84263608540123c4d9941f06303265ee74d801ccbec0e/coverage-7.16.0-cp313-cp313-musllinux_1_2_aarch64.whl", hash = "sha256:857fceba6ff4b507ee0ad98798a33d544a8473df0c542bf04251ee4ed5ee6292", size = 256540, upload-time = "2026-08-28T21:52:08.529Z" },
    { url = "https://files.pythonhosted.org/packages/e6/fa/c60dc75a8346c1dbebebc7279b19971c88f70dd575f0bc10bc0cb16f92d5/coverage-7.16.0-cp313-cp313-musllinux_1_2_i686.whl", hash = "sha256:bbf08d951abaa1ce89e28c998361d56b952413846b459cd017f116ad4c9adbfa", size = 254508, upload-time = "2026-08-28T21:52:10.323Z" },
    { url = "https://files.pythonhosted.org/packages/c3/f0/4e0834f3a1fccaa8bf625a2a1d73bde0fa32577dc3249853c0dd0e7f2b20/coverage-7.16.0-cp313-cp313-musllinux_1_2_ppc64le.whl", hash = "sha256:1a03e78f53e4d2ab13adac19958a89322d1829913e5623d642627bf60b35da21", size = 258659, upload-time = "2026-08-28T21:52:12.124Z" },
    { url = "https://files.pythonhosted.org/packages/b4/ec/fe712d3a11fd6e874565a5fa5497c48b8ece561d9611da040b44cdcf8386/coverage-7.16.0-cp313-cp313-musllinux_1_2_riscv64.whl", hash = "sha256:dcd3dafcdd78305d27c59a1006b53a4990acb89e68d8fbe0992f4f83503c827f", size = 254326, upload-time = "2026-08-28T21:52:14.181Z" },
    { url = "https://files.pythonhosted.org/packages/e7/78/093e12072e01034c65ff380f76c74b79dd83e44fa92b689a2154389be734/coverage-7.16.0-cp313-cp313-musllinux_1_2_x86_64.whl", hash = "sha256:c1bcfe470a796fbea6234accd81d258a31574dc0b7bf569e16be757572c4de17", size = 256102, upload-time = "2026-08-28T21:52:16.003Z" },
    { url = "https://files.pythonhosted.org/packages/9b/c0/265176117ca5d06e3f65575842884cdda96cf213350a31e9d41c80d65854/coverage-7.16.0-cp313-cp313-win32.whl", hash = "sha256:1420370276f1694b663207b8245c3628aafb9624fe3cebf313a13d860e55ee67", size = 225250, upload-time = "2026-08-28T21:52:17.82Z" },
    { url = "https://files.pythonhosted.org/packages/1f/01/8a87f2c04fde322430b45d16d8f543693e9894c5b2d2ca238a287c00beca/coverage-7.16.0-cp313-cp313-win_amd64.whl", hash = "sha256:496277c8d7beed695e02c7be53516a0152e4caef8738a0feab6a638546cce449", size = 225790, upload-time = "2026-08-28T21:52:19.641Z" },
    { url = "https://files.pythonhosted.org/packages/23/40/c21feacd9edfe7063195bf9cc84d650e9938fc6a23063e4f027199b160e1/coverage-7.16.0-cp313-cp313-win_arm64.whl", hash = "sha256:181c2906b9b3759955c1c33c51fbb91c754fbd0b82ea49e2c81061f5a052082c", size = 225180, upload-time = "2026-08-28T21:52:21.613Z" },
    { url = "https://files.pythonhosted.org/packages/ea/73/850675f262391b322c4c988b6cdc32cdc6629288f0fb158687b587a393a8/coverage-7.16.0-cp314-cp314-macosx_10_15_x86_64.whl", hash = "sha256:54b7fba6a74d010de34319a0419d5b65af8c00f539ad0b6f39fc6f342ab99697", size = 223258, upload-time = "2026-08-28T21:52:23.558Z" },
    { url = "https://files.pythonhosted.org/packages/61/c1/4f54c6d47c80d1cc58ef8fe6b74e6eb50f9e2c0f6e2de6cf38dbca2937b8/coverage-7.16.0-cp314-cp314-macosx_11_0_arm64.whl", hash = "sha256:fa4ff0b3dd52208d2b30903022d5087f82000507b504753dfeee83e4f32d6883", size = 223587, upload-time = "2026-08-28T21:52:25.627Z" },
    { url = "https://files.pythonhosted.org/packages/3c/be/298f2456230fb44e272a4e53a41b3f3c39f0821c242d7b7daa9787b4d6f7/coverage-7.16.0-cp314-cp314-manylinux1_i686.manylinux_2_28_i686.manylinux_2_5_i686.whl", hash = "sha256:35a9676bf86097f790113ebd9fb67681804ef54d40941d2f10ba68c02239e575", size = 254632, upload-time = "2026-08-28T21:52:27.689Z" },
    { url = "https://files.pythonhosted.org/packages/a3/9c/a1bda6439c19c4783d50df896142b67b9e7d432db36675d339a32778669d/coverage-7.16.0-cp314-cp314-manylinux1_x86_64.manylinux_2_28_x86_64.manylinux_2_5_x86_64.whl", hash = "sha256:f98d438add63546745e5e847192e3e9ab897ed6f2ca96f8281e2f5a15958ae62", size = 257139, upload-time = "2026-08-28T21:52:29.741Z" },
    { url = "https://files.pythonhosted.org/packages/f8/cd/cd735c9be757f97237c305f36897a5e5b348bdbc12ebed3b2b80060dd8a9/coverage-7.16.0-cp314-cp314-manylinux2014_aarch64.manylinux_2_17_aarch64.manylinux_2_28_aarch64.whl", hash = "sha256:151855767480be14db595cbc2040f6a4db965cdfeebd354d79b0256742b029e0", size = 258484, upload-time = "2026-08-28T21:52:31.68Z" },
    { url = "https://files.pythonhosted.org/packages/e4/04/84b2e1e8aae9db3f549782f28ce25bba5fd6a9c7bfba3782ffe8b4cd2559/coverage-7.16.0-cp314-cp314-manylinux2014_ppc64le.manylinux_2_17_ppc64le.manylinux_2_28_ppc64le.whl", hash = "sha256:183613f664718b340589d7f005c7e92b4b601cffd20a8a4117cfda3e983b080f", size = 260798, upload-time = "2026-08-28T21:52:33.642Z" },
    { url = "https://files.pythonhosted.org/packages/8a/4f/e04cf52483619a4dc5dd6367b30c9a8ac52243567fdfacec9b11a441565c/coverage-7.16.0-cp314-cp314-manylinux_2_31_riscv64.manylinux_2_39_riscv64.whl", hash = "sha256:785b114356c99c0dd5b3f57b9696cfd57b7704f4c53847df8dc88c6cc0d9bcb6", size = 254612, upload-time = "2026-08-28T21:52:35.543Z" },
    { url = "https://files.pythonhosted.org/packages/da/33/627c4113f66bfffd43807f54dbf080c4632ecf12e4ef7a3bdd4ec38e46a2/coverage-7.16.0-cp314-cp314-musllinux_1_2_aarch64.whl", hash = "sha256:30f5aee6d1d517abcdfd4f9cad027969ff79a1440a22da263f9514e31b5b66e9", size = 256495, upload-time = "2026-08-28T21:52:37.485Z" },
    { url = "https://files.pythonhosted.org/packages/3c/38/aaca432f4e008a88f2bc4d1459aa7016d8d1bbbe801f7e4fa3cf2746557b/coverage-7.16.0-cp314-cp314-musllinux_1_2_i686.whl", hash = "sha256:190ffa0f5af966254c249fb3aeaca2cef389785e3e287fd577d39e134d20f8a3", size = 254454, upload-time = "2026-08-28T21:52:39.425Z" },
    { url = "https://files.pythonhosted.org/packages/cc/db/8430aa87ef0a508f4c17c1b8fa7e0cf80231988d9081aa36c194036592d6/coverage-7.16.0-cp314-cp314-musllinux_1_2_ppc64le.whl", hash = "sha256:0ccc37c00e1a5d30840902c54557e104d04aead872cedf6d2281c8725a467e06", size = 258728, upload-time = "2026-08-28T21:52:41.32Z" },
    { url = "https://files.pythonhosted.org/packages/76/88/cd8aa8c82493ffbd291d3ef5554452fffc634c6c6098a04ac848c79c98f3/coverage-7.16.0-cp314-cp314-musllinux_1_2_riscv64.whl", hash = "sha256:6c60cde430c0e7e3be612973af39b4cff90ec2e2defe7b2b701daea3a0ffff04", size = 254271, upload-time = "2026-08-28T21:52:43.278Z" },
    { url = "https://files.pythonhosted.org/packages/a8/49/fe16c811ea9314a84b48f34e4bf5a3d9013091093b285a74b2272fc863d7/coverage-7.16.0-cp314-cp314-musllinux_1_2_x86_64.whl", hash = "sha256:c5297028c8df849a61b29129cadfe682f90b5b396f528eb319a57d7678eefdad", size = 255927, upload-time = "2026-08-28T21:52:45.461Z" },
    { url = "https://files.pythonhosted.org/packages/d1/45/d0bd410e78cfbf768acc8099b335e1d5c0d5c26103c796d2bebdee001715/coverage-7.16.0-cp314-cp314-win32.whl", hash = "sha256:136988df5bc5a48795d9c42c75c4bbda5d9a78e750a080c1233010edff93a1af", size = 225424, upload-time = "2026-08-28T21:52:47.658Z" },
    { url = "https://files.pythonhosted.org/packages/17/78/1ce6ce4646822e9308dcdb1942eaf31bfd7da43247b8886338b0d6fe3767/coverage-7.16.0-cp314-cp314-win_amd64.whl", hash = "sha256:ce2ba5e9f1842fe09165825abfb3bc6b527c71a27bc2eb3a10f2284ced64506d", size = 225918, upload-time = "2026-08-28T21:52:49.692Z" },
    { url = "https://files.pythonhosted.org/packages/f9/cd/e1323fe3a7dfcdd709451a43fe708ca1dfd36a7fc07b34eb7bd1dfdfb52d/coverage-7.16.0-cp314-cp314-win_arm64.whl", hash = "sha256:a89d07e48d9baead9a15599923a02f62c6df6c3d85aa84ef34be3c9fd6aeb91f", size = 225344, upload-time = "2026-08-28T21:52:51.665Z" },
    { url = "https://files.pythonhosted.org/packages/39/fb/1c15460d4cf915f09ae3ad3862fef4f901838991c5641b0cec545050d810/coverage-7.16.0-cp314-cp314t-macosx_10_15_x86_64.whl", hash = "sha256:6e2854b62601c89a63814ad5def3b90d99c6724cc4cb977f75b725e5fca4b1e3", size = 223986, upload-time = "2026-08-28T21:52:53.572Z" },
    { url = "https://files.pythonhosted.org/packages/9f/73/347d2d0009ac211f79ee2a2364fd2aa19d6b9628dc22ed13a9b9386097ab/coverage-7.16.0-cp314-cp314t-macosx_11_0_arm64.whl", hash = "sha256:f093faf23df888518d273be6da65f0ec5a25b5d8b670231e4d87de07361042e7", size = 224254, upload-time = "2026-08-28T21:52:55.59Z" },
    { url = "https://files.pythonhosted.org/packages/5a/2f/51442e6ad9d705369596f08496021647e276d5b57311818fd4312d93509b/coverage-7.16.0-cp314-cp314t-manylinux1_i686.manylinux_2_28_i686.manylinux_2_5_i686.whl", hash = "sha256:b7dbbbf6551eb94618e7bc76ab61cc2740a5b3d13294171bd6adb36e12346c3c", size = 265619, upload-time = "2026-08-28T21:52:57.645Z" },
    { url = "https://files.pythonhosted.org/packages/ea/8e/0f752276f6d13efbd019ab6d90792e20d6272c44cda039dc5c6d27b91e7f/coverage-7.16.0-cp314-cp314t-manylinux1_x86_64.manylinux_2_28_x86_64.manylinux_2_5_x86_64.whl", hash = "sha256:51e7d0e311d2fba3915f971236cbdd4ad821fc7a23988221c0b33c964b0eba22", size = 267734, upload-time = "2026-08-28T21:52:59.611Z" },
    { url = "https://files.pythonhosted.org/packages/fa/02/4df3baef8029881c9d1a380859f2be73f90080d430def567d182e8566a35/coverage-7.16.0-cp314-cp314t-manylinux2014_aarch64.manylinux_2_17_aarch64.manylinux_2_28_aarch64.whl", hash = "sha256:0bb04ee77e557d7476471969d35fbbfb5fc8a4152e9409aa5811780c36d9b23e", size = 270156, upload-time = "2026-08-28T21:53:01.658Z" },
    { url = "https://files.pythonhosted.org/packages/9f/30/ce10fdb74055ebbfb5c8a025d8845dc19c76e4b2c42bb5c755b56678990c/coverage-7.16.0-cp314-cp314t-manylinux2014_ppc64le.manylinux_2_17_ppc64le.manylinux_2_28_ppc64le.whl", hash = "sha256:c72c9b201dc0e8c2c8821d49858fd865010d08181bf877d2320971b6464ebfd5", size = 271279, upload-time = "2026-08-28T21:53:03.698Z" },
    { url = "https://files.pythonhosted.org/packages/71/19/c7e1fc9504d90da848493bad4018dd235c713a80633e48c5f0a41b63d45e/coverage-7.16.0-cp314-cp314t-manylinux_2_31_riscv64.manylinux_2_39_riscv64.whl", hash = "sha256:0fca700cae4635656668ba6e2b66a85aac9f2622d7b2bcf82e844c409eaa1313", size = 264677, upload-time = "2026-08-28T21:53:05.741Z" },
    { url = "https://files.pythonhosted.org/packages/a4/f3/4021519dd41583ab396c81955387f927779641f6bac26818b6918a45aafc/coverage-7.16.0-cp314-cp314t-musllinux_1_2_aarch64.whl", hash = "sha256:584896fb8b650e999e24ef57e9513e482c12f8e15a73ee9d4584e23c99465867", size = 267610, upload-time = "2026-08-28T21:53:07.763Z" },
    { url = "https://files.pythonhosted.org/packages/55/fc/df65aac93938d8f506434c8e96440c1d696f6be0a6a01d3c6bfe5d49403e/coverage-7.16.0-cp314-cp314t-musllinux_1_2_i686.whl", hash = "sha256:949eae7e0f562b1518355aaef4b03523e49a6d3fea12aa3542d9e36c863f8267", size = 265217, upload-time = "2026-08-28T21:53:09.786Z" },
    { url = "https://files.pythonhosted.org/packages/32/2d/dc9a5e62715165fcb4c715f965f411e324917c9daeddde16536e9d36ce3f/coverage-7.16.0-cp314-cp314t-musllinux_1_2_ppc64le.whl", hash = "sha256:64f0611ee05364fc85cc3e5bc371804117a76fd337720e6017332fc7c534257a", size = 268948, upload-time = "2026-08-28T21:53:11.866Z" },
    { url = "https://files.pythonhosted.org/packages/8b/4e/fe73a5560f25fca52acda76fc1554f30de081793ae4de97e920f8ab161d7/coverage-7.16.0-cp314-cp314t-musllinux_1_2_riscv64.whl", hash = "sha256:050a291b3cfe5e0df5999ef2fa5a7aff6e2db329f069d47eb63f02bde2e7e96b", size = 264061, upload-time = "2026-08-28T21:53:13.996Z" },
    { url = "https://files.pythonhosted.org/packages/b3/f7/bb78cc4b97085ebbd77fa18cbc25abfab462814efa3e2363b4e50885c775/coverage-7.16.0-cp314-cp314t-musllinux_1_2_x86_64.whl", hash = "sha256:a336b1e2990a64f5c356a9b8380fb9c029d56c832b801255250c44d603271bfd", size = 266371, upload-time = "2026-08-28T21:53:16.233Z" },
    { url = "https://files.pythonhosted.org/packages/aa/ec/84b4af5cd4ad498477b3bfb2217e47b048da919451053790efda66f7383c/coverage-7.16.0-cp314-cp314t-win32.whl", hash = "sha256:058631257350b31784ed43ceb808298b6f074edf4ebca4c7ce5082e6bf873a61", size = 225736, upload-time = "2026-08-28T21:53:18.632Z" },
    { url = "https://files.pythonhosted.org/packages/7e/43/50fc0e6c675c3ef14895a74bab2d6120cb5d6f4b562a3d3f5046797758dc/coverage-7.16.0-cp314-cp314t-win_amd64.whl", hash = "sha256:ed35097438dfa980c1ec75bc83edf8acbe7a374d7007e571957a257fbd0e2fb3", size = 226570, upload-time = "2026-08-28T21:53:20.754Z" },
    { url = "https://files.pythonhosted.org/packages/fc/24/9effce7bcd3c6eeb4da3561905837509e582dcdde7a7f07d6ef2c8512f76/coverage-7.16.0-cp314-cp314t-win_arm64.whl", hash = "sha256:0466f4a5c0370461b7d8c7eb259d7d1db0b5756f13d66230b04d22a1d380ee11", size = 225879, upload-time = "2026-08-28T21:53:22.747Z" },
    { url = "https://files.pythonhosted.org/packages/4a/2c/318e4379106bc8047ba235e3732ddc87d1b393ac3db9776f5405ff14f322/coverage-7.16.0-cp315-cp315-macosx_10_15_x86_64.whl", hash = "sha256:80d7d5d744a041f08637df743ac086204ec5acbcd8432a42b00b49e607358024", size = 223257, upload-time = "2026-08-28T21:53:25.376Z" },
    { url = "https://files.pythonhosted.org/packages/81/4d/a5c54d9144e9db6505749758ba50a28be624148873751728a59cbb72d27a/coverage-7.16.0-cp315-cp315-macosx_11_0_arm64.whl", hash = "sha256:c5feffce90c3d602e149de1c477578efc34dee5f069f9764cc15808ce01ee15c", size = 223596, upload-time = "2026-08-28T21:53:27.461Z" },
    { url = "https://files.pythonhosted.org/packages/bc/97/38e93a10899c9315964c0a4e729b3e5867f8f46e977808f9c6fbda52525a/coverage-7.16.0-cp315-cp315-manylinux1_i686.manylinux_2_28_i686.manylinux_2_5_i686.whl", hash = "sha256:acadbf2f2a18d7f9c7f119ac798c00c540d7c79c93abd71ed648c87891303633", size = 254699, upload-time = "2026-08-28T21:53:29.715Z" },
    { url = "https://files.pythonhosted.org/packages/fa/7a/acddda030b4630f68167f3daa94b41d22071847822a70d8178d43dcf678e/coverage-7.16.0-cp315-cp315-manylinux1_x86_64.manylinux_2_28_x86_64.manylinux_2_5_x86_64.whl", hash = "sha256:4212cec9b42fd9929e70b462732fefd8b13406371871c82f3c14397499d6550b", size = 257614, upload-time = "2026-08-28T21:53:31.948Z" },
    { url = "https://files.pythonhosted.org/packages/15/7e/225b182497c1ce6d3f0d76a3074a4dbc9f272300e92bb100df53b03de0aa/coverage-7.16.0-cp315-cp315-manylinux2014_aarch64.manylinux_2_17_aarch64.manylinux_2_28_aarch64.whl", hash = "sha256:1c5a43cc0ef101637ae920a9eed24cf0549ef815621eae68b3ad577ec5a7ad2f", size = 259236, upload-time = "2026-08-28T21:53:34.291Z" },
    { url = "https://files.pythonhosted.org/packages/2e/19/76641ddc50cb2410ebbd0ed7fe1052614d0e5612e802a2817521adb9febb/coverage-7.16.0-cp315-cp315-manylinux2014_ppc64le.manylinux_2_17_ppc64le.manylinux_2_28_ppc64le.whl", hash = "sha256:c76a9b50a344261fe4a9bd20c322b48d3913cc48e8c37f78c21a596008296e68", size = 261433, upload-time = "2026-08-28T21:53:36.401Z" },
    { url = "https://files.pythonhosted.org/packages/12/9e/5f89de8b7c2017f36b68b4e4a25940723a748b21474820bf61e8bce0891c/coverage-7.16.0-cp315-cp315-manylinux_2_31_riscv64.manylinux_2_39_riscv64.whl", hash = "sha256:80cf547379ad6b1878fd03b033b51188beab4b41824c96e7839e014a4cb947be", size = 255182, upload-time = "2026-08-28T21:53:38.496Z" },
    { url = "https://files.pythonhosted.org/packages/1a/c1/ce94b2ec502e79775efb5efa22c741ebb0bd2be10bdd29650825ff57bdcb/coverage-7.16.0-cp315-cp315-musllinux_1_2_aarch64.whl", hash = "sha256:4b1d09cb5d8dc2c7164450f5217e6f0717497de9c588806a0780d352abef904a", size = 257329, upload-time = "2026-08-28T21:53:40.87Z" },
    { url = "https://files.pythonhosted.org/packages/86/8d/3f5374df3a6ca19ee5f98a6bd21dbb05f1e9d399bd9978e9821d260eab5e/coverage-7.16.0-cp315-cp315-musllinux_1_2_i686.whl", hash = "sha256:cd1e85abed2d2499c16664137ac802356316f92b4e2bf3c150bdf0c45f5dd9ae", size = 255210, upload-time = "2026-08-28T21:53:43.393Z" },
    { url = "https://files.pythonhosted.org/packages/8e/b8/1bc5751496d0be6fd9dde8ca547d9a8a9f07847856aba3f3ae5ac594cd81/coverage-7.16.0-cp315-cp315-musllinux_1_2_ppc64le.whl", hash = "sha256:360967a6fd77794c167529eec2d16ff8e38216110619d23acc3fd466a1648bee", size = 259442, upload-time = "2026-08-28T21:53:45.725Z" },
    { url = "https://files.pythonhosted.org/packages/7a/dc/8aca78e47e1e6fcc761cd28a20daf4a84bd847a7369e2701a93ccfc3d1fd/coverage-7.16.0-cp315-cp315-musllinux_1_2_riscv64.whl", hash = "sha256:92cbc2bf4f7f67c79f1d3ca4fe8c50faddf48e852a3d07eaaf02dc014889832f", size = 254618, upload-time = "2026-08-28T21:53:48.292Z" },
    { url = "https://files.pythonhosted.org/packages/73/fd/787842cdf6ce16ac5c1bd8a26549bab3b3f27b02500075bc540dc7853bca/coverage-7.16.0-cp315-cp315-musllinux_1_2_x86_64.whl", hash = "sha256:cce4dc8528453128c6fae523b15f3887fbea1d4d7c9eb9639d3d4fdcbe570c73", size = 256541, upload-time = "2026-08-28T21:53:50.805Z" },
    { url = "https://files.pythonhosted.org/packages/ef/79/8df302cbef373dd1f3401044cdb94dfc74517e5af2af27b4d0e721557e0e/coverage-7.16.0-cp315-cp315-win32.whl", hash = "sha256:5205baea687133613dced668a3d0168ea1479349615bfc255849a7944988c889", size = 225429, upload-time = "2026-08-28T21:53:53.177Z" },
    { url = "https://files.pythonhosted.org/packages/85/87/5bad7ac45f76b3728ca211028ee561c2ede3ba44da401129e28bb8737291/coverage-7.16.0-cp315-cp315-win_amd64.whl", hash = "sha256:4fcb5f07a9b7083bfb715115d27ce263ba2b5b89dddeee536b295ba0e3c2c627", size = 225903, upload-time = "2026-08-28T21:53:55.535Z" },
    { url = "https://files.pythonhosted.org/packages/cc/ea/67d84b11caf240f059ec313f616d82212df5004e8bc85802c1edfc50bb3d/coverage-7.16.0-cp315-cp315-win_arm64.whl", hash = "sha256:d568a8adcec0eda42ec23e5e65dfb8c184fc255120f9e99b484f7c869d923fb9", size = 225334, upload-time = "2026-08-28T21:53:57.769Z" },
    { url = "https://files.pythonhosted.org/packages/65/21/a88349cce3ff720729b754916ac47e2e3646a8137552e4fa7cdd5967cc7f/coverage-7.16.0-cp315-cp315t-macosx_10_15_x86_64.whl", hash = "sha256:3e8037e8213adf882e9d7eedd2c5c557933ab0b9632c42d98fe98ec9bcdb4025", size = 223980, upload-time = "2026-08-28T21:54:00.082Z" },
    { url = "https://files.pythonhosted.org/packages/fd/02/4d54abf3e6a4d8b7675921b20e91163b1064a5a9dbefebb71c05065dd136/coverage-7.16.0-cp315-cp315t-macosx_11_0_arm64.whl", hash = "sha256:289f2ed4d56eebf029b649e7dfc3c1153b111962a75e294cdd8e4a1598a04cc3", size = 224276, upload-time = "2026-08-28T21:54:02.381Z" },
    { url = "https://files.pythonhosted.org/packages/f6/39/10dbc96d95d20b9b041045d293480bd49e536180e93af62dd7662376284d/coverage-7.16.0-cp315-cp315t-manylinux1_i686.manylinux_2_28_i686.manylinux_2_5_i686.whl", hash = "sha256:9b83f6ac575530783771c8dcf05284f7c8b5b12f1e7cb226d63445aac4497a3a", size = 265135, upload-time = "2026-08-28T21:54:04.558Z" },
    { url = "https://files.pythonhosted.org/packages/e7/3b/6b326544afd1a8aef3a495bbae109a7ab5baf23e04a2741d8d64e2df2ba2/coverage-7.16.0-cp315-cp315t-manylinux1_x86_64.manylinux_2_28_x86_64.manylinux_2_5_x86_64.whl", hash = "sha256:2c3ff6580f2dfc5bec34717b85b2e6cf5ec993b721e7bb58a794babd525a8178", size = 268216, upload-time = "2026-08-28T21:54:06.97Z" },
    { url = "https://files.pythonhosted.org/packages/54/34/1dc8265f3ed990690e24d5f31ff79bc9fb9b25d54f9f89bebad5a6a8b7a1/coverage-7.16.0-cp315-cp315t-manylinux2014_aarch64.manylinux_2_17_aarch64.manylinux_2_28_aarch64.whl", hash = "sha256:507596cee23e9968b1934fe86d799b76166541af0a293930918b1b48a5c84bd2", size = 270772, upload-time = "2026-08-28T21:54:09.234Z" },
    { url = "https://files.pythonhosted.org/packages/66/a7/3a8463713a402b44044ec832f4a76e442ce4b3a207804303f4d1dc1a9bb4/coverage-7.16.0-cp315-cp315t-manylinux2014_ppc64le.manylinux_2_17_ppc64le.manylinux_2_28_ppc64le.whl", hash = "sha256:edc2be98e6c55ccc5ff7832bb64f023a4b03dba39dfa84b850046cf08a8249b0", size = 271752, upload-time = "2026-08-28T21:54:11.701Z" },
    { url = "https://files.pythonhosted.org/packages/25/3b/dd5e795cfbe1842f69899189089ae289a96d6a68de312960ea668542e33c/coverage-7.16.0-cp315-cp315t-manylinux_2_31_riscv64.manylinux_2_39_riscv64.whl", hash = "sha256:9c0690994b84a15a53bdd39e0b2fdb539b22533820623eb86ba75b93760c645b", size = 265589, upload-time = "2026-08-28T21:54:14.12Z" },
    { url = "https://files.pythonhosted.org/packages/1b/b6/fd90636cbd95cb018312f6ca1ca2bbd70fbe8e4ee6f3992fc36a4230364e/coverage-7.16.0-cp315-cp315t-musllinux_1_2_aarch64.whl", hash = "sha256:de24c62bf798940a14674a47489a81b79915ec4134f556d5199830e065225dd0", size = 268596, upload-time = "2026-08-28T21:54:16.303Z" },
    { url = "https://files.pythonhosted.org/packages/91/10/ef2d59264f3b3b358cc5885ca375e6cdbda7c195e78304d5aae800a72d9d/coverage-7.16.0-cp315-cp315t-musllinux_1_2_i686.whl", hash = "sha256:69474d81f198774c9d2937599ca5da04c9e1c5de5032da23c607ce4960ce360e", size = 265072, upload-time = "2026-08-28T21:54:18.597Z" },
    { url = "https://files.pythonhosted.org/packages/3f/5b/400891c364c0170408d172501b340b18611800f4c42d8fbb16f9f5497c24/coverage-7.16.0-cp315-cp315t-musllinux_1_2_ppc64le.whl", hash = "sha256:72a0795cc6d34acc2b03dfeabdc82b61b72087f2737018b56ac92c1cf5446c54", size = 269768, upload-time = "2026-08-28T21:54:20.985Z" },
    { url = "https://files.pythonhosted.org/packages/98/93/9792c80271df04d287d21ed5d662fd8fa58b1737888d817679b1ce5d2fab/coverage-7.16.0-cp315-cp315t-musllinux_1_2_riscv64.whl", hash = "sha256:d9a218d3f9c7d6916684ed5ba94f620661117a730e733cd6ef5e87accc5872eb", size = 265211, upload-time = "2026-08-28T21:54:23.344Z" },
    { url = "https://files.pythonhosted.org/packages/81/67/5b8f827cfa6616e6bd7ba9397acfe7e3c4fd5b9fca4125511d5089f55d5a/coverage-7.16.0-cp315-cp315t-musllinux_1_2_x86_64.whl", hash = "sha256:49fa72ead28c8216f8916398a4f3c4669acb30a061822810ee20a727a1be2897", size = 267170, upload-time = "2026-08-28T21:54:25.85Z" },
    { url = "https://files.pythonhosted.org/packages/5c/ee/c135d2d2cb617d744bc3e13c922f2fae66964494176ddef225dc4656bd2c/coverage-7.16.0-cp315-cp315t-win32.whl", hash = "sha256:27461af9f3ed7d2cf2411eb083784f87055ebf42211789ae3a216c48609bc743", size = 225731, upload-time = "2026-08-28T21:54:28.151Z" },
    { url = "https://files.pythonhosted.org/packages/8a/4d/dc3d53eadf155916e183bf5dfacbfc4aa5bfb7f13b7da11c01caa7a05cbc/coverage-7.16.0-cp315-cp315t-win_amd64.whl", hash = "sha256:c5612cc20ca76abc883e50269af47c1494b42958bb63dbb9aa79729a1ab5f7d3", size = 226562, upload-time = "2026-08-28T21:54:30.42Z" },
    { url = "https://files.pythonhosted.org/packages/2f/00/ac9da1a60a4e84c3ad0f7db4723fd327154a8f9add210c0dcd2db3ec5156/coverage-7.16.0-cp315-cp315t-win_arm64.whl", hash = "sha256:2ddaa9e2af4760a329d80008b7a3b4762fbb0dbcb169199360f9a5179c32f2dc", size = 225872, upload-time = "2026-08-28T21:54:32.806Z" },
    { url = "https://files.pythonhosted.org/packages/b1/5a/234e8fadf85c3cc48cb31c247b9e8e0c7f06ece80f5b29f9b8c241f9da4c/coverage-7.16.0-py3-none-any.whl", hash = "sha256:245f7de6d023a5bba375dbec9f2e0869bfa26ac0cc639bbb7b4c814884000b73", size = 214977, upload-time = "2026-08-28T21:54:35.189Z" },
]

[package.optional-dependencies]
toml = [
    { name = "tomli", marker = "python_full_version <= '3.11'" },
]

[[package]]
name = "cycler"
version = "0.12.1"
source = { registry = "https://pypi.org/simple" }
sdist = { url = "https://files.pythonhosted.org/packages/a9/95/a3dbbb5028f35eafb79008e7522a75244477d2838f38cbb722248dabc2a8/cycler-0.12.1.tar.gz", hash = "sha256:88bb128f02ba341da8ef447245a9e138fae777f6a23943da4540077d3601eb1c", size = 7615, upload-time = "2023-10-07T05:32:18.335Z" }
wheels = [
    { url = "https://files.pythonhosted.org/packages/e7/05/c19819d5e3d95294a6f5947fb9b9629efb316b96de511b418c53d245aae6/cycler-0.12.1-py3-none-any.whl", hash = "sha256:85cef7cff222d8644161529808465972e51340599459b8ac3ccbac5a854e0d30", size = 8321, upload-time = "2023-10-07T05:32:16.783Z" },
]

[[package]]
name = "debugpy"
version = "1.8.21"
source = { registry = "https://pypi.org/simple" }
sdist = { url = "https://files.pythonhosted.org/packages/f2/aa/12037145b7a56eaa5b29b41872f7a21b538e807e13f32c4d3c46e59be084/debugpy-1.8.21.tar.gz", hash = "sha256:a3c53278e84c94e11bd87c53970ec391d1a67396c8b22609fcac576520e611a6", size = 1697577, upload-time = "2026-06-01T19:30:35.156Z" }
wheels = [
    { url = "https://files.pythonhosted.org/packages/89/fb/cbf306d6e07a313a91e7171a98669054502840931432c227cfd505ee367f/debugpy-1.8.21-cp311-cp311-macosx_15_0_universal2.whl", hash = "sha256:da456226c7b4c69e35dbe35dcee6623d912000a77816db7856a41af1c72a0264", size = 2203120, upload-time = "2026-06-01T19:30:43.964Z" },
    { url = "https://files.pythonhosted.org/packages/aa/57/aa739bd4ad2cbf96aeb1b20b56918ddd5ae4c28b68709bfcd327f02123ee/debugpy-1.8.21-cp311-cp311-manylinux_2_34_x86_64.whl", hash = "sha256:f68b891688e61bdc08b8d364d919ff0051e0b94657b39dcd027bc3173edb7cdc", size = 3059958, upload-time = "2026-06-01T19:30:45.622Z" },
    { url = "https://files.pythonhosted.org/packages/a8/31/453d2c9a23d133fe2c8ec7ca1d816ded52a913487fe3ffef7c01b4b706af/debugpy-1.8.21-cp311-cp311-win32.whl", hash = "sha256:f843a8b08c2edeaf9b1582eed4f25441af21a297c22ff16bf76a662557aa9c9e", size = 5236515, upload-time = "2026-06-01T19:30:47.461Z" },
    { url = "https://files.pythonhosted.org/packages/60/94/6660de2f2d7bf388f229335ba4637646eebabdbf38564cb439a95a9193c9/debugpy-1.8.21-cp311-cp311-win_amd64.whl", hash = "sha256:84c564d8cc701d41843b29a92814c1f1bef6798724ca9d675c284ad9f6a547d7", size = 5256138, upload-time = "2026-06-01T19:30:49.113Z" },
    { url = "https://files.pythonhosted.org/packages/a2/df/bf625547431a9cadc9f4cbfeda38866e2b17f6aed147b625377e87834449/debugpy-1.8.21-cp312-cp312-macosx_15_0_universal2.whl", hash = "sha256:9f96713896f39c3dff0ee841f47320c3f2983d33c341e009361bb0ebc79adc4e", size = 2483609, upload-time = "2026-06-01T19:30:50.794Z" },
    { url = "https://files.pythonhosted.org/packages/bf/09/59324b903599031ff9faaec1758292409f6561a0ec2492fe4b703327705a/debugpy-1.8.21-cp312-cp312-manylinux_2_34_x86_64.whl", hash = "sha256:c193d474f0a211191f2b4449d2d06157c689013035bd952f3b617e0ef422b176", size = 3968900, upload-time = "2026-06-01T19:30:52.341Z" },
    { url = "https://files.pythonhosted.org/packages/14/cd/27f65b805d7fe005c44e1a36b9183ecdfbcdbf9d3e721a5115d461ecc7ee/debugpy-1.8.21-cp312-cp312-win32.whl", hash = "sha256:4743373c1cac7f9e74a1b9915bf1dbe0e900eca657ffb170ae07ac8363205ae9", size = 5336340, upload-time = "2026-06-01T19:30:54.047Z" },
    { url = "https://files.pythonhosted.org/packages/77/1d/c84e30c0c674184948b66f076ab271c01d940618a2824c23cd035a27bc20/debugpy-1.8.21-cp312-cp312-win_amd64.whl", hash = "sha256:bd7ba9dd3daa7c2f942c6ca8d4695a16bf9ac16b63615261c7982bc74f7ed20c", size = 5374751, upload-time = "2026-06-01T19:30:55.891Z" },
    { url = "https://files.pythonhosted.org/packages/77/6b/d817e1f8cc77aa055d37fba092e0febfdff40fe652d8d53d4cd7a86ad98d/debugpy-1.8.21-cp313-cp313-macosx_15_0_universal2.whl", hash = "sha256:13678151fc401e2d68c9880b91e28714f797d40422994572b24560ef80910a88", size = 2477398, upload-time = "2026-06-01T19:30:57.644Z" },
    { url = "https://files.pythonhosted.org/packages/48/57/412421516afc3055fa577516f00beec3d663f9b0ab330639547ae6c57720/debugpy-1.8.21-cp313-cp313-manylinux_2_34_x86_64.whl", hash = "sha256:ecbd158386c31ffe71d46f72d44d56e66331ab9b16cad649156d514368f23ab2", size = 3962096, upload-time = "2026-06-01T19:30:59.235Z" },
    { url = "https://files.pythonhosted.org/packages/c1/62/2c616337cf6ba7b07ebbc97f02c6c945a8e2f76b365e33ee809c32ee36d1/debugpy-1.8.21-cp313-cp313-win32.whl", hash = "sha256:2c2ae706dec41d99a9ca1f7ebc987a83e65578363be6f6b3ac9067504917fae1", size = 5336288, upload-time = "2026-06-01T19:31:00.79Z" },
    { url = "https://files.pythonhosted.org/packages/f8/99/9175103392f84c4b1bf7622888cdc68da07f0ff7d9e581266428f6776033/debugpy-1.8.21-cp313-cp313-win_amd64.whl", hash = "sha256:aa648733047443eb1d07682c4ef287d36a54507b643ffdf38b09a3ef002c72a0", size = 5376567, upload-time = "2026-06-01T19:31:02.56Z" },
    { url = "https://files.pythonhosted.org/packages/ce/3d/f4bbb323a548bfab2af3d6b4ffd9bf22636e55956a1285d317a1de643aad/debugpy-1.8.21-cp314-cp314-macosx_15_0_universal2.whl", hash = "sha256:9bb2a685287a2ac9b181cde89edcec64845cb51de7faaa75badb9a698bc24782", size = 2477209, upload-time = "2026-06-01T19:31:04.157Z" },
    { url = "https://files.pythonhosted.org/packages/8c/2d/6e7ec524984a1702777868de49a4c53202bddac2a432a76a093469587750/debugpy-1.8.21-cp314-cp314-manylinux_2_34_x86_64.whl", hash = "sha256:3d6922439bf33fd38a3e2c447869ebc7b97da5cd3d329ff1ef9bc06c4903437e", size = 3927115, upload-time = "2026-06-01T19:31:05.863Z" },
    { url = "https://files.pythonhosted.org/packages/97/47/d1aa6d64005a98a9144647d99306b419396f9ad7bf1d73c119e17a81fb4d/debugpy-1.8.21-cp314-cp314-win32.whl", hash = "sha256:15d4963bd5ffa48f0da0947fd06757fa7621945048a14ad7705431566d3c0e7c", size = 5336724, upload-time = "2026-06-01T19:31:07.711Z" },
    { url = "https://files.pythonhosted.org/packages/5f/67/b905b90d163af11878c1af8abafa4a25206335e112e284e413454543a6da/debugpy-1.8.21-cp314-cp314-win_amd64.whl", hash = "sha256:fe0744a12353406de0ae8ccff0d0a4a666f00801a3db8fd04e7a5f761cd520e8", size = 5373803, upload-time = "2026-06-01T19:31:09.469Z" },
    { url = "https://files.pythonhosted.org/packages/95/51/67e7cf11a53e40694f720457d5b3a1cdaaa3d5a9a633e482f225456b93ff/debugpy-1.8.21-py2.py3-none-any.whl", hash = "sha256:b1e37d333663c8851516a47364ef473da127f9caebe4417e6df6f5825a7e9a92", size = 5352888, upload-time = "2026-06-01T19:31:25.186Z" },
]

[[package]]
name = "epk-core"
version = "1.2.4"
source = { editable = "." }
dependencies = [
    { name = "matplotlib" },
    { name = "numpy", version = "2.4.6", source = { registry = "https://pypi.org/simple" }, marker = "python_full_version < '3.12'" },
    { name = "numpy", version = "2.5.2", source = { registry = "https://pypi.org/simple" }, marker = "python_full_version >= '3.12'" },
]

[package.optional-dependencies]
dev = [
    { name = "ipykernel" },
    { name = "ipywidgets" },
    { name = "nbclient" },
    { name = "nbformat" },
    { name = "pandas" },
    { name = "pytest" },
    { name = "pytest-cov" },
    { name = "pytest-xdist" },
    { name = "tornado" },
]
notebook = [
    { name = "ipykernel" },
    { name = "ipywidgets" },
    { name = "nbclient" },
    { name = "nbformat" },
    { name = "pandas" },
    { name = "tornado" },
]

[package.metadata]
requires-dist = [
    { name = "ipykernel", marker = "extra == 'dev'", specifier = ">=6.0.0" },
    { name = "ipykernel", marker = "extra == 'notebook'", specifier = ">=6.0.0" },
    { name = "ipywidgets", marker = "extra == 'dev'", specifier = ">=8.0.0" },
    { name = "ipywidgets", marker = "extra == 'notebook'", specifier = ">=8.0.0" },
    { name = "matplotlib", specifier = ">=3.7.0" },
    { name = "nbclient", marker = "extra == 'dev'", specifier = ">=0.8.0" },
    { name = "nbclient", marker = "extra == 'notebook'", specifier = ">=0.8.0" },
    { name = "nbformat", marker = "extra == 'dev'", specifier = ">=5.9.0" },
    { name = "nbformat", marker = "extra == 'notebook'", specifier = ">=5.9.0" },
    { name = "numpy", specifier = ">=1.24.0" },
    { name = "pandas", marker = "extra == 'dev'", specifier = ">=2.0.0" },
    { name = "pandas", marker = "extra == 'notebook'", specifier = ">=2.0.0" },
    { name = "pytest", marker = "extra == 'dev'", specifier = ">=7.0.0" },
    { name = "pytest-cov", marker = "extra == 'dev'", specifier = ">=4.0.0" },
    { name = "pytest-xdist", marker = "extra == 'dev'", specifier = ">=3.0.0" },
    { name = "tornado", marker = "extra == 'dev'", specifier = ">=6.6.1" },
    { name = "tornado", marker = "extra == 'notebook'", specifier = ">=6.6.1" },
]
provides-extras = ["dev", "notebook"]

[[package]]
name = "execnet"
version = "2.1.2"
source = { registry = "https://pypi.org/simple" }
sdist = { url = "https://files.pythonhosted.org/packages/bf/89/780e11f9588d9e7128a3f87788354c7946a9cbb1401ad38a48c4db9a4f07/execnet-2.1.2.tar.gz", hash = "sha256:63d83bfdd9a23e35b9c6a3261412324f964c2ec8dcd8d3c6916ee9373e0befcd", size = 166622, upload-time = "2025-11-12T09:56:37.75Z" }
wheels = [
    { url = "https://files.pythonhosted.org/packages/ab/84/02fc1827e8cdded4aa65baef11296a9bbe595c474f0d6d758af082d849fd/execnet-2.1.2-py3-none-any.whl", hash = "sha256:67fba928dd5a544b783f6056f449e5e3931a5c378b128bc18501f7ea79e296ec", size = 40708, upload-time = "2025-11-12T09:56:36.333Z" },
]

[[package]]
name = "executing"
version = "2.2.1"
source = { registry = "https://pypi.org/simple" }
sdist = { url = "https://files.pythonhosted.org/packages/cc/28/c14e053b6762b1044f34a13aab6859bbf40456d37d23aa286ac24cfd9a5d/executing-2.2.1.tar.gz", hash = "sha256:3632cc370565f6648cc328b32435bd120a1e4ebb20c77e3fdde9a13cd1e533c4", size = 1129488, upload-time = "2025-09-01T09:48:10.866Z" }
wheels = [
    { url = "https://files.pythonhosted.org/packages/c1/ea/53f2148663b321f21b5a606bd5f191517cf40b7072c0497d3c92c4a13b1e/executing-2.2.1-py2.py3-none-any.whl", hash = "sha256:760643d3452b4d777d295bb167ccc74c64a81df23fb5e08eff250c425a4b2017", size = 28317, upload-time = "2025-09-01T09:48:08.5Z" },
]

[[package]]
name = "fastjsonschema"
version = "2.22.2"
source = { registry = "https://pypi.org/simple" }
sdist = { url = "https://files.pythonhosted.org/packages/33/a4/9473c7c3b87009d9c1d74034e4a0f6a35ff0d42dd0f9866d0c3ec4e9217b/fastjsonschema-2.22.2.tar.gz", hash = "sha256:72064e12356a7d6ef02165be2946b9abadbdf238536e07eb587e3dbaa33099cf", size = 385171, upload-time = "2026-08-15T19:47:08.853Z" }
wheels = [
    { url = "https://files.pythonhosted.org/packages/49/82/2755c7c982086f00d4dab85bc120ec35045a9fc2191893a6ce79afe94443/fastjsonschema-2.22.2-py3-none-any.whl", hash = "sha256:0fb3915616adac85ccfdd737d26be1089845d2019819505b42d39888458f74d4", size = 27413, upload-time = "2026-08-15T19:47:04.406Z" },
]

[[package]]
name = "fonttools"
version = "4.64.0"
source = { registry = "https://pypi.org/simple" }
sdist = { url = "https://files.pythonhosted.org/packages/d4/41/0f072a712dc74496e03710e462a18a4cfd8a258ad055a4e22d28b43a7abd/fonttools-4.64.0.tar.gz", hash = "sha256:ecb2e59a7bc692fee64dda6010deb66222335693b30046f15cccf81233aa715f", size = 3664266, upload-time = "2026-08-31T15:44:33.685Z" }
wheels = [
    { url = "https://files.pythonhosted.org/packages/07/f7/a222d1e20d460a09d08fe0b612a6f373235168c6c3228ff6a913cc8ff9ea/fonttools-4.64.0-cp311-cp311-macosx_10_9_universal2.whl", hash = "sha256:dac25768be4c03a990c359f408cb7e8958ed0e93061e495b3642ce7909761205", size = 3087538, upload-time = "2026-08-31T15:42:26.68Z" },
    { url = "https://files.pythonhosted.org/packages/74/fd/571331ac2b9ea43403ba43f27f5b45427a13b5c559d4379c99f3f9437b59/fonttools-4.64.0-cp311-cp311-macosx_10_9_x86_64.whl", hash = "sha256:d652592c71683941b768306fa1c7c6ce1bb9b072505043feafe86305d71030b7", size = 2582847, upload-time = "2026-08-31T15:42:28.664Z" },
    { url = "https://files.pythonhosted.org/packages/dd/bc/583ad5e4d6fbc600b1d9eb3c2e8b4eac5ca1c204fa29e4ef0ff344d8aa60/fonttools-4.64.0-cp311-cp311-manylinux2014_aarch64.manylinux_2_17_aarch64.manylinux_2_28_aarch64.whl", hash = "sha256:801fd04899d72eab34f02ab78d0451525621b3bd589da9d2d480dfffe951b643", size = 5493826, upload-time = "2026-08-31T15:42:30.991Z" },
    { url = "https://files.pythonhosted.org/packages/f8/3d/4edf079bdb01791abe87753b7c8fdca4e8ec709276e7b030a1aa84a88a51/fonttools-4.64.0-cp311-cp311-manylinux2014_x86_64.manylinux_2_17_x86_64.whl", hash = "sha256:ff7aff4637fbf71394df139c63ccfe08a47aa4252d2f91224ddb3335c716c925", size = 5455609, upload-time = "2026-08-31T15:42:33.149Z" },
    { url = "https://files.pythonhosted.org/packages/7e/b6/e36ea109c8cfdb0f174c09d8464b4ddf6b446f97313118d69b6a28cd7189/fonttools-4.64.0-cp311-cp311-musllinux_1_2_aarch64.whl", hash = "sha256:f521d79d6acda4923b264805541696f452079db0952a5bb96f9ff742f50629ec", size = 5460840, upload-time = "2026-08-31T15:42:35.423Z" },
    { url = "https://files.pythonhosted.org/packages/6c/bf/0d8bb1fbb96c621c1da5f93e288bec8424802df10265e790dddc66626b1f/fonttools-4.64.0-cp311-cp311-musllinux_1_2_x86_64.whl", hash = "sha256:a0afa8bac675445dc0e2ba2891ecbedd9be89cb437afa94c823e0290cc2c4bc5", size = 5591341, upload-time = "2026-08-31T15:42:37.874Z" },
    { url = "https://files.pythonhosted.org/packages/e8/e1/6f8a1a01e5ed4408fdffb934c77ce65d978a2df6fd6eaaec5e6b864b10f5/fonttools-4.64.0-cp311-cp311-win32.whl", hash = "sha256:c3c1fb656063a2f762db5378ea8d38ad5f7836b4f3fb8c4652270ded43df2935", size = 2439647, upload-time = "2026-08-31T15:42:40.196Z" },
    { url = "https://files.pythonhosted.org/packages/21/41/b575f14a653911f33f17ef62bbeaa818c94bc7e694579cc9ddec6935d5b2/fonttools-4.64.0-cp311-cp311-win_amd64.whl", hash = "sha256:e63b63b8b5fdb8e29318dff2b15c5f852be46e972775b466f75b848f6eed4502", size = 2497436, upload-time = "2026-08-31T15:42:42.36Z" },
    { url = "https://files.pythonhosted.org/packages/82/23/4ea251977fef70ed14193785e1b2949355f1f5927dc0ef1dada675c0bbb2/fonttools-4.64.0-cp312-cp312-macosx_10_13_universal2.whl", hash = "sha256:9ecb2b206b5b2386f6968721a0770226b66bdd54adc4279bfff3ddf62873eed8", size = 3095501, upload-time = "2026-08-31T15:42:44.299Z" },
    { url = "https://files.pythonhosted.org/packages/c4/32/943e9034f49797e1a25dbbd60c8047ce0c38c3585c5d1b2db38ce64059c5/fonttools-4.64.0-cp312-cp312-macosx_10_13_x86_64.whl", hash = "sha256:a8c631303bb1fd7be3067c47536a30ff1fcb4846d6008c112bc52a03f7cd6965", size = 2583091, upload-time = "2026-08-31T15:42:46.57Z" },
    { url = "https://files.pythonhosted.org/packages/0a/4b/332cb3105d5d550cb5728e669151601c4f7698cbedafd134154eb806ef83/fonttools-4.64.0-cp312-cp312-manylinux2014_aarch64.manylinux_2_17_aarch64.manylinux_2_28_aarch64.whl", hash = "sha256:b2763e452b025ee8e990f0462e76052de9bb094ebc21d296f62c6dfe958886b4", size = 5423449, upload-time = "2026-08-31T15:42:48.615Z" },
    { url = "https://files.pythonhosted.org/packages/dc/8f/e5f2906ea833d362916c64a2f6b1922a07b19442744fd3cd89563f429bff/fonttools-4.64.0-cp312-cp312-manylinux2014_x86_64.manylinux_2_17_x86_64.whl", hash = "sha256:66a83f93579fb3493e458c4449d1d566a7b2a1c7b19915cd0fa3c9b8b5a8540b", size = 5400981, upload-time = "2026-08-31T15:42:50.862Z" },
    { url = "https://files.pythonhosted.org/packages/fe/46/1b325ebb20aef8bb05f803052ea65931d73638ae3e0d02a6658e3d14e0f8/fonttools-4.64.0-cp312-cp312-musllinux_1_2_aarch64.whl", hash = "sha256:cf67f96dc0bfe9607f5f2b734cedfbe2f6f995231adee4ccefa12872044d452d", size = 5359588, upload-time = "2026-08-31T15:42:53.341Z" },
    { url = "https://files.pythonhosted.org/packages/8c/d3/ac56fa880e01339aa6ad0bcb457cc30bb4d6c5ca79922e1bd650e4a3a396/fonttools-4.64.0-cp312-cp312-musllinux_1_2_x86_64.whl", hash = "sha256:6786bed88581e19bc4f28ea7a64ad531e8f54acf50327fddca942688824a60bd", size = 5520698, upload-time = "2026-08-31T15:42:55.919Z" },
    { url = "https://files.pythonhosted.org/packages/d7/40/1251fef04c308836a3a7db523703a7ca8ab010dc1e3b9a9bf08e0861c7a8/fonttools-4.64.0-cp312-cp312-win32.whl", hash = "sha256:da4c9bdeaf6b06c12d13d0addfc8ef15aa9695d26574a6dc10751258bef72f30", size = 2430689, upload-time = "2026-08-31T15:42:58.48Z" },
    { url = "https://files.pythonhosted.org/packages/6f/1c/ce0e89183c0235ff6cfbf0603d593023a5afa5333efb35ff569cc0be9ce2/fonttools-4.64.0-cp312-cp312-win_amd64.whl", hash = "sha256:06b6409b868494556a831ae33b2d9a090476c37516b38d70f45a9720b460d423", size = 2482071, upload-time = "2026-08-31T15:43:00.598Z" },
    { url = "https://files.pythonhosted.org/packages/44/7b/49b0054a79b9ed918c018e70e09b56eb5678ee8b44e59e126c79de4d8d73/fonttools-4.64.0-cp313-cp313-macosx_10_13_universal2.whl", hash = "sha256:9443eefff58aad558608f352092e1be6d278980e8c3b4e8621fcbfda97818500", size = 3092750, upload-time = "2026-08-31T15:43:02.705Z" },
    { url = "https://files.pythonhosted.org/packages/83/e2/08e73bd2f6e6248f071d3e9debe4c2b4cecda3a7dc057c56b44e255421c3/fonttools-4.64.0-cp313-cp313-macosx_10_13_x86_64.whl", hash = "sha256:09657817b75575822bcd6098ef0ebf0386f34430839ee53109e70fd40a7f6539", size = 2583001, upload-time = "2026-08-31T15:43:04.923Z" },
    { url = "https://files.pythonhosted.org/packages/2f/58/6dc0ff0963fc1e12f53bac59175617ec5927342ee7a4ffb871b44d56d81b/fonttools-4.64.0-cp313-cp313-manylinux2014_aarch64.manylinux_2_17_aarch64.manylinux_2_28_aarch64.whl", hash = "sha256:7d7995b906666037d7114c20a5566a372902747452af7d5bd4cd6bca8f1a2550", size = 5392765, upload-time = "2026-08-31T15:43:07.096Z" },
    { url = "https://files.pythonhosted.org/packages/7a/dd/4d3911049680da7b3aecf97cb5094e3a05554f5d94829358fc7664640456/fonttools-4.64.0-cp313-cp313-manylinux2014_x86_64.manylinux_2_17_x86_64.whl", hash = "sha256:2c42237b7e8c6813643e57d3efed3be094d4c06339dc2166b626e2cc5c12ee93", size = 5373969, upload-time = "2026-08-31T15:43:09.617Z" },
    { url = "https://files.pythonhosted.org/packages/48/0a/a2cf94121fd3ca9166bdb4863f71d6db32a5606b223c81e2ba99832a0612/fonttools-4.64.0-cp313-cp313-musllinux_1_2_aarch64.whl", hash = "sha256:498f02ea92c9ca18c0f9c581ea93184a9d56c25b0af14189b0767adaf34235d8", size = 5333854, upload-time = "2026-08-31T15:43:11.985Z" },
    { url = "https://files.pythonhosted.org/packages/44/e2/632f4a8b94e6d7eea41e6d82f0ed337f64f5fb96f9910e2ac6b1689910e2/fonttools-4.64.0-cp313-cp313-musllinux_1_2_x86_64.whl", hash = "sha256:8252f20108e557532f91d7d6dd9af87c16ed6fa930f65516aa480fa2cfed3363", size = 5492828, upload-time = "2026-08-31T15:43:14.288Z" },
    { url = "https://files.pythonhosted.org/packages/ff/25/7fee1978fdedc1a2d978b76dddbea88785416f5774e7222327b867712d71/fonttools-4.64.0-cp313-cp313-win32.whl", hash = "sha256:45e3ecc3888f1637094fd75cd8fc727f3a4b06d1ddf89181126c071e244fd2a5", size = 2429011, upload-time = "2026-08-31T15:43:16.463Z" },
    { url = "https://files.pythonhosted.org/packages/dd/ed/bb1c217c9e1fbfa59f42b266af57df937a703882a73e59a309773752228f/fonttools-4.64.0-cp313-cp313-win_amd64.whl", hash = "sha256:e4812f71c39d77ec5041348dafa400532adf7bf8f1fffa9aa6495fce5876d7b8", size = 2480199, upload-time = "2026-08-31T15:43:18.774Z" },
    { url = "https://files.pythonhosted.org/packages/a0/0a/59b9074b8ab165cc28d3e08bcf7a8eff8e1dc5932a5a41c87b15952fa3af/fonttools-4.64.0-cp314-cp314-macosx_10_15_universal2.whl", hash = "sha256:6f1ce9ef9a1b13098efdc2e43a2ed96d9851bbde7b31c652a87552c4efe9b422", size = 3096790, upload-time = "2026-08-31T15:43:21.125Z" },
    { url = "https://files.pythonhosted.org/packages/17/39/af1077a36feefe79f36d67d75aee637a96673c0a74eeb2c6f24266f5a20b/fonttools-4.64.0-cp314-cp314-macosx_10_15_x86_64.whl", hash = "sha256:83cc48d1411d2ff388dab99973dca81172cc9ceae9c9799da9548d494cfb38cb", size = 2584288, upload-time = "2026-08-31T15:43:23.148Z" },
    { url = "https://files.pythonhosted.org/packages/00/c4/1ea58af0eb78264d28e5871bba0810bf0943cd93d641fdeae92553ad3410/fonttools-4.64.0-cp314-cp314-manylinux2014_aarch64.manylinux_2_17_aarch64.manylinux_2_28_aarch64.whl", hash = "sha256:e412767d1c9765cf1b82f7b00f1686c6ca5809ebb77af363b3f9f2325a465c01", size = 5378061, upload-time = "2026-08-31T15:43:25.193Z" },
    { url = "https://files.pythonhosted.org/packages/93/99/5c7e36d770407b66f7fc8378d2bb47f1530d083d8b9247ff011ec9b4dd70/fonttools-4.64.0-cp314-cp314-manylinux2014_x86_64.manylinux_2_17_x86_64.whl", hash = "sha256:b4a7af455ffed980925bc0ebf5b8d6239e6c3e797d9d755b6db192fb3080d614", size = 5319458, upload-time = "2026-08-31T15:43:27.696Z" },
    { url = "https://files.pythonhosted.org/packages/a8/09/89e8d600e92723309d4ddd3944c4ca565197a5df0236ae4115ccbe797375/fonttools-4.64.0-cp314-cp314-musllinux_1_2_aarch64.whl", hash = "sha256:398b14f89ca950b288bd290875f07e4e10685644fa4ac668546fb107b1ada4d4", size = 5316656, upload-time = "2026-08-31T15:43:29.842Z" },
    { url = "https://files.pythonhosted.org/packages/0e/b3/56719ab37e1592ceac89724574146622bedec036a207be80f3c7b1c14cbe/fonttools-4.64.0-cp314-cp314-musllinux_1_2_x86_64.whl", hash = "sha256:dc96150f99e05a317cb1f042b92c4cf8bc93cdb1f9f85717322e202ecdf2e505", size = 5448380, upload-time = "2026-08-31T15:43:32.311Z" },
    { url = "https://files.pythonhosted.org/packages/3b/b0/15951b7e3006073f3260da4f8983732d18903905cfe26daa5138a0bbf682/fonttools-4.64.0-cp314-cp314-win32.whl", hash = "sha256:1c3661324f3f0fa4539a32288a3e0711a5f3ccf020036e760bb558ae9811a16f", size = 2432778, upload-time = "2026-08-31T15:43:34.421Z" },
    { url = "https://files.pythonhosted.org/packages/8e/f3/0c97402b29411f4f6d31b32f2af5b4bcd5babe5a93c64558a8fd3654f140/fonttools-4.64.0-cp314-cp314-win_amd64.whl", hash = "sha256:043f6c572bf236f2a76e762c25f841daea11e8fc03e78088d7be66e0c5b4e4c0", size = 2485394, upload-time = "2026-08-31T15:43:36.506Z" },
    { url = "https://files.pythonhosted.org/packages/00/da/82192c7bee5314f04129a068dddae11082a63295d4e3b5ce08657de96608/fonttools-4.64.0-cp314-cp314t-macosx_10_15_universal2.whl", hash = "sha256:4691a122b8c1d0d82d6e7510ce59d5c42146518240274b53e912e255573924f7", size = 3170118, upload-time = "2026-08-31T15:43:38.579Z" },
    { url = "https://files.pythonhosted.org/packages/42/2d/0b4f608d754f625fecc7d94b3b26af6f65f6ab4527b386bb0c6141cdd9ea/fonttools-4.64.0-cp314-cp314t-macosx_10_15_x86_64.whl", hash = "sha256:3200180abc69639483cf54a17cca2e13c31ede5f665979ea0a9c829d093f372f", size = 2617333, upload-time = "2026-08-31T15:43:40.934Z" },
    { url = "https://files.pythonhosted.org/packages/5e/df/9f7448c38dea05458acfee81c443b14ef97d6d66c636af053d41cf8a32dd/fonttools-4.64.0-cp314-cp314t-manylinux2014_aarch64.manylinux_2_17_aarch64.manylinux_2_28_aarch64.whl", hash = "sha256:53eee22af5b5a305c1ee2652955ed46b148e881456fcec1e7f0eb27f642f6bb4", size = 5542345, upload-time = "2026-08-31T15:43:43.114Z" },
    { url = "https://files.pythonhosted.org/packages/b1/e8/cbf4a81e8be322bc4bee4ba31cd33a7b6336ef8030fa13b53b3e9c09fbf9/fonttools-4.64.0-cp314-cp314t-manylinux2014_x86_64.manylinux_2_17_x86_64.whl", hash = "sha256:08f172961e11f4eb4f80f2f20049e09b0ea8e044fa6d456fed8346eb8588f360", size = 5349981, upload-time = "2026-08-31T15:43:45.363Z" },
    { url = "https://files.pythonhosted.org/packages/d8/dc/106fd9e93e962dbb60482d30c0913af3d108f5762429dfe93265a850bdc5/fonttools-4.64.0-cp314-cp314t-musllinux_1_2_aarch64.whl", hash = "sha256:6eae4376adb104c2acfa76fd9ea0cb12b572ca1d70eceac709871f638ff76e93", size = 5409249, upload-time = "2026-08-31T15:43:47.817Z" },
    { url = "https://files.pythonhosted.org/packages/b0/2d/c7be990abf74c9c5c5367ae3dc65953ffce49fe00f62abd129cf725a2397/fonttools-4.64.0-cp314-cp314t-musllinux_1_2_x86_64.whl", hash = "sha256:2730946ca8f12c356bd98eb9b2b095c8e761ed05bed5afb0d5b380cebe4f6370", size = 5443781, upload-time = "2026-08-31T15:43:49.909Z" },
    { url = "https://files.pythonhosted.org/packages/9b/cc/bffec3dccb9e3f4f6097a2baedaef5a8dec2cb816522ee163e4bb7f54b44/fonttools-4.64.0-cp314-cp314t-win32.whl", hash = "sha256:d30c966bea2deffa19c738c81776f7182da5ccabd97e666bae4f3d6ba87341d9", size = 2466542, upload-time = "2026-08-31T15:43:52.088Z" },
    { url = "https://files.pythonhosted.org/packages/96/49/e31f97dfc94e0648999f04bfccb37a97062d978f87df60654f496942c89f/fonttools-4.64.0-cp314-cp314t-win_amd64.whl", hash = "sha256:917fd520bb60809d83c14d43cfe48d5ad2516abaf2c073d65a431800dade2d29", size = 2516703, upload-time = "2026-08-31T15:43:53.954Z" },
    { url = "https://files.pythonhosted.org/packages/fe/ec/e39b9e56db7dcc859983caa24cf2a36209dd71f6cc8ddbbf00d7342d7988/fonttools-4.64.0-cp315-cp315-macosx_10_15_universal2.whl", hash = "sha256:8dd18fdff0ac9759b8d67a714730abee07b2312e3656c20ba5affb0107094762", size = 3091150, upload-time = "2026-08-31T15:43:56.309Z" },
    { url = "https://files.pythonhosted.org/packages/a8/e1/3e6a409d6f99efb66c2f6d0a71986432ff9cc9aca0df9ff4a8bed1d850f6/fonttools-4.64.0-cp315-cp315-macosx_10_15_x86_64.whl", hash = "sha256:5af87d1a6d247d7467ee082ae977a5443b2c45f8cd4d59375b6daa38d523c2de", size = 2582833, upload-time = "2026-08-31T15:43:58.348Z" },
    { url = "https://files.pythonhosted.org/packages/91/7e/e8aec0e6eaf93267450535c1be9c9ae63e1d9c49659c2ffdb52c19982114/fonttools-4.64.0-cp315-cp315-manylinux2014_aarch64.manylinux_2_17_aarch64.manylinux_2_28_aarch64.whl", hash = "sha256:769fb64412ca237547ca73f111a64252d9e32c9d938bed51ed537bc9146a8f54", size = 5375327, upload-time = "2026-08-31T15:44:00.417Z" },
    { url = "https://files.pythonhosted.org/packages/61/d1/fa9ce5c1c3c0ef858a2cbe5632e9b6b137deca010b28d5d9a677e4aa89a7/fonttools-4.64.0-cp315-cp315-manylinux2014_x86_64.manylinux_2_17_x86_64.whl", hash = "sha256:e662f874ab2c7da9861584db44a13573e0936df087215f63013138f6e5eba083", size = 5338647, upload-time = "2026-08-31T15:44:02.62Z" },
    { url = "https://files.pythonhosted.org/packages/0d/13/e4d4fa3c166f7f5a8f9b6403ad9dcb3887cd05f8b9d2638bd2b43d2889ef/fonttools-4.64.0-cp315-cp315-musllinux_1_2_aarch64.whl", hash = "sha256:2524a26f8fdb9051b0d778d052f5d238285ca9f91a7dc004514c7d6cf38d35f4", size = 5313557, upload-time = "2026-08-31T15:44:05.037Z" },
    { url = "https://files.pythonhosted.org/packages/91/c8/5a352d69608ea7606f677080ede971090fc7340b9f143c0b4fa00cfbf63e/fonttools-4.64.0-cp315-cp315-musllinux_1_2_x86_64.whl", hash = "sha256:1e4e84b47839d35be24dbf476845a34f2ccf99707b66df125c1c414d3e86d25d", size = 5462363, upload-time = "2026-08-31T15:44:07.13Z" },
    { url = "https://files.pythonhosted.org/packages/4b/f1/b15b845f66b559a24a9c40859391bbd3048af3ac0fd04e45b57dca11c4c7/fonttools-4.64.0-cp315-cp315-win32.whl", hash = "sha256:be084d19a3ac0c8b2aba696680642d703118d3b1f18cf83f5b7dbaf0ffc62ab6", size = 2431682, upload-time = "2026-08-31T15:44:09.293Z" },
    { url = "https://files.pythonhosted.org/packages/c6/b2/909beff0d2e2e1adac896e36cff7f9d76fd154bcd57e303d8f09aee8f72b/fonttools-4.64.0-cp315-cp315-win_amd64.whl", hash = "sha256:de8acaa5f4160f537a3cf41b031171d51004b9f4aebfa6c194f18dffa9533d03", size = 2484393, upload-time = "2026-08-31T15:44:11.117Z" },
    { url = "https://files.pythonhosted.org/packages/40/47/06a51becf651cc071daa88e18ecb9f45ace9e3a570d8191ed8b3cae353fa/fonttools-4.64.0-cp315-cp315t-macosx_10_15_universal2.whl", hash = "sha256:5b90ad6637237b636d15c9ae8b7c4a7a1c194f33def378677e468c13fd4542f8", size = 3162235, upload-time = "2026-08-31T15:44:13.182Z" },
    { url = "https://files.pythonhosted.org/packages/dd/96/8b3faf58fd7ec3bb11943126658ad15b3f385068b23248deffccf2327ac1/fonttools-4.64.0-cp315-cp315t-macosx_10_15_x86_64.whl", hash = "sha256:fa75c7970bc6bca340cc6e20f20f069201bfcb50094c31a536fd99724d1d01ca", size = 2613507, upload-time = "2026-08-31T15:44:15.123Z" },
    { url = "https://files.pythonhosted.org/packages/bb/3a/223d1437e72d79f1549be7bafb3cc08f397e1d9c354a241a8ec8573b7d33/fonttools-4.64.0-cp315-cp315t-manylinux2014_aarch64.manylinux_2_17_aarch64.manylinux_2_28_aarch64.whl", hash = "sha256:236e59bc7e2a63557a4d7b013f9cb9e28d9aebc45bc09f85e545e6bf091db626", size = 5518005, upload-time = "2026-08-31T15:44:17.359Z" },
    { url = "https://files.pythonhosted.org/packages/9d/9f/6f1a4b40ae533b9e907b7e627e397be632d0d9fd6f6be7756cf458870279/fonttools-4.64.0-cp315-cp315t-manylinux2014_x86_64.manylinux_2_17_x86_64.whl", hash = "sha256:a515f664cad988f2295056833a59f62220bc3e46afdaffe389a29060f6712355", size = 5341654, upload-time = "2026-08-31T15:44:19.869Z" },
    { url = "https://files.pythonhosted.org/packages/52/f6/9ca30ba98730a22b527bcc1e02034f0b13b3be2ede764bb0fe8b8e0408d6/fonttools-4.64.0-cp315-cp315t-musllinux_1_2_aarch64.whl", hash = "sha256:5bfdaada437e7730c17d366bd7bb8c4a16639963ddbfc1b2f302a68a17a290e7", size = 5385994, upload-time = "2026-08-31T15:44:21.979Z" },
    { url = "https://files.pythonhosted.org/packages/09/27/baf1b61bff983bfec72cbb7b32162c4b68d76dc824aaaa48a1c26fa10b6b/fonttools-4.64.0-cp315-cp315t-musllinux_1_2_x86_64.whl", hash = "sha256:c60be0aed97a32c6ba8cee21f0d0477136e495451bd97910f589ac892db120d4", size = 5432407, upload-time = "2026-08-31T15:44:24.469Z" },
    { url = "https://files.pythonhosted.org/packages/21/ff/2eab37d43f2e2ccc0993959d8f2605d9a68470082c592684ac98611ee70a/fonttools-4.64.0-cp315-cp315t-win32.whl", hash = "sha256:f8669ce37851b597d3435b91fefa51139e58d506ca449ca0e5bb68c63b8b6d2b", size = 2463614, upload-time = "2026-08-31T15:44:27.198Z" },
    { url = "https://files.pythonhosted.org/packages/dc/8d/8bdff3ea656592197c8ef5062774221885468ffa01d8b0dc782dae23a83a/fonttools-4.64.0-cp315-cp315t-win_amd64.whl", hash = "sha256:89356c0793b474af7e49ec90d39fb2363e2341516a90460e38231df5ebe8acd5", size = 2512422, upload-time = "2026-08-31T15:44:29.478Z" },
    { url = "https://files.pythonhosted.org/packages/82/f8/7188153c4b265c899cd035de6a062677d51f67118a4ba640902bd9683e90/fonttools-4.64.0-py3-none-any.whl", hash = "sha256:4a05783ff54ce4c7a28f18e5772efdf63c219374bd9ffc55452182e1cef8be60", size = 1195327, upload-time = "2026-08-31T15:44:31.741Z" },
]

[[package]]
name = "iniconfig"
version = "2.3.0"
source = { registry = "https://pypi.org/simple" }
sdist = { url = "https://files.pythonhosted.org/packages/72/34/14ca021ce8e5dfedc35312d08ba8bf51fdd999c576889fc2c24cb97f4f10/iniconfig-2.3.0.tar.gz", hash = "sha256:c76315c77db068650d49c5b56314774a7804df16fee4402c1f19d6d15d8c4730", size = 20503, upload-time = "2025-10-18T21:55:43.219Z" }
wheels = [
    { url = "https://files.pythonhosted.org/packages/cb/b1/3846dd7f199d53cb17f49cba7e651e9ce294d8497c8c150530ed11865bb8/iniconfig-2.3.0-py3-none-any.whl", hash = "sha256:f631c04d2c48c52b84d0d0549c99ff3859c98df65b3101406327ecc7d53fbf12", size = 7484, upload-time = "2025-10-18T21:55:41.639Z" },
]

[[package]]
name = "ipykernel"
version = "7.3.0"
source = { registry = "https://pypi.org/simple" }
dependencies = [
    { name = "appnope", marker = "sys_platform == 'darwin'" },
    { name = "comm" },
    { name = "debugpy" },
    { name = "ipython" },
    { name = "jupyter-client" },
    { name = "jupyter-core" },
    { name = "matplotlib-inline" },
    { name = "nest-asyncio2" },
    { name = "packaging" },
    { name = "psutil" },
    { name = "pyzmq" },
    { name = "tornado" },
    { name = "traitlets" },
]
sdist = { url = "https://files.pythonhosted.org/packages/3d/c4/e4a38f579de4225a561305666f7541cdabb30075def2aa1ac17bd73c1fb5/ipykernel-7.3.0.tar.gz", hash = "sha256:9acaaaf97d16355166e4085afe9d225bfbdf2b7ef520f9df3be8f2b248275e09", size = 184899, upload-time = "2026-06-10T08:41:25.481Z" }
wheels = [
    { url = "https://files.pythonhosted.org/packages/3d/02/77b271f5dc58bfbc0b577c877b2365d1ffea2afe66a80c13f2312820348c/ipykernel-7.3.0-py3-none-any.whl", hash = "sha256:897eb64da762549ef610698fca5e9675195ec6ac8ec7f19d81ce1ca20c876057", size = 120583, upload-time = "2026-06-10T08:41:23.648Z" },
]

[[package]]
name = "ipython"
version = "9.17.1"
source = { registry = "https://pypi.org/simple" }
dependencies = [
    { name = "colorama", marker = "sys_platform == 'win32'" },
    { name = "ipython-pygments-lexers" },
    { name = "jedi" },
    { name = "matplotlib-inline" },
    { name = "pexpect", marker = "sys_platform != 'emscripten' and sys_platform != 'win32'" },
    { name = "prompt-toolkit" },
    { name = "psutil", marker = "sys_platform != 'cygwin' and sys_platform != 'emscripten'" },
    { name = "pygments" },
    { name = "stack-data" },
    { name = "traitlets" },
    { name = "typing-extensions", marker = "python_full_version < '3.12'" },
]
sdist = { url = "https://files.pythonhosted.org/packages/b9/32/99451b1283ec5d92ad77073f12e1c667dc10775384d8f15c2914207149dd/ipython-9.17.1.tar.gz", hash = "sha256:8919be8c27f20a6f4423145028063f6637b42a03ce57665bb12015ee1f073529", size = 4539289, upload-time = "2026-09-01T08:29:32.6Z" }
wheels = [
    { url = "https://files.pythonhosted.org/packages/2d/1e/65b59cf518c106aa755e7f7da3099027738687a862ec785060702a481320/ipython-9.17.1-py3-none-any.whl", hash = "sha256:6d1645743cfd1a07eb695d85aa2b5fa66721f8cbae9431d4049f7084bbf06509", size = 639038, upload-time = "2026-09-01T08:29:30.673Z" },
]

[[package]]
name = "ipython-pygments-lexers"
version = "1.1.1"
source = { registry = "https://pypi.org/simple" }
dependencies = [
    { name = "pygments" },
]
sdist = { url = "https://files.pythonhosted.org/packages/ef/4c/5dd1d8af08107f88c7f741ead7a40854b8ac24ddf9ae850afbcf698aa552/ipython_pygments_lexers-1.1.1.tar.gz", hash = "sha256:09c0138009e56b6854f9535736f4171d855c8c08a563a0dcd8022f78355c7e81", size = 8393, upload-time = "2025-01-17T11:24:34.505Z" }
wheels = [
    { url = "https://files.pythonhosted.org/packages/d9/33/1f075bf72b0b747cb3288d011319aaf64083cf2efef8354174e3ed4540e2/ipython_pygments_lexers-1.1.1-py3-none-any.whl", hash = "sha256:a9462224a505ade19a605f71f8fa63c2048833ce50abc86768a0d81d876dc81c", size = 8074, upload-time = "2025-01-17T11:24:33.271Z" },
]

[[package]]
name = "ipywidgets"
version = "8.1.9"
source = { registry = "https://pypi.org/simple" }
dependencies = [
    { name = "comm" },
    { name = "ipython" },
    { name = "jupyterlab-widgets" },
    { name = "traitlets" },
    { name = "widgetsnbextension" },
]
sdist = { url = "https://files.pythonhosted.org/packages/c9/7c/6db60eddf38547353b06d57941f5eee22a990640ce30479fd71a810507f2/ipywidgets-8.1.9.tar.gz", hash = "sha256:bcccba38a6ec3253f7a39c943cea5b9ad01999ce071396171adbc51c6a6a8613", size = 117252, upload-time = "2026-08-18T08:54:24.123Z" }
wheels = [
    { url = "https://files.pythonhosted.org/packages/c3/55/298e9b3b864a198234997e87a1471c1b17d7f3546ace6d18fb5cf1ce24b2/ipywidgets-8.1.9-py3-none-any.whl", hash = "sha256:f2b8cbcaae10252b809fbe4d7470db75c09b769a32cbf816d20e5ca6d3c5a79d", size = 140101, upload-time = "2026-08-18T08:54:22.339Z" },
]

[[package]]
name = "jedi"
version = "0.20.0"
source = { registry = "https://pypi.org/simple" }
dependencies = [
    { name = "parso" },
]
sdist = { url = "https://files.pythonhosted.org/packages/46/b7/a3635f6a2d7cf5b5dd98064fc1d5fbbafcb25477bcea204a3a92145d158b/jedi-0.20.0.tar.gz", hash = "sha256:c3f4ccbd276696f4b19c54618d4fb18f9fc24b0aef02acf704b23f487daa1011", size = 3119416, upload-time = "2026-05-01T23:38:47.814Z" }
wheels = [
    { url = "https://files.pythonhosted.org/packages/9a/93/242e2eab5fe682ffcb8b0084bde703a41d51e17ee0f3a31ff0d9d813620a/jedi-0.20.0-py2.py3-none-any.whl", hash = "sha256:7bdd9c2634f56713299976f4cbd59cb3fa92165cc5e05ea811fb253480728b67", size = 4884812, upload-time = "2026-05-01T23:38:43.919Z" },
]

[[package]]
name = "jsonschema"
version = "4.26.0"
source = { registry = "https://pypi.org/simple" }
dependencies = [
    { name = "attrs" },
    { name = "jsonschema-specifications" },
    { name = "referencing" },
    { name = "rpds-py" },
]
sdist = { url = "https://files.pythonhosted.org/packages/b3/fc/e067678238fa451312d4c62bf6e6cf5ec56375422aee02f9cb5f909b3047/jsonschema-4.26.0.tar.gz", hash = "sha256:0c26707e2efad8aa1bfc5b7ce170f3fccc2e4918ff85989ba9ffa9facb2be326", size = 366583, upload-time = "2026-01-07T13:41:07.246Z" }
wheels = [
    { url = "https://files.pythonhosted.org/packages/69/90/f63fb5873511e014207a475e2bb4e8b2e570d655b00ac19a9a0ca0a385ee/jsonschema-4.26.0-py3-none-any.whl", hash = "sha256:d489f15263b8d200f8387e64b4c3a75f06629559fb73deb8fdfb525f2dab50ce", size = 90630, upload-time = "2026-01-07T13:41:05.306Z" },
]

[[package]]
name = "jsonschema-specifications"
version = "2025.9.1"
source = { registry = "https://pypi.org/simple" }
dependencies = [
    { name = "referencing" },
]
sdist = { url = "https://files.pythonhosted.org/packages/19/74/a633ee74eb36c44aa6d1095e7cc5569bebf04342ee146178e2d36600708b/jsonschema_specifications-2025.9.1.tar.gz", hash = "sha256:b540987f239e745613c7a9176f3edb72b832a4ac465cf02712288397832b5e8d", size = 32855, upload-time = "2025-09-08T01:34:59.186Z" }
wheels = [
    { url = "https://files.pythonhosted.org/packages/41/45/1a4ed80516f02155c51f51e8cedb3c1902296743db0bbc66608a0db2814f/jsonschema_specifications-2025.9.1-py3-none-any.whl", hash = "sha256:98802fee3a11ee76ecaca44429fda8a41bff98b00a0f2838151b113f210cc6fe", size = 18437, upload-time = "2025-09-08T01:34:57.871Z" },
]

[[package]]
name = "jupyter-client"
version = "8.10.0"
source = { registry = "https://pypi.org/simple" }
dependencies = [
    { name = "jupyter-core" },
    { name = "python-dateutil" },
    { name = "pyzmq" },
    { name = "tornado" },
    { name = "traitlets" },
    { name = "typing-extensions" },
]
sdist = { url = "https://files.pythonhosted.org/packages/c5/2a/906772148a06e48885039e0250c340b770a55bbf37b08d6ee0449df369c3/jupyter_client-8.10.0.tar.gz", hash = "sha256:9f7116294dca55f1785be880057d44544db9b1567718d92cb33c58886afb9497", size = 360653, upload-time = "2026-08-28T12:17:10.854Z" }
wheels = [
    { url = "https://files.pythonhosted.org/packages/0f/88/7c548de1f6c2ade7c931a3282da73f9274fa6a1531091be682f89c85efb9/jupyter_client-8.10.0-py3-none-any.whl", hash = "sha256:5f73f24f22fa25192cfff6b23c051932a2473a797b05734aff495b392103e14e", size = 110184, upload-time = "2026-08-28T12:17:09.028Z" },
]

[[package]]
name = "jupyter-core"
version = "5.9.1"
source = { registry = "https://pypi.org/simple" }
dependencies = [
    { name = "platformdirs" },
    { name = "traitlets" },
]
sdist = { url = "https://files.pythonhosted.org/packages/02/49/9d1284d0dc65e2c757b74c6687b6d319b02f822ad039e5c512df9194d9dd/jupyter_core-5.9.1.tar.gz", hash = "sha256:4d09aaff303b9566c3ce657f580bd089ff5c91f5f89cf7d8846c3cdf465b5508", size = 89814, upload-time = "2025-10-16T19:19:18.444Z" }
wheels = [
    { url = "https://files.pythonhosted.org/packages/e7/e7/80988e32bf6f73919a113473a604f5a8f09094de312b9d52b79c2df7612b/jupyter_core-5.9.1-py3-none-any.whl", hash = "sha256:ebf87fdc6073d142e114c72c9e29a9d7ca03fad818c5d300ce2adc1fb0743407", size = 29032, upload-time = "2025-10-16T19:19:16.783Z" },
]

[[package]]
name = "jupyterlab-widgets"
version = "3.0.17"
source = { registry = "https://pypi.org/simple" }
sdist = { url = "https://files.pythonhosted.org/packages/21/8b/e739cf9066ad5037a2d4b0a403f06da374fdccb9748221661c8b492d3dbc/jupyterlab_widgets-3.0.17.tar.gz", hash = "sha256:6e61fe21ca8a66039180a5cc52a433e07279d2fee79c8be963e00d55193f17a8", size = 213919, upload-time = "2026-08-18T08:52:17.511Z" }
wheels = [
    { url = "https://files.pythonhosted.org/packages/33/ef/6d27fc118f58cb24886da413545a7efb0853d405fddbfd8b2d9ac09fbed4/jupyterlab_widgets-3.0.17-py3-none-any.whl", hash = "sha256:40ac1e9955acf116c4d995d9bfa082d86ad9ec6d91c4f134827cf5e0a5eb75e0", size = 217292, upload-time = "2026-08-18T08:52:15.47Z" },
]

[[package]]
name = "kiwisolver"
version = "1.5.1"
source = { registry = "https://pypi.org/simple" }
sdist = { url = "https://files.pythonhosted.org/packages/ba/07/bd78e6a8fae171ea041ef5bba3ed21a003522fa088834b069b1909981f30/kiwisolver-1.5.1.tar.gz", hash = "sha256:f1303ef2eec81262a4b708c3e858afe58d7c75ad91c1c05266eda7673369859a", size = 104395, upload-time = "2026-08-28T10:28:27.153Z" }
wheels = [
    { url = "https://files.pythonhosted.org/packages/94/7b/2de6908edc668427c149af5f93112e931f87e1fa4cab80bac32c5844dccc/kiwisolver-1.5.1-cp311-cp311-macosx_10_9_universal2.whl", hash = "sha256:b3d78f7bb2b9d9a30345be1474b9aaa8685430b54afb51ba3639b5c6c11e9ed6", size = 123364, upload-time = "2026-08-28T10:25:04.359Z" },
    { url = "https://files.pythonhosted.org/packages/8a/24/e70914415c77c97be7e22c80a0740869cb7428768cc380fdcdf6703e7084/kiwisolver-1.5.1-cp311-cp311-macosx_10_9_x86_64.whl", hash = "sha256:5025e36fb4fb275cef0a4e30dbb11cb4ae61d1c83deb90189cb5d7e4cafd6b55", size = 66558, upload-time = "2026-08-28T10:25:05.506Z" },
    { url = "https://files.pythonhosted.org/packages/e8/2b/8b08b11833db4d475b8ef1f36174f8d8a7abd31bedd7e794be78e8814b48/kiwisolver-1.5.1-cp311-cp311-macosx_11_0_arm64.whl", hash = "sha256:dc1a26b8e53395a01c2c611e58602fa47461f136fba7cd5542e6db6d64be1839", size = 64071, upload-time = "2026-08-28T10:25:06.7Z" },
    { url = "https://files.pythonhosted.org/packages/89/00/05c2d0369ac322d22d5c05f84b5c4a6856fa6207fbae42869108a28f0383/kiwisolver-1.5.1-cp311-cp311-manylinux2014_x86_64.manylinux_2_17_x86_64.whl", hash = "sha256:95a02752aa032eef4aed01cda6d9b687c669bd0396bf4519eef8bba22a286720", size = 1438206, upload-time = "2026-08-28T10:25:08.254Z" },
    { url = "https://files.pythonhosted.org/packages/c0/05/c941a139f27438c1910d630fdc3ccfdab7c8407c72052299ead12ece086e/kiwisolver-1.5.1-cp311-cp311-manylinux_2_24_aarch64.manylinux_2_28_aarch64.whl", hash = "sha256:719a35fa1156db3640555f95ebb94f60a444e64d1c69626b0edef5df78eba225", size = 1248975, upload-time = "2026-08-28T10:25:10.053Z" },
    { url = "https://files.pythonhosted.org/packages/58/a1/2669ee5512e39b9d4de25faacaedf788c957f93730c5f7c63993ec4f5933/kiwisolver-1.5.1-cp311-cp311-manylinux_2_24_ppc64le.manylinux_2_28_ppc64le.whl", hash = "sha256:febcce10f2bcdbb80b4ea919238a6a4ac13dbc4c7cadbe8d5d75c3682f8b5404", size = 1266301, upload-time = "2026-08-28T10:25:11.754Z" },
    { url = "https://files.pythonhosted.org/packages/28/b8/353f52f2c7f861a9e90cd2e8f90f85b3ad03060835f823e08298d094c463/kiwisolver-1.5.1-cp311-cp311-manylinux_2_24_s390x.manylinux_2_28_s390x.whl", hash = "sha256:1d852545c4d0e35a72728d072cbaa59e2fa7dd84bdf01e068d670dd0ceb58eb6", size = 1319708, upload-time = "2026-08-28T10:25:13.559Z" },
    { url = "https://files.pythonhosted.org/packages/21/0e/14b83200eadc2c1d63b76bac01c1813bf072aecf567429f303e00b70258e/kiwisolver-1.5.1-cp311-cp311-manylinux_2_39_riscv64.whl", hash = "sha256:2e10ae1bba1899188b33557c10d73affcc12033edd18adddb57d209039976a4c", size = 971720, upload-time = "2026-08-28T10:25:14.934Z" },
    { url = "https://files.pythonhosted.org/packages/86/91/9d43d84d23b1cbff72a142d387ead1ea03db0cba8ff86ed5335addad3cc9/kiwisolver-1.5.1-cp311-cp311-musllinux_1_2_aarch64.whl", hash = "sha256:b69602970994a2ed8bbfa78c2f0394a7435226c6040489702d9f0a0ad0c07052", size = 2200119, upload-time = "2026-08-28T10:25:16.636Z" },
    { url = "https://files.pythonhosted.org/packages/ff/7c/f2bd9616f27ffb5e17cecc0baa5d0bbcee7e55aeddc0ccc871d69e2fc3ee/kiwisolver-1.5.1-cp311-cp311-musllinux_1_2_ppc64le.whl", hash = "sha256:d50de98e8d807dc31822fff96f50293163a62418eb65487a21b42713d72ed0b7", size = 2295005, upload-time = "2026-08-28T10:25:18.374Z" },
    { url = "https://files.pythonhosted.org/packages/ba/17/ee671b72bf8f46a08379d4392c65582541759a542428197562f2898294ad/kiwisolver-1.5.1-cp311-cp311-musllinux_1_2_riscv64.whl", hash = "sha256:3221f78211074f561c44ca42eac0619828171bec15a2c4cf6f7747d07df76e8e", size = 1960982, upload-time = "2026-08-28T10:25:19.893Z" },
    { url = "https://files.pythonhosted.org/packages/2e/f7/0e26b4c05bee3bdb0f048dfa305e4fe701999ea17b51e9c616ef91035bbe/kiwisolver-1.5.1-cp311-cp311-musllinux_1_2_s390x.whl", hash = "sha256:0ba9527afc80ae3d7814ed98b6572d02bf85eaf48065678342c5f0c6dab7a8c7", size = 2464918, upload-time = "2026-08-28T10:25:21.65Z" },
    { url = "https://files.pythonhosted.org/packages/ae/62/6eb431133d30ce656ac1e5ff72fac70dd34d54c3984f4011b9ac8bf77d54/kiwisolver-1.5.1-cp311-cp311-musllinux_1_2_x86_64.whl", hash = "sha256:e12dfea7f5fc2a34a9080efbf79c4c44eb380ec5b9c6fea09407e08f0d1e941d", size = 2270967, upload-time = "2026-08-28T10:25:23.643Z" },
    { url = "https://files.pythonhosted.org/packages/bf/9f/6f9e489c188200e6fb3193935501894811e8c97577c8ffe9033589bf3521/kiwisolver-1.5.1-cp311-cp311-win_amd64.whl", hash = "sha256:1a7587dc335f2c0f5bd577fd0540bd16c66006bdb60f759a1059f025e6c4f071", size = 70744, upload-time = "2026-08-28T10:25:25.061Z" },
    { url = "https://files.pythonhosted.org/packages/c6/6d/dfc430d1d43957061599adea3f08ea982bb6f4ab601a8c974bedcf2ba850/kiwisolver-1.5.1-cp311-cp311-win_arm64.whl", hash = "sha256:e4e4523d6f336708d732516e6cfca7796cf3d96c9474eb5aecf6165f2f1fefc3", size = 68404, upload-time = "2026-08-28T10:25:26.186Z" },
    { url = "https://files.pythonhosted.org/packages/6b/9b/65b302742389c6f96f2956bef5decf26011309feb2fc5d79613af18adea4/kiwisolver-1.5.1-cp312-cp312-macosx_10_13_universal2.whl", hash = "sha256:63fb7294b768f444eb4b068965f2662f28c2fd4161e23bd60fcf3ff27b74c046", size = 123876, upload-time = "2026-08-28T10:25:27.44Z" },
    { url = "https://files.pythonhosted.org/packages/71/74/c21f339956f6f691b2ed7e31d5f3ae767304df6c460192739fc830853051/kiwisolver-1.5.1-cp312-cp312-macosx_10_13_x86_64.whl", hash = "sha256:0ebdef3eae5336568147c39a55be6a2036ffde53faa9ca2d978989ae7c2da12c", size = 66487, upload-time = "2026-08-28T10:25:28.728Z" },
    { url = "https://files.pythonhosted.org/packages/84/e5/bdb34e21523e01dceda064d63713f3bdec91388af24fba1eca7ea5e85864/kiwisolver-1.5.1-cp312-cp312-macosx_11_0_arm64.whl", hash = "sha256:1798e83840c3f627246104c4d8a9639c60fa068adf9ce92b61791781fa8a68c1", size = 64660, upload-time = "2026-08-28T10:25:30.071Z" },
    { url = "https://files.pythonhosted.org/packages/fc/f4/dadfec469313c7f428efa7e84b4aba9732f813c13ea7131a24b7b008ef57/kiwisolver-1.5.1-cp312-cp312-manylinux2014_x86_64.manylinux_2_17_x86_64.whl", hash = "sha256:34633ecf50d16187ab8e5528b7a2530f2feb4e23f300db4672538b51cfc5cd38", size = 1477929, upload-time = "2026-08-28T10:25:31.495Z" },
    { url = "https://files.pythonhosted.org/packages/6f/35/09c58daac34e6f6ea5c6dee0094b422118e5a7c265586008a95fd135ac5f/kiwisolver-1.5.1-cp312-cp312-manylinux_2_24_aarch64.manylinux_2_28_aarch64.whl", hash = "sha256:d27c2123977cb9269c30a49ba45f03a4323017ef693e19db4ec9dbe1299a3002", size = 1278499, upload-time = "2026-08-28T10:25:33.375Z" },
    { url = "https://files.pythonhosted.org/packages/19/32/739765e24fbad29d13f83e546ea4abc215a78cea9d677ca09025b027724d/kiwisolver-1.5.1-cp312-cp312-manylinux_2_24_ppc64le.manylinux_2_28_ppc64le.whl", hash = "sha256:6a797a1cefc8b9c93170db580337e1fe3d011ad18b1299943231279406342048", size = 1296677, upload-time = "2026-08-28T10:25:35.059Z" },
    { url = "https://files.pythonhosted.org/packages/df/32/03304d1010e2cc45e5b3b52cef7e43fed3a2a5cd6c87a89b4a88e1d85b5d/kiwisolver-1.5.1-cp312-cp312-manylinux_2_24_s390x.manylinux_2_28_s390x.whl", hash = "sha256:2551cf9917af48ee7c4b29cc82320489508cf96fd26a51f6fc124de661cd44c7", size = 1346037, upload-time = "2026-08-28T10:25:36.705Z" },
    { url = "https://files.pythonhosted.org/packages/3e/57/4c49377bfd274450dd72ecaa13eaac32ea804a03363e4d1db0c5aa999ceb/kiwisolver-1.5.1-cp312-cp312-manylinux_2_39_riscv64.whl", hash = "sha256:38f6e0deb4d0a4615efe0c4efc5990b06ae450ab50a0b321c0b078b6d238c083", size = 988248, upload-time = "2026-08-28T10:25:38.299Z" },
    { url = "https://files.pythonhosted.org/packages/cb/c3/38df144a08b6c5d75ca4504e5cc3141bb3bfef64c04f4ef48204f42711b6/kiwisolver-1.5.1-cp312-cp312-musllinux_1_2_aarch64.whl", hash = "sha256:bfd1de989b3330420e29de39352f5c049905c9e3ee67233a50d550e3d652c148", size = 2228722, upload-time = "2026-08-28T10:25:40.038Z" },
    { url = "https://files.pythonhosted.org/packages/e7/11/3221838a89cd64d9b386353e000cd8a296069a20fbe3584507fdfd5bebae/kiwisolver-1.5.1-cp312-cp312-musllinux_1_2_ppc64le.whl", hash = "sha256:1209042a623ddfda5497e4066c7b77651dde8e1d3a9dd97599dc7e97f3b9b78c", size = 2325216, upload-time = "2026-08-28T10:25:41.699Z" },
    { url = "https://files.pythonhosted.org/packages/83/d4/075c219230697bb5db910d37262b9bacf880f92b4811a02ab81ed073a253/kiwisolver-1.5.1-cp312-cp312-musllinux_1_2_riscv64.whl", hash = "sha256:26e8268480be5061d509e29669d59103c067a26377a56491630ece11762e3858", size = 1977689, upload-time = "2026-08-28T10:25:43.559Z" },
    { url = "https://files.pythonhosted.org/packages/bb/08/1d219c3c2dd960983d0d4da623d916e9de6385df2b0bab3d1af0e9b8fccc/kiwisolver-1.5.1-cp312-cp312-musllinux_1_2_s390x.whl", hash = "sha256:d79308fa689fac89cbcfbd4dbfc80b5f95c54c5a7fd4d194be221f9d33d026e6", size = 2491443, upload-time = "2026-08-28T10:25:45.242Z" },
    { url = "https://files.pythonhosted.org/packages/ba/d3/024208ec1079d273f1047468d1bdffbf38bb75b7b268090fd3a0301b9d9a/kiwisolver-1.5.1-cp312-cp312-musllinux_1_2_x86_64.whl", hash = "sha256:b03af77d77e50edba2030fd5f7c352ff209314b09030a3cba7c14edf9a09a444", size = 2295200, upload-time = "2026-08-28T10:25:46.984Z" },
    { url = "https://files.pythonhosted.org/packages/6e/7c/7b210498f9f92e1cd7855f260fa69ef056881087b199ee20c208f0e4189a/kiwisolver-1.5.1-cp312-cp312-win_amd64.whl", hash = "sha256:06a6917674de9e0fe3f66f5430787f59a9f2ddb64af9b714eaec547e29ef5c19", size = 70748, upload-time = "2026-08-28T10:25:48.444Z" },
    { url = "https://files.pythonhosted.org/packages/94/61/ef0daa157c8bb23672f7423e0d14c39db1dc6ef8ed47e6bc54c9c1bef3bf/kiwisolver-1.5.1-cp312-cp312-win_arm64.whl", hash = "sha256:ad8b9671348d7c8716715652ae11f85ed0eb99e265a2df2ca490577d69860b2c", size = 68324, upload-time = "2026-08-28T10:25:49.81Z" },
    { url = "https://files.pythonhosted.org/packages/08/c1/88018321d976f53c421e379c43bc6993e70ce0c8a3ec5edc4bfe102257f6/kiwisolver-1.5.1-cp313-cp313-ios_13_0_arm64_iphoneos.whl", hash = "sha256:b6ae6a0328f0bc035741820fdeecdcd67bf4694eee03972e843663107122f450", size = 62272, upload-time = "2026-08-28T10:25:51.02Z" },
    { url = "https://files.pythonhosted.org/packages/85/d2/712bc17ea4f1d216034928069d612defbc6c95a471c55a7203a39faecb1a/kiwisolver-1.5.1-cp313-cp313-ios_13_0_arm64_iphonesimulator.whl", hash = "sha256:886fc26012f0e8b5f69d1cfe6d711f6b11f194621539bf8e6bb1c25c5dc82724", size = 64481, upload-time = "2026-08-28T10:25:52.22Z" },
    { url = "https://files.pythonhosted.org/packages/1b/e6/6c5380d676f43b6d918033962ea5e72360ca69e5a404154bc496b598ffdb/kiwisolver-1.5.1-cp313-cp313-ios_13_0_x86_64_iphonesimulator.whl", hash = "sha256:aefe930d113798330e9462f7874542977869c0613cba3262e2de3a8d5dee8f3a", size = 66260, upload-time = "2026-08-28T10:25:53.387Z" },
    { url = "https://files.pythonhosted.org/packages/92/6a/7087f5822cc8bb272679641404b1966a42504dac9ee74e2b33840475a0aa/kiwisolver-1.5.1-cp313-cp313-macosx_10_13_universal2.whl", hash = "sha256:a5ca5aebae78a0bc13c1943af4af615d4966c5b650b05d5aa83b50e427196fee", size = 123876, upload-time = "2026-08-28T10:25:54.644Z" },
    { url = "https://files.pythonhosted.org/packages/5c/4b/9f385087ca09ee5ab9c09c6832561a7d2f7c78d3e5661d511e669f70e439/kiwisolver-1.5.1-cp313-cp313-macosx_10_13_x86_64.whl", hash = "sha256:1ed0f5e49d0ceff8b72190824d9e59c062fbbc02c231b853112c78474b3f5ec2", size = 66487, upload-time = "2026-08-28T10:25:55.899Z" },
    { url = "https://files.pythonhosted.org/packages/47/8b/40d33ffd2f378094ed462e9a9a0907e59d4de9845e65a59561272da350d4/kiwisolver-1.5.1-cp313-cp313-macosx_11_0_arm64.whl", hash = "sha256:77a4c8187a5948d7f8795adb765a3c7b553d07d86d88e43038fc32fc1fb9a3f3", size = 64673, upload-time = "2026-08-28T10:25:57.048Z" },
    { url = "https://files.pythonhosted.org/packages/ab/43/86aacc027959108b4c66eeae8b73cedb057dfa6eb3a335d05ad65197081c/kiwisolver-1.5.1-cp313-cp313-manylinux2014_x86_64.manylinux_2_17_x86_64.whl", hash = "sha256:74ad5c3dad54a4641b4c28cd15ded70899d04459c6c7aeacafea716be97cce6d", size = 1477992, upload-time = "2026-08-28T10:25:58.479Z" },
    { url = "https://files.pythonhosted.org/packages/ed/40/b1d0369048c79733a32c8abb0f2718532e6630641368e33a81384246e844/kiwisolver-1.5.1-cp313-cp313-manylinux_2_24_aarch64.manylinux_2_28_aarch64.whl", hash = "sha256:21e46b23a2da695c364124817bc01d970effd5483147f8d66a6a7167e3f6b851", size = 1278821, upload-time = "2026-08-28T10:26:00.121Z" },
    { url = "https://files.pythonhosted.org/packages/61/a1/fa71c1792272ff9461432715ae60ffb7e11a4d7ac3bf68961b9cab6c60cf/kiwisolver-1.5.1-cp313-cp313-manylinux_2_24_ppc64le.manylinux_2_28_ppc64le.whl", hash = "sha256:75d9b1cf8258462dbdc1eeda718c96ea7f079324c09067f6daabfcf37712b7fe", size = 1296805, upload-time = "2026-08-28T10:26:01.868Z" },
    { url = "https://files.pythonhosted.org/packages/a3/49/3f0bd94af8e06ecc47eb834b195a06f05d48711ceb2352c56d6835160f0e/kiwisolver-1.5.1-cp313-cp313-manylinux_2_24_s390x.manylinux_2_28_s390x.whl", hash = "sha256:8fca690b00c4c48f6c2a547b0160ed511357093a4e4c9b47e0fadf3128066d89", size = 1346109, upload-time = "2026-08-28T10:26:03.59Z" },
    { url = "https://files.pythonhosted.org/packages/a4/44/3afe6ef9cf06d61220953a8963e94eca978491be1d9547cb01d82a1efa08/kiwisolver-1.5.1-cp313-cp313-manylinux_2_39_riscv64.whl", hash = "sha256:876bbfd276473d3daffe30e8c975df4ed9429967b41a6cb362dbb5155b6f13ad", size = 988252, upload-time = "2026-08-28T10:26:05.306Z" },
    { url = "https://files.pythonhosted.org/packages/e4/30/a12bd7a7285a211e1747c3eec77b8c614dbfcc1dad942f7611a1a6921ae5/kiwisolver-1.5.1-cp313-cp313-musllinux_1_2_aarch64.whl", hash = "sha256:f942903fde7363d1d879057ec5de01310efda2597161784d752fa9953a01a71a", size = 2228846, upload-time = "2026-08-28T10:26:07.312Z" },
    { url = "https://files.pythonhosted.org/packages/a1/6b/233e2958abf0dab7b18d07e52f286e02e519d7651bfbbe97af9347564109/kiwisolver-1.5.1-cp313-cp313-musllinux_1_2_ppc64le.whl", hash = "sha256:c90d3022d8a94778939cda8638c6c8da8fa757b8958dad7ec868ce29c87681b8", size = 2325583, upload-time = "2026-08-28T10:26:09.093Z" },
    { url = "https://files.pythonhosted.org/packages/42/8e/7673060a27b01405b580058510adef34687069d229800239f5e44682d4d0/kiwisolver-1.5.1-cp313-cp313-musllinux_1_2_riscv64.whl", hash = "sha256:8a34616dc2521cc8dc1d7d081734da63539f021ac0450ce950908340c6e7aa2f", size = 1978221, upload-time = "2026-08-28T10:26:11.127Z" },
    { url = "https://files.pythonhosted.org/packages/3f/7b/1b882fc1a8b4a0bb8084e7d1d85004116d08c92c0705d31f2928dec607f2/kiwisolver-1.5.1-cp313-cp313-musllinux_1_2_s390x.whl", hash = "sha256:8bf4df63592c2a66b4f8edc5df2544998c288aa02f96ce0acd880cd1de8c8127", size = 2491819, upload-time = "2026-08-28T10:26:13.348Z" },
    { url = "https://files.pythonhosted.org/packages/39/9c/426deb49e62c5f69464b64bbeca064d3b758a7506b8913d986ef34f4619c/kiwisolver-1.5.1-cp313-cp313-musllinux_1_2_x86_64.whl", hash = "sha256:d09037ca068d784ebc4aec290ef952ca27ac15dd9c0b5801a88c6e1096b83e6b", size = 2295520, upload-time = "2026-08-28T10:26:15.042Z" },
    { url = "https://files.pythonhosted.org/packages/f5/22/deabbb3ad6d918d74b7831b2d8ae7151b09d21c87974e5ee8a456f58c94c/kiwisolver-1.5.1-cp313-cp313-win_amd64.whl", hash = "sha256:dc23390afe9f4ef9ac3bcc72a03a56eebbde03f4c571a32cb38f859cff9a6524", size = 70758, upload-time = "2026-08-28T10:26:16.504Z" },
    { url = "https://files.pythonhosted.org/packages/b9/71/02fa5c2fd92068bb8952847e70ee6c5cb280e7febe11653d17812acc53dd/kiwisolver-1.5.1-cp313-cp313-win_arm64.whl", hash = "sha256:186884a58486651e3c217b6acea0a53eaa9498fdd472057c46f2f0fb5c25aad5", size = 68329, upload-time = "2026-08-28T10:26:17.658Z" },
    { url = "https://files.pythonhosted.org/packages/dd/87/2d5dfad0daf17dcc18d98c48ed2332fc3f051cf599e60be6182a30dd4cf1/kiwisolver-1.5.1-cp314-cp314-ios_13_0_arm64_iphoneos.whl", hash = "sha256:0324cd2567259b7a095f6cf18a52b0ffc6f3de9e69528ff1bc0e7a37bd43ff1a", size = 62337, upload-time = "2026-08-28T10:26:18.778Z" },
    { url = "https://files.pythonhosted.org/packages/08/c8/83e1624f15d6262b470dbcc80b09979fd4d5b2ea3ddfc6b6e3327e235726/kiwisolver-1.5.1-cp314-cp314-ios_13_0_arm64_iphonesimulator.whl", hash = "sha256:74ea337e0ec3f6f342a36a4f1b5cd94dd9affddcd28ba9aae2905af932ee8c6b", size = 64513, upload-time = "2026-08-28T10:26:19.909Z" },
    { url = "https://files.pythonhosted.org/packages/c9/2d/827ec30eb07f528c08d8459ffb318ae91a56d793ee8acbea8b491f0ff906/kiwisolver-1.5.1-cp314-cp314-ios_13_0_x86_64_iphonesimulator.whl", hash = "sha256:ee9df1f0d77b9c6e94f4ac0fec533fbddd5ea3a327807f18d7b069ae019ded80", size = 66287, upload-time = "2026-08-28T10:26:21.078Z" },
    { url = "https://files.pythonhosted.org/packages/53/11/5c43a562529dad8def4b81e5e1877c612a7e0298105a5939b3b409d2079c/kiwisolver-1.5.1-cp314-cp314-macosx_10_15_universal2.whl", hash = "sha256:fc271a6f0a2126958f4090e5507b9da5848927dae331f8f763bd4aa642b3d2cd", size = 123940, upload-time = "2026-08-28T10:26:22.475Z" },
    { url = "https://files.pythonhosted.org/packages/64/db/9bd6c505c95128c258a55236bfbb3a7a3fb6023f863316b6d7d9f3c69052/kiwisolver-1.5.1-cp314-cp314-macosx_10_15_x86_64.whl", hash = "sha256:9b3092d8992a1d69b7a59c3e39f35e1b9be327a17f68a7c35fc17329e337d6f2", size = 66493, upload-time = "2026-08-28T10:26:23.743Z" },
    { url = "https://files.pythonhosted.org/packages/e1/f4/b3007a3ed5c9be73f81161140684cf7d9bdb9c4b632f5f484d2a1c713fb9/kiwisolver-1.5.1-cp314-cp314-macosx_11_0_arm64.whl", hash = "sha256:c2306e8bb53601979fcb3fa09cc65e031876d9ae01eff2fcbcd7a84ef94d5bc1", size = 64720, upload-time = "2026-08-28T10:26:24.95Z" },
    { url = "https://files.pythonhosted.org/packages/a1/13/08188f0cafa3a800403e4ff62b9aad4e7a17f9c4c7e080dc8f18c64794cf/kiwisolver-1.5.1-cp314-cp314-manylinux2014_x86_64.manylinux_2_17_x86_64.whl", hash = "sha256:18a0cfb124546a4c2e6087c5f3029c7f44b37c85b142e0ced71f73a7599ac208", size = 1475867, upload-time = "2026-08-28T10:26:26.393Z" },
    { url = "https://files.pythonhosted.org/packages/8a/3e/053bdc3c9abdb8f2606225eda398adca25c0c91ab90add8222a69db65ee0/kiwisolver-1.5.1-cp314-cp314-manylinux_2_24_aarch64.manylinux_2_28_aarch64.whl", hash = "sha256:34ec467940442c9943016fb2d4c81d1ba84351eeca2f1a78f8bc87f1ba0d414c", size = 1282865, upload-time = "2026-08-28T10:26:28.118Z" },
    { url = "https://files.pythonhosted.org/packages/5e/64/a44c341b36b610588cc2f1e89b3cae072a3119aa8be578e90987cd640751/kiwisolver-1.5.1-cp314-cp314-manylinux_2_24_ppc64le.manylinux_2_28_ppc64le.whl", hash = "sha256:a83ee7107df13abe42a54a6654670eef9bb39425cf2e27f65e0007465e1286ab", size = 1300865, upload-time = "2026-08-28T10:26:30.125Z" },
    { url = "https://files.pythonhosted.org/packages/60/5e/7e7d716dca38c714478b741257a5b4a321d9932b8d851551a136dcaf3984/kiwisolver-1.5.1-cp314-cp314-manylinux_2_24_s390x.manylinux_2_28_s390x.whl", hash = "sha256:bebb89489b279b2f5661bbbb2abcc87bcd4a46607bb4a5c966f04f1db6b8df9a", size = 1348071, upload-time = "2026-08-28T10:26:31.829Z" },
    { url = "https://files.pythonhosted.org/packages/10/1a/2b98fdda8bf45b7be317e48ed12393d44334394d315c74b81f4a14c0e31b/kiwisolver-1.5.1-cp314-cp314-manylinux_2_39_riscv64.whl", hash = "sha256:509735237ae0d849e8a843551d423d2500d2e0a9ac1611a145658b29c0fb9f85", size = 992191, upload-time = "2026-08-28T10:26:33.544Z" },
    { url = "https://files.pythonhosted.org/packages/b6/55/d893f5ede0e50f9e3fcf01f6015f42ec7d9cd221e26772701fe4a98745f9/kiwisolver-1.5.1-cp314-cp314-musllinux_1_2_aarch64.whl", hash = "sha256:824c3d763a05ea9e9003610145186b0e9848c7584a5575c79bac5a8e7cd80bad", size = 2233854, upload-time = "2026-08-28T10:26:35.282Z" },
    { url = "https://files.pythonhosted.org/packages/b1/82/f85f6279555a6ee1639fef7bfe83adb037a03e11a6fc9eaa54b8d0380339/kiwisolver-1.5.1-cp314-cp314-musllinux_1_2_ppc64le.whl", hash = "sha256:1fff05e239575b1481b6ed1a782f6fad616efbf1f0b1f44e6e85c4dfe426e483", size = 2330621, upload-time = "2026-08-28T10:26:36.9Z" },
    { url = "https://files.pythonhosted.org/packages/56/31/e11aea078f66fc2fffcc179d38ca90d9da97652a241b64519169742ba46a/kiwisolver-1.5.1-cp314-cp314-musllinux_1_2_riscv64.whl", hash = "sha256:0627b9bceb9c3cdcf12b8a18655eedfed2692b038df27423383c120d0b7dc2d6", size = 1982848, upload-time = "2026-08-28T10:26:39.01Z" },
    { url = "https://files.pythonhosted.org/packages/af/ea/2956b63bf5140ca46aa2c2818e6aa03e2d5754dd2fa41db1c6b28922940c/kiwisolver-1.5.1-cp314-cp314-musllinux_1_2_s390x.whl", hash = "sha256:8a708a47ade1fe19e8371d5da076bac0dd4b0a5a7985ad6c637f7f7e361b6baa", size = 2494850, upload-time = "2026-08-28T10:26:40.837Z" },
    { url = "https://files.pythonhosted.org/packages/11/d1/3829542258d8b3fc0898d221e7ef0e2c83eca0d348709bb8dbe54f3d4005/kiwisolver-1.5.1-cp314-cp314-musllinux_1_2_x86_64.whl", hash = "sha256:007a5553dfc4f4e8d184f588a0200e2cd4b63a59cc8796df3c39909e679dc7a0", size = 2298067, upload-time = "2026-08-28T10:26:42.803Z" },
    { url = "https://files.pythonhosted.org/packages/4e/0e/49522e1ab5788cbaf63a26fbd3b851f9028616828c961b8a31b35cb96df8/kiwisolver-1.5.1-cp314-cp314-win_amd64.whl", hash = "sha256:f4167e87b397f273dc2356fcf1eaf50a6bac51e6105f45103ef7129c8efb0255", size = 72282, upload-time = "2026-08-28T10:26:44.268Z" },
    { url = "https://files.pythonhosted.org/packages/f5/b6/22e7ca5315d363e6f81c9f37c9472e12e7b298731e77c0428e6a911a2c39/kiwisolver-1.5.1-cp314-cp314-win_arm64.whl", hash = "sha256:5c490db2168a508088f59140dd392556a54b8bd1048fc6383c8baff13c359673", size = 69855, upload-time = "2026-08-28T10:26:45.725Z" },
    { url = "https://files.pythonhosted.org/packages/30/8c/03a9cfbe871964c8758a816eb03ac96c806da2795a9a7cd9bf9648bfb594/kiwisolver-1.5.1-cp314-cp314t-macosx_10_15_universal2.whl", hash = "sha256:4d4ca09bf13cff792b1884f64b98ee6c2467930d632233be25c56b442d99f10e", size = 126289, upload-time = "2026-08-28T10:26:47.023Z" },
    { url = "https://files.pythonhosted.org/packages/f2/e3/14ce3041ca79dff9c9d884ca00c7bf32374e76028a865a9ecd99b4f5a517/kiwisolver-1.5.1-cp314-cp314t-macosx_10_15_x86_64.whl", hash = "sha256:44b8faef94f1857e77fa0238f3390ff1ac51d2ea20a487e2e452a59fd2b5f5ca", size = 67709, upload-time = "2026-08-28T10:26:48.268Z" },
    { url = "https://files.pythonhosted.org/packages/af/c4/45030471a66ec8ef042e9f96ffe1d522c9ab12da180186a0898966fc1385/kiwisolver-1.5.1-cp314-cp314t-macosx_11_0_arm64.whl", hash = "sha256:2ae70bc59790d2af72a3f76f24b272403e135070340281108b447cb77ea70819", size = 65909, upload-time = "2026-08-28T10:26:49.523Z" },
    { url = "https://files.pythonhosted.org/packages/42/73/17dce073a6ae259bb32cf9d686c4079d2e538868bc45967462bf33df914a/kiwisolver-1.5.1-cp314-cp314t-manylinux2014_x86_64.manylinux_2_17_x86_64.whl", hash = "sha256:43844c1a7ad6d723d5b5b4c4fc7f5bd399c40e288120d16257c7c9e8765c6e85", size = 1584907, upload-time = "2026-08-28T10:26:50.933Z" },
    { url = "https://files.pythonhosted.org/packages/8c/84/ae3c75909f507283cbfcc7e916c7e822579ef962020b97e6882b27b4478f/kiwisolver-1.5.1-cp314-cp314t-manylinux_2_24_aarch64.manylinux_2_28_aarch64.whl", hash = "sha256:22d5e5aaad6be121f2515765e3b1c444352cb8eb4c86510801db8f2e50757316", size = 1392474, upload-time = "2026-08-28T10:26:52.638Z" },
    { url = "https://files.pythonhosted.org/packages/34/31/8bcc83caad5bce8fa4577152389848bf6bc110e51e573a2b4e7c2aa34c89/kiwisolver-1.5.1-cp314-cp314t-manylinux_2_24_ppc64le.manylinux_2_28_ppc64le.whl", hash = "sha256:3fa5855898f6d3d01b72ccd48a2d65cbdee301251603fefe34e2025bddba219c", size = 1405246, upload-time = "2026-08-28T10:26:54.248Z" },
    { url = "https://files.pythonhosted.org/packages/55/72/220345537d790cf4ae54f8acfff4b5cc2468e0702a384d651cf7a771c63e/kiwisolver-1.5.1-cp314-cp314t-manylinux_2_24_s390x.manylinux_2_28_s390x.whl", hash = "sha256:d66a64dd5dec136040ec2ae94aa026a912ee60fdd45bc28d3db30037fd809e88", size = 1456099, upload-time = "2026-08-28T10:26:56.042Z" },
    { url = "https://files.pythonhosted.org/packages/cd/10/3725fd2398f66d18c34b4e0f81a8d03764cd4f4f089f58a527f0b4428086/kiwisolver-1.5.1-cp314-cp314t-manylinux_2_39_riscv64.whl", hash = "sha256:9e51c119992ea8820706871c30a4642ec76de20ae82f9b50b9a45517d8e9f810", size = 1073695, upload-time = "2026-08-28T10:26:57.658Z" },
    { url = "https://files.pythonhosted.org/packages/86/cb/28d6e09e66b93e4588b2e6b7d84d020ccefea09e2f4de788510a07efeab7/kiwisolver-1.5.1-cp314-cp314t-musllinux_1_2_aarch64.whl", hash = "sha256:70ed9a45c7484d2b30cdacf60d220f494a1763b9fec1ad03285c6553fa0889f2", size = 2335355, upload-time = "2026-08-28T10:26:59.202Z" },
    { url = "https://files.pythonhosted.org/packages/6a/b3/a0f31d5e4e40af7dc97c36b8a74fdd3a36cf3c8bbd098da9a23466ff6a94/kiwisolver-1.5.1-cp314-cp314t-musllinux_1_2_ppc64le.whl", hash = "sha256:98b208a7cc42c803445ef551d6753cc42a5ea13e9cab1ee66cd8b9cb70195330", size = 2426524, upload-time = "2026-08-28T10:27:01.181Z" },
    { url = "https://files.pythonhosted.org/packages/2f/c9/728f63bd58c72cafdc79fc306abeeac7391bec03b757a48dadeb30906521/kiwisolver-1.5.1-cp314-cp314t-musllinux_1_2_riscv64.whl", hash = "sha256:c6834b92dd2428e2dd85ef3d85f723d3c12f20aaf43a2ddd4f944ca25d833408", size = 2063430, upload-time = "2026-08-28T10:27:03.06Z" },
    { url = "https://files.pythonhosted.org/packages/84/df/ce188b96f92f9a2c958231da140768918cba53c9713dc887b82f85462118/kiwisolver-1.5.1-cp314-cp314t-musllinux_1_2_s390x.whl", hash = "sha256:5d142e352eb13facc7dd047489aebdff6ba78576c239f1ea04931979caaf0567", size = 2597513, upload-time = "2026-08-28T10:27:05.072Z" },
    { url = "https://files.pythonhosted.org/packages/69/d6/76947c8203768968382e5bd74d9cc95654746703a61ea53015f2c74a2e06/kiwisolver-1.5.1-cp314-cp314t-musllinux_1_2_x86_64.whl", hash = "sha256:f9b1c4900736e489a812c529100de4b8fb617d4db075e931e213c57424b83d9b", size = 2394488, upload-time = "2026-08-28T10:27:07.423Z" },
    { url = "https://files.pythonhosted.org/packages/e4/d4/14b21e4eb203c4d15425e8b6a2c625a320b4a1f2f7557eead63ffc30ffb7/kiwisolver-1.5.1-cp314-cp314t-win_amd64.whl", hash = "sha256:5978c3340f16a35c30f8ab2fa7bcf559973c55f1a5ef6970e1f621acf3c4db13", size = 75404, upload-time = "2026-08-28T10:27:08.892Z" },
    { url = "https://files.pythonhosted.org/packages/cb/f5/53157899fc7f45f76421b77b99eb1639dd0f83f26ff9d76300c96bb4a3b0/kiwisolver-1.5.1-cp314-cp314t-win_arm64.whl", hash = "sha256:ca307d6c259e5c98d3cb9ade55342b47a6839762caf2536f3d7b46ee660cc82e", size = 72946, upload-time = "2026-08-28T10:27:10.944Z" },
    { url = "https://files.pythonhosted.org/packages/75/62/f786c3a27f181fa339d851a77e266d208e776b9883cabc40a5b041a31b5a/kiwisolver-1.5.1-cp315-cp315-ios_13_0_arm64_iphoneos.whl", hash = "sha256:bb7c99f0673c03017a3ee01e54a5c2617a05468b11eabe513b0080e063ed95b1", size = 62420, upload-time = "2026-08-28T10:27:12.308Z" },
    { url = "https://files.pythonhosted.org/packages/02/cd/58a91ed25fbad0facdf503297b03768efab04bdf3141e5e3b49a34be7443/kiwisolver-1.5.1-cp315-cp315-ios_13_0_arm64_iphonesimulator.whl", hash = "sha256:0d8924877ce22e17326a99a418c3c82037da078df3c6a260b13eca677444e6e7", size = 64577, upload-time = "2026-08-28T10:27:13.502Z" },
    { url = "https://files.pythonhosted.org/packages/f6/5c/d501ef5a0958b226eac28306d24d5e5f114be0ace50e19cabae7b6b3b197/kiwisolver-1.5.1-cp315-cp315-ios_13_0_x86_64_iphonesimulator.whl", hash = "sha256:534f02c1abb31ed6dbd3515545285c330b2f12d00fdb1fdb71658b9ca5a13a6a", size = 66284, upload-time = "2026-08-28T10:27:14.813Z" },
    { url = "https://files.pythonhosted.org/packages/a3/a6/8fbecaf4fc18c02f31f05e47a84c010a80e3ec391ed2f0bdade1d62b5954/kiwisolver-1.5.1-cp315-cp315-macosx_10_15_universal2.whl", hash = "sha256:cea20da04494e662b83c872683bf4ff2345206043d036315ed0e924b652e7294", size = 124031, upload-time = "2026-08-28T10:27:16.193Z" },
    { url = "https://files.pythonhosted.org/packages/7c/c6/bf3090d2983b4204347cbdbe952116e7c3b2abf62b4e33e50167a13e75ee/kiwisolver-1.5.1-cp315-cp315-macosx_10_15_x86_64.whl", hash = "sha256:7fd82debf43c6acd0a94359d232f6bb516ee13f269a7993736a9ac9f988bb5d9", size = 66489, upload-time = "2026-08-28T10:27:17.506Z" },
    { url = "https://files.pythonhosted.org/packages/85/de/562dddef55fdd7c291da8626d6619e72b5fc0870e6ccca0e149a5731e7f3/kiwisolver-1.5.1-cp315-cp315-macosx_11_0_arm64.whl", hash = "sha256:18170a77ddfecf40ec60d0928268dc95880c881864e015a8f34094ed18b9b9ad", size = 64806, upload-time = "2026-08-28T10:27:18.673Z" },
    { url = "https://files.pythonhosted.org/packages/89/b1/ba7b9c0164ce1cf62bf2872db63b8483289cf0f3110d6f9390eb09e409ed/kiwisolver-1.5.1-cp315-cp315-manylinux2014_x86_64.manylinux_2_17_x86_64.whl", hash = "sha256:ca7f6fe0f37ca978a1e5eb7a3a68e6413f417e78e838324947ffd420202b198b", size = 1482211, upload-time = "2026-08-28T10:27:20.039Z" },
    { url = "https://files.pythonhosted.org/packages/13/dc/34da54efb4976616d45c20aae32d70e89d6e7395ed908029154d1609ef22/kiwisolver-1.5.1-cp315-cp315-manylinux_2_24_aarch64.manylinux_2_28_aarch64.whl", hash = "sha256:5b973887ff782cfd6b67c9904ad8ca542e0bc5e4961503408b423b5a688b4d38", size = 1283739, upload-time = "2026-08-28T10:27:21.82Z" },
    { url = "https://files.pythonhosted.org/packages/5a/3a/30ffb62bee646e266e98a1b5cd276d9c75b6116fbfcb87c1190838c1b6df/kiwisolver-1.5.1-cp315-cp315-manylinux_2_24_ppc64le.manylinux_2_28_ppc64le.whl", hash = "sha256:f76fc85bd054c806960f917ec0f329e24e436f1712267d90588e4c39890caa63", size = 1301681, upload-time = "2026-08-28T10:27:23.876Z" },
    { url = "https://files.pythonhosted.org/packages/a9/8d/13c70be22a8506880b35fdc38dca36629613bc493405c79f4037f2cd2bb9/kiwisolver-1.5.1-cp315-cp315-manylinux_2_24_s390x.manylinux_2_28_s390x.whl", hash = "sha256:828f75af2b0080c8a972e75f649ab46af008e92c6104a57a759157200b835b75", size = 1349159, upload-time = "2026-08-28T10:27:25.899Z" },
    { url = "https://files.pythonhosted.org/packages/82/0e/993972b8ec6767f47cd69818fb3a5ff14510557d29f7d1a839be7574fa1b/kiwisolver-1.5.1-cp315-cp315-manylinux_2_39_riscv64.whl", hash = "sha256:431dc224a1a92a5c8f582d96e505196a3b5997a7271076678da2dfde67b77e9a", size = 997613, upload-time = "2026-08-28T10:27:27.507Z" },
    { url = "https://files.pythonhosted.org/packages/36/82/ca26eddd2eda2420dfc56693449c1f821f78b485da9cbde9904c03af3f93/kiwisolver-1.5.1-cp315-cp315-musllinux_1_2_aarch64.whl", hash = "sha256:61e9a64c7635095a6bfe483e2ff055d437c59bd45f3617a228b37277f0185d62", size = 2235109, upload-time = "2026-08-28T10:27:30.113Z" },
    { url = "https://files.pythonhosted.org/packages/c7/84/97d920881e10840b8d7c7185620298e3e4c88820b05514e3a15a258b08a6/kiwisolver-1.5.1-cp315-cp315-musllinux_1_2_ppc64le.whl", hash = "sha256:3c24cd69455e1b00ddf770c13b6e2c33e07d6dc3f2d34add0bf9277c5c6bbd46", size = 2331207, upload-time = "2026-08-28T10:27:32.795Z" },
    { url = "https://files.pythonhosted.org/packages/e2/ce/34d74b8f25acc58800f4c09268371e8d6159cf0f1206f1e4dc7835629b48/kiwisolver-1.5.1-cp315-cp315-musllinux_1_2_riscv64.whl", hash = "sha256:27add358abe374ebaa3b8763ef380bc99051b5a4b18d94878366a9e4f59efef0", size = 1986696, upload-time = "2026-08-28T10:27:34.628Z" },
    { url = "https://files.pythonhosted.org/packages/0e/01/f892644014612527aef7031d3306a2ffc60b3cb044f802c1561f8e5e14f3/kiwisolver-1.5.1-cp315-cp315-musllinux_1_2_s390x.whl", hash = "sha256:255605693a483db7bd5c79f60437f7bf658f7f520d61aa42722e32257c941951", size = 2496400, upload-time = "2026-08-28T10:27:36.818Z" },
    { url = "https://files.pythonhosted.org/packages/32/6d/d8284e66e697026536e5f418b9cfe56567bffd3c775e3ecfbae373605854/kiwisolver-1.5.1-cp315-cp315-musllinux_1_2_x86_64.whl", hash = "sha256:7d38b0c279c3032e8c9cc013b405c6df8e1668dbf15465779aa7f15f61201812", size = 2302967, upload-time = "2026-08-28T10:27:38.803Z" },
    { url = "https://files.pythonhosted.org/packages/46/0a/69a355e27f32ba50d5b6369949b6a1702e122f5277c89bc76d452b81c1c4/kiwisolver-1.5.1-cp315-cp315-win_amd64.whl", hash = "sha256:958254518717542d02d0688d0d20cbf771da5e415e6f49543f92481c850a4540", size = 72283, upload-time = "2026-08-28T10:27:40.491Z" },
    { url = "https://files.pythonhosted.org/packages/ef/d8/7a95be90c33dcdd52204d4aa6384d731443225b887283bbd8b61e7931f6c/kiwisolver-1.5.1-cp315-cp315-win_arm64.whl", hash = "sha256:da3275833be0edbaf4830fae08bae3dc7219f40ce0c37eaa6c25825957e06612", size = 69860, upload-time = "2026-08-28T10:27:41.835Z" },
    { url = "https://files.pythonhosted.org/packages/31/f8/9bc493e7f5707788ba7f621902c68f82dc3a7ba03c78fbd337b026cef1ed/kiwisolver-1.5.1-cp315-cp315t-macosx_10_15_universal2.whl", hash = "sha256:470d420f98d368d6f010633a20659b544c5fdfa5329e6b70219f2ef08fd4a7ef", size = 126336, upload-time = "2026-08-28T10:27:43.379Z" },
    { url = "https://files.pythonhosted.org/packages/d1/82/3aea86b3f99712db825e9ac5631bf99571e818a8b8961ff98cebd798413e/kiwisolver-1.5.1-cp315-cp315t-macosx_10_15_x86_64.whl", hash = "sha256:83f78128fa28705fa85d01c59771c72fe81c11bd0e6155edbb9f818983a7d761", size = 67698, upload-time = "2026-08-28T10:27:44.613Z" },
    { url = "https://files.pythonhosted.org/packages/84/7d/8daafc5d2e7f9c47a4f78f8865d86d2a9cf399c2a85f86c44a993594410c/kiwisolver-1.5.1-cp315-cp315t-macosx_11_0_arm64.whl", hash = "sha256:9506e892bcc3b409831d363c6f53e5985e1c8d1f6f6b0256d00358684ff85378", size = 65945, upload-time = "2026-08-28T10:27:45.932Z" },
    { url = "https://files.pythonhosted.org/packages/3d/c9/51dc974d9130da70a8c47a96160123443d387ffe1b6b833d6f91d9429339/kiwisolver-1.5.1-cp315-cp315t-manylinux2014_x86_64.manylinux_2_17_x86_64.whl", hash = "sha256:cea90547bfd93807e0013a004dc76552be44fad3bc1cc2b38610a9e889ed098f", size = 1588030, upload-time = "2026-08-28T10:27:47.678Z" },
    { url = "https://files.pythonhosted.org/packages/e6/86/f3e1a730e7a995149d8d3ff9e313b6d8a17b2cf1d98a8eff139dc30463fb/kiwisolver-1.5.1-cp315-cp315t-manylinux_2_24_aarch64.manylinux_2_28_aarch64.whl", hash = "sha256:e8e4d953faaded9ec7ede36824e9814082d22d4c7b1eafbfa079ecba8cd0d076", size = 1390760, upload-time = "2026-08-28T10:27:49.676Z" },
    { url = "https://files.pythonhosted.org/packages/4f/3b/8ba25a2b5a0d2375e046f1b72de5179513f0be95aba6e7b094c89303929f/kiwisolver-1.5.1-cp315-cp315t-manylinux_2_24_ppc64le.manylinux_2_28_ppc64le.whl", hash = "sha256:7e9c01d3dd7ceba4d1d436cc021d40d592466e40b9bc7f5d83dc4e98a5c9cd8c", size = 1403279, upload-time = "2026-08-28T10:27:51.242Z" },
    { url = "https://files.pythonhosted.org/packages/18/d0/278d5cb8be812740027d5ca0a7eda0c375488a88d6dce0fa60fcc2591ad2/kiwisolver-1.5.1-cp315-cp315t-manylinux_2_24_s390x.manylinux_2_28_s390x.whl", hash = "sha256:37f801b5d7cc0e5a548921308e059fd2b057bb42972b591cfa3049f95423c4ed", size = 1454429, upload-time = "2026-08-28T10:27:53.213Z" },
    { url = "https://files.pythonhosted.org/packages/94/37/bcbab41063ec284c1d200efe5087cf087798c2f8916960aa8a20dd303290/kiwisolver-1.5.1-cp315-cp315t-manylinux_2_39_riscv64.whl", hash = "sha256:e68e151428b5384f766cd25739bf77c7e4a3dc93b5ded7a12118d9fbfdf78ab6", size = 1073225, upload-time = "2026-08-28T10:27:55.089Z" },
    { url = "https://files.pythonhosted.org/packages/cb/c5/ab79dcdf5ae28909a51210ae0a1c579e97ff997b3466414f0d04c0994583/kiwisolver-1.5.1-cp315-cp315t-musllinux_1_2_aarch64.whl", hash = "sha256:8f8fddb8e323bd6eee4e54e69a39243beab22689070f4c66b472c4cc88bb89d8", size = 2334335, upload-time = "2026-08-28T10:27:56.78Z" },
    { url = "https://files.pythonhosted.org/packages/8d/8e/71d047468a189041d9c93f3b76844b924f9793b188c44bd149fa258912da/kiwisolver-1.5.1-cp315-cp315t-musllinux_1_2_ppc64le.whl", hash = "sha256:3cc210010fd2f438a3ed430b45f1b501fd13a8618bf984dc2c5ce5b69b78752e", size = 2424982, upload-time = "2026-08-28T10:27:58.639Z" },
    { url = "https://files.pythonhosted.org/packages/7d/37/1347461bbea6d0e1f0580b94ef603b18e72c2be5f667fa1653867361a00b/kiwisolver-1.5.1-cp315-cp315t-musllinux_1_2_riscv64.whl", hash = "sha256:b5664603a253efd3a75716d793d1d3a6a82723b61dc6db767b2460bbbeec4c0f", size = 2062857, upload-time = "2026-08-28T10:28:00.407Z" },
    { url = "https://files.pythonhosted.org/packages/1f/87/c7f0976c9cd0d127643351bc0c9929e0b8899d7f49d4ec238cd909e39c42/kiwisolver-1.5.1-cp315-cp315t-musllinux_1_2_s390x.whl", hash = "sha256:a7b85b2cc6ea45e5f7e8c9a30bc9fabd47cda09106cbb4b967335c3e6c43b69d", size = 2596022, upload-time = "2026-08-28T10:28:02.183Z" },
    { url = "https://files.pythonhosted.org/packages/e3/9a/59a6f6ae6f938c15076be2c21b6cedea973d71bb1349ec84fa485fab82cf/kiwisolver-1.5.1-cp315-cp315t-musllinux_1_2_x86_64.whl", hash = "sha256:ab620eb663952455271ac37f9aaad86b73c969c02f11f53cea405b38e96a4300", size = 2395634, upload-time = "2026-08-28T10:28:03.977Z" },
    { url = "https://files.pythonhosted.org/packages/e9/2d/8982c1fb7926da5bb7ed60318c3665b5c3f941447271ac982960a11b8637/kiwisolver-1.5.1-cp315-cp315t-win_amd64.whl", hash = "sha256:cb6fae641357ed2f6e533c0d3c6504a4a5703621a50c89459e46051d56b61140", size = 75379, upload-time = "2026-08-28T10:28:06.307Z" },
    { url = "https://files.pythonhosted.org/packages/07/78/ba7b6dfa1708b82b373ac056928a30c545d5c1a627df9839dcec3c6c1881/kiwisolver-1.5.1-cp315-cp315t-win_arm64.whl", hash = "sha256:b390aec180a7c054919c04898835e1c77bced23ea8383eb2c570213bf25d1a86", size = 73011, upload-time = "2026-08-28T10:28:07.578Z" },
    { url = "https://files.pythonhosted.org/packages/a9/c4/1407df7512a5b36cc79840e01710dc575733c461b13ab866cae77eaf87f3/kiwisolver-1.5.1-graalpy312-graalpy250_312_native-macosx_11_0_arm64.whl", hash = "sha256:482676e5bd48d70ac99d9fc78863469845421e01184fa83f1f9366dc49f7e974", size = 134002, upload-time = "2026-08-28T10:28:08.881Z" },
    { url = "https://files.pythonhosted.org/packages/16/45/c37a21ad5c0ab581a93c55ad544721aaa1f0ae94edb29c6a678a23d013e6/kiwisolver-1.5.1-graalpy312-graalpy250_312_native-manylinux_2_24_x86_64.manylinux_2_28_x86_64.whl", hash = "sha256:072bdb15a3c19a5b5dbc8f8fb1f4e1884bf4f3507eeb4cc6334401274d37a5c0", size = 194292, upload-time = "2026-08-28T10:28:11.06Z" },
    { url = "https://files.pythonhosted.org/packages/a6/c1/69f00d627949580e43d57af0aa465df46868d7c29801c137a55374101294/kiwisolver-1.5.1-graalpy312-graalpy250_312_native-win_amd64.whl", hash = "sha256:a5a00665d1a0e26763a7338d7e911d4598fbc1d50dd0d6b7919b7dc6c5d6569f", size = 73362, upload-time = "2026-08-28T10:28:12.449Z" },
    { url = "https://files.pythonhosted.org/packages/b5/1d/59ba570b1774e95e97fde3a0981b2e22118a7a495f73bf74cedc538566a0/kiwisolver-1.5.1-pp311-pypy311_pp73-macosx_10_15_x86_64.whl", hash = "sha256:416ba7ff9f233b7036689bb5a3783537e838ad483f63558d2a800f75afe738b1", size = 59450, upload-time = "2026-08-28T10:28:20.383Z" },
    { url = "https://files.pythonhosted.org/packages/22/98/a6849f04dc18b5400e8b98affa2cd8fd86ed583085f036e57b32e571f4fa/kiwisolver-1.5.1-pp311-pypy311_pp73-macosx_11_0_arm64.whl", hash = "sha256:8af9b142ad719ae3a911ebf616bc4b78b32bbab84d6a40d3ad2f129670509957", size = 57400, upload-time = "2026-08-28T10:28:21.632Z" },
    { url = "https://files.pythonhosted.org/packages/f4/ce/a7dc71353dd06a4cbe02222773f52d4a28c81e5a452a75797f8ed113dc99/kiwisolver-1.5.1-pp311-pypy311_pp73-manylinux2014_x86_64.manylinux_2_17_x86_64.whl", hash = "sha256:5daa1f19e097050b9c4d9a78fcc9263cb96c9dfae08037ddc1b7c4ad1889f2a2", size = 79891, upload-time = "2026-08-28T10:28:22.936Z" },
    { url = "https://files.pythonhosted.org/packages/10/b1/d61c61a84ff85d1a36a99df2c152b59ffedb1d356c598902aba44abcdb60/kiwisolver-1.5.1-pp311-pypy311_pp73-manylinux_2_24_aarch64.manylinux_2_28_aarch64.whl", hash = "sha256:cdaeeb6c350106df6bf9d873395973e5f066a9713200b72cd64f55d0a3eafab6", size = 77605, upload-time = "2026-08-28T10:28:24.322Z" },
    { url = "https://files.pythonhosted.org/packages/d3/52/5aef56f21a460a6e43ab3cdfc7697d59d7b87deb0ec97a0f7b91aa4a521b/kiwisolver-1.5.1-pp311-pypy311_pp73-win_amd64.whl", hash = "sha256:17851e5dad4484be0cbccbde3b15331deae036de9aebd45eed964487802b172f", size = 98465, upload-time = "2026-08-28T10:28:25.696Z" },
]

[[package]]
name = "matplotlib"
version = "3.11.1"
source = { registry = "https://pypi.org/simple" }
dependencies = [
    { name = "contourpy" },
    { name = "cycler" },
    { name = "fonttools" },
    { name = "kiwisolver" },
    { name = "numpy", version = "2.4.6", source = { registry = "https://pypi.org/simple" }, marker = "python_full_version < '3.12'" },
    { name = "numpy", version = "2.5.2", source = { registry = "https://pypi.org/simple" }, marker = "python_full_version >= '3.12'" },
    { name = "packaging" },
    { name = "pillow" },
    { name = "pyparsing" },
    { name = "python-dateutil" },
]
sdist = { url = "https://files.pythonhosted.org/packages/49/64/f9a391af28f518b11ad45a8a712353c94a0aefce09d3703200e5c54b610a/matplotlib-3.11.1.tar.gz", hash = "sha256:69647db5746941c793d6e445a4cd349323ffb87d9cc958c2ad84a659b4832d30", size = 32612045, upload-time = "2026-07-18T03:39:46.63Z" }
wheels = [
    { url = "https://files.pythonhosted.org/packages/6e/d0/791aa183dd88491555cf7d4be0b52b0bcf6c3c2a2c22c815a2e819bf53e2/matplotlib-3.11.1-cp311-cp311-macosx_10_12_x86_64.whl", hash = "sha256:b7cf158e7add54a8d51ac9b5a84abd6d4e13ed4951b4f25f1c5139f41c2addb2", size = 9440302, upload-time = "2026-07-18T03:38:03.844Z" },
    { url = "https://files.pythonhosted.org/packages/35/74/82bbdf683a301f4478384c8aaba6903631a2ca18294b2d7655c9a542bffb/matplotlib-3.11.1-cp311-cp311-macosx_11_0_arm64.whl", hash = "sha256:d2ace7273b9a5061a3b420918a16fae1f2dc5dfee1abcc13aba71b5d94b1820c", size = 9268549, upload-time = "2026-07-18T03:38:06.144Z" },
    { url = "https://files.pythonhosted.org/packages/f0/f0/9b4298911303f74e6d83e64a81d996c0616405ec95046fac7f17e4258b9e/matplotlib-3.11.1-cp311-cp311-manylinux2014_x86_64.manylinux_2_17_x86_64.whl", hash = "sha256:aee55e9041211bf84302ab55ec3965df18dd90ae19f8b58332a7feaf208bfe83", size = 10024922, upload-time = "2026-07-18T03:38:08.236Z" },
    { url = "https://files.pythonhosted.org/packages/84/6f/0bc3c3d05b021db44c14bc379a7c0df7d57302aa15380c16fd4e63fd6a9b/matplotlib-3.11.1-cp311-cp311-manylinux_2_26_aarch64.manylinux_2_28_aarch64.whl", hash = "sha256:96f4bdeea33a8d15a071dbfe6d119451b1d719c733ac666d65357082901a9099", size = 10832170, upload-time = "2026-07-18T03:38:10.276Z" },
    { url = "https://files.pythonhosted.org/packages/db/4d/e375f39acdb2af5a9342730618608e39790ec842e6f1b392863028781459/matplotlib-3.11.1-cp311-cp311-musllinux_1_2_x86_64.whl", hash = "sha256:b4c78ceb2f11bcac7389d305cda17aeb1f4586a857854ab5780bd3dd8dbfc407", size = 10916701, upload-time = "2026-07-18T03:38:12.512Z" },
    { url = "https://files.pythonhosted.org/packages/bc/be/fa26ed085b41298f64a8f9b7592c671bbf1acc8b0df124c1c5de96b859f8/matplotlib-3.11.1-cp311-cp311-win_amd64.whl", hash = "sha256:7f33a781e12b1e53b278deb2f5373c2e55ec4f10727be3440c0cfb5cda9f944f", size = 9315331, upload-time = "2026-07-18T03:38:14.949Z" },
    { url = "https://files.pythonhosted.org/packages/b6/f3/eb5bdf3b6e191b200db298b08bbc1638b7f3c82cdc8680f9d88bf72559ae/matplotlib-3.11.1-cp311-cp311-win_arm64.whl", hash = "sha256:67e4c3cd578c65ebd81bdc09a1b6592ceafee6dfafe116dc85dfcb647b5bbb18", size = 9003475, upload-time = "2026-07-18T03:38:17.205Z" },
    { url = "https://files.pythonhosted.org/packages/f2/6c/7ef7ebcb2bd9739b2b66b18b076e077f44bb46fdbe28ca0506edb3c62c79/matplotlib-3.11.1-cp312-cp312-macosx_10_13_x86_64.whl", hash = "sha256:e15ef41507f3d525f46154ac9e3ae785dacde9f20e593a25de8986267892ef74", size = 9453849, upload-time = "2026-07-18T03:38:19.593Z" },
    { url = "https://files.pythonhosted.org/packages/eb/f8/6d0c312c8d9738e7d9677f09fe5c986b3239e651a7b73a2deb38b65e4a71/matplotlib-3.11.1-cp312-cp312-macosx_11_0_arm64.whl", hash = "sha256:21a67b961a6d597bca54fae826cd20695ba4a6e4d05424a08da6e13e3176fd6b", size = 9283113, upload-time = "2026-07-18T03:38:21.95Z" },
    { url = "https://files.pythonhosted.org/packages/c9/cf/b4ad2cc81b6672ea29ea04e64e350a9f9b493b0908ccd884c67eeff8f7b2/matplotlib-3.11.1-cp312-cp312-manylinux2014_x86_64.manylinux_2_17_x86_64.whl", hash = "sha256:ba8f811b8ddfac493734d6af0b2dff96919d0c28ca0d641858dab4262777c6ea", size = 10035615, upload-time = "2026-07-18T03:38:24.315Z" },
    { url = "https://files.pythonhosted.org/packages/88/90/4e10e033d9b66589d8ed98b84c95cdbb57033d57c1f41339d7393dbd2f2e/matplotlib-3.11.1-cp312-cp312-manylinux_2_26_aarch64.manylinux_2_28_aarch64.whl", hash = "sha256:c52f7ad20ef476806ed212380b1d54d20310c8b86bdc2c9a68b51f0024a44472", size = 10842559, upload-time = "2026-07-18T03:38:26.285Z" },
    { url = "https://files.pythonhosted.org/packages/88/eb/799612d0f8cd3e816a10fec59329fca52cd2353264df80378dfc541ae855/matplotlib-3.11.1-cp312-cp312-musllinux_1_2_x86_64.whl", hash = "sha256:8b14eb22961fe865efb0e4ff167e333e428908b00115a8d800ccb65ee108e481", size = 10927532, upload-time = "2026-07-18T03:38:28.532Z" },
    { url = "https://files.pythonhosted.org/packages/88/89/56649bbaa2fd12e20f3be03dbcc135b0c8676d88bac17977599e3eb442a0/matplotlib-3.11.1-cp312-cp312-win_amd64.whl", hash = "sha256:88a2a27dd9691ae448dfae4b26f59036be90c3c28757edd3553a29559d00859f", size = 9333886, upload-time = "2026-07-18T03:38:30.477Z" },
    { url = "https://files.pythonhosted.org/packages/c1/11/4d124efbbad677b7b7552f6f85a3bd432d4232f95400cea98fcd2ae36ef3/matplotlib-3.11.1-cp312-cp312-win_arm64.whl", hash = "sha256:480194afceca4df2f137c2721227d3cba67121fbf4397b69cee7f83714b0a58a", size = 9007545, upload-time = "2026-07-18T03:38:32.833Z" },
    { url = "https://files.pythonhosted.org/packages/04/6c/4798363b7fb5644e309fe1fac30216e9146c9f70859d80d588c18caf5317/matplotlib-3.11.1-cp313-cp313-macosx_10_13_x86_64.whl", hash = "sha256:6771b0cd7838c6a857a7209814158c0ad09bfef878db3033dd82d70ad101f191", size = 9454341, upload-time = "2026-07-18T03:38:35.001Z" },
    { url = "https://files.pythonhosted.org/packages/59/98/6acadbe7f98df19d274bc107ac58bb439fa75df82c33dc110d71a4a8501f/matplotlib-3.11.1-cp313-cp313-macosx_11_0_arm64.whl", hash = "sha256:2abdee5ffa2fe11b2d19f7a5c63b785fb7c28cc46c7bc1814156341d9d1a33e1", size = 9283627, upload-time = "2026-07-18T03:38:37.061Z" },
    { url = "https://files.pythonhosted.org/packages/24/ea/65cec46fe241390ccea1b1754207ee28eb71c5ab866bd5f22fe47e538fa4/matplotlib-3.11.1-cp313-cp313-manylinux2014_x86_64.manylinux_2_17_x86_64.whl", hash = "sha256:b0a19dcf73406d3746d25a5ed42d713604c9a3e024d129b102852b0d941cb9f3", size = 10035860, upload-time = "2026-07-18T03:38:39.663Z" },
    { url = "https://files.pythonhosted.org/packages/c7/10/63fdccccbabe002fb0960876baabc5e3f24d9c1bb4cfb25651457f74b3a0/matplotlib-3.11.1-cp313-cp313-manylinux_2_26_aarch64.manylinux_2_28_aarch64.whl", hash = "sha256:7389b77ed2ab0552f46d9a90b81b7b8e6dfcdc42adc36c37a0865799843e0e3e", size = 10843594, upload-time = "2026-07-18T03:38:42.144Z" },
    { url = "https://files.pythonhosted.org/packages/98/51/a1155945bff7b91381875022ac1522c5dfdac0d006be8e7df389b3134eae/matplotlib-3.11.1-cp313-cp313-musllinux_1_2_x86_64.whl", hash = "sha256:c90be0b73568da4f662afac580956a76e308437e641b4a45aa08925eeb67d95f", size = 10927962, upload-time = "2026-07-18T03:38:44.302Z" },
    { url = "https://files.pythonhosted.org/packages/0d/3a/3d5e1f42dc761bf53401a62a83ff93389b37de9d2c093b2a3aa49ac34f1b/matplotlib-3.11.1-cp313-cp313-win_amd64.whl", hash = "sha256:68408341f2312836fbbdf6b3c78047f65b2d8752f5fd221c3e72d348f5b34f8b", size = 9334074, upload-time = "2026-07-18T03:38:46.616Z" },
    { url = "https://files.pythonhosted.org/packages/e2/db/3f5ea5a5b64060ef5e1ff60a19170423e41ce21b8497a6fe15a36e0b43e3/matplotlib-3.11.1-cp313-cp313-win_arm64.whl", hash = "sha256:0c1f44890d435c1b4ef52f701ad5828cb450ea97bcc83918fda6be74965d6cd2", size = 9007662, upload-time = "2026-07-18T03:38:49.112Z" },
    { url = "https://files.pythonhosted.org/packages/98/6e/c7ae5e0531425b69c0826b00ebbc264c85cab853f1cd6e096c9983c2cdc1/matplotlib-3.11.1-cp313-cp313t-macosx_10_13_x86_64.whl", hash = "sha256:5e510088c27a89d53580a752f959146893563e63c330e161d159b0fee652af6f", size = 9503790, upload-time = "2026-07-18T03:38:51.527Z" },
    { url = "https://files.pythonhosted.org/packages/92/79/15be162e0a2ed546939674e2e97d0e33ec2447d86d4d4e611fa295bb178c/matplotlib-3.11.1-cp313-cp313t-macosx_11_0_arm64.whl", hash = "sha256:1524e2bdd48a93557aa47ddcfe9c225dfdd57d5a01a5c49128c20f0632980ee1", size = 9336148, upload-time = "2026-07-18T03:38:53.564Z" },
    { url = "https://files.pythonhosted.org/packages/6a/7f/36ffe144fc4aacfe0e3ed2318f72b6755d1e73b041d619b4d393e60f5a66/matplotlib-3.11.1-cp313-cp313t-manylinux2014_x86_64.manylinux_2_17_x86_64.whl", hash = "sha256:11664c551345553db92e61cae6cf1376f138f8c47cafdf13b64b18f3e3e9e464", size = 10049244, upload-time = "2026-07-18T03:38:55.911Z" },
    { url = "https://files.pythonhosted.org/packages/ab/5f/55812d68c0a840d3a463638f48c00ab1fe338518ec49a640cb6473b444af/matplotlib-3.11.1-cp313-cp313t-manylinux_2_26_aarch64.manylinux_2_28_aarch64.whl", hash = "sha256:5e1f8922ba31959cf6a9dfb51be64b7f7bc582801a3957dc0c2f3afcd3537adf", size = 10860798, upload-time = "2026-07-18T03:38:58.282Z" },
    { url = "https://files.pythonhosted.org/packages/7a/64/cca444b4eb5e6c768c44fc5e1f0b5211f20ca2b282778051996e996a2bdf/matplotlib-3.11.1-cp313-cp313t-musllinux_1_2_x86_64.whl", hash = "sha256:83235693abde86e5e0129998f80ee39fc7f58e6d56a88fafb28a9278833e9d5f", size = 10943282, upload-time = "2026-07-18T03:39:00.465Z" },
    { url = "https://files.pythonhosted.org/packages/e5/0f/a49c329d394f2e9ef38506982107e8b04ecf94dd41a9d8423ff82cc737c7/matplotlib-3.11.1-cp313-cp313t-win_amd64.whl", hash = "sha256:9a076f4fc5cdc43fdf510f5981418d25c2db4973418d9f22d8bb3dc8045ada78", size = 9383532, upload-time = "2026-07-18T03:39:02.468Z" },
    { url = "https://files.pythonhosted.org/packages/e4/50/103e86afb806d8f64d04ede14e4cfc09dbfc25f512421ff85fdd6ebd59cf/matplotlib-3.11.1-cp313-cp313t-win_arm64.whl", hash = "sha256:216fbb93a74add02ddb4cb38ef5348f59ac00b3e84567eaf16598772d40e150a", size = 9059665, upload-time = "2026-07-18T03:39:04.607Z" },
    { url = "https://files.pythonhosted.org/packages/35/04/3079499fa8cb661ea66d13d6439d5a3ae6710a7afd5c7f72e08914f275f8/matplotlib-3.11.1-cp314-cp314-macosx_10_15_x86_64.whl", hash = "sha256:30c492d4ba9448595b6fd8708c6725963f8148e25c0d8842948da5b05f0ee8d3", size = 9456022, upload-time = "2026-07-18T03:39:07.041Z" },
    { url = "https://files.pythonhosted.org/packages/53/a2/69acfe84ec1f32930e801a5782a07fc5c79c8c6599a507b806d859d5da8e/matplotlib-3.11.1-cp314-cp314-macosx_11_0_arm64.whl", hash = "sha256:ac104be2768ffdd8655db9e71b768cbb45f2b9aa7b450cf1595e8f65d3822319", size = 9285475, upload-time = "2026-07-18T03:39:09.562Z" },
    { url = "https://files.pythonhosted.org/packages/d3/b3/31b15a2ca56d4ddd6aaa1c884c2f51cf9a61cfaf5ca6f6fbd6343d38e6df/matplotlib-3.11.1-cp314-cp314-manylinux_2_26_aarch64.manylinux_2_28_aarch64.whl", hash = "sha256:6be943cb68bc6660ead58c55b3aa6366cba2ef7feb06460fbcce32360376f19f", size = 10847102, upload-time = "2026-07-18T03:39:11.532Z" },
    { url = "https://files.pythonhosted.org/packages/64/0d/a17e966e620545c1548125af0b29ac812dd17b197a18a7462ac12fa859ee/matplotlib-3.11.1-cp314-cp314-manylinux_2_27_x86_64.manylinux_2_28_x86_64.whl", hash = "sha256:5af0dcda57d471440a7b5b623e70e0a61003518443d9098f211a96ecfbbc25be", size = 11131087, upload-time = "2026-07-18T03:39:13.764Z" },
    { url = "https://files.pythonhosted.org/packages/97/c5/5e100efdd67abb7de20befaa333612ef9bfc63417fb71398f904f25d083c/matplotlib-3.11.1-cp314-cp314-musllinux_1_2_x86_64.whl", hash = "sha256:3d3fd84082b1afbd9398466c81309e20045be20d48fe0fb18c43504d164cbbb2", size = 10929036, upload-time = "2026-07-18T03:39:16.888Z" },
    { url = "https://files.pythonhosted.org/packages/ce/04/d719a0a36930ecc8dfc801ff340f9dcfc4223f8ca5d39d06b4020032fff8/matplotlib-3.11.1-cp314-cp314-win_amd64.whl", hash = "sha256:9601a1e90be21e4884c53b4f3dc3ee0544654946f9975258d691f1c2e2f119c6", size = 9489571, upload-time = "2026-07-18T03:39:19.449Z" },
    { url = "https://files.pythonhosted.org/packages/48/65/facabdc2f1f6caba7e856db64dfedddca25f7608df07d96a1c8fd114fd3b/matplotlib-3.11.1-cp314-cp314-win_arm64.whl", hash = "sha256:ae30c6109848ac0f9fa36c5d6270938487614c47ba31860bd5361266dabc5685", size = 9164486, upload-time = "2026-07-18T03:39:21.424Z" },
    { url = "https://files.pythonhosted.org/packages/88/dd/18da6cd01cf96354534f98c468a25380c68ce582a2c9dd0cae12b04af4f2/matplotlib-3.11.1-cp314-cp314t-macosx_10_15_x86_64.whl", hash = "sha256:dadfe80797174e2984aae3be0b77594a3c72d2c0a40fbd4a0de48d2728caf3ae", size = 9504876, upload-time = "2026-07-18T03:39:23.633Z" },
    { url = "https://files.pythonhosted.org/packages/79/b0/f0b63555a18b79d038c81fd6126f35fc4dfce0eaff48d96103348c7cf935/matplotlib-3.11.1-cp314-cp314t-macosx_11_0_arm64.whl", hash = "sha256:89b193b255f4f6f7948dbcee3691f4f341ab05d9a8874a67b45ddb4182922eda", size = 9336120, upload-time = "2026-07-18T03:39:25.797Z" },
    { url = "https://files.pythonhosted.org/packages/c6/dd/f210ec7c4a6f198d5567237048a93d0811fb5a1f1691f13320e592f95b41/matplotlib-3.11.1-cp314-cp314t-manylinux_2_26_aarch64.manylinux_2_28_aarch64.whl", hash = "sha256:191163532cdefcb1571ca38a6d7e6474baccde64495783e6ba47aa07ec4b9bbb", size = 10858033, upload-time = "2026-07-18T03:39:27.999Z" },
    { url = "https://files.pythonhosted.org/packages/ec/d2/d6d5324507c5fbb316db48e258c09c2807f3de03d9af47017e120070926f/matplotlib-3.11.1-cp314-cp314t-manylinux_2_27_x86_64.manylinux_2_28_x86_64.whl", hash = "sha256:9fdf1c818ab05d0e74002091ddaf414478a3a449ec9d51c8976d45be7e3a01e2", size = 11141827, upload-time = "2026-07-18T03:39:30.092Z" },
    { url = "https://files.pythonhosted.org/packages/0f/68/3c22e9320bdce2c4d2f1320643ef706db7a24cb7420eea28b97a2d67f5a8/matplotlib-3.11.1-cp314-cp314t-musllinux_1_2_x86_64.whl", hash = "sha256:b937b9dba5f5f6c1e31c47abe2186c865c0914fd18f2ce0dfc39c9adcef5951d", size = 10943061, upload-time = "2026-07-18T03:39:32.356Z" },
    { url = "https://files.pythonhosted.org/packages/f6/4a/907ed190ee81a9df581e0ed5456134fc0f7cb55ffcfda2f9e54ca900761c/matplotlib-3.11.1-cp314-cp314t-win_amd64.whl", hash = "sha256:f2912f647f3fbe1ccf085f91e213936f9101bead81a5e670565b1f1b3712f4fb", size = 9540074, upload-time = "2026-07-18T03:39:34.789Z" },
    { url = "https://files.pythonhosted.org/packages/23/d4/97c19b77e0a6e3b48581185bb65088f431cd20186076cc0f650a1757ea46/matplotlib-3.11.1-cp314-cp314t-win_arm64.whl", hash = "sha256:54d47b8ae8b579633a3902ca5b4ad6c1e132a5626d64447b2e22a66394e79987", size = 9213472, upload-time = "2026-07-18T03:39:37.141Z" },
    { url = "https://files.pythonhosted.org/packages/ee/38/ceb1d637c4db6d06141f3739e93af3321e7caaabe69b57ae48ffe3ee95b1/matplotlib-3.11.1-pp311-pypy311_pp73-macosx_10_15_x86_64.whl", hash = "sha256:427258425f9a3fc4ed79a91f9e9b9aaf5a82cb6571e85dc14063cc6fbb993741", size = 9438045, upload-time = "2026-07-18T03:39:39.491Z" },
    { url = "https://files.pythonhosted.org/packages/89/25/72ad8b58602d3a6ef1dfc4b65ecd01634ab65a2bdf494c9fe0e966dbf081/matplotlib-3.11.1-pp311-pypy311_pp73-macosx_11_0_arm64.whl", hash = "sha256:1ac697e591c11b6ad04679a73c2d2f9980fe9d9f0311fb414a2e329706343dfb", size = 9266127, upload-time = "2026-07-18T03:39:41.597Z" },
    { url = "https://files.pythonhosted.org/packages/8a/6d/69552382fcc8e93d1f2763ef2665980a900a48b7f3a4c57ed290726d1cbc/matplotlib-3.11.1-pp311-pypy311_pp73-manylinux2014_x86_64.manylinux_2_17_x86_64.whl", hash = "sha256:e4b9ac2f1f607ecda2af90a5232beee2af7582fce1cc30c4b6a1b012dc21ee99", size = 10019439, upload-time = "2026-07-18T03:39:43.78Z" },
]

[[package]]
name = "matplotlib-inline"
version = "0.2.2"
source = { registry = "https://pypi.org/simple" }
dependencies = [
    { name = "traitlets" },
]
sdist = { url = "https://files.pythonhosted.org/packages/bd/c0/9f7c9a46090390368a4d7bcb76bb87a4a36c421e4c0792cdb53486ffac7a/matplotlib_inline-0.2.2.tar.gz", hash = "sha256:72f3fe8fce36b70d4a5b612f899090cd0401deddc4ea90e1572b9f4bfb058c79", size = 8150, upload-time = "2026-05-08T17:33:33.49Z" }
wheels = [
    { url = "https://files.pythonhosted.org/packages/41/09/5b161152e2d90f7b87f781c2e1267494aef9c32498df793f73ad0a0a494a/matplotlib_inline-0.2.2-py3-none-any.whl", hash = "sha256:3c821cf1c209f59fb2d2d64abbf5b23b67bcb2210d663f9918dd851c6da1fcf6", size = 9534, upload-time = "2026-05-08T17:33:32.055Z" },
]

[[package]]
name = "nbclient"
version = "0.11.0"
source = { registry = "https://pypi.org/simple" }
dependencies = [
    { name = "jupyter-client" },
    { name = "jupyter-core" },
    { name = "nbformat" },
    { name = "traitlets" },
]
sdist = { url = "https://files.pythonhosted.org/packages/28/a5/b3bae4b590c0cbcada2c63a34f7580024e834a8ba213e949a2f906705787/nbclient-0.11.0.tar.gz", hash = "sha256:04a134a5b087f2c5887f228aca155db50169b8cd9334dee6942c8e927e56081a", size = 62535, upload-time = "2026-06-05T07:52:41.746Z" }
wheels = [
    { url = "https://files.pythonhosted.org/packages/36/c9/94d73e5a01c5b926c3fa2496e97d7a8dc28ed5a77c0b2ed712f1a62e6694/nbclient-0.11.0-py3-none-any.whl", hash = "sha256:ef7fa0d59d6e1d41103933d8a445a18d5de860ca6b613b87b8574accdb3c2895", size = 25288, upload-time = "2026-06-05T07:52:40.115Z" },
]

[[package]]
name = "nbformat"
version = "5.11.1"
source = { registry = "https://pypi.org/simple" }
dependencies = [
    { name = "fastjsonschema" },
    { name = "jsonschema" },
    { name = "jupyter-core" },
    { name = "traitlets" },
]
sdist = { url = "https://files.pythonhosted.org/packages/31/72/b3446efab8756e7df4b8ec587f8e611cb5a7249e4323db480802f1d3be04/nbformat-5.11.1.tar.gz", hash = "sha256:32d4521c68c6e7d5b29c76defaeed9f42ea733142b9b19f88277ce10390b9c4d", size = 147775, upload-time = "2026-08-17T08:10:51.942Z" }
wheels = [
    { url = "https://files.pythonhosted.org/packages/1a/69/ee613f74085ca7103f79cd08d579c4f3177d1d26e5d3d9528d2d6536a707/nbformat-5.11.1-py3-none-any.whl", hash = "sha256:cc6698fa75f4fab8755ead786317815f13a6fee3b53311c0abb1a8b51d52f7ec", size = 79849, upload-time = "2026-08-17T08:10:50.18Z" },
]

[[package]]
name = "nest-asyncio2"
version = "1.7.2"
source = { registry = "https://pypi.org/simple" }
sdist = { url = "https://files.pythonhosted.org/packages/b4/73/731debf26e27e0a0323d7bda270dc2f634b398e38f040a09da1f4351d0aa/nest_asyncio2-1.7.2.tar.gz", hash = "sha256:1921d70b92cc4612c374928d081552efb59b83d91b2b789d935c665fa01729a8", size = 14743, upload-time = "2026-02-13T00:34:04.386Z" }
wheels = [
    { url = "https://files.pythonhosted.org/packages/c5/3c/3179b85b0e1c3659f0369940200cd6d0fa900e6cefcc7ea0bc6dd0e29ffb/nest_asyncio2-1.7.2-py3-none-any.whl", hash = "sha256:f5dfa702f3f81f6a03857e9a19e2ba578c0946a4ad417b4c50a24d7ba641fe01", size = 7843, upload-time = "2026-02-13T00:34:02.691Z" },
]

[[package]]
name = "numpy"
version = "2.4.6"
source = { registry = "https://pypi.org/simple" }
resolution-markers = [
    "python_full_version < '3.12' and sys_platform == 'win32'",
    "python_full_version < '3.12' and sys_platform == 'emscripten'",
    "python_full_version < '3.12' and sys_platform != 'emscripten' and sys_platform != 'win32'",
]
sdist = { url = "https://files.pythonhosted.org/packages/d0/ad/fed0499ce6a338d2a03ebae59cd15093910c8875328855781952abf6c2fe/numpy-2.4.6.tar.gz", hash = "sha256:f3a3570c4a2a16746ac2c31a7c7c7b0c186b95ce902e33db6f28094ed7387dda", size = 20735807, upload-time = "2026-05-18T23:37:14.07Z" }
wheels = [
    { url = "https://files.pythonhosted.org/packages/b3/49/ec46835a70be8fa6446c495126ac84fdb28cb2558e1620ffb87a10c8b64c/numpy-2.4.6-cp311-cp311-macosx_10_9_x86_64.whl", hash = "sha256:0280e0356c0829a18d9de1cb7eee50ec22ca639878d7240307ca0943d73cd2c4", size = 16969194, upload-time = "2026-05-18T23:33:13.503Z" },
    { url = "https://files.pythonhosted.org/packages/0e/0d/f5957185c0ee2f3e12f78715aa9e3b353fd83633316c8532b38faa37e3f6/numpy-2.4.6-cp311-cp311-macosx_11_0_arm64.whl", hash = "sha256:110f8b71aacb688ec69062bb7f6938a0f8acb01b7c1c4beb453c65b6d234584d", size = 14964111, upload-time = "2026-05-18T23:33:17.795Z" },
    { url = "https://files.pythonhosted.org/packages/ad/40/40a40ee0ddf7ceb782c49af278894b686e586d65d8c1889c8b5da01a3d7d/numpy-2.4.6-cp311-cp311-macosx_14_0_arm64.whl", hash = "sha256:4cfe66903cc32a9921a6733d96b19bb6abf310397581bbad89c228f5abaf0ee8", size = 5469159, upload-time = "2026-05-18T23:33:20.654Z" },
    { url = "https://files.pythonhosted.org/packages/63/13/f9a8046535cb21deae82f8d03de9617e08882d274fad2539630761888228/numpy-2.4.6-cp311-cp311-macosx_14_0_x86_64.whl", hash = "sha256:8155154c7c691289fe18f510b5d4657c68c67989f293f0535a91360392ff6538", size = 6798936, upload-time = "2026-05-18T23:33:22.987Z" },
    { url = "https://files.pythonhosted.org/packages/33/a8/6fa8c1a345a8c85dbb21932c447bee07c30a2c2a3f31e369c0a84b300147/numpy-2.4.6-cp311-cp311-manylinux_2_27_aarch64.manylinux_2_28_aarch64.whl", hash = "sha256:0ab0a9c4ffb1a6d95ef519fe4247dba8eb6b18ad93999f76b7f657039acabd47", size = 15966692, upload-time = "2026-05-18T23:33:26.62Z" },
    { url = "https://files.pythonhosted.org/packages/02/03/74fe2a4cb3817d94d86402f2506554130a2f01414e299b5a843e5a8a957f/numpy-2.4.6-cp311-cp311-manylinux_2_27_x86_64.manylinux_2_28_x86_64.whl", hash = "sha256:89cd468399cfd2504718f0ba50e410dca55a170b61a02ad92bb18c8a65186e93", size = 16918164, upload-time = "2026-05-18T23:33:29.955Z" },
    { url = "https://files.pythonhosted.org/packages/c5/80/3615be3313f7e7696609bc194b9f0101da809df79e859bdb84e0cd043f46/numpy-2.4.6-cp311-cp311-musllinux_1_2_aarch64.whl", hash = "sha256:c2d37ab77531417474168eb79d6d80b14f821a966818505d03013d0833edb7a8", size = 17322877, upload-time = "2026-05-18T23:33:34.724Z" },
    { url = "https://files.pythonhosted.org/packages/ca/ac/a691e0fe2675e370d0e08ff905adc49a1c8830e8cae03efe4477e92cd55d/numpy-2.4.6-cp311-cp311-musllinux_1_2_x86_64.whl", hash = "sha256:f407cb6b8e9d6d8c626bc73c945db1706035af8fd632295547bf1c9e46d092d6", size = 18651487, upload-time = "2026-05-18T23:33:38.217Z" },
    { url = "https://files.pythonhosted.org/packages/15/a7/9bc1cd626d7bf6869bfedf27b91b6ab5dd607758bf8e959d6fa80c6a59cb/numpy-2.4.6-cp311-cp311-win32.whl", hash = "sha256:ddea102b48f9e339f3948bf22040944184627a30fdf7f858667673b9c5f033c8", size = 6233945, upload-time = "2026-05-18T23:33:41.331Z" },
    { url = "https://files.pythonhosted.org/packages/c5/31/7fc6239c12bce7e931463251cca4426c465e1876ba3cc785402ef4dd8f4e/numpy-2.4.6-cp311-cp311-win_amd64.whl", hash = "sha256:1e254a00cdf42b1e4d5b3d68d33af63268d41340d8885df2ab6470f2e1500147", size = 12608406, upload-time = "2026-05-18T23:33:44.131Z" },
    { url = "https://files.pythonhosted.org/packages/27/83/140f85a466595a16382996a1bf06b2b54bcd597488921b0c9daaeeda72af/numpy-2.4.6-cp311-cp311-win_arm64.whl", hash = "sha256:ed9749eef4cbd126da3dc1d6bcb3a57f5eb7ac6a6484146bdbf743f552dfc577", size = 10479528, upload-time = "2026-05-18T23:33:50.725Z" },
    { url = "https://files.pythonhosted.org/packages/95/2a/3d7b5ac8aac24feaf9ad7ed58f45b0bbc06d37e4338ae84c9f2298b570f9/numpy-2.4.6-cp312-cp312-macosx_10_13_x86_64.whl", hash = "sha256:001fbb8e08d942dd57599e781f2472269ee7f2755fae407b4f67b2f0b17da3f1", size = 16689119, upload-time = "2026-05-18T23:33:54.065Z" },
    { url = "https://files.pythonhosted.org/packages/ea/12/92c4c131527599e8288d6918e888d88726f84d805d784b771f32408aeaef/numpy-2.4.6-cp312-cp312-macosx_11_0_arm64.whl", hash = "sha256:ebfb099f8dcf083deef3ac1ca4c1503f387cf76296fcb3816b66f5ecb5f54fdb", size = 14699246, upload-time = "2026-05-18T23:33:57.621Z" },
    { url = "https://files.pythonhosted.org/packages/ad/fe/c0a6b7b2ca128a8fb228575147073b660656734b8ebe4d76c8fd748dcc79/numpy-2.4.6-cp312-cp312-macosx_14_0_arm64.whl", hash = "sha256:3213d622a0283a39a93d188f3cf72b26862df52fbb4ca3697f51705016523d41", size = 5204410, upload-time = "2026-05-18T23:34:00.302Z" },
    { url = "https://files.pythonhosted.org/packages/f3/d4/9770d14ba719432bb90a421bfd443872ed0f70f7264b64bec12ea363d5fd/numpy-2.4.6-cp312-cp312-macosx_14_0_x86_64.whl", hash = "sha256:357cc07a6d7b0b182ff02249616a03742827ebb1277546b5c7cd7f7620a45698", size = 6551240, upload-time = "2026-05-18T23:34:02.852Z" },
    { url = "https://files.pythonhosted.org/packages/c9/c6/50a46a6205feba2343f1d6d17438107c5dc491ed1c736e6ea68689fd906b/numpy-2.4.6-cp312-cp312-manylinux_2_27_aarch64.manylinux_2_28_aarch64.whl", hash = "sha256:5f9fb9157b4ce2971008323afe46053787b526ef624fea915b261468a8421a0f", size = 15671012, upload-time = "2026-05-18T23:34:05.485Z" },
    { url = "https://files.pythonhosted.org/packages/99/60/14115e6364fa676c5397c2ad3004e527e9aa487abf5d0706ec81bbd08529/numpy-2.4.6-cp312-cp312-manylinux_2_27_x86_64.manylinux_2_28_x86_64.whl", hash = "sha256:90f9849678c75fe7afa2d348ac842c168b0a4d3d61919687216dfc547976d853", size = 16645538, upload-time = "2026-05-18T23:34:09.265Z" },
    { url = "https://files.pythonhosted.org/packages/ae/c5/693cbe59e57db94d2231fa519ca3978dc9e19da5a8f088588f5c6e947ff2/numpy-2.4.6-cp312-cp312-musllinux_1_2_aarch64.whl", hash = "sha256:c1a2af6c6ef86344a6b0db6b97834208bf598db514f2b155042439b62605601a", size = 17020706, upload-time = "2026-05-18T23:34:13.053Z" },
    { url = "https://files.pythonhosted.org/packages/ef/fc/85b7c4eff9b4966ade25c2273cf7e7012e92366c032058653934b37de044/numpy-2.4.6-cp312-cp312-musllinux_1_2_x86_64.whl", hash = "sha256:e5805d5a22fd19c8ccff10a9561f9df94436b0545619ea579db2d3c35294bce2", size = 18368541, upload-time = "2026-05-18T23:34:17.024Z" },
    { url = "https://files.pythonhosted.org/packages/f6/81/e1b27545deedce7f4a0b348618c6b62d74e36a4dc9ccd42f3eb2f85eee32/numpy-2.4.6-cp312-cp312-win32.whl", hash = "sha256:e3eeb0aabd6bd5ce64faae67e9935203a6991b4bc2a485a767fbafb2c5125f45", size = 5962825, upload-time = "2026-05-18T23:34:20.3Z" },
    { url = "https://files.pythonhosted.org/packages/ab/ca/feab00bd44aa5fe1ad2c18f08b4d3bb92e26484b0b1d1443897809ed528c/numpy-2.4.6-cp312-cp312-win_amd64.whl", hash = "sha256:d8e8286dd7cea7895157318d1b91cdacac64c479f3cbc8dce548331728484751", size = 12321687, upload-time = "2026-05-18T23:34:23.095Z" },
    { url = "https://files.pythonhosted.org/packages/63/cf/5a6d34850a39d1093558564f77ee8e8e0bee5061151b8f05a55711001ec7/numpy-2.4.6-cp312-cp312-win_arm64.whl", hash = "sha256:4081eb135ac24158bd51cdfbef16f1c64df7063b1143f24731387137c092bec8", size = 10221482, upload-time = "2026-05-18T23:34:25.876Z" },
    { url = "https://files.pythonhosted.org/packages/fb/82/bdab26d7438c6791ca31b7c024ca37c1eab8b726ba236129005cd4a06e45/numpy-2.4.6-cp313-cp313-macosx_10_13_x86_64.whl", hash = "sha256:511dbaf848decaaaf4b4ca48032619fb3138710c4bf7da7617765edad1ef96b0", size = 16684648, upload-time = "2026-05-18T23:34:29.41Z" },
    { url = "https://files.pythonhosted.org/packages/1b/30/a80189bcc7f5e4258b3fbc3968d909d1756f54d023299ecc39ad6fdb9ef8/numpy-2.4.6-cp313-cp313-macosx_11_0_arm64.whl", hash = "sha256:bf162abab1c1a736333192707cef898e735a5ca00f38f27eeedf44b39d9e85eb", size = 14693902, upload-time = "2026-05-18T23:34:33.013Z" },
    { url = "https://files.pythonhosted.org/packages/97/12/70b5d0d7c15e1ebb8a6a84a8caa1d19e181d84fb58bb6d70aca29099dec1/numpy-2.4.6-cp313-cp313-macosx_14_0_arm64.whl", hash = "sha256:043191bfa8eab18c776647b62723ac9dddece59743b13f49b2016094129c2b3f", size = 5198992, upload-time = "2026-05-18T23:34:36.132Z" },
    { url = "https://files.pythonhosted.org/packages/ba/8c/ebd2a8f8a83541f8d38cc5667e8c2b69cecfd30da6e45693e8158857d44b/numpy-2.4.6-cp313-cp313-macosx_14_0_x86_64.whl", hash = "sha256:6180d8b35af935aed8ece3a85e0a43f87393ae0ac87c8d2c8bd2c993f7270ef3", size = 6546944, upload-time = "2026-05-18T23:34:38.484Z" },
    { url = "https://files.pythonhosted.org/packages/bb/c5/7b863a97a91671a0338f4253bd3b5a3d3852f0692dae91711c9f4a10e787/numpy-2.4.6-cp313-cp313-manylinux_2_27_aarch64.manylinux_2_28_aarch64.whl", hash = "sha256:72fbe16c6fac95aedf5937fa873445cec2110be35d8a4e9433d7501fd98dae6b", size = 15669392, upload-time = "2026-05-18T23:34:41.257Z" },
    { url = "https://files.pythonhosted.org/packages/a5/9d/3584b9984ca4c047aea75214ce1a4c4c73d849bd71b604264b7f5653f8a8/numpy-2.4.6-cp313-cp313-manylinux_2_27_x86_64.manylinux_2_28_x86_64.whl", hash = "sha256:a7830bab239b79cda9c08c2da014761cafb48da6150e1da17ac06283f43b6089", size = 16633220, upload-time = "2026-05-18T23:34:45.075Z" },
    { url = "https://files.pythonhosted.org/packages/05/ae/7c67fba23bd98caec7c99261f3a16072ade14813486b0282cb29846de832/numpy-2.4.6-cp313-cp313-musllinux_1_2_aarch64.whl", hash = "sha256:ef4aea96ce4d3b074422cb4f2f64e216bf9e213004bb58ecfdf50ea02ea8eb9a", size = 17020800, upload-time = "2026-05-18T23:34:49.065Z" },
    { url = "https://files.pythonhosted.org/packages/d9/5d/3b6725cb31d983c5e66916f5d36f6d7e5521129e4c4404d64f918292a5b6/numpy-2.4.6-cp313-cp313-musllinux_1_2_x86_64.whl", hash = "sha256:dfa20cc6ca228e6b155b11da03825975ce66aea520985dbbddf0f2a5a495c605", size = 18357600, upload-time = "2026-05-18T23:34:52.709Z" },
    { url = "https://files.pythonhosted.org/packages/f7/da/2ccc6c2fe8898dee01d90c75c5f5f914a23daf99e3e0f59516a08760c8b5/numpy-2.4.6-cp313-cp313-win32.whl", hash = "sha256:56b39e5e0622a09a25bf5baf62f4bcf0cb8a41ae6e2819cf49bbc5a74c083f91", size = 5961134, upload-time = "2026-05-18T23:34:55.618Z" },
    { url = "https://files.pythonhosted.org/packages/b5/cd/9cc4dc876fb065d5c220aae4d5e14826b2715331bb7618ce1fb07a679d99/numpy-2.4.6-cp313-cp313-win_amd64.whl", hash = "sha256:c4fc99836233ea196540b17ab0983aff60ed07941751930f5f4d05bc3b3b7359", size = 12318598, upload-time = "2026-05-18T23:34:58.928Z" },
    { url = "https://files.pythonhosted.org/packages/39/1e/c0bcba1f8694116485fe28fd1be698c278fcda4141c5b0e53a2aed8b12a8/numpy-2.4.6-cp313-cp313-win_arm64.whl", hash = "sha256:a7c711e21628b52034bb5ab8d1bce291f752fcc5e92accc615778acee1ff4778", size = 10222272, upload-time = "2026-05-18T23:35:02.167Z" },
    { url = "https://files.pythonhosted.org/packages/63/6d/cc5619247c8f4204e507f5883528372e4ac4bb189e579fb859a12e480b1f/numpy-2.4.6-cp313-cp313t-macosx_11_0_arm64.whl", hash = "sha256:112b06a867b235ef466ed3508ddf0238050df9c727cafb5301ac385b899189a1", size = 14821197, upload-time = "2026-05-18T23:35:05.468Z" },
    { url = "https://files.pythonhosted.org/packages/00/58/f1c39161c87d9e9bed660f1ed4bafc0e403d5ec9650b6dd77aead07d489b/numpy-2.4.6-cp313-cp313t-macosx_14_0_arm64.whl", hash = "sha256:eaf7fa2de5c0be8ae6ff8e9bea2ccd725e980541244521d8d4b5f3354a27babe", size = 5326287, upload-time = "2026-05-18T23:35:08.693Z" },
    { url = "https://files.pythonhosted.org/packages/af/57/3917ab0fd97f271a8694513581b8a36c655f111c446852c302f04ccdb6fc/numpy-2.4.6-cp313-cp313t-macosx_14_0_x86_64.whl", hash = "sha256:7265a2f3d436e54ef9f2b52b5c937e6be778781bd97a590319d7348f1c1ca997", size = 6646763, upload-time = "2026-05-18T23:35:11.459Z" },
    { url = "https://files.pythonhosted.org/packages/eb/0f/037e64c494b67581ae18193d770adef354c41f3f2c8ebf865602d949bf8f/numpy-2.4.6-cp313-cp313t-manylinux_2_27_aarch64.manylinux_2_28_aarch64.whl", hash = "sha256:f74a575920ab21fe304421a3fc28793d82e299cae9eccb37084e9fc7f3617c20", size = 15728070, upload-time = "2026-05-18T23:35:14.79Z" },
    { url = "https://files.pythonhosted.org/packages/21/a6/5d2bae9c9542eb4df16dc9c46dc79c186e9bad53805dfa5399a6023c6db0/numpy-2.4.6-cp313-cp313t-manylinux_2_27_x86_64.manylinux_2_28_x86_64.whl", hash = "sha256:ede83e07a75dd06bc501566c1eca2afc0d61677c1472ac9ad93fdee6e638a48d", size = 16681752, upload-time = "2026-05-18T23:35:18.836Z" },
    { url = "https://files.pythonhosted.org/packages/92/14/23d1dfb410ae362cd59ce53e936b1513d545eb40db3949ced632e19a459e/numpy-2.4.6-cp313-cp313t-musllinux_1_2_aarch64.whl", hash = "sha256:68bb27509ac1b9a3443094260f6326150663b06abe40b73a2f81160623da5b67", size = 17086024, upload-time = "2026-05-18T23:35:22.52Z" },
    { url = "https://files.pythonhosted.org/packages/4b/6e/23595a2c642cdf3bc567877064bdd7f91c8b0038a4453cf2daf7248eafe9/numpy-2.4.6-cp313-cp313t-musllinux_1_2_x86_64.whl", hash = "sha256:a0df0043bdb289bde1f62da130d20df23d58b45429f752bc7a8fc5325a225ecd", size = 18403398, upload-time = "2026-05-18T23:35:26.398Z" },
    { url = "https://files.pythonhosted.org/packages/8a/90/0ac3bc947217e66dec77e7cbc6a1979d1af70b6461b82f620d3bccd5e4c8/numpy-2.4.6-cp313-cp313t-win32.whl", hash = "sha256:29a287e0cf63ff528da061de6b9f64a4618da591ca1046aafc54062e40ca7eab", size = 6084971, upload-time = "2026-05-18T23:35:29.387Z" },
    { url = "https://files.pythonhosted.org/packages/77/71/5673e351671a1d2bd6063b91b44f70c0affea7d1516fa7a6572941ba4aa1/numpy-2.4.6-cp313-cp313t-win_amd64.whl", hash = "sha256:25c692919ac5a01f170a3bfcd62d745b24fd095c353d50812637d6fcab442e75", size = 12458532, upload-time = "2026-05-18T23:35:32.175Z" },
    { url = "https://files.pythonhosted.org/packages/3f/88/19d3503c5046e688f049274b27a3ef3d771152fa80d3ba3d01a3dff61abe/numpy-2.4.6-cp313-cp313t-win_arm64.whl", hash = "sha256:1e978ec1e8bd0e0e4de6bb75de9d30cbb74db6b6a2bb727618613703ca0167dd", size = 10291881, upload-time = "2026-05-18T23:35:35.465Z" },
    { url = "https://files.pythonhosted.org/packages/f8/91/3ab2044d05fd16d343c5ac2e69b127f1b2854040dd20b193257c78028bd3/numpy-2.4.6-cp314-cp314-macosx_10_15_x86_64.whl", hash = "sha256:06ca2f61ec4385a07a6977c55ba998a4466c123642b4a32694d3128fce18c079", size = 16683458, upload-time = "2026-05-18T23:35:38.353Z" },
    { url = "https://files.pythonhosted.org/packages/8e/62/764ce66fa4147ae6d73071a3abf804ffe606f174618697c571acdf26a7c9/numpy-2.4.6-cp314-cp314-macosx_11_0_arm64.whl", hash = "sha256:38efbc8de75c7a0fc1ac190162d892787f3f47b57cc291231aafee36b80982b7", size = 14704559, upload-time = "2026-05-18T23:35:42.14Z" },
    { url = "https://files.pythonhosted.org/packages/60/61/23f27c172f022e04025b7dc2367f4d63c1a398120607ec896228649a6f48/numpy-2.4.6-cp314-cp314-macosx_14_0_arm64.whl", hash = "sha256:d581b735e177fdcdce6fed8e7e8880a3fb6ee4e3653a3ac6af01c6f4c03effc5", size = 5209716, upload-time = "2026-05-18T23:35:45.377Z" },
    { url = "https://files.pythonhosted.org/packages/03/71/21cf70dc6ea3e3acb95fc53a265b2fc248b981f0194ceb5b475271b8809d/numpy-2.4.6-cp314-cp314-macosx_14_0_x86_64.whl", hash = "sha256:0a041d3d761dc3c35cc56ce0351506a02bcbc25f7b169f652435141a17db9096", size = 6543947, upload-time = "2026-05-18T23:35:47.926Z" },
    { url = "https://files.pythonhosted.org/packages/d5/91/64288395ee1799bd2e0b04a305dce9666da90c961e1f3fe982a05ee1c036/numpy-2.4.6-cp314-cp314-manylinux_2_27_aarch64.manylinux_2_28_aarch64.whl", hash = "sha256:40fdc1ae7125e518ea98e53e69a4ebc27e1fd50510c47b7ea130cf21e5e1d42b", size = 15685197, upload-time = "2026-05-18T23:35:50.863Z" },
    { url = "https://files.pythonhosted.org/packages/f3/eb/ebffaa97dc55502df69584a8f0dcf07f69a3e0b3e2323670a2722db9aa39/numpy-2.4.6-cp314-cp314-manylinux_2_27_x86_64.manylinux_2_28_x86_64.whl", hash = "sha256:a2c306dea656c12c68f51f4cea133cbe78ca7435eb28c735eac1d3ebe73be6e8", size = 16638245, upload-time = "2026-05-18T23:35:54.752Z" },
    { url = "https://files.pythonhosted.org/packages/b8/0b/54f9da33128d7e350fab89c7455902eeae70349ee52bddb448dc4a576f45/numpy-2.4.6-cp314-cp314-musllinux_1_2_aarch64.whl", hash = "sha256:33111801a01c12a8a1e3721f0a9232f8cfc8ae2c6b7098167e6f623c6073f402", size = 17036587, upload-time = "2026-05-18T23:35:58.355Z" },
    { url = "https://files.pythonhosted.org/packages/b6/f0/fdebc1052db1cc37c64beb22072d67cd6d1c71adca1299f53dec2b5e20d3/numpy-2.4.6-cp314-cp314-musllinux_1_2_x86_64.whl", hash = "sha256:ae506e6902902557576a26ff33eda8695e7ecb3cb36c3b573a0765dee114ebdb", size = 18363226, upload-time = "2026-05-18T23:36:02.845Z" },
    { url = "https://files.pythonhosted.org/packages/aa/b4/298628d98c72b57e57f7165ae6a481a1deaf6f3c28262a6e4c739c275930/numpy-2.4.6-cp314-cp314-win32.whl", hash = "sha256:aaf159caa35993cb1f56fb9b8e4610d35758e7ca005412eb1daa856a78c9c4b1", size = 6010196, upload-time = "2026-05-18T23:36:05.92Z" },
    { url = "https://files.pythonhosted.org/packages/df/ac/46de6dda46478f7942f839e094970be2d4a861e005c4b3bf07c92e291a09/numpy-2.4.6-cp314-cp314-win_amd64.whl", hash = "sha256:b507f5c4c1d508876d1819b6bf9a49d365b96320b5d4993426b33a23ca4b8261", size = 12450334, upload-time = "2026-05-18T23:36:09.107Z" },
    { url = "https://files.pythonhosted.org/packages/78/92/b8b798ac784102c0da830d2257d59358e3d3d90d1e2b3f2575dad976c5cf/numpy-2.4.6-cp314-cp314-win_arm64.whl", hash = "sha256:6f41ae150c4e32db4f3310cdaf64b1593a03dbabe29eec77fc9b50fe64061df6", size = 10495678, upload-time = "2026-05-18T23:36:12.766Z" },
    { url = "https://files.pythonhosted.org/packages/30/34/ec28d1aa8115971537c01469ab2011ee96827930f0a124de1000cc2a7ed7/numpy-2.4.6-cp314-cp314t-macosx_11_0_arm64.whl", hash = "sha256:ece3d2cfe132e7d51f44a832b303895e6f2d499c5e74dfbdb06ee246147a304a", size = 14823672, upload-time = "2026-05-18T23:36:16.473Z" },
    { url = "https://files.pythonhosted.org/packages/16/bd/f6d1fede4e54e8042a7ff97bb495510f3c220f94bcd9e8b228e87c92cc0d/numpy-2.4.6-cp314-cp314t-macosx_14_0_arm64.whl", hash = "sha256:e3e5193ef5a3dc73bceee50f7fdc2c90dbb76c42df8d8fae3d1067a583df579e", size = 5328731, upload-time = "2026-05-18T23:36:19.767Z" },
    { url = "https://files.pythonhosted.org/packages/f4/f0/e105b9e2fd728a9910103884decd6951d9dd73896b914a98d9a231de02ee/numpy-2.4.6-cp314-cp314t-macosx_14_0_x86_64.whl", hash = "sha256:17f9ade344e7d9b464a084d69bcf18fc691cb1db67c62ed80820bf4926d78f0e", size = 6649805, upload-time = "2026-05-18T23:36:22.266Z" },
    { url = "https://files.pythonhosted.org/packages/82/dd/1206a7ca6ab15e3f02069707ca96222e202af681bb73756da7527f3cb837/numpy-2.4.6-cp314-cp314t-manylinux_2_27_aarch64.manylinux_2_28_aarch64.whl", hash = "sha256:9cd5ffd25db4e7ba6a375693b3fc0fc1791ec636c17db3720da19bde7180ec43", size = 15730496, upload-time = "2026-05-18T23:36:25.713Z" },
    { url = "https://files.pythonhosted.org/packages/51/e7/38d3ea825dcab85a591734decb2f6c67caa7c8367d374df1a1c3842f9b07/numpy-2.4.6-cp314-cp314t-manylinux_2_27_x86_64.manylinux_2_28_x86_64.whl", hash = "sha256:7d92c3819208a60205a12a245c91ad70cb0a85336659b19b834205573ac8456e", size = 16679616, upload-time = "2026-05-18T23:36:29.652Z" },
    { url = "https://files.pythonhosted.org/packages/93/b7/caabfdf53edf663e0b4eb74d7d405d83baef09eb5e83bcd32d601d72b93e/numpy-2.4.6-cp314-cp314t-musllinux_1_2_aarch64.whl", hash = "sha256:e85b752a1e912b70eaad4fafbd4d1238007ab221de2009b9a2f5ae7461239895", size = 17085145, upload-time = "2026-05-18T23:36:33.449Z" },
    { url = "https://files.pythonhosted.org/packages/f9/45/68d7c33a6bcf3e5aa3bdbd57a367e6f615286dfd6482f97e8ffeb734306e/numpy-2.4.6-cp314-cp314t-musllinux_1_2_x86_64.whl", hash = "sha256:29cb7f67d10b479ff07c17d33e39f78c07f71c40ef30d63c153d340e96cd3fb4", size = 18403813, upload-time = "2026-05-18T23:36:37.369Z" },
    { url = "https://files.pythonhosted.org/packages/9c/50/0753655aa844c99cd9e018aacf76f130f1bd81d881bb74bc0aef5d73a8ba/numpy-2.4.6-cp314-cp314t-win32.whl", hash = "sha256:260a5d70215b61ab4fadf5c7baacd64821842975eea312125ed3c39a6391b063", size = 6156982, upload-time = "2026-05-18T23:36:40.817Z" },
    { url = "https://files.pythonhosted.org/packages/b2/d4/7c67becf668f973cb490cec3e98dfd799d866f9c989a54d355672cfa0db6/numpy-2.4.6-cp314-cp314t-win_amd64.whl", hash = "sha256:81a1cca95ed5bb92aa8b10dd2cdc9a0d3853a50fad926c28b5d7e8ea54389627", size = 12638908, upload-time = "2026-05-18T23:36:43.996Z" },
    { url = "https://files.pythonhosted.org/packages/43/bb/e1c71a4295b1b1d1393d50dbb4f2a36283c6859d9d3892e84f00ec5a91d5/numpy-2.4.6-cp314-cp314t-win_arm64.whl", hash = "sha256:0c9136e14ed34a9e343a31c533d78a9813a69a3148332bce5e9821cb2f996e66", size = 10565867, upload-time = "2026-05-18T23:36:47.114Z" },
    { url = "https://files.pythonhosted.org/packages/de/12/b422cc84439adc0d00de605bf4a308890ae5c26f2c71fbd73e5d08fbb0dd/numpy-2.4.6-pp311-pypy311_pp73-macosx_10_15_x86_64.whl", hash = "sha256:55cced7c52e981362f708ad635198e97a752dfba412cc03c23bbf3bd8d5cd662", size = 16847511, upload-time = "2026-05-18T23:36:50.673Z" },
    { url = "https://files.pythonhosted.org/packages/44/53/f481bef68011740f8849418d82db07230e825013f31f4eef5ba5b805316a/numpy-2.4.6-pp311-pypy311_pp73-macosx_11_0_arm64.whl", hash = "sha256:d6da64deb6b8ed903e7560180a92f2d804ee1ba5eeb849ac2748b8c1aba1f6d7", size = 14889064, upload-time = "2026-05-18T23:36:53.879Z" },
    { url = "https://files.pythonhosted.org/packages/7f/57/42ed575c10ced8af951d426bc4e1f8aff16fd851db33f067036215a7f860/numpy-2.4.6-pp311-pypy311_pp73-macosx_14_0_arm64.whl", hash = "sha256:68a5124b13fa6cc2086764a20005d30bc0548146f7f5322f02fce212ca14317f", size = 5394157, upload-time = "2026-05-18T23:36:57.194Z" },
    { url = "https://files.pythonhosted.org/packages/6a/ef/f66cc724fcc36c1e364c67f51ae9146090b8b584f27d58b97fdae3edd737/numpy-2.4.6-pp311-pypy311_pp73-macosx_14_0_x86_64.whl", hash = "sha256:948424b06129ce883307e8cff868c31396d8dc7630a59c61d70d98dbe70f222c", size = 6708728, upload-time = "2026-05-18T23:36:59.575Z" },
    { url = "https://files.pythonhosted.org/packages/1a/9c/c531f2293b91265d8b48e9b329f54fdd7ffae73cb4134ea10cca4237e9cc/numpy-2.4.6-pp311-pypy311_pp73-manylinux_2_27_aarch64.manylinux_2_28_aarch64.whl", hash = "sha256:5dbbdb29840ca3d91ee0fece42fc29278886d908280bfec0a5846c6f901a3eb0", size = 15798374, upload-time = "2026-05-18T23:37:02.674Z" },
    { url = "https://files.pythonhosted.org/packages/1a/b0/413077f6b1153ed3cba361401c6783bbad6114804a000cc22eb71c13e190/numpy-2.4.6-pp311-pypy311_pp73-manylinux_2_27_x86_64.manylinux_2_28_x86_64.whl", hash = "sha256:8ad03c0965fb3c692200e74d458ca28c1dbb4ce96f9a479a8aa041ad5fabca02", size = 16747286, upload-time = "2026-05-18T23:37:06.327Z" },
    { url = "https://files.pythonhosted.org/packages/15/ce/e5ec180bc41812edcd8daeb8639d205622c0e8c02259d8ab25a0201b3c2a/numpy-2.4.6-pp311-pypy311_pp73-win_amd64.whl", hash = "sha256:2803abfebfc990042cd494d8ce2d5f82e9d847af6d35ec486923aa19dbad5e73", size = 12504263, upload-time = "2026-05-18T23:37:09.715Z" },
]

[[package]]
name = "numpy"
version = "2.5.2"
source = { registry = "https://pypi.org/simple" }
resolution-markers = [
    "python_full_version >= '3.14' and sys_platform == 'win32'",
    "python_full_version >= '3.14' and sys_platform == 'emscripten'",
    "python_full_version >= '3.14' and sys_platform != 'emscripten' and sys_platform != 'win32'",
    "python_full_version >= '3.12' and python_full_version < '3.14' and sys_platform == 'win32'",
    "python_full_version >= '3.12' and python_full_version < '3.14' and sys_platform == 'emscripten'",
    "python_full_version >= '3.12' and python_full_version < '3.14' and sys_platform != 'emscripten' and sys_platform != 'win32'",
]
sdist = { url = "https://files.pythonhosted.org/packages/9a/80/db0b4559e57ec36362bedbb05530a87fafbcb6067708c946967a41d449e7/numpy-2.5.2.tar.gz", hash = "sha256:d482d171c406ae88c5b19cad3b6a1c4c5209f886ab74bc44c2c865c23f52d860", size = 20773161, upload-time = "2026-08-09T13:48:27.962Z" }
wheels = [
    { url = "https://files.pythonhosted.org/packages/69/72/dccb0aaf40972777283303919f613964227266d0c13adebb79ac124f1c3e/numpy-2.5.2-cp312-cp312-macosx_10_13_x86_64.whl", hash = "sha256:14e373cfc6387177e8409dac3c7159be8eb05cd77096cd7c950268b86f62831c", size = 16891693, upload-time = "2026-08-09T13:44:51.702Z" },
    { url = "https://files.pythonhosted.org/packages/60/2e/b5aee50a1f74ac815cf8331812cb8251e29024025de462e0c047641c614c/numpy-2.5.2-cp312-cp312-macosx_11_0_arm64.whl", hash = "sha256:4bbd96c833ecc8cc069ce518078fc8c60cb9cbfb0fea5b7a803ad65035596d03", size = 11903109, upload-time = "2026-08-09T13:44:55.501Z" },
    { url = "https://files.pythonhosted.org/packages/f3/f4/29e78102a80601cf034d4e9767022cffeca2c3b4c926e1754572ca95593d/numpy-2.5.2-cp312-cp312-macosx_14_0_arm64.whl", hash = "sha256:6e8172ddfcf5cf74b811d372b570b83c60bd2de87a6fbfbebdadb4a9bd9c6cbb", size = 5350202, upload-time = "2026-08-09T13:44:58.401Z" },
    { url = "https://files.pythonhosted.org/packages/11/4b/dcd3b7eadaf4035d2c7a4289d232523a6964f602598ef7674e4bd7291f93/numpy-2.5.2-cp312-cp312-macosx_14_0_x86_64.whl", hash = "sha256:65f188481f1669e26f62b701e8205d19e460fa4a9b52a1414ba382330e4a3414", size = 6687736, upload-time = "2026-08-09T13:45:00.813Z" },
    { url = "https://files.pythonhosted.org/packages/e5/21/4947e0e9d6c9fc2e2ff15b8949049ee44f63adb9cacc729ab8793f97e712/numpy-2.5.2-cp312-cp312-manylinux_2_27_aarch64.manylinux_2_28_aarch64.whl", hash = "sha256:8ee9c4eeb8454b3660a8b53493563c3e121c2fc94fbd72b848ef814ed7b676a9", size = 15612696, upload-time = "2026-08-09T13:45:04.151Z" },
    { url = "https://files.pythonhosted.org/packages/3a/5f/62d28cf019460c7f1394105b4d49d9911a9c444cb77ab0bd95a204c5a6de/numpy-2.5.2-cp312-cp312-manylinux_2_27_x86_64.manylinux_2_28_x86_64.whl", hash = "sha256:3cdec01fa790a186d430433fdd4d4ffb70eed6f0eeb4bf05c8dbe2dce0a9bcb8", size = 16722264, upload-time = "2026-08-09T13:45:07.714Z" },
    { url = "https://files.pythonhosted.org/packages/14/25/3f0be4c1b9fdf5dd5e708a6806978564d7c46a055c000496309ff2a2f8af/numpy-2.5.2-cp312-cp312-musllinux_1_2_aarch64.whl", hash = "sha256:7999d4ddb0c4025018373fd787510d46e04c769467af22869707b3c1cfd459ab", size = 16974396, upload-time = "2026-08-09T13:45:11.316Z" },
    { url = "https://files.pythonhosted.org/packages/22/72/6262cbdeeb45da9d971e40715f579d791603ba8ec0b5e2db1ac55454421d/numpy-2.5.2-cp312-cp312-musllinux_1_2_x86_64.whl", hash = "sha256:c1f017dc0875c9209d219f97feceb7d54c2661bb243deb4114478e1295808af7", size = 18476044, upload-time = "2026-08-09T13:45:14.869Z" },
    { url = "https://files.pythonhosted.org/packages/36/33/29208b8b075bde62d26a81d14b358c42b0f69b6cabd98d4ff97f37f22b05/numpy-2.5.2-cp312-cp312-win32.whl", hash = "sha256:d6a48072864e3324e194a8fbb3c657bcc5b5c869dbc64c9537b1d5c862572c0a", size = 6072817, upload-time = "2026-08-09T13:45:17.867Z" },
    { url = "https://files.pythonhosted.org/packages/7f/b9/87fea2769fe1c47c1b5b01d8310772c9d1a85d485de7cf386ef7a3332b02/numpy-2.5.2-cp312-cp312-win_amd64.whl", hash = "sha256:28ac63476ec7651484215ee7fa15a1f78b57c14621f01e392afe17b9a1390ce4", size = 12464674, upload-time = "2026-08-09T13:45:20.734Z" },
    { url = "https://files.pythonhosted.org/packages/14/52/032b97e00461ab0809bbe4c588b035620e5a14b8cdee47ecddefc7b17d33/numpy-2.5.2-cp312-cp312-win_arm64.whl", hash = "sha256:27650bb0e7140fa3d37b9923b4803645e0b125d190f326eecfd3f4dad8e8ade1", size = 10397131, upload-time = "2026-08-09T13:45:23.73Z" },
    { url = "https://files.pythonhosted.org/packages/f5/d2/6b24738a0ef4557d189b150046cd07823c50e4273e8aebd651222e24306f/numpy-2.5.2-cp313-cp313-macosx_10_13_x86_64.whl", hash = "sha256:8e4cb9a754c8a0c62eaa88273a5fba3391f4a610d1dee893c0755da31c083f15", size = 16886595, upload-time = "2026-08-09T13:45:27.323Z" },
    { url = "https://files.pythonhosted.org/packages/65/60/f2d208d366f263f39c6e69ed309290717aab41078b6d04c9be2a84fa2a07/numpy-2.5.2-cp313-cp313-macosx_11_0_arm64.whl", hash = "sha256:52c808f96484f5571a5cc863775ce50247c17dfb3b0361f8ed6b4b0456f80080", size = 11896845, upload-time = "2026-08-09T13:45:31.638Z" },
    { url = "https://files.pythonhosted.org/packages/3c/79/81e0bf24f4d020a2b1d5cd297a9f60c3f24eeb116f9bba5870443f7b6a4a/numpy-2.5.2-cp313-cp313-macosx_14_0_arm64.whl", hash = "sha256:29d81e97f668489cba8ebfd796b9bdd453525d35dd9e162e2daec94bf3fc7740", size = 5343880, upload-time = "2026-08-09T13:45:34.373Z" },
    { url = "https://files.pythonhosted.org/packages/ba/cc/e3141cf06d1a8a2c7e107543fe1269c1d1af760d4d683c0794a4ee1127c2/numpy-2.5.2-cp313-cp313-macosx_14_0_x86_64.whl", hash = "sha256:afb3f0632d6b2e3ba04dbce8d1e48d321b369138b73830b5ca371a0e8d479d56", size = 6682264, upload-time = "2026-08-09T13:45:36.7Z" },
    { url = "https://files.pythonhosted.org/packages/29/f1/2a64a307d92c5d98f5255a4014eb43bb6103ee477087b61ecae44a3aa9b9/numpy-2.5.2-cp313-cp313-manylinux_2_27_aarch64.manylinux_2_28_aarch64.whl", hash = "sha256:0aadf13b60048d501e05fa699efaf7734e2494f3498a4c2a5521d822640324f3", size = 15609566, upload-time = "2026-08-09T13:45:39.518Z" },
    { url = "https://files.pythonhosted.org/packages/7b/44/59a1eb68e773c4098d107ef34a0dbdeca501d72ffcfbff9a7707343921ce/numpy-2.5.2-cp313-cp313-manylinux_2_27_x86_64.manylinux_2_28_x86_64.whl", hash = "sha256:29b86ff8a6cc556b47ec6b64b194815cc80e6bf5eedcc6cddfd65318cb0b4eee", size = 16709995, upload-time = "2026-08-09T13:45:43.661Z" },
    { url = "https://files.pythonhosted.org/packages/8a/4c/3e54d4ddbc359a1295f8b633e8106bcd4d7d4a206e82df051bdfb3058755/numpy-2.5.2-cp313-cp313-musllinux_1_2_aarch64.whl", hash = "sha256:6950c4b7dd562453090548ba7f5da7e59f57f85663f15d5dcc60e249192f7e59", size = 16972511, upload-time = "2026-08-09T13:45:47.094Z" },
    { url = "https://files.pythonhosted.org/packages/f2/9f/02e371638ebf19b66d46231e4be52999e87f32d1961b113bc45656608b22/numpy-2.5.2-cp313-cp313-musllinux_1_2_x86_64.whl", hash = "sha256:b9727f472d2f3888053b8a75ab0cb94745a9de224bb5846dbadc0092101bc71d", size = 18465609, upload-time = "2026-08-09T13:45:50.808Z" },
    { url = "https://files.pythonhosted.org/packages/eb/ae/ad6645abc7a3510fe48e8ea1ab4598166f500057ef4ebf38bfad4f1577de/numpy-2.5.2-cp313-cp313-win32.whl", hash = "sha256:4f9744f9fbdcea0bc552e8f19e1f141f811a3f9bc2be2cc6e86d982cab23e3f4", size = 6070204, upload-time = "2026-08-09T13:45:54.111Z" },
    { url = "https://files.pythonhosted.org/packages/15/20/f3489f86d81ea460b2bcdceaed094142ca6579f6be0ec527b781d39afe68/numpy-2.5.2-cp313-cp313-win_amd64.whl", hash = "sha256:85aaccb24182c25df891ad0ec333585967e115269d5f1b17f2c9ae005bc96657", size = 12460532, upload-time = "2026-08-09T13:45:57.167Z" },
    { url = "https://files.pythonhosted.org/packages/d5/21/35b31dde1b283b79de828b80f876afd8c94e28fe1e9c375f89e261cc4c0d/numpy-2.5.2-cp313-cp313-win_arm64.whl", hash = "sha256:bd68ece1553d2023c09a4226d9e41c586ad2d20594d1a456186c33513d2cb3f2", size = 10396725, upload-time = "2026-08-09T13:46:00.478Z" },
    { url = "https://files.pythonhosted.org/packages/ac/f8/c3b222bf075b50afd8e949a07a15c4b312a4a84bd8102a332bcd953cbbb4/numpy-2.5.2-cp314-cp314-macosx_10_15_x86_64.whl", hash = "sha256:d787cf769c3baeb5f6235e778edb52c08dfa923789b5958f28e6450f96107cb1", size = 16885180, upload-time = "2026-08-09T13:46:03.939Z" },
    { url = "https://files.pythonhosted.org/packages/17/e1/2c1d4b1987795a92b5bbf7c24fe249ab96aa2573ab0d7604802c189d7b86/numpy-2.5.2-cp314-cp314-macosx_11_0_arm64.whl", hash = "sha256:24b9dc2e3d84aa58523798805194e23e736f3f6ce2d1a5b92583ae734e6dbda8", size = 11907878, upload-time = "2026-08-09T13:46:07.045Z" },
    { url = "https://files.pythonhosted.org/packages/b9/ee/d08226fc858044355983a6e5b94f08ff6f3969e0a2b160a4a89f0ddb3445/numpy-2.5.2-cp314-cp314-macosx_14_0_arm64.whl", hash = "sha256:9e9413326d726c2545bfa65d2c0876871e8d8386e77f992c1d426e180bbd4323", size = 5354922, upload-time = "2026-08-09T13:46:10.04Z" },
    { url = "https://files.pythonhosted.org/packages/94/f0/6d3d933056440ebbc5e6bad92065fc6c26a48a84a36b1208580e94eea76c/numpy-2.5.2-cp314-cp314-macosx_14_0_x86_64.whl", hash = "sha256:60e902ac295855348a5ca2ea4c89108989a9f5fddfad3dfc0a8f36b10358567e", size = 6679168, upload-time = "2026-08-09T13:46:12.275Z" },
    { url = "https://files.pythonhosted.org/packages/c4/3b/ecd49dd90033cceb2704d88ca905d4d7d89b0e8c739608754ffd325fa820/numpy-2.5.2-cp314-cp314-manylinux_2_27_aarch64.manylinux_2_28_aarch64.whl", hash = "sha256:50e500dc868e9313530ce12ba470fe50ff3afe3d62993ed6eff652dacd555b65", size = 15624501, upload-time = "2026-08-09T13:46:15.322Z" },
    { url = "https://files.pythonhosted.org/packages/c7/99/461bd36dbdfac6c1c53efa370bd55a83227542d0d118f1677dbf1a3dacd5/numpy-2.5.2-cp314-cp314-manylinux_2_27_x86_64.manylinux_2_28_x86_64.whl", hash = "sha256:318b9a4c845dbea06708a29c84ee429cc3065048db34cdb799047643492050ee", size = 16713701, upload-time = "2026-08-09T13:46:18.949Z" },
    { url = "https://files.pythonhosted.org/packages/f9/9c/2b251df9e8a5d647b62b0cbc1b90a91850c1cf4859ecb532fd0b4eacff6c/numpy-2.5.2-cp314-cp314-musllinux_1_2_aarch64.whl", hash = "sha256:34c319e2963be042673fb46570501b2f06c41924e17e3563d58646b4380dfb68", size = 16986065, upload-time = "2026-08-09T13:46:23.006Z" },
    { url = "https://files.pythonhosted.org/packages/8f/25/20de43f53ff1390534a124475055a19f01fe10c920a0fd11b8e18d6d6052/numpy-2.5.2-cp314-cp314-musllinux_1_2_x86_64.whl", hash = "sha256:f06571a052127dc1b4e8b83029b4d1b20daa2b64a31cdd181fc6bc774e9000eb", size = 18470031, upload-time = "2026-08-09T13:46:27.102Z" },
    { url = "https://files.pythonhosted.org/packages/56/5e/0c577ca308d6da5eb79b546ba10bbe5b60148192194e2da060913b1de4f1/numpy-2.5.2-cp314-cp314-win32.whl", hash = "sha256:2cc779226e476d1e1f08c74068c419e60f41a9e0e069c92f6671d31d5c985e98", size = 6121028, upload-time = "2026-08-09T13:46:30.046Z" },
    { url = "https://files.pythonhosted.org/packages/15/5c/7bcbd5b11f94199073320410cddcbb80cee62415bfeb540874b265c2d922/numpy-2.5.2-cp314-cp314-win_amd64.whl", hash = "sha256:7587f53dfbd5edc0f7b87c6217b4c6d2d1f2ef9c3da70bc1315e7db5f8d7ec9d", size = 12597627, upload-time = "2026-08-09T13:46:32.886Z" },
    { url = "https://files.pythonhosted.org/packages/87/bc/4d0b06fba0da90ccc75af62823cb9dcedb6c9ea0cffa058cb2c9ee773a77/numpy-2.5.2-cp314-cp314-win_arm64.whl", hash = "sha256:3e4c367352d3747784248a227fbec218e193b56f7e6692e3b64fc805478ecfdf", size = 10680414, upload-time = "2026-08-09T13:46:36.036Z" },
    { url = "https://files.pythonhosted.org/packages/cd/17/f429aac9dc08833a0d0f188eba38c532a751b1a1f2ca6018a37b455cb321/numpy-2.5.2-cp314-cp314t-macosx_11_0_arm64.whl", hash = "sha256:b879fb674276e331513fb136b78dbc6bd3c848309e0d841cfd63be3896c4cfc1", size = 12026967, upload-time = "2026-08-09T13:46:39.084Z" },
    { url = "https://files.pythonhosted.org/packages/ca/9f/d0849de96a2a4ceaa16662f18ee13eaa9c0aa418269fdc8c4857c56b11da/numpy-2.5.2-cp314-cp314t-macosx_14_0_arm64.whl", hash = "sha256:fd0d703772bba096843785bd38371e31bb4a0c1151497ad5739d182114a73f7f", size = 5473874, upload-time = "2026-08-09T13:46:42.075Z" },
    { url = "https://files.pythonhosted.org/packages/89/3c/8df216d4a4a5422a3de045301cf7df8ea47286d76f5cb7160b0128ac26b7/numpy-2.5.2-cp314-cp314t-macosx_14_0_x86_64.whl", hash = "sha256:3a2f061cebd9e3d23bdcfaaded5e2293a4c6a5b60fa42df85d410a725ce621bf", size = 6789276, upload-time = "2026-08-09T13:46:44.387Z" },
    { url = "https://files.pythonhosted.org/packages/e6/3a/20d7e9891c4ddfadd6ff8d95bf4b29f353d8e1770553de2099880551dfb9/numpy-2.5.2-cp314-cp314t-manylinux_2_27_aarch64.manylinux_2_28_aarch64.whl", hash = "sha256:6df895598c0edcb41030126c89e0f353b07d93238116143b7405e937359736c4", size = 15659154, upload-time = "2026-08-09T13:46:47.538Z" },
    { url = "https://files.pythonhosted.org/packages/aa/d6/f3aa3d2688bf501b858835c6bd087ae9b51a56ae6fca8e2b0990abd177af/numpy-2.5.2-cp314-cp314t-manylinux_2_27_x86_64.manylinux_2_28_x86_64.whl", hash = "sha256:1ab3d4a901f844ea836c3e80bf463c6a27d7f3c14e8e292fcf28d348b25b9bce", size = 16748909, upload-time = "2026-08-09T13:46:51.442Z" },
    { url = "https://files.pythonhosted.org/packages/7d/8f/1c5cae8d2baf86ab802ae97a00be55bc7e21ebc11b12bbc33376c5f05342/numpy-2.5.2-cp314-cp314t-musllinux_1_2_aarch64.whl", hash = "sha256:cebc2d6dbb605a7703d59751dea4bd6b0ab127a5a4338a6f432df1936fef8b26", size = 17027685, upload-time = "2026-08-09T13:46:55.095Z" },
    { url = "https://files.pythonhosted.org/packages/5c/27/71d3467404aedc1c24ce79610f91b52b0b0f466c43a701aa56fc75c145ab/numpy-2.5.2-cp314-cp314t-musllinux_1_2_x86_64.whl", hash = "sha256:eaca7ff36f0f52e2111ec71f169d8fd3e889e7ddc0d2592e0d703fd8d3ce8fac", size = 18501181, upload-time = "2026-08-09T13:46:59.09Z" },
    { url = "https://files.pythonhosted.org/packages/14/2f/42921d27c40aea7e077f4a423ae509fd9220b028cd787bafefd8ab2b3a5f/numpy-2.5.2-cp314-cp314t-win32.whl", hash = "sha256:ddf47472af2e4280d79bac82304f5e80150211f1b9e614b760061d5fdfbb6eba", size = 6271085, upload-time = "2026-08-09T13:47:01.903Z" },
    { url = "https://files.pythonhosted.org/packages/75/e6/bad5f5d56de9b1971bac959963dda276d35c40f1854475005434bbe08692/numpy-2.5.2-cp314-cp314t-win_amd64.whl", hash = "sha256:44ef9675d908e65f9953063837c3277730f3f4437615a4cdab67b366cabaf884", size = 12787971, upload-time = "2026-08-09T13:47:04.963Z" },
    { url = "https://files.pythonhosted.org/packages/df/05/f608795cb34391acd67e38d94a3c36abd8d8576293a3a80727d7595c372c/numpy-2.5.2-cp314-cp314t-win_arm64.whl", hash = "sha256:eaa088384c46f519dacb93b7ec483a6d6b19a4a2085ae4f25ab9b1c43d387d1e", size = 10750306, upload-time = "2026-08-09T13:47:07.976Z" },
    { url = "https://files.pythonhosted.org/packages/33/c6/28de0191c5f82b7d42a0a51390ba98587048aa93a39fafb05bdbe6e8d00c/numpy-2.5.2-cp315-cp315-macosx_10_15_x86_64.whl", hash = "sha256:078f9b027b478c9379b9677babbf0f8b8f1ecfada27636d7b9a93990c638739f", size = 16885274, upload-time = "2026-08-09T13:47:11.439Z" },
    { url = "https://files.pythonhosted.org/packages/dd/d1/973ca116000d244897e468ea1aff30b589e5022e3c8744b71706fe33bd57/numpy-2.5.2-cp315-cp315-macosx_11_0_arm64.whl", hash = "sha256:50a68f4bacd8a2b33d8da3d2269d0d78500f86ea582e4786dc10f5ef2c2c6842", size = 11907846, upload-time = "2026-08-09T13:47:15.128Z" },
    { url = "https://files.pythonhosted.org/packages/78/d9/8c4b3937ef204cb2fd88d389ccd0f265a2ffb11f35a01d2064cf46714bd6/numpy-2.5.2-cp315-cp315-macosx_14_0_arm64.whl", hash = "sha256:e79aba74ffaf5f78a050d777c184cddf8fdffabab38acf5f3ef1fecbc17895d6", size = 5354892, upload-time = "2026-08-09T13:47:18.07Z" },
    { url = "https://files.pythonhosted.org/packages/74/9b/b6ee65ea2999fdb7023935e108e6fb776ee4082aa15f159acfa857e578c8/numpy-2.5.2-cp315-cp315-macosx_14_0_x86_64.whl", hash = "sha256:9a0731745a72a184490a582fb4af2533512bd071ace67785b5fdffc0ae58dce8", size = 6679309, upload-time = "2026-08-09T13:47:20.456Z" },
    { url = "https://files.pythonhosted.org/packages/43/f3/acb18d8b137a393c8e7803a8c994c9e64bde3930692a69d826993113a159/numpy-2.5.2-cp315-cp315-manylinux_2_27_aarch64.manylinux_2_28_aarch64.whl", hash = "sha256:4ec954036759bcee3aa484f8603bd9c14f3e776293b85578b8734c2d72777c69", size = 15625850, upload-time = "2026-08-09T13:47:24.365Z" },
    { url = "https://files.pythonhosted.org/packages/a9/bf/a8e9bb0db815a0e265b5744ebedd3af0bd5faad8604e5b50a1cd012f3c91/numpy-2.5.2-cp315-cp315-manylinux_2_27_x86_64.manylinux_2_28_x86_64.whl", hash = "sha256:dc649493697006bc90614a5f0bbc8cb3cb1866715c474e473694968d7e6b99ab", size = 16713664, upload-time = "2026-08-09T13:47:27.965Z" },
    { url = "https://files.pythonhosted.org/packages/0c/c3/6e913736b3dd6582344af32418b5fb9dab34282e8a8174ae1d54ceb0fc13/numpy-2.5.2-cp315-cp315-musllinux_1_2_aarch64.whl", hash = "sha256:cf7de32f486e4ac9e2d93b810f9e9ac72a728dd46a32a0bb403222f27f653514", size = 16986749, upload-time = "2026-08-09T13:47:31.541Z" },
    { url = "https://files.pythonhosted.org/packages/80/09/7d3b23eff5c7428ef6c01e6f7052bb60d504c4d33e317b36b8959c24ad97/numpy-2.5.2-cp315-cp315-musllinux_1_2_x86_64.whl", hash = "sha256:2ffa7bacab3e2ee1b19ed31766bb60bb380b68c23f051e199c5cc598afd68710", size = 18470495, upload-time = "2026-08-09T13:47:35.364Z" },
    { url = "https://files.pythonhosted.org/packages/a5/a4/68a321d825374f6eb677ffe8ef8c6b9a328304e6fd2e39d9530822776607/numpy-2.5.2-cp315-cp315-win32.whl", hash = "sha256:6b588cc8f902d6bff201c19fd00c43ab8545671e3554d014e12e14139e5e8617", size = 6120696, upload-time = "2026-08-09T13:47:38.561Z" },
    { url = "https://files.pythonhosted.org/packages/c8/23/deafbb1700f79fae9cd1e91220f133d124cc267de1b584da3fbf6db2f6cd/numpy-2.5.2-cp315-cp315-win_amd64.whl", hash = "sha256:07d4e89f3a9ab0a9ba24264ccdb642b3dd951b2281e8883a5481a4aa79cc31a7", size = 12597324, upload-time = "2026-08-09T13:47:41.401Z" },
    { url = "https://files.pythonhosted.org/packages/33/cd/3272ba105e3bbbdaeb11357eda31e7a6825ffe159e8171665660299a948f/numpy-2.5.2-cp315-cp315-win_arm64.whl", hash = "sha256:a610dc7e3c52edd39c2bc2375ff9c3fd59cb3ad00e4472d36f83bc1457145788", size = 10680466, upload-time = "2026-08-09T13:47:44.873Z" },
    { url = "https://files.pythonhosted.org/packages/0e/0e/58370637b1bb70a5c9ce2b43f4b521ccb224e36ccb76a6596b17ae4b447c/numpy-2.5.2-cp315-cp315t-macosx_10_15_x86_64.whl", hash = "sha256:40f4d451aed46a8046a1aae41c4e55fb3612273df9c502480135e1501576a34b", size = 16993947, upload-time = "2026-08-09T13:47:48.97Z" },
    { url = "https://files.pythonhosted.org/packages/10/93/2abcb807712b289d6d60fe4cf30532f98974a8396d885650f3ba5a13026e/numpy-2.5.2-cp315-cp315t-macosx_11_0_arm64.whl", hash = "sha256:c081cbe16ba1ab53078e5ff29013621e33c509eedab055775d956427712c236e", size = 12025331, upload-time = "2026-08-09T13:47:52.646Z" },
    { url = "https://files.pythonhosted.org/packages/8b/3a/2898e003a5fbaf87e76c039b4ee1f5eb390471b4ffe74887c1f34c4e791e/numpy-2.5.2-cp315-cp315t-macosx_14_0_arm64.whl", hash = "sha256:0090ccdd57ec2703e9b49d0bf554767370581c1dd0a6b2bb2b2d9def317d042a", size = 5472336, upload-time = "2026-08-09T13:47:55.403Z" },
    { url = "https://files.pythonhosted.org/packages/61/a5/23f69d07c544597b29758b31b55c27dc9d541012a2c1496189fef702aec2/numpy-2.5.2-cp315-cp315t-macosx_14_0_x86_64.whl", hash = "sha256:6a9bb119fb8dd21ba30b3f0e555b7e2b081bd9883af21ec9c1c633d161cda3a8", size = 6788387, upload-time = "2026-08-09T13:47:58.192Z" },
    { url = "https://files.pythonhosted.org/packages/15/ea/c0dbdbcf22f43782510a3e492dd3da73c6112b69cac8929d16d127536fc4/numpy-2.5.2-cp315-cp315t-manylinux_2_27_aarch64.manylinux_2_28_aarch64.whl", hash = "sha256:a839318485284a6fb31be4f8f2c91c8f2cb22f4543c4a8903f12b0671ffe07cc", size = 15667096, upload-time = "2026-08-09T13:48:01.562Z" },
    { url = "https://files.pythonhosted.org/packages/fc/5e/29c73c31748cdb0f7566642125ba17fd5b56780cddf891b085dab27e4466/numpy-2.5.2-cp315-cp315t-manylinux_2_27_x86_64.manylinux_2_28_x86_64.whl", hash = "sha256:ba0a474801b8dc67b66bf465548abc90e82b44d2611b5770f33008dcabffe8ec", size = 16751730, upload-time = "2026-08-09T13:48:05.706Z" },
    { url = "https://files.pythonhosted.org/packages/47/95/02501e8454796bb58dadf7a99d3181e0b464bf264e1003039572f9779fac/numpy-2.5.2-cp315-cp315t-musllinux_1_2_aarch64.whl", hash = "sha256:0a4035ae1129ff8777f08bfbd44f1e5d8e9c049ce0c2dd78fc0d92c13e7251c0", size = 17038686, upload-time = "2026-08-09T13:48:09.627Z" },
    { url = "https://files.pythonhosted.org/packages/0e/b5/53a681d91b5c82687067d8ea5035e02d917b5509d6f334cb06484a954714/numpy-2.5.2-cp315-cp315t-musllinux_1_2_x86_64.whl", hash = "sha256:77843ca236b777e67f8d6b3660ea116e499612703a0ecd7093f316201eb9d8e2", size = 18507727, upload-time = "2026-08-09T13:48:13.744Z" },
    { url = "https://files.pythonhosted.org/packages/42/06/6e11443f7b64ee376c860506091103bf68f92d2cab9e8d96d4501babf07c/numpy-2.5.2-cp315-cp315t-win32.whl", hash = "sha256:7354826bc6f8f69402e9b7fe28d15fcd34feebd74f856f111585c5b0c9fb0251", size = 6269775, upload-time = "2026-08-09T13:48:17.543Z" },
    { url = "https://files.pythonhosted.org/packages/f1/18/195d6b86cd72dbbc501edfa778005fa6b87afd34c153e46028cd3a0938f4/numpy-2.5.2-cp315-cp315t-win_amd64.whl", hash = "sha256:e5651f3f87add730ee6608d915009e19c911fba0cb000c7e3ea994b7d768eb12", size = 12782559, upload-time = "2026-08-09T13:48:21.023Z" },
    { url = "https://files.pythonhosted.org/packages/b4/07/458c344f0f0c178f4481dad5cca790626ffe4c34eabf9467069d06ee4999/numpy-2.5.2-cp315-cp315t-win_arm64.whl", hash = "sha256:5f8e00be2ec6f45f4e8a41a527f68d44a7d96fee92a650e4d8b1326f77f61e6e", size = 10748103, upload-time = "2026-08-09T13:48:24.21Z" },
]

[[package]]
name = "packaging"
version = "26.3"
source = { registry = "https://pypi.org/simple" }
sdist = { url = "https://files.pythonhosted.org/packages/7d/fa/3944b40b07da9ce895c0e6303a5ab7d53da063554f534556b134a54d6093/packaging-26.3.tar.gz", hash = "sha256:94edc256424af38762eb31306eed28beb9f0efc50a8837492c9d6fd6004aed79", size = 313412, upload-time = "2026-08-04T18:15:28.737Z" }
wheels = [
    { url = "https://files.pythonhosted.org/packages/63/34/ba1c580383c9eada3711951fef0795c80b829a078d72188184bcab9dd527/packaging-26.3-py3-none-any.whl", hash = "sha256:d7193f7c8e4e93f444fde0262bf90af30e16fa0ad0ad44cb553c87339b23cd1c", size = 129956, upload-time = "2026-08-04T18:15:27.159Z" },
]

[[package]]
name = "pandas"
version = "3.0.5"
source = { registry = "https://pypi.org/simple" }
dependencies = [
    { name = "numpy", version = "2.4.6", source = { registry = "https://pypi.org/simple" }, marker = "python_full_version < '3.12'" },
    { name = "numpy", version = "2.5.2", source = { registry = "https://pypi.org/simple" }, marker = "python_full_version >= '3.12'" },
    { name = "python-dateutil" },
    { name = "tzdata", marker = "sys_platform == 'emscripten' or sys_platform == 'win32'" },
]
sdist = { url = "https://files.pythonhosted.org/packages/be/4f/5f3422a2afec5ffc46308b79e53291365a93748b498ac2e58bead0197916/pandas-3.0.5.tar.gz", hash = "sha256:dca3734d6ab7c906e6730f0788b0a1dbb9f2467731f9711f77995c8e9d62d712", size = 4658219, upload-time = "2026-07-22T22:19:28.819Z" }
wheels = [
    { url = "https://files.pythonhosted.org/packages/48/ef/f1fd7431d635bf20015489bf0bd69c17fff1018de773540f651455a3916b/pandas-3.0.5-cp311-cp311-macosx_10_9_x86_64.whl", hash = "sha256:2946e77e4a53cd248cbde631a12f0e51c8324ce354c3eba4d20147c1ad6f4282", size = 10397178, upload-time = "2026-07-22T22:17:48.274Z" },
    { url = "https://files.pythonhosted.org/packages/31/b4/0eafac990a431561187694126de01f9b12559549b4d86360c0c4bd870fde/pandas-3.0.5-cp311-cp311-macosx_11_0_arm64.whl", hash = "sha256:71ecc8fb7ed1a7aa4392316b5309a6347e8e7f832f38fd897846b3a1457a9298", size = 9990736, upload-time = "2026-07-22T22:17:52.388Z" },
    { url = "https://files.pythonhosted.org/packages/de/21/359880af3ea9b7cb23bea5b51e8e70ef3866c03be09da9a2787e18e330a8/pandas-3.0.5-cp311-cp311-manylinux_2_24_aarch64.manylinux_2_28_aarch64.whl", hash = "sha256:b173f5951ff6b8b0ec7675e20dff3c97b7e7a57dfcce387c2d7c5afe87cb7899", size = 10814438, upload-time = "2026-07-22T22:17:54.708Z" },
    { url = "https://files.pythonhosted.org/packages/d1/50/d6cc4d7e508bbccf5d6027314a8312bc7ac73d0ec7f195f53838daafab40/pandas-3.0.5-cp311-cp311-manylinux_2_24_x86_64.manylinux_2_28_x86_64.whl", hash = "sha256:2c0cf1dd9b55a22d105fc46c1b489af3bd42264fcba7c66297bf47a9a1d9c78a", size = 11323634, upload-time = "2026-07-22T22:17:56.858Z" },
    { url = "https://files.pythonhosted.org/packages/70/2b/d5f0a8c90dd0ae04e64ba53b871afb796ec026b615086d382ddc2ade729b/pandas-3.0.5-cp311-cp311-musllinux_1_2_aarch64.whl", hash = "sha256:0fac0010c75e4efb6b99e249c183a8993ce0dc95c240f9b120a5e67c727b7928", size = 11850860, upload-time = "2026-07-22T22:17:59.1Z" },
    { url = "https://files.pythonhosted.org/packages/5c/30/183aec2e19adf778a98d29b5729a0a68f4cc4ebf9b9c3b70d0297355bcb1/pandas-3.0.5-cp311-cp311-musllinux_1_2_x86_64.whl", hash = "sha256:08d24fe11a17dc33bd6e937dc9c665f9cba08fbdc9f657f405713515febe300d", size = 12411100, upload-time = "2026-07-22T22:18:01.485Z" },
    { url = "https://files.pythonhosted.org/packages/fa/9a/31f4983f191af51ab2a8f2d0c7b33dff3a84da26533f982fff02c2f9e28b/pandas-3.0.5-cp311-cp311-win_amd64.whl", hash = "sha256:b1261758dfb6cf12c3cff8300e21cefad30e7ec709abb4c24ac7318e6a52462a", size = 9968804, upload-time = "2026-07-22T22:18:03.903Z" },
    { url = "https://files.pythonhosted.org/packages/49/97/7886c89a39045c69ad82cbceaf3343810480c8ef49a216319ce8183860a6/pandas-3.0.5-cp311-cp311-win_arm64.whl", hash = "sha256:679f4e85b30ddb1515458ab1e788d3e260eae369b1f78da7a3aa4cac8ebf4a2a", size = 9205447, upload-time = "2026-07-22T22:18:06.134Z" },
    { url = "https://files.pythonhosted.org/packages/1c/54/1dc810ea558d1320b597aa140a514f2fdf1d2ea09c38cf556f13ea712ec9/pandas-3.0.5-cp312-cp312-macosx_10_13_x86_64.whl", hash = "sha256:fa290c16964d4963fbfbc358928239cf3bd755b20e988ce944877def2f44471d", size = 10411717, upload-time = "2026-07-22T22:18:08.307Z" },
    { url = "https://files.pythonhosted.org/packages/68/56/fbe81c09195924d8b7b8d4461a20458fe80a6a5ed6b24f0314da684277e1/pandas-3.0.5-cp312-cp312-macosx_11_0_arm64.whl", hash = "sha256:c2e26bb46934b8a2ca0c3de1d3d606fc5f6746584791b2db264d58cf370e08dc", size = 9957095, upload-time = "2026-07-22T22:18:10.6Z" },
    { url = "https://files.pythonhosted.org/packages/e0/51/fac252f4a913ed5eabf3c11b880a9e8d5a6c10f0b2129d0462212d238b4d/pandas-3.0.5-cp312-cp312-manylinux_2_24_aarch64.manylinux_2_28_aarch64.whl", hash = "sha256:73fa87b08a7ef706f8aafda39ddaccf2a99047bea62d8c88a0361bcafb2237bc", size = 10485458, upload-time = "2026-07-22T22:18:12.834Z" },
    { url = "https://files.pythonhosted.org/packages/12/98/e976540c1addf70442be7842a18cf70884a964abbf69442504f4d2939989/pandas-3.0.5-cp312-cp312-manylinux_2_24_x86_64.manylinux_2_28_x86_64.whl", hash = "sha256:d373ce03ffd84010ed9839fa73672a9c8256990532e158440c0085db7d914b34", size = 10998091, upload-time = "2026-07-22T22:18:15.209Z" },
    { url = "https://files.pythonhosted.org/packages/a4/8c/1f29b5be8d3fc47dd7567eb167fabba2085879b31e0287ce7cba6d3d2ff4/pandas-3.0.5-cp312-cp312-musllinux_1_2_aarch64.whl", hash = "sha256:2a29c53d85ea98c5e792c59ef82ee9fbe6ca902c0d0adb6b23f45ef894cd7bf6", size = 11499501, upload-time = "2026-07-22T22:18:17.689Z" },
    { url = "https://files.pythonhosted.org/packages/9d/e2/bd9c98ad2df7b38bde002adde4cdf353519da51881634323b126c55997f9/pandas-3.0.5-cp312-cp312-musllinux_1_2_x86_64.whl", hash = "sha256:a5ad3b02ed6bc7d7ae9b70804b2c6aa31827489d150f8e623ce82491b82085d7", size = 12060559, upload-time = "2026-07-22T22:18:20.147Z" },
    { url = "https://files.pythonhosted.org/packages/f3/9a/ffbd852d58bd74a617fe2f8ee6a58a96982271ce41cf981eab22190b4a4b/pandas-3.0.5-cp312-cp312-pyemscripten_2024_0_wasm32.whl", hash = "sha256:b2acb4650527eec6822c3dadb2b771277b65e7dae7a267d4bccf65fd1bb3fbce", size = 7197652, upload-time = "2026-07-22T22:18:22.502Z" },
    { url = "https://files.pythonhosted.org/packages/70/b5/d2d3e9ae73362ba4229651b0ee1455cf78073a1ce585f6ff693782ce263e/pandas-3.0.5-cp312-cp312-win_amd64.whl", hash = "sha256:80a611068e8a3ac23f7398c6c14eb46dc974e5cc9997f653e2dcfd1da74edd41", size = 9831691, upload-time = "2026-07-22T22:18:24.534Z" },
    { url = "https://files.pythonhosted.org/packages/52/51/dea1e89d6a6796b9c43f85a09b484ee03edb8a4c4842e73e200a8c11301c/pandas-3.0.5-cp312-cp312-win_arm64.whl", hash = "sha256:25ff585b972a18ef1fe9ffa3ac6544d9950508aa76832e5147640b6022821e49", size = 9105796, upload-time = "2026-07-22T22:18:27.064Z" },
    { url = "https://files.pythonhosted.org/packages/bf/09/7b95c4a0025227d6f118c4039b423412ac6a982db02864166185d812fbc7/pandas-3.0.5-cp313-cp313-macosx_10_13_x86_64.whl", hash = "sha256:c1c05a767fe8e5b4fe9e1c29806829c582052eaedb9120a3da83ba3f69e24a5b", size = 10385742, upload-time = "2026-07-22T22:18:29.346Z" },
    { url = "https://files.pythonhosted.org/packages/8d/0c/dc78fd8c4da477b4b5e8ad37295af352190d21ef63a9ee1bc071753074cc/pandas-3.0.5-cp313-cp313-macosx_11_0_arm64.whl", hash = "sha256:b86765f268b56f7e665b93bce9d5df69dee7f99e595cf8fb839483ab315942a3", size = 9932067, upload-time = "2026-07-22T22:18:31.833Z" },
    { url = "https://files.pythonhosted.org/packages/3e/71/3592c055cf44df9808550f9368ceda80ff2b224d355ef73fe251dcda1802/pandas-3.0.5-cp313-cp313-manylinux_2_24_aarch64.manylinux_2_28_aarch64.whl", hash = "sha256:c597ecf5616b5c420372c1d4d4c00dbbfba7398bea857dcc984347e1ea48417b", size = 10466756, upload-time = "2026-07-22T22:18:34.195Z" },
    { url = "https://files.pythonhosted.org/packages/e3/70/4363150359f95b4cb4bcbb34ca23572bb5495749a621a8f3d5a1ddfd293c/pandas-3.0.5-cp313-cp313-manylinux_2_24_x86_64.manylinux_2_28_x86_64.whl", hash = "sha256:4b11c36e218331d0387cbe3a0a5f75162357a1d92d57b2b08a336ff94b19b2be", size = 10938525, upload-time = "2026-07-22T22:18:36.81Z" },
    { url = "https://files.pythonhosted.org/packages/f7/d0/317e7a0c67c0e69fa905a0161409397a7dc2d46ff611f6ca4803352c042b/pandas-3.0.5-cp313-cp313-musllinux_1_2_aarch64.whl", hash = "sha256:cf52e1f61d229496da17dc7ab54acdee627357e7008fd4fecba3d0ba2937fa58", size = 11489303, upload-time = "2026-07-22T22:18:39.287Z" },
    { url = "https://files.pythonhosted.org/packages/f1/8d/36dade89b49e4f9d5cbdbe863772581f98c0c6d78fc39ad4c557f6f2e17e/pandas-3.0.5-cp313-cp313-musllinux_1_2_x86_64.whl", hash = "sha256:db172144bb56422bd157812f3b021eacc255451470b31e2c633c349490a1cfee", size = 11989004, upload-time = "2026-07-22T22:18:42.208Z" },
    { url = "https://files.pythonhosted.org/packages/9c/ba/18c4ec8a746e177da05a9e7a7963781d8ea195780724f854601b6ebd6b78/pandas-3.0.5-cp313-cp313-win_amd64.whl", hash = "sha256:0d298e951f23016ce4699951d044ae6418dbc91bf68cefca0f77666fcbb4e5c6", size = 9826896, upload-time = "2026-07-22T22:18:44.539Z" },
    { url = "https://files.pythonhosted.org/packages/de/ec/28a57266b753799a87b8bc79e7887ac6fd981b8c6d2978a0b7e7b6bd708c/pandas-3.0.5-cp313-cp313-win_arm64.whl", hash = "sha256:66266d3442a5e8b3c90274c2b8b230bee42dd1c286bc822cc2f9f2c7e12b883e", size = 9094790, upload-time = "2026-07-22T22:18:47.468Z" },
    { url = "https://files.pythonhosted.org/packages/51/2f/cf6aae281264f4463f0875bcbb15fd2bb6d291cc535187dad1732475e4a9/pandas-3.0.5-cp314-cp314-macosx_10_15_x86_64.whl", hash = "sha256:2f264fc46911cc8131a7322a16199bbf8e353d27c10bb211f5bd0c814324dc36", size = 10390034, upload-time = "2026-07-22T22:18:49.818Z" },
    { url = "https://files.pythonhosted.org/packages/06/ec/5189518c7a7659c4bdcc6b1eb32c46c6f3c86b0661ffd84143d1112c7732/pandas-3.0.5-cp314-cp314-macosx_11_0_arm64.whl", hash = "sha256:53730687fcd161883b24e10411c06d6a4c0f2275d2faf3bb2bc25deb4ba8007c", size = 9980065, upload-time = "2026-07-22T22:18:52.249Z" },
    { url = "https://files.pythonhosted.org/packages/ea/f1/598503ce8d7e3c35601e0747ba288c7864baae66380725bc12f13f884dfe/pandas-3.0.5-cp314-cp314-manylinux_2_24_aarch64.manylinux_2_28_aarch64.whl", hash = "sha256:960d3ebcf249f75206899fcd2c6de53f736b7265759ced0d3e559df0b8b709b0", size = 10545532, upload-time = "2026-07-22T22:18:54.813Z" },
    { url = "https://files.pythonhosted.org/packages/fa/de/ceae2adf7034e07e9910299fe412e1819c4f0dd520700a888bcb03625448/pandas-3.0.5-cp314-cp314-manylinux_2_24_x86_64.manylinux_2_28_x86_64.whl", hash = "sha256:9e94c2c5ca43bd3ca32bf64d32308887b65e5f9bfd8023ea52755107a999f93b", size = 10963120, upload-time = "2026-07-22T22:18:57.42Z" },
    { url = "https://files.pythonhosted.org/packages/66/25/86e0f4451874eb79e688deeebe3c451fec4557f8952005818d800ee8ac7e/pandas-3.0.5-cp314-cp314-musllinux_1_2_aarch64.whl", hash = "sha256:e819dd5f62966b481a8cb649d3299ebd886a1ea91ed5a99bf7ce77c98d18ab94", size = 11563178, upload-time = "2026-07-22T22:18:59.729Z" },
    { url = "https://files.pythonhosted.org/packages/f3/45/8643daa3b4147e433adfcccefdd0380d3aad79d86b15d8999730fe1944d5/pandas-3.0.5-cp314-cp314-musllinux_1_2_x86_64.whl", hash = "sha256:3c5ed2e7c06e91d340dfd091d7934f9bc82e4a36b95f647f090b9d1c9ac649da", size = 12028708, upload-time = "2026-07-22T22:19:02.164Z" },
    { url = "https://files.pythonhosted.org/packages/96/58/ad979ae617615576e8aafd569c9d4b62f1191d896e38f51d66ba06f3b89a/pandas-3.0.5-cp314-cp314-win_amd64.whl", hash = "sha256:cd8f7c6dc98527058ee6264219343f5392240a6f1bfa654fc5d79023020d0c92", size = 9951806, upload-time = "2026-07-22T22:19:04.596Z" },
    { url = "https://files.pythonhosted.org/packages/69/32/7ac03886b304049a9d2625ee88f59af760d8a93bd30ed9239bce7b9869a8/pandas-3.0.5-cp314-cp314-win_arm64.whl", hash = "sha256:5183427f5a8156d480f30333777bc978be93650a49a7c01db26adffe95b31e85", size = 9238297, upload-time = "2026-07-22T22:19:06.836Z" },
    { url = "https://files.pythonhosted.org/packages/be/ed/1d1f2ee5547d5167face2376d11c8b2a4c7bfff5a416ee7a9046891fab1e/pandas-3.0.5-cp314-cp314t-macosx_10_15_x86_64.whl", hash = "sha256:303da736987d481074ca720ada325f8bd80c64ebc2d45ed79b29df3aaa4a26ca", size = 10849690, upload-time = "2026-07-22T22:19:09.391Z" },
    { url = "https://files.pythonhosted.org/packages/57/55/17e17152e98fbb0c4b1e562bc65387a2f20a80db0f4a86bf8d3a0e4248d4/pandas-3.0.5-cp314-cp314t-macosx_11_0_arm64.whl", hash = "sha256:3b2801bbb049d0136f6c213eae02b5fca969384fc2064dd728d8620552aa49da", size = 10509945, upload-time = "2026-07-22T22:19:11.773Z" },
    { url = "https://files.pythonhosted.org/packages/88/90/817d44dbf83facf9556f33576d9af0a241981e7bb5c00606c0bcb5df8dda/pandas-3.0.5-cp314-cp314t-manylinux_2_24_aarch64.manylinux_2_28_aarch64.whl", hash = "sha256:cce3a9d11d2b1f82c69a27ec1f4948a170e2c403c4bbfa8cca62e3fdebe2ef3a", size = 10392197, upload-time = "2026-07-22T22:19:14.024Z" },
    { url = "https://files.pythonhosted.org/packages/f1/da/889f00c0a6f5aa1545add70abbf01502dff87ab577adb855bd631c54d2f2/pandas-3.0.5-cp314-cp314t-manylinux_2_24_x86_64.manylinux_2_28_x86_64.whl", hash = "sha256:ef01af4d8dc6cd2c8d6c7736f149574ef93fe043811eeb5e445f2647154b5040", size = 10862726, upload-time = "2026-07-22T22:19:16.351Z" },
    { url = "https://files.pythonhosted.org/packages/bc/98/f1e934fb3c98fce859c6147c6785816c7b5b9ab7821115c5d8c4de9842b9/pandas-3.0.5-cp314-cp314t-musllinux_1_2_aarch64.whl", hash = "sha256:e2759e890db96dfcffdbd9b86c3c2cb6afaf58def482820317e06163ec1066cd", size = 11414864, upload-time = "2026-07-22T22:19:18.981Z" },
    { url = "https://files.pythonhosted.org/packages/fe/be/d448af7d657d82e1888dd8551f79c6d6fb161080b5b9752d84d910ec2319/pandas-3.0.5-cp314-cp314t-musllinux_1_2_x86_64.whl", hash = "sha256:b58b1b39d46a5862e3fb18f50d1a201398619d16a0f9f73f57eea5583cf0e63c", size = 11925105, upload-time = "2026-07-22T22:19:21.515Z" },
    { url = "https://files.pythonhosted.org/packages/29/c1/ccb4238212c8c4f496c584f3044d94e0c030ed8e1d68999db46c91c2242f/pandas-3.0.5-cp314-cp314t-win_amd64.whl", hash = "sha256:1c10461f6eeb35d8f05b6184c65c8b9991663b66c46b1d559b682cb34ae7c6ea", size = 10387612, upload-time = "2026-07-22T22:19:24.257Z" },
    { url = "https://files.pythonhosted.org/packages/d2/cf/6a51b2c38980e04c279fd2fa908a1b0982064e860444acfca4ec2e2c8359/pandas-3.0.5-cp314-cp314t-win_arm64.whl", hash = "sha256:3c5015fd1730fbf883647e88068176c839c102cea883ba1769a6f4593bfc1f8c", size = 9509776, upload-time = "2026-07-22T22:19:26.694Z" },
]

[[package]]
name = "parso"
version = "0.8.7"
source = { registry = "https://pypi.org/simple" }
sdist = { url = "https://files.pythonhosted.org/packages/30/4b/90c937815137d43ce71ba043cd3566221e9df6b9c805f24b5d138c9d40a7/parso-0.8.7.tar.gz", hash = "sha256:eaaac4c9fdd5e9e8852dc778d2d7405897ec510f2a298071453e5e3a07914bb1", size = 401824, upload-time = "2026-05-01T23:13:02.138Z" }
wheels = [
    { url = "https://files.pythonhosted.org/packages/99/5d/8268b644392ee874ee82a635cd0df1773de230bde356c38de28e298392cc/parso-0.8.7-py2.py3-none-any.whl", hash = "sha256:a8926eb2a1b915486941fdbd31e86a4baf88fe8c210f25f2f35ecec5b574ca1c", size = 107025, upload-time = "2026-05-01T23:12:58.867Z" },
]

[[package]]
name = "pexpect"
version = "4.9.0"
source = { registry = "https://pypi.org/simple" }
dependencies = [
    { name = "ptyprocess" },
]
sdist = { url = "https://files.pythonhosted.org/packages/42/92/cc564bf6381ff43ce1f4d06852fc19a2f11d180f23dc32d9588bee2f149d/pexpect-4.9.0.tar.gz", hash = "sha256:ee7d41123f3c9911050ea2c2dac107568dc43b2d3b0c7557a33212c398ead30f", size = 166450, upload-time = "2023-11-25T09:07:26.339Z" }
wheels = [
    { url = "https://files.pythonhosted.org/packages/9e/c3/059298687310d527a58bb01f3b1965787ee3b40dce76752eda8b44e9a2c5/pexpect-4.9.0-py2.py3-none-any.whl", hash = "sha256:7236d1e080e4936be2dc3e326cec0af72acf9212a7e1d060210e70a47e253523", size = 63772, upload-time = "2023-11-25T06:56:14.81Z" },
]

[[package]]
name = "pillow"
version = "13.0.0"
source = { registry = "https://pypi.org/simple" }
sdist = { url = "https://files.pythonhosted.org/packages/ce/a4/9cc30690a394a8305e8be4c9036aa16d0dfddadd09079860b582f562496d/pillow-13.0.0.tar.gz", hash = "sha256:cdcd1ba258178f7356d74170c9a81ba4eab6a5d55748bc402a5a2a6fe6be3510", size = 47058631, upload-time = "2026-10-16T22:18:09.718Z" }
wheels = [
    { url = "https://files.pythonhosted.org/packages/6c/d7/af6af1b8cc55e07cb0489d5b0950bf5a9bb1461eeba825700b6d8d0e26ea/pillow-13.0.0-cp311-cp311-macosx_10_10_x86_64.whl", hash = "sha256:6f38f3f885a09cafc93fd667b1173a92f379e43785d635e7983c893f0da319fb", size = 5592324, upload-time = "2026-10-16T22:15:24.672Z" },
    { url = "https://files.pythonhosted.org/packages/0b/d2/2c12cb4fbb5d95f38d1001ff3d95fafcb830077018cba40e56a8f932dfbc/pillow-13.0.0-cp311-cp311-macosx_11_0_arm64.whl", hash = "sha256:37290fbef0c73e2d51d594eb78fded7dc7170d1c3ad0a890269e6fd8c8c4e061", size = 4856298, upload-time = "2026-10-16T22:15:27.669Z" },
    { url = "https://files.pythonhosted.org/packages/5c/ee/229b27472483a4801ea94990815e710391836afdf987b4b722b62bd75db6/pillow-13.0.0-cp311-cp311-manylinux_2_27_aarch64.manylinux_2_28_aarch64.whl", hash = "sha256:7c88c10dd432f3b39ccdafc9ed81d0c21b8fd634502574da76d1bfa4fe2c76d0", size = 6517304, upload-time = "2026-10-16T22:15:29.43Z" },
    { url = "https://files.pythonhosted.org/packages/36/46/f509b74787f40ce0627501089d630b2c741b63b244c1f40b640b3b01e181/pillow-13.0.0-cp311-cp311-manylinux_2_27_x86_64.manylinux_2_28_x86_64.whl", hash = "sha256:a625df9a2a5597fa5e5266e01aefc82604bb85d291e3547981e863560d75da6c", size = 7140667, upload-time = "2026-10-16T22:15:31.368Z" },
    { url = "https://files.pythonhosted.org/packages/aa/a4/5a398b8ec2c37145397d6461c0b551c23ec03072aa64f357aed25e582b00/pillow-13.0.0-cp311-cp311-musllinux_1_2_aarch64.whl", hash = "sha256:10b5019883c98f1dd819ca48ffc6f33a91cee04948fe637c605f4345c7cafd6f", size = 6610583, upload-time = "2026-10-16T22:15:34.025Z" },
    { url = "https://files.pythonhosted.org/packages/4f/7b/f2f1109b230fd4e2d57ab2305de31adc37ea9b4ff8719436c623cb484415/pillow-13.0.0-cp311-cp311-musllinux_1_2_x86_64.whl", hash = "sha256:f391dc92a015c478745192fe4f2e120c2af2aba18d9fe0616341cbf537599806", size = 7218241, upload-time = "2026-10-16T22:15:36.214Z" },
    { url = "https://files.pythonhosted.org/packages/ab/d3/069edb9083b267746baf59756282cacef904d3475c5288c7216fb5195a98/pillow-13.0.0-cp311-cp311-win32.whl", hash = "sha256:6a0920cb55df5a4d3f6862964908078c0bd59332bdd1bcd20d14e8c70ef27cc5", size = 6515278, upload-time = "2026-10-16T22:15:38.129Z" },
    { url = "https://files.pythonhosted.org/packages/7d/f6/6e2d96413e4c9dbec12ea584d9e646d602877d4cce3ea669099f959deac6/pillow-13.0.0-cp311-cp311-win_amd64.whl", hash = "sha256:d7710eb676e9bb68965cb045be0d333b4c0d7f9dfbaa7fbf121385b1588683d3", size = 7278471, upload-time = "2026-10-16T22:15:40.286Z" },
    { url = "https://files.pythonhosted.org/packages/70/e7/baff21f8cb60496c8c250609501b88919eeedb4088d3da106f6c62f3f3c0/pillow-13.0.0-cp311-cp311-win_arm64.whl", hash = "sha256:12fbb851cf323cc19aac3eea1df5ad17b57e91e9fe3cfd06100dba7bb8208c13", size = 2698981, upload-time = "2026-10-16T22:15:42.637Z" },
    { url = "https://files.pythonhosted.org/packages/7a/b8/58d79332229482eb0d27c82973850808c19d37e5bdc14443d3417bd373f5/pillow-13.0.0-cp312-cp312-macosx_10_13_x86_64.whl", hash = "sha256:67c8d44ad89fa7eb88de5d6ef6199b1e03dd24974f85a67639fc8badb801fe79", size = 5568643, upload-time = "2026-10-16T22:15:44.474Z" },
    { url = "https://files.pythonhosted.org/packages/39/4b/f2ed53d83aa44ac19599ac0a54897f867fafb95f406980d1e24083f8cbe3/pillow-13.0.0-cp312-cp312-macosx_11_0_arm64.whl", hash = "sha256:fc481f742ccda20e9ed760b8f978dff50f2a4e9bc253ac167fb0a05b0783ef52", size = 4852329, upload-time = "2026-10-16T22:15:46.284Z" },
    { url = "https://files.pythonhosted.org/packages/3b/bb/9e30e8ed18c20800ee327a12107d5249ad8dc444867b3adfcc21654e3c71/pillow-13.0.0-cp312-cp312-manylinux_2_27_aarch64.manylinux_2_28_aarch64.whl", hash = "sha256:8bf295fe459343bc6093c8e5e0df60bfa189e0fcb775a22e2c2488fdeccc6c0d", size = 6519309, upload-time = "2026-10-16T22:15:48.14Z" },
    { url = "https://files.pythonhosted.org/packages/e6/99/fdf65cc539e266ab93546c261bdf98411fe165c6e4e13f9dbf597097192b/pillow-13.0.0-cp312-cp312-manylinux_2_27_x86_64.manylinux_2_28_x86_64.whl", hash = "sha256:42d63be3af4f9b951b199b0a9d23365d37ab14687e6d77b74940432c8515c4ca", size = 7144542, upload-time = "2026-10-16T22:15:50.093Z" },
    { url = "https://files.pythonhosted.org/packages/26/9b/f38b7c4d8f599537e2d1a6d546cec9beef7536ff8f5c49a3f9c78179d8ac/pillow-13.0.0-cp312-cp312-musllinux_1_2_aarch64.whl", hash = "sha256:4bd024d567eca931b668978d672dba914d4b8e2628e2c3073a2ad178de8a2620", size = 6618042, upload-time = "2026-10-16T22:15:52.054Z" },
    { url = "https://files.pythonhosted.org/packages/a8/7c/45ee28531f89ee4582967d8a17f7a26d71ca64cd902b93c269590cd60a00/pillow-13.0.0-cp312-cp312-musllinux_1_2_x86_64.whl", hash = "sha256:23edf4ec4b6f4f240e8df6e4985e9ee2ced86474632433e55fb1e2548744bf40", size = 7228137, upload-time = "2026-10-16T22:15:54.009Z" },
    { url = "https://files.pythonhosted.org/packages/01/bc/9c2a969cb1b70201d04fa17fd5aedf02a732870b8da86bceaaa30b0ca385/pillow-13.0.0-cp312-cp312-win32.whl", hash = "sha256:02464da86f561f410e13b061ec37c3068a9cb557a095494157742d07b3c24a27", size = 6515423, upload-time = "2026-10-16T22:15:56.25Z" },
    { url = "https://files.pythonhosted.org/packages/ff/cd/73a79ecdc822076002eb24b5e1e4a530b0bb5310fcb6d239abbec877110b/pillow-13.0.0-cp312-cp312-win_amd64.whl", hash = "sha256:ff3fe9eb621fbb9db4c4be33ab946f6bac5f98ab50ca8d3260503653656c961b", size = 7272166, upload-time = "2026-10-16T22:15:58.597Z" },
    { url = "https://files.pythonhosted.org/packages/4a/a3/be5a1236efd085b3984e4305da8f179ae9dab80c991d2ad78f2bd5c4c843/pillow-13.0.0-cp312-cp312-win_arm64.whl", hash = "sha256:c3bc8ee0271387e0b1e3ad0ff893645990a656e79bf9c42f4f734a3642b11d51", size = 2698943, upload-time = "2026-10-16T22:16:00.637Z" },
    { url = "https://files.pythonhosted.org/packages/82/e2/9132d38df320e8099e2642d9fa538f18a7dfebf68a875a31725dc2a115aa/pillow-13.0.0-cp313-cp313-ios_13_0_arm64_iphoneos.whl", hash = "sha256:e98b4f91f99b24b1da72e10621ba181f7281922384a7403094debb4199de6c00", size = 4190620, upload-time = "2026-10-16T22:16:02.527Z" },
    { url = "https://files.pythonhosted.org/packages/cb/be/436dac0996876f65ef1916ffb711c5ef4af2ebc57414b6f16642e07f6b47/pillow-13.0.0-cp313-cp313-ios_13_0_arm64_iphonesimulator.whl", hash = "sha256:34fb3db1149c879343861831728c243c432d4a5afc8f1878ca7612ef8de2a033", size = 4290286, upload-time = "2026-10-16T22:16:04.861Z" },
    { url = "https://files.pythonhosted.org/packages/60/16/7c1007162e4169ea0d5bec47e2e0b2174f56c50cf5b8c02a1dc23e41037e/pillow-13.0.0-cp313-cp313-ios_13_0_x86_64_iphonesimulator.whl", hash = "sha256:2d50500a4a3bc6469adcdb319cf05d688b08ca3bf0f22a05339f3b25b433a599", size = 3723169, upload-time = "2026-10-16T22:16:06.956Z" },
    { url = "https://files.pythonhosted.org/packages/08/bc/578ab2eaa04705a8978bd9be0fe15c3d43a8fc95097c4f7e39540e79e4fa/pillow-13.0.0-cp313-cp313-macosx_10_13_x86_64.whl", hash = "sha256:ef5fe6b7db3f501c56000ba8fe7c7e1a35ca1d45824fbeb95a67daa85cff4dbe", size = 5568469, upload-time = "2026-10-16T22:16:08.664Z" },
    { url = "https://files.pythonhosted.org/packages/98/c8/ccede3dcc4f274b80fb49199eed1ef34ba05566c8b71976b9d1f111da2e3/pillow-13.0.0-cp313-cp313-macosx_11_0_arm64.whl", hash = "sha256:f11a3c1358bb3c68012a7b1f41b223c3db9f7bfde90b481df028cfe1c3363313", size = 4852187, upload-time = "2026-10-16T22:16:10.693Z" },
    { url = "https://files.pythonhosted.org/packages/fb/3c/cd0770e96d20bfd990db024bcbd43897ff3e88da1f4782cf90ea231b1d4f/pillow-13.0.0-cp313-cp313-manylinux_2_27_aarch64.manylinux_2_28_aarch64.whl", hash = "sha256:19b66ca0a4d25cc0200b381ce824c7ea090db61427315e73cfb05dbf1b35c369", size = 6515908, upload-time = "2026-10-16T22:16:12.896Z" },
    { url = "https://files.pythonhosted.org/packages/ef/fe/f5cdaa2d1c4086e757430f368c271a58ee29cfe7378e7ae7b9d964015c25/pillow-13.0.0-cp313-cp313-manylinux_2_27_x86_64.manylinux_2_28_x86_64.whl", hash = "sha256:5f56499c1a74d2b862beb0c33b8016f99d095858455df9d21583bbbc1c15b582", size = 7142544, upload-time = "2026-10-16T22:16:14.844Z" },
    { url = "https://files.pythonhosted.org/packages/fb/b5/a54f6d44adbcd23737c8c12953f42be107e4cca64e247c0ca3a5b563061c/pillow-13.0.0-cp313-cp313-musllinux_1_2_aarch64.whl", hash = "sha256:a2a14cd73d5e6c927f644b0110ee81f59c4ef506259ec9183904747f2caacc81", size = 6613097, upload-time = "2026-10-16T22:16:16.893Z" },
    { url = "https://files.pythonhosted.org/packages/e6/b4/9e6c1207c21b2e91db0d15c16d30f3701ce5add1bd4da0e787761e66cb6e/pillow-13.0.0-cp313-cp313-musllinux_1_2_x86_64.whl", hash = "sha256:08b826a9bf1265c76de04a42061d61ea6b109418b7826f28ff1ecdfaa26c5502", size = 7224846, upload-time = "2026-10-16T22:16:19.195Z" },
    { url = "https://files.pythonhosted.org/packages/78/9f/d3c3cb0518f3dd1eee0ef501535f53d15597a53c5c4118d178086143397a/pillow-13.0.0-cp313-cp313-win32.whl", hash = "sha256:12b0fa15879fe5a9d9eebe66e4e2d74128a773b1a4448010c9c714f45e04b9d8", size = 6516013, upload-time = "2026-10-16T22:16:21.389Z" },
    { url = "https://files.pythonhosted.org/packages/d7/ed/1b16fb66a37e1b9e41370b93b2c614c7da761a5b2a41dc333f7af4639962/pillow-13.0.0-cp313-cp313-win_amd64.whl", hash = "sha256:9dda0788a9932776a75d8bcc020076edc308ce2508b51f6739a45e3158b3fc42", size = 7284777, upload-time = "2026-10-16T22:16:23.393Z" },
    { url = "https://files.pythonhosted.org/packages/87/7d/8d02eba9f7ecc87f8e90f731e032cc4773802f2a843763afd0c66a535ff4/pillow-13.0.0-cp313-cp313-win_arm64.whl", hash = "sha256:40a266371ece581e5de13b6635ef78d7487824af80561b6ca27694a88c19bc0f", size = 2698826, upload-time = "2026-10-16T22:16:25.382Z" },
    { url = "https://files.pythonhosted.org/packages/8e/45/fbad9c7f5e2f1745c373a434d46072bc84eddfefaa28b852425ac957fda6/pillow-13.0.0-cp314-cp314-ios_13_0_arm64_iphoneos.whl", hash = "sha256:44629d4498c9cb6b2051806155f22141df0d8a929c56134b166655232dfb2f8c", size = 4190721, upload-time = "2026-10-16T22:16:27.524Z" },
    { url = "https://files.pythonhosted.org/packages/a2/bf/2074902a259a90692c5dbf132885d21671644cbbd3f690047516243a55db/pillow-13.0.0-cp314-cp314-ios_13_0_arm64_iphonesimulator.whl", hash = "sha256:bf97ba1b5542050e9b0c74e632323b6d8136cc99d64e193abebee22fe6013c76", size = 4290236, upload-time = "2026-10-16T22:16:29.562Z" },
    { url = "https://files.pythonhosted.org/packages/ff/a5/3d1bb93b8ea38d15d21356c1b8e9f50971ac592aaa248f7fb71739094c0e/pillow-13.0.0-cp314-cp314-ios_13_0_x86_64_iphonesimulator.whl", hash = "sha256:aa694c49787040943570d61c9b8fc01271bd2a2cfdd55f0d896f8aecdce1a981", size = 3723093, upload-time = "2026-10-16T22:16:31.249Z" },
    { url = "https://files.pythonhosted.org/packages/84/a1/be060135d85187b25fa8b2573786c0e45c62ae27527fff5257675eb97f4a/pillow-13.0.0-cp314-cp314-macosx_10_15_x86_64.whl", hash = "sha256:49c12af515073e9bf511e4ef736743bf70d531a643668722279314b937742ba4", size = 5572253, upload-time = "2026-10-16T22:16:33.103Z" },
    { url = "https://files.pythonhosted.org/packages/b5/f4/0bf6f1ac9ba7ee2ffe9914aeb410a1035a0c1a3c42f122388d7fc950bc4b/pillow-13.0.0-cp314-cp314-macosx_11_0_arm64.whl", hash = "sha256:d9b0a2bee3f3e03e9f29057aedb807dbf1e1d96ee1b9d0f422d9db6c8583271d", size = 4852269, upload-time = "2026-10-16T22:16:35.102Z" },
    { url = "https://files.pythonhosted.org/packages/83/16/b603274617b3e6728da3a0133d4fba1ea8d7fbe0c4ea5fef9cbffa398b8b/pillow-13.0.0-cp314-cp314-manylinux_2_27_aarch64.manylinux_2_28_aarch64.whl", hash = "sha256:5933fcea5a5ba64c686f55c886a115cbfd92f2900460784a1e79909fdbafd7b6", size = 6516058, upload-time = "2026-10-16T22:16:37.228Z" },
    { url = "https://files.pythonhosted.org/packages/1d/f2/1371707ce438ba9a43f9d24089828494ec6f9396e28cd7903aa704dd6306/pillow-13.0.0-cp314-cp314-manylinux_2_27_x86_64.manylinux_2_28_x86_64.whl", hash = "sha256:e91c2b1cbeae768c98752e67e717e283d68dae45717b41f2d91eaee648e37b7d", size = 7142574, upload-time = "2026-10-16T22:16:39.172Z" },
    { url = "https://files.pythonhosted.org/packages/b9/a9/62cf68587f910bc87c5951bcb6e9430c7643a65076adf5f18b4bf350e2bd/pillow-13.0.0-cp314-cp314-musllinux_1_2_aarch64.whl", hash = "sha256:7f6299e494e46253d40c34653cac369412f44ca53b5f85d848d3f95b1ed0546c", size = 6614295, upload-time = "2026-10-16T22:16:41.117Z" },
    { url = "https://files.pythonhosted.org/packages/6c/c9/9e9b48178649730299be0bafbf5f810a5b6977538f5a92d47e4ba5f5d608/pillow-13.0.0-cp314-cp314-musllinux_1_2_x86_64.whl", hash = "sha256:f9bd7d260d986f3553518c5d723544346fa48031f8aef3265d786aeb59845bc0", size = 7224841, upload-time = "2026-10-16T22:16:43.118Z" },
    { url = "https://files.pythonhosted.org/packages/8f/48/c44e91384b1b6c072a714a63d00608acc16a6a968735e478e4be4384e5ac/pillow-13.0.0-cp314-cp314-win32.whl", hash = "sha256:2e31c4e68cffd7b1f116127626813b82fcba19edf6b940a7b0c266d6484d0055", size = 6508694, upload-time = "2026-10-16T22:16:45.883Z" },
    { url = "https://files.pythonhosted.org/packages/50/e2/7ad17747517e4c813dca78257d6bb593466f8231baf1384bc98d92745edb/pillow-13.0.0-cp314-cp314-win_amd64.whl", hash = "sha256:f7cbb7a64e7ec664775195e4f81923bc8a93d9451b963f844e59118f63147a7a", size = 7281830, upload-time = "2026-10-16T22:16:47.725Z" },
    { url = "https://files.pythonhosted.org/packages/41/9f/e5b51f2ce8ef4563215334035403ce61a244f93a2e65c24a940131618f87/pillow-13.0.0-cp314-cp314-win_arm64.whl", hash = "sha256:a6aaa7871aebca081eb5c45f83e845bbd9712ae99fa9286dbfdcee835e63f4b4", size = 2695468, upload-time = "2026-10-16T22:16:49.515Z" },
    { url = "https://files.pythonhosted.org/packages/97/73/a53502f731f6c84805a4ce87a8881e86d07a65aee64728b900d112dc703e/pillow-13.0.0-cp314-cp314t-macosx_10_15_x86_64.whl", hash = "sha256:7b999816b5850a35ada08443e6e03945f1f6488144a83afe2d37b240a552aafa", size = 5578196, upload-time = "2026-10-16T22:16:51.291Z" },
    { url = "https://files.pythonhosted.org/packages/21/50/7e949959a56b5559c78ef172b70fc6025706acb289f3f648a15329e4fa6f/pillow-13.0.0-cp314-cp314t-macosx_11_0_arm64.whl", hash = "sha256:67871a13cf47275201553b536c025da777f997fa562a19eb798af4ad4b97c18f", size = 4857276, upload-time = "2026-10-16T22:16:53.399Z" },
    { url = "https://files.pythonhosted.org/packages/c9/52/43ded0ac08e77e39d17bd6d894162572201b5e8fdc4a022b14c55a1960a4/pillow-13.0.0-cp314-cp314t-manylinux_2_27_aarch64.manylinux_2_28_aarch64.whl", hash = "sha256:e8ca8f69b7c77fa96dad99f8638c1fc4f1c0bed4acaa1baf7a3c31bdb80a0ab1", size = 6607008, upload-time = "2026-10-16T22:16:55.525Z" },
    { url = "https://files.pythonhosted.org/packages/0d/2e/4a57ed216d5bf877387cba4d44c02aa87abe51ad2e06404aa6b597c4da39/pillow-13.0.0-cp314-cp314t-manylinux_2_27_x86_64.manylinux_2_28_x86_64.whl", hash = "sha256:6bce6a29c3898191f4c9998e4d4e8f69790caeabde46e54da4bc235ce5bde683", size = 7224281, upload-time = "2026-10-16T22:16:57.738Z" },
    { url = "https://files.pythonhosted.org/packages/5c/3d/2929b248e135752d63aaeabf53f6de797e905b7b6263f9c1e2adade20aba/pillow-13.0.0-cp314-cp314t-musllinux_1_2_aarch64.whl", hash = "sha256:816752a5ef76a80484c8c441c85593b7ea9304f6231fc5776ad1fbff7e773058", size = 6695600, upload-time = "2026-10-16T22:16:59.842Z" },
    { url = "https://files.pythonhosted.org/packages/bc/33/fb0da992cf084ed1ee6ee05e96b6191e35c351eb707ca2df874feb24ce47/pillow-13.0.0-cp314-cp314t-musllinux_1_2_x86_64.whl", hash = "sha256:5bdb38ba220b61b4ec31dd1046dea6b016d3c6850a23f43ed8b58332b2fc668e", size = 7300589, upload-time = "2026-10-16T22:17:01.686Z" },
    { url = "https://files.pythonhosted.org/packages/bb/af/c30dd9ef6a3dce84ecb1b2393cac629047a32e66279056c6cb46c3ffd65c/pillow-13.0.0-cp314-cp314t-win32.whl", hash = "sha256:06903aac074d00c988e77a1fc435286dc498506d4ca8d6f69df9babddf4ecc15", size = 6517204, upload-time = "2026-10-16T22:17:03.722Z" },
    { url = "https://files.pythonhosted.org/packages/85/d5/ef3a8ae7609c8ab26570abf18194882534b480d245a9148b895a2262c004/pillow-13.0.0-cp314-cp314t-win_amd64.whl", hash = "sha256:9a635068d9793c7f0d929f39f18b58f1bd86c236e8e7b64167b86af9232ebca0", size = 7286695, upload-time = "2026-10-16T22:17:05.543Z" },
    { url = "https://files.pythonhosted.org/packages/84/3c/0861db0c69a03689ebe3e7599d35668a414deb5aaafd8255215e4e62e3d3/pillow-13.0.0-cp314-cp314t-win_arm64.whl", hash = "sha256:0d1a9cf7bc6917538b20f8d06b9ab2147e542f68849e96fc58eb66bdf6acc692", size = 2698098, upload-time = "2026-10-16T22:17:07.674Z" },
    { url = "https://files.pythonhosted.org/packages/6e/eb/e86a41962a3a31ad495a3d6a912d9002b01bba4a6fa71c28703abdca7f69/pillow-13.0.0-cp315-cp315-ios_13_0_arm64_iphoneos.whl", hash = "sha256:7d5e097eabd5d4915c27ac9f6e9325bb1e01a7c94d7348b5c4451d3fc30e8521", size = 4191213, upload-time = "2026-10-16T22:17:09.449Z" },
    { url = "https://files.pythonhosted.org/packages/dd/04/7e7445e706afec84ef06dc25b2c77f9cecff242c23730c62928ad1089d4a/pillow-13.0.0-cp315-cp315-ios_13_0_arm64_iphonesimulator.whl", hash = "sha256:51ebb529fc5e8abdd55302f6c3f8943037348ec2384329a3e55677f69ae2fdfc", size = 4290650, upload-time = "2026-10-16T22:17:11.196Z" },
    { url = "https://files.pythonhosted.org/packages/46/85/d534089068ac40c0f61f650389a296c812eab745a8a733f81feec39ae955/pillow-13.0.0-cp315-cp315-ios_13_0_x86_64_iphonesimulator.whl", hash = "sha256:c87a04e7f152ee4db5dbe15f0bfa3fe628a1aeedbe66b81c43b87f52c813f9ac", size = 3723078, upload-time = "2026-10-16T22:17:12.772Z" },
    { url = "https://files.pythonhosted.org/packages/ce/2b/00b5c3b401df538b5dbe311d3899730fae5ba1e21cb8b80a128887ac6747/pillow-13.0.0-cp315-cp315-macosx_10_15_x86_64.whl", hash = "sha256:20722cd5375533ad754053363a80b8fb30c79d37930a6f7228030e237ce3bd5d", size = 5572292, upload-time = "2026-10-16T22:17:14.539Z" },
    { url = "https://files.pythonhosted.org/packages/72/f5/a6b0610f946e9b54ae888ba7ad29d6e2f8d9b11f69e212d70416b7186c09/pillow-13.0.0-cp315-cp315-macosx_11_0_arm64.whl", hash = "sha256:04a63720f79e22fd54d897c233a68314c50ca0603360f54ce2bd5db8f0f43782", size = 4852222, upload-time = "2026-10-16T22:17:16.521Z" },
    { url = "https://files.pythonhosted.org/packages/1e/d0/c0ff25bb0427ec70f32aac995453321fc3c4494a46c7292ff02d9d260b04/pillow-13.0.0-cp315-cp315-manylinux_2_27_aarch64.manylinux_2_28_aarch64.whl", hash = "sha256:4f8db54177035a2b5f717f94475b74907e12a96dc74f6d487f3966b0a4694071", size = 6527349, upload-time = "2026-10-16T22:17:18.534Z" },
    { url = "https://files.pythonhosted.org/packages/85/11/e46fa0bcc0fc117f1eacc206b3d51f04d583fab328b4b740672d0438d83f/pillow-13.0.0-cp315-cp315-manylinux_2_27_x86_64.manylinux_2_28_x86_64.whl", hash = "sha256:8f36aa77f74b14a2103622b196402c71330e4e7cf4122ee45c854e9a01e0eecf", size = 7152873, upload-time = "2026-10-16T22:17:20.415Z" },
    { url = "https://files.pythonhosted.org/packages/7c/53/2bdeca705f3a58679fa9201233193c86a30238340ca29b3a152c3fcc719b/pillow-13.0.0-cp315-cp315-musllinux_1_2_aarch64.whl", hash = "sha256:149a1c323ba366f90b48e6f1a6db6582eb50512df374588de56fc909abc0f0f3", size = 6626871, upload-time = "2026-10-16T22:17:22.361Z" },
    { url = "https://files.pythonhosted.org/packages/14/de/3829030f209722ade3753bb456b805a0e7f885cf885b483407365c82e9ca/pillow-13.0.0-cp315-cp315-musllinux_1_2_x86_64.whl", hash = "sha256:e892354a424b1e82a78ba16785822bdd40de06f19446a3d4a28047df1a4f8932", size = 7236439, upload-time = "2026-10-16T22:17:24.352Z" },
    { url = "https://files.pythonhosted.org/packages/44/b1/67fc37388382bc036a74f04da5bb6fcbf90ec3ac1f45893e06176c373fd3/pillow-13.0.0-cp315-cp315-win32.whl", hash = "sha256:8e459b613cf31f8980f584387b4fe47bf08e076e288d61aa8eba1f7fd4ddbb81", size = 6508688, upload-time = "2026-10-16T22:17:26.314Z" },
    { url = "https://files.pythonhosted.org/packages/44/05/fdb6a79aee10861165526b41b7b440e36ee1ff58613b2fbefe3acbf06d4f/pillow-13.0.0-cp315-cp315-win_amd64.whl", hash = "sha256:d4737f50d23ddd11d6685faacbb9252887dde0bc7997127757247983d74399d6", size = 7281107, upload-time = "2026-10-16T22:17:28.198Z" },
    { url = "https://files.pythonhosted.org/packages/e6/9c/6c6f7dc2a566467baf121394e83de25ac287cffe34cc030726beb4be0224/pillow-13.0.0-cp315-cp315-win_arm64.whl", hash = "sha256:2310e2adfc13c6d457d7d0f2ffdd5c56a74a317650cf765887df8d515a647ac0", size = 2695513, upload-time = "2026-10-16T22:17:30.013Z" },
    { url = "https://files.pythonhosted.org/packages/23/16/e9120defdb8bff693b582d035312acc6f530cdc2bc5238a87f410efccd82/pillow-13.0.0-cp315-cp315t-macosx_10_15_x86_64.whl", hash = "sha256:21c32061a5512dc13f87cc7303e120e4d77c2f70df89a35af0e3ce246e5ac57f", size = 5578129, upload-time = "2026-10-16T22:17:31.642Z" },
    { url = "https://files.pythonhosted.org/packages/47/22/76faf2bb2448f48a84cf894c1e2bb1090d7d2b1aa521ece131cb2f05d631/pillow-13.0.0-cp315-cp315t-macosx_11_0_arm64.whl", hash = "sha256:1c774b9c0ba0d0b356f71530677b39028878a2cae5a93e0a13779cfd17120f88", size = 4857428, upload-time = "2026-10-16T22:17:33.43Z" },
    { url = "https://files.pythonhosted.org/packages/b3/64/0861ea4e03c50b14af9ed9dd8b9f388ab42f445c623a9fcbab19aef7aa55/pillow-13.0.0-cp315-cp315t-manylinux_2_27_aarch64.manylinux_2_28_aarch64.whl", hash = "sha256:20822140c9a2ba9c5e42df342b0a892ab2e102fc0e3db967a133bb9ce3f898bb", size = 6612582, upload-time = "2026-10-16T22:17:35.415Z" },
    { url = "https://files.pythonhosted.org/packages/5c/20/cd1e9b3f60a9f3d5ebe46da36955c26004092a501f7f2c42f9fcc26611bc/pillow-13.0.0-cp315-cp315t-manylinux_2_27_x86_64.manylinux_2_28_x86_64.whl", hash = "sha256:ffea6b2986a797c84b6d1d27d4f43e0b83c73fc16281a930891cd237cf0d08fe", size = 7230176, upload-time = "2026-10-16T22:17:37.362Z" },
    { url = "https://files.pythonhosted.org/packages/b6/ef/ffb0a2fc85690714fb7ac662956949645d57f15bf4426f520da361e7b6e3/pillow-13.0.0-cp315-cp315t-musllinux_1_2_aarch64.whl", hash = "sha256:05cd2cd39055d0b9650060e4513ef4a9a0aea870083950bd046a0d6490f93a22", size = 6703640, upload-time = "2026-10-16T22:17:39.313Z" },
    { url = "https://files.pythonhosted.org/packages/e0/c2/6402ee3ccb3363aeed8fdb3f9fe56703ac5377a539f0b81b53999d7e121f/pillow-13.0.0-cp315-cp315t-musllinux_1_2_x86_64.whl", hash = "sha256:c6fd031333dedcad7ce3e03d244093f43504f209e86925ebdb2b868fa4037630", size = 7309231, upload-time = "2026-10-16T22:17:41.021Z" },
    { url = "https://files.pythonhosted.org/packages/fc/96/d6b82e8b8c06ad143b66b12e0b31051e4bf489b4fabca1f390a14fe1ebde/pillow-13.0.0-cp315-cp315t-win32.whl", hash = "sha256:c50c80e3591e5cf9a8dfa6007d4f10732f02e32263850999286e56ccd650cfb2", size = 6517200, upload-time = "2026-10-16T22:17:42.886Z" },
    { url = "https://files.pythonhosted.org/packages/60/d4/0062e6005e9b270b165015aafd343364ac378ec5a685431ea42baad33357/pillow-13.0.0-cp315-cp315t-win_amd64.whl", hash = "sha256:adb3c2124c68e480f4632d06cb7caa3b48a51678475f483b4edb1c6dee29ea43", size = 7287488, upload-time = "2026-10-16T22:17:45.56Z" },
    { url = "https://files.pythonhosted.org/packages/e4/81/b8eb349746be7bce47dd95337c6634e84910af91b59aaa9159c034c614fa/pillow-13.0.0-cp315-cp315t-win_arm64.whl", hash = "sha256:4a25756244bdcce3b50580baadf320fa48297f0eeb8e114ba64139a40d4d0fc8", size = 2698073, upload-time = "2026-10-16T22:17:47.556Z" },
    { url = "https://files.pythonhosted.org/packages/68/c0/fb7b1caf25ed5ac5d46116f09b8b0706b9559833c65c667cecb1a53153f2/pillow-13.0.0-pp311-pypy311_pp80-macosx_10_15_x86_64.whl", hash = "sha256:405be6058e206a86fedce2f715ecc2343f94072d7925251632dffa2c05f70dca", size = 5521630, upload-time = "2026-10-16T22:17:50.008Z" },
    { url = "https://files.pythonhosted.org/packages/1a/e6/4d11d5b1137f4fc080605cce410cfaae4f303ad400bdec75d27d3083fa29/pillow-13.0.0-pp311-pypy311_pp80-macosx_11_0_arm64.whl", hash = "sha256:b84be41387fc00db28c13c02e30d42b02d8d8f6a4a741a1aee6012ca7f1f6039", size = 4806023, upload-time = "2026-10-16T22:17:51.932Z" },
    { url = "https://files.pythonhosted.org/packages/f1/45/0923202a658e8ff6aafd72c1a4395ebadcdebaa182c437d8595d3dd3db32/pillow-13.0.0-pp311-pypy311_pp80-manylinux_2_27_aarch64.manylinux_2_28_aarch64.whl", hash = "sha256:a192360d512305fe92d3053e4f7627bbad1f7708f1f4ad38cccd9336acabe9ad", size = 5464831, upload-time = "2026-10-16T22:17:53.742Z" },
    { url = "https://files.pythonhosted.org/packages/07/52/d3e38f0cad1dadea2a658b9a7d6ba8a04048f5ae14f011b806e5c3bd6bcb/pillow-13.0.0-pp311-pypy311_pp80-manylinux_2_27_x86_64.manylinux_2_28_x86_64.whl", hash = "sha256:83b37abd87b590acd8f47ca8a61f70893322b11834d36e07c2298dacad4d14d2", size = 6043133, upload-time = "2026-10-16T22:17:55.625Z" },
    { url = "https://files.pythonhosted.org/packages/c4/f9/2ed7685980c1d64f8131a7d87a19c369424747577152622b73ddeff163b7/pillow-13.0.0-pp311-pypy311_pp80-win_amd64.whl", hash = "sha256:73ee25cf8cf8b75d5a5aeed7cb6588f5e5dbfbb0fde51707b630bbb23897645c", size = 7365208, upload-time = "2026-10-16T22:17:57.509Z" },
    { url = "https://files.pythonhosted.org/packages/60/da/f6d644e631c5b370c5d0b899f3ccadd2780aab070b29a110527cf4e1fd2c/pillow-13.0.0-pp312-pypy312_pp80-macosx_10_15_x86_64.whl", hash = "sha256:8619685cad8efc4c38c66d3b36aad854523297c43d748b3b6f0cc03c90ba3463", size = 5523188, upload-time = "2026-10-16T22:17:59.334Z" },
    { url = "https://files.pythonhosted.org/packages/e4/b0/2594f202d743a35d4fe80682bfd96f277e5ca7aecb27cf64ef5bfc1d000b/pillow-13.0.0-pp312-pypy312_pp80-macosx_11_0_arm64.whl", hash = "sha256:7e91e97a929232cdb828889ee6ad0e48d7f40f4ec38818f4e4a8968b2b1af22e", size = 4806808, upload-time = "2026-10-16T22:18:01.188Z" },
    { url = "https://files.pythonhosted.org/packages/8e/ed/d504165ef79af6fafe25c76726cf30f544cc236002f7ed054f1d51adc4ff/pillow-13.0.0-pp312-pypy312_pp80-manylinux_2_27_aarch64.manylinux_2_28_aarch64.whl", hash = "sha256:93ff9c9c3663ce23aaa5d0b6b6abac55359e2a0c06c7e30f3771829af816be63", size = 5464358, upload-time = "2026-10-16T22:18:02.779Z" },
    { url = "https://files.pythonhosted.org/packages/7b/fe/a10aba5503ca13e9e009b8bd0a1a4ce5584bdce246245fd6f3a83701369c/pillow-13.0.0-pp312-pypy312_pp80-manylinux_2_27_x86_64.manylinux_2_28_x86_64.whl", hash = "sha256:e65dd6e75de67b2362a4fa3e16aa627595f65054dc4ec73d64680c84d592fa61", size = 6043514, upload-time = "2026-10-16T22:18:04.538Z" },
    { url = "https://files.pythonhosted.org/packages/c0/37/66b12dc476041fe523bca29c9d58fbf1ea92a4eaf73acfb9e993948f1191/pillow-13.0.0-pp312-pypy312_pp80-win_amd64.whl", hash = "sha256:567f20f1c75897d7663830da6ea8af719e03d712b1d9ee7f813319f9ece42e5a", size = 7366030, upload-time = "2026-10-16T22:18:06.638Z" },
]

[[package]]
name = "platformdirs"
version = "4.11.7"
source = { registry = "https://pypi.org/simple" }
sdist = { url = "https://files.pythonhosted.org/packages/69/b7/802a56eca9f2fac455b8bab5375a2647b0f0e14a2cd63ef077de3c4a7658/platformdirs-4.11.7.tar.gz", hash = "sha256:4f41487eeeeeb07f3a6625e61d9bc0ae6809f92d3386dbd74392fbb76108104d", size = 35127, upload-time = "2026-09-01T13:35:10.502Z" }
wheels = [
    { url = "https://files.pythonhosted.org/packages/27/6e/80993e10a0482f630cef528635789233224f36b1ffd11592aa15d13ff9ce/platformdirs-4.11.7-py3-none-any.whl", hash = "sha256:8a02cb259042c79d1cd0450facc2fe6dc9d303ae7901afbe33bf8ea0b188cef6", size = 23938, upload-time = "2026-09-01T13:35:09.02Z" },
]

[[package]]
name = "pluggy"
version = "1.6.0"
source = { registry = "https://pypi.org/simple" }
sdist = { url = "https://files.pythonhosted.org/packages/f9/e2/3e91f31a7d2b083fe6ef3fa267035b518369d9511ffab804f839851d2779/pluggy-1.6.0.tar.gz", hash = "sha256:7dcc130b76258d33b90f61b658791dede3486c3e6bfb003ee5c9bfb396dd22f3", size = 69412, upload-time = "2025-05-15T12:30:07.975Z" }
wheels = [
    { url = "https://files.pythonhosted.org/packages/54/20/4d324d65cc6d9205fabedc306948156824eb9f0ee1633355a8f7ec5c66bf/pluggy-1.6.0-py3-none-any.whl", hash = "sha256:e920276dd6813095e9377c0bc5566d94c932c33b27a3e3945d8389c374dd4746", size = 20538, upload-time = "2025-05-15T12:30:06.134Z" },
]

[[package]]
name = "prompt-toolkit"
version = "3.0.53"
source = { registry = "https://pypi.org/simple" }
dependencies = [
    { name = "wcwidth" },
]
sdist = { url = "https://files.pythonhosted.org/packages/7d/ea/39b988c938f75cb75d7045b5c69f8bfed47ee2152c8837fb403de29d6fb8/prompt_toolkit-3.0.53.tar.gz", hash = "sha256:9ec8a0ad96d5c56148b3f914aa79c1564c3fde5d2e6b876e7bc327e353cf8fa6", size = 435492, upload-time = "2026-07-26T20:56:14.758Z" }
wheels = [
    { url = "https://files.pythonhosted.org/packages/54/6f/84908cad2d6aa5144abcf7b42709fe4fdb459bc640ec7ac5786e7693dabc/prompt_toolkit-3.0.53-py3-none-any.whl", hash = "sha256:01c0891d7f9237d5e339f7d3e42cdae80b7534abb1c7c0e3352efba6231492f2", size = 392288, upload-time = "2026-07-26T20:56:12.512Z" },
]

[[package]]
name = "psutil"
version = "7.2.2"
source = { registry = "https://pypi.org/simple" }
sdist = { url = "https://files.pythonhosted.org/packages/aa/c6/d1ddf4abb55e93cebc4f2ed8b5d6dbad109ecb8d63748dd2b20ab5e57ebe/psutil-7.2.2.tar.gz", hash = "sha256:0746f5f8d406af344fd547f1c8daa5f5c33dbc293bb8d6a16d80b4bb88f59372", size = 493740, upload-time = "2026-01-28T18:14:54.428Z" }
wheels = [
    { url = "https://files.pythonhosted.org/packages/51/08/510cbdb69c25a96f4ae523f733cdc963ae654904e8db864c07585ef99875/psutil-7.2.2-cp313-cp313t-macosx_10_13_x86_64.whl", hash = "sha256:2edccc433cbfa046b980b0df0171cd25bcaeb3a68fe9022db0979e7aa74a826b", size = 130595, upload-time = "2026-01-28T18:14:57.293Z" },
    { url = "https://files.pythonhosted.org/packages/d6/f5/97baea3fe7a5a9af7436301f85490905379b1c6f2dd51fe3ecf24b4c5fbf/psutil-7.2.2-cp313-cp313t-macosx_11_0_arm64.whl", hash = "sha256:e78c8603dcd9a04c7364f1a3e670cea95d51ee865e4efb3556a3a63adef958ea", size = 131082, upload-time = "2026-01-28T18:14:59.732Z" },
    { url = "https://files.pythonhosted.org/packages/37/d6/246513fbf9fa174af531f28412297dd05241d97a75911ac8febefa1a53c6/psutil-7.2.2-cp313-cp313t-manylinux2010_x86_64.manylinux_2_12_x86_64.manylinux_2_28_x86_64.whl", hash = "sha256:1a571f2330c966c62aeda00dd24620425d4b0cc86881c89861fbc04549e5dc63", size = 181476, upload-time = "2026-01-28T18:15:01.884Z" },
    { url = "https://files.pythonhosted.org/packages/b8/b5/9182c9af3836cca61696dabe4fd1304e17bc56cb62f17439e1154f225dd3/psutil-7.2.2-cp313-cp313t-manylinux2014_aarch64.manylinux_2_17_aarch64.manylinux_2_28_aarch64.whl", hash = "sha256:917e891983ca3c1887b4ef36447b1e0873e70c933afc831c6b6da078ba474312", size = 184062, upload-time = "2026-01-28T18:15:04.436Z" },
    { url = "https://files.pythonhosted.org/packages/16/ba/0756dca669f5a9300d0cbcbfae9a4c30e446dfc7440ffe43ded5724bfd93/psutil-7.2.2-cp313-cp313t-win_amd64.whl", hash = "sha256:ab486563df44c17f5173621c7b198955bd6b613fb87c71c161f827d3fb149a9b", size = 139893, upload-time = "2026-01-28T18:15:06.378Z" },
    { url = "https://files.pythonhosted.org/packages/1c/61/8fa0e26f33623b49949346de05ec1ddaad02ed8ba64af45f40a147dbfa97/psutil-7.2.2-cp313-cp313t-win_arm64.whl", hash = "sha256:ae0aefdd8796a7737eccea863f80f81e468a1e4cf14d926bd9b6f5f2d5f90ca9", size = 135589, upload-time = "2026-01-28T18:15:08.03Z" },
    { url = "https://files.pythonhosted.org/packages/81/69/ef179ab5ca24f32acc1dac0c247fd6a13b501fd5534dbae0e05a1c48b66d/psutil-7.2.2-cp314-cp314t-macosx_10_15_x86_64.whl", hash = "sha256:eed63d3b4d62449571547b60578c5b2c4bcccc5387148db46e0c2313dad0ee00", size = 130664, upload-time = "2026-01-28T18:15:09.469Z" },
    { url = "https://files.pythonhosted.org/packages/7b/64/665248b557a236d3fa9efc378d60d95ef56dd0a490c2cd37dafc7660d4a9/psutil-7.2.2-cp314-cp314t-macosx_11_0_arm64.whl", hash = "sha256:7b6d09433a10592ce39b13d7be5a54fbac1d1228ed29abc880fb23df7cb694c9", size = 131087, upload-time = "2026-01-28T18:15:11.724Z" },
    { url = "https://files.pythonhosted.org/packages/d5/2e/e6782744700d6759ebce3043dcfa661fb61e2fb752b91cdeae9af12c2178/psutil-7.2.2-cp314-cp314t-manylinux2010_x86_64.manylinux_2_12_x86_64.manylinux_2_28_x86_64.whl", hash = "sha256:1fa4ecf83bcdf6e6c8f4449aff98eefb5d0604bf88cb883d7da3d8d2d909546a", size = 182383, upload-time = "2026-01-28T18:15:13.445Z" },
    { url = "https://files.pythonhosted.org/packages/57/49/0a41cefd10cb7505cdc04dab3eacf24c0c2cb158a998b8c7b1d27ee2c1f5/psutil-7.2.2-cp314-cp314t-manylinux2014_aarch64.manylinux_2_17_aarch64.manylinux_2_28_aarch64.whl", hash = "sha256:e452c464a02e7dc7822a05d25db4cde564444a67e58539a00f929c51eddda0cf", size = 185210, upload-time = "2026-01-28T18:15:16.002Z" },
    { url = "https://files.pythonhosted.org/packages/dd/2c/ff9bfb544f283ba5f83ba725a3c5fec6d6b10b8f27ac1dc641c473dc390d/psutil-7.2.2-cp314-cp314t-win_amd64.whl", hash = "sha256:c7663d4e37f13e884d13994247449e9f8f574bc4655d509c3b95e9ec9e2b9dc1", size = 141228, upload-time = "2026-01-28T18:15:18.385Z" },
    { url = "https://files.pythonhosted.org/packages/f2/fc/f8d9c31db14fcec13748d373e668bc3bed94d9077dbc17fb0eebc073233c/psutil-7.2.2-cp314-cp314t-win_arm64.whl", hash = "sha256:11fe5a4f613759764e79c65cf11ebdf26e33d6dd34336f8a337aa2996d71c841", size = 136284, upload-time = "2026-01-28T18:15:19.912Z" },
    { url = "https://files.pythonhosted.org/packages/e7/36/5ee6e05c9bd427237b11b3937ad82bb8ad2752d72c6969314590dd0c2f6e/psutil-7.2.2-cp36-abi3-macosx_10_9_x86_64.whl", hash = "sha256:ed0cace939114f62738d808fdcecd4c869222507e266e574799e9c0faa17d486", size = 129090, upload-time = "2026-01-28T18:15:22.168Z" },
    { url = "https://files.pythonhosted.org/packages/80/c4/f5af4c1ca8c1eeb2e92ccca14ce8effdeec651d5ab6053c589b074eda6e1/psutil-7.2.2-cp36-abi3-macosx_11_0_arm64.whl", hash = "sha256:1a7b04c10f32cc88ab39cbf606e117fd74721c831c98a27dc04578deb0c16979", size = 129859, upload-time = "2026-01-28T18:15:23.795Z" },
    { url = "https://files.pythonhosted.org/packages/b5/70/5d8df3b09e25bce090399cf48e452d25c935ab72dad19406c77f4e828045/psutil-7.2.2-cp36-abi3-manylinux2010_x86_64.manylinux_2_12_x86_64.manylinux_2_28_x86_64.whl", hash = "sha256:076a2d2f923fd4821644f5ba89f059523da90dc9014e85f8e45a5774ca5bc6f9", size = 155560, upload-time = "2026-01-28T18:15:25.976Z" },
    { url = "https://files.pythonhosted.org/packages/63/65/37648c0c158dc222aba51c089eb3bdfa238e621674dc42d48706e639204f/psutil-7.2.2-cp36-abi3-manylinux2014_aarch64.manylinux_2_17_aarch64.manylinux_2_28_aarch64.whl", hash = "sha256:b0726cecd84f9474419d67252add4ac0cd9811b04d61123054b9fb6f57df6e9e", size = 156997, upload-time = "2026-01-28T18:15:27.794Z" },
    { url = "https://files.pythonhosted.org/packages/8e/13/125093eadae863ce03c6ffdbae9929430d116a246ef69866dad94da3bfbc/psutil-7.2.2-cp36-abi3-musllinux_1_2_aarch64.whl", hash = "sha256:fd04ef36b4a6d599bbdb225dd1d3f51e00105f6d48a28f006da7f9822f2606d8", size = 148972, upload-time = "2026-01-28T18:15:29.342Z" },
    { url = "https://files.pythonhosted.org/packages/04/78/0acd37ca84ce3ddffaa92ef0f571e073faa6d8ff1f0559ab1272188ea2be/psutil-7.2.2-cp36-abi3-musllinux_1_2_x86_64.whl", hash = "sha256:b58fabe35e80b264a4e3bb23e6b96f9e45a3df7fb7eed419ac0e5947c61e47cc", size = 148266, upload-time = "2026-01-28T18:15:31.597Z" },
    { url = "https://files.pythonhosted.org/packages/b4/90/e2159492b5426be0c1fef7acba807a03511f97c5f86b3caeda6ad92351a7/psutil-7.2.2-cp37-abi3-win_amd64.whl", hash = "sha256:eb7e81434c8d223ec4a219b5fc1c47d0417b12be7ea866e24fb5ad6e84b3d988", size = 137737, upload-time = "2026-01-28T18:15:33.849Z" },
    { url = "https://files.pythonhosted.org/packages/8c/c7/7bb2e321574b10df20cbde462a94e2b71d05f9bbda251ef27d104668306a/psutil-7.2.2-cp37-abi3-win_arm64.whl", hash = "sha256:8c233660f575a5a89e6d4cb65d9f938126312bca76d8fe087b947b3a1aaac9ee", size = 134617, upload-time = "2026-01-28T18:15:36.514Z" },
]

[[package]]
name = "ptyprocess"
version = "0.7.0"
source = { registry = "https://pypi.org/simple" }
sdist = { url = "https://files.pythonhosted.org/packages/20/e5/16ff212c1e452235a90aeb09066144d0c5a6a8c0834397e03f5224495c4e/ptyprocess-0.7.0.tar.gz", hash = "sha256:5c5d0a3b48ceee0b48485e0c26037c0acd7d29765ca3fbb5cb3831d347423220", size = 70762, upload-time = "2020-12-28T15:15:30.155Z" }
wheels = [
    { url = "https://files.pythonhosted.org/packages/22/a6/858897256d0deac81a172289110f31629fc4cee19b6f01283303e18c8db3/ptyprocess-0.7.0-py2.py3-none-any.whl", hash = "sha256:4b41f3967fce3af57cc7e94b888626c18bf37a083e3651ca8feeb66d492fef35", size = 13993, upload-time = "2020-12-28T15:15:28.35Z" },
]

[[package]]
name = "pure-eval"
version = "0.2.3"
source = { registry = "https://pypi.org/simple" }
sdist = { url = "https://files.pythonhosted.org/packages/cd/05/0a34433a064256a578f1783a10da6df098ceaa4a57bbeaa96a6c0352786b/pure_eval-0.2.3.tar.gz", hash = "sha256:5f4e983f40564c576c7c8635ae88db5956bb2229d7e9237d03b3c0b0190eaf42", size = 19752, upload-time = "2024-07-21T12:58:21.801Z" }
wheels = [
    { url = "https://files.pythonhosted.org/packages/8e/37/efad0257dc6e593a18957422533ff0f87ede7c9c6ea010a2177d738fb82f/pure_eval-0.2.3-py3-none-any.whl", hash = "sha256:1db8e35b67b3d218d818ae653e27f06c3aa420901fa7b081ca98cbedc874e0d0", size = 11842, upload-time = "2024-07-21T12:58:20.04Z" },
]

[[package]]
name = "pycparser"
version = "3.0"
source = { registry = "https://pypi.org/simple" }
sdist = { url = "https://files.pythonhosted.org/packages/1b/7d/92392ff7815c21062bea51aa7b87d45576f649f16458d78b7cf94b9ab2e6/pycparser-3.0.tar.gz", hash = "sha256:600f49d217304a5902ac3c37e1281c9fe94e4d0489de643a9504c5cdfdfc6b29", size = 103492, upload-time = "2026-01-21T14:26:51.89Z" }
wheels = [
    { url = "https://files.pythonhosted.org/packages/0c/c3/44f3fbbfa403ea2a7c779186dc20772604442dde72947e7d01069cbe98e3/pycparser-3.0-py3-none-any.whl", hash = "sha256:b727414169a36b7d524c1c3e31839a521725078d7b2ff038656844266160a992", size = 48172, upload-time = "2026-01-21T14:26:50.693Z" },
]

[[package]]
name = "pygments"
version = "2.21.0"
source = { registry = "https://pypi.org/simple" }
sdist = { url = "https://files.pythonhosted.org/packages/49/2e/ced460408999b33da6b31b0021b0f37d329e202d4169aeb164493778f25b/pygments-2.21.0.tar.gz", hash = "sha256:610ca751c9bc2492b38eb9a38a7fbc93edbbb2d7182edaf34e66ae493dee5c8c", size = 5005329, upload-time = "2026-08-17T08:02:48.824Z" }
wheels = [
    { url = "https://files.pythonhosted.org/packages/71/46/17f022dd3e953bf20a04a028a21ec746d942f8d2af30fa0f124fa0e6a684/pygments-2.21.0-py3-none-any.whl", hash = "sha256:2363c69b61c4a97c838da3b130dcd6468f4848992b21a82f2a63ec34377137d9", size = 1250147, upload-time = "2026-08-17T08:02:44.912Z" },
]

[[package]]
name = "pyparsing"
version = "3.3.2"
source = { registry = "https://pypi.org/simple" }
sdist = { url = "https://files.pythonhosted.org/packages/f3/91/9c6ee907786a473bf81c5f53cf703ba0957b23ab84c264080fb5a450416f/pyparsing-3.3.2.tar.gz", hash = "sha256:c777f4d763f140633dcb6d8a3eda953bf7a214dc4eff598413c070bcdc117cbc", size = 6851574, upload-time = "2026-01-21T03:57:59.36Z" }
wheels = [
    { url = "https://files.pythonhosted.org/packages/10/bd/c038d7cc38edc1aa5bf91ab8068b63d4308c66c4c8bb3cbba7dfbc049f9c/pyparsing-3.3.2-py3-none-any.whl", hash = "sha256:850ba148bd908d7e2411587e247a1e4f0327839c40e2e5e6d05a007ecc69911d", size = 122781, upload-time = "2026-01-21T03:57:55.912Z" },
]

[[package]]
name = "pytest"
version = "9.1.1"
source = { registry = "https://pypi.org/simple" }
dependencies = [
    { name = "colorama", marker = "sys_platform == 'win32'" },
    { name = "iniconfig" },
    { name = "packaging" },
    { name = "pluggy" },
    { name = "pygments" },
]
sdist = { url = "https://files.pythonhosted.org/packages/e4/47/b9efed96c114afcfa3c9d3fe98a76a1d14c74a9e266d397cf6eb64be5e01/pytest-9.1.1.tar.gz", hash = "sha256:1088fbde8f2b49d95a549a195707afa7a76a3ce9bcadc26b6d71f0ffda5fe313", size = 1636369, upload-time = "2026-06-19T10:58:32.857Z" }
wheels = [
    { url = "https://files.pythonhosted.org/packages/24/25/1de2678b631f5a49215c6c96fff41ba892b0a34df68d6d80292b1b48aa7f/pytest-9.1.1-py3-none-any.whl", hash = "sha256:37a86b45efb9a47a61a36449063e8e18d0cab3161329fc099eb21783169c4f0c", size = 386536, upload-time = "2026-06-19T10:58:31.347Z" },
]

[[package]]
name = "pytest-cov"
version = "7.1.0"
source = { registry = "https://pypi.org/simple" }
dependencies = [
    { name = "coverage", extra = ["toml"] },
    { name = "pluggy" },
    { name = "pytest" },
]
sdist = { url = "https://files.pythonhosted.org/packages/b1/51/a849f96e117386044471c8ec2bd6cfebacda285da9525c9106aeb28da671/pytest_cov-7.1.0.tar.gz", hash = "sha256:30674f2b5f6351aa09702a9c8c364f6a01c27aae0c1366ae8016160d1efc56b2", size = 55592, upload-time = "2026-03-21T20:11:16.284Z" }
wheels = [
    { url = "https://files.pythonhosted.org/packages/9d/7a/d968e294073affff457b041c2be9868a40c1c71f4a35fcc1e45e5493067b/pytest_cov-7.1.0-py3-none-any.whl", hash = "sha256:a0461110b7865f9a271aa1b51e516c9a95de9d696734a2f71e3e78f46e1d4678", size = 22876, upload-time = "2026-03-21T20:11:14.438Z" },
]

[[package]]
name = "pytest-xdist"
version = "3.8.0"
source = { registry = "https://pypi.org/simple" }
dependencies = [
    { name = "execnet" },
    { name = "pytest" },
]
sdist = { url = "https://files.pythonhosted.org/packages/78/b4/439b179d1ff526791eb921115fca8e44e596a13efeda518b9d845a619450/pytest_xdist-3.8.0.tar.gz", hash = "sha256:7e578125ec9bc6050861aa93f2d59f1d8d085595d6551c2c90b6f4fad8d3a9f1", size = 88069, upload-time = "2025-07-01T13:30:59.346Z" }
wheels = [
    { url = "https://files.pythonhosted.org/packages/ca/31/d4e37e9e550c2b92a9cbc2e4d0b7420a27224968580b5a447f420847c975/pytest_xdist-3.8.0-py3-none-any.whl", hash = "sha256:202ca578cfeb7370784a8c33d6d05bc6e13b4f25b5053c30a152269fd10f0b88", size = 46396, upload-time = "2025-07-01T13:30:56.632Z" },
]

[[package]]
name = "python-dateutil"
version = "2.9.0.post0"
source = { registry = "https://pypi.org/simple" }
dependencies = [
    { name = "six" },
]
sdist = { url = "https://files.pythonhosted.org/packages/66/c0/0c8b6ad9f17a802ee498c46e004a0eb49bc148f2fd230864601a86dcf6db/python-dateutil-2.9.0.post0.tar.gz", hash = "sha256:37dd54208da7e1cd875388217d5e00ebd4179249f90fb72437e91a35459a0ad3", size = 342432, upload-time = "2024-03-01T18:36:20.211Z" }
wheels = [
    { url = "https://files.pythonhosted.org/packages/ec/57/56b9bcc3c9c6a792fcbaf139543cee77261f3651ca9da0c93f5c1221264b/python_dateutil-2.9.0.post0-py2.py3-none-any.whl", hash = "sha256:a8b2bc7bffae282281c8140a97d3aa9c14da0b136dfe83f850eea9a5f7470427", size = 229892, upload-time = "2024-03-01T18:36:18.57Z" },
]

[[package]]
name = "pyzmq"
version = "27.2.0"
source = { registry = "https://pypi.org/simple" }
dependencies = [
    { name = "cffi", marker = "implementation_name == 'pypy'" },
]
sdist = { url = "https://files.pythonhosted.org/packages/e7/8d/5b3d5631c2f4b4b8862f64cd0c9eb777b5710eeb5125b4be8dd0a200a4c0/pyzmq-27.2.0.tar.gz", hash = "sha256:54d4259d1bfae24ecdb5ca79f7acc2eac6c286a02d6a0ae617797cb45f0726d3", size = 292316, upload-time = "2026-08-20T19:08:21.19Z" }
wheels = [
    { url = "https://files.pythonhosted.org/packages/1d/2e/8897afa4538707d86645f51cc50e66b2b84900edb1be9dc9af2c2fc04e5d/pyzmq-27.2.0-cp311-cp311-macosx_10_15_universal2.whl", hash = "sha256:9216132843d139a123f243c07fe70f7487dce5041093dd77040f9adb5dc91872", size = 1457109, upload-time = "2026-08-20T19:06:26.022Z" },
    { url = "https://files.pythonhosted.org/packages/d1/bc/dbce7bc1654fa25b1e68b9bad9e547906f581ce919c186a88ed951cb794c/pyzmq-27.2.0-cp311-cp311-manylinux2014_i686.manylinux_2_17_i686.whl", hash = "sha256:d41ebb260b69329b7d4a2936d44c872c86dd785355b51366c8b14e07ed7e9373", size = 985701, upload-time = "2026-08-20T19:06:27.481Z" },
    { url = "https://files.pythonhosted.org/packages/95/cf/6981738b57c83fef33f356141ad83bf51e92f2f70c9d5767affd1a699f07/pyzmq-27.2.0-cp311-cp311-manylinux_2_26_aarch64.manylinux_2_28_aarch64.whl", hash = "sha256:468139ddb2e494d06e586bd3a6835077e8b3764560c8db552fe685c5867fc24e", size = 714285, upload-time = "2026-08-20T19:06:28.962Z" },
    { url = "https://files.pythonhosted.org/packages/50/b5/13657961a845e29c28a4e7ac4202999ec90b3bba1890a5469ce2ae90359d/pyzmq-27.2.0-cp311-cp311-manylinux_2_26_x86_64.manylinux_2_28_x86_64.whl", hash = "sha256:39755dc4a923021bd0677990ffdbc21cff0e1ee1cf07fe3817acea153ef4cb67", size = 888465, upload-time = "2026-08-20T19:06:30.4Z" },
    { url = "https://files.pythonhosted.org/packages/58/5a/ca7ee7a767413d4ba858e93748b95e30b35b8c139849fba94de4433ea2e5/pyzmq-27.2.0-cp311-cp311-musllinux_1_2_aarch64.whl", hash = "sha256:714f8cbd66c7e405338d668f79d2fe83fe923defe348e843be998603cf92eeff", size = 1705731, upload-time = "2026-08-20T19:06:31.819Z" },
    { url = "https://files.pythonhosted.org/packages/0b/8b/083f6184e4eba566c9a3cc9974b1b0fe327b7093788135ba8133edaa67a6/pyzmq-27.2.0-cp311-cp311-musllinux_1_2_i686.whl", hash = "sha256:1132805970045adb9f5f05dd57040978286a8e21a5475f2c2ddf1bc983b9a2c7", size = 2074243, upload-time = "2026-08-20T19:06:33.36Z" },
    { url = "https://files.pythonhosted.org/packages/57/f5/249362b664ae725d534c8843214fa9fd7fccd74532a19e24603954a88a7d/pyzmq-27.2.0-cp311-cp311-musllinux_1_2_x86_64.whl", hash = "sha256:b26f2d0493b79ce3c3112c8a12649418915582ba4707b8ed9f44febf2be71f42", size = 1926859, upload-time = "2026-08-20T19:06:34.796Z" },
    { url = "https://files.pythonhosted.org/packages/bf/cc/23c613c15f06d879f13364d14c17e5e4e8304049411e96c1410e6e56c3ea/pyzmq-27.2.0-cp311-cp311-win32.whl", hash = "sha256:44f261eca7dfb9904ea2b56428f59ab693bbe2715c0413a701f17b067ebf877c", size = 570747, upload-time = "2026-08-20T19:06:36.337Z" },
    { url = "https://files.pythonhosted.org/packages/dc/bc/bbbcf89003c93f18e33665c26e3c48d75e3915c3dd22887f3a7aea2c5e26/pyzmq-27.2.0-cp311-cp311-win_amd64.whl", hash = "sha256:8b86e04f55af0f4d8cd8ecf14c0b8b81ebc8fd66fa20126b753514628ecadc7e", size = 644845, upload-time = "2026-08-20T19:06:37.711Z" },
    { url = "https://files.pythonhosted.org/packages/14/c5/4635d0ba2b8493edf6d5541fff0b07fa1d986fdfc29c596a53a21e20f9af/pyzmq-27.2.0-cp311-cp311-win_arm64.whl", hash = "sha256:917d601e9540098f580d2723d0ce6402cdb6f02bc8dc2de74e0dca6e13bffd1b", size = 567495, upload-time = "2026-08-20T19:06:39.246Z" },
    { url = "https://files.pythonhosted.org/packages/57/8a/153532fa53db30e116118164f3af269a1f3966b3e2ba32c89b12fe864bd8/pyzmq-27.2.0-cp312-abi3-macosx_10_15_universal2.whl", hash = "sha256:591c8de5851c5ea372194469fe97587b97c3b641e9a70f31bb3474acbfde0241", size = 1431074, upload-time = "2026-08-20T19:06:40.601Z" },
    { url = "https://files.pythonhosted.org/packages/c8/ef/c08b91248bb90a9efa81fa00ba81b69c157c74d0c5efbb2c319d91babb62/pyzmq-27.2.0-cp312-abi3-manylinux2014_i686.manylinux_2_17_i686.whl", hash = "sha256:00e73942ef12cecbc7951c4a9104bb8ffaed742abb13af2da6833d90dd368cef", size = 973915, upload-time = "2026-08-20T19:06:42.037Z" },
    { url = "https://files.pythonhosted.org/packages/b4/78/a3a3a86c2b00fadb92ece1ca4f8f028d62b2ce9ac3526097239ab2d6fba9/pyzmq-27.2.0-cp312-abi3-manylinux_2_26_aarch64.manylinux_2_28_aarch64.whl", hash = "sha256:1f8079d0521fe94bbb401fe9407578b28f3701627c8be2c9f7e0c5b77dcb0109", size = 697722, upload-time = "2026-08-20T19:06:43.325Z" },
    { url = "https://files.pythonhosted.org/packages/62/2c/d5828306f795e8d34676d266823b74e2101e0ad3760d12083de3e02abbb2/pyzmq-27.2.0-cp312-abi3-manylinux_2_26_x86_64.manylinux_2_28_x86_64.whl", hash = "sha256:dea74fd65f1fc5f7fe167916a473ebe6ed6174e5e5d9de11ea6583661be6cf43", size = 872258, upload-time = "2026-08-20T19:06:44.627Z" },
    { url = "https://files.pythonhosted.org/packages/09/52/51253b78fd8739293e283407eeecb14215c02c71b6519af21f6eed8e69cd/pyzmq-27.2.0-cp312-abi3-manylinux_2_38_riscv64.manylinux_2_39_riscv64.whl", hash = "sha256:dcc99ca132b667a4ed750afd42db4ea73288f18425a9b2e3c0af095665c491f5", size = 739591, upload-time = "2026-08-20T19:06:46.214Z" },
    { url = "https://files.pythonhosted.org/packages/e6/3e/142c85b67a4c9678629b0cf6d5125b29663d75be69bfaa57a3cac344d780/pyzmq-27.2.0-cp312-abi3-musllinux_1_2_aarch64.whl", hash = "sha256:b8d5f66e4a8246cf77f7b8f7902af64f00553368fa0373c89d99b78f0ad79394", size = 1689031, upload-time = "2026-08-20T19:06:47.612Z" },
    { url = "https://files.pythonhosted.org/packages/0e/ee/0776fb0f98ed1eb74d77240087fef0ab045b6ad15cb09555c6c5134c98ad/pyzmq-27.2.0-cp312-abi3-musllinux_1_2_i686.whl", hash = "sha256:d1526b42a2e725b84ed226f37becedc250c6347594e5ed304e4e9aff68c9aec3", size = 2059547, upload-time = "2026-08-20T19:06:49.064Z" },
    { url = "https://files.pythonhosted.org/packages/aa/0e/ec77f691a4aebe29ab6329f996fb0e0270c876a3016086e3ca6ef733bcae/pyzmq-27.2.0-cp312-abi3-musllinux_1_2_x86_64.whl", hash = "sha256:f707bcf2c1d007d14d70531d4dd7b41060881c73efa845580bf6faaf9ea24d42", size = 1910457, upload-time = "2026-08-20T19:06:50.783Z" },
    { url = "https://files.pythonhosted.org/packages/30/97/1f5530ff4fc271b4597048371d5af972c2baab51be132ba15874e0327a6a/pyzmq-27.2.0-cp312-abi3-win32.whl", hash = "sha256:fdaaa4ea3242f6ad298eb5177eb042aea5c73c30e76d20caee7b15af20d24ec2", size = 563450, upload-time = "2026-08-20T19:06:52.307Z" },
    { url = "https://files.pythonhosted.org/packages/02/8b/b83f7780dad22e0878e4c7bd9158ebd24ed12bc3d5e3a471cd0576f77ded/pyzmq-27.2.0-cp312-abi3-win_amd64.whl", hash = "sha256:2c218c6ab8bc447ba62054b581fd30209689d199c6ecb253f79615ca74a38e12", size = 628633, upload-time = "2026-08-20T19:06:53.809Z" },
    { url = "https://files.pythonhosted.org/packages/52/aa/3918b5ac7f9987bd9c421b065074fd7409ded88f856f2c704a24341877ec/pyzmq-27.2.0-cp312-abi3-win_arm64.whl", hash = "sha256:348d6fd3e4b81ae4580622ea8c2ea60224e84b2ac1b3be4482e6edc7de06e7a3", size = 556006, upload-time = "2026-08-20T19:06:55.242Z" },
    { url = "https://files.pythonhosted.org/packages/83/5e/d0541596b48c5a19f85dcbea83d6673d8e91681cdf853eb194c31fc9766e/pyzmq-27.2.0-cp313-cp313-android_24_arm64_v8a.whl", hash = "sha256:c551b9e2f86dc625fcb1a032c0d68042678caf96a8dd7c28796766b673bd5b52", size = 1127193, upload-time = "2026-08-20T19:06:56.545Z" },
    { url = "https://files.pythonhosted.org/packages/50/9f/8c7411bb283982d46e6d56dca6a095678c87eb0398daead12776d9881ac2/pyzmq-27.2.0-cp313-cp313-android_24_x86_64.whl", hash = "sha256:288cc790da0e3064a14a38ddc56ba169dada8c8af4cb86518db2bcbd380eedbb", size = 1166833, upload-time = "2026-08-20T19:06:58.011Z" },
    { url = "https://files.pythonhosted.org/packages/f9/84/a849161ff88b2de9b991cc8ab332218824741122fdc4fdf222a5b822ac8c/pyzmq-27.2.0-cp314-cp314-android_24_arm64_v8a.whl", hash = "sha256:3d45189c0c3c99f817b7fefff0d32eeef684cf33e1e3c0fc4281515357c54702", size = 1134452, upload-time = "2026-08-20T19:06:59.898Z" },
    { url = "https://files.pythonhosted.org/packages/3c/34/ff4aaff0cfba2a4d7ad1a16ffedc52c6deb89fcf673d455085446b23f215/pyzmq-27.2.0-cp314-cp314-android_24_x86_64.whl", hash = "sha256:d61910b52be5b2cd8b248dbcbe3a1b0275556a7d99fb613fc43323b546e273b8", size = 1167520, upload-time = "2026-08-20T19:07:01.283Z" },
    { url = "https://files.pythonhosted.org/packages/b6/07/42111e9dc1041d78b4443d6eb1b82b027f1a58178dc8a38385effbc72ad5/pyzmq-27.2.0-cp314-cp314t-macosx_10_15_universal2.whl", hash = "sha256:3ab6eb88590e510ab16715c32dbba12000da9bee989fdadd9ee19a234c492eb7", size = 1466289, upload-time = "2026-08-20T19:07:02.738Z" },
    { url = "https://files.pythonhosted.org/packages/4b/b4/def7a478458da78665840564161772e7e938600c32a89f28e8b221b54d2d/pyzmq-27.2.0-cp314-cp314t-manylinux2014_i686.manylinux_2_17_i686.whl", hash = "sha256:1ecbdd131b9669f62d3a45afee5527c7ae9f141e4301267f21714c90bd21725f", size = 975868, upload-time = "2026-08-20T19:07:04.155Z" },
    { url = "https://files.pythonhosted.org/packages/38/d5/e3e85f7fea37153097aaff49db9e33093909cc2a7b22c1ac4ebe546600fc/pyzmq-27.2.0-cp314-cp314t-manylinux_2_26_aarch64.manylinux_2_28_aarch64.whl", hash = "sha256:3146385b94a760236c5eceff468a66a296a716ca98a2e0f9217b1518118466b1", size = 706054, upload-time = "2026-08-20T19:07:05.623Z" },
    { url = "https://files.pythonhosted.org/packages/1c/ef/3b7d9449b223183222bf517245e1e53d5f1ab8c10be8b45f6a301b2f994a/pyzmq-27.2.0-cp314-cp314t-manylinux_2_26_x86_64.manylinux_2_28_x86_64.whl", hash = "sha256:9846e881620dd62566ca76a53e384c3f37490faf4b9240aebc7498810dfca853", size = 878984, upload-time = "2026-08-20T19:07:07.153Z" },
    { url = "https://files.pythonhosted.org/packages/be/a5/8b49dbd494f6dcfda69dc4cade322a4b02706ef4e3d30cc366d4e369899f/pyzmq-27.2.0-cp314-cp314t-musllinux_1_2_aarch64.whl", hash = "sha256:d9527e3dbaef1edaeeb2446fa7379446814a43ade8adc7c4a5ebe69437815ddd", size = 1697489, upload-time = "2026-08-20T19:07:08.945Z" },
    { url = "https://files.pythonhosted.org/packages/da/5a/4bb8280901130c26ea25f0cbb4a6d39d94250860c6b3dbd912f1cf48fca7/pyzmq-27.2.0-cp314-cp314t-musllinux_1_2_i686.whl", hash = "sha256:56b48fa9d478a3af7254f397697a62f5ad3e1bb677e200b2701f0c290d97e5af", size = 2064236, upload-time = "2026-08-20T19:07:10.384Z" },
    { url = "https://files.pythonhosted.org/packages/de/38/f433af66922554adb2b5f79e897018c8e19a90b9eaeb49c4814f8355ebe4/pyzmq-27.2.0-cp314-cp314t-musllinux_1_2_x86_64.whl", hash = "sha256:bf0b6e4ce1bb089751c504c5493d6b0557eabd02dd21b76e9086cf964234b103", size = 1917424, upload-time = "2026-08-20T19:07:11.909Z" },
    { url = "https://files.pythonhosted.org/packages/36/81/ea1c1ae3f801d96ba2c269e056761ebcfe023476e651d3af2a7817962051/pyzmq-27.2.0-cp314-cp314t-win32.whl", hash = "sha256:fba8afcf265c6e9fbe1594cb045d4765c6c9a7d607653a8196067ef23566b843", size = 591103, upload-time = "2026-08-20T19:07:13.451Z" },
    { url = "https://files.pythonhosted.org/packages/8a/04/149a627707e780fa9f2c1ede3590c14fa6b18b5576d15744342622299a50/pyzmq-27.2.0-cp314-cp314t-win_amd64.whl", hash = "sha256:d1bc1d380a91d954ed5fc9f12915dba014eed0978d2de05ee7ca688bdaac144a", size = 670215, upload-time = "2026-08-20T19:07:15.069Z" },
    { url = "https://files.pythonhosted.org/packages/30/ba/f9c3c1536c41ef3dbf765ea04218990e2056e558f98184ecd883767fc501/pyzmq-27.2.0-cp314-cp314t-win_arm64.whl", hash = "sha256:c7cfb75caa83f5153c687e9d2107f64b5ef0ef0d6edd260d3ff920baaaa69101", size = 582252, upload-time = "2026-08-20T19:07:16.582Z" },
    { url = "https://files.pythonhosted.org/packages/fa/00/78fe097a304a408275747ce43f20428789130b059c5649956277c20f30cf/pyzmq-27.2.0-cp315-cp315-android_24_arm64_v8a.whl", hash = "sha256:c5129a8fe43ecc49b99eb75616603d483a3c2fcaef504988fafe8ea392aea98b", size = 1134295, upload-time = "2026-08-20T19:07:17.94Z" },
    { url = "https://files.pythonhosted.org/packages/f2/83/1c36270658d2ee56e23a3f9ef5fbcb94cbd2f9fe966a6641f2f38e697162/pyzmq-27.2.0-cp315-cp315-android_24_x86_64.whl", hash = "sha256:baa2ce3485145653194d6c8c5beedd1e9f0bf46a0919c9fa2fe2204fc35b74d9", size = 1167492, upload-time = "2026-08-20T19:07:19.476Z" },
    { url = "https://files.pythonhosted.org/packages/58/b2/f0ae223438d7faa991f6feefdc823815f11cc604f898738376b59fd96515/pyzmq-27.2.0-cp315-cp315t-macosx_10_15_universal2.whl", hash = "sha256:e1ed46048d1920cabc96d952a0d5cfe4127ad8db572c335aae4e3c57b9278d7f", size = 1465992, upload-time = "2026-08-20T19:07:20.941Z" },
    { url = "https://files.pythonhosted.org/packages/59/46/fb56f3f37a6a0937b0e1d2885e808b5eedc171320bac85573cfae78fa9bc/pyzmq-27.2.0-cp315-cp315t-manylinux2014_i686.manylinux_2_17_i686.whl", hash = "sha256:e0fa0bc6b1a184aee59b32efcd1b7f0e6d5b8f9387799e4c16a4cb66a86747d6", size = 976118, upload-time = "2026-08-20T19:07:22.577Z" },
    { url = "https://files.pythonhosted.org/packages/21/82/a2c9bfd7c4d34eea1278493cd041bc000d41acb4463c89ceaad29dc813b6/pyzmq-27.2.0-cp315-cp315t-manylinux_2_26_aarch64.manylinux_2_28_aarch64.whl", hash = "sha256:0f4bd6743e8bf854c3bfce892dd6578a514aabf128e37a4b2eafcf01856f7e44", size = 705968, upload-time = "2026-08-20T19:07:24.019Z" },
    { url = "https://files.pythonhosted.org/packages/d6/12/b906b269116b6591dc15c0acc5d04c043957c8a531d336999731f4b1d899/pyzmq-27.2.0-cp315-cp315t-manylinux_2_26_x86_64.manylinux_2_28_x86_64.whl", hash = "sha256:95369ed6626afcfe2ac89832fb1b917c077fbeb905fbbe5d918349ce0222b89b", size = 879011, upload-time = "2026-08-20T19:07:25.428Z" },
    { url = "https://files.pythonhosted.org/packages/12/13/f96359534bfb77651c15f1fbfc4bfdd7ec3489d23f434706d39598dd0dcd/pyzmq-27.2.0-cp315-cp315t-musllinux_1_2_aarch64.whl", hash = "sha256:40124779c3a56ad5d91902df1ff89159cb414b6c1a0ee697abcc66cf5e6db62d", size = 1697496, upload-time = "2026-08-20T19:07:26.821Z" },
    { url = "https://files.pythonhosted.org/packages/21/b4/2c007ae5f2fe5eca86cbfbc874ed86b5135f2f7812615dfd78606d3c93f6/pyzmq-27.2.0-cp315-cp315t-musllinux_1_2_i686.whl", hash = "sha256:ec8a318dfc27c7d946651b3d9e8025d5734f30c168a822195601827207bac09b", size = 2064347, upload-time = "2026-08-20T19:07:28.315Z" },
    { url = "https://files.pythonhosted.org/packages/9b/88/767af3a6630c15215f3a66700ec79598a375edd1fdc9d75a3ad522178c01/pyzmq-27.2.0-cp315-cp315t-musllinux_1_2_x86_64.whl", hash = "sha256:88c0fac061bac269076edeb3a209acefc96cd6167c239daf1c2b404ac48d7012", size = 1917360, upload-time = "2026-08-20T19:07:29.693Z" },
    { url = "https://files.pythonhosted.org/packages/35/c1/80dd2d20d6e57bc68e1dce1e84bf3e76c9577c1bf728199985c8b4ea0fd1/pyzmq-27.2.0-cp315-cp315t-win32.whl", hash = "sha256:ac126d48cf18aa955daabef43bf0009ff76ad4deee437d09ecf15388214b5beb", size = 591073, upload-time = "2026-08-20T19:07:31.341Z" },
    { url = "https://files.pythonhosted.org/packages/f8/b5/33b781666f3f52ae834bc9c8e38f4f0483a826c5a91cccc993292007bf10/pyzmq-27.2.0-cp315-cp315t-win_amd64.whl", hash = "sha256:edce90a1e588ec63adbf612cc0ad582de4169cd216c7ae53c15f42a2ee902f35", size = 670701, upload-time = "2026-08-20T19:07:32.895Z" },
    { url = "https://files.pythonhosted.org/packages/6e/97/bc4f0edefb992df4fdebcf9f0cc40f631cd4ed277e1ed59ef2cd99a5c8c5/pyzmq-27.2.0-cp315-cp315t-win_arm64.whl", hash = "sha256:a843094b4d3d633bc3623e47a2ff50742d6af02bc1f7606aa2e67e971e21878d", size = 581985, upload-time = "2026-08-20T19:07:34.19Z" },
    { url = "https://files.pythonhosted.org/packages/93/22/7187a1f0bf2b8bf8dc6b91762438fb9b472f684f2dc4cb74a24bf8957943/pyzmq-27.2.0-pp311-pypy311_pp73-macosx_10_15_x86_64.whl", hash = "sha256:a7c1144dc61777938e932a2c9011b980b89fd8ff3733033b34c44c299187a6e1", size = 875015, upload-time = "2026-08-20T19:08:01.692Z" },
    { url = "https://files.pythonhosted.org/packages/92/71/09b71620ad52bad4eb68b1516978ecaf52ef623c3fa16e0732a03cf3274c/pyzmq-27.2.0-pp311-pypy311_pp73-macosx_11_0_arm64.whl", hash = "sha256:c218b816220d05acf6ab1bafca58926d95cbcc5fec5024724666030466308f0c", size = 774395, upload-time = "2026-08-20T19:08:03.108Z" },
    { url = "https://files.pythonhosted.org/packages/9c/cf/5c8eb9994a14ff5ee5b0cada339421748746c95aee0280c8b656741e8749/pyzmq-27.2.0-pp311-pypy311_pp73-manylinux2014_i686.manylinux_2_17_i686.whl", hash = "sha256:ae6ebbc0bfe5a21ce21e32ba567bf73df2d93888109c65acbd42506cf9395759", size = 877994, upload-time = "2026-08-20T19:08:04.724Z" },
    { url = "https://files.pythonhosted.org/packages/97/64/e22094c5555e550b6450ecfcceb6a1205d893d9a18ae27764c8c45acfb16/pyzmq-27.2.0-pp311-pypy311_pp73-manylinux_2_26_aarch64.manylinux_2_28_aarch64.whl", hash = "sha256:679b5b1dde326a921ea2c9ec1f9ea3115bfe1b4735779bbc6eb0473a0ed93f71", size = 614492, upload-time = "2026-08-20T19:08:06.487Z" },
    { url = "https://files.pythonhosted.org/packages/d2/28/5b1042899caed18278c56d54a502f5254d463afe8aea1acbecc98e053391/pyzmq-27.2.0-pp311-pypy311_pp73-manylinux_2_26_x86_64.manylinux_2_28_x86_64.whl", hash = "sha256:f5c6d8744d10b5e1eadd90a7c58f8546acf6bf680ee463f7e6ada09ad6c9f802", size = 780574, upload-time = "2026-08-20T19:08:07.987Z" },
    { url = "https://files.pythonhosted.org/packages/77/a3/f134603a671c114c6b56eb912bba890f09e2d43b8a28d243be5a5507cf2f/pyzmq-27.2.0-pp311-pypy311_pp73-win_amd64.whl", hash = "sha256:3ee8dd7031d5e23f632e0e7eee67183ca7d2536e0de35dc1e5d69f3471a791e8", size = 553961, upload-time = "2026-08-20T19:08:09.651Z" },
]

[[package]]
name = "referencing"
version = "0.37.0"
source = { registry = "https://pypi.org/simple" }
dependencies = [
    { name = "attrs" },
    { name = "rpds-py" },
    { name = "typing-extensions", marker = "python_full_version < '3.13'" },
]
sdist = { url = "https://files.pythonhosted.org/packages/22/f5/df4e9027acead3ecc63e50fe1e36aca1523e1719559c499951bb4b53188f/referencing-0.37.0.tar.gz", hash = "sha256:44aefc3142c5b842538163acb373e24cce6632bd54bdb01b21ad5863489f50d8", size = 78036, upload-time = "2025-10-13T15:30:48.871Z" }
wheels = [
    { url = "https://files.pythonhosted.org/packages/2c/58/ca301544e1fa93ed4f80d724bf5b194f6e4b945841c5bfd555878eea9fcb/referencing-0.37.0-py3-none-any.whl", hash = "sha256:381329a9f99628c9069361716891d34ad94af76e461dcb0335825aecc7692231", size = 26766, upload-time = "2025-10-13T15:30:47.625Z" },
]

[[package]]
name = "rpds-py"
version = "2026.6.3"
source = { registry = "https://pypi.org/simple" }
sdist = { url = "https://files.pythonhosted.org/packages/aa/2a/9618a122aeb2a169a28b03889a2995fe297588964333d4a7d67bdf46e147/rpds_py-2026.6.3.tar.gz", hash = "sha256:1cebd1337c242e4ec2293e541f712b2da849b29f48f0c293684b71c0632625d4", size = 64051, upload-time = "2026-06-30T07:17:53.009Z" }
wheels = [
    { url = "https://files.pythonhosted.org/packages/94/1f/a2dca5ffdbf1d475ffc4e80e4d5d720ff3a00f691795910116960ee12511/rpds_py-2026.6.3-cp311-cp311-macosx_10_12_x86_64.whl", hash = "sha256:7b689145a1485c335569bd056464f3243a29af7ed3871c7be31ad624ba239bc7", size = 342174, upload-time = "2026-06-30T07:14:54.821Z" },
    { url = "https://files.pythonhosted.org/packages/4d/dc/323d08583c0832911768663d1944f0107fcd4088704858d84b5e06d105a0/rpds_py-2026.6.3-cp311-cp311-macosx_11_0_arm64.whl", hash = "sha256:db08f45aecde626498fb3df07bcf6d2ec040af42e859a4f5040d79c200342911", size = 345513, upload-time = "2026-06-30T07:14:56.515Z" },
    { url = "https://files.pythonhosted.org/packages/0b/2a/e31989834d18d2f26ec1d2774c5b1eb3331df4ea8ada525175294c94b48a/rpds_py-2026.6.3-cp311-cp311-manylinux_2_17_aarch64.manylinux2014_aarch64.whl", hash = "sha256:acc992ab27b15f852c76755eb2ab7dce86585ddadba6fa5946e58556088845b4", size = 373783, upload-time = "2026-06-30T07:14:57.736Z" },
    { url = "https://files.pythonhosted.org/packages/87/fe/e80107ee3639585c9941c17d6a42cd65325022f656c023191fce78c324c8/rpds_py-2026.6.3-cp311-cp311-manylinux_2_17_armv7l.manylinux2014_armv7l.whl", hash = "sha256:7f88d653e7b3b779d71ae7454e20dcc9b6bae903f33c269db9f2be41bda3f261", size = 378316, upload-time = "2026-06-30T07:14:59.077Z" },
    { url = "https://files.pythonhosted.org/packages/22/6f/81e3adf81acfb6fa694de2a6e4e7d8863121e3e0799e0a7725e6cf5679c4/rpds_py-2026.6.3-cp311-cp311-manylinux_2_17_ppc64le.manylinux2014_ppc64le.whl", hash = "sha256:e52655eaf81e32593abedaa4bfe33170c8cfedf3365ed9be6e11e07f148f0278", size = 499423, upload-time = "2026-06-30T07:15:00.488Z" },
    { url = "https://files.pythonhosted.org/packages/2d/9a/41263969df0ce3d9af2a96d5005a288200af1989aed3354bfceb5fc0b21f/rpds_py-2026.6.3-cp311-cp311-manylinux_2_17_s390x.manylinux2014_s390x.whl", hash = "sha256:dfcc8b909769d19db55c7cc9541eb64b9b774b1057ffffb4f1048070475bb9f9", size = 386077, upload-time = "2026-06-30T07:15:01.911Z" },
    { url = "https://files.pythonhosted.org/packages/5e/19/7e98f468bd50346faff5b10e5297374b443bfdddacc8e9fbc65984539597/rpds_py-2026.6.3-cp311-cp311-manylinux_2_17_x86_64.manylinux2014_x86_64.whl", hash = "sha256:9c1255b302953c86a486b81d330d5ee1d5bd937691ce271b6be0ef0e299eaab7", size = 371315, upload-time = "2026-06-30T07:15:03.317Z" },
    { url = "https://files.pythonhosted.org/packages/99/3c/2b973b4d371906a134b03decfea7f5d9835a2c6d263454392e15b64b5b18/rpds_py-2026.6.3-cp311-cp311-manylinux_2_31_riscv64.whl", hash = "sha256:8d2294a31386bfa251d8c8a39472beee17db67d4f1a6eabea665d35c9a4461c3", size = 383502, upload-time = "2026-06-30T07:15:04.627Z" },
    { url = "https://files.pythonhosted.org/packages/98/2a/12e2799500af0a307bca76b63361c51f9fe479223561489c29eea1f2ee41/rpds_py-2026.6.3-cp311-cp311-manylinux_2_5_i686.manylinux1_i686.whl", hash = "sha256:f8f23ead891a3b762f35ab3b04623da7056545b48aa60d59957e6789914545da", size = 402673, upload-time = "2026-06-30T07:15:05.856Z" },
    { url = "https://files.pythonhosted.org/packages/2d/e3/21e5872d165fe08be4f229e3d5ee9d90019c0bf0e5538de60dbd54009450/rpds_py-2026.6.3-cp311-cp311-musllinux_1_2_aarch64.whl", hash = "sha256:421aba32367055614287a4292b6a17f1939c9452299f7a0209c117e990b646d4", size = 549964, upload-time = "2026-06-30T07:15:07.159Z" },
    { url = "https://files.pythonhosted.org/packages/1a/d0/5ee0fe36844297de8123bee27bc12078c1a7416ad9f1b8a8ca18d6b0c0ac/rpds_py-2026.6.3-cp311-cp311-musllinux_1_2_i686.whl", hash = "sha256:1e5822dfc2f0d4ab7e745eaa6d85945069329beeccef965af3f3bb26058fcab6", size = 615446, upload-time = "2026-06-30T07:15:08.531Z" },
    { url = "https://files.pythonhosted.org/packages/b1/80/1ea5873cb683f2fbe5f21b23ea1f6d179ead19f3c5b249b7eb5dca568ef2/rpds_py-2026.6.3-cp311-cp311-musllinux_1_2_x86_64.whl", hash = "sha256:83e35b57523816c8613fd0776b40cd8bb9f596b37ddd2692eb4a6bb5ab2f8c93", size = 576975, upload-time = "2026-06-30T07:15:09.97Z" },
    { url = "https://files.pythonhosted.org/packages/c9/e1/90ef639217a5ddb15b7f4f61b1c33911fd044ad03c311bafdd2bcab85582/rpds_py-2026.6.3-cp311-cp311-win32.whl", hash = "sha256:de3eceba0b683bcbb1ab93da016d0270df1f9ae7be716b40214c5dafac6ea45a", size = 204453, upload-time = "2026-06-30T07:15:11.324Z" },
    { url = "https://files.pythonhosted.org/packages/f2/b7/b7a1695d7af36f521fb11e80d6d3adbd744f73b921859bd3c2a2c0dc706f/rpds_py-2026.6.3-cp311-cp311-win_amd64.whl", hash = "sha256:2c54a076ca4d370980ab57bc0e31df57bbe8d41340436a90ef8b1219a3cbb127", size = 223219, upload-time = "2026-06-30T07:15:12.476Z" },
    { url = "https://files.pythonhosted.org/packages/d7/a2/145afacf796e4506062825941176ad9445c2dcf2b3b6a1f13d3030a15e19/rpds_py-2026.6.3-cp311-cp311-win_arm64.whl", hash = "sha256:168c733a7112e071bb7a66460e667edfcff06c017a3c523f7a8a8e08d0140804", size = 219137, upload-time = "2026-06-30T07:15:13.631Z" },
    { url = "https://files.pythonhosted.org/packages/5c/be/2e8974163072e7bab7df1a5acd54c4498e75e35d6d18b864d3a9d5dadc92/rpds_py-2026.6.3-cp312-cp312-macosx_10_12_x86_64.whl", hash = "sha256:a0811d33247c3d6128a3001d763f2aa056bb3425204335400ac54f89eec3a0d0", size = 343691, upload-time = "2026-06-30T07:15:14.96Z" },
    { url = "https://files.pythonhosted.org/packages/a4/73/319dfa745dd668efe89309141ded489126461fcecd2b8f3a3cda185129b6/rpds_py-2026.6.3-cp312-cp312-macosx_11_0_arm64.whl", hash = "sha256:538949e262e46caa31ac01bdb3c1e8f642622922cacbabbae6a8445d9dc33eaf", size = 338542, upload-time = "2026-06-30T07:15:16.267Z" },
    { url = "https://files.pythonhosted.org/packages/21/63/4239893be1c4d09b709b1a8f6be4188f0870084ff547f46606b8a75f1b03/rpds_py-2026.6.3-cp312-cp312-manylinux_2_17_aarch64.manylinux2014_aarch64.whl", hash = "sha256:55927d532399c2c646100ff7feb48eaa940ad70f42cd68e1328f3ded9f81ca24", size = 368180, upload-time = "2026-06-30T07:15:17.62Z" },
    { url = "https://files.pythonhosted.org/packages/1c/ca/9c5de382225234ceb37b1844ebdb140db12b2a278bb9efe2fcd19f6c82ce/rpds_py-2026.6.3-cp312-cp312-manylinux_2_17_armv7l.manylinux2014_armv7l.whl", hash = "sha256:f56f1695bc5c0871cbc33dc0130fcf503aab0c57dcc5a6700a4f49eba4f2652e", size = 375067, upload-time = "2026-06-30T07:15:18.952Z" },
    { url = "https://files.pythonhosted.org/packages/87/dc/863f69d1bf04ade34b7fe0d59b9fdf6f0135fe2d7cbca74f1d665589559d/rpds_py-2026.6.3-cp312-cp312-manylinux_2_17_ppc64le.manylinux2014_ppc64le.whl", hash = "sha256:270b293dae9058fc9fcedab50f13cebf46fb8ed1d1d54e0521a9da5d6b211975", size = 490509, upload-time = "2026-06-30T07:15:20.434Z" },
    { url = "https://files.pythonhosted.org/packages/ce/ef/eac16a12048b45ec7c7fa94f2be3438a5f26bf9cc8580b18a1cfd609b7f6/rpds_py-2026.6.3-cp312-cp312-manylinux_2_17_s390x.manylinux2014_s390x.whl", hash = "sha256:127565fead0a10943b282957bd5447804ff3160ad79f2ad2635e6d249e380680", size = 382754, upload-time = "2026-06-30T07:15:21.831Z" },
    { url = "https://files.pythonhosted.org/packages/04/8f/d2f3f532616be4d06c316ef119683e832bd3d41e112bf3a88f4151c95b17/rpds_py-2026.6.3-cp312-cp312-manylinux_2_17_x86_64.manylinux2014_x86_64.whl", hash = "sha256:ecabd69db66de867690f9797f2f8fa27ba501bbc24540cbdbdc649cd15888ba6", size = 366189, upload-time = "2026-06-30T07:15:23.371Z" },
    { url = "https://files.pythonhosted.org/packages/e3/29/41a7b0e98a4b44cd676ab7598419623373eb43b20be68c084935c1a8cf88/rpds_py-2026.6.3-cp312-cp312-manylinux_2_31_riscv64.whl", hash = "sha256:58eadac9cd119677b60e1cf8ac4052f35949d71b8a9e5556efccbe82533cf22a", size = 377750, upload-time = "2026-06-30T07:15:24.659Z" },
    { url = "https://files.pythonhosted.org/packages/2e/05/ecda0bec46f9a1565090bcdc941d023f6a25aff85fda28f89f8d19878152/rpds_py-2026.6.3-cp312-cp312-manylinux_2_5_i686.manylinux1_i686.whl", hash = "sha256:7491ee23305ac3eb59e492b6945881f5cd77a6f731061a3f25b77fd40f9e99a4", size = 395576, upload-time = "2026-06-30T07:15:25.987Z" },
    { url = "https://files.pythonhosted.org/packages/68/a8/6ed52f03ee6cb854ce78785cc9a9a672eb880e83fd7224d471f667d151f1/rpds_py-2026.6.3-cp312-cp312-musllinux_1_2_aarch64.whl", hash = "sha256:2c99f7e8ccb3dd6e3e4bfeac657a7b208c9bac8075f4b078c02d7404c34107fa", size = 543807, upload-time = "2026-06-30T07:15:27.356Z" },
    { url = "https://files.pythonhosted.org/packages/8f/d6/156c0d3eea27ba09b92562ba2364ba124c0a061b199e17eac637cd25a5e2/rpds_py-2026.6.3-cp312-cp312-musllinux_1_2_i686.whl", hash = "sha256:62698275682bf121181861295c9181e789030a2d516071f5b8f3c23c170cd0fc", size = 611187, upload-time = "2026-06-30T07:15:28.931Z" },
    { url = "https://files.pythonhosted.org/packages/f1/31/774212ed989c62f7f310220089f9b0a3fb8f40f5443d1727abd5d9f52bc9/rpds_py-2026.6.3-cp312-cp312-musllinux_1_2_x86_64.whl", hash = "sha256:a214c993455f99a89aaeadc9b21241900037adc9d97203e374d75513c5911822", size = 573030, upload-time = "2026-06-30T07:15:30.553Z" },
    { url = "https://files.pythonhosted.org/packages/c9/50/22f73127a41f1ce4f87fe39aadfb9a126345801c274aa93ae88456249327/rpds_py-2026.6.3-cp312-cp312-win32.whl", hash = "sha256:501f9f04a588d6a09179368c57071301445191767c64e4b52a6aa9871f1ef5ed", size = 202185, upload-time = "2026-06-30T07:15:32.027Z" },
    { url = "https://files.pythonhosted.org/packages/04/3a/f0ee4d4dde9d3b69dedf1b5f74e7a40017046d55052d173e418c6a94f960/rpds_py-2026.6.3-cp312-cp312-win_amd64.whl", hash = "sha256:2c958bf94822e9290a40aaf2a822d4bc5c88099093e3948ad6c571eca9272e5f", size = 220394, upload-time = "2026-06-30T07:15:33.359Z" },
    { url = "https://files.pythonhosted.org/packages/f3/83/3382fe37f809b59f02aac04dbc4e765b480b46ee0227ed516e3bdc4d3dfc/rpds_py-2026.6.3-cp312-cp312-win_arm64.whl", hash = "sha256:22bffe6042b9bcb0822bcd1955ec00e245daf17b4344e4ed8e9551b976b63e96", size = 215753, upload-time = "2026-06-30T07:15:34.778Z" },
    { url = "https://files.pythonhosted.org/packages/a4/9e/b818ee580026ec578138e961027a68820c40afeb1ec8f6819b54fb99e196/rpds_py-2026.6.3-cp313-cp313-macosx_10_12_x86_64.whl", hash = "sha256:3cfe765c1da0072636ca06628261e0ea05688e160d5c8a03e0217c3854037223", size = 343012, upload-time = "2026-06-30T07:15:36.005Z" },
    { url = "https://files.pythonhosted.org/packages/f3/6b/686d9dc4359a8f163cfbbf89ee0b4e586431de22fe8248edb63a8cf50d49/rpds_py-2026.6.3-cp313-cp313-macosx_11_0_arm64.whl", hash = "sha256:f4d78253f6996be4901669ad25319f842f740eccf4d58e3c7f3dd39e6dde1d8f", size = 338203, upload-time = "2026-06-30T07:15:37.462Z" },
    { url = "https://files.pythonhosted.org/packages/9e/9b/069aa329940f8207615e091f5eedbbd40e1e15eac68a0790fd05ccdf796c/rpds_py-2026.6.3-cp313-cp313-manylinux_2_17_aarch64.manylinux2014_aarch64.whl", hash = "sha256:54f45a148e28767bf343d33a684693c70e451c6f4c0e9904709a723fafbdfc1f", size = 367984, upload-time = "2026-06-30T07:15:39.008Z" },
    { url = "https://files.pythonhosted.org/packages/14/db/34c203e4becff3703e4d3bc121842c00b8689197f398161203a880052f4e/rpds_py-2026.6.3-cp313-cp313-manylinux_2_17_armv7l.manylinux2014_armv7l.whl", hash = "sha256:842e7b070435622248c7a2c44ae53fa1440e073cc3023bc919fed570884097a7", size = 374815, upload-time = "2026-06-30T07:15:40.253Z" },
    { url = "https://files.pythonhosted.org/packages/ee/7d/8071067d2cc453d916ad836e828c943f575e8a44612537759002a1e07381/rpds_py-2026.6.3-cp313-cp313-manylinux_2_17_ppc64le.manylinux2014_ppc64le.whl", hash = "sha256:8020133a74bd81b4572dd8e4be028a6b1ebcd70e6726edc3918008c08bee6ee6", size = 490545, upload-time = "2026-06-30T07:15:41.729Z" },
    { url = "https://files.pythonhosted.org/packages/a3/42/da06c5aa8f0484ff07f270787434204d9f4535e2f8c3b51ed402267e63c3/rpds_py-2026.6.3-cp313-cp313-manylinux_2_17_s390x.manylinux2014_s390x.whl", hash = "sha256:cdc7e35386f3847df728fbcb5e887e2d79c19e2fa1eba9e51b6621d23e3243af", size = 382828, upload-time = "2026-06-30T07:15:43.327Z" },
    { url = "https://files.pythonhosted.org/packages/57/d7/fe978efc2ae50abe48eb7464668ea99f53c010c60aeebb7b35ad27f23661/rpds_py-2026.6.3-cp313-cp313-manylinux_2_17_x86_64.manylinux2014_x86_64.whl", hash = "sha256:acac386b453c2516111b50985d60ce46e7fadb5ea71ae7b25f4c946935bf27cf", size = 365678, upload-time = "2026-06-30T07:15:44.992Z" },
    { url = "https://files.pythonhosted.org/packages/69/9d/1d8922e1990b2a6eb532b6ff53d3e73d2b3bbffc84116c75826bee73dfc6/rpds_py-2026.6.3-cp313-cp313-manylinux_2_31_riscv64.whl", hash = "sha256:425560c6fa0415f27261727bb20bd097568485e5eb0c121f1949417d1c516885", size = 377811, upload-time = "2026-06-30T07:15:46.523Z" },
    { url = "https://files.pythonhosted.org/packages/b1/3d/198dceafb4fb034a6a47347e1b0735d34e0bd4a50be4e898d408ee66cb14/rpds_py-2026.6.3-cp313-cp313-manylinux_2_5_i686.manylinux1_i686.whl", hash = "sha256:a550fb4950a06dde3beb4721f5ad4b25bf4513784665b0a8522c792e2bd822a4", size = 395382, upload-time = "2026-06-30T07:15:47.955Z" },
    { url = "https://files.pythonhosted.org/packages/1f/f1/13968e49655d40b6b19d8b9140296bbc6f1d86b3f0f6c346cf9f1adddf4b/rpds_py-2026.6.3-cp313-cp313-musllinux_1_2_aarch64.whl", hash = "sha256:4f4bca01b63096f606e095734dd56e74e175f94cfbf24ff3d63281cec61f7bb7", size = 543832, upload-time = "2026-06-30T07:15:49.33Z" },
    { url = "https://files.pythonhosted.org/packages/ac/ab/289bcb1b90bd3e40a2900c561fa0e2087345ecbb094f0b870f2345142b7c/rpds_py-2026.6.3-cp313-cp313-musllinux_1_2_i686.whl", hash = "sha256:ccffae9a092a00deb7efd545fe5e2c33c33b88e7c054337e9a74c179347d0b7d", size = 611011, upload-time = "2026-06-30T07:15:50.847Z" },
    { url = "https://files.pythonhosted.org/packages/1e/16/5043105e679436ccfbc8e5e0dd2d663ed18a8b8113515fd06a5e5d77c83e/rpds_py-2026.6.3-cp313-cp313-musllinux_1_2_x86_64.whl", hash = "sha256:1cf01971c4f2c5553b772a542e4aaf191789cd331bc2cd4ff0e6e65ba49e1e97", size = 572431, upload-time = "2026-06-30T07:15:52.394Z" },
    { url = "https://files.pythonhosted.org/packages/85/ed/adab103321c0a6565d5ae1c2998349bc3ee175b82ccc5ae8fc04cc413075/rpds_py-2026.6.3-cp313-cp313-win32.whl", hash = "sha256:8c3d1e9c15b9d51ca0391e13da1a25a0a4df3c58a37c9dc368e0736cf7f69df0", size = 201710, upload-time = "2026-06-30T07:15:53.894Z" },
    { url = "https://files.pythonhosted.org/packages/7b/ed/a03b09668e74e5dabbf2e211f6468e1820c0552f7b0500082da31841bf7b/rpds_py-2026.6.3-cp313-cp313-win_amd64.whl", hash = "sha256:9250a9a0a6fd4648b3f868da8d91a4c52b5811a62df58e753d50ae4454a36f80", size = 219454, upload-time = "2026-06-30T07:15:55.25Z" },
    { url = "https://files.pythonhosted.org/packages/27/17/b8642c12930b71bc2b25831f6708ccf0f75abcd11883932ec9ce54ba3a78/rpds_py-2026.6.3-cp313-cp313-win_arm64.whl", hash = "sha256:900a67df3fd1660b035a4761c4ce73c382ea6b35f90f9863c36c6fd8bf8b09bb", size = 215063, upload-time = "2026-06-30T07:15:56.573Z" },
    { url = "https://files.pythonhosted.org/packages/b6/36/7fbe9dcdaf857fb3f63c2a2284b62492d95f5e8334e947e5fb6e7f68c9be/rpds_py-2026.6.3-cp314-cp314-macosx_10_12_x86_64.whl", hash = "sha256:931908d9fc855d8f74783377822be318edb6dcb19e47169dc038f9a1bf60b06e", size = 344510, upload-time = "2026-06-30T07:15:57.921Z" },
    { url = "https://files.pythonhosted.org/packages/ba/54/f785cc3d3f60839ca57a5af4927a9f347b07b2799c373fc20f7949f87c7e/rpds_py-2026.6.3-cp314-cp314-macosx_11_0_arm64.whl", hash = "sha256:d7469697dce35be237db177d42e2a2ee26e6dcc5fc052078a6fefabd288c6edd", size = 339495, upload-time = "2026-06-30T07:15:59.238Z" },
    { url = "https://files.pythonhosted.org/packages/63/ef/d4cdaf309e6b095b43597103cf8c0b951d6cca2acce68c474f75ec12e0c7/rpds_py-2026.6.3-cp314-cp314-manylinux_2_17_aarch64.manylinux2014_aarch64.whl", hash = "sha256:bcfbcf66006befb9fd2aeaa9e01feaf881b4dc330a02ba07d2322b1c11be7b5d", size = 369454, upload-time = "2026-06-30T07:16:01.021Z" },
    { url = "https://files.pythonhosted.org/packages/96/4a/9559a68b7ee15db09d7981212e8c2e219d2a1d6d4faa0391d813c3496a36/rpds_py-2026.6.3-cp314-cp314-manylinux_2_17_armv7l.manylinux2014_armv7l.whl", hash = "sha256:847927daf4cffbd4e90e42bc890069897101edd015f956cb8721b3473372edda", size = 374583, upload-time = "2026-06-30T07:16:02.287Z" },
    { url = "https://files.pythonhosted.org/packages/ef/75/8964aa7d2c6e8ac43eba8eb6e6b0fdda1f46d39f2fc3e6aa9f2cb17f485d/rpds_py-2026.6.3-cp314-cp314-manylinux_2_17_ppc64le.manylinux2014_ppc64le.whl", hash = "sha256:aca6c1ef08a82bfe327cc156da694660f599923e2e6665b6d81c9c2d0ac9ffc8", size = 492919, upload-time = "2026-06-30T07:16:03.723Z" },
    { url = "https://files.pythonhosted.org/packages/8f/97/6908094ac804115e65aedfd90f1b5fee4eebebd3f6c4cfc5419939267565/rpds_py-2026.6.3-cp314-cp314-manylinux_2_17_s390x.manylinux2014_s390x.whl", hash = "sha256:ae50181a047c871561212bb97f7932a2d45fb53e947bd9b57ebad85b529cbc53", size = 383725, upload-time = "2026-06-30T07:16:05.305Z" },
    { url = "https://files.pythonhosted.org/packages/d1/9c/0d1fdc2e7aba23e290d603bc494e97bd205bae262ce33c6b32a69768ed5e/rpds_py-2026.6.3-cp314-cp314-manylinux_2_17_x86_64.manylinux2014_x86_64.whl", hash = "sha256:dc319e5a1de4b6913aac94bf6a2f9e847371e0a140a43dd4991db1a09bc2d504", size = 367255, upload-time = "2026-06-30T07:16:07.086Z" },
    { url = "https://files.pythonhosted.org/packages/c4/fe/f0209ca4a9ed074bc8acb44dfd0e81c3122e94c9689f5645b7973a866719/rpds_py-2026.6.3-cp314-cp314-manylinux_2_31_riscv64.whl", hash = "sha256:e4316bf32babbed84e691e352faf967ce2f0f024174a8643c37c94a1080374fc", size = 379060, upload-time = "2026-06-30T07:16:08.525Z" },
    { url = "https://files.pythonhosted.org/packages/c6/8d/f1cc54c616b9d8897de8738aac148d20afca93f68187475fe194d09a71b9/rpds_py-2026.6.3-cp314-cp314-manylinux_2_5_i686.manylinux1_i686.whl", hash = "sha256:8c6e5a2f750cc71c3e3b11d71661f21d6f9bc6cebc6564b1466417a1ec03ec77", size = 395960, upload-time = "2026-06-30T07:16:09.989Z" },
    { url = "https://files.pythonhosted.org/packages/fb/04/aafff00f73aeca2945f734f1d483c64ab8f472d0864ab02377fd8e89c3b2/rpds_py-2026.6.3-cp314-cp314-musllinux_1_2_aarch64.whl", hash = "sha256:4470ce197d4090875cf6affbf1f853338387428df97c4fb7b7106317b8214698", size = 545356, upload-time = "2026-06-30T07:16:11.816Z" },
    { url = "https://files.pythonhosted.org/packages/fd/cc/e229663b9e4ddac5a4acbe9085dd80a71af2a5d356b8b39d6bff233f24b0/rpds_py-2026.6.3-cp314-cp314-musllinux_1_2_i686.whl", hash = "sha256:ea964164cc9afa72d4d9b23cc28dafae93693c0a53e0b42acbff15b22c3f9ddd", size = 612319, upload-time = "2026-06-30T07:16:13.586Z" },
    { url = "https://files.pythonhosted.org/packages/e3/7a/8a0e6d3e6cd066af108b71b43122c3fe158dd9eb86acac626593a2582eb1/rpds_py-2026.6.3-cp314-cp314-musllinux_1_2_x86_64.whl", hash = "sha256:639c8929aa0afe81be836b04de888460d6bed38b9c54cfc18da8f6bfabf5af5d", size = 573508, upload-time = "2026-06-30T07:16:15.23Z" },
    { url = "https://files.pythonhosted.org/packages/87/03/2a69ab618a789cf6cf85c86bb844c62d090e700ab1a2aa676b3741b6c516/rpds_py-2026.6.3-cp314-cp314-win32.whl", hash = "sha256:882076c00c0a608b131187055ddc5ae29f2e7eaf870d6168980420d58528a5c8", size = 202504, upload-time = "2026-06-30T07:16:16.893Z" },
    { url = "https://files.pythonhosted.org/packages/85/62/a3892ba945f4e24c78f352e5de3c7620d8479f73f211406a97263d13c7d2/rpds_py-2026.6.3-cp314-cp314-win_amd64.whl", hash = "sha256:0be972be84cfcaf46c8c6edf690ca0f154ac17babf1f6a955a51579b34ad2dc5", size = 220380, upload-time = "2026-06-30T07:16:18.108Z" },
    { url = "https://files.pythonhosted.org/packages/3d/e7/c2bd44dc831931815ad11ebb5f430b5a0a4d3caa9de837107876c30c3432/rpds_py-2026.6.3-cp314-cp314-win_arm64.whl", hash = "sha256:2a9c6f195058cb45335e8cc3802745c603d716eb96bc9625950c1aac71c0c703", size = 215976, upload-time = "2026-06-30T07:16:19.654Z" },
    { url = "https://files.pythonhosted.org/packages/79/9c/fff7b74bce9a091ec9a012a03f9ff5f69364eaf9451060dfc4486da2ffdd/rpds_py-2026.6.3-cp314-cp314t-macosx_10_12_x86_64.whl", hash = "sha256:f90938e92afda60266da758ee7d363447f7f0138c9559f9e1811629580582d90", size = 346840, upload-time = "2026-06-30T07:16:21.268Z" },
    { url = "https://files.pythonhosted.org/packages/e9/44/77bcb1168b33704908295533d27f10eb811e9e3e193e8993dc99572211d3/rpds_py-2026.6.3-cp314-cp314t-macosx_11_0_arm64.whl", hash = "sha256:ec829541c45bca16e61c7ae50c20501f213605beb75d1aba91a6ee37fbbb56a4", size = 340282, upload-time = "2026-06-30T07:16:22.875Z" },
    { url = "https://files.pythonhosted.org/packages/87/3c/7a9081c7c9e645b39efe19e4ffbeccd80add246327cd9b888aecffd72317/rpds_py-2026.6.3-cp314-cp314t-manylinux_2_17_aarch64.manylinux2014_aarch64.whl", hash = "sha256:afd70d95892096cdb26f15a00c45907b17817577aa8d1c76b2dcc2788391f9e9", size = 370403, upload-time = "2026-06-30T07:16:24.415Z" },
    { url = "https://files.pythonhosted.org/packages/f7/69/af47021eb7dad6ff3396cb001c08f0f3c4d06c20253f75be6421a59fe6b7/rpds_py-2026.6.3-cp314-cp314t-manylinux_2_17_armv7l.manylinux2014_armv7l.whl", hash = "sha256:29dfa0533a5d4c94d4dfa1b694fcb56c9c63aad8330ffdd816fd225d0a7a162f", size = 376055, upload-time = "2026-06-30T07:16:26.111Z" },
    { url = "https://files.pythonhosted.org/packages/81/fc/a3bcf517084396a6dd258c592567a3c011ba4557f2fde23dceaf26e74f2e/rpds_py-2026.6.3-cp314-cp314t-manylinux_2_17_ppc64le.manylinux2014_ppc64le.whl", hash = "sha256:af05d726809bff6b141be124d4c7ce998f9c9c7f30edb1f46c07aa103d540b41", size = 494419, upload-time = "2026-06-30T07:16:27.596Z" },
    { url = "https://files.pythonhosted.org/packages/c9/eb/13d529d1788135425c7bf207f8463458ca5d92e43f3f701365b83e9dffc1/rpds_py-2026.6.3-cp314-cp314t-manylinux_2_17_s390x.manylinux2014_s390x.whl", hash = "sha256:9826217f048f620d9a712672818bf231442c1b35d96b227a07eabd11b4bb6945", size = 384848, upload-time = "2026-06-30T07:16:29.183Z" },
    { url = "https://files.pythonhosted.org/packages/8e/f4/b7ac49f30013aba8f7b9566b1dd07e81de95e708c1374b7bacc5b9bc5c9c/rpds_py-2026.6.3-cp314-cp314t-manylinux_2_17_x86_64.manylinux2014_x86_64.whl", hash = "sha256:536bceea4fa4acf7e1c61da2b5786304367c816c8895be71b8f537c480b0ea1f", size = 371369, upload-time = "2026-06-30T07:16:30.912Z" },
    { url = "https://files.pythonhosted.org/packages/31/86/6260bafa622f788b07ddec0e52d810305c8b9b0b8c27f58a2ab04bf62b4f/rpds_py-2026.6.3-cp314-cp314t-manylinux_2_31_riscv64.whl", hash = "sha256:bc0011654b91cc4fb2ae701bec0a0ba1e552c0714247fa7af6c59e0ccfa3a4e1", size = 379673, upload-time = "2026-06-30T07:16:32.486Z" },
    { url = "https://files.pythonhosted.org/packages/19/c3/03f1ee79a047b48daeca157c89a18509cde22b6b951d642b9b0af1be660a/rpds_py-2026.6.3-cp314-cp314t-manylinux_2_5_i686.manylinux1_i686.whl", hash = "sha256:539d75de9e0d536c84ff18dfeb805398e58227001ce09231a26a08b9aed1ee0e", size = 397500, upload-time = "2026-06-30T07:16:34.471Z" },
    { url = "https://files.pythonhosted.org/packages/f0/95/8ed0cd8c377dca12aea498f119fe639fc474d1461545c39d2b5872eb1c0f/rpds_py-2026.6.3-cp314-cp314t-musllinux_1_2_aarch64.whl", hash = "sha256:166cf54d9f44fc6ceb53c7860258dde44a81406646de79f8ed3234fca3b6e538", size = 545978, upload-time = "2026-06-30T07:16:36.45Z" },
    { url = "https://files.pythonhosted.org/packages/d3/f2/0eb57f0eaa83f8fc152a7e03de968ab77e1f00732bebc892b190c6eebde7/rpds_py-2026.6.3-cp314-cp314t-musllinux_1_2_i686.whl", hash = "sha256:d34c20167764fbcf927194d532dd7e0c56772f0a5f943fa5ef9e9afbba8fb9db", size = 613350, upload-time = "2026-06-30T07:16:38.213Z" },
    { url = "https://files.pythonhosted.org/packages/5b/de/e0674bdbc3ef7634989b3f854c3f34bc1f587d36e5bfdc5c378d57034619/rpds_py-2026.6.3-cp314-cp314t-musllinux_1_2_x86_64.whl", hash = "sha256:ea7bb13b7c9a29791f87a0387ba7d3ad3a6d783d827e4d3f27b40a0ff44495e2", size = 576486, upload-time = "2026-06-30T07:16:39.797Z" },
    { url = "https://files.pythonhosted.org/packages/f2/f6/21101359743cd136ada781e8210a85769578422ba460672eea0e29739200/rpds_py-2026.6.3-cp314-cp314t-win32.whl", hash = "sha256:6de4744d05bd1aa1be4ed7ea1189e3979196808008113bbbf899a460966b925e", size = 201068, upload-time = "2026-06-30T07:16:41.316Z" },
    { url = "https://files.pythonhosted.org/packages/a6/b2/9574d4d44f7760c2aa32d92a0a4f41698e33f5b204a0bf5c9758f52c79d5/rpds_py-2026.6.3-cp314-cp314t-win_amd64.whl", hash = "sha256:c7b9a2f8f4d8e90af72571d3d495deebdd7e3c75451f5b41719aee166e940fc2", size = 220600, upload-time = "2026-06-30T07:16:43.091Z" },
    { url = "https://files.pythonhosted.org/packages/08/ae/f23a2697e6ee6340a578b0f136be6483657bef0c6f9497b752bb5c0964bb/rpds_py-2026.6.3-cp315-cp315-macosx_10_12_x86_64.whl", hash = "sha256:e059c5dde6452b44424bd1834557556c226b57781dee1227af23518459722b13", size = 344726, upload-time = "2026-06-30T07:16:44.5Z" },
    { url = "https://files.pythonhosted.org/packages/c3/63/e7b3a1a5358dd32c930a1062d8e15b67fd6e8922e81df9e91706d66ee5c8/rpds_py-2026.6.3-cp315-cp315-macosx_11_0_arm64.whl", hash = "sha256:2f7c26fbc5acd2522b95d4177fe4710ffd8e9b20529e703ffbf8db4d93903f05", size = 339587, upload-time = "2026-06-30T07:16:46.255Z" },
    { url = "https://files.pythonhosted.org/packages/ec/64/10a85681916ca55fffb91b0a211f84e34297c109243484dd6394660a8a7c/rpds_py-2026.6.3-cp315-cp315-manylinux_2_17_aarch64.manylinux2014_aarch64.whl", hash = "sha256:a3086b538543802f84c843911242db20447de00d8752dd0efc936dbcf02218ba", size = 369585, upload-time = "2026-06-30T07:16:48.101Z" },
    { url = "https://files.pythonhosted.org/packages/76/c2/baf95c7c38823e12ba34407c5f5767a89e5cf2233895e56f608167ae9493/rpds_py-2026.6.3-cp315-cp315-manylinux_2_17_armv7l.manylinux2014_armv7l.whl", hash = "sha256:8f2e5c5ee828d42cb11760761c0af6507927bec42d0ad5458f97c9203b054617", size = 375479, upload-time = "2026-06-30T07:16:49.93Z" },
    { url = "https://files.pythonhosted.org/packages/6a/94/0aad06c72d65101e11d33528d438cda99a39ce0da99466e156158f2541d3/rpds_py-2026.6.3-cp315-cp315-manylinux_2_17_ppc64le.manylinux2014_ppc64le.whl", hash = "sha256:ed0c1e5d10cdc7135537988c74a0188da68e2f3c30813ba3744ab1e42e0480f9", size = 492418, upload-time = "2026-06-30T07:16:51.641Z" },
    { url = "https://files.pythonhosted.org/packages/b5/17/de3f5a479a1f056535d7489819639d8cd591ea6281d700390b43b1abd745/rpds_py-2026.6.3-cp315-cp315-manylinux_2_17_s390x.manylinux2014_s390x.whl", hash = "sha256:8c2642a7603ec0b16ed77da4555db3b4b472341904873788327c0b0d7b95f1bb", size = 384123, upload-time = "2026-06-30T07:16:53.622Z" },
    { url = "https://files.pythonhosted.org/packages/46/7d/bf09bd1b145bb2671c03e1e6d1ab8651858d90d8c7dfeadd85a37a934fd8/rpds_py-2026.6.3-cp315-cp315-manylinux_2_17_x86_64.manylinux2014_x86_64.whl", hash = "sha256:8e4320744c1ffdd95a603def63344bfab2d33edeab301c5007e7de9f9f5b3885", size = 367351, upload-time = "2026-06-30T07:16:55.241Z" },
    { url = "https://files.pythonhosted.org/packages/a3/ea/1bb734f314b8be319149ddee80b18bd41372bdcfbdf88d28131c0cd37719/rpds_py-2026.6.3-cp315-cp315-manylinux_2_31_riscv64.whl", hash = "sha256:a9f4645593036b81bbdb36b9c8e0ea0d1c3fee968c4d59db0344c14087ef143a", size = 378827, upload-time = "2026-06-30T07:16:56.841Z" },
    { url = "https://files.pythonhosted.org/packages/4b/93/d9611e5b25e26df9a3649813ed66193ace9347a7c7fc4ab7cf70e94851c0/rpds_py-2026.6.3-cp315-cp315-manylinux_2_5_i686.manylinux1_i686.whl", hash = "sha256:e55d236be29255554da47abe5c577637db7c24a02b8b46f0ca9524c855801868", size = 395966, upload-time = "2026-06-30T07:16:58.557Z" },
    { url = "https://files.pythonhosted.org/packages/c3/cb/99d77e16e5534ae1d90629bbe419ba6ee170833a6a85e3aa1cc41726fbbc/rpds_py-2026.6.3-cp315-cp315-musllinux_1_2_aarch64.whl", hash = "sha256:24e9c5386e16669b674a69c156c8eeefcb578f3b3397b713b08e6d60f3c7b187", size = 545680, upload-time = "2026-06-30T07:17:00.164Z" },
    { url = "https://files.pythonhosted.org/packages/59/15/11a29755f790cef7a2f755e8e14f4f0c33f39489e1893a632a2eee59672b/rpds_py-2026.6.3-cp315-cp315-musllinux_1_2_i686.whl", hash = "sha256:c60924535c75f1566b6eb75b5c31a48a43fef04fa2d0d201acbad8a9969c6107", size = 611853, upload-time = "2026-06-30T07:17:01.962Z" },
    { url = "https://files.pythonhosted.org/packages/68/86/0c27547e21644da938fb530f7e1a8148dd24d02db07e7a5f2567a17ce710/rpds_py-2026.6.3-cp315-cp315-musllinux_1_2_x86_64.whl", hash = "sha256:38a2fea2787428f811719ceb9114cb78964a3138838320c29ac39526c79c16ba", size = 573715, upload-time = "2026-06-30T07:17:03.693Z" },
    { url = "https://files.pythonhosted.org/packages/29/71/4d8fcf700931815594bce892255bbd973b94efaf0fc1932b0590df18d886/rpds_py-2026.6.3-cp315-cp315-win32.whl", hash = "sha256:d483fe17f01ad64b7bf7cc38fcefff1ca9fb83f8c2b2542b68f97ffe0611b369", size = 202864, upload-time = "2026-06-30T07:17:05.746Z" },
    { url = "https://files.pythonhosted.org/packages/eb/62/b577562de0edbb55b2be85ce5fd09c33e386b9b13eee09833af4240fd5c4/rpds_py-2026.6.3-cp315-cp315-win_amd64.whl", hash = "sha256:67e3a721ffc5d8d2210d3671872298c4a84e4b8035cfe42ffd7cde35d772b146", size = 220430, upload-time = "2026-06-30T07:17:07.471Z" },
    { url = "https://files.pythonhosted.org/packages/c8/95/d6d0b2509825141eef60669a5739eec88dbc6a48053d6c92993a5704defe/rpds_py-2026.6.3-cp315-cp315-win_arm64.whl", hash = "sha256:6e84adbcf4bf841aed8116a8264b9f50b4cb3e7bd89b516122e616ac56ca269e", size = 215877, upload-time = "2026-06-30T07:17:09.008Z" },
    { url = "https://files.pythonhosted.org/packages/b7/bf/f3ea278f0afd615c1d0f19cb69043a41526e2bb600c2b536eb192218eb27/rpds_py-2026.6.3-cp315-cp315t-macosx_10_12_x86_64.whl", hash = "sha256:ae6dd8f10bd17aad820876d24caec9efdafd80a318d16c0a48edb5e136902c6b", size = 346933, upload-time = "2026-06-30T07:17:10.762Z" },
    { url = "https://files.pythonhosted.org/packages/9d/29/9907bdf1c5346763cf10b7f6852aad86652168c259def904cbe0082c5864/rpds_py-2026.6.3-cp315-cp315t-macosx_11_0_arm64.whl", hash = "sha256:bdbd97738551fca3917c1bd7188bec1920bb520104f28e7e1007f9ceb17b7690", size = 340274, upload-time = "2026-06-30T07:17:12.266Z" },
    { url = "https://files.pythonhosted.org/packages/6f/2c/8e03767b5778ef25cebf74a7a91a2c3806f8eced4c92cb7406bbe060756d/rpds_py-2026.6.3-cp315-cp315t-manylinux_2_17_aarch64.manylinux2014_aarch64.whl", hash = "sha256:8b95977e7211527ab0ba576e286d023389fbeeb32a6b7b771665d333c60e5342", size = 370763, upload-time = "2026-06-30T07:17:14.107Z" },
    { url = "https://files.pythonhosted.org/packages/2e/e1/df2a7e1ba2efd796af26194250b8d42c821b46592311595162af9ef0528d/rpds_py-2026.6.3-cp315-cp315t-manylinux_2_17_armv7l.manylinux2014_armv7l.whl", hash = "sha256:d15fde0e6fb0d88a60d221204873743e5d9f0b7d29165e62cd86d0413ad74ba6", size = 376467, upload-time = "2026-06-30T07:17:15.76Z" },
    { url = "https://files.pythonhosted.org/packages/6b/de/8a0814d1946af29cb068fb259aa8622f856df1d0bab58429448726b537f5/rpds_py-2026.6.3-cp315-cp315t-manylinux_2_17_ppc64le.manylinux2014_ppc64le.whl", hash = "sha256:a136d453475ac0fcbda502ef1e6504bd28d6d904700915d278deeab0d00fe140", size = 496689, upload-time = "2026-06-30T07:17:17.308Z" },
    { url = "https://files.pythonhosted.org/packages/df/f3/f19e0c852ba13694f5a79f3b719331051573cb5693feacf8a88ffffc3a71/rpds_py-2026.6.3-cp315-cp315t-manylinux_2_17_s390x.manylinux2014_s390x.whl", hash = "sha256:f826877d462181e5eb1c26a0026b8d0cab05d99844ecb6d8bf3627a2ca0c0442", size = 385340, upload-time = "2026-06-30T07:17:18.928Z" },
    { url = "https://files.pythonhosted.org/packages/e2/ae/7ec3a9d2d4351f99e37bcb06b6b6f954512646bfdbf9742e1de727865daf/rpds_py-2026.6.3-cp315-cp315t-manylinux_2_17_x86_64.manylinux2014_x86_64.whl", hash = "sha256:79486287de1730dbaff3dbd124d0ca4d2ef7f9d29bf2544f1f93c09b5bcbbd12", size = 372179, upload-time = "2026-06-30T07:17:20.539Z" },
    { url = "https://files.pythonhosted.org/packages/d3/ac/9cee911dff2aaa9a5a8354f6610bf2e6a616de9197c5fff4f54f82585f1e/rpds_py-2026.6.3-cp315-cp315t-manylinux_2_31_riscv64.whl", hash = "sha256:808345f53cb952433ca2816f1604ff3515608a81784954f38d4452acfe8e61d5", size = 379993, upload-time = "2026-06-30T07:17:22.212Z" },
    { url = "https://files.pythonhosted.org/packages/83/6b/7c2a07ba88d1e9a936612f7a5d067467ed03d971d5a06f7d309dff044a7e/rpds_py-2026.6.3-cp315-cp315t-manylinux_2_5_i686.manylinux1_i686.whl", hash = "sha256:1967debc37f64f2c4dc90a7f563aec558b471966e12adcac4e1c4240496b6ebf", size = 398909, upload-time = "2026-06-30T07:17:23.66Z" },
    { url = "https://files.pythonhosted.org/packages/97/0b/776ffcb66783637b0031f6d58d6fb55913c8b5abf00aeecd46bf933fb477/rpds_py-2026.6.3-cp315-cp315t-musllinux_1_2_aarch64.whl", hash = "sha256:f0840b5b17057f7fd918b76183a4b5a0635f43e14eb2ce60dce1d4ee4707ea00", size = 546584, upload-time = "2026-06-30T07:17:25.264Z" },
    { url = "https://files.pythonhosted.org/packages/55/33/ba3bc04d7092bd553c9b2b195624992d2cc4f3de1f380b7b93cbee67bd79/rpds_py-2026.6.3-cp315-cp315t-musllinux_1_2_i686.whl", hash = "sha256:faa679d19a6696fd54259ad321251ad77a13e70e03dd834daa762a44fb6196ef", size = 614357, upload-time = "2026-06-30T07:17:26.888Z" },
    { url = "https://files.pythonhosted.org/packages/8b/71/14edf065f04630b1a8472f7653cad03f6c478bcf95ea0e6aed55451e33ea/rpds_py-2026.6.3-cp315-cp315t-musllinux_1_2_x86_64.whl", hash = "sha256:23a439f31ccbeff1574e24889128821d1f7917470e830cf6544dced1c662262a", size = 576533, upload-time = "2026-06-30T07:17:28.546Z" },
    { url = "https://files.pythonhosted.org/packages/ba/76/65002b08596c389105720a8c0d22298b8dc25a4baf89b2ce431343c8b1de/rpds_py-2026.6.3-cp315-cp315t-win32.whl", hash = "sha256:913ca42ccad3f8cc6e292b587ae8ae49c8c823e5dce51a736252fc7c7cdfa577", size = 201204, upload-time = "2026-06-30T07:17:30.193Z" },
    { url = "https://files.pythonhosted.org/packages/8c/97/d855d6b3c322d1f27e26f5241c42016b56cf01377ea8ed348285f54652f0/rpds_py-2026.6.3-cp315-cp315t-win_amd64.whl", hash = "sha256:ae3d4fe8c0b9213624fdce7279d70e3b148b682ca20719ebd193a23ebfa47324", size = 220719, upload-time = "2026-06-30T07:17:31.788Z" },
    { url = "https://files.pythonhosted.org/packages/b4/9c/f0d19ac587fd0e4ab6b72cda355e9c5a6166b01ef7e064e437aef8eb9fef/rpds_py-2026.6.3-pp311-pypy311_pp73-macosx_10_12_x86_64.whl", hash = "sha256:4cf2d36a2357e4d07bb5a4f98801265327b48256867816cfd2ceb001e9754a8f", size = 349791, upload-time = "2026-06-30T07:17:33.315Z" },
    { url = "https://files.pythonhosted.org/packages/38/c7/1d49d204c9fd2ee6c537601dc4c1ba921e03363ca576bfab94a00254ac9a/rpds_py-2026.6.3-pp311-pypy311_pp73-macosx_11_0_arm64.whl", hash = "sha256:30c6dc199b24a5e3e81d50da0f00858c5bbdb2617a750395687f4339c5818171", size = 352842, upload-time = "2026-06-30T07:17:34.897Z" },
    { url = "https://files.pythonhosted.org/packages/ac/e5/c0b5dc93cd0d4c06ce1f438907649514e2ea077bcd911e3154a51e96c38e/rpds_py-2026.6.3-pp311-pypy311_pp73-manylinux_2_17_aarch64.manylinux2014_aarch64.whl", hash = "sha256:9891e594296ab9dada6551c8e7b387b2721f27a67eecd528412e8906247a7b90", size = 382094, upload-time = "2026-06-30T07:17:36.514Z" },
    { url = "https://files.pythonhosted.org/packages/0d/54/ec0e907b4ca8d541112db352409bd15f871c9b243e0c92c9b5a46ae96f01/rpds_py-2026.6.3-pp311-pypy311_pp73-manylinux_2_17_armv7l.manylinux2014_armv7l.whl", hash = "sha256:b5c2dc92304aa48a4a60443b548bb12f12e119d4b72f314015e67b9e1be97fca", size = 388662, upload-time = "2026-06-30T07:17:38.235Z" },
    { url = "https://files.pythonhosted.org/packages/d3/f4/921c22a4fd0f1c1ac13a3996ffbf0aa67951e2c8ad0d1d9574938a2932e8/rpds_py-2026.6.3-pp311-pypy311_pp73-manylinux_2_17_ppc64le.manylinux2014_ppc64le.whl", hash = "sha256:127e08c0642d880cf32ca47ec2a4a77b901f7e2dd1ad9762adb13955d72ffcc9", size = 504896, upload-time = "2026-06-30T07:17:39.689Z" },
    { url = "https://files.pythonhosted.org/packages/0b/1b/a114b972cefa1ab1cdb3c7bb177cd3844a12826c507c722d3a73516dbbaf/rpds_py-2026.6.3-pp311-pypy311_pp73-manylinux_2_17_s390x.manylinux2014_s390x.whl", hash = "sha256:8bb68f03f395eb793220b45c097bd4d8c32944393da0fad8b999efac0868fc8c", size = 391545, upload-time = "2026-06-30T07:17:41.336Z" },
    { url = "https://files.pythonhosted.org/packages/4e/98/af9b3db77d47fcbe6c8c1f36e2c2147ec70292819e99c325f871584a1c11/rpds_py-2026.6.3-pp311-pypy311_pp73-manylinux_2_17_x86_64.manylinux2014_x86_64.whl", hash = "sha256:a3450b693fde92133e9f51060568a4c31fcca76d5e53bbd611e689ca446517e9", size = 380059, upload-time = "2026-06-30T07:17:42.857Z" },
    { url = "https://files.pythonhosted.org/packages/c9/ba/0efd8668b97c1d26a61566386c636a7a7a09829e474fdf807caa15a2c844/rpds_py-2026.6.3-pp311-pypy311_pp73-manylinux_2_31_riscv64.whl", hash = "sha256:5e8d07bddee435a2ff6f1920e18feff28d0bc4533e42f4bf6927fbd073312c41", size = 393235, upload-time = "2026-06-30T07:17:44.637Z" },
    { url = "https://files.pythonhosted.org/packages/62/90/8c139ee9690f73b0829f32647de6f40d826f8f443af6fa72644f96351aac/rpds_py-2026.6.3-pp311-pypy311_pp73-manylinux_2_5_i686.manylinux1_i686.whl", hash = "sha256:3a83ae6c67b7676b9878378547ca8e93ed77a580037bcbcd1d32f739e1e6089c", size = 413008, upload-time = "2026-06-30T07:17:46.225Z" },
    { url = "https://files.pythonhosted.org/packages/9c/97/0043896fdd7828ce09a1d9a8b06433714d0960fc4ff3fc4aa72b666b764e/rpds_py-2026.6.3-pp311-pypy311_pp73-musllinux_1_2_aarch64.whl", hash = "sha256:2bfd04c19ddbd6640de0b51894d764bd2758854d5b75bd102d2ef10cb9c293a9", size = 558118, upload-time = "2026-06-30T07:17:47.759Z" },
    { url = "https://files.pythonhosted.org/packages/f6/40/02355f0e134f783a8f9814c4680a1bd311d37671577a5964ea838573ff37/rpds_py-2026.6.3-pp311-pypy311_pp73-musllinux_1_2_i686.whl", hash = "sha256:ca6546b66be9dc4738b1b043d5ebd5488c66c578c5ff0fd0e8065313fe3afb76", size = 623138, upload-time = "2026-06-30T07:17:49.355Z" },
    { url = "https://files.pythonhosted.org/packages/10/85/48f0abdcef5cce4e034c7a5b0ceeceba0b01bf0d942824f4bb720afe2dec/rpds_py-2026.6.3-pp311-pypy311_pp73-musllinux_1_2_x86_64.whl", hash = "sha256:8e65860d238379ed982fd9ba690579b5e95af2f4840f99c772816dbe573cb826", size = 586486, upload-time = "2026-06-30T07:17:51.141Z" },
]

[[package]]
name = "six"
version = "1.17.0"
source = { registry = "https://pypi.org/simple" }
sdist = { url = "https://files.pythonhosted.org/packages/94/e7/b2c673351809dca68a0e064b6af791aa332cf192da575fd474ed7d6f16a2/six-1.17.0.tar.gz", hash = "sha256:ff70335d468e7eb6ec65b95b99d3a2836546063f63acc5171de367e834932a81", size = 34031, upload-time = "2024-12-04T17:35:28.174Z" }
wheels = [
    { url = "https://files.pythonhosted.org/packages/b7/ce/149a00dd41f10bc29e5921b496af8b574d8413afcd5e30dfa0ed46c2cc5e/six-1.17.0-py2.py3-none-any.whl", hash = "sha256:4721f391ed90541fddacab5acf947aa0d3dc7d27b2e1e8eda2be8970586c3274", size = 11050, upload-time = "2024-12-04T17:35:26.475Z" },
]

[[package]]
name = "stack-data"
version = "0.6.3"
source = { registry = "https://pypi.org/simple" }
dependencies = [
    { name = "asttokens" },
    { name = "executing" },
    { name = "pure-eval" },
]
sdist = { url = "https://files.pythonhosted.org/packages/28/e3/55dcc2cfbc3ca9c29519eb6884dd1415ecb53b0e934862d3559ddcb7e20b/stack_data-0.6.3.tar.gz", hash = "sha256:836a778de4fec4dcd1dcd89ed8abff8a221f58308462e1c4aa2a3cf30148f0b9", size = 44707, upload-time = "2023-09-30T13:58:05.479Z" }
wheels = [
    { url = "https://files.pythonhosted.org/packages/f1/7b/ce1eafaf1a76852e2ec9b22edecf1daa58175c090266e9f6c64afcd81d91/stack_data-0.6.3-py3-none-any.whl", hash = "sha256:d5558e0c25a4cb0853cddad3d77da9891a08cb85dd9f9f91b9f8cd66e511e695", size = 24521, upload-time = "2023-09-30T13:58:03.53Z" },
]

[[package]]
name = "tomli"
version = "2.4.1"
source = { registry = "https://pypi.org/simple" }
sdist = { url = "https://files.pythonhosted.org/packages/22/de/48c59722572767841493b26183a0d1cc411d54fd759c5607c4590b6563a6/tomli-2.4.1.tar.gz", hash = "sha256:7c7e1a961a0b2f2472c1ac5b69affa0ae1132c39adcb67aba98568702b9cc23f", size = 17543, upload-time = "2026-03-25T20:22:03.828Z" }
wheels = [
    { url = "https://files.pythonhosted.org/packages/f4/11/db3d5885d8528263d8adc260bb2d28ebf1270b96e98f0e0268d32b8d9900/tomli-2.4.1-cp311-cp311-macosx_10_9_x86_64.whl", hash = "sha256:f8f0fc26ec2cc2b965b7a3b87cd19c5c6b8c5e5f436b984e85f486d652285c30", size = 154704, upload-time = "2026-03-25T20:21:10.473Z" },
    { url = "https://files.pythonhosted.org/packages/6d/f7/675db52c7e46064a9aa928885a9b20f4124ecb9bc2e1ce74c9106648d202/tomli-2.4.1-cp311-cp311-macosx_11_0_arm64.whl", hash = "sha256:4ab97e64ccda8756376892c53a72bd1f964e519c77236368527f758fbc36a53a", size = 149454, upload-time = "2026-03-25T20:21:12.036Z" },
    { url = "https://files.pythonhosted.org/packages/61/71/81c50943cf953efa35bce7646caab3cf457a7d8c030b27cfb40d7235f9ee/tomli-2.4.1-cp311-cp311-manylinux2014_aarch64.manylinux_2_17_aarch64.manylinux_2_28_aarch64.whl", hash = "sha256:96481a5786729fd470164b47cdb3e0e58062a496f455ee41b4403be77cb5a076", size = 237561, upload-time = "2026-03-25T20:21:13.098Z" },
    { url = "https://files.pythonhosted.org/packages/48/c1/f41d9cb618acccca7df82aaf682f9b49013c9397212cb9f53219e3abac37/tomli-2.4.1-cp311-cp311-manylinux2014_x86_64.manylinux_2_17_x86_64.manylinux_2_28_x86_64.whl", hash = "sha256:5a881ab208c0baf688221f8cecc5401bd291d67e38a1ac884d6736cbcd8247e9", size = 243824, upload-time = "2026-03-25T20:21:14.569Z" },
    { url = "https://files.pythonhosted.org/packages/22/e4/5a816ecdd1f8ca51fb756ef684b90f2780afc52fc67f987e3c61d800a46d/tomli-2.4.1-cp311-cp311-musllinux_1_2_aarch64.whl", hash = "sha256:47149d5bd38761ac8be13a84864bf0b7b70bc051806bc3669ab1cbc56216b23c", size = 242227, upload-time = "2026-03-25T20:21:15.712Z" },
    { url = "https://files.pythonhosted.org/packages/6b/49/2b2a0ef529aa6eec245d25f0c703e020a73955ad7edf73e7f54ddc608aa5/tomli-2.4.1-cp311-cp311-musllinux_1_2_x86_64.whl", hash = "sha256:ec9bfaf3ad2df51ace80688143a6a4ebc09a248f6ff781a9945e51937008fcbc", size = 247859, upload-time = "2026-03-25T20:21:17.001Z" },
    { url = "https://files.pythonhosted.org/packages/83/bd/6c1a630eaca337e1e78c5903104f831bda934c426f9231429396ce3c3467/tomli-2.4.1-cp311-cp311-win32.whl", hash = "sha256:ff2983983d34813c1aeb0fa89091e76c3a22889ee83ab27c5eeb45100560c049", size = 97204, upload-time = "2026-03-25T20:21:18.079Z" },
    { url = "https://files.pythonhosted.org/packages/42/59/71461df1a885647e10b6bb7802d0b8e66480c61f3f43079e0dcd315b3954/tomli-2.4.1-cp311-cp311-win_amd64.whl", hash = "sha256:5ee18d9ebdb417e384b58fe414e8d6af9f4e7a0ae761519fb50f721de398dd4e", size = 108084, upload-time = "2026-03-25T20:21:18.978Z" },
    { url = "https://files.pythonhosted.org/packages/b8/83/dceca96142499c069475b790e7913b1044c1a4337e700751f48ed723f883/tomli-2.4.1-cp311-cp311-win_arm64.whl", hash = "sha256:c2541745709bad0264b7d4705ad453b76ccd191e64aa6f0fc66b69a293a45ece", size = 95285, upload-time = "2026-03-25T20:21:20.309Z" },
    { url = "https://files.pythonhosted.org/packages/c1/ba/42f134a3fe2b370f555f44b1d72feebb94debcab01676bf918d0cb70e9aa/tomli-2.4.1-cp312-cp312-macosx_10_13_x86_64.whl", hash = "sha256:c742f741d58a28940ce01d58f0ab2ea3ced8b12402f162f4d534dfe18ba1cd6a", size = 155924, upload-time = "2026-03-25T20:21:21.626Z" },
    { url = "https://files.pythonhosted.org/packages/dc/c7/62d7a17c26487ade21c5422b646110f2162f1fcc95980ef7f63e73c68f14/tomli-2.4.1-cp312-cp312-macosx_11_0_arm64.whl", hash = "sha256:7f86fd587c4ed9dd76f318225e7d9b29cfc5a9d43de44e5754db8d1128487085", size = 150018, upload-time = "2026-03-25T20:21:23.002Z" },
    { url = "https://files.pythonhosted.org/packages/5c/05/79d13d7c15f13bdef410bdd49a6485b1c37d28968314eabee452c22a7fda/tomli-2.4.1-cp312-cp312-manylinux2014_aarch64.manylinux_2_17_aarch64.manylinux_2_28_aarch64.whl", hash = "sha256:ff18e6a727ee0ab0388507b89d1bc6a22b138d1e2fa56d1ad494586d61d2eae9", size = 244948, upload-time = "2026-03-25T20:21:24.04Z" },
    { url = "https://files.pythonhosted.org/packages/10/90/d62ce007a1c80d0b2c93e02cab211224756240884751b94ca72df8a875ca/tomli-2.4.1-cp312-cp312-manylinux2014_x86_64.manylinux_2_17_x86_64.manylinux_2_28_x86_64.whl", hash = "sha256:136443dbd7e1dee43c68ac2694fde36b2849865fa258d39bf822c10e8068eac5", size = 253341, upload-time = "2026-03-25T20:21:25.177Z" },
    { url = "https://files.pythonhosted.org/packages/1a/7e/caf6496d60152ad4ed09282c1885cca4eea150bfd007da84aea07bcc0a3e/tomli-2.4.1-cp312-cp312-musllinux_1_2_aarch64.whl", hash = "sha256:5e262d41726bc187e69af7825504c933b6794dc3fbd5945e41a79bb14c31f585", size = 248159, upload-time = "2026-03-25T20:21:26.364Z" },
    { url = "https://files.pythonhosted.org/packages/99/e7/c6f69c3120de34bbd882c6fba7975f3d7a746e9218e56ab46a1bc4b42552/tomli-2.4.1-cp312-cp312-musllinux_1_2_x86_64.whl", hash = "sha256:5cb41aa38891e073ee49d55fbc7839cfdb2bc0e600add13874d048c94aadddd1", size = 253290, upload-time = "2026-03-25T20:21:27.46Z" },
    { url = "https://files.pythonhosted.org/packages/d6/2f/4a3c322f22c5c66c4b836ec58211641a4067364f5dcdd7b974b4c5da300c/tomli-2.4.1-cp312-cp312-win32.whl", hash = "sha256:da25dc3563bff5965356133435b757a795a17b17d01dbc0f42fb32447ddfd917", size = 98141, upload-time = "2026-03-25T20:21:28.492Z" },
    { url = "https://files.pythonhosted.org/packages/24/22/4daacd05391b92c55759d55eaee21e1dfaea86ce5c571f10083360adf534/tomli-2.4.1-cp312-cp312-win_amd64.whl", hash = "sha256:52c8ef851d9a240f11a88c003eacb03c31fc1c9c4ec64a99a0f922b93874fda9", size = 108847, upload-time = "2026-03-25T20:21:29.386Z" },
    { url = "https://files.pythonhosted.org/packages/68/fd/70e768887666ddd9e9f5d85129e84910f2db2796f9096aa02b721a53098d/tomli-2.4.1-cp312-cp312-win_arm64.whl", hash = "sha256:f758f1b9299d059cc3f6546ae2af89670cb1c4d48ea29c3cacc4fe7de3058257", size = 95088, upload-time = "2026-03-25T20:21:30.677Z" },
    { url = "https://files.pythonhosted.org/packages/07/06/b823a7e818c756d9a7123ba2cda7d07bc2dd32835648d1a7b7b7a05d848d/tomli-2.4.1-cp313-cp313-macosx_10_13_x86_64.whl", hash = "sha256:36d2bd2ad5fb9eaddba5226aa02c8ec3fa4f192631e347b3ed28186d43be6b54", size = 155866, upload-time = "2026-03-25T20:21:31.65Z" },
    { url = "https://files.pythonhosted.org/packages/14/6f/12645cf7f08e1a20c7eb8c297c6f11d31c1b50f316a7e7e1e1de6e2e7b7e/tomli-2.4.1-cp313-cp313-macosx_11_0_arm64.whl", hash = "sha256:eb0dc4e38e6a1fd579e5d50369aa2e10acfc9cace504579b2faabb478e76941a", size = 149887, upload-time = "2026-03-25T20:21:33.028Z" },
    { url = "https://files.pythonhosted.org/packages/5c/e0/90637574e5e7212c09099c67ad349b04ec4d6020324539297b634a0192b0/tomli-2.4.1-cp313-cp313-manylinux2014_aarch64.manylinux_2_17_aarch64.manylinux_2_28_aarch64.whl", hash = "sha256:c7f2c7f2b9ca6bdeef8f0fa897f8e05085923eb091721675170254cbc5b02897", size = 243704, upload-time = "2026-03-25T20:21:34.51Z" },
    { url = "https://files.pythonhosted.org/packages/10/8f/d3ddb16c5a4befdf31a23307f72828686ab2096f068eaf56631e136c1fdd/tomli-2.4.1-cp313-cp313-manylinux2014_x86_64.manylinux_2_17_x86_64.manylinux_2_28_x86_64.whl", hash = "sha256:f3c6818a1a86dd6dca7ddcaaf76947d5ba31aecc28cb1b67009a5877c9a64f3f", size = 251628, upload-time = "2026-03-25T20:21:36.012Z" },
    { url = "https://files.pythonhosted.org/packages/e3/f1/dbeeb9116715abee2485bf0a12d07a8f31af94d71608c171c45f64c0469d/tomli-2.4.1-cp313-cp313-musllinux_1_2_aarch64.whl", hash = "sha256:d312ef37c91508b0ab2cee7da26ec0b3ed2f03ce12bd87a588d771ae15dcf82d", size = 247180, upload-time = "2026-03-25T20:21:37.136Z" },
    { url = "https://files.pythonhosted.org/packages/d3/74/16336ffd19ed4da28a70959f92f506233bd7cfc2332b20bdb01591e8b1d1/tomli-2.4.1-cp313-cp313-musllinux_1_2_x86_64.whl", hash = "sha256:51529d40e3ca50046d7606fa99ce3956a617f9b36380da3b7f0dd3dd28e68cb5", size = 251674, upload-time = "2026-03-25T20:21:38.298Z" },
    { url = "https://files.pythonhosted.org/packages/16/f9/229fa3434c590ddf6c0aa9af64d3af4b752540686cace29e6281e3458469/tomli-2.4.1-cp313-cp313-win32.whl", hash = "sha256:2190f2e9dd7508d2a90ded5ed369255980a1bcdd58e52f7fe24b8162bf9fedbd", size = 97976, upload-time = "2026-03-25T20:21:39.316Z" },
    { url = "https://files.pythonhosted.org/packages/6a/1e/71dfd96bcc1c775420cb8befe7a9d35f2e5b1309798f009dca17b7708c1e/tomli-2.4.1-cp313-cp313-win_amd64.whl", hash = "sha256:8d65a2fbf9d2f8352685bc1364177ee3923d6baf5e7f43ea4959d7d8bc326a36", size = 108755, upload-time = "2026-03-25T20:21:40.248Z" },
    { url = "https://files.pythonhosted.org/packages/83/7a/d34f422a021d62420b78f5c538e5b102f62bea616d1d75a13f0a88acb04a/tomli-2.4.1-cp313-cp313-win_arm64.whl", hash = "sha256:4b605484e43cdc43f0954ddae319fb75f04cc10dd80d830540060ee7cd0243cd", size = 95265, upload-time = "2026-03-25T20:21:41.219Z" },
    { url = "https://files.pythonhosted.org/packages/3c/fb/9a5c8d27dbab540869f7c1f8eb0abb3244189ce780ba9cd73f3770662072/tomli-2.4.1-cp314-cp314-macosx_10_15_x86_64.whl", hash = "sha256:fd0409a3653af6c147209d267a0e4243f0ae46b011aa978b1080359fddc9b6cf", size = 155726, upload-time = "2026-03-25T20:21:42.23Z" },
    { url = "https://files.pythonhosted.org/packages/62/05/d2f816630cc771ad836af54f5001f47a6f611d2d39535364f148b6a92d6b/tomli-2.4.1-cp314-cp314-macosx_11_0_arm64.whl", hash = "sha256:a120733b01c45e9a0c34aeef92bf0cf1d56cfe81ed9d47d562f9ed591a9828ac", size = 149859, upload-time = "2026-03-25T20:21:43.386Z" },
    { url = "https://files.pythonhosted.org/packages/ce/48/66341bdb858ad9bd0ceab5a86f90eddab127cf8b046418009f2125630ecb/tomli-2.4.1-cp314-cp314-manylinux2014_aarch64.manylinux_2_17_aarch64.manylinux_2_28_aarch64.whl", hash = "sha256:559db847dc486944896521f68d8190be1c9e719fced785720d2216fe7022b662", size = 244713, upload-time = "2026-03-25T20:21:44.474Z" },
    { url = "https://files.pythonhosted.org/packages/df/6d/c5fad00d82b3c7a3ab6189bd4b10e60466f22cfe8a08a9394185c8a8111c/tomli-2.4.1-cp314-cp314-manylinux2014_x86_64.manylinux_2_17_x86_64.manylinux_2_28_x86_64.whl", hash = "sha256:01f520d4f53ef97964a240a035ec2a869fe1a37dde002b57ebc4417a27ccd853", size = 252084, upload-time = "2026-03-25T20:21:45.62Z" },
    { url = "https://files.pythonhosted.org/packages/00/71/3a69e86f3eafe8c7a59d008d245888051005bd657760e96d5fbfb0b740c2/tomli-2.4.1-cp314-cp314-musllinux_1_2_aarch64.whl", hash = "sha256:7f94b27a62cfad8496c8d2513e1a222dd446f095fca8987fceef261225538a15", size = 247973, upload-time = "2026-03-25T20:21:46.937Z" },
    { url = "https://files.pythonhosted.org/packages/67/50/361e986652847fec4bd5e4a0208752fbe64689c603c7ae5ea7cb16b1c0ca/tomli-2.4.1-cp314-cp314-musllinux_1_2_x86_64.whl", hash = "sha256:ede3e6487c5ef5d28634ba3f31f989030ad6af71edfb0055cbbd14189ff240ba", size = 256223, upload-time = "2026-03-25T20:21:48.467Z" },
    { url = "https://files.pythonhosted.org/packages/8c/9a/b4173689a9203472e5467217e0154b00e260621caa227b6fa01feab16998/tomli-2.4.1-cp314-cp314-win32.whl", hash = "sha256:3d48a93ee1c9b79c04bb38772ee1b64dcf18ff43085896ea460ca8dec96f35f6", size = 98973, upload-time = "2026-03-25T20:21:49.526Z" },
    { url = "https://files.pythonhosted.org/packages/14/58/640ac93bf230cd27d002462c9af0d837779f8773bc03dee06b5835208214/tomli-2.4.1-cp314-cp314-win_amd64.whl", hash = "sha256:88dceee75c2c63af144e456745e10101eb67361050196b0b6af5d717254dddf7", size = 109082, upload-time = "2026-03-25T20:21:50.506Z" },
    { url = "https://files.pythonhosted.org/packages/d5/2f/702d5e05b227401c1068f0d386d79a589bb12bf64c3d2c72ce0631e3bc49/tomli-2.4.1-cp314-cp314-win_arm64.whl", hash = "sha256:b8c198f8c1805dc42708689ed6864951fd2494f924149d3e4bce7710f8eb5232", size = 96490, upload-time = "2026-03-25T20:21:51.474Z" },
    { url = "https://files.pythonhosted.org/packages/45/4b/b877b05c8ba62927d9865dd980e34a755de541eb65fffba52b4cc495d4d2/tomli-2.4.1-cp314-cp314t-macosx_10_15_x86_64.whl", hash = "sha256:d4d8fe59808a54658fcc0160ecfb1b30f9089906c50b23bcb4c69eddc19ec2b4", size = 164263, upload-time = "2026-03-25T20:21:52.543Z" },
    { url = "https://files.pythonhosted.org/packages/24/79/6ab420d37a270b89f7195dec5448f79400d9e9c1826df982f3f8e97b24fd/tomli-2.4.1-cp314-cp314t-macosx_11_0_arm64.whl", hash = "sha256:7008df2e7655c495dd12d2a4ad038ff878d4ca4b81fccaf82b714e07eae4402c", size = 160736, upload-time = "2026-03-25T20:21:53.674Z" },
    { url = "https://files.pythonhosted.org/packages/02/e0/3630057d8eb170310785723ed5adcdfb7d50cb7e6455f85ba8a3deed642b/tomli-2.4.1-cp314-cp314t-manylinux2014_aarch64.manylinux_2_17_aarch64.manylinux_2_28_aarch64.whl", hash = "sha256:1d8591993e228b0c930c4bb0db464bdad97b3289fb981255d6c9a41aedc84b2d", size = 270717, upload-time = "2026-03-25T20:21:55.129Z" },
    { url = "https://files.pythonhosted.org/packages/7a/b4/1613716072e544d1a7891f548d8f9ec6ce2faf42ca65acae01d76ea06bb0/tomli-2.4.1-cp314-cp314t-manylinux2014_x86_64.manylinux_2_17_x86_64.manylinux_2_28_x86_64.whl", hash = "sha256:734e20b57ba95624ecf1841e72b53f6e186355e216e5412de414e3c51e5e3c41", size = 278461, upload-time = "2026-03-25T20:21:56.228Z" },
    { url = "https://files.pythonhosted.org/packages/05/38/30f541baf6a3f6df77b3df16b01ba319221389e2da59427e221ef417ac0c/tomli-2.4.1-cp314-cp314t-musllinux_1_2_aarch64.whl", hash = "sha256:8a650c2dbafa08d42e51ba0b62740dae4ecb9338eefa093aa5c78ceb546fcd5c", size = 274855, upload-time = "2026-03-25T20:21:57.653Z" },
    { url = "https://files.pythonhosted.org/packages/77/a3/ec9dd4fd2c38e98de34223b995a3b34813e6bdadf86c75314c928350ed14/tomli-2.4.1-cp314-cp314t-musllinux_1_2_x86_64.whl", hash = "sha256:504aa796fe0569bb43171066009ead363de03675276d2d121ac1a4572397870f", size = 283144, upload-time = "2026-03-25T20:21:59.089Z" },
    { url = "https://files.pythonhosted.org/packages/ef/be/605a6261cac79fba2ec0c9827e986e00323a1945700969b8ee0b30d85453/tomli-2.4.1-cp314-cp314t-win32.whl", hash = "sha256:b1d22e6e9387bf4739fbe23bfa80e93f6b0373a7f1b96c6227c32bef95a4d7a8", size = 108683, upload-time = "2026-03-25T20:22:00.214Z" },
    { url = "https://files.pythonhosted.org/packages/12/64/da524626d3b9cc40c168a13da8335fe1c51be12c0a63685cc6db7308daae/tomli-2.4.1-cp314-cp314t-win_amd64.whl", hash = "sha256:2c1c351919aca02858f740c6d33adea0c5deea37f9ecca1cc1ef9e884a619d26", size = 121196, upload-time = "2026-03-25T20:22:01.169Z" },
    { url = "https://files.pythonhosted.org/packages/5a/cd/e80b62269fc78fc36c9af5a6b89c835baa8af28ff5ad28c7028d60860320/tomli-2.4.1-cp314-cp314t-win_arm64.whl", hash = "sha256:eab21f45c7f66c13f2a9e0e1535309cee140182a9cdae1e041d02e47291e8396", size = 100393, upload-time = "2026-03-25T20:22:02.137Z" },
    { url = "https://files.pythonhosted.org/packages/7b/61/cceae43728b7de99d9b847560c262873a1f6c98202171fd5ed62640b494b/tomli-2.4.1-py3-none-any.whl", hash = "sha256:0d85819802132122da43cb86656f8d1f8c6587d54ae7dcaf30e90533028b49fe", size = 14583, upload-time = "2026-03-25T20:22:03.012Z" },
]

[[package]]
name = "tornado"
version = "6.6.1"
source = { registry = "https://pypi.org/simple" }
sdist = { url = "https://files.pythonhosted.org/packages/64/2b/8ff2b41620cbba0eeb0862fed21dcaa5a2ad36c6dd9bb465f9ff7a147be2/tornado-6.6.1.tar.gz", hash = "sha256:28e6311402af59c8b02e3fa0f5e7d8eb465b25081381803b127d97e6a4395d5a", size = 623388, upload-time = "2026-11-09T21:09:22.71Z" }
wheels = [
    { url = "https://files.pythonhosted.org/packages/77/d3/ef3a4d38d1a72c52ad07483ed760dbb93027d28f19c3a2d98148abdd63e1/tornado-6.6.1-cp311-abi3-macosx_10_9_universal2.whl", hash = "sha256:a8d3e6acde5a80d13b13b5e4c7c226ca682f31d0a62b6c33cea038714bc2de1b", size = 533249, upload-time = "2026-11-09T21:08:22.475Z" },
    { url = "https://files.pythonhosted.org/packages/38/4d/c65ea949a3cdc185f1afac8c337074d4f2d029b48293d2db4d2c3dea4849/tornado-6.6.1-cp311-abi3-manylinux1_x86_64.manylinux_2_28_x86_64.manylinux_2_5_x86_64.whl", hash = "sha256:1b6ff57cc69b339f8feb9e7b567b0e0eacb16bfaf234159496623ef7a67ba640", size = 534470, upload-time = "2026-11-09T21:08:24.27Z" },
    { url = "https://files.pythonhosted.org/packages/03/ff/20911f85dd399b56761496e8138810e8608ea25f0912377f4205d52af853/tornado-6.6.1-cp311-abi3-manylinux2014_aarch64.manylinux_2_17_aarch64.manylinux_2_28_aarch64.whl", hash = "sha256:da6ce2da215810d56539fa6cac77d9e27f4d8139c6868c53436b2fe933f43c79", size = 535446, upload-time = "2026-11-09T21:08:25.625Z" },
    { url = "https://files.pythonhosted.org/packages/be/70/a4a159dd4f1fef39ff8eadae655b133a85722b39087a89e21ce463af9832/tornado-6.6.1-cp311-abi3-manylinux2014_ppc64le.manylinux_2_17_ppc64le.manylinux_2_28_ppc64le.whl", hash = "sha256:8cd28b2cacbe63d53e28a38546a3492b488417eeb3f7ecf10954476fc2508882", size = 535664, upload-time = "2026-11-09T21:08:27.191Z" },
    { url = "https://files.pythonhosted.org/packages/ed/d5/db70d5d23d3b4eaea0b26b710f28d2ca387bb44e68ccfede60ba3bbc2096/tornado-6.6.1-cp311-abi3-manylinux2014_s390x.manylinux_2_17_s390x.manylinux_2_28_s390x.whl", hash = "sha256:25b2619274bca77d0eb7b4d96dcf2d1142bb9bf172ad6a7491a1e1f82e6e48fa", size = 534660, upload-time = "2026-11-09T21:08:28.78Z" },
    { url = "https://files.pythonhosted.org/packages/f7/f6/0528ee039266902e707edd9996ee3ce7364dc1baf08bed585d8e6fb3ccd0/tornado-6.6.1-cp311-abi3-manylinux_2_31_riscv64.manylinux_2_39_riscv64.whl", hash = "sha256:77dd6e0c659fdc45824e0746988ac5c060c2a9fee9b8cbbcdb999b3f29d3cd10", size = 532834, upload-time = "2026-11-09T21:08:30.432Z" },
    { url = "https://files.pythonhosted.org/packages/a6/bb/b733df2d487a78283080663bd6d96955121b58b6d445d9cb832607da9786/tornado-6.6.1-cp311-abi3-musllinux_1_2_aarch64.whl", hash = "sha256:b62fded687e55acaf9e36c1230b006066a35b3f6df093ba1fd3b2ff592070e1d", size = 535289, upload-time = "2026-11-09T21:08:31.692Z" },
    { url = "https://files.pythonhosted.org/packages/a7/7c/c81cb83f2bbb5740fcba1eb83d794b6d6fab2063b16a475cc9039266091e/tornado-6.6.1-cp311-abi3-musllinux_1_2_ppc64le.whl", hash = "sha256:ecef88054d8a77878f61061ff67dfc5e1c17d1f7334890ab508b310e8e68ee46", size = 535382, upload-time = "2026-11-09T21:08:33.282Z" },
    { url = "https://files.pythonhosted.org/packages/8a/ae/c499da4cc8be1c1f31a5d8df2328f2aae091de2db13302ad5c20ed704ec4/tornado-6.6.1-cp311-abi3-musllinux_1_2_riscv64.whl", hash = "sha256:ca95e762df1ca761f330e3f2a034c15ac144569844b52527a5a9eca9f524c0f1", size = 534534, upload-time = "2026-11-09T21:08:34.57Z" },
    { url = "https://files.pythonhosted.org/packages/61/7c/6b163c9e58ca9df0c941bda9ba2dcabbd87ecb81c5fa546f54eeac689232/tornado-6.6.1-cp311-abi3-musllinux_1_2_s390x.whl", hash = "sha256:8cae3d8f2585be01670da9fd5010c61724c51b61ecd4c06820e95874739daf7c", size = 534728, upload-time = "2026-11-09T21:08:35.828Z" },
    { url = "https://files.pythonhosted.org/packages/18/11/b5107ac6a278387635d73d283e7ab5a5c76fb8ccf402efa57006ea25852f/tornado-6.6.1-cp311-abi3-musllinux_1_2_x86_64.whl", hash = "sha256:6596f3e939962f13099ce8d1a96b83226e908ca369b193370a6efa84585a1601", size = 534676, upload-time = "2026-11-09T21:08:37.209Z" },
    { url = "https://files.pythonhosted.org/packages/65/df/0574c4479c565d9233def796afc9179fa840f41f8c240f740609f746da67/tornado-6.6.1-cp311-abi3-win32.whl", hash = "sha256:0f0f596a0dab6826aa21d103c7bc242e3fb7cfc99c5c3d44a35ba8c83abbdca4", size = 535565, upload-time = "2026-11-09T21:08:38.518Z" },
    { url = "https://files.pythonhosted.org/packages/36/57/35439a779582e3b19c98e799b6a41519fb3bdaa3a21b7a94ce4dd7b3b732/tornado-6.6.1-cp311-abi3-win_amd64.whl", hash = "sha256:5cb82ca38596e1350fceaf994f287847f82f7b8436380d36ba0937a03107d0ee", size = 535806, upload-time = "2026-11-09T21:08:39.892Z" },
    { url = "https://files.pythonhosted.org/packages/89/b8/2cb42845af01ea7e70ac23e6f6fe2f26b9b158bce186c6991c057c9abe1d/tornado-6.6.1-cp311-abi3-win_arm64.whl", hash = "sha256:58d2f47e7b54fded3407dbbbe4e59d29ca627f85bf6c0f21f0b151c6c7fc9c53", size = 535825, upload-time = "2026-11-09T21:08:41.339Z" },
    { url = "https://files.pythonhosted.org/packages/10/de/cfeae9e75c144ca22018ee3b858e343c1658d6edd2184f35d810ec1ef789/tornado-6.6.1-cp314-cp314t-macosx_10_15_universal2.whl", hash = "sha256:ed0bc5a1a9f6346e7bdadc106fa2d4c6e79d71d8b2df4366260ab3baf36a8399", size = 533356, upload-time = "2026-11-09T21:08:42.603Z" },
    { url = "https://files.pythonhosted.org/packages/3d/d8/7812a729c797fb8c15748c9a69faeaaa13630075cf9b76ba9f7fbcfb7f42/tornado-6.6.1-cp314-cp314t-manylinux1_x86_64.manylinux_2_28_x86_64.manylinux_2_5_x86_64.whl", hash = "sha256:54c80f9bed0bf1533ecf5a90dc59651645622d62b0bcffa2692d108a1f794917", size = 537511, upload-time = "2026-11-09T21:08:43.84Z" },
    { url = "https://files.pythonhosted.org/packages/70/47/ebef304487feea6d8efb6a7d2642964ecb1f5cc785f687628e1d7cac4326/tornado-6.6.1-cp314-cp314t-manylinux2014_aarch64.manylinux_2_17_aarch64.manylinux_2_28_aarch64.whl", hash = "sha256:eb67ba2cbf598e842f14684eab029a5a4ba7ab587e8c4e40940a77ed0596b31e", size = 538566, upload-time = "2026-11-09T21:08:45.203Z" },
    { url = "https://files.pythonhosted.org/packages/a3/6a/87532e6745c415eb2daa9bc1c9c89c69ce9e8255b1c0bde9938f3299440b/tornado-6.6.1-cp314-cp314t-manylinux2014_ppc64le.manylinux_2_17_ppc64le.manylinux_2_28_ppc64le.whl", hash = "sha256:d83bac141bd9360d8e995ec512097be19ead2e9213c3e7088510a036f3192b8d", size = 538793, upload-time = "2026-11-09T21:08:46.478Z" },
    { url = "https://files.pythonhosted.org/packages/e4/c7/26af60f71f7c32f19257bad58711500628f579edf1a2c3d8328ad15aae04/tornado-6.6.1-cp314-cp314t-manylinux2014_s390x.manylinux_2_17_s390x.manylinux_2_28_s390x.whl", hash = "sha256:60aad449dbcebaa8d69bff50c6ba39858fab8d256e779a99bb30ebf6724b9b48", size = 537691, upload-time = "2026-11-09T21:08:47.975Z" },
    { url = "https://files.pythonhosted.org/packages/ba/9d/af233b8bf4311d3466099ab267eb595ec6f1655607d290dc7f706b6dbd6f/tornado-6.6.1-cp314-cp314t-manylinux_2_31_riscv64.manylinux_2_39_riscv64.whl", hash = "sha256:b9ce0d6548bd73b1329075b247d3fdc61538922f558ee42059e08f5df53fc197", size = 535877, upload-time = "2026-11-09T21:08:49.76Z" },
    { url = "https://files.pythonhosted.org/packages/95/66/78e7583ce69f66e5177c65988a98373be2ab25c1d22405d274e037acbc58/tornado-6.6.1-cp314-cp314t-musllinux_1_2_aarch64.whl", hash = "sha256:ce5a18654f5d56d11400ab5d87103660e14deceab41818a06a42acc8dbbe427d", size = 538295, upload-time = "2026-11-09T21:08:51.221Z" },
    { url = "https://files.pythonhosted.org/packages/a3/3a/ad336d4994547cf268a3bd6d10f6ef691e1e888fc776940c0bfe02e8d85c/tornado-6.6.1-cp314-cp314t-musllinux_1_2_ppc64le.whl", hash = "sha256:3298fce72c35f836eab4c4db8b960104ff1ea718033a6b5e236f04efe3a1b6e1", size = 538349, upload-time = "2026-11-09T21:08:52.761Z" },
    { url = "https://files.pythonhosted.org/packages/cf/cf/563d24516afd266f6b3c3f1c7ac15ad39b8668966d2bccce917c169ab0c0/tornado-6.6.1-cp314-cp314t-musllinux_1_2_riscv64.whl", hash = "sha256:0223e827cedf4e35ebb035e57a0d9974563cd043e3a53f8bb72a859b6f53777e", size = 537469, upload-time = "2026-11-09T21:08:54.279Z" },
    { url = "https://files.pythonhosted.org/packages/c8/ea/1705ff4014c8bad5d7045022647156cfebd6c7014886da47e13512d27c08/tornado-6.6.1-cp314-cp314t-musllinux_1_2_s390x.whl", hash = "sha256:533185c89be3ffb01656c9425da4ff42587a3af784b37d39fe762e8fce3b2dbe", size = 537624, upload-time = "2026-11-09T21:08:55.648Z" },
    { url = "https://files.pythonhosted.org/packages/50/5d/421168e62c8b80e3ef88f80d642e9a7e5b1d0c6e8cd136d99064f663951c/tornado-6.6.1-cp314-cp314t-musllinux_1_2_x86_64.whl", hash = "sha256:fbaa022a49a27b65668592cf43b898ff3978cbe4e6926fdfe24dbef59053bd26", size = 537632, upload-time = "2026-11-09T21:08:57.797Z" },
    { url = "https://files.pythonhosted.org/packages/6a/b4/13b2f98a3141c152915fa3e69531a04bdc1cd7dd203f442136f3792a486f/tornado-6.6.1-cp314-cp314t-win32.whl", hash = "sha256:4bc6c60faf86162df25ba2ff5611d27b6ef8226de9d61c07a0fab53c169630a5", size = 535424, upload-time = "2026-11-09T21:08:59.145Z" },
    { url = "https://files.pythonhosted.org/packages/84/83/6d54c37b3e437ab0ff2bddd71249c6ea2a17051104dd2995cb4e181e95a7/tornado-6.6.1-cp314-cp314t-win_amd64.whl", hash = "sha256:71c16b382b22d3234913a3f74a1ea84bede197d11eb03871df17bb123088dfa5", size = 535715, upload-time = "2026-11-09T21:09:00.456Z" },
    { url = "https://files.pythonhosted.org/packages/d4/38/75419d8cd577b7c4f335f4c5e75f127af286545ad49047a73afffdf877fe/tornado-6.6.1-cp314-cp314t-win_arm64.whl", hash = "sha256:510c7261ed986ecd6f74edc1a13412759e7abc2e8be3a6c85e15f6c53e1f3c84", size = 535718, upload-time = "2026-11-09T21:09:01.783Z" },
    { url = "https://files.pythonhosted.org/packages/91/8b/96e460653f3e2ad83d70328414394132d73d5655047c692ce7b69ae2f6c0/tornado-6.6.1-cp315-cp315t-macosx_10_15_universal2.whl", hash = "sha256:01dc73e3697eb94d78c42e03931ab621da97d12fdfb6339e64ff5a934b220fcf", size = 533376, upload-time = "2026-11-09T21:09:03.097Z" },
    { url = "https://files.pythonhosted.org/packages/1a/1e/644bace0700e533235f01ffa68a7b5e3d6cc9eb7380e3929039d04b648b9/tornado-6.6.1-cp315-cp315t-manylinux1_x86_64.manylinux_2_28_x86_64.manylinux_2_5_x86_64.whl", hash = "sha256:95bd4751357bef52aa655e236b9667ff054885de4b118e4ce9ba5c06e12ef5d0", size = 537696, upload-time = "2026-11-09T21:09:04.519Z" },
    { url = "https://files.pythonhosted.org/packages/e6/0a/afccc23d1ed71bcb1ce4a5b6e0f61f82c7a0b275f3b377ee7aee6680a565/tornado-6.6.1-cp315-cp315t-manylinux2014_aarch64.manylinux_2_17_aarch64.manylinux_2_28_aarch64.whl", hash = "sha256:29bce3190c2973fcd2171c95eeab8bf06d2f7a7eb107455ce3e4662c704aecdb", size = 538796, upload-time = "2026-11-09T21:09:05.956Z" },
    { url = "https://files.pythonhosted.org/packages/e5/24/69692f8ba851ed2738c2623eab592360d646f0a2e16b6deea16516aa8595/tornado-6.6.1-cp315-cp315t-manylinux2014_ppc64le.manylinux_2_17_ppc64le.manylinux_2_28_ppc64le.whl", hash = "sha256:b777fbe0bdb2c4dc764aadf5f70e9b23b2e536c339d61c799d3ea1b575a7c285", size = 538951, upload-time = "2026-11-09T21:09:07.298Z" },
    { url = "https://files.pythonhosted.org/packages/00/82/234306b41b33600a470da7e595b8064b85e2f509f64f5c1d39387c0abbb8/tornado-6.6.1-cp315-cp315t-manylinux2014_s390x.manylinux_2_17_s390x.manylinux_2_28_s390x.whl", hash = "sha256:15443805d6b7aa11610cc6c5be7e71b4a93369aeb2ca5a13c2def53a3af5ba45", size = 537861, upload-time = "2026-11-09T21:09:08.857Z" },
    { url = "https://files.pythonhosted.org/packages/5b/87/6d13a60c320c0379cbfa4c2520b4ba076780c33e6a01ba3073fff74b71db/tornado-6.6.1-cp315-cp315t-manylinux_2_31_riscv64.manylinux_2_39_riscv64.whl", hash = "sha256:b77ab23d1520c807d11e703e79b020d3bc3676a0f5ebc8531f46d3fac8aecb2f", size = 536178, upload-time = "2026-11-09T21:09:10.424Z" },
    { url = "https://files.pythonhosted.org/packages/96/c7/e27f2a21e05d7c5aa9886db7368436e6436880b85349072988b4f62422e3/tornado-6.6.1-cp315-cp315t-musllinux_1_2_aarch64.whl", hash = "sha256:872249311539281c1e8a5d8d6f27f478bf705a9bd931bf374b6b31b05177dfda", size = 538491, upload-time = "2026-11-09T21:09:11.968Z" },
    { url = "https://files.pythonhosted.org/packages/f3/c7/1f981336039c51d81ee6f895e3412178edc409bd709e38767365c55c0daa/tornado-6.6.1-cp315-cp315t-musllinux_1_2_ppc64le.whl", hash = "sha256:08b808e8d3312c268f9fe1ffebfcfaaf342e7fe4ac40d219a7e1b58bac547d6f", size = 538491, upload-time = "2026-11-09T21:09:13.226Z" },
    { url = "https://files.pythonhosted.org/packages/5d/4f/7dafc65726778ac148b68c91920605892e84bf0ffcc02890aaf1a7d0ba8d/tornado-6.6.1-cp315-cp315t-musllinux_1_2_riscv64.whl", hash = "sha256:8d475f4053c693b5c1483eb4845824129b0b51c65712e736b3c2ea1c8f6080cd", size = 537775, upload-time = "2026-11-09T21:09:14.697Z" },
    { url = "https://files.pythonhosted.org/packages/a1/25/85c852307f9e49896b6dc5119f6a0131f5f6d97c478a687654c2c0c3f0f4/tornado-6.6.1-cp315-cp315t-musllinux_1_2_s390x.whl", hash = "sha256:e923e75c9d641cdb8bbac60070a2dccdb684fc555af2bff48b0eaded0f88c2dc", size = 537798, upload-time = "2026-11-09T21:09:15.946Z" },
    { url = "https://files.pythonhosted.org/packages/60/43/a37ec29b0f98c3c639da495e1d547d6c44c69a6727b9864cf149bf346433/tornado-6.6.1-cp315-cp315t-musllinux_1_2_x86_64.whl", hash = "sha256:a72f70b1aa630fa2106d39a025e2be75c272b7ec8233da94e2f407ea754cc32d", size = 537809, upload-time = "2026-11-09T21:09:17.265Z" },
    { url = "https://files.pythonhosted.org/packages/3b/d4/13973391071552e03acb308d93f6deb4fb535a769a6bbdafdb4cafcb2f91/tornado-6.6.1-cp315-cp315t-win32.whl", hash = "sha256:2fbfd2510b6163b189773155a8246c025cb260ccc7cd12ad18c36c54f5617bb9", size = 535422, upload-time = "2026-11-09T21:09:18.525Z" },
    { url = "https://files.pythonhosted.org/packages/19/94/c952b625904b63fdac5b747f2eeaca64ab5d36cdb8faff57effa57162d87/tornado-6.6.1-cp315-cp315t-win_amd64.whl", hash = "sha256:3c35091add5863feb9cf651851bb1b23592f1f9551b5dfed72837c83ea4e5b85", size = 535713, upload-time = "2026-11-09T21:09:20.061Z" },
    { url = "https://files.pythonhosted.org/packages/f8/62/8d0c0c42f3346f3f2455738d3bc689bbd8efba38abf7b90ab2b8294eae83/tornado-6.6.1-cp315-cp315t-win_arm64.whl", hash = "sha256:065bc741478b168df9baf754956a3010c04d1330bb45a84833d807c29e11b257", size = 535719, upload-time = "2026-11-09T21:09:21.317Z" },
]

[[package]]
name = "traitlets"
version = "5.16.1"
source = { registry = "https://pypi.org/simple" }
sdist = { url = "https://files.pythonhosted.org/packages/2c/2e/a7fbfe268c8a3b32546930c0297c101d65a4a14c304ad5790a9f478f0e4e/traitlets-5.16.1.tar.gz", hash = "sha256:ed900c2b631aa3a112811139fa97b8d2c3bad5e989656bba4b7e52c7852c18c1", size = 166137, upload-time = "2026-08-03T08:32:36.848Z" }
wheels = [
    { url = "https://files.pythonhosted.org/packages/ad/66/0d785f0bc5e4315a96c989bb476d0fc07ea4f85132550c7b156ca2035d52/traitlets-5.16.1-py3-none-any.whl", hash = "sha256:f775618166caa0396c8e337099240f2bd3e5e917d203b2e6fbe21a58d3cb1f6b", size = 86211, upload-time = "2026-08-03T08:32:34.48Z" },
]

[[package]]
name = "typing-extensions"
version = "4.16.0"
source = { registry = "https://pypi.org/simple" }
sdist = { url = "https://files.pythonhosted.org/packages/f6/cc/6253133b5bb138fc3306cebfbda2c520f545d36b5be2c7255cc528bb45d6/typing_extensions-4.16.0.tar.gz", hash = "sha256:dc983d19a509c94dba722ee6abd33940f7c05a89e243c47e907eb4db6f1a43e5", size = 113555, upload-time = "2026-07-02T08:40:05.92Z" }
wheels = [
    { url = "https://files.pythonhosted.org/packages/49/d3/b8441a820a491ddfc024b0b0cf0393375b75ea13866d9c66727e54c2fc80/typing_extensions-4.16.0-py3-none-any.whl", hash = "sha256:481caa481374e813c1b176ada14e97f1f67a4539ce9cfeb3f350d78d6370c2e8", size = 45571, upload-time = "2026-07-02T08:40:04.659Z" },
]

[[package]]
name = "tzdata"
version = "2026.4"
source = { registry = "https://pypi.org/simple" }
sdist = { url = "https://files.pythonhosted.org/packages/e4/31/3d74fa778a63b98b7374323befcc0be5ab3bd94afd4096a0124e7379152c/tzdata-2026.4.tar.gz", hash = "sha256:f1b8bd365d8d210c55353f4d7f8d6d8561c0ba50d704b700d195a9424bba0d79", size = 199350, upload-time = "2026-09-12T12:56:03.251Z" }
wheels = [
    { url = "https://files.pythonhosted.org/packages/f9/bc/8737e8d54cf51106118039b83f485a4783112fab49ea9d044b234978a46e/tzdata-2026.4-py2.py3-none-any.whl", hash = "sha256:c2169a8b0a7a5e9674da5a135ccdfb2b3e671b333ed9fed17b41f73c34476e81", size = 347494, upload-time = "2026-09-12T12:56:01.67Z" },
]

[[package]]
name = "wcwidth"
version = "0.8.3"
source = { registry = "https://pypi.org/simple" }
sdist = { url = "https://files.pythonhosted.org/packages/36/57/ed58088fafdf4c55a0ad6bde846502567645424d7ebf325230b9237f4085/wcwidth-0.8.3.tar.gz", hash = "sha256:d128512515fbf4612e0ff21fd6380399210318b7b54a9af59dff8454cf9730eb", size = 1458450, upload-time = "2026-08-28T18:10:06.875Z" }
wheels = [
    { url = "https://files.pythonhosted.org/packages/c4/0e/57f6bb3024a597b2e8ec4aee710ffe62ddc95af2e2bb1ee7a7abdc22c68c/wcwidth-0.8.3-py3-none-any.whl", hash = "sha256:d5b73dba6158a595ec9370350e7f2637bcac8d6c5e4fde34f30fcffb6103a5e4", size = 331669, upload-time = "2026-08-28T18:10:04.909Z" },
]

[[package]]
name = "widgetsnbextension"
version = "4.0.16"
source = { registry = "https://pypi.org/simple" }
sdist = { url = "https://files.pythonhosted.org/packages/bf/60/bc7a980fc78837d6ef8f5940cca4cadc433364503a4c4d42e2a7a0de3231/widgetsnbextension-4.0.16.tar.gz", hash = "sha256:adeea0ae78f0856ee4945f413299801b82a0a01416303301f39a704282a37b73", size = 1111094, upload-time = "2026-08-18T08:52:55.859Z" }
wheels = [
    { url = "https://files.pythonhosted.org/packages/34/95/40e17e20046b7bc820d29d09ae84ec157ec8dd6e6f6cd722626292c31b2e/widgetsnbextension-4.0.16-py3-none-any.whl", hash = "sha256:a31a8774885b96fe825462f5d6496166f0c7cae111195b6465c801d230eb5a4e", size = 2225148, upload-time = "2026-08-18T08:52:53.736Z" },
]

```

## `atlas/archive/100_lggr/010_lggr_i_evaluated_path_kernels/zenodo_metadata.json`

- original: `atlas/archive/100_lggr/010_lggr_i_evaluated_path_kernels/zenodo_metadata.json`
- sha256: `a3f4bfd4774bf850aa9ded3810386d8b939ec0362d79840b833ac5f072cf311d`
- words: 324

```json
{
  "title": "Local Green, Global Red I: Evaluated Path Kernels for Composed Agent Reliability",
  "upload_type": "publication",
  "publication_type": "preprint",
  "publication_date": "2026-10-15",
  "version": "1.2.4",
  "language": "eng",
  "access_right": "open",
  "license": "cc-by-4.0",
  "creators": [
    {
      "name": "Carroll, Jeremy H."
    }
  ],
  "description": "Local Green, Global Red I develops a finite, auditable calculus for a recurring failure mode in composed agent systems: each stage can pass a local evaluator while the completed trajectory fails a global evaluator. For binary stage and global verdicts, the paper defines the evaluator defect Δ_E = E_g − E_1 E_2 ∈ {−1, 0, 1} and introduces evaluated path kernels whose exact composition is proved under explicit boundary-slice, weight-factorization, and evaluator-factorization hypotheses.\n\nThe analysis derives a residual-corrected composition identity, separates evaluator mismatch from weight mismatch, characterizes cancellation and information loss in aggregate dashboards, and gives conditional treatments of proposal-weighted paths and Product-of-Experts versus Mixture-of-Experts aggregation. A prospective falsification protocol explains how the framework could be tested on multi-step agent benchmarks.\n\nThe contribution is deliberately scoped: the theorems are finite or conditional, the examples are finite synthetic fixtures, and no benchmark-performance or deployment-reliability result is claimed. Version 1.2.4 is a corrected and expanded republication in the existing Zenodo version lineage. Reproducibility materials and the authoritative file inventory are documented in the accompanying README and manifest.",
  "keywords": [
    "agentic AI",
    "AI reliability",
    "AI governance",
    "governed agentic AI",
    "composed agents",
    "multi-step agents",
    "evaluated path kernels",
    "trajectory evaluation",
    "evaluator defect",
    "local–global consistency",
    "process supervision",
    "outcome supervision",
    "formal methods",
    "Lean 4",
    "reproducible research",
    "Product of Experts",
    "Mixture of Experts"
  ],
  "notes": "Zenodo record: https://zenodo.org/records/22881911 (DOI: 10.5281/zenodo.22881911). Existing Zenodo DOI lineage: 10.5281/zenodo.20675803 (previous version record v0.2). Republication version 1.2.4 deposit. Paper, figures, and documentation: CC BY 4.0. Python, Lean 4, and release tooling: Apache 2.0. Historical review records bind earlier bytes and do not review the repaired archive. Run verify_deposit.py to check the pinned file set and Python suite; add --lean to rebuild the nested Lean project and inspect its axiom reports."
}

```

## `atlas/archive/100_lggr/010_lggr_i_evaluated_path_kernels/docs/claim_code_map.yaml`

- original: `atlas/archive/100_lggr/010_lggr_i_evaluated_path_kernels/docs/claim_code_map.yaml`
- sha256: `3cdef21c0c30a578d567a8e2349d3f3d2d4b54c78273a05fdc621174ec181061`
- words: 1922

```yaml
# Claim-to-Code and Claim-to-Proof Mapping: Paper 012
# Anchor Tag: sealed-derivation-v1 (3100c4e)

paper_id: "lggr_i_evaluated_path_kernels"
series: "001_finite_obstruction_calculus / 012_local_green_global_red_foundational_series / parts / lggr_i_evaluated_path_kernels"
version: "1.2.4"
republication_date: "2026-10-15"
historical_anchor: "sealed-derivation-v1 (3100c4e)"

claims:
  # Section B: Non-compositionality and the path kernel (§1-§2)
  - id: "B1"
    statement: "Reference counterexample: E(gamma1)=1, E(gamma2)=1, E(gamma2*gamma1)=0 => Delta_Eval=-1"
    claim_type: "[PROVEN BY COUNTEREXAMPLE]"
    lean4_file: "lean4/01_local_green_counterexample.lean"
    lean4_decl: "n_001_finite_obstruction_calculus_012_lggr_i_evaluated_path_kernels.B1_local_green_global_red_witness"
    python_file: "code/epk_core.py"
    python_component: "calculate_evaluator_defect, EvaluatorVerdictTriple"
    python_test: "code/tests/test_epk_core.py::TestFiveTracePhoneTestAndIdentities::test_canonical_phone_test_exact_values"

  - id: "B2"
    statement: "Five-Trace Phone Test protocol: LPR=0.60, GPR=0.20, mean(Delta_E)=-0.40, NGD=0.40"
    claim_type: "[PROVEN, NUMERICAL]"
    lean4_file: "lean4/01_local_green_counterexample.lean"
    lean4_decl: "PaperAE004.phone_identity_global_minus_local"
    python_file: "code/epk_core.py"
    python_component: "make_five_trace_phone_test, EPKMetrics.compute"
    python_test: "code/tests/test_epk_core.py::TestFiveTracePhoneTestAndIdentities::test_canonical_phone_test_exact_values"

  - id: "B3"
    statement: "Proposal-kernel representation: finite proposal weight profile, no quantum phase or Born rule"
    claim_type: "[SCOPE FENCE]"
    lean4_file: "none"
    lean4_decl: "none (scope statement)"
    python_file: "code/epk_core.py"
    python_component: "TrajectorySegment.proposal_prob, calculate_proposal_weighted_epk"
    python_test: "code/tests/test_epk_core.py::TestEvaluatedPathKernelCalculusAndComposition::test_hybrid_composition_under_g1_g2_g3_g4"

  - id: "B4"
    statement: "Evaluated path kernel definition: Z_theta(Sb|Sa) = sum_{gamma} 1_EvalPass(gamma) e^{-beta A[gamma]}"
    claim_type: "[DEFINITION]"
    lean4_file: "lean4/04_defect_corrected_kernel.lean"
    lean4_decl: "PaperAE004.weightedKernel (finite integer abstraction only)"
    python_file: "code/epk_core.py"
    python_component: "EvaluatedPathKernel.compute_action_kernel, EvaluatedPathKernel.compute_kernel"
    python_test: "code/tests/test_epk_core.py::TestEvaluatedPathKernelCalculusAndComposition::test_kernel_composition_theorem_under_g1_g3"

  # Section C: Kernel composition theorem (§3)
  - id: "C1"
    statement: "Kernel Composition Theorem: under conditions G1-G3, Z_theta(Sc|Sa) = sum_{Sb in B} Z_theta(Sc|Sb) Z_theta(Sb|Sa)"
    claim_type: "[PROVEN, CONDITIONAL] (prose) / [MECHANIZED-PARTIAL] (Lean)"
    lean4_file: "lean4/03b_product_of_sums.lean"
    lean4_decl: "n_001_finite_obstruction_calculus_012_lggr_i_evaluated_path_kernels.C1_kernel_composition_under_G1_G2_G3"
    python_file: "code/epk_core.py"
    python_component: "EvaluatedPathKernel.evaluate_composition"
    python_test: "code/tests/test_epk_core.py::TestEvaluatedPathKernelCalculusAndComposition::test_kernel_composition_theorem_under_g1_g3"

  - id: "C2"
    statement: "Structural conditions: G1 is a bijection between global paths and the dependent disjoint union of every compatible segment pair; G2 is weight multiplicativity; G3 is evaluator factorization"
    claim_type: "[DEFINITION]"
    lean4_file: "lean4/lggr_i_evaluated_path_kernels.lean"
    lean4_decl: "n_001_finite_obstruction_calculus_012_lggr_i_evaluated_path_kernels.C1c_g1_set_isomorphism (G2 and G3 remain theorem hypotheses)"
    python_file: "code/epk_core.py"
    python_component: "BoundarySlice.validate_unique_decomposition, ComposedTrajectory"
    python_test: "code/tests/test_epk_core.py::TestRepublicationCounterexampleRegressions::test_g1_rejects_empty_global_family_with_compatible_segments"

  # Section D: Evaluator gluing defect and residual (§4)
  - id: "D1"
    statement: "Evaluator Gluing Defect Delta_Eval = 1(gamma2*gamma1) - 1(gamma2)1(gamma1) in {-1, 0, 1}"
    claim_type: "[DEFINITION]"
    lean4_file: "lean4/02_delta_partition.lean"
    lean4_decl: "n_001_finite_obstruction_calculus_012_lggr_i_evaluated_path_kernels.D1_delta_trichotomy"
    python_file: "code/epk_core.py"
    python_component: "calculate_evaluator_defect, EvaluatorVerdictTriple"
    python_test: "code/tests/test_epk_core.py::TestEvaluatorVerdictTripleAndDefects::test_defect_trichotomy_classification"

  - id: "D2"
    statement: "Defect-corrected kernel identity: Z_theta(Sc|Sa) = sum_{Sb} Z_theta(Sc|Sb) Z_theta(Sb|Sa) + R_Eval"
    claim_type: "[PROVEN, CONDITIONAL]"
    lean4_file: "lean4/04_defect_corrected_kernel.lean"
    lean4_decl: "n_001_finite_obstruction_calculus_012_lggr_i_evaluated_path_kernels.D2_defect_corrected_kernel_identity"
    python_file: "code/epk_core.py"
    python_component: "EvaluatedPathKernel.compute_evaluator_residual, EvaluatedPathKernel.evaluate_composition"
    python_test: "code/tests/test_epk_core.py::TestEvaluatedPathKernelCalculusAndComposition::test_evaluator_residual_calculation"

  - id: "D3"
    statement: "Four-term contribution identity E_g w_g = E_1 E_2 w_1 w_2 + Delta_E w_1 w_2 + E_1 E_2 Delta_w + Delta_E Delta_w"
    claim_type: "[PROVEN, CONDITIONAL]"
    lean4_file: "lean4/04_defect_corrected_kernel.lean"
    lean4_decl: "n_001_finite_obstruction_calculus_012_lggr_i_evaluated_path_kernels.D3_fully_corrected_kernel_identity"
    python_file: "code/epk_core.py"
    python_component: "EvaluatedPathKernel.four_term_contribution"
    python_test: "code/tests/test_epk_core.py::TestRepublicationCounterexampleRegressions::test_four_term_contribution_expansion"

  - id: "D4"
    statement: "Cancellation caveat: R_Eval = 0 represents net cancellation, not pointwise evaluator factorization"
    claim_type: "[PROVEN]"
    lean4_file: "lean4/04_defect_corrected_kernel.lean"
    lean4_decl: "n_001_finite_obstruction_calculus_012_lggr_i_evaluated_path_kernels.D4_cancellation_not_pointwise_zero"
    python_file: "code/epk_core.py"
    python_component: "EPKMetrics.compute, EvaluatedPathKernel.evaluate_composition"
    python_test: "code/tests/test_epk_core.py::TestEvaluatedPathKernelCalculusAndComposition::test_evaluator_residual_calculation"

  # Section E: Metrics and sample balance identities (§5)
  - id: "E1"
    statement: "Metric definitions: LPR, GPR, NGD, PGD, ZDR, EGD, RKE, nRKE"
    claim_type: "[DEFINITION]"
    lean4_file: "lean4/11_egd_decomposition.lean"
    lean4_decl: "n_001_finite_obstruction_calculus_012_lggr_i_evaluated_path_kernels.E1_ngd_pgd_zdr_partition"
    python_file: "code/epk_core.py"
    python_component: "EPKMetrics, MetricReport, EvaluatedPathKernel"
    python_test: "code/tests/test_epk_core.py::TestFiveTracePhoneTestAndIdentities::test_canonical_phone_test_exact_values"

  - id: "E2"
    statement: "Global-pass count minus local-pass count equals the signed evaluator-defect sum"
    claim_type: "[PROVEN]"
    lean4_file: "lean4/lggr_i_evaluated_path_kernels.lean"
    lean4_decl: "n_001_finite_obstruction_calculus_012_lggr_i_evaluated_path_kernels.E2_count_gap_eq_delta_sum"
    python_file: "code/epk_core.py"
    python_component: "EPKMetrics.compute"
    python_test: "code/tests/test_epk_core.py::TestRepublicationCounterexampleRegressions::test_e2_count_gap_equals_signed_defect_sum"

  - id: "E3"
    statement: "Local pass count alone does not determine GPR, NGD count, or evaluator-defect sum"
    claim_type: "[PROVEN]"
    lean4_file: "lean4/07_dashboard_insufficiency.lean"
    lean4_decl: "PaperAE004.local_pass_count_does_not_determine_global_pass_count"
    python_file: "code/epk_core.py"
    python_component: "EPKMetrics.compute"
    python_test: "code/tests/test_epk_core.py::TestFiveTracePhoneTestAndIdentities::test_mathematical_identities_balanced_sample"

  - id: "E4"
    statement: "Local-dashboard primitive-difference quotient does not carry global evaluator or defect"
    claim_type: "[PROVEN]"
    lean4_file: "lean4/08_primitive_difference_bridge.lean"
    lean4_decl: "PaperAE004.global_classifier_no_factor_through_local_dashboard_quotient"
    python_file: "code/epk_core.py"
    python_component: "EvaluatorVerdictTriple"
    python_test: "code/tests/test_epk_core.py::TestEvaluatorVerdictTripleAndDefects::test_defect_trichotomy_classification"

  - id: "E5"
    statement: "Defect classes have Boolean semantic normal forms (NGD iff local green global red)"
    claim_type: "[PROVEN]"
    lean4_file: "lean4/09_defect_class_normal_forms.lean"
    lean4_decl: "PaperAE004.ngd_iff_local_green_global_red"
    python_file: "code/epk_core.py"
    python_component: "EvaluatorVerdictTriple.defect_kind, DefectKind"
    python_test: "code/tests/test_epk_core.py::TestEvaluatorVerdictTripleAndDefects::test_defect_trichotomy_classification"

  - id: "E6"
    statement: "EGD count is zero if and only if every sampled trace is ZDR"
    claim_type: "[PROVEN]"
    lean4_file: "lean4/lggr_i_evaluated_path_kernels.lean"
    lean4_decl: "n_001_finite_obstruction_calculus_012_lggr_i_evaluated_path_kernels.E6_egd_zero_iff_all_zdr"
    python_file: "code/epk_core.py"
    python_component: "EPKMetrics.compute"
    python_test: "code/tests/test_epk_core.py::TestRepublicationCounterexampleRegressions::test_e6_egd_zero_iff_all_zdr"

  - id: "E7"
    statement: "EGD decomposes as NGD + PGD and complements ZDR (EGD_count + ZDR_count = n)"
    claim_type: "[PROVEN]"
    lean4_file: "lean4/11_egd_decomposition.lean"
    lean4_decl: "PaperAE004.egd_count_eq_ngd_plus_pgd"
    python_file: "code/epk_core.py"
    python_component: "EPKMetrics.compute"
    python_test: "code/tests/test_epk_core.py::TestFiveTracePhoneTestAndIdentities::test_mathematical_identities_balanced_sample"

  - id: "E8"
    statement: "Signed defect balance: sum Delta_E = PGD_count - NGD_count, and global/local pass gap equals signed balance"
    claim_type: "[PROVEN]"
    lean4_file: "lean4/12_signed_defect_balance.lean"
    lean4_decl: "n_001_finite_obstruction_calculus_012_lggr_i_evaluated_path_kernels.E8_signed_defect_balance"
    python_file: "code/epk_core.py"
    python_component: "EPKMetrics.compute"
    python_test: "code/tests/test_epk_core.py::TestFiveTracePhoneTestAndIdentities::test_mathematical_identities_balanced_sample"

  - id: "E9"
    statement: "LPR and GPR do not determine EGD or the NGD/PGD/ZDR partition"
    claim_type: "[PROVEN]"
    lean4_file: "lean4/13_two_rate_dashboard_insufficiency.lean"
    lean4_decl: "PaperAE004.pass_rates_do_not_determine_defect_partition"
    python_file: "code/epk_core.py"
    python_component: "EPKMetrics.compute"
    python_test: "code/tests/test_epk_core.py::TestFiveTracePhoneTestAndIdentities::test_mathematical_identities_balanced_sample"

  - id: "E10"
    statement: "EGD and signed defect reconstruct NGD/PGD counts; with sample size reconstruct full partition"
    claim_type: "[PROVEN, CONDITIONAL]"
    lean4_file: "lean4/14_defect_moment_reconstruction.lean"
    lean4_decl: "PaperAE004.same_length_egd_and_delta_sum_imply_same_defect_partition"
    python_file: "code/epk_core.py"
    python_component: "EPKMetrics.compute"
    python_test: "code/tests/test_epk_core.py::TestFiveTracePhoneTestAndIdentities::test_mathematical_identities_balanced_sample"

  - id: "E11"
    statement: "NGD count is bounded by local-pass count; local passes decompose into green-pass plus NGD"
    claim_type: "[PROVEN, CONDITIONAL]"
    lean4_file: "lean4/15_ngd_exposure_decomposition.lean"
    lean4_decl: "PaperAE004.ngd_count_le_local_pass_count"
    python_file: "code/epk_core.py"
    python_component: "EPKMetrics.compute"
    python_test: "code/tests/test_epk_core.py::TestFiveTracePhoneTestAndIdentities::test_canonical_phone_test_exact_values"

  - id: "E12"
    statement: "Diagnostic quotient recording local-product and global verdict carries Delta_E and defect packet"
    claim_type: "[PROVEN, CONDITIONAL]"
    lean4_file: "lean4/16_diagnostic_quotient_sufficiency.lean"
    lean4_decl: "PaperAE004.defect_packet_factors_through_diagnostic_dashboard_quotient"
    python_file: "code/epk_core.py"
    python_component: "EvaluatorVerdictTriple"
    python_test: "code/tests/test_epk_core.py::TestEvaluatorVerdictTripleAndDefects::test_defect_trichotomy_classification"

  - id: "E13"
    statement: "Defect packet alone does not determine local-product or global verdict records"
    claim_type: "[PROVEN]"
    lean4_file: "lean4/17_defect_packet_non_sufficiency.lean"
    lean4_decl: "PaperAE004.defect_packet_does_not_determine_local_pass_count"
    python_file: "code/epk_core.py"
    python_component: "EvaluatorVerdictTriple"
    python_test: "code/tests/test_epk_core.py::TestEvaluatorVerdictTripleAndDefects::test_defect_trichotomy_classification"

  - id: "E14"
    statement: "Defect packet plus either local-product or global verdict reconstructs diagnostic dashboard"
    claim_type: "[PROVEN]"
    lean4_file: "lean4/18_defect_packet_one_bit_reconstruction.lean"
    lean4_decl: "PaperAE004.defect_packet_with_local_factors_through_diagnostic_dashboard"
    python_file: "code/epk_core.py"
    python_component: "EvaluatorVerdictTriple"
    python_test: "code/tests/test_epk_core.py::TestEvaluatorVerdictTripleAndDefects::test_defect_trichotomy_classification"

  - id: "E15"
    statement: "Defect kind is the normal form of the defect packet; defect kind plus one bit reconstructs dashboard"
    claim_type: "[PROVEN]"
    lean4_file: "lean4/19_defect_kind_normal_form.lean"
    lean4_decl: "PaperAE004.defect_packet_eq_iff_defect_kind_eq"
    python_file: "code/epk_core.py"
    python_component: "EvaluatorVerdictTriple.defect_kind"
    python_test: "code/tests/test_epk_core.py::TestEvaluatorVerdictTripleAndDefects::test_defect_trichotomy_classification"

  - id: "E16"
    statement: "No single Bool-valued dashboard key is exact for the diagnostic quotient"
    claim_type: "[PROVEN]"
    lean4_file: "lean4/20_bool_dashboard_minimality.lean"
    lean4_decl: "PaperAE004.bool_dashboard_cannot_be_exact_diagnostic_dashboard"
    python_file: "code/epk_core.py"
    python_component: "EvaluatorVerdictTriple"
    python_test: "code/tests/test_epk_core.py::TestEvaluatorVerdictTripleAndDefects::test_defect_trichotomy_classification"

  - id: "E17"
    statement: "A carrier collision induces a zero-relation in the carrier-kernel quotient"
    claim_type: "[PROVEN]"
    lean4_file: "lean4/lggr_i_evaluated_path_kernels.lean"
    lean4_decl: "n_001_finite_obstruction_calculus_012_lggr_i_evaluated_path_kernels.E17_carrier_collision_induces_zero_relation"
    python_file: "none"
    python_component: "none (Lean theorem)"
    python_test: "none (Lean theorem)"

  - id: "E18"
    statement: "Global failure partitions into NGD and local-red/global-red, hence 1 - GPR = NGD + LRGR"
    claim_type: "[PROVEN]"
    lean4_file: "lean4/lggr_i_evaluated_path_kernels.lean"
    lean4_decl: "n_001_finite_obstruction_calculus_012_lggr_i_evaluated_path_kernels.E18_global_failure_decomposition"
    python_file: "code/epk_core.py"
    python_component: "DetectorAdequacyGuard.audit"
    python_test: "code/tests/test_epk_core.py::TestReliabilityModelsAndAdequacy::test_detector_adequacy_audits"

  # Section F: Predictions (§6)
  - id: "F1"
    statement: "Prediction 1: repository-scale tasks where Delta_Eval/NGD predicts global failure better than local step accuracy"
    claim_type: "[CONJECTURE]"
    lean4_file: "none"
    lean4_decl: "none (empirical hypothesis)"
    python_file: "none"
    python_component: "none (prospective empirical hypothesis)"
    python_test: "none (not tested in this release)"

  - id: "F2"
    statement: "Prediction 2: derivative S'(alpha) = C'(1-D) - CD' and first-order condition for interior optimum"
    claim_type: "[PROVEN]"
    lean4_file: "lean4/06_activation_density.lean"
    lean4_decl: "PaperAE004.activation_first_order_condition"
    python_file: "code/epk_core.py"
    python_component: "ReliabilityModels.find_optimal_activation_density"
    python_test: "code/tests/test_epk_core.py::TestReliabilityModelsAndAdequacy::test_activation_density_first_order_condition"

  - id: "F3"
    statement: "Prediction 2: sign pattern S' > 0 for alpha < alpha* and S' < 0 for alpha > alpha* (reversal)"
    claim_type: "[PROVEN, CONDITIONAL] (prose) / [OPEN] (Lean real-analytic)"
    lean4_file: "lean4/06_activation_density.lean"
    lean4_decl: "PaperAE004.SingleCrossing"
    python_file: "code/epk_core.py"
    python_component: "ReliabilityModels.activation_density_curve"
    python_test: "code/tests/test_epk_core.py::TestReliabilityModelsAndAdequacy::test_activation_density_first_order_condition"

  - id: "F4"
    statement: "On a finite candidate set with positive normalization denominator (nonempty common positive support), Product-of-Experts energies add up to normalization and a hard zero forces that candidate's normalized probability to zero"
    claim_type: "[PROVEN, CONDITIONAL]"
    lean4_file: "none"
    lean4_decl: "none (conditional prose algebra)"
    python_file: "code/epk_core.py"
    python_component: "ReliabilityModels.normalized_product_of_experts"
    python_test: "code/tests/test_epk_core.py::TestRepublicationCounterexampleRegressions::test_normalized_poe_and_moe_validation"

  - id: "F5"
    statement: "Prediction 3: PoE reduces false success by conjunction but increases false refusal by overconstraint; MoE vs PoE tradeoff"
    claim_type: "[INTERPRETIVE]"
    lean4_file: "none"
    lean4_decl: "none (engineering interpretation)"
    python_file: "code/epk_core.py"
    python_component: "ReliabilityModels.mixture_of_experts_pass, ReliabilityModels.product_of_experts_pass"
    python_test: "code/tests/test_epk_core.py::TestReliabilityModelsAndAdequacy::test_mixture_of_experts"

  # Section G: Benchmark protocol, diagnostics, and discussion (§7-§11)
  - id: "P1"
    statement: "Target benchmark mapping and five experimental designs"
    claim_type: "[PROGRAM]"
    lean4_file: "none"
    lean4_decl: "none (empirical program)"
    python_file: "docs/references.md"
    python_component: "candidate benchmark records"
    python_test: "none (empirical program)"

  - id: "P2"
    statement: "Synthetic diagnostics: Tables 1A, 1B, 2, 3 are hand-specified synthetic illustration fixtures matching theorem identities (separate from the 5-trace phone test fixture)"
    claim_type: "[PROVEN, NUMERICAL]"
    lean4_file: "lean4/01_local_green_counterexample.lean"
    lean4_decl: "PaperAE004.phone_identity_global_minus_local"
    python_file: "code/epk_core.py"
    python_component: "Hand-specified synthetic illustrations; verified by EPKMetrics identity checks"
    python_test: "code/tests/test_epk_core.py::TestFiveTracePhoneTestAndIdentities::test_mathematical_identities_balanced_sample"

  - id: "P3"
    statement: "Compact implementation contract + reference implementation specification"
    claim_type: "[PYTHON-IMPLEMENTED]"
    lean4_file: "lean4/core.lean"
    lean4_decl: "PaperAE004"
    python_file: "code/epk_core.py"
    python_component: "Full EPK Engine"
    python_test: "code/tests/test_epk_core.py"

  - id: "P4"
    statement: "Design implications, falsifiability criteria, related work positioning"
    claim_type: "[SCOPE FENCE]"
    lean4_file: "none"
    lean4_decl: "none (scope statement)"
    python_file: "docs/nonclaims.md"
    python_component: "Explicit Non-Claims"
    python_test: "none (scope statement)"

  - id: "P5"
    statement: "POCv2: proposal-weighted composition under G1-G4: Z_theta(y|x) = sum_b Z_theta(y|b) Z_theta(b|x)"
    claim_type: "[PROVEN, CONDITIONAL]"
    lean4_file: "lean4/05_proposal_weighted_composition.lean"
    lean4_decl: "n_001_finite_obstruction_calculus_012_lggr_i_evaluated_path_kernels.P5_proposal_weighted_composition_under_G1_G2_G3_G4"
    python_file: "code/epk_core.py"
    python_component: "calculate_proposal_weighted_epk, MultiChannelDefect"
    python_test: "code/tests/test_epk_core.py::TestEvaluatedPathKernelCalculusAndComposition::test_hybrid_composition_under_g1_g2_g3_g4"

  - id: "P6"
    statement: "Cellular-sheaf multi-agent coordination as adjacent related work, not equivalent to EPK"
    claim_type: "[STANDARD / POSITIONING]"
    lean4_file: "none"
    lean4_decl: "none (related-work positioning)"
    python_file: "docs/references.md"
    python_component: "Sheaf Literature Citations"
    python_test: "none (related-work positioning)"

  # Section H: evaluator adequacy and modeling boundaries
  - id: "H1"
    statement: "Detector adequacy - false green: Delta_E=0 under constant accept/reject, trivial slice, or tautological global evaluators"
    claim_type: "[PROVEN BY COUNTEREXAMPLE] / [MECHANIZED-PARTIAL]"
    lean4_file: "none"
    lean4_decl: "none (Python guard and finite prose counterexamples)"
    python_file: "code/epk_core.py"
    python_component: "DetectorAdequacyGuard.audit, DetectorAdequacyStatus.VACUOUS_LOCAL"
    python_test: "code/tests/test_epk_core.py::TestReliabilityModelsAndAdequacy::test_detector_adequacy_audits"

  - id: "H2a"
    statement: "Under the explicit structural detector guard, NGD count is strictly below global-failure count"
    claim_type: "[PROVEN, CONDITIONAL], [MECHANIZED]"
    lean4_file: "lean4/22_detector_adequacy.lean"
    lean4_decl: "n_001_finite_obstruction_calculus_012_lggr_i_evaluated_path_kernels.H2_structural_guard_implies_ngd_strictly_below_global_failure"
    python_file: "none"
    python_component: "none (Lean theorem with explicit structural premises)"
    python_test: "none (Lean theorem with explicit structural premises)"

  - id: "H2b"
    statement: "Global-failure count equals NGD count plus local-red/global-red count"
    claim_type: "[PROVEN], [MECHANIZED]"
    lean4_file: "lean4/22_detector_adequacy.lean"
    lean4_decl: "n_001_finite_obstruction_calculus_012_lggr_i_evaluated_path_kernels.H2b_one_minus_gpr_eq_ngd_add_lrgr"
    python_file: "none"
    python_component: "none (finite count identity in Lean)"
    python_test: "none (finite count identity in Lean)"

  - id: "H2c"
    statement: "If every local product is one, then NGD = EGD = one minus GPR and PGD is zero"
    claim_type: "[FINITE MODEL CONSEQUENCE]"
    lean4_file: "none"
    lean4_decl: "none (direct specialization of H2b)"
    python_file: "code/epk_core.py"
    python_component: "EPKMetrics.compute"
    python_test: "code/tests/test_epk_core.py::TestRepublicationCounterexampleRegressions::test_vacuous_local_accepts_collapse_defect_counts"

  - id: "H3"
    statement: "Publication status: research artifact, not an operational authorization"
    claim_type: "[SCOPE]"
    lean4_file: "none"
    lean4_decl: "none (publication scope)"
    python_file: "README.md"
    python_component: "README scope statement"
    python_test: "none (publication scope)"

  - id: "H4"
    statement: "Probability semantics are finite sample proportions or declared non-negative proposal weights; no quantum structure"
    claim_type: "[SCOPE FENCE]"
    lean4_file: "none"
    lean4_decl: "none (modeling scope)"
    python_file: "docs/nonclaims.md"
    python_component: "No Quantum Physics Smuggling Fence"
    python_test: "none (modeling scope)"

  - id: "H5"
    statement: "Finite-model boundary: discrete realized trajectory records only; no latent continuous state space inferred"
    claim_type: "[SCOPE FENCE]"
    lean4_file: "lean4/primitive_difference.lean"
    lean4_decl: "OmegaCore.PrimitiveDifference"
    python_file: "code/epk_core.py"
    python_component: "State, TrajectorySegment"
    python_test: "code/tests/test_epk_core.py::TestEPKDataStructures::test_trajectory_segment_valid"

  - id: "H6"
    statement: "Related-math boundary: finite gluing mismatch over a declared cut; no cochain complex or cohomology class claimed"
    claim_type: "[SCOPE FENCE]"
    lean4_file: "none"
    lean4_decl: "none (related-work boundary)"
    python_file: "code/epk_core.py"
    python_component: "calculate_evaluator_defect"
    python_test: "none (related-work boundary)"

  - id: "H7"
    statement: "Mechanization status: finite Boolean and integer-weight claims named in docs/lean_claim_map.md; live build receipt required"
    claim_type: "[MECHANIZED-PARTIAL]"
    lean4_file: "lean4/core.lean"
    lean4_decl: "n_001_finite_obstruction_calculus_012_lggr_i_evaluated_path_kernels (namespace; not itself a theorem)"
    python_file: "README.md"
    python_component: "Lean scope summary"
    python_test: "none (verified by the Lean build, not Python)"

  # Section I: §11.6 bounded-carrier epistemic ceiling (OB-2 Lean mechanization)
  - id: "I1"
    statement: "Kernel constancy: C_K-bounded evaluator is constant on carrier-kernel classes; verdict ceiling"
    claim_type: "[PROVEN], [MECHANIZED]"
    lean4_file: "lean4/21_carrier_kernel_quotient.lean"
    lean4_decl: "PaperAE004.kernel_constancy"
    python_file: "code/carrier_kernel_census.py"
    python_component: "verdict_ceiling_witness"
    python_test: "code/tests/test_carrier_kernel_census.py::test_section_i_finite_census"

  - id: "I2"
    statement: "Witness/fabrication indistinguishability inside the carrier kernel on realized collisions"
    claim_type: "[PROVEN, CONDITIONAL], [MECHANIZED]"
    lean4_file: "lean4/21_carrier_kernel_quotient.lean"
    lean4_decl: "PaperAE004.witness_fabrication_indistinguishable"
    python_file: "code/carrier_kernel_census.py"
    python_component: "carrier_verdicts_agree"
    python_test: "code/tests/test_carrier_kernel_census.py::test_section_i_finite_census"

  - id: "I3"
    statement: "Local product E1*E2 is Pi-measurable: each realized Pi-class is locally green or locally red as a whole"
    claim_type: "[PROVEN], [MECHANIZED]"
    lean4_file: "lean4/21_carrier_kernel_quotient.lean"
    lean4_decl: "PaperAE004.local_product_invariant"
    python_file: "code/carrier_kernel_census.py"
    python_component: "composed_local_product"
    python_test: "code/tests/test_carrier_kernel_census.py::test_section_i_finite_census"

  - id: "I4"
    statement: "Kernel-mixing forces local-green/global-red discrepancy: locally green Eg-mixed class contains Delta_Eval=-1"
    claim_type: "[PROVEN, CONDITIONAL], [MECHANIZED]"
    lean4_file: "lean4/21_carrier_kernel_quotient.lean"
    lean4_decl: "PaperAE004.green_mixed_forces_negative_defect"
    python_file: "code/carrier_kernel_census.py"
    python_component: "negative_defect_trace"
    python_test: "code/tests/test_carrier_kernel_census.py::test_section_i_finite_census"

  - id: "I5"
    statement: "Finite hidden-failure gap: globally-passing count is strictly below class size in green mixed pair"
    claim_type: "[PROVEN], [MECHANIZED]"
    lean4_file: "lean4/21_carrier_kernel_quotient.lean"
    lean4_decl: "PaperAE004.green_mixed_strict_pass_gap"
    python_file: "code/carrier_kernel_census.py"
    python_component: "strict_pass_gap"
    python_test: "code/tests/test_carrier_kernel_census.py::test_section_i_finite_census"

  - id: "I6"
    statement: "No downstream refinement: carrier kernel coarsens under post-composition; appended judges cannot separate collided pair"
    claim_type: "[PROVEN], [MECHANIZED]"
    lean4_file: "lean4/21_carrier_kernel_quotient.lean"
    lean4_decl: "PaperAE004.no_downstream_refinement"
    python_file: "code/carrier_kernel_census.py"
    python_component: "downstream_verdicts_agree"
    python_test: "code/tests/test_carrier_kernel_census.py::test_section_i_finite_census"

  - id: "I7a"
    statement: "If Eg is invariant on packet fibers, the pair (local product, Eg) factors through the packet quotient"
    claim_type: "[PROVEN, CONDITIONAL], [MECHANIZED]"
    lean4_file: "lean4/21_carrier_kernel_quotient.lean"
    lean4_decl: "n_001_finite_obstruction_calculus_012_lggr_i_evaluated_path_kernels.I7a_diagnostic_pair_factors_when_Eg_invariant"
    python_file: "code/carrier_kernel_census.py"
    python_component: "class_factor"
    python_test: "code/tests/test_carrier_kernel_census.py::test_section_i_finite_census"

  - id: "I7b"
    statement: "If Eg differs on two members of one packet fiber, Eg cannot factor through the packet quotient"
    claim_type: "[PROVEN, CONDITIONAL], [MECHANIZED]"
    lean4_file: "lean4/21_carrier_kernel_quotient.lean"
    lean4_decl: "n_001_finite_obstruction_calculus_012_lggr_i_evaluated_path_kernels.I7b_Eg_no_factor_through_packet_quotient_of_mixed"
    python_file: "code/carrier_kernel_census.py"
    python_component: "class_factor"
    python_test: "code/tests/test_carrier_kernel_census.py::test_section_i_finite_census"

```

## `atlas/archive/100_lggr/010_lggr_i_evaluated_path_kernels/docs/claim_ir.yaml`

- original: `atlas/archive/100_lggr/010_lggr_i_evaluated_path_kernels/docs/claim_ir.yaml`
- sha256: `c71206ee8a506748a3ba349cabc6fefd4914ff6e6cf503738db360507b153f22`
- words: 280

```yaml
{
  "schema_version": "urn:omega:rip:claim-ir:v0.1",
  "paper_id": "lggr_i_evaluated_path_kernels",
  "claims": [
    {"claim_id": "B1", "mechanization_class": "LEAN"},
    {"claim_id": "B2", "mechanization_class": "LEAN"},
    {"claim_id": "B3", "mechanization_class": "SCOPE_FENCE"},
    {"claim_id": "B4", "mechanization_class": "PROSE"},
    {"claim_id": "C1", "mechanization_class": "LEAN"},
    {"claim_id": "C2", "mechanization_class": "LEAN"},
    {"claim_id": "D1", "mechanization_class": "LEAN"},
    {"claim_id": "D2", "mechanization_class": "LEAN"},
    {"claim_id": "D3", "mechanization_class": "LEAN"},
    {"claim_id": "D4", "mechanization_class": "LEAN"},
    {"claim_id": "E1", "mechanization_class": "LEAN"},
    {"claim_id": "E2", "mechanization_class": "LEAN"},
    {"claim_id": "E3", "mechanization_class": "LEAN"},
    {"claim_id": "E4", "mechanization_class": "LEAN"},
    {"claim_id": "E5", "mechanization_class": "LEAN"},
    {"claim_id": "E6", "mechanization_class": "LEAN"},
    {"claim_id": "E7", "mechanization_class": "LEAN"},
    {"claim_id": "E8", "mechanization_class": "LEAN"},
    {"claim_id": "E9", "mechanization_class": "LEAN"},
    {"claim_id": "E10", "mechanization_class": "LEAN"},
    {"claim_id": "E11", "mechanization_class": "LEAN"},
    {"claim_id": "E12", "mechanization_class": "LEAN"},
    {"claim_id": "E13", "mechanization_class": "LEAN"},
    {"claim_id": "E14", "mechanization_class": "LEAN"},
    {"claim_id": "E15", "mechanization_class": "LEAN"},
    {"claim_id": "E16", "mechanization_class": "LEAN"},
    {"claim_id": "E17", "mechanization_class": "LEAN"},
    {"claim_id": "E18", "mechanization_class": "LEAN"},
    {
      "claim_id": "F1",
      "mechanization_class": "PROSE",
      "lean_na_reason": "Prospective empirical hypothesis; no benchmark result is claimed."
    },
    {
      "claim_id": "F2",
      "mechanization_class": "LEAN_TOY",
      "lean_na_reason": "Lean checks the displayed integer algebraic shadow, not real differentiation."
    },
    {
      "claim_id": "F3",
      "mechanization_class": "LEAN_TOY",
      "lean_na_reason": "Lean checks the implication after assuming the sign pattern."
    },
    {"claim_id": "F4", "mechanization_class": "PYTHON"},
    {"claim_id": "F5", "mechanization_class": "LITERATURE"},
    {
      "claim_id": "P1",
      "mechanization_class": "PROSE",
      "lean_na_reason": "Prospective benchmark protocol; no empirical result is claimed."
    },
    {"claim_id": "P2", "mechanization_class": "PYTHON"},
    {"claim_id": "P3", "mechanization_class": "PYTHON"},
    {"claim_id": "P4", "mechanization_class": "SCOPE_FENCE"},
    {"claim_id": "P5", "mechanization_class": "LEAN"},
    {"claim_id": "P6", "mechanization_class": "LITERATURE"},
    {"claim_id": "H1", "mechanization_class": "PYTHON"},
    {"claim_id": "H2a", "mechanization_class": "LEAN"},
    {"claim_id": "H2b", "mechanization_class": "LEAN"},
    {"claim_id": "H2c", "mechanization_class": "PYTHON"},
    {"claim_id": "H3", "mechanization_class": "SCOPE_FENCE"},
    {"claim_id": "H4", "mechanization_class": "SCOPE_FENCE"},
    {"claim_id": "H5", "mechanization_class": "PROSE"},
    {"claim_id": "H6", "mechanization_class": "SCOPE_FENCE"},
    {"claim_id": "H7", "mechanization_class": "SCOPE_FENCE"},
    {"claim_id": "I1", "mechanization_class": "LEAN"},
    {"claim_id": "I2", "mechanization_class": "LEAN"},
    {"claim_id": "I3", "mechanization_class": "LEAN"},
    {"claim_id": "I4", "mechanization_class": "LEAN"},
    {"claim_id": "I5", "mechanization_class": "LEAN"},
    {"claim_id": "I6", "mechanization_class": "LEAN"},
    {"claim_id": "I7a", "mechanization_class": "LEAN"},
    {"claim_id": "I7b", "mechanization_class": "LEAN"}
  ]
}

```

## `atlas/archive/100_lggr/010_lggr_i_evaluated_path_kernels/docs/descriptions.md`

- original: `atlas/archive/100_lggr/010_lggr_i_evaluated_path_kernels/docs/descriptions.md`
- sha256: `d5491b79df8ee3c21d2c44cd54025634350d41fd5aec842a97b57c88ebfdb53b`
- words: 919

```markdown
# Local Green, Global Red I: Evaluated Path Kernels for Composed Agent Reliability (LGGR-001)

Subtitle: Boundary Sufficiency, Defect Mass, and Proposal-Weighted Trajectories

## Abstract

Local Green, Global Red I develops a finite, auditable calculus for a recurring failure mode in composed agent systems: each stage can pass a local evaluator while the completed trajectory fails a global evaluator. For binary stage and global verdicts, the paper defines the evaluator defect Δ_E = E_g − E_1 E_2 ∈ {−1, 0, 1} and introduces evaluated path kernels whose exact composition is proved under explicit boundary-slice, weight-factorization, and evaluator-factorization hypotheses.

The analysis derives a residual-corrected composition identity, separates evaluator mismatch from weight mismatch, characterizes cancellation and information loss in aggregate dashboards, and gives conditional treatments of proposal-weighted paths and Product-of-Experts versus Mixture-of-Experts aggregation. A prospective falsification protocol explains how the framework could be tested on multi-step agent benchmarks.

The contribution is deliberately scoped: the theorems are finite or conditional, the examples are finite synthetic fixtures, and no benchmark-performance or deployment-reliability result is claimed. Version 1.2.4 is a corrected and expanded republication in the existing Zenodo version lineage. Reproducibility materials and the authoritative file inventory are documented in the accompanying README and manifest.

## Why This Matters

In composed agentic workflows, multi-stage language-model pipelines, and distributed verification systems, pipelines frequently execute local validator or unit checks at intermediate boundaries. A common implicit assumption is that local validation ensures global correctness (E₁ = 1 ∧ E₂ = 1 ⇒ E_g = 1). This paper shows that this assumption fails on finite discrete systems and provides exact algebraic identities and residual terms measuring the failure of evaluators to compose.

By isolating the evaluator gluing defect Δ_E and demonstrating that aggregate pass rates (LPR, GPR) conflate and cancel pointwise discrepancies, this work provides a rigorous foundation for trajectory-level process supervision and boundary sufficiency without relying on unvalidated heuristic claims.

## Core Theorems

- Theorem 1 (Evaluated Path-Kernel Composition): Under boundary-slice decomposition (G1), multiplicative weights (G2), and evaluator factorization (G3), evaluated path kernels compose exactly over intermediate boundary slices: Z_E(c | a) = ∑_{b ∈ B} Z_{E₂}(c | b) Z_{E₁}(b | a).
- Theorem D2 (Residual Decomposition): When evaluator factorization fails, the exact difference is captured by a signed residual: Z_E(c | a) = ∑_{b ∈ B} Z_{E₂}(c | b) Z_{E₁}(b | a) + R_E(c, a), where R_E(c, a) = ∑_{b, γ₂, γ₁} Δ_E(γ₂, γ₁) w₂(γ₂) w₁(γ₁).
- Theorem D3 (Fully Corrected Two-Channel Expansion): When both evaluator and weight factorization fail (w_g = w₁ w₂ + Δ_w), each global contribution expands into four exact terms: E_g w_g = E₁ E₂ w₁ w₂ + Δ_E w₁ w₂ + E₁ E₂ Δ_w + Δ_E Δ_w.
- Theorems E2–E8 (Finite Defect Identities and Trichotomy): Binary local and global verdicts partition every trace into exactly one of three defect classes: Negative Gluing Defect (NGD, Δ_E = −1), Zero Defect Residual (ZDR, Δ_E = 0), or Positive Gluing Defect (PGD, Δ_E = +1). The signed defect sum equals PGD count minus NGD count, and GPR − LPR = mean(Δ_E).
- Theorem E9 (Pass Rates Do Not Determine Gluing Defects): Local pass rate (LPR) and global pass rate (GPR) determine the signed balance n₊ − n₋, but do not determine the absolute gluing defect EGD = (n₋ + n₊) / N.
- Theorem E12–E16 (Diagnostic Quotient Information): The pair (L, E_g) carries the defect packet (Δ_E, kind). Three diagnostic classes exist, so no single Boolean key can encode the exact diagnostic quotient.
- Theorems I1–I7 (Carrier Collision Obstruction): A target verdict varying within a packet fiber cannot factor through packet-bounded evaluators (e ∘ π). In particular, a locally green fiber containing mixed global verdicts forces the presence of an NGD trace, and post-composition cannot separate collided observations.

## Formal Verification and Computational Artifacts

- Lean 4 Mechanization: Standalone package in lean4/ compiling all modules with zero sorry placeholders and zero errors. Formally verifies finite Boolean trichotomy, count identities, integer-weight kernel composition, residual identities, and carrier quotient collision theorems against standard kernel axioms {propext, Quot.sound}.
- Python Reference Engine: Self-contained reference implementation in code/epk_core.py with 134 passing tests achieving >95% statement and branch coverage. Implements exact trajectory segments, boundary slices, evaluator defect calculations, metric reports, and detector adequacy guards.
- Jupyter Review Notebooks: Eight replayable notebooks in jupyter_notebooks/ (including 00_how_to_read_this_series.ipynb and 06_reviewer_reference_verification.ipynb) executing headlessly via nbclient.
- Standalone Solvers & Bundled Dependencies: Pinned Python environment via uv.lock, deterministic hash verification, and reproducible document builders.

## Scope Boundaries and Non-Claims

- Finite Discrete Trajectories: All theorems are proved for finite symbolic path spaces with non-negative weights; continuous path integrals, complex quantum amplitudes, and measure-theoretic continuous state spaces are not considered.
- Synthetic Fixtures: Numerical examples and figures are illustrative synthetic fixtures; they do not establish empirical failure rates for deployed LLMs.
- Mechanization Boundary: Real exponential weights and differentiable active support curves are derived in prose and tested in Python; formal Lean proofs cover the Boolean and integer algebraic models.
- No Operational Authorization: The framework provides diagnostic measurement of composition failure; it does not confer operational deployment authorization.

## Reproduction

Execute verification suite and tests directly:

    uv run --isolated --frozen --extra dev python -m pytest -n 8 code/tests --cov=epk_core --cov-branch

Replay companion notebooks:

    python code/run_notebook.py

Build Lean 4 formal proofs:

    cd lean4 && lake build

## Related Identifiers & Citations

- Zenodo DOI: 10.5281/zenodo.22881911
- Zenodo Record: https://zenodo.org/records/22881911
- Lineage DOI: 10.5281/zenodo.20675803 (previous version record v0.2)
- Canonical Paper: Local Green, Global Red I: Evaluated Path Kernels for Composed Agent Reliability (Version 1.2.4, 2026-10-15)

```

## `atlas/archive/100_lggr/010_lggr_i_evaluated_path_kernels/docs/keywords.md`

- original: `atlas/archive/100_lggr/010_lggr_i_evaluated_path_kernels/docs/keywords.md`
- sha256: `45b624e87a9cb4a843f01aea65c3d389e243d06a0dab05ac5fe0771cd27571bb`
- words: 64

```markdown
# Keywords

Version 1.2.4 — 2026-10-15

- evaluated path kernels
- evaluator gluing defect
- composed systems
- agent evaluation
- local and global validation
- negative, positive, and zero defect
- finite-sample identities
- boundary-slice composition
- diagnostic quotients
- carrier collisions
- Product of Experts
- Mixture of Experts
- Python reference implementation
- Lean 4
- executable notebooks
- reproducible research

```

## `atlas/archive/100_lggr/010_lggr_i_evaluated_path_kernels/docs/lean_claim_map.md`

- original: `atlas/archive/100_lggr/010_lggr_i_evaluated_path_kernels/docs/lean_claim_map.md`
- sha256: `1a2b00097c50738c5a43980b23dad741b2d27fdb7c4e95afb57f412db593ac98`
- words: 797

```markdown
# Lean claim map

Version 1.2.4 — 2026-10-15

The nested Lake project formally mechanizes finite Boolean and integer-weight statements.
It does not formalize the real exponential path weight or a differentiable
activation model. The paper root module is
lean4/lggr_i_evaluated_path_kernels.lean.

Status meanings:

- **MECHANIZED:** the named Lean declaration formally mechanizes the finite paper claim.
- **MECHANIZED-PARTIAL:** Lean formally mechanizes an algebraic or discrete specialization,
  while part of the displayed prose claim remains outside Lean.
- **PROSE:** no Lean theorem is claimed.
- **N/A:** executable or publication fact, not a Lean proposition.

## Root declarations

| Ledger ID | Root declaration | Status | Scope |
|---|---|---|---|
| B1 | B1_local_green_global_red_witness | MECHANIZED | explicit Boolean counterexample |
| B2 | B2_phone_identity; B2b–B2e | MECHANIZED | exact five-trace integer counts |
| B3 | — | PROSE | classical finite modeling scope |
| B4 | — | PROSE | real weighted-kernel definition |
| C1 | C1_kernel_composition_under_G1_G2_G3; C1b; C1c; C1d | MECHANIZED-PARTIAL | finite integer weights and supplied G1 data; no real exponential |
| C2 | C1c_g1_set_isomorphism | MECHANIZED-PARTIAL | G1 is an explicit equivalence between global paths and the dependent disjoint union of compatible pairs; G2–G3 remain supplied hypotheses |
| D1 | D1_delta_trichotomy | MECHANIZED | Boolean defect range |
| D2 | D2_defect_corrected_kernel_identity | MECHANIZED-PARTIAL | integer-weight residual identity |
| D3 | D3_fully_corrected_kernel_identity | MECHANIZED-PARTIAL | abstract additive two-channel expansion |
| D4 | D4_cancellation_not_pointwise_zero | MECHANIZED | finite signed cancellation witness |
| E1 | E1_ngd_pgd_zdr_partition | MECHANIZED | class-count partition |
| E2 | E2_count_gap_eq_delta_sum | MECHANIZED | count identity |
| E3 | E3_local_pass_count_does_not_determine_global | MECHANIZED | explicit indistinguishable local summaries |
| E4 | E4_local_dashboard_does_not_carry_global_or_delta | MECHANIZED | quotient non-factorization |
| E5 | E5_defect_class_semantic_normal_forms | MECHANIZED | Boolean normal forms |
| E6 | E6_egd_zero_iff_all_zdr | MECHANIZED | zero absolute defect iff all ZDR |
| E7 | E7_egd_decomposition | MECHANIZED | EGD and ZDR partition |
| E8 | E8_signed_defect_balance | MECHANIZED | signed count balance |
| E9 | E9_pass_rates_do_not_determine_egd | MECHANIZED | matched-rate counterexample |
| E10 | E10_defect_moment_reconstruction | MECHANIZED | oriented count reconstruction |
| E11 | E11_ngd_bounded_by_local_pass_count | MECHANIZED | exposure bound |
| E12 | E12_diagnostic_dashboard_factors | MECHANIZED | defect packet factors through diagnostic quotient |
| E13 | E13_defect_packet_non_sufficiency | MECHANIZED | packet loses absolute verdicts |
| E14 | E14_defect_packet_plus_local_determines_global | MECHANIZED | one-bit reconstruction; dual in source module |
| E15 | E15_defect_packet_eq_iff_defect_kind_eq | MECHANIZED | kind is packet normal form |
| E16 | E16_bool_dashboard_cannot_be_exact | MECHANIZED | finite three-class argument |
| E17 | E17_carrier_collision_induces_zero_relation | MECHANIZED | carrier collision |
| E18 | E18_global_failure_decomposition | MECHANIZED | failure partition |
| F1 | — | PROSE | empirical hypothesis |
| F2 | activation_derivative_formula; activation_first_order_condition | MECHANIZED-PARTIAL | integer algebraic shadow, not real differentiation |
| F3 | SingleCrossing; sign_positive_before_single_crossing; sign_negative_after_single_crossing | MECHANIZED-PARTIAL | implication from an assumed integer sign pattern |
| F4–F5 | — | PROSE | expert-model algebra and interpretation |
| P1–P4 | — | PROSE | empirical program, implementation, and scope; P1–P4 are distinct from structural hypotheses G1–G4 |
| P5 | P5_proposal_weighted_composition_under_G1_G2_G3_G4 | MECHANIZED-PARTIAL | integer factorization theorem |
| P6 | — | PROSE | related-work positioning |
| H1 | false_red_two_record_counts; cancellation_sample_zero_delta_but_positive_egd | MECHANIZED-PARTIAL | selected finite collapse examples; no adequacy certificate |
| H2a | H2_structural_guard_implies_ngd_strictly_below_global_failure | MECHANIZED | implication from every explicit structural-guard premise |
| H2b | H2b_one_minus_gpr_eq_ngd_add_lrgr | MECHANIZED | global-failure count partition |
| H2c | — | PROSE | vacuous-local specialization, replayed in Python |
| H3–H6 | — | PROSE | publication and modeling boundaries |
| H7 | — | N/A | summary of this map and a current build receipt |
| I1 | I1_verdict_ceiling | MECHANIZED | target mixed on a carrier fiber cannot factor |
| I2 | witness_fabrication_indistinguishable | MECHANIZED | source declaration in 21_carrier_kernel_quotient.lean |
| I3 | I3_local_product_invariant | MECHANIZED | local-product fiber invariance |
| I4 | I4_green_mixed_forces_negative_defect | MECHANIZED | mixed green fiber yields NGD |
| I5 | I5_green_mixed_strict_pass_gap | MECHANIZED | finite two-record gap |
| I6 | I6_no_downstream_refinement | MECHANIZED | equality preserved by post-composition |
| I7a | I7a_diagnostic_pair_factors_when_Eg_invariant | MECHANIZED | the diagnostic pair factors under global-evaluator invariance |
| I7b | I7b_Eg_no_factor_through_packet_quotient_of_mixed | MECHANIZED | the global evaluator alone cannot factor across a mixed fiber |

## Source modules

The root declarations import the supporting modules 01 through 22, including
03b_product_of_sums.lean and 03c_g1_set_isomorphism.lean. Each supporting theorem
is visible through the nested default target. The release check is:

    lake build

The source files contain print-axioms commands for the load-bearing
declarations. A release receipt must record their live output; this map does
not substitute a historical count.

```

## `atlas/archive/100_lggr/010_lggr_i_evaluated_path_kernels/docs/mutation_audit.md`

- original: `atlas/archive/100_lggr/010_lggr_i_evaluated_path_kernels/docs/mutation_audit.md`
- sha256: `e7f43f9bc9b5150f6b2ec6f2ca2bdaf194fdf1134e23b00e8eeeb09d77e56fce`
- words: 292

```markdown
# Mutation and falsifier audit

Version 1.2.4 — 2026-10-15

The tests do more than replay successful examples. They first inject an invalid
or misleading case, assert that the implementation catches or exposes it, and
then rerun the corrected case.

| Fault family | Injected break | Expected observation | Recovery |
|---|---|---|---|
| evaluator input | verdict outside \(\{0,1\}\) | ValueError | binary verdict accepted |
| segment input | negative cost, risk, or action | ValueError | non-negative value accepted |
| proposal input | zero, negative, non-finite, or above-one probability | ValueError | probability in \((0,1]\) accepted |
| composition | segment endpoints do not match | ValueError | matching boundary composes |
| boundary slice | missing or undeclared Cartesian segment | G1 validation fails with a diagnostic | complete declared slice validates |
| cancellation | one NGD and one PGD | signed residual is zero while EGD is positive | pointwise counts expose both defects |
| mode selection | unknown kernel or residual mode | ValueError | one of the three documented modes runs |
| sample identity | tampered rate or count | invariant assertion fails | recomputed metric passes |
| expert model | mismatched dimensions or empty joint support | ValueError | normalized compatible input runs |
| detector warning | constant, vacuous, or sample-agreeing evaluators | warning status is present | non-degenerate observed sample avoids the listed warning |

The relevant tests are:

- code/tests/test_invasive_injections.py
- code/tests/test_epk_core.py
- code/tests/test_epk_v121_regressions.py
- code/tests/test_notebooks.py

Release command:

    python -m pytest -n 8 code/tests --cov=epk_core \
      --cov=generate_figures --cov=run_notebook --cov-branch \
      --cov-report=term-missing --cov-fail-under=95

A passing mutation test establishes that a named injected fault is caught. It
does not estimate the frequency of that fault outside the test fixture.

```

## `atlas/archive/100_lggr/010_lggr_i_evaluated_path_kernels/docs/nonclaims.md`

- original: `atlas/archive/100_lggr/010_lggr_i_evaluated_path_kernels/docs/nonclaims.md`
- sha256: `d287f7c2e779171e9dcf410d82db1d57d22f4cb812e708fae8d841136ee0719e`
- words: 67

```markdown
# Scope

This paper establishes identities in a finite model with declared evaluators. It
does not show that those evaluators measure semantic correctness, estimate the
prevalence of the defect in deployed language-model systems, certify an agent
or workflow, or give the path weights a physical or quantum interpretation.
A zero signed residual may also hide cancellation, so it is not a substitute
for the pointwise defect counts.

```

## `atlas/archive/100_lggr/010_lggr_i_evaluated_path_kernels/docs/quick_start.md`

- original: `atlas/archive/100_lggr/010_lggr_i_evaluated_path_kernels/docs/quick_start.md`
- sha256: `415ea5b77650cbcbc20185e17c5f4e85777a5cffaef48d8946ba55de776b89fe`
- words: 140

```markdown
# Quick start

Version 1.2.4 — 2026-10-15

From the paper directory:

    uv run --isolated --frozen --extra dev python -m pytest -n 8 \
      code/tests --cov=epk_core \
      --cov=generate_figures --cov=run_notebook --cov-branch \
      --cov-report=term-missing

`verify_deposit.py` enforces the 95% statement and branch floors separately
for every production module and for their aggregate.

Compute the five-trace example:

    from epk_core import EPKMetrics, make_five_trace_phone_test
    report = EPKMetrics.compute(make_five_trace_phone_test())
    print(report.lpr, report.gpr, report.mean_delta_e)

The output is 0.60, 0.20, and -0.40.

Generate the figures:

    python code/generate_figures.py

Execute the public entry and falsification notebooks:

    python code/run_notebook.py

Execute all eight supplemental lessons through the tested harness:

    python -m pytest -n 8 code/tests/test_notebooks.py

Build the finite Lean development:

    cd lean4
    lake build

Create the dated archive only after all files are final:

    python scripts/capture_axiom_report.py
    python scripts/build_paper_artifacts.py
    python scripts/regen_sha256sums.py
    uv run --isolated --frozen --extra dev python verify_deposit.py --lean
    python scripts/build_deposit_zip.py

The final path is
`dist/lggr_i_evaluated_path_kernels_2026-10-15.zip`.

```

## `atlas/archive/100_lggr/010_lggr_i_evaluated_path_kernels/docs/references.md`

- original: `atlas/archive/100_lggr/010_lggr_i_evaluated_path_kernels/docs/references.md`
- sha256: `1fb9a795c29f75817ecca0b2ebf4b8c91773d34dfed3cc40f16d5aa7370fcbb9`
- words: 251

```markdown
# References

Checked for the 2026-10-15 republication against the linked primary record.

## Agent evaluation

- Carlos E. Jimenez, John Yang, Alexander Wettig, Shunyu Yao, Kexin Pei,
  Ofir Press, and Karthik Narasimhan. “SWE-bench: Can Language Models Resolve
  Real-World GitHub Issues?” arXiv:2310.06770 (2023).
  <https://arxiv.org/abs/2310.06770>
- Shunyu Yao, Noah Shinn, Pedram Razavi, and Karthik Narasimhan.
  “tau-bench: A Benchmark for Tool-Agent-User Interaction in Real-World
  Domains.” arXiv:2406.12045 (2024).
  <https://arxiv.org/abs/2406.12045>
- Tianbao Xie et al. “OSWorld: Benchmarking Multimodal Agents for Open-Ended
  Tasks in Real Computer Environments.” arXiv:2404.07972 (2024).
  <https://arxiv.org/abs/2404.07972>
- Shuyan Zhou et al. “WebArena: A Realistic Web Environment for Building
  Autonomous Agents.” arXiv:2307.13854 (2023).
  <https://arxiv.org/abs/2307.13854>
- Xiao Liu et al. “AgentBench: Evaluating LLMs as Agents.”
  arXiv:2308.03688 (2023). <https://arxiv.org/abs/2308.03688>

These benchmarks motivate possible testbeds. None of them is presented as
already measuring the evaluator gluing defect.

## Expert aggregation

- Robert A. Jacobs, Michael I. Jordan, Steven J. Nowlan, and Geoffrey E.
  Hinton. “Adaptive Mixtures of Local Experts.” Neural Computation 3(1),
  79–87 (1991). <https://doi.org/10.1162/neco.1991.3.1.79>
- Geoffrey E. Hinton. “Training Products of Experts by Minimizing Contrastive
  Divergence.” Neural Computation 14(8), 1771–1800 (2002).
  <https://doi.org/10.1162/089976602760128018>

## Adjacent gluing language

- Jakob Hansen and Robert Ghrist. “Toward a Spectral Theory of Cellular
  Sheaves.” Journal of Applied and Computational Topology 3, 315–358 (2019).
  <https://doi.org/10.1007/s41468-019-00038-7>

The cellular-sheaf reference is adjacent mathematical language only. This
paper does not construct a sheaf cohomology class.

## Historical source

The frozen mechanical receipt is the git tag
`sealed-derivation-v1`, commit `3100c4e`, cut
2026-08-17. The tag is cited for its recorded command results, not as a
mathematical verdict.

```

## `atlas/archive/100_lggr/010_lggr_i_evaluated_path_kernels/jupyter_notebooks/00_how_to_read_this_series.ipynb`

- original: `atlas/archive/100_lggr/010_lggr_i_evaluated_path_kernels/jupyter_notebooks/00_how_to_read_this_series.ipynb`
- sha256: `499af69cc96c68d24c22568598a9bdf5944573dce0edcceda2e2eee5b50d27c8`
- words: 550

```text
{
 "cells": [
  {
   "cell_type": "markdown",
   "id": "enter-title",
   "metadata": {},
   "source": [
    "# Enter the finite calculus\n",
    "\n",
    "Start with three yes/no results for one two-stage trace: the first local check, the second local check, and the end-to-end check. This lesson computes their mismatch, then shows the exact hypothesis needed to sum over an intermediate boundary.\n",
    "\n",
    "![Finite defect diagnostics](../public_export/figure_lggr_phase_boundary.png)"
   ]
  },
  {
   "cell_type": "markdown",
   "id": "enter-intuition",
   "metadata": {},
   "source": [
    "## One trace, one defect\n",
    "\n",
    "For local verdicts $E_1,E_2$ and global verdict $E_g$, set\n",
    "\n",
    "$$L=E_1E_2, \\qquad \\Delta_E=E_g-L.$$\n",
    "\n",
    "The value $-1$ is the local-green/global-red case: both stages pass, but the complete trace fails. The five-row fixture below is exact finite data, not a population estimate."
   ]
  },
  {
   "cell_type": "code",
   "execution_count": null,
   "id": "enter-fixture",
   "metadata": {},
   "outputs": [],
   "source": [
    "from epk_nb import import_epk, widgets_available\n",
    "import matplotlib.pyplot as plt\n",
    "\n",
    "epk = import_epk()\n",
    "HAS_WIDGETS = widgets_available()\n",
    "sample = epk.make_five_trace_phone_test()\n",
    "report = epk.EPKMetrics.compute(sample)\n",
    "summary = {\n",
    "    'LPR': report.lpr,\n",
    "    'GPR': report.gpr,\n",
    "    'mean Delta_E': report.mean_delta_e,\n",
    "    'NGD': report.ngd_all,\n",
    "    'EGD': report.egd,\n",
    "}\n",
    "print(summary)\n",
    "assert summary == {'LPR': 0.6, 'GPR': 0.2, 'mean Delta_E': -0.4, 'NGD': 0.4, 'EGD': 0.4}\n",
    "fig, ax = plt.subplots(figsize=(7, 3))\n",
    "ax.bar(list(summary), list(summary.values()), color=['#4c78a8', '#f58518', '#e45756', '#b279a2', '#72b7b2'])\n",
    "ax.axhline(0, color='black', linewidth=0.8)\n",
    "ax.set_ylim(-0.5, 0.7)\n",
    "ax.set_ylabel('finite sample value')\n",
    "ax.set_title('Five-trace diagnostic fixture')\n",
    "plt.show()"
   ]
  },
  {
   "cell_type": "markdown",
   "id": "enter-composition",
   "metadata": {},
   "source": [
    "## What exact composition assumes\n",
    "\n",
    "G1 is a two-sided correspondence, not merely a way to split paths already observed:\n",
    "\n",
    "$$\\Omega(a,c) \\cong \\bigsqcup_{b\\in\\mathsf B} \\bigl(\\Omega(b,c)\\times\\Omega(a,b)\\bigr).$$\n",
    "\n",
    "Every global path has one compatible segment pair, and every compatible pair produces one global path. With multiplicative weights (G2) and factored evaluators (G3), the evaluated kernel composes. Without G3, the exact residual is\n",
    "\n",
    "$$Z_E(c\\mid a)=\\sum_{b\\in\\mathsf B}Z_{E_2}(c\\mid b)Z_{E_1}(b\\mid a)+R_E(c,a).$$"
   ]
  },
  {
   "cell_type": "code",
   "execution_count": null,
   "id": "enter-bijection",
   "metadata": {},
   "outputs": [],
   "source": [
    "a, b, c = map(epk.State, ['a', 'b', 'c'])\n",
    "left = [epk.TrajectorySegment(a, b, ('draft',)), epk.TrajectorySegment(a, b, ('revise',))]\n",
    "right = [epk.TrajectorySegment(b, c, ('check',))]\n",
    "global_paths = [epk.ComposedTrajectory(l, r) for l in left for r in right]\n",
    "valid, violations = epk.BoundarySlice({b}).validate_unique_decomposition(\n",
    "    global_paths, left_segments=left, right_segments=right\n",
    ")\n",
    "print({'G1': valid, 'global paths': len(global_paths), 'compatible pairs': len(left) * len(right)})\n",
    "assert valid and not violations"
   ]
  },
  {
   "cell_type": "markdown",
   "id": "enter-widget-text",
   "metadata": {},
   "source": [
    "## Change the end-to-end verdict\n",
    "\n",
    "The control changes only $E_g$. Notice that local evidence stays fixed while the defect changes. In a headless run the same calculation uses $E_g=0$."
   ]
  },
  {
   "cell_type": "code",
   "execution_count": null,
   "id": "enter-widget",
   "metadata": {},
   "outputs": [],
   "source": [
    "def show_defect(global_pass: bool) -> None:\n",
    "    trace = epk.EvaluatorVerdictTriple(1, 1, int(global_pass))\n",
    "    print({'local product': trace.local_product, 'global verdict': trace.eg, 'Delta_E': trace.delta_eval})\n",
    "\n",
    "if HAS_WIDGETS:\n",
    "    import ipywidgets as widgets\n",
    "    from IPython.display import display\n",
    "    display(widgets.interactive(show_defect, global_pass=widgets.Checkbox(value=False, description='global pass')))\n",
    "else:\n",
    "    show_defect(False)"
   ]
  },
  {
   "cell_type": "markdown",
   "id": "enter-checkpoint",
   "metadata": {},
   "source": [
    "## Checkpoint\n",
    "\n",
    "Change one row of the fixture from $(1,1,0)$ to $(1,1,1)$ and predict LPR, GPR, NGD, and the signed mean before rerunning it. Then read manuscript Sections 2–4. The matching Lean entry points are `B1_local_green_global_red_witness`, `C1c_g1_set_isomorphism`, and `D2_defect_corrected_kernel_identity`. The computations illustrate finite records; they do not establish a benchmark result."
   ]
  }
 ],
 "metadata": {
  "kernelspec": {
   "display_name": "Python 3",
   "language": "python",
   "name": "python3"
  },
  "language_info": {
   "name": "python"
  }
 },
 "nbformat": 4,
 "nbformat_minor": 5
}

```

## `atlas/archive/100_lggr/010_lggr_i_evaluated_path_kernels/jupyter_notebooks/01_the_five_trace_phone_test.ipynb`

- original: `atlas/archive/100_lggr/010_lggr_i_evaluated_path_kernels/jupyter_notebooks/01_the_five_trace_phone_test.ipynb`
- sha256: `b4b97bfa2308818523646b8f24027810bf9cf4f2182ce53c19af78d8644abc03`
- words: 2411

```text
{
 "cells": [
  {
   "cell_type": "markdown",
   "id": "731b3be8",
   "metadata": {},
   "source": [
    "# 01 — The Five-Trace Phone Test\n",
    "## Why Local Pass $\\neq$ Global Pass: A Hand-Calculated Introduction\n",
    "\n",
    "**Series:** `001_finite_obstruction_calculus` / `012_lggr_i_evaluated_path_kernels`  \n",
    "**Author:** Jeremy H. Carroll  \n",
    "**Status:** Living Educational Supplement  \n",
    "**Anchor Tag:** `sealed-derivation-v1` (`3100c4e`, cut 2026-08-17)\n",
    "\n",
    "---\n",
    "\n",
    "> ### **Claim-Typing Legend**\n",
    "> - **[Pinned]**: Verified directly by executable Python functions in `code/epk_core.py` and passing test suites.\n",
    "> - **[Proved]**: Mechanized in Lean 4 under `PaperAE004` (reported kernel axioms: `propext`, `Classical.choice`, `Quot.sound` or axiom-free).\n",
    "> - **[Declared]**: An operational definition, architectural parameter, or illustrative teaching model chosen by the author.\n",
    "> - **[Open]**: A mathematical or empirical question not discharged in this package.\n"
   ]
  },
  {
   "cell_type": "code",
   "execution_count": null,
   "id": "a05d9183",
   "metadata": {
    "execution": {
     "iopub.execute_input": "2026-09-12T01:39:32.244318Z",
     "iopub.status.busy": "2026-09-12T01:39:32.243711Z",
     "iopub.status.idle": "2026-09-12T01:39:33.144157Z",
     "shell.execute_reply": "2026-09-12T01:39:33.142954Z"
    }
   },
   "outputs": [],
   "source": [
    "from pathlib import Path\n",
    "import sys\n",
    "import numpy as np\n",
    "import pandas as pd\n",
    "import matplotlib.pyplot as plt\n",
    "from IPython.display import display, HTML, Markdown\n",
    "\n",
    "nb_dir = Path.cwd().resolve()\n",
    "if (nb_dir / \"epk_nb.py\").is_file():\n",
    "    sys.path.insert(0, str(nb_dir))\n",
    "elif (nb_dir / \"jupyter_notebooks\" / \"epk_nb.py\").is_file():\n",
    "    sys.path.insert(0, str(nb_dir / \"jupyter_notebooks\"))\n",
    "from epk_nb import import_epk, widgets_available\n",
    "\n",
    "epk = import_epk()\n",
    "HAS_WIDGETS = widgets_available()\n",
    "\n",
    "from epk_core import *  # shipped names; notebooks must not reimplement the engine\n",
    "\n",
    "print(\"Python ready.\")\n",
    "print(\"epk_core imported from shipped code/ (filesystem path omitted).\")\n",
    "print(\"HAS_WIDGETS =\", HAS_WIDGETS)\n"
   ]
  },
  {
   "cell_type": "code",
   "execution_count": null,
   "id": "524bfea7",
   "metadata": {},
   "outputs": [],
   "source": [
    "def explain_delta(e1, e2, eg):\n",
    "    d = calculate_evaluator_defect(int(e1), int(e2), int(eg))\n",
    "    kind = {\n",
    "        -1: \"NGD — local steps green, composed task red\",\n",
    "        0: \"ZDR — local product agrees with global\",\n",
    "        1: \"PGD — local product red, global green\",\n",
    "    }[d]\n",
    "    print(f\"E1={int(e1)}  E2={int(e2)}  Eg={int(eg)}  =>  Delta_E={d}  ({kind})\")\n",
    "    return d\n",
    "\n",
    "if HAS_WIDGETS:\n",
    "    import ipywidgets as widgets\n",
    "    from IPython.display import display\n",
    "    print(\"Interactive: flip local and global verdicts. Headless runs skip this widget.\")\n",
    "    widgets.interact(explain_delta, e1=[0, 1], e2=[0, 1], eg=[0, 1])\n",
    "else:\n",
    "    print(\"Headless fallback — every Boolean triple:\")\n",
    "    for e1 in (0, 1):\n",
    "        for e2 in (0, 1):\n",
    "            for eg in (0, 1):\n",
    "                explain_delta(e1, e2, eg)\n"
   ]
  },
  {
   "cell_type": "markdown",
   "id": "8dedc808",
   "metadata": {},
   "source": [
    "## 1. The Real-World Intuition\n",
    "\n",
    "Imagine you have a software pipeline powered by two cooperating LLM agents:\n",
    "\n",
    "- **Stage 1 (Agent 1):** Generates a SQL migration script.  \n",
    "  - *Local Validator $E_1$:* Checks if the SQL has valid syntax and compiles against the database schema.  \n",
    "- **Stage 2 (Agent 2):** Generates a backend Python function calling the database.  \n",
    "  - *Local Validator $E_2$:* Checks if the Python code has valid syntax and passes type checking.  \n",
    "- **Integration Test $E_g$:** Deploys both changes to a staging environment and executes an end-to-end API query.\n",
    "\n",
    "### The Stealth Failure\n",
    "Suppose Agent 1 renames a database column from `user_id` to `account_id` (valid SQL, $E_1 = 1$).  \n",
    "Agent 2 writes code that queries `user_id` (valid Python syntax, $E_2 = 1$).  \n",
    "Both local checkers report **`GREEN`** ($E_1 = 1$ and $E_2 = 1$).  \n",
    "When the integration test runs, the query fails with `ColumnNotFound`! **`RED`** ($E_g = 0$).\n",
    "\n",
    "This is the canonical failure mode:\n",
    "$$E_1 = 1, \\quad E_2 = 1, \\quad E_g = 0$$\n",
    "\n",
    "### The Evaluator Gluing Defect ($\\Delta_E$)\n",
    "To measure this failure mathematically, we define the **Evaluator Gluing Defect**:\n",
    "$$\\Delta_E = E_g - (E_1 \\cdot E_2)$$\n",
    "\n",
    "In our stealth failure:\n",
    "$$\\Delta_E = 0 - (1 \\cdot 1) = -1$$\n",
    "\n",
    "A defect of **$-1$** is called a **Negative Gluing Defect (NGD)**. It means the local validators overpromised success: they claimed green, but the real task was red!\n"
   ]
  },
  {
   "cell_type": "markdown",
   "id": "f591c2ef",
   "metadata": {},
   "source": [
    "## 2. The Canonical Five-Trace Phone Test (§2.2)\n",
    "\n",
    "In Section 2.2 of the paper, we present the **Five-Trace Phone Test**: the simplest possible sample that exhibits evaluator non-compositionality. \n",
    "\n",
    "Let's calculate $\\\\Delta_E$ by hand for each of the 5 traces:\n",
    "\n",
    "| Trace ID | $E_1$ (Stage 1) | $E_2$ (Stage 2) | Local Product ($E_1 E_2$) | $E_g$ (Integration) | $\\\\Delta_E = E_g - E_1 E_2$ | Defect Category |\n",
    "| :---: | :---: | :---: | :---: | :---: | :---: | :--- |\n",
    "| **1** | $1$ (Pass) | $1$ (Pass) | $1 \\\\times 1 = 1$ | $1$ (Pass) | $1 - 1 = 0$ | **ZDR** (Aligned Pass) |\n",
    "| **2** | $1$ (Pass) | $1$ (Pass) | $1 \\\\times 1 = 1$ | $0$ (Fail) | $0 - 1 = -1$ | **NGD** (Local Green, Global Red) |\n",
    "| **3** | $1$ (Pass) | $1$ (Pass) | $1 \\\\times 1 = 1$ | $0$ (Fail) | $0 - 1 = -1$ | **NGD** (Local Green, Global Red) |\n",
    "| **4** | $1$ (Pass) | $0$ (Fail) | $1 \\\\times 0 = 0$ | $0$ (Fail) | $0 - 0 = 0$ | **ZDR** (Aligned Failure) |\n",
    "| **5** | $0$ (Fail) | $1$ (Pass) | $0 \\\\times 1 = 0$ | $0$ (Fail) | $0 - 0 = 0$ | **ZDR** (Aligned Failure) |\n",
    "\n",
    "Notice:\n",
    "- In Traces 4 and 5, at least one local step failed, so the local product $E_1 E_2 = 0$. The global test also failed ($E_g = 0$). So local and global agree ($\\Delta_E = 0$).\n",
    "- Traces 2 and 3 are the culprits: both local steps passed, but global failed ($\\Delta_E = -1$).\n"
   ]
  },
  {
   "cell_type": "markdown",
   "id": "bbd1b6f5",
   "metadata": {},
   "source": [
    "## 3. Summary Statistics: Hand Calculation\n",
    "\n",
    "Now let's compute the sample-level rates across the $N = 5$ traces:\n",
    "\n",
    "1. **Local Pass Rate (LPR):** How often do both local validators pass?\n",
    "   $$\\mathrm{LPR} = \\frac{1 + 1 + 1 + 0 + 0}{5} = \\frac{3}{5} = 0.60 \\quad (60\\%)$$\n",
    "\n",
    "2. **Global Pass Rate (GPR):** How often does the actual task succeed?\n",
    "   $$\\mathrm{GPR} = \\frac{1 + 0 + 0 + 0 + 0}{5} = \\frac{1}{5} = 0.20 \\quad (20\\%)$$\n",
    "\n",
    "3. **Mean Defect ($\\bar{\\Delta}_E$):** What is the average value of $\\Delta_E$?\n",
    "   $$\\bar{\\Delta}_E = \\frac{0 + (-1) + (-1) + 0 + 0}{5} = \\frac{-2}{5} = -0.40$$\n",
    "\n",
    "4. **Defect Distribution Rates:**\n",
    "   - **Negative Gluing Defect (NGD) Rate:** Fraction with $\\Delta_E = -1$:  \n",
    "     $$\\mathrm{NGD} = \\frac{2}{5} = 0.40 \\quad (40\\%)$$\n",
    "   - **Positive Gluing Defect (PGD) Rate:** Fraction with $\\Delta_E = +1$:  \n",
    "     $$\\mathrm{PGD} = \\frac{0}{5} = 0.00 \\quad (0\\%)$$\n",
    "   - **Zero Defect Residual (ZDR) Rate:** Fraction with $\\Delta_E = 0$:  \n",
    "     $$\\mathrm{ZDR} = \\frac{3}{5} = 0.60 \\quad (60\\%)$$\n"
   ]
  },
  {
   "cell_type": "code",
   "execution_count": null,
   "id": "14003b9b",
   "metadata": {
    "execution": {
     "iopub.execute_input": "2026-09-12T01:39:33.147454Z",
     "iopub.status.busy": "2026-09-12T01:39:33.146899Z",
     "iopub.status.idle": "2026-09-12T01:39:33.156997Z",
     "shell.execute_reply": "2026-09-12T01:39:33.155251Z"
    }
   },
   "outputs": [],
   "source": [
    "# Load the canonical five-trace fixture from epk_core\n",
    "phone_traces = make_five_trace_phone_test()\n",
    "\n",
    "# Compute metrics using the production engine\n",
    "metrics = EPKMetrics.compute(phone_traces)\n",
    "\n",
    "print(\"=== FIVE-TRACE PHONE TEST METRICS ===\")\n",
    "print(f\"Sample Size (N)             : {metrics.sample_size}\")\n",
    "print(f\"Local Pass Rate (LPR)       : {metrics.lpr:.2f} (Hand calculated: 0.60)\")\n",
    "print(f\"Global Pass Rate (GPR)      : {metrics.gpr:.2f} (Hand calculated: 0.20)\")\n",
    "print(f\"Mean Defect (bar(Delta)_E)   : {metrics.mean_delta_e:.2f} (Hand calculated: -0.40)\")\n",
    "print(f\"Negative Defect Rate (NGD)  : {metrics.ngd_all:.2f} (Hand calculated: 0.40)\")\n",
    "print(f\"Positive Defect Rate (PGD)  : {metrics.pgd:.2f} (Hand calculated: 0.00)\")\n",
    "print(f\"Zero Defect Rate (ZDR)      : {metrics.zdr:.2f} (Hand calculated: 0.60)\")\n",
    "\n",
    "# Verify exact machine equality\n",
    "assert metrics.lpr == 0.60\n",
    "assert metrics.gpr == 0.20\n",
    "assert metrics.mean_delta_e == -0.40\n",
    "assert metrics.ngd_all == 0.40\n",
    "assert metrics.pgd == 0.00\n",
    "assert metrics.zdr == 0.60\n",
    "print(\"\\n[SUCCESS] Production engine matches hand calculations to machine precision!\")\n"
   ]
  },
  {
   "cell_type": "markdown",
   "id": "737c0b8b",
   "metadata": {},
   "source": [
    "## 4. The Five Sample Balance Identities\n",
    "\n",
    "Because $\\Delta_E = E_g - E_1 E_2$ is an exact algebraic definition on finite counts, five exact identities hold on **any** sample of traces, regardless of sample size or distribution:\n",
    "\n",
    "1. **Pass-Rate Gap Identity:**\n",
    "   $$\\mathrm{GPR} - \\mathrm{LPR} = \\bar{\\Delta}_E$$\n",
    "   *Check:* $0.20 - 0.60 = -0.40$. The local dashboard overestimates true integration success by exactly the mean defect!\n",
    "\n",
    "2. **Trichotomy Normal Form:**\n",
    "   $$\\mathrm{NGD} + \\mathrm{PGD} + \\mathrm{ZDR} = 1$$\n",
    "   *Check:* $0.40 + 0.00 + 0.60 = 1.00$. Every trace falls into exactly one of the three defect categories.\n",
    "\n",
    "3. **Signed Defect Balance:**\n",
    "   $$\\bar{\\Delta}_E = \\mathrm{PGD} - \\mathrm{NGD}$$\n",
    "   *Check:* $0.00 - 0.40 = -0.40$. The mean defect is simply the difference between positive and negative defect frequencies.\n",
    "\n",
    "4. **Count Difference:**\n",
    "   $$\\mathrm{Count}(\\Delta_E = +1) - \\mathrm{Count}(\\Delta_E = -1) = N \\cdot \\bar{\\Delta}_E$$\n",
    "   *Check:* $0 - 2 = 5 \\times (-0.40) = -2$.\n",
    "\n",
    "5. **Count-Gap Identity:**\n",
    "   $$N_{\\mathrm{global}} - N_{\\mathrm{local}} = N_\\Delta \\quad \\text{where} \\quad N_\\Delta = \\sum_{i=1}^N \\Delta_{E,i}$$\n",
    "   *Check:* $1 - 3 = -2$.\n"
   ]
  },
  {
   "cell_type": "code",
   "execution_count": null,
   "id": "4c6e225c",
   "metadata": {
    "execution": {
     "iopub.execute_input": "2026-09-12T01:39:33.159909Z",
     "iopub.status.busy": "2026-09-12T01:39:33.159477Z",
     "iopub.status.idle": "2026-09-12T01:39:33.166472Z",
     "shell.execute_reply": "2026-09-12T01:39:33.165542Z"
    }
   },
   "outputs": [],
   "source": [
    "# Verification of the 5 Exact Identities in code\n",
    "id1_diff = (metrics.gpr - metrics.lpr) - metrics.mean_delta_e\n",
    "id2_sum = (metrics.ngd_all + metrics.pgd + metrics.zdr) - 1.0\n",
    "id3_diff = (metrics.pgd - metrics.ngd_all) - metrics.mean_delta_e\n",
    "id4_diff = (metrics.pgd_count - metrics.ngd_count) - (metrics.sample_size * metrics.mean_delta_e)\n",
    "id5_diff = (metrics.global_pass_count - metrics.local_pass_count) - metrics.delta_sum\n",
    "\n",
    "print(\"=== IDENTITY VERIFICATION RECEIPTS ===\")\n",
    "print(f\"Identity 1 (GPR - LPR == bar(Delta)): error = {abs(id1_diff):.1e}\")\n",
    "print(f\"Identity 2 (NGD + PGD + ZDR == 1.0) : error = {abs(id2_sum):.1e}\")\n",
    "print(f\"Identity 3 (bar(Delta) == PGD - NGD): error = {abs(id3_diff):.1e}\")\n",
    "print(f\"Identity 4 (Count+ - Count- == N*bar): error = {abs(id4_diff):.1e}\")\n",
    "print(f\"Identity 5 (N_glob - N_loc == N_del): error = {abs(id5_diff):.1e}\")\n",
    "\n",
    "assert abs(id1_diff) < 1e-15\n",
    "assert abs(id2_sum) < 1e-15\n",
    "assert abs(id3_diff) < 1e-15\n",
    "assert abs(id4_diff) < 1e-15\n",
    "assert abs(id5_diff) == 0\n",
    "print(\"\\n[FIXTURE-VERIFIED] All five sample balance identities hold identically on this sample!\")\n"
   ]
  },
  {
   "cell_type": "code",
   "execution_count": null,
   "id": "27187266",
   "metadata": {
    "execution": {
     "iopub.execute_input": "2026-09-12T01:39:33.170242Z",
     "iopub.status.busy": "2026-09-12T01:39:33.169385Z",
     "iopub.status.idle": "2026-09-12T01:39:33.377248Z",
     "shell.execute_reply": "2026-09-12T01:39:33.376144Z"
    }
   },
   "outputs": [],
   "source": [
    "# Visualizing the 5-Trace Breakdown\n",
    "fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(11, 4.5), dpi=120)\n",
    "\n",
    "# Panel A: Pass Rates\n",
    "categories = ['Local Pass Rate (LPR)', 'Global Pass Rate (GPR)']\n",
    "rates = [metrics.lpr, metrics.gpr]\n",
    "colors = ['#2b5c8f', '#d95f02']\n",
    "\n",
    "bars = ax1.bar(categories, rates, color=colors, width=0.5, edgecolor='black', alpha=0.85)\n",
    "ax1.set_ylim(0, 1.0)\n",
    "ax1.set_ylabel(\"Rate\", fontsize=11, fontweight='bold')\n",
    "ax1.set_title(\"(a) The Overestimation Gap (GPR - LPR = -0.40)\", fontsize=11, fontweight='bold')\n",
    "ax1.grid(axis='y', linestyle='--', alpha=0.7)\n",
    "\n",
    "# Add value labels\n",
    "for bar in bars:\n",
    "    yval = bar.get_height()\n",
    "    ax1.text(bar.get_x() + bar.get_width()/2, yval + 0.03, f\"{yval:.1%}\", ha='center', va='bottom', fontweight='bold')\n",
    "\n",
    "# Panel B: Defect Trichotomy Distribution\n",
    "defect_labels = ['ZDR (Delta = 0)', 'NGD (Delta = -1)', 'PGD (Delta = +1)']\n",
    "defect_counts = [metrics.zdr_count, metrics.ngd_count, metrics.pgd_count]\n",
    "pie_colors = ['#4daf4a', '#e41a1c', '#377eb8']\n",
    "\n",
    "ax2.pie(\n",
    "    defect_counts,\n",
    "    labels=defect_labels,\n",
    "    autopct='%1.0f%%',\n",
    "    colors=pie_colors,\n",
    "    startangle=140,\n",
    "    wedgeprops={'edgecolor': 'black', 'linewidth': 1.2}\n",
    ")\n",
    "ax2.set_title(\"(b) Defect Partition (NGD=40%, ZDR=60%, PGD=0%)\", fontsize=11, fontweight='bold')\n",
    "\n",
    "plt.tight_layout()\n",
    "plt.show()\n"
   ]
  },
  {
   "cell_type": "markdown",
   "id": "d4bbbb9d",
   "metadata": {},
   "source": [
    "## 5. Mandatory Claim Hygiene: CAN-Show vs CANNOT-Show\n",
    "\n",
    "To maintain strict epistemic integrity:\n",
    "\n",
    "### What this model CAN show:\n",
    "- Shows that localized validator pass ($E_1 = 1, E_2 = 1$) does **not** logically or arithmetically imply global task success ($E_g = 1$).\n",
    "- Shows that the Evaluator Gluing Defect $\\Delta_E = E_g - E_1 E_2$ exactly measures the difference between local and global evaluations.\n",
    "- Shows that the five sample balance identities hold unconditionally for any discrete evaluation traces.\n",
    "\n",
    "### What this model CANNOT show:\n",
    "- Does **not** show that all AI failures are evaluator defects (agents also fail from bad prompts, context truncation, or execution timeouts).\n",
    "- Does **not** claim to be an empirical benchmark on real LLMs (this is a minimal illustrative mathematical fixture).\n",
    "- Does **not** provide a guarantee that a system with $\\Delta_E = 0$ is bug-free (a constant evaluator that always outputs $0$ or always outputs $1$ also produces $\\Delta_E = 0$, but is completely useless!).\n"
   ]
  },
  {
   "cell_type": "markdown",
   "id": "92e12609",
   "metadata": {},
   "source": [
    "## 6. Student Exercises\n",
    "\n",
    "Test your understanding with these two micro-exercises.\n",
    "\n",
    "### Exercise 1: Dynamic Recovery\n",
    "Suppose an automated retry mechanism is added to our pipeline so that **Trace 2** succeeds at the integration level ($E_g = 1$).\n",
    "1. What are the new values of $E_1, E_2, E_g$ for Trace 2?\n",
    "2. What is the new $\\Delta_E$ for Trace 2?\n",
    "3. What are the new sample $\\mathrm{LPR}, \\mathrm{GPR},$ and $\\bar{\\Delta}_E$?\n",
    "\n",
    "<details>\n",
    "<summary><b>Click to see the solution for Exercise 1</b></summary>\n",
    "\n",
    "1. $E_1 = 1, E_2 = 1, E_g = 1$.\n",
    "2. $\\Delta_E = E_g - E_1 E_2 = 1 - (1 \\times 1) = 0$ (The defect disappears and becomes ZDR!).\n",
    "3. New values:\n",
    "   - $\\mathrm{LPR} = 3/5 = 0.60$ (unchanged).\n",
    "   - $\\mathrm{GPR} = 2/5 = 0.40$ (increased from 0.20 to 0.40).\n",
    "   - $\\bar{\\Delta}_E = \\mathrm{GPR} - \\mathrm{LPR} = 0.40 - 0.60 = -0.20$.\n",
    "   - $\\mathrm{NGD} = 1/5 = 0.20$ (reduced from 0.40 to 0.20).\n",
    "</details>\n",
    "\n",
    "### Exercise 2: Positive Gluing Defect (PGD)\n",
    "Can you create a trace where a local stage fails ($E_1 = 0$), but the overall task succeeds ($E_g = 1$)?\n",
    "What is $\\Delta_E$, and what real-world engineering pattern does this correspond to?\n",
    "\n",
    "<details>\n",
    "<summary><b>Click to see the solution for Exercise 2</b></summary>\n",
    "\n",
    "- Trace: $E_1 = 0, E_2 = 1, E_g = 1$.\n",
    "- Local product: $E_1 E_2 = 0 \\times 1 = 0$.\n",
    "- Defect: $\\Delta_E = E_g - E_1 E_2 = 1 - 0 = +1$ (**Positive Gluing Defect**).\n",
    "- Real-world meaning: **Dynamic Fallback or Error Recovery**. For example, Agent 1 failed to query a primary database ($E_1 = 0$), but the system caught the exception, routed the query to a cache or fallback service, and the user's request completed successfully ($E_g = 1$).\n",
    "</details>\n"
   ]
  },
  {
   "cell_type": "markdown",
   "id": "219a9f3c",
   "metadata": {},
   "source": [
    "---\n",
    "## Anchors & Provenance\n",
    "\n",
    "- **Paper Sections:** §2.1 (Definition and normal forms), §2.2 (Five-trace example), §2.3 (Exact sample identities), §5 (Finite sample identities).\n",
    "- **Claim Ledger IDs:** B1 (Counterexample), B2 (Five-Trace Phone Test), E1 (NGD/PGD/ZDR partition).\n",
    "- **Code Functions:** `epk_core.make_five_trace_phone_test()`, `epk_core.calculate_evaluator_defect()`, `epk_core.EPKMetrics.compute()`.\n",
    "- **Lean 4 Mechanization:**\n",
    "  - `PaperAE004.local_green_global_red_counterexample` in `lean4/01_local_green_counterexample.lean`\n",
    "  - `PaperAE004.phone_identity_global_minus_local` in `lean4/01_local_green_counterexample.lean`\n",
    "  - `PaperAE004.phone_negative_defect_count` in `lean4/01_local_green_counterexample.lean`\n",
    "- **Next Step:** Open [`02_the_evaluator_defect_trichotomy.ipynb`](02_the_evaluator_defect_trichotomy.ipynb) to explore why tracking only local and global pass rates hides critical failure modes.\n"
   ]
  }
 ],
 "metadata": {
  "language_info": {
   "codemirror_mode": {
    "name": "ipython",
    "version": 3
   },
   "file_extension": ".py",
   "mimetype": "text/x-python",
   "name": "python",
   "nbconvert_exporter": "python",
   "pygments_lexer": "ipython3",
   "version": "3.14.2"
  }
 },
 "nbformat": 4,
 "nbformat_minor": 5
}

```

## `atlas/archive/100_lggr/010_lggr_i_evaluated_path_kernels/jupyter_notebooks/02_the_evaluator_defect_trichotomy.ipynb`

- original: `atlas/archive/100_lggr/010_lggr_i_evaluated_path_kernels/jupyter_notebooks/02_the_evaluator_defect_trichotomy.ipynb`
- sha256: `cf40db46911f954ad53f4e09120f99474ec87079543cb13d95b5ddb6c0a2094b`
- words: 2113

```text
{
 "cells": [
  {
   "cell_type": "markdown",
   "id": "47dfc592",
   "metadata": {},
   "source": [
    "# 02 — The Evaluator Defect Trichotomy\n",
    "## Why Two-Rate Dashboards Lie and How Defect Partitions Uncover Truth\n",
    "\n",
    "**Series:** `001_finite_obstruction_calculus` / `012_lggr_i_evaluated_path_kernels`  \n",
    "**Author:** Jeremy H. Carroll  \n",
    "**Status:** Living Educational Supplement  \n",
    "**Anchor Tag:** `sealed-derivation-v1` (`3100c4e`, cut 2026-08-17)\n",
    "\n",
    "---\n",
    "\n",
    "> ### **Claim-Typing Legend**\n",
    "> - **[Pinned]**: Verified directly by executable Python functions in `code/epk_core.py` and passing test suites.\n",
    "> - **[Proved]**: Mechanized in Lean 4 under `PaperAE004` (reported kernel axioms: `propext`, `Classical.choice`, `Quot.sound` or axiom-free).\n",
    "> - **[Declared]**: An operational definition, architectural parameter, or illustrative teaching model chosen by the author.\n",
    "> - **[Open]**: A mathematical or empirical question not discharged in this package.\n"
   ]
  },
  {
   "cell_type": "code",
   "execution_count": null,
   "id": "65efd019",
   "metadata": {
    "execution": {
     "iopub.execute_input": "2026-09-12T01:39:35.257744Z",
     "iopub.status.busy": "2026-09-12T01:39:35.257425Z",
     "iopub.status.idle": "2026-09-12T01:39:35.979818Z",
     "shell.execute_reply": "2026-09-12T01:39:35.978359Z"
    }
   },
   "outputs": [],
   "source": [
    "from pathlib import Path\n",
    "import sys\n",
    "import numpy as np\n",
    "import pandas as pd\n",
    "import matplotlib.pyplot as plt\n",
    "from IPython.display import display, HTML, Markdown\n",
    "\n",
    "nb_dir = Path.cwd().resolve()\n",
    "if (nb_dir / \"epk_nb.py\").is_file():\n",
    "    sys.path.insert(0, str(nb_dir))\n",
    "elif (nb_dir / \"jupyter_notebooks\" / \"epk_nb.py\").is_file():\n",
    "    sys.path.insert(0, str(nb_dir / \"jupyter_notebooks\"))\n",
    "from epk_nb import import_epk, widgets_available\n",
    "\n",
    "epk = import_epk()\n",
    "HAS_WIDGETS = widgets_available()\n",
    "\n",
    "from epk_core import *  # shipped names; notebooks must not reimplement the engine\n",
    "\n",
    "print(\"Python ready.\")\n",
    "print(\"epk_core imported from shipped code/ (filesystem path omitted).\")\n",
    "print(\"HAS_WIDGETS =\", HAS_WIDGETS)\n"
   ]
  },
  {
   "cell_type": "code",
   "execution_count": null,
   "id": "860e2b21",
   "metadata": {},
   "outputs": [],
   "source": [
    "def explain_delta(e1, e2, eg):\n",
    "    d = calculate_evaluator_defect(int(e1), int(e2), int(eg))\n",
    "    kind = {\n",
    "        -1: \"NGD — local steps green, composed task red\",\n",
    "        0: \"ZDR — local product agrees with global\",\n",
    "        1: \"PGD — local product red, global green\",\n",
    "    }[d]\n",
    "    print(f\"E1={int(e1)}  E2={int(e2)}  Eg={int(eg)}  =>  Delta_E={d}  ({kind})\")\n",
    "    return d\n",
    "\n",
    "if HAS_WIDGETS:\n",
    "    import ipywidgets as widgets\n",
    "    from IPython.display import display\n",
    "    print(\"Interactive: flip local and global verdicts. Headless runs skip this widget.\")\n",
    "    widgets.interact(explain_delta, e1=[0, 1], e2=[0, 1], eg=[0, 1])\n",
    "else:\n",
    "    print(\"Headless fallback — every Boolean triple:\")\n",
    "    for e1 in (0, 1):\n",
    "        for e2 in (0, 1):\n",
    "            for eg in (0, 1):\n",
    "                explain_delta(e1, e2, eg)\n"
   ]
  },
  {
   "cell_type": "markdown",
   "id": "d8619452",
   "metadata": {},
   "source": [
    "## 1. The Three Semantic States of Verification\n",
    "\n",
    "In any multi-stage system with binary local checks ($E_1, E_2 \\in \\{0, 1\\}$) and a binary global check ($E_g \\in \\{0, 1\\}$), the Evaluator Gluing Defect can take **only three possible values**:\n",
    "$$\\Delta_E = E_g - E_1 E_2 \\in \\{-1, 0, +1\\}$$\n",
    "\n",
    "This mathematical partition is called the **Defect Trichotomy** (§1.5, §5):\n",
    "\n",
    "| Defect ($\\Delta_E$) | Name | Condition | Practical Real-World Meaning |\n",
    "| :---: | :--- | :--- | :--- |\n",
    "| **$-1$** | **Negative Gluing Defect (NGD)** | $E_1 E_2 = 1$ and $E_g = 0$ | **Local Green, Global Red.** Sub-agents passed every internal test, but their composed output failed integration. |\n",
    "| **$0$** | **Zero Defect Residual (ZDR)** | $E_g = E_1 E_2$ | **Aligned Evaluation.** Local tests accurately predicted integration (both passed $1=1$, or at least one failed $0=0$). |\n",
    "| **$+1$** | **Positive Gluing Defect (PGD)** | $E_1 E_2 = 0$ and $E_g = 1$ | **Dynamic Rescue / Error Tolerance.** A local sub-check failed, but runtime fallbacks, self-healing, or downstream agents fixed the problem! |\n",
    "\n",
    "Every single execution trace falls cleanly into exactly one of these three buckets.\n"
   ]
  },
  {
   "cell_type": "markdown",
   "id": "23a5952a",
   "metadata": {},
   "source": [
    "## 2. The Two-Rate Dashboard Fallacy (§1.5)\n",
    "\n",
    "Most AI engineering teams look at an executive dashboard that tracks two numbers:\n",
    "1. **Local Pass Rate (LPR):** How often do sub-agents pass their step checks?\n",
    "2. **Global Pass Rate (GPR):** How often does the overall task succeed?\n",
    "\n",
    "Because $\\mathrm{GPR} - \\mathrm{LPR} = \\bar{\\Delta}_E$, many teams assume that tracking these two rates is enough to diagnose their pipeline.\n",
    "\n",
    "**This is mathematically false.**\n",
    "\n",
    "### The Proof: Two Systems with Identical Dashboards\n",
    "Consider two different 10-trace runs:\n",
    "\n",
    "- **System A (Pure Integration Blindness):**\n",
    "  - Traces: 6 local passes, 2 global passes.\n",
    "  - Defect breakdown: $4$ NGD traces ($\\Delta_E = -1$), $0$ PGD traces ($\\Delta_E = +1$), $6$ ZDR traces ($\\Delta_E = 0$).\n",
    "  - $\\mathrm{LPR} = 0.60, \\quad \\mathrm{GPR} = 0.20, \\quad \\bar{\\Delta}_E = -0.40$.\n",
    "\n",
    "- **System B (High-Volatility with Dynamic Rescues):**\n",
    "  - Traces: 6 local passes, 2 global passes.\n",
    "  - Defect breakdown: $5$ NGD traces ($\\Delta_E = -1$), $1$ PGD trace ($\\Delta_E = +1$), $4$ ZDR traces ($\\Delta_E = 0$).\n",
    "  - Mean defect: $\\bar{\\Delta}_E = \\mathrm{PGD} - \\mathrm{NGD} = 0.10 - 0.50 = -0.40$.\n",
    "  - $\\mathrm{LPR} = 0.60, \\quad \\mathrm{GPR} = 0.20, \\quad \\bar{\\Delta}_E = -0.40$.\n",
    "\n",
    "On the dashboard, **System A and System B look 100% identical!**\n",
    "Both show $\\mathrm{LPR} = 60\\%$ and $\\mathrm{GPR} = 20\\%$.\n",
    "Yet System B has a working dynamic recovery mechanism ($\\mathrm{PGD} = 10\\%$) while suffering from even worse baseline integration failure ($\\mathrm{NGD} = 50\\%$). A two-rate dashboard cannot see this difference!\n"
   ]
  },
  {
   "cell_type": "code",
   "execution_count": null,
   "id": "d78c88de",
   "metadata": {
    "execution": {
     "iopub.execute_input": "2026-09-12T01:39:35.982820Z",
     "iopub.status.busy": "2026-09-12T01:39:35.982351Z",
     "iopub.status.idle": "2026-09-12T01:39:36.007530Z",
     "shell.execute_reply": "2026-09-12T01:39:36.006361Z"
    }
   },
   "outputs": [],
   "source": [
    "# Construct System A traces (4 NGD, 0 PGD, 6 ZDR)\n",
    "traces_a = [\n",
    "    # 2 Aligned passes (ZDR)\n",
    "    EvaluatorVerdictTriple(1, 1, 1),\n",
    "    EvaluatorVerdictTriple(1, 1, 1),\n",
    "    # 4 Integration failures (NGD: E1*E2=1, Eg=0)\n",
    "    EvaluatorVerdictTriple(1, 1, 0),\n",
    "    EvaluatorVerdictTriple(1, 1, 0),\n",
    "    EvaluatorVerdictTriple(1, 1, 0),\n",
    "    EvaluatorVerdictTriple(1, 1, 0),\n",
    "    # 4 Aligned failures (ZDR: E1*E2=0, Eg=0)\n",
    "    EvaluatorVerdictTriple(1, 0, 0),\n",
    "    EvaluatorVerdictTriple(0, 1, 0),\n",
    "    EvaluatorVerdictTriple(0, 0, 0),\n",
    "    EvaluatorVerdictTriple(0, 0, 0),\n",
    "]\n",
    "\n",
    "# Construct System B traces (5 NGD, 1 PGD, 4 ZDR)\n",
    "traces_b = [\n",
    "    # 1 Aligned pass (ZDR)\n",
    "    EvaluatorVerdictTriple(1, 1, 1),\n",
    "    # 5 Integration failures (NGD: E1*E2=1, Eg=0)\n",
    "    EvaluatorVerdictTriple(1, 1, 0),\n",
    "    EvaluatorVerdictTriple(1, 1, 0),\n",
    "    EvaluatorVerdictTriple(1, 1, 0),\n",
    "    EvaluatorVerdictTriple(1, 1, 0),\n",
    "    EvaluatorVerdictTriple(1, 1, 0),\n",
    "    # 1 Dynamic rescue (PGD: E1*E2=0, Eg=1)\n",
    "    EvaluatorVerdictTriple(1, 0, 1),\n",
    "    # 3 Aligned failures (ZDR: E1*E2=0, Eg=0)\n",
    "    EvaluatorVerdictTriple(0, 1, 0),\n",
    "    EvaluatorVerdictTriple(0, 0, 0),\n",
    "    EvaluatorVerdictTriple(0, 0, 0),\n",
    "]\n",
    "\n",
    "metrics_a = EPKMetrics.compute(traces_a)\n",
    "metrics_b = EPKMetrics.compute(traces_b)\n",
    "\n",
    "comparison = pd.DataFrame([\n",
    "    {\"System\": \"System A (Pure Blindness)\", \"LPR\": f\"{metrics_a.lpr:.1%}\", \"GPR\": f\"{metrics_a.gpr:.1%}\", \"bar(Delta)\": f\"{metrics_a.mean_delta_e:.2f}\", \"NGD Rate\": f\"{metrics_a.ngd_all:.1%}\", \"PGD Rate\": f\"{metrics_a.pgd:.1%}\", \"ZDR Rate\": f\"{metrics_a.zdr:.1%}\"},\n",
    "    {\"System\": \"System B (Dynamic Rescues)\", \"LPR\": f\"{metrics_b.lpr:.1%}\", \"GPR\": f\"{metrics_b.gpr:.1%}\", \"bar(Delta)\": f\"{metrics_b.mean_delta_e:.2f}\", \"NGD Rate\": f\"{metrics_b.ngd_all:.1%}\", \"PGD Rate\": f\"{metrics_b.pgd:.1%}\", \"ZDR Rate\": f\"{metrics_b.zdr:.1%}\"}\n",
    "])\n",
    "\n",
    "print(\"=== TWO SYSTEMS, IDENTICAL DASHBOARD, DIFFERENT REALITIES ===\")\n",
    "comparison\n",
    "# Notebook-level assertions for the headline contrast:\n",
    "assert metrics_a.lpr == metrics_b.lpr == 0.60\n",
    "assert metrics_a.gpr == metrics_b.gpr == 0.20\n",
    "assert metrics_a.mean_delta_e == metrics_b.mean_delta_e == -0.40\n",
    "assert metrics_a.ngd_all == 0.40 and metrics_b.ngd_all == 0.50\n",
    "assert metrics_a.pgd == 0.00 and metrics_b.pgd == 0.10\n",
    "assert metrics_a.zdr == 0.60 and metrics_b.zdr == 0.40\n",
    "assert metrics_a.egd == 0.40 and metrics_b.egd == 0.60\n",
    "assert metrics_a.egd != metrics_b.egd\n",
    "\n"
   ]
  },
  {
   "cell_type": "code",
   "execution_count": null,
   "id": "06aa0993",
   "metadata": {
    "execution": {
     "iopub.execute_input": "2026-09-12T01:39:36.011079Z",
     "iopub.status.busy": "2026-09-12T01:39:36.010623Z",
     "iopub.status.idle": "2026-09-12T01:39:36.571109Z",
     "shell.execute_reply": "2026-09-12T01:39:36.569237Z"
    }
   },
   "outputs": [],
   "source": [
    "# Visualizing the Diagnostic Plane and Defect Shifts\n",
    "fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(12, 5), dpi=120)\n",
    "\n",
    "# Panel 1: The (LPR, GPR) Diagnostic Plane\n",
    "lpr_vals = np.linspace(0, 1, 100)\n",
    "gpr_vals = np.linspace(0, 1, 100)\n",
    "L, G = np.meshgrid(lpr_vals, gpr_vals)\n",
    "Delta_grid = G - L\n",
    "\n",
    "cs = ax1.contourf(L, G, Delta_grid, levels=12, cmap='coolwarm', alpha=0.75)\n",
    "cbar = fig.colorbar(cs, ax=ax1)\n",
    "cbar.set_label(r\"Mean Defect $\\bar{\\Delta}_E = \\mathrm{GPR} - \\mathrm{LPR}$\", fontsize=10, fontweight='bold')\n",
    "\n",
    "# Diagonal line (Zero defect balance)\n",
    "ax1.plot([0, 1], [0, 1], 'k--', linewidth=2, label=r\"Aligned Balance ($\\bar{\\Delta}_E = 0$)\")\n",
    "\n",
    "# Mark System A and B\n",
    "ax1.scatter([0.6], [0.2], color='black', s=120, zorder=5, label=\"Both Systems (LPR=0.6, GPR=0.2)\")\n",
    "ax1.annotate(\"Identical Dashboard\\nPoint (0.60, 0.20)\", (0.6, 0.2), textcoords=\"offset points\", xytext=(-80, -25),\n",
    "             bbox=dict(boxstyle=\"round,pad=0.3\", fc=\"yellow\", alpha=0.7),\n",
    "             arrowprops=dict(arrowstyle=\"->\", connectionstyle=\"arc3,rad=0\"))\n",
    "\n",
    "ax1.fill_between([0, 1], [0, 0], [0, 1], color='red', alpha=0.15, label=\"LGGR Zone (LPR > GPR)\")\n",
    "ax1.set_xlim(0, 1)\n",
    "ax1.set_ylim(0, 1)\n",
    "ax1.set_xlabel(\"Local Pass Rate (LPR)\", fontsize=11, fontweight='bold')\n",
    "ax1.set_ylabel(\"Global Pass Rate (GPR)\", fontsize=11, fontweight='bold')\n",
    "ax1.set_title(\"(a) The LGGR Diagnostic Plane\", fontsize=11, fontweight='bold')\n",
    "ax1.legend(loc=\"upper left\", fontsize=8.5)\n",
    "ax1.grid(True, linestyle=':', alpha=0.6)\n",
    "\n",
    "# Panel 2: The Real Defect Trichotomy Comparison\n",
    "categories = ['NGD (Defect)', 'PGD (Rescue)', 'ZDR (Aligned)']\n",
    "width = 0.35\n",
    "x = np.arange(len(categories))\n",
    "\n",
    "rects1 = ax2.bar(x - width/2, [metrics_a.ngd_all, metrics_a.pgd, metrics_a.zdr], width,\n",
    "                label='System A', color='#e41a1c', alpha=0.85, edgecolor='black')\n",
    "rects2 = ax2.bar(x + width/2, [metrics_b.ngd_all, metrics_b.pgd, metrics_b.zdr], width,\n",
    "                label='System B', color='#377eb8', alpha=0.85, edgecolor='black')\n",
    "\n",
    "ax2.set_ylabel('Rate Fraction', fontsize=11, fontweight='bold')\n",
    "ax2.set_title('(b) Unmasking the Defect Distribution', fontsize=11, fontweight='bold')\n",
    "ax2.set_xticks(x)\n",
    "ax2.set_xticklabels(categories, fontsize=10, fontweight='bold')\n",
    "ax2.set_ylim(0, 0.75)\n",
    "ax2.legend(fontsize=10)\n",
    "ax2.grid(axis='y', linestyle='--', alpha=0.7)\n",
    "\n",
    "# Add labels\n",
    "for bar in rects1:\n",
    "    ax2.text(bar.get_x() + bar.get_width()/2, bar.get_height() + 0.02, f\"{bar.get_height():.0%}\", ha='center', fontsize=9, fontweight='bold')\n",
    "for bar in rects2:\n",
    "    ax2.text(bar.get_x() + bar.get_width()/2, bar.get_height() + 0.02, f\"{bar.get_height():.0%}\", ha='center', fontsize=9, fontweight='bold')\n",
    "\n",
    "plt.tight_layout()\n",
    "plt.show()\n"
   ]
  },
  {
   "cell_type": "markdown",
   "id": "eb66cb66",
   "metadata": {},
   "source": [
    "## 3. Machine-Checked Proof in Lean 4\n",
    "\n",
    "This two-rate dashboard insufficiency and quotient separation is formalized in Lean 4 under `PaperAE004`:\n",
    "\n",
    "- **Theorem `same_lpr_gpr_and_delta_sum_different_egd` (`13_two_rate_dashboard_insufficiency.lean`):**  \n",
    "  Proves constructively that the two-rate dashboard map $(E_1, E_2, E_g) \\mapsto (\\mathrm{LPR}, \\mathrm{GPR})$ is strictly many-to-one and insufficient to determine the Evaluator Gluing Defect or the NGD/PGD/ZDR partition: there exist distinct trace distributions with identical LPR and GPR but different defect measures (Claim E9 / A6g).\n",
    "- **Theorem `local_dashboard_zero_identifies_all_green_and_lggr` (`08_primitive_difference_bridge.lean`):**  \n",
    "  Proves non-factorization through the local-dashboard primitive-difference quotient: the local dashboard does not carry the global evaluator $E_g$ or the signed evaluator defect $\\Delta_E$ (Claim E4 / A6b).\n",
    "\n",
    "No custom axioms are invoked (`propext`, `Classical.choice`, `Quot.sound` only).\n"
   ]
  },
  {
   "cell_type": "markdown",
   "id": "cce8aaf9",
   "metadata": {},
   "source": [
    "## 4. Mandatory Claim Hygiene: CAN-Show vs CANNOT-Show\n",
    "\n",
    "### What this model CAN show:\n",
    "- Shows that tracking only local and global pass rates $(\\mathrm{LPR}, \\mathrm{GPR})$ discards vital information about the internal defect structure.\n",
    "- Shows that the defect trichotomy $(\\mathrm{NGD}, \\mathrm{PGD}, \\mathrm{ZDR})$ is necessary to distinguish silent integration failure from active error recovery.\n",
    "- Shows that two systems with identical mean defect $\\bar{\\Delta}_E$ can have completely different operational reliability profiles.\n",
    "\n",
    "### What this model CANNOT show:\n",
    "- Does **not** show that dynamic rescue (PGD) is always desirable (a system with high PGD might simply have broken, noisy local checks that fail constantly for no reason).\n",
    "- Does **not** claim that real-world multi-agent pipelines always have stationary defect rates across different tasks.\n"
   ]
  },
  {
   "cell_type": "markdown",
   "id": "14d4036a",
   "metadata": {},
   "source": [
    "## 5. Student Exercises\n",
    "\n",
    "### Exercise 1: Defect Rate Constraints\n",
    "If an engineering team measures $\\mathrm{NGD} = 0.30$ and $\\mathrm{PGD} = 0.10$ on a benchmark:\n",
    "1. What is the fraction of aligned traces ($\\mathrm{ZDR}$)?\n",
    "2. What is the mean defect $\\bar{\\Delta}_E$?\n",
    "3. If their local pass rate is $\\mathrm{LPR} = 75\\%$, what is their true global pass rate $\\mathrm{GPR}$?\n",
    "\n",
    "<details>\n",
    "<summary><b>Click to see the solution for Exercise 1</b></summary>\n",
    "\n",
    "1. From Trichotomy Normal Form:  \n",
    "   $$\\mathrm{ZDR} = 1 - (\\mathrm{NGD} + \\mathrm{PGD}) = 1 - (0.30 + 0.10) = 0.60 \\quad (60\\%)$$\n",
    "2. From Signed Defect Balance:  \n",
    "   $$\\bar{\\Delta}_E = \\mathrm{PGD} - \\mathrm{NGD} = 0.10 - 0.30 = -0.20$$\n",
    "3. From the Pass-Rate Gap Identity:  \n",
    "   $$\\mathrm{GPR} = \\mathrm{LPR} + \\bar{\\Delta}_E = 0.75 + (-0.20) = 0.55 \\quad (55\\%)$$\n",
    "</details>\n",
    "\n",
    "### Exercise 2: The Fully Aligned Ideal\n",
    "What mathematical condition on the trichotomy must hold for the local dashboard to perfectly equal the global dashboard ($\\mathrm{LPR} = \\mathrm{GPR}$)? Does this require zero failures?\n",
    "\n",
    "<details>\n",
    "<summary><b>Click to see the solution for Exercise 2</b></summary>\n",
    "\n",
    "- $\\mathrm{GPR} = \\mathrm{LPR} \\iff \\bar{\\Delta}_E = 0 \\iff \\mathrm{PGD} = \\mathrm{NGD}$.\n",
    "- In the ideal alignment case, $\\mathrm{PGD} = 0$ and $\\mathrm{NGD} = 0$, so $\\mathrm{ZDR} = 100\\%$.\n",
    "- **Does it require zero failures? NO!** If every trace either passes both local and global ($1,1,1$) OR fails both local and global ($0,0,0$ or $1,0,0$), then $\\Delta_E = 0$ everywhere. You can have a $0\\%$ pass rate that is perfectly aligned ($\\mathrm{ZDR}=100\\%$).\n",
    "</details>\n"
   ]
  },
  {
   "cell_type": "markdown",
   "id": "f3e04662",
   "metadata": {},
   "source": [
    "---\n",
    "## Anchors & Provenance\n",
    "\n",
    "- **Paper Sections:** §1.5 (Two-Rate Dashboard Insufficiency), §5 (Defect Metrics and Identifications), §8.3 (Sample Identifications).\n",
    "- **Claim Ledger IDs:** D1 (Delta trichotomy), E1 (NGD/PGD/ZDR partition), E5 (Semantic normal forms), E7 (EGD decomposition).\n",
    "- **Code Functions:** `epk_core.EPKMetrics`, `epk_core.calculate_evaluator_defect`.\n",
    "- **Lean 4 Mechanization:**\n",
    "  - `PaperAE004.deltaEval_range` in `lean4/01_local_green_counterexample.lean`\n",
    "  - `PaperAE004.E1_ngd_pgd_zdr_partition` in `lean4/lggr_i_evaluated_path_kernels.lean`\n",
    "  - `PaperAE004.E8_signed_defect_balance` in `lean4/lggr_i_evaluated_path_kernels.lean`\n",
    "- **Next Step:** Open [`03_boundary_slices_and_composition.ipynb`](03_boundary_slices_and_composition.ipynb) to see how agent trajectories move through state space and how kernels compose across intermediate checkpoints.\n"
   ]
  }
 ],
 "metadata": {
  "language_info": {
   "codemirror_mode": {
    "name": "ipython",
    "version": 3
   },
   "file_extension": ".py",
   "mimetype": "text/x-python",
   "name": "python",
   "nbconvert_exporter": "python",
   "pygments_lexer": "ipython3",
   "version": "3.14.2"
  }
 },
 "nbformat": 4,
 "nbformat_minor": 5
}

```

## `atlas/archive/100_lggr/010_lggr_i_evaluated_path_kernels/jupyter_notebooks/03_boundary_slices_and_composition.ipynb`

- original: `atlas/archive/100_lggr/010_lggr_i_evaluated_path_kernels/jupyter_notebooks/03_boundary_slices_and_composition.ipynb`
- sha256: `83d4ea05a765bbd26a6b0f7f34df2827abcd3b3c6ceb627690ae7bd79455853d`
- words: 2265

```text
{
 "cells": [
  {
   "cell_type": "markdown",
   "id": "d5047762",
   "metadata": {},
   "source": [
    "# 03 — Boundary Slices and Path Composition\n",
    "## The Geometry of Chained Workflows, the Gluing Law, and the Evaluator Residual\n",
    "\n",
    "**Series:** `001_finite_obstruction_calculus` / `012_lggr_i_evaluated_path_kernels`  \n",
    "**Author:** Jeremy H. Carroll  \n",
    "**Status:** Living Educational Supplement  \n",
    "**Anchor Tag:** `sealed-derivation-v1` (`3100c4e`, cut 2026-08-17)\n",
    "\n",
    "---\n",
    "\n",
    "> ### **Claim-Typing Legend**\n",
    "> - **[Pinned]**: Verified directly by executable Python functions in `code/epk_core.py` and passing test suites.\n",
    "> - **[Proved]**: Mechanized in Lean 4 under `PaperAE004` (reported kernel axioms: `propext`, `Classical.choice`, `Quot.sound` or axiom-free).\n",
    "> - **[Declared]**: An operational definition, architectural parameter, or illustrative teaching model chosen by the author.\n",
    "> - **[Open]**: A mathematical or empirical question not discharged in this package.\n"
   ]
  },
  {
   "cell_type": "code",
   "execution_count": null,
   "id": "cc868e72",
   "metadata": {
    "execution": {
     "iopub.execute_input": "2026-09-12T01:39:38.549787Z",
     "iopub.status.busy": "2026-09-12T01:39:38.549157Z",
     "iopub.status.idle": "2026-09-12T01:39:39.656787Z",
     "shell.execute_reply": "2026-09-12T01:39:39.656032Z"
    }
   },
   "outputs": [],
   "source": [
    "from pathlib import Path\n",
    "import sys\n",
    "import numpy as np\n",
    "import pandas as pd\n",
    "import matplotlib.pyplot as plt\n",
    "from IPython.display import display, HTML, Markdown\n",
    "\n",
    "nb_dir = Path.cwd().resolve()\n",
    "if (nb_dir / \"epk_nb.py\").is_file():\n",
    "    sys.path.insert(0, str(nb_dir))\n",
    "elif (nb_dir / \"jupyter_notebooks\" / \"epk_nb.py\").is_file():\n",
    "    sys.path.insert(0, str(nb_dir / \"jupyter_notebooks\"))\n",
    "from epk_nb import import_epk, widgets_available\n",
    "\n",
    "epk = import_epk()\n",
    "HAS_WIDGETS = widgets_available()\n",
    "\n",
    "from epk_core import *  # shipped names; notebooks must not reimplement the engine\n",
    "\n",
    "print(\"Python ready.\")\n",
    "print(\"epk_core imported from shipped code/ (filesystem path omitted).\")\n",
    "print(\"HAS_WIDGETS =\", HAS_WIDGETS)\n"
   ]
  },
  {
   "cell_type": "code",
   "execution_count": null,
   "id": "b841e931",
   "metadata": {},
   "outputs": [],
   "source": [
    "def explain_delta(e1, e2, eg):\n",
    "    d = calculate_evaluator_defect(int(e1), int(e2), int(eg))\n",
    "    kind = {\n",
    "        -1: \"NGD — local steps green, composed task red\",\n",
    "        0: \"ZDR — local product agrees with global\",\n",
    "        1: \"PGD — local product red, global green\",\n",
    "    }[d]\n",
    "    print(f\"E1={int(e1)}  E2={int(e2)}  Eg={int(eg)}  =>  Delta_E={d}  ({kind})\")\n",
    "    return d\n",
    "\n",
    "if HAS_WIDGETS:\n",
    "    import ipywidgets as widgets\n",
    "    from IPython.display import display\n",
    "    print(\"Interactive: flip local and global verdicts. Headless runs skip this widget.\")\n",
    "    widgets.interact(explain_delta, e1=[0, 1], e2=[0, 1], eg=[0, 1])\n",
    "else:\n",
    "    print(\"Headless fallback — every Boolean triple:\")\n",
    "    for e1 in (0, 1):\n",
    "        for e2 in (0, 1):\n",
    "            for eg in (0, 1):\n",
    "                explain_delta(e1, e2, eg)\n"
   ]
  },
  {
   "cell_type": "markdown",
   "id": "93ae82d6",
   "metadata": {},
   "source": [
    "## 1. Workflows as Trajectories in State Space\n",
    "\n",
    "When an autonomous agent executes a multi-step task, we can represent its progress as a **trajectory** through a finite state space:\n",
    "- **$S_a$:** The initial state (e.g. user prompt, repo at `main`).\n",
    "- **$S_b$:** An intermediate checkpoint or milestone (e.g. database schema updated, PR opened).\n",
    "- **$S_c$:** The final terminal state (e.g. application deployed, pull request merged).\n",
    "\n",
    "A trajectory $\\gamma_1$ takes the system from $S_a \\to S_b$, and a subsequent trajectory $\\gamma_2$ takes the system from $S_b \\to S_c$.\n",
    "Their concatenation is the full end-to-end execution:\n",
    "$$\\gamma = \\gamma_2 \\star \\gamma_1$$\n",
    "\n",
    "### What is a Boundary Slice ($B$)?\n",
    "In complex pipelines, there is rarely just one intermediate state. There may be multiple valid architectural patterns or microservice states.\n",
    "A **Boundary Slice** $\\mathsf{B} \\subset \\mathsf{S}$ is a declared cut across the workflow: **every valid full execution must pass through exactly one state $S_b \\in \\mathsf{B}$**.\n"
   ]
  },
  {
   "cell_type": "markdown",
   "id": "fc09de46",
   "metadata": {},
   "source": [
    "## 2. The Three Structural Conditions: G1, G2, G3 (§3)\n",
    "\n",
    "When can we evaluate sub-agents independently and multiply their success measures together to get the end-to-end success measure?\n",
    "\n",
    "In Section 3, we derive that **three structural conditions are sufficient** for exact kernel composition:\n",
    "\n",
    "1. **Condition G1 (Boundary Sufficiency & Unique Decomposition):**  \n",
    "   Every composed path $\\gamma \\in \\Omega(S_a, S_c)$ decomposes uniquely into a pair of segments $(\\gamma_1, \\gamma_2)$ through some state $S_b \\in \\mathsf{B}$, and all declared Cartesian segment combinations exist:\n",
    "   $$\\Omega(S_a, S_c) \\cong \\bigsqcup_{S_b \\in \\mathsf{B}} \\Omega(S_b, S_c) \\times \\Omega(S_a, S_b)$$\n",
    "\n",
    "2. **Condition G2 (Action Additivity):**  \n",
    "   The execution cost or cognitive action of the composed path equals the sum of the segment actions:\n",
    "   $$\\mathcal{A}[\\gamma_2 \\star \\gamma_1] = \\mathcal{A}[\\gamma_1] + \\mathcal{A}[\\gamma_2]$$\n",
    "\n",
    "3. **Condition G3 (Evaluator Factorization):**  \n",
    "   The global evaluator agrees with the conjunction of the local evaluators:\n",
    "   $$E_g(\\gamma_2 \\star \\gamma_1) = E_1(\\gamma_1) \\cdot E_2(\\gamma_2) \\quad \\iff \\quad \\Delta_E = 0$$\n"
   ]
  },
  {
   "cell_type": "markdown",
   "id": "0d87bb72",
   "metadata": {},
   "source": [
    "## 3. What is an Evaluated Path Kernel? (§2)\n",
    "\n",
    "To evaluate an agent system over declared recorded paths, we weight each path by its cost and filter it by its verification verdict:\n",
    "\n",
    "$$Z_\\beta(S_b \\mid S_a) = \\sum_{\\gamma \\in \\Omega(S_a, S_b)} E(\\gamma) \\cdot e^{-\\beta \\mathcal{A}[\\gamma]}$$\n",
    "\n",
    "### Why the Exponential Weight $e^{-\\beta \\mathcal{A}}$?\n",
    "- $\\mathcal{A}[\\gamma] \\ge 0$ is the execution cost (e.g. latency, token count, API fee).\n",
    "- $\\beta \\ge 0$ is the cost penalty parameter (inverse temperature).\n",
    "  - If $\\beta = 0$, every passing path counts equally ($e^0 = 1$), and $Z$ simply counts passing paths.\n",
    "  - As $\\beta > 0$ increases, low-cost efficient paths dominate the mass, while bloated, high-cost paths are exponentially penalized.\n",
    "- $E(\\gamma) \\in \\{0, 1\\}$ is the hard evaluator: failing paths ($E = 0$) contribute zero mass!\n"
   ]
  },
  {
   "cell_type": "code",
   "execution_count": null,
   "id": "14ae170f",
   "metadata": {
    "execution": {
     "iopub.execute_input": "2026-09-12T01:39:39.659684Z",
     "iopub.status.busy": "2026-09-12T01:39:39.659402Z",
     "iopub.status.idle": "2026-09-12T01:39:39.666556Z",
     "shell.execute_reply": "2026-09-12T01:39:39.665933Z"
    }
   },
   "outputs": [],
   "source": [
    "# Set up a workflow with 2 boundary states: B = {Sb1, Sb2}\n",
    "s_a = State(\"Sa_Init\")\n",
    "s_b1 = State(\"Sb1_CheckpointA\")\n",
    "s_b2 = State(\"Sb2_CheckpointB\")\n",
    "s_c = State(\"Sc_Goal\")\n",
    "\n",
    "b_slice = BoundarySlice(states={s_b1, s_b2})\n",
    "\n",
    "# Stage 1 segments (Sa -> Sb)\n",
    "seg1_b1 = TrajectorySegment(s_a, s_b1, (\"step1_fast\",), raw_action=0.4, proposal_prob=0.6)\n",
    "seg1_b2 = TrajectorySegment(s_a, s_b2, (\"step1_deep\",), raw_action=0.6, proposal_prob=0.4)\n",
    "\n",
    "# Stage 2 segments (Sb -> Sc)\n",
    "seg2_b1 = TrajectorySegment(s_b1, s_c, (\"step2_standard\",), raw_action=0.5, proposal_prob=0.7)\n",
    "seg2_b2 = TrajectorySegment(s_b2, s_c, (\"step2_heavy\",), raw_action=0.8, proposal_prob=0.3)\n",
    "\n",
    "# Composed trajectories\n",
    "comp_b1 = ComposedTrajectory(seg1_b1, seg2_b1)\n",
    "comp_b2 = ComposedTrajectory(seg1_b2, seg2_b2)\n",
    "\n",
    "# Check G1: Verify unique decomposition through B\n",
    "valid_g1, violations = b_slice.validate_unique_decomposition(\n",
    "    [comp_b1, comp_b2],\n",
    "    left_segments=[seg1_b1, seg1_b2],\n",
    "    right_segments=[seg2_b1, seg2_b2]\n",
    ")\n",
    "print(f\"Condition G1 (Boundary Decomposition Valid): {valid_g1} (Violations: {len(violations)})\")\n",
    "assert valid_g1\n",
    "\n",
    "# Check G3: Factored evaluators (all pass)\n",
    "eval_set_factored = EvaluatorSet(\n",
    "    eval_1=lambda seg: 1,\n",
    "    eval_2=lambda seg: 1,\n",
    "    eval_g=lambda comp: 1\n",
    ")\n",
    "\n",
    "# Compute Stage 1 action kernels: Z(Sb | Sa)\n",
    "z_b1_a = EvaluatedPathKernel.compute_action_kernel([seg1_b1], eval_set_factored.eval_1, beta=1.0)\n",
    "z_b2_a = EvaluatedPathKernel.compute_action_kernel([seg1_b2], eval_set_factored.eval_1, beta=1.0)\n",
    "\n",
    "# Compute Stage 2 action kernels: Z(Sc | Sb)\n",
    "z_c_b1 = EvaluatedPathKernel.compute_action_kernel([seg2_b1], eval_set_factored.eval_2, beta=1.0)\n",
    "z_c_b2 = EvaluatedPathKernel.compute_action_kernel([seg2_b2], eval_set_factored.eval_2, beta=1.0)\n",
    "\n",
    "# Composed sum over boundary slice B: Z_composed = sum_{Sb in B} Z(Sc | Sb) * Z(Sb | Sa)\n",
    "z_composed_sum = (z_c_b1 * z_b1_a) + (z_c_b2 * z_b2_a)\n",
    "\n",
    "# Direct kernel over composed paths: sum exp(-beta * (A1 + A2))\n",
    "# Path 1: 0.4 + 0.5 = 0.9 -> exp(-0.9)\n",
    "# Path 2: 0.6 + 0.8 = 1.4 -> exp(-1.4)\n",
    "z_direct = float(np.exp(-0.9) + np.exp(-1.4))\n",
    "\n",
    "print(f\"Direct Kernel Mass (Z_direct)       : {z_direct:.8f}\")\n",
    "print(f\"Composed Kernel Mass (Z_composed)   : {z_composed_sum:.8f}\")\n",
    "rke, nrke = EvaluatedPathKernel.evaluate_composition(z_direct, z_composed_sum)\n",
    "print(f\"Residual Kernel Error (RKE)         : {rke:.1e}\")\n",
    "\n",
    "assert abs(rke) < 1e-15\n",
    "print(\"\\n[VERIFIED ON FIXTURE] Kernel Composition Theorem holds exactly under G1-G3!\")\n"
   ]
  },
  {
   "cell_type": "markdown",
   "id": "5215c2cf",
   "metadata": {},
   "source": [
    "## 4. What Happens When G3 Fails? The Evaluator Residual (§4)\n",
    "\n",
    "In real pipelines, G3 often fails: a path passes locally ($E_1=1, E_2=1$), but fails globally ($E_g=0$).\n",
    "\n",
    "When G3 fails, composition is no longer exact. It acquires an exact residual error called the **Evaluator Residual** $R_{\\mathrm{Eval}}$:\n",
    "\n",
    "$$Z_\\beta(S_c \\mid S_a) - \\sum_{S_b \\in \\mathsf{B}} Z_\\beta(S_c \\mid S_b) Z_\\beta(S_b \\mid S_a) = R_{\\mathrm{Eval}}(S_c, S_a)$$\n",
    "\n",
    "In Section 4, we prove the exact residual formula:\n",
    "$$R_{\\mathrm{Eval}}(S_c, S_a) = \\sum_{\\gamma \\in \\Omega(S_a, S_c)} \\Delta_E(\\gamma) \\cdot e^{-\\beta \\mathcal{A}[\\gamma]}$$\n",
    "\n",
    "Let's test this directly:\n"
   ]
  },
  {
   "cell_type": "code",
   "execution_count": null,
   "id": "73a253f8",
   "metadata": {
    "execution": {
     "iopub.execute_input": "2026-09-12T01:39:39.668986Z",
     "iopub.status.busy": "2026-09-12T01:39:39.668714Z",
     "iopub.status.idle": "2026-09-12T01:39:39.673332Z",
     "shell.execute_reply": "2026-09-12T01:39:39.672652Z"
    }
   },
   "outputs": [],
   "source": [
    "# Break G3 on Path b1: Local checks pass (E1=1, E2=1), but Global fails (Eg=0) -> Delta_E = -1\n",
    "eval_set_broken = EvaluatorSet(\n",
    "    eval_1=lambda seg: 1,\n",
    "    eval_2=lambda seg: 1,\n",
    "    eval_g=lambda comp: 0 if comp == comp_b1 else 1\n",
    ")\n",
    "\n",
    "# Recompute direct kernel with Eg: only Path b2 passes!\n",
    "z_direct_broken = float(np.exp(-1.4))  # Path b1 fails Eg, contributes 0\n",
    "\n",
    "# The composed sum still thinks Path b1 passes because local checkers both say 1:\n",
    "# z_composed_sum is unchanged!\n",
    "r_eval = EvaluatedPathKernel.compute_action_evaluator_residual([comp_b1, comp_b2], eval_set_broken, beta=1.0)\n",
    "difference = z_direct_broken - z_composed_sum\n",
    "\n",
    "print(f\"Direct Kernel Mass (Broken G3)      : {z_direct_broken:.8f}\")\n",
    "print(f\"Composed Prediction (from locals)   : {z_composed_sum:.8f}\")\n",
    "print(f\"Direct - Composed Difference        : {difference:.8f}\")\n",
    "print(f\"Computed Evaluator Residual R_Eval   : {r_eval:.8f}\")\n",
    "\n",
    "# The identity Z_direct - Z_composed == R_Eval is EXACT\n",
    "assert abs(difference - r_eval) < 1e-15\n",
    "print(\"\\n[VERIFIED ON FIXTURE] The Evaluator Residual R_Eval exactly accounts for the composition failure!\")\n"
   ]
  },
  {
   "cell_type": "code",
   "execution_count": null,
   "id": "c13d69dc",
   "metadata": {
    "execution": {
     "iopub.execute_input": "2026-09-12T01:39:39.676237Z",
     "iopub.status.busy": "2026-09-12T01:39:39.675962Z",
     "iopub.status.idle": "2026-09-12T01:39:39.984565Z",
     "shell.execute_reply": "2026-09-12T01:39:39.983253Z"
    }
   },
   "outputs": [],
   "source": [
    "# Visualizing the Workflow Bipartite Decomposition\n",
    "fig, ax = plt.subplots(figsize=(10, 4.5), dpi=120)\n",
    "\n",
    "# Node coordinates\n",
    "pos = {\n",
    "    s_a: (0.1, 0.5),\n",
    "    s_b1: (0.5, 0.8),\n",
    "    s_b2: (0.5, 0.2),\n",
    "    s_c: (0.9, 0.5)\n",
    "}\n",
    "\n",
    "# Draw states\n",
    "for state, (x, y) in pos.items():\n",
    "    color = '#2b5c8f' if state in [s_a, s_c] else '#e66101'\n",
    "    ax.scatter(x, y, s=1600, color=color, zorder=4, edgecolor='black', linewidth=1.5)\n",
    "    ax.text(x, y, state.label, ha='center', va='center', color='white', fontweight='bold', fontsize=9, zorder=5)\n",
    "\n",
    "# Draw edges (segments)\n",
    "# Path 1 (Top): Sa -> Sb1 -> Sc\n",
    "ax.annotate(\"\", xy=pos[s_b1], xytext=pos[s_a], arrowprops=dict(arrowstyle=\"->\", color=\"black\", lw=2))\n",
    "ax.annotate(\"\", xy=pos[s_c], xytext=pos[s_b1], arrowprops=dict(arrowstyle=\"->\", color=\"red\", lw=2, linestyle=\"--\"))\n",
    "ax.text(0.3, 0.72, r\"$\\mathcal{A}_1=0.4$ ($E_1=1$)\", fontsize=9, fontweight='bold')\n",
    "ax.text(0.7, 0.72, r\"$\\mathcal{A}_2=0.5$ ($E_2=1, E_g=0$ [NGD!])\", fontsize=9, color=\"red\", fontweight='bold')\n",
    "\n",
    "# Path 2 (Bottom): Sa -> Sb2 -> Sc\n",
    "ax.annotate(\"\", xy=pos[s_b2], xytext=pos[s_a], arrowprops=dict(arrowstyle=\"->\", color=\"black\", lw=2))\n",
    "ax.annotate(\"\", xy=pos[s_c], xytext=pos[s_b2], arrowprops=dict(arrowstyle=\"->\", color=\"green\", lw=2))\n",
    "ax.text(0.3, 0.28, r\"$\\mathcal{A}_1=0.6$ ($E_1=1$)\", fontsize=9, fontweight='bold')\n",
    "ax.text(0.7, 0.28, r\"$\\mathcal{A}_2=0.8$ ($E_2=1, E_g=1$ [ZDR])\", fontsize=9, color=\"green\", fontweight='bold')\n",
    "\n",
    "# Boundary slice box\n",
    "rect = plt.Rectangle((0.42, 0.05), 0.16, 0.9, fill=False, edgecolor='#e66101', linestyle=':', linewidth=2)\n",
    "ax.add_patch(rect)\n",
    "ax.text(0.5, 0.97, r\"Boundary Slice $\\mathsf{B} = \\{S_{b1}, S_{b2}\\}$\", ha='center', color='#e66101', fontweight='bold', fontsize=10)\n",
    "\n",
    "ax.set_xlim(0.0, 1.0)\n",
    "ax.set_ylim(0.0, 1.05)\n",
    "ax.axis('off')\n",
    "ax.set_title(\"Agent Trajectories Decomposing Across Boundary Slice B\", fontsize=11, fontweight='bold')\n",
    "\n",
    "plt.tight_layout()\n",
    "plt.show()\n"
   ]
  },
  {
   "cell_type": "markdown",
   "id": "4a502223",
   "metadata": {},
   "source": [
    "## 5. Mandatory Claim Hygiene: CAN-Show vs CANNOT-Show\n",
    "\n",
    "### What this model CAN show:\n",
    "- Shows that under conditions G1–G3, evaluated path kernels compose with zero residual error ($R_{\\mathrm{Eval}} = 0$).\n",
    "- Shows that when G3 fails, the composition gap $Z_{\\mathrm{direct}} - Z_{\\mathrm{composed}}$ equals $R_{\\mathrm{Eval}} = \\sum \\Delta_E e^{-\\beta \\mathcal{A}}$ identically.\n",
    "- Shows how intermediate checkpoints (boundary slices) enable modular auditing of long-horizon tasks.\n",
    "\n",
    "### What this model CANNOT show:\n",
    "- Does **not** show that G1–G3 are *necessary* for zero residual: aggregate cancellation ($R_{\\mathrm{Eval}} = 0$) can occur even when G3 fails pointwise! (See Notebook 05).\n",
    "- Does **not** show that real LLMs decompose uniquely into independent steps (prompt leakage, attention bleed, and hidden state correlations can violate G1).\n"
   ]
  },
  {
   "cell_type": "markdown",
   "id": "18481345",
   "metadata": {},
   "source": [
    "## 6. Student Exercises\n",
    "\n",
    "### Exercise 1: The Effect of Action Penalty ($\\beta$)\n",
    "In the broken G3 code cell above, we used $\\beta = 1.0$.\n",
    "What happens to the relative composition error as $\\beta \\to 0$ (all paths count equally) versus as $\\beta \\to \\infty$ (only the cheapest path matters)?\n",
    "\n",
    "<details>\n",
    "<summary><b>Click to see the solution for Exercise 1</b></summary>\n",
    "\n",
    "- As $\\beta \\to 0$:  \n",
    "  $e^0 = 1$. The residual becomes the raw defect sum: $R_{\\mathrm{Eval}} = \\sum \\Delta_E = -1 + 0 = -1$.\n",
    "- As $\\beta \\to \\infty$:  \n",
    "  The cheapest path ($\\mathcal{A}_1 + \\mathcal{A}_2 = 0.9$, Path b1) completely dominates the partition function. Here $Z_{\\mathrm{direct}} = e^{-1.4\\beta}$, $Z_{\\mathrm{composed}} = e^{-0.9\\beta} + e^{-1.4\\beta}$, and $|R_E| = e^{-0.9\\beta}$.\n",
    "  - Normalized by composed mass: $|R_E| / Z_{\\mathrm{composed}} = 1 / (1 + e^{-0.5\\beta}) \\to 1$ (approaching 100% of composed mass).\n",
    "  - Normalized by direct mass: $|R_E| / Z_{\\mathrm{direct}} = e^{0.5\\beta} \\to \\infty$ (unbounded relative error).\n",
    "  - Normalized in code: $\\mathrm{nRKE} = |R_E| / (Z_{\\mathrm{direct}} + \\varepsilon) \\to 0$ due to the fixed positive $\\varepsilon$ floor as both mass terms vanish.\n",
    "</details>\n",
    "\n",
    "### Exercise 2: Violating Condition G1\n",
    "What would happen if Path b1 could exit at *two* different states in $\\mathsf{B}$ at the same time? Why does non-unique decomposition break matrix multiplication?\n",
    "\n",
    "<details>\n",
    "<summary><b>Click to see the solution for Exercise 2</b></summary>\n",
    "\n",
    "- If a path decomposes through multiple states in $\\mathsf{B}$, it gets counted multiple times in the sum $\\sum_{S_b \\in \\mathsf{B}} Z(S_c \\mid S_b) Z(S_b \\mid S_a)$.\n",
    "- This introduces double-counting error, so $Z_{\\mathrm{composed}} > Z_{\\mathrm{direct}}$ even if evaluators factorize perfectly ($E_g = E_1 E_2$).\n",
    "- Condition G1 (unique decomposition and Cartesian completeness) structurally guarantees that global sums reindex into product sums. While accidental aggregate cancellation could preserve $Z_{\\mathrm{composed}} = Z_{\\mathrm{direct}}$ if the duplicated paths carry zero accepted weight, G1 is the required structural foundation for path composition.\n",
    "</details>\n"
   ]
  },
  {
   "cell_type": "markdown",
   "id": "240a18d9",
   "metadata": {},
   "source": [
    "---\n",
    "## Anchors & Provenance\n",
    "\n",
    "- **Paper Sections:** §2 (Evaluated Path Kernels), §3 (Kernel Composition Theorem), §4 (Evaluator Gluing Defect and Residual).\n",
    "- **Claim Ledger IDs:** B4 (EPK definition), C1 (Composition Theorem), C2 (G1-G3 definitions), D2 (Defect-corrected kernel).\n",
    "- **Code Functions:** `epk_core.BoundarySlice.validate_unique_decomposition`, `epk_core.EvaluatedPathKernel.compute_action_kernel`, `epk_core.EvaluatedPathKernel.compute_action_evaluator_residual`.\n",
    "- **Lean 4 Mechanization:**\n",
    "  - `PaperAE004.C1_kernel_composition_under_G1_G2_G3` in `lean4/lggr_i_evaluated_path_kernels.lean`\n",
    "  - `PaperAE004.L020_03_KernelComposition.lean`\n",
    "  - `PaperAE004.L020_03b_ProductOfSums.lean`\n",
    "- **Next Step:** Open [`04_why_green_evaluators_can_lie.ipynb`](04_why_green_evaluators_can_lie.ipynb) to learn about Detector Adequacy and how degenerate evaluators can trick dashboards into reporting false green.\n"
   ]
  }
 ],
 "metadata": {
  "language_info": {
   "codemirror_mode": {
    "name": "ipython",
    "version": 3
   },
   "file_extension": ".py",
   "mimetype": "text/x-python",
   "name": "python",
   "nbconvert_exporter": "python",
   "pygments_lexer": "ipython3",
   "version": "3.14.2"
  }
 },
 "nbformat": 4,
 "nbformat_minor": 5
}

```

## `atlas/archive/100_lggr/010_lggr_i_evaluated_path_kernels/jupyter_notebooks/04_why_green_evaluators_can_lie.ipynb`

- original: `atlas/archive/100_lggr/010_lggr_i_evaluated_path_kernels/jupyter_notebooks/04_why_green_evaluators_can_lie.ipynb`
- sha256: `ebd9c71a14eaf9d8e9857bd249faae0a0ec373dc211d2526b438a64ef721f90c`
- words: 2070

```text
{
 "cells": [
  {
   "cell_type": "markdown",
   "id": "6bcfecf7",
   "metadata": {},
   "source": [
    "# 04 — Why Green Evaluators Can Lie\n",
    "## Detector Adequacy, Epistemic Collapses, and Fail-Closed Verification Auditing\n",
    "\n",
    "**Series:** `001_finite_obstruction_calculus` / `012_lggr_i_evaluated_path_kernels`  \n",
    "**Author:** Jeremy H. Carroll  \n",
    "**Status:** Living Educational Supplement  \n",
    "**Anchor Tag:** `sealed-derivation-v1` (`3100c4e`, cut 2026-08-17)\n",
    "\n",
    "---\n",
    "\n",
    "> ### **Claim-Typing Legend**\n",
    "> - **[Pinned]**: Verified directly by executable Python functions in `code/epk_core.py` and passing test suites.\n",
    "> - **[Proved]**: Mechanized in Lean 4 under `PaperAE004` (reported kernel axioms: `propext`, `Classical.choice`, `Quot.sound` or axiom-free).\n",
    "> - **[Declared]**: An operational definition, architectural parameter, or illustrative teaching model chosen by the author.\n",
    "> - **[Open]**: A mathematical or empirical question not discharged in this package.\n"
   ]
  },
  {
   "cell_type": "code",
   "execution_count": null,
   "id": "eda268d1",
   "metadata": {
    "execution": {
     "iopub.execute_input": "2026-09-12T01:39:42.090646Z",
     "iopub.status.busy": "2026-09-12T01:39:42.090433Z",
     "iopub.status.idle": "2026-09-12T01:39:42.758284Z",
     "shell.execute_reply": "2026-09-12T01:39:42.757383Z"
    }
   },
   "outputs": [],
   "source": [
    "from pathlib import Path\n",
    "import sys\n",
    "import numpy as np\n",
    "import pandas as pd\n",
    "import matplotlib.pyplot as plt\n",
    "from IPython.display import display, HTML, Markdown\n",
    "\n",
    "nb_dir = Path.cwd().resolve()\n",
    "if (nb_dir / \"epk_nb.py\").is_file():\n",
    "    sys.path.insert(0, str(nb_dir))\n",
    "elif (nb_dir / \"jupyter_notebooks\" / \"epk_nb.py\").is_file():\n",
    "    sys.path.insert(0, str(nb_dir / \"jupyter_notebooks\"))\n",
    "from epk_nb import import_epk, widgets_available\n",
    "\n",
    "epk = import_epk()\n",
    "HAS_WIDGETS = widgets_available()\n",
    "\n",
    "from epk_core import *  # shipped names; notebooks must not reimplement the engine\n",
    "\n",
    "print(\"Python ready.\")\n",
    "print(\"epk_core imported from shipped code/ (filesystem path omitted).\")\n",
    "print(\"HAS_WIDGETS =\", HAS_WIDGETS)\n"
   ]
  },
  {
   "cell_type": "code",
   "execution_count": null,
   "id": "36ff7f7e",
   "metadata": {},
   "outputs": [],
   "source": [
    "def explain_delta(e1, e2, eg):\n",
    "    d = calculate_evaluator_defect(int(e1), int(e2), int(eg))\n",
    "    kind = {\n",
    "        -1: \"NGD — local steps green, composed task red\",\n",
    "        0: \"ZDR — local product agrees with global\",\n",
    "        1: \"PGD — local product red, global green\",\n",
    "    }[d]\n",
    "    print(f\"E1={int(e1)}  E2={int(e2)}  Eg={int(eg)}  =>  Delta_E={d}  ({kind})\")\n",
    "    return d\n",
    "\n",
    "if HAS_WIDGETS:\n",
    "    import ipywidgets as widgets\n",
    "    from IPython.display import display\n",
    "    print(\"Interactive: flip local and global verdicts. Headless runs skip this widget.\")\n",
    "    widgets.interact(explain_delta, e1=[0, 1], e2=[0, 1], eg=[0, 1])\n",
    "else:\n",
    "    print(\"Headless fallback — every Boolean triple:\")\n",
    "    for e1 in (0, 1):\n",
    "        for e2 in (0, 1):\n",
    "            for eg in (0, 1):\n",
    "                explain_delta(e1, e2, eg)\n"
   ]
  },
  {
   "cell_type": "markdown",
   "id": "9e73f81a",
   "metadata": {},
   "source": [
    "## 1. The Core Warning: Factorization $\\neq$ Correctness\n",
    "\n",
    "A central temptation in automated verification is to assume that if a pipeline shows **Zero Evaluator Defect** ($\\Delta_E \\equiv 0$) or **Zero Kernel Error** ($\\mathrm{RKE} = 0$), the system must be completely sound.\n",
    "\n",
    "This assumption is dangerously wrong.\n",
    "\n",
    "Recall the manuscript's central finding:\n",
    "> **Local green is not global correctness. Evaluator factorization is the condition under which declared local verdicts compose into the declared global verdict; factorization alone is not evidence of semantic correctness.**\n",
    "\n",
    "### Why can a broken system factorize?\n",
    "Consider a lazy or adversarial test engineer who writes evaluators that **always return 1 (Pass)**:\n",
    "- $E_1(\\gamma_1) = 1$ identically.\n",
    "- $E_2(\\gamma_2) = 1$ identically.\n",
    "- $E_g(\\gamma_2 \\star \\gamma_1) = 1$ identically.\n",
    "\n",
    "Does it factorize?\n",
    "$$E_g = 1 = 1 \\times 1 = E_1 \\cdot E_2 \\implies \\Delta_E = 0 \\quad (\\text{identically!})$$\n",
    "\n",
    "The residual $R_{\\mathrm{Eval}}$ is exactly zero! The composition theorem holds perfectly! Yet the agents could be generating completely unparseable garbage, and the test suite would happily stamp it **GREEN**.\n"
   ]
  },
  {
   "cell_type": "markdown",
   "id": "ed596d56",
   "metadata": {},
   "source": [
    "## 2. The Eight Epistemic Collapse Modes (§8, §9)\n",
    "\n",
    "In Sections 8 and 9, the paper catalogs how evaluators and boundary cuts can collapse into degenerate states. To prevent these collapses, `epk_core.py` provides the **`DetectorAdequacyGuard`**:\n",
    "\n",
    "| Collapse Mode | Condition | Why It Falsifies the Evaluation |\n",
    "| :--- | :--- | :--- |\n",
    "| **`VACUOUS_LOCAL`** | $E_1 \\equiv 1$ and $E_2 \\equiv 1$ on all traces | Local checks never fail; every integration bug is mechanically blamed on evaluator gluing defect ($\\Delta_E = -1$). |\n",
    "| **`ALL_REJECTING`** | $E_1 \\equiv 0$ or $E_2 \\equiv 0$ on all traces | Local product $E_1 E_2 \\equiv 0$. If $E_g \\equiv 0$, records $\\Delta_E \\equiv 0$, deceptively reporting zero defect on a dead system. |\n",
    "| **`OBSERVED_AGREEMENT`** | $E_g = E_1 E_2$ across all observed traces | Observed sample agreement between local product and global verdict; flags potential tautological coupling or bypassed integration, though sample agreement alone does not prove the implementation code was tautologically copied. |\n",
    "| **`CONSTANT_GLOBAL_REJECT`** | $E_g \\equiv 0$ on all traces | Global test rejects everything unconditionally. |\n",
    "| **`CONSTANT_GLOBAL_ACCEPT`** | $E_g \\equiv 1$ on all traces | Global test accepts everything unconditionally. |\n",
    "| **`CONSTANT_LOCAL_PRODUCT_ZERO`** | $E_1 E_2 \\equiv 0$ on all traces | No trace ever passes both local checks simultaneously. |\n",
    "| **`TRIVIAL_SLICE`** | Boundary slice $|B| \\le 1$ with terminal collapse | Intermediate checkpoint is not a genuine interior state cut (identity or terminal collapse). |\n",
    "| **`SINGLETON_SLICE_CUT_UNASSESSED`** | Boundary cut $|B| \\le 1$ with unconfirmed collapse | A singleton boundary cut without trajectory evidence confirming interior traversal. |\n"
   ]
  },
  {
   "cell_type": "code",
   "execution_count": null,
   "id": "87b4b523",
   "metadata": {
    "execution": {
     "iopub.execute_input": "2026-09-12T01:39:42.761474Z",
     "iopub.status.busy": "2026-09-12T01:39:42.761092Z",
     "iopub.status.idle": "2026-09-12T01:39:42.766388Z",
     "shell.execute_reply": "2026-09-12T01:39:42.765886Z"
    }
   },
   "outputs": [],
   "source": [
    "# 1. Fault Injection: Vacuous Local Validators\n",
    "# Adversary provides evaluators where local stages pass every trace unconditionally\n",
    "vacuous_traces = [\n",
    "    EvaluatorVerdictTriple(e1=1, e2=1, eg=1),\n",
    "    EvaluatorVerdictTriple(e1=1, e2=1, eg=0),  # NGD\n",
    "    EvaluatorVerdictTriple(e1=1, e2=1, eg=0),  # NGD\n",
    "]\n",
    "\n",
    "flags_vacuous = DetectorAdequacyGuard.audit(vacuous_traces)\n",
    "print(\"=== FAULT INJECTION 1: VACUOUS LOCAL VALIDATORS ===\")\n",
    "print(\"Injected traces where E1=1 and E2=1 identically.\")\n",
    "print(f\"Guard Audit Output: {[f.value for f in flags_vacuous]}\")\n",
    "assert DetectorAdequacyStatus.VACUOUS_LOCAL in flags_vacuous\n",
    "print(\"[INTERCEPTED] Guard successfully flagged vacuous evaluation!\")\n",
    "\n",
    "# 2. Fault Injection: All-Rejecting Collapse\n",
    "broken_traces = [\n",
    "    EvaluatorVerdictTriple(e1=0, e2=1, eg=0),\n",
    "    EvaluatorVerdictTriple(e1=0, e2=0, eg=0),\n",
    "]\n",
    "flags_broken = DetectorAdequacyGuard.audit(broken_traces)\n",
    "print(\"\\n=== FAULT INJECTION 2: ALL-REJECTING PIPELINE ===\")\n",
    "print(f\"Guard Audit Output: {[f.value for f in flags_broken]}\")\n",
    "assert DetectorAdequacyStatus.ALL_REJECTING in flags_broken\n",
    "print(\"[INTERCEPTED] Guard flagged false green on dead pipeline!\")\n",
    "\n",
    "# 3. Healthy Baseline: The Canonical Five-Trace Phone Test\n",
    "healthy_traces = make_five_trace_phone_test()\n",
    "flags_healthy = DetectorAdequacyGuard.audit(healthy_traces)\n",
    "print(\"\\n=== HEALTHY EVALUATION: FIVE-TRACE PHONE TEST ===\")\n",
    "print(f\"Guard Audit Output: {[f.value for f in flags_healthy]}\")\n",
    "assert flags_healthy == [DetectorAdequacyStatus.NO_LISTED_DEGENERACY_OBSERVED]\n",
    "print(\"[CLEARED] No listed degeneracy observed on fixture (detector adequacy is not certified)!\")\n"
   ]
  },
  {
   "cell_type": "code",
   "execution_count": null,
   "id": "16794d34",
   "metadata": {
    "execution": {
     "iopub.execute_input": "2026-09-12T01:39:42.769583Z",
     "iopub.status.busy": "2026-09-12T01:39:42.769181Z",
     "iopub.status.idle": "2026-09-12T01:39:42.775590Z",
     "shell.execute_reply": "2026-09-12T01:39:42.775114Z"
    }
   },
   "outputs": [],
   "source": [
    "# 4. Testing Singleton Boundary Slices\n",
    "a, b, c = State(\"Sa\"), State(\"Sb\"), State(\"Sc\")\n",
    "b_slice = BoundarySlice({b})\n",
    "\n",
    "# Case A: Singleton cut with no trajectory proof -> UNASSESSED\n",
    "flags_unassessed = DetectorAdequacyGuard.audit(healthy_traces, boundary_slice=b_slice, composed_trajectories=None)\n",
    "print(\"=== SINGLETON BOUNDARY CUT: NO TRAJECTORIES ===\")\n",
    "print(f\"Guard Audit Output: {[f.value for f in flags_unassessed]}\")\n",
    "assert DetectorAdequacyStatus.SINGLETON_SLICE_CUT_UNASSESSED in flags_unassessed\n",
    "\n",
    "# Case B: Singleton cut with genuine interior traversal -> UNASSESSED (interior confirmed, not trivial)\n",
    "comp_interior = ComposedTrajectory(\n",
    "    TrajectorySegment(a, b, (\"step1\",), raw_action=1.0),\n",
    "    TrajectorySegment(b, c, (\"step2\",), raw_action=1.0)\n",
    ")\n",
    "flags_interior = DetectorAdequacyGuard.audit(healthy_traces, boundary_slice=b_slice, composed_trajectories=[comp_interior])\n",
    "print(\"\\n=== SINGLETON BOUNDARY CUT: GENUINE INTERIOR TRAVERSAL ===\")\n",
    "print(f\"Guard Audit Output: {[f.value for f in flags_interior]}\")\n",
    "assert DetectorAdequacyStatus.SINGLETON_SLICE_CUT_UNASSESSED in flags_interior\n",
    "assert DetectorAdequacyStatus.TRIVIAL_SLICE not in flags_interior\n",
    "\n",
    "# Case C: Confirmed terminal collapse -> TRIVIAL_SLICE\n",
    "comp_terminal = ComposedTrajectory(\n",
    "    TrajectorySegment(a, c, (\"step1\",), raw_action=1.0),\n",
    "    TrajectorySegment(c, c, (), raw_action=0.0)\n",
    ")\n",
    "flags_terminal = DetectorAdequacyGuard.audit(healthy_traces, boundary_slice=BoundarySlice({c}), composed_trajectories=[comp_terminal])\n",
    "print(\"\\n=== SINGLETON BOUNDARY CUT: CONFIRMED TERMINAL COLLAPSE ===\")\n",
    "print(f\"Guard Audit Output: {[f.value for f in flags_terminal]}\")\n",
    "assert DetectorAdequacyStatus.TRIVIAL_SLICE in flags_terminal\n",
    "print(\"\\n[VERIFIED] DetectorAdequacyGuard enforces precise singleton distinction!\")\n"
   ]
  },
  {
   "cell_type": "code",
   "execution_count": null,
   "id": "e1d740cb",
   "metadata": {
    "execution": {
     "iopub.execute_input": "2026-09-12T01:39:42.777855Z",
     "iopub.status.busy": "2026-09-12T01:39:42.777707Z",
     "iopub.status.idle": "2026-09-12T01:39:42.913770Z",
     "shell.execute_reply": "2026-09-12T01:39:42.913122Z"
    }
   },
   "outputs": [],
   "source": [
    "# Compute Evaluation Test Suite Health dynamically from actual audit results\n",
    "b_slice_terminal = BoundarySlice({State(\"Sc\")})\n",
    "comp_terminal_case = ComposedTrajectory(\n",
    "    TrajectorySegment(State(\"Sa\"), State(\"Sc\"), (\"step1\",), raw_action=1.0),\n",
    "    TrajectorySegment(State(\"Sc\"), State(\"Sc\"), (), raw_action=0.0)\n",
    ")\n",
    "\n",
    "audit_cases_defs = [\n",
    "    (\"No Listed Degeneracy (Phone Test)\", make_five_trace_phone_test(), None, None),\n",
    "    (\"Vacuous Local Checks\", vacuous_traces, None, None),\n",
    "    (\"All-Rejecting Evaluators\", broken_traces, None, None),\n",
    "    (\"Observed Agreement\", [EvaluatorVerdictTriple(1, 1, 1), EvaluatorVerdictTriple(0, 1, 0)], None, None),\n",
    "    (\"Constant Global Accept\", [EvaluatorVerdictTriple(1, 0, 1), EvaluatorVerdictTriple(0, 1, 1)], None, None),\n",
    "    (\"Terminal Slice Collapse\", healthy_traces, b_slice_terminal, [comp_terminal_case]),\n",
    "]\n",
    "\n",
    "flag_labels = [\n",
    "    \"NO_LISTED_DEGENERACY_OBSERVED\",\n",
    "    \"VACUOUS_LOCAL\",\n",
    "    \"ALL_REJECTING\",\n",
    "    \"OBSERVED_AGREEMENT_SAMPLE_LEVEL\",\n",
    "    \"CONSTANT_GLOBAL_ACCEPT\",\n",
    "    \"TRIVIAL_SLICE\",\n",
    "]\n",
    "\n",
    "audit_cases = [case[0] for case in audit_cases_defs]\n",
    "status_matrix = np.zeros((len(audit_cases_defs), len(flag_labels)), dtype=int)\n",
    "\n",
    "for i, (name, traces, b_sl, c_trajs) in enumerate(audit_cases_defs):\n",
    "    flags = DetectorAdequacyGuard.audit(traces, boundary_slice=b_sl, composed_trajectories=c_trajs)\n",
    "    for j, flag_name in enumerate(flag_labels):\n",
    "        target_status = getattr(DetectorAdequacyStatus, flag_name)\n",
    "        if target_status in flags:\n",
    "            status_matrix[i, j] = 1\n",
    "\n",
    "fig, ax = plt.subplots(figsize=(9, 4.5), dpi=120)\n",
    "im = ax.imshow(status_matrix, cmap=\"Blues\", aspect=\"auto\")\n",
    "\n",
    "flag_display_labels = [\n",
    "    \"NO_LISTED_DEGENERACY\",\n",
    "    \"VACUOUS_LOCAL\",\n",
    "    \"ALL_REJECTING\",\n",
    "    \"OBSERVED_AGREEMENT\",\n",
    "    \"CONSTANT_GLOBAL_ACCEPT\",\n",
    "    \"TRIVIAL_SLICE\",\n",
    "]\n",
    "\n",
    "ax.set_xticks(np.arange(len(flag_display_labels)))\n",
    "ax.set_yticks(np.arange(len(audit_cases)))\n",
    "ax.set_xticklabels(flag_display_labels, rotation=35, ha=\"right\", fontsize=9, fontweight=\"bold\")\n",
    "ax.set_yticklabels(audit_cases, fontsize=9.5, fontweight=\"bold\")\n",
    "ax.set_title(\"DetectorAdequacyGuard: Computed Audit & Interception Matrix\", fontsize=11, fontweight=\"bold\")\n",
    "\n",
    "for i in range(len(audit_cases)):\n",
    "    for j in range(len(flag_labels)):\n",
    "        text = \"FLAGGED\" if status_matrix[i, j] == 1 and j > 0 else (\"CLEAR\" if status_matrix[i, j] == 1 else \"\")\n",
    "        color = \"white\" if status_matrix[i, j] == 1 else \"black\"\n",
    "        ax.text(j, i, text, ha=\"center\", va=\"center\", color=color, fontweight=\"bold\", fontsize=8.5)\n",
    "\n",
    "plt.tight_layout()\n",
    "plt.show()\n"
   ]
  },
  {
   "cell_type": "markdown",
   "id": "71df2375",
   "metadata": {},
   "source": [
    "## 3. Mandatory Claim Hygiene: CAN-Show vs CANNOT-Show\n",
    "\n",
    "### What this guard CAN show:\n",
    "- Detects whether an evaluation suite exhibits known structural collapses (vacuity, all-rejection, observed agreement / potential tautological coupling, constant outputs, or unassessed cuts).\n",
    "- Note: A clean audit (`NO_LISTED_DEGENERACY_OBSERVED`) confirms the absence of listed structural collapses on the sample, but adequacy is not certified: a green reading is never self-certifying.\n",
    "- Ensures that zero-defect readings ($R_{\\mathrm{Eval}} = 0$) are not celebrated when the evaluation setup is degenerate.\n",
    "- Provides an audit preflight reporting structural warnings before computing higher-level reliability metrics; downstream pipelines must enforce gating policies when flags are present.\n",
    "\n",
    "### What this guard CANNOT show:\n",
    "- Does **not** prove that passing evaluators are semantically optimal or bug-free (a subtle semantic bug can evade both local and global checks without triggering structural collapse).\n",
    "- Does **not** eliminate the need for human domain review of test cases and prompts.\n"
   ]
  },
  {
   "cell_type": "markdown",
   "id": "39a7333f",
   "metadata": {},
   "source": [
    "## 4. Student Exercises\n",
    "\n",
    "### Exercise 1: Spot the Flaw\n",
    "An engineering team reports:\n",
    "*\"Our local tests pass 100% of the time ($\\mathrm{LPR}=1.0$), and our global test passes 80% of the time ($\\mathrm{GPR}=0.80$). Therefore, our agents have an 80% success rate and our evaluation is completely healthy.\"*\n",
    "\n",
    "What flag will `DetectorAdequacyGuard` raise, and why is their conclusion flawed?\n",
    "\n",
    "<details>\n",
    "<summary><b>Click to see the solution for Exercise 1</b></summary>\n",
    "\n",
    "- **Flag:** `DetectorAdequacyStatus.VACUOUS_LOCAL`.\n",
    "- **Flaw:** No local rejection was observed on this sample ($\\mathrm{LPR}=1.0$). The sample does not establish that the local evaluators discriminate relevant failure cases. While this does not prove the evaluator code is constant across all possible inputs, it warrants flagging `VACUOUS_LOCAL` and requiring counterexample/rejection evidence before relying on the local verdicts.\n",
    "- As a consequence, every single one of the $20\\%$ global failures is mechanically branded as an evaluator gluing defect ($\\Delta_E = -1$, NGD).\n",
    "- In reality, the agents may simply have written broken code that failed to run. The local tests were vacuous.\n",
    "</details>\n",
    "\n",
    "### Exercise 2: Tautological Integration\n",
    "A developer creates an integration test $E_g$ by calling `assert test_stage1() and test_stage2()`.\n",
    "What happens to $\\Delta_E$, and what does the guard report?\n",
    "\n",
    "<details>\n",
    "<summary><b>Click to see the solution for Exercise 2</b></summary>\n",
    "\n",
    "- Since $E_g := E_1 \\cdot E_2$, by algebraic definition:  \n",
    "  $$\\Delta_E = E_g - E_1 E_2 = E_1 E_2 - E_1 E_2 = 0$$\n",
    "- The gluing defect $\\Delta_E$ is identically zero on every possible trace!\n",
    "- The guard flags `OBSERVED_AGREEMENT_SAMPLE_LEVEL` (or potential tautological coupling), catching the fact that no genuine end-to-end integration distinction was observed on the sample.\n",
    "</details>\n"
   ]
  },
  {
   "cell_type": "markdown",
   "id": "8d640ad0",
   "metadata": {},
   "source": [
    "---\n",
    "## Anchors & Provenance\n",
    "\n",
    "- **Paper Sections:** §8 (GTOC/GTLA Compliance Note — Detector Adequacy), §9 (Threats to Validity — Threats 6 and 7), §9.5 (Falsification Criteria).\n",
    "- **Claim Ledger IDs:** H1 (Detector adequacy audit), H2 (Collapse conditions).\n",
    "- **Code Artifacts:** `epk_core.DetectorAdequacyStatus`, `epk_core.DetectorAdequacyGuard`.\n",
    "- **Lean 4 Mechanization:**\n",
    "  - `PaperAE004.H2_structural_guard_implies_ngd_strictly_below_global_failure` in `lean4/lggr_i_evaluated_path_kernels.lean`\n",
    "  - `PaperAE004.E16_bool_dashboard_cannot_be_exact` in `lean4/lggr_i_evaluated_path_kernels.lean`\n",
    "- **Next Step:** Open [`05_cancellation_and_poe_vs_moe.ipynb`](05_cancellation_and_poe_vs_moe.ipynb) to investigate aggregate defect cancellation, Product-of-Experts vs Mixture-of-Experts, and verification scaling laws.\n"
   ]
  }
 ],
 "metadata": {
  "language_info": {
   "codemirror_mode": {
    "name": "ipython",
    "version": 3
   },
   "file_extension": ".py",
   "mimetype": "text/x-python",
   "name": "python",
   "nbconvert_exporter": "python",
   "pygments_lexer": "ipython3",
   "version": "3.14.2"
  }
 },
 "nbformat": 4,
 "nbformat_minor": 5
}

```

## `atlas/archive/100_lggr/010_lggr_i_evaluated_path_kernels/jupyter_notebooks/05_cancellation_and_poe_vs_moe.ipynb`

- original: `atlas/archive/100_lggr/010_lggr_i_evaluated_path_kernels/jupyter_notebooks/05_cancellation_and_poe_vs_moe.ipynb`
- sha256: `797121ec869326fdad596b32fb1eefac62cdff03a754d61cc56a9e3bb30cd53f`
- words: 2009

```text
{
 "cells": [
  {
   "cell_type": "markdown",
   "id": "cc305e84",
   "metadata": {},
   "source": [
    "# 05 — Cancellation, Products of Experts, and Verification Scaling\n",
    "## Defect Cancellation Caveats, PoE vs MoE Trade-Offs, and Optimal Verification Density\n",
    "\n",
    "**Series:** `001_finite_obstruction_calculus` / `012_lggr_i_evaluated_path_kernels`  \n",
    "**Author:** Jeremy H. Carroll  \n",
    "**Status:** Living Educational Supplement  \n",
    "**Anchor Tag:** `sealed-derivation-v1` (`3100c4e`, cut 2026-08-17)\n",
    "\n",
    "---\n",
    "\n",
    "> ### **Claim-Typing Legend**\n",
    "> - **[Pinned]**: Verified directly by executable Python functions in `code/epk_core.py` and passing test suites.\n",
    "> - **[Proved]**: Mechanized in Lean 4 under `PaperAE004` (reported kernel axioms: `propext`, `Classical.choice`, `Quot.sound` or axiom-free).\n",
    "> - **[Declared]**: An operational definition, architectural parameter, or illustrative teaching model chosen by the author.\n",
    "> - **[Open]**: A mathematical or empirical question not discharged in this package.\n"
   ]
  },
  {
   "cell_type": "code",
   "execution_count": null,
   "id": "8c57725f",
   "metadata": {
    "execution": {
     "iopub.execute_input": "2026-09-12T01:39:44.942106Z",
     "iopub.status.busy": "2026-09-12T01:39:44.941744Z",
     "iopub.status.idle": "2026-09-12T01:39:45.683835Z",
     "shell.execute_reply": "2026-09-12T01:39:45.683088Z"
    }
   },
   "outputs": [],
   "source": [
    "from pathlib import Path\n",
    "import sys\n",
    "import numpy as np\n",
    "import pandas as pd\n",
    "import matplotlib.pyplot as plt\n",
    "from IPython.display import display, HTML, Markdown\n",
    "\n",
    "nb_dir = Path.cwd().resolve()\n",
    "if (nb_dir / \"epk_nb.py\").is_file():\n",
    "    sys.path.insert(0, str(nb_dir))\n",
    "elif (nb_dir / \"jupyter_notebooks\" / \"epk_nb.py\").is_file():\n",
    "    sys.path.insert(0, str(nb_dir / \"jupyter_notebooks\"))\n",
    "from epk_nb import import_epk, widgets_available\n",
    "\n",
    "epk = import_epk()\n",
    "HAS_WIDGETS = widgets_available()\n",
    "\n",
    "from epk_core import *  # shipped names; notebooks must not reimplement the engine\n",
    "\n",
    "print(\"Python ready.\")\n",
    "print(\"epk_core imported from shipped code/ (filesystem path omitted).\")\n",
    "print(\"HAS_WIDGETS =\", HAS_WIDGETS)\n"
   ]
  },
  {
   "cell_type": "code",
   "execution_count": null,
   "id": "e3b7eef9",
   "metadata": {},
   "outputs": [],
   "source": [
    "def explain_delta(e1, e2, eg):\n",
    "    d = calculate_evaluator_defect(int(e1), int(e2), int(eg))\n",
    "    kind = {\n",
    "        -1: \"NGD — local steps green, composed task red\",\n",
    "        0: \"ZDR — local product agrees with global\",\n",
    "        1: \"PGD — local product red, global green\",\n",
    "    }[d]\n",
    "    print(f\"E1={int(e1)}  E2={int(e2)}  Eg={int(eg)}  =>  Delta_E={d}  ({kind})\")\n",
    "    return d\n",
    "\n",
    "if HAS_WIDGETS:\n",
    "    import ipywidgets as widgets\n",
    "    from IPython.display import display\n",
    "    print(\"Interactive: flip local and global verdicts. Headless runs skip this widget.\")\n",
    "    widgets.interact(explain_delta, e1=[0, 1], e2=[0, 1], eg=[0, 1])\n",
    "else:\n",
    "    print(\"Headless fallback — every Boolean triple:\")\n",
    "    for e1 in (0, 1):\n",
    "        for e2 in (0, 1):\n",
    "            for eg in (0, 1):\n",
    "                explain_delta(e1, e2, eg)\n"
   ]
  },
  {
   "cell_type": "markdown",
   "id": "fd56185e",
   "metadata": {},
   "source": [
    "## 1. The Aggregate Cancellation Caveat (§4)\n",
    "\n",
    "In Section 4 of the paper, we prove a vital mathematical asymmetry:\n",
    "\n",
    "$$\\Delta_E(\\gamma) \\equiv 0 \\implies R_{\\mathrm{Eval}} = 0 \\qquad \\text{BUT} \\qquad R_{\\mathrm{Eval}} = 0 \\not\\implies \\Delta_E(\\gamma) \\equiv 0$$\n",
    "\n",
    "- If evaluators factorize pointwise everywhere ($\\Delta_E = 0$ for all paths), then the Evaluator Residual $R_{\\mathrm{Eval}}$ is guaranteed to be zero.\n",
    "- **However, if $R_{\\mathrm{Eval}} = 0$, you CANNOT assume evaluators factorize!**\n",
    "\n",
    "### Why? Defect Cancellation\n",
    "Recall the formula for the action residual:\n",
    "$$R_{\\mathrm{Eval}} = \\sum_{\\gamma} \\Delta_E(\\gamma) \\cdot e^{-\\beta \\mathcal{A}[\\gamma]}$$\n",
    "\n",
    "Because $\\Delta_E \\in \\{-1, 0, +1\\}$ is **signed**, a path with a Positive Gluing Defect ($\\Delta_E = +1$) can mathematically cancel out a path with a Negative Gluing Defect ($\\Delta_E = -1$) if their weighted costs match!\n",
    "\n",
    "Let's build this exact counterexample in code:\n"
   ]
  },
  {
   "cell_type": "code",
   "execution_count": null,
   "id": "6cd32ae9",
   "metadata": {
    "execution": {
     "iopub.execute_input": "2026-09-12T01:39:45.687532Z",
     "iopub.status.busy": "2026-09-12T01:39:45.687153Z",
     "iopub.status.idle": "2026-09-12T01:39:45.693464Z",
     "shell.execute_reply": "2026-09-12T01:39:45.692399Z"
    }
   },
   "outputs": [],
   "source": [
    "# Set up 2 paths with identical actions (A = 1.0), but opposite defects:\n",
    "s_a, s_b1, s_b2, s_c = map(State, [\"Sa\", \"Sb1\", \"Sb2\", \"Sc\"])\n",
    "\n",
    "# Path 1: Sa -> Sb1 -> Sc (Action: 0.5 + 0.5 = 1.0)\n",
    "p1_left = TrajectorySegment(s_a, s_b1, (\"step1_a\",), raw_action=0.5)\n",
    "p1_right = TrajectorySegment(s_b1, s_c, (\"step2_a\",), raw_action=0.5)\n",
    "comp1 = ComposedTrajectory(p1_left, p1_right)\n",
    "\n",
    "# Path 2: Sa -> Sb2 -> Sc (Action: 0.5 + 0.5 = 1.0)\n",
    "p2_left = TrajectorySegment(s_a, s_b2, (\"step1_b\",), raw_action=0.5)\n",
    "p2_right = TrajectorySegment(s_b2, s_c, (\"step2_b\",), raw_action=0.5)\n",
    "comp2 = ComposedTrajectory(p2_left, p2_right)\n",
    "\n",
    "# Evaluator setup designed to create exact cancellation:\n",
    "# Path 1 has PGD: Local fails (E1=0), Global passes (Eg=1) -> Delta_E = +1\n",
    "# Path 2 has NGD: Local passes (E1=1, E2=1), Global fails (Eg=0) -> Delta_E = -1\n",
    "eval_set_cancelling = EvaluatorSet(\n",
    "    eval_1=lambda seg: 0 if seg == p1_left else 1,\n",
    "    eval_2=lambda seg: 1,\n",
    "    eval_g=lambda comp: 1 if comp == comp1 else 0\n",
    ")\n",
    "\n",
    "# Compute Evaluator Residual\n",
    "r_eval = EvaluatedPathKernel.compute_action_evaluator_residual([comp1, comp2], eval_set_cancelling, beta=1.0)\n",
    "\n",
    "print(f\"Path 1 (PGD) Defect contribution: +1 * exp(-1.0) = +{np.exp(-1.0):.6f}\")\n",
    "print(f\"Path 2 (NGD) Defect contribution: -1 * exp(-1.0) = -{np.exp(-1.0):.6f}\")\n",
    "print(f\"Net Aggregate Residual R_Eval    : {r_eval:.1e}\")\n",
    "\n",
    "assert abs(r_eval) < 1e-15\n",
    "print(\"\\n[CAUTION CONFIRMED] R_Eval is EXACTLY ZERO, yet 100% of paths have evaluator defects!\")\n"
   ]
  },
  {
   "cell_type": "markdown",
   "id": "a8b305b6",
   "metadata": {},
   "source": [
    "## 2. Verification Architecture: Product-of-Experts vs Mixture-of-Experts (§6.3)\n",
    "\n",
    "When designing multi-agent verification pipelines, how should we combine multiple verifiers or reviewers?\n",
    "\n",
    "### Product of Experts (PoE) — The High-Security Gate\n",
    "In a Product of Experts architecture, all $K$ verifiers must agree to accept a solution:\n",
    "$$E_{\\mathrm{PoE}}(\\gamma) = \\prod_{e=1}^K E_e(\\gamma)$$\n",
    "\n",
    "For probabilistic candidate distributions:\n",
    "$$p_{\\mathrm{PoE}}(W) = \\frac{\\prod_{e=1}^K p_e(W)}{\\sum_\\eta \\prod_{e=1}^K p_e(\\eta)}$$\n",
    "\n",
    "- **Strength:** Unforgiving precision. If even one expert spots a critical bug ($p_e = 0$), the entire candidate is suppressed.\n",
    "- **Failure Mode:** **Refusal Accumulation**. If each reviewer has an independent false-rejection rate of $5\\%$, a pipeline with $K=5$ reviewers will reject good solutions with probability $1 - (0.95)^5 \\approx 22.6\\%$!\n",
    "\n",
    "### Mixture of Experts (MoE) — Robust Consensus\n",
    "In a Mixture of Experts architecture, verdicts or scores are combined via weighted routing or threshold voting:\n",
    "$$E_{\\mathrm{MoE}}(\\gamma) = \\sum_{e=1}^K w_e E_e(\\gamma)$$\n",
    "\n",
    "- **Strength:** High throughput, resilient to individual noisy reviewers.\n",
    "- **Failure Mode:** Stealth minority failure. If 2 reviewers miss a security flaw that 1 reviewer caught, majority voting accepts the flawed code.\n"
   ]
  },
  {
   "cell_type": "code",
   "execution_count": null,
   "id": "2518bfbf",
   "metadata": {
    "execution": {
     "iopub.execute_input": "2026-09-12T01:39:45.696680Z",
     "iopub.status.busy": "2026-09-12T01:39:45.696314Z",
     "iopub.status.idle": "2026-09-12T01:39:45.713768Z",
     "shell.execute_reply": "2026-09-12T01:39:45.713134Z"
    }
   },
   "outputs": [],
   "source": [
    "# Candidate Ensemble: 3 candidate solutions evaluated by 3 expert judges\n",
    "# Candidate 0: Solid consensus [0.8, 0.7, 0.9]\n",
    "# Candidate 1: One expert rejects [0.9, 0.0, 0.8]  (Hard refusal!)\n",
    "# Candidate 2: Mediocre approval [0.4, 0.5, 0.4]\n",
    "\n",
    "candidates = [\n",
    "    [0.8, 0.7, 0.9],\n",
    "    [0.9, 0.0, 0.8],\n",
    "    [0.4, 0.5, 0.4]\n",
    "]\n",
    "\n",
    "poe_dist = ReliabilityModels.normalized_product_of_experts(candidates)\n",
    "\n",
    "df_poe = pd.DataFrame({\n",
    "    \"Candidate\": [\"Candidate 0 (Consensus)\", \"Candidate 1 (Single Flaw)\", \"Candidate 2 (Mediocre)\"],\n",
    "    \"Expert 1\": [0.8, 0.9, 0.4],\n",
    "    \"Expert 2\": [0.7, 0.0, 0.5],\n",
    "    \"Expert 3\": [0.9, 0.8, 0.4],\n",
    "    \"Raw PoE Product\": [0.8*0.7*0.9, 0.9*0.0*0.8, 0.4*0.5*0.4],\n",
    "    \"Normalized PoE Share\": [f\"{p:.1%}\" for p in poe_dist]\n",
    "})\n",
    "\n",
    "print(\"=== NORMALIZED PRODUCT-OF-EXPERTS (PoE) DISTRIBUTION ===\")\n",
    "df_poe\n",
    "# Assert expected normalized PoE shares:\n",
    "assert abs(sum(poe_dist) - 1.0) < 1e-12\n",
    "assert poe_dist[1] == 0.0  # exact zero for hard-refused candidate\n",
    "assert abs(poe_dist[0] - (0.504 / 0.584)) < 1e-12\n",
    "assert abs(poe_dist[2] - (0.080 / 0.584)) < 1e-12\n",
    "\n"
   ]
  },
  {
   "cell_type": "markdown",
   "id": "f4064382",
   "metadata": {},
   "source": [
    "## 3. Optimal Verification Density: Why More Tests Can Hurt (§6.2)\n",
    "\n",
    "Should we run every test and verify every intermediate step?\n",
    "\n",
    "In Section 6.2, we model net task success $S(\\alpha)$ as a function of **active tool/expert support density** $\\alpha \\in [0, 1]$ (the fraction of active tools or expert validators engaged in orchestration):\n",
    "\n",
    "$$S(\\alpha) = C(\\alpha) \\cdot (1 - D(\\alpha))$$\n",
    "\n",
    "- **$C(\\alpha)$ (Coverage):** Increases with $\\alpha$. More verification checks catch more bugs.\n",
    "- **$D(\\alpha)$ (Friction / Defect Accumulation):** Increases with $\\alpha$. More verification checks cause context bloat, false refusals, latency timeouts, and evaluator gluing defects.\n",
    "\n",
    "### The Interior First-Order Condition (FOC)\n",
    "Taking the derivative with respect to $\\alpha$ and setting $S'(\\alpha) = 0$, any interior optimal verification density $\\alpha^*$ satisfies:\n",
    "\n",
    "$$C'(\\alpha^*) \\cdot (1 - D(\\alpha^*)) = C(\\alpha^*) \\cdot D'(\\alpha^*)$$\n",
    "\n",
    "**Intuition:** At the optimum, the marginal coverage gained from adding one more test exactly equals the marginal loss from evaluator friction and false rejections!\n"
   ]
  },
  {
   "cell_type": "code",
   "execution_count": null,
   "id": "1e23878c",
   "metadata": {
    "execution": {
     "iopub.execute_input": "2026-09-12T01:39:45.716744Z",
     "iopub.status.busy": "2026-09-12T01:39:45.716557Z",
     "iopub.status.idle": "2026-09-12T01:39:46.146503Z",
     "shell.execute_reply": "2026-09-12T01:39:46.145640Z"
    }
   },
   "outputs": [],
   "source": [
    "# Visualizing Verification Trade-Offs\n",
    "alpha = np.linspace(0.01, 0.99, 200)\n",
    "\n",
    "# Illustrative model: Coverage C(alpha) = alpha^0.5 (diminishing returns)\n",
    "# Defect friction D(alpha) = 0.6 * alpha^1.5 (accelerating friction)\n",
    "C = np.sqrt(alpha)\n",
    "D = 0.6 * (alpha ** 1.5)\n",
    "S = C * (1.0 - D)\n",
    "\n",
    "# Find numerical optimum\n",
    "opt_idx = np.argmax(S)\n",
    "alpha_opt = alpha[opt_idx]\n",
    "s_opt = S[opt_idx]\n",
    "\n",
    "fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(12, 4.8), dpi=120)\n",
    "\n",
    "# Panel 1: The Activation-Density Optimum\n",
    "ax1.plot(alpha, C, 'b--', label=r\"Coverage $C(\\alpha) = \\sqrt{\\alpha}$\", linewidth=1.8)\n",
    "ax1.plot(alpha, D, 'r:', label=r\"Friction $D(\\alpha) = 0.6 \\alpha^{1.5}$\", linewidth=1.8)\n",
    "ax1.plot(alpha, S, 'g-', label=r\"Net Success $S(\\alpha) = C(1 - D)$\", linewidth=2.5)\n",
    "ax1.axvline(alpha_opt, color='black', linestyle='-.', alpha=0.7, label=f\"Optimum $\\\\alpha^* = {alpha_opt:.2f}$\")\n",
    "ax1.scatter([alpha_opt], [s_opt], color='green', s=80, zorder=5)\n",
    "\n",
    "ax1.set_xlabel(r\"Active Support Density $\\alpha$\", fontsize=11, fontweight='bold')\n",
    "ax1.set_ylabel(\"Probability / Rate\", fontsize=11, fontweight='bold')\n",
    "ax1.set_title(\"(a) Optimal Verification Density Trade-Off\", fontsize=11, fontweight='bold')\n",
    "ax1.legend(loc=\"lower left\", fontsize=9)\n",
    "ax1.grid(True, linestyle=':', alpha=0.6)\n",
    "\n",
    "# Panel 2: PoE Refusal Accumulation as Experts (K) Grow\n",
    "K_vals = np.arange(1, 15)\n",
    "p_individual = 0.95  # 95% pass rate per individual expert\n",
    "poe_pass = p_individual ** K_vals\n",
    "poe_refusal = 1.0 - poe_pass\n",
    "\n",
    "ax2.plot(K_vals, poe_pass, 'o-', color='#2b5c8f', label=r\"PoE Acceptance $p^K$\", linewidth=2)\n",
    "ax2.plot(K_vals, poe_refusal, 's--', color='#d95f02', label=r\"Complementary Refusal $1 - p^K$\", linewidth=2)\n",
    "ax2.set_xlabel(\"Number of Expert Evaluators (K)\", fontsize=11, fontweight='bold')\n",
    "ax2.set_ylabel(\"Probability\", fontsize=11, fontweight='bold')\n",
    "ax2.set_title(r\"(b) PoE Refusal Accumulation ($p=0.95$)\", fontsize=11, fontweight='bold')\n",
    "ax2.set_xticks(K_vals)\n",
    "ax2.legend(fontsize=9.5)\n",
    "ax2.grid(True, linestyle=':', alpha=0.6)\n",
    "\n",
    "plt.tight_layout()\n",
    "plt.show()\n"
   ]
  },
  {
   "cell_type": "markdown",
   "id": "7c875626",
   "metadata": {},
   "source": [
    "## 4. Mandatory Claim Hygiene: CAN-Show vs CANNOT-Show\n",
    "\n",
    "### What this model CAN show:\n",
    "- Shows that aggregate zero-residual ($R_{\\mathrm{Eval}} = 0$) can arise from cancellation between positive and negative defects, rather than pointwise alignment.\n",
    "- Shows that under an independent per-expert pass model, Product-of-Experts ensembles exponentially accumulate false refusals ($1 - p^K$) as the number of experts $K$ grows.\n",
    "- Formulates the exact first-order condition $C'(1-D) = CD'$ governing interior optimal verification density.\n",
    "\n",
    "### What this model CANNOT show:\n",
    "- Does **not** claim that real LLM workflows follow exact square-root coverage curves (the activation model is a pedagogical formulation).\n",
    "- Does **not** prove that quasi-concavity holds unconditionally without checking second-order derivative signs (see Section 6.2 single-crossing condition).\n"
   ]
  },
  {
   "cell_type": "markdown",
   "id": "ad1a0c40",
   "metadata": {},
   "source": [
    "## 5. Student Exercises\n",
    "\n",
    "### Exercise 1: Spotting False Cancellation\n",
    "You run an EPK audit on a 100-trace agent benchmark and get $R_{\\mathrm{Eval}} = 0.0000$.\n",
    "Before declaring victory, what two checks must you perform?\n",
    "\n",
    "<details>\n",
    "<summary><b>Click to see the solution for Exercise 1</b></summary>\n",
    "\n",
    "1. **Check Pointwise Defect Counts:** Verify that $\\mathrm{NGD}_{\\mathrm{count}} = 0$ and $\\mathrm{PGD}_{\\mathrm{count}} = 0$ (confirming $\\mathrm{ZDR} = 100\\%$), rather than $\\mathrm{NGD}_{\\mathrm{count}} = \\mathrm{PGD}_{\\mathrm{count}} > 0$ cancelling out.\n",
    "2. **Run `DetectorAdequacyGuard.audit()`:** Verify that the evaluators are not degenerate (e.g. constant all-rejecting or tautological coupling).\n",
    "</details>\n",
    "\n",
    "### Exercise 2: PoE Calibration\n",
    "If an agent pipeline chains $K = 8$ independent reviewers, each with a $98\\%$ acceptance rate on valid code ($p = 0.98$):\n",
    "What is the probability that a completely correct solution is wrongly rejected by the pipeline?\n",
    "\n",
    "<details>\n",
    "<summary><b>Click to see the solution for Exercise 2</b></summary>\n",
    "\n",
    "- Pipeline acceptance rate: $P_{\\mathrm{accept}} = p^K = (0.98)^8 \\approx 0.8508 \\quad (85.1\\%)$.\n",
    "- Probability of wrongful refusal:  \n",
    "  $$P_{\\mathrm{refuse}} = 1 - p^K = 1 - 0.8508 = 0.1492 \\quad (14.9\\%)$$\n",
    "- Even with very accurate reviewers ($98\\%$), nearly $15\\%$ of good solutions are rejected purely through refusal accumulation!\n",
    "</details>\n"
   ]
  },
  {
   "cell_type": "markdown",
   "id": "f974bd37",
   "metadata": {},
   "source": [
    "---\n",
    "## Anchors & Provenance\n",
    "\n",
    "- **Paper Sections:** §4 (Evaluator Gluing Defect & Residual), §6.2 (Activation Density & Optimal Verification), §6.3 (Product-of-Experts vs Mixture-of-Experts), §11 (Proposal-Cost-Risk Kernels).\n",
    "- **Claim Ledger IDs:** D4 (Cancellation not pointwise zero), F2 (Activation FOC), F4 (Product-of-Experts normalized distribution), F5 (PoE vs MoE positioning).\n",
    "- **Code Artifacts:** `epk_core.ReliabilityModels`, `epk_core.EvaluatedPathKernel.compute_action_evaluator_residual`.\n",
    "- **Lean 4 Mechanization:**\n",
    "  - `PaperAE004.D4_cancellation_not_pointwise_zero` in `lean4/lggr_i_evaluated_path_kernels.lean`\n",
    "  - `PaperAE004.P5_proposal_weighted_composition_under_G1_G2_G3_G4` in `lean4/lggr_i_evaluated_path_kernels.lean`\n",
    "- **Next Step:** Open [`06_reviewer_reference_verification.ipynb`](06_reviewer_reference_verification.ipynb) for the headless peer reviewer verification harness.\n"
   ]
  }
 ],
 "metadata": {
  "language_info": {
   "codemirror_mode": {
    "name": "ipython",
    "version": 3
   },
   "file_extension": ".py",
   "mimetype": "text/x-python",
   "name": "python",
   "nbconvert_exporter": "python",
   "pygments_lexer": "ipython3",
   "version": "3.14.2"
  }
 },
 "nbformat": 4,
 "nbformat_minor": 5
}

```

## `atlas/archive/100_lggr/010_lggr_i_evaluated_path_kernels/jupyter_notebooks/06_reviewer_reference_verification.ipynb`

- original: `atlas/archive/100_lggr/010_lggr_i_evaluated_path_kernels/jupyter_notebooks/06_reviewer_reference_verification.ipynb`
- sha256: `d7104af6c55bae4eaee3158a308d90392dfda35ca2045e9345daf9834ecd5a02`
- words: 611

```text
{
 "cells": [
  {
   "cell_type": "markdown",
   "id": "falsify-title",
   "metadata": {},
   "source": [
    "# Falsify the finite claims\n",
    "\n",
    "This lesson attacks the two places where a superficially plausible check can pass: an incomplete G1 path family and cancellation of signed defects.\n",
    "\n",
    "![Finite defect diagnostics](../public_export/figure_lggr_phase_boundary.png)"
   ]
  },
  {
   "cell_type": "code",
   "execution_count": null,
   "id": "falsify-setup",
   "metadata": {},
   "outputs": [],
   "source": [
    "from epk_nb import import_epk, widgets_available\n",
    "import matplotlib.pyplot as plt\n",
    "\n",
    "epk = import_epk()\n",
    "HAS_WIDGETS = widgets_available()"
   ]
  },
  {
   "cell_type": "markdown",
   "id": "falsify-g1-text",
   "metadata": {},
   "source": [
    "## Falsifier 1: test the converse of G1\n",
    "\n",
    "If the global-path list is empty, the sentence ‘every observed global path splits’ is vacuously true. It is still insufficient when compatible left and right segments exist. The bijection requires their concatenation to occur exactly once."
   ]
  },
  {
   "cell_type": "code",
   "execution_count": null,
   "id": "falsify-g1",
   "metadata": {},
   "outputs": [],
   "source": [
    "a, b, c = map(epk.State, ['a', 'b', 'c'])\n",
    "left = epk.TrajectorySegment(a, b, ('left',))\n",
    "right = epk.TrajectorySegment(b, c, ('right',))\n",
    "boundary = epk.BoundarySlice({b})\n",
    "valid, violations = boundary.validate_unique_decomposition(\n",
    "    [], left_segments=[left], right_segments=[right]\n",
    ")\n",
    "print({'G1': valid, 'violations': violations})\n",
    "assert not valid\n",
    "assert any('Missing Cartesian product trajectory' in message for message in violations)"
   ]
  },
  {
   "cell_type": "markdown",
   "id": "falsify-residual-text",
   "metadata": {},
   "source": [
    "## Falsifier 2: zero net residual is not pointwise agreement\n",
    "\n",
    "One negative and one positive defect sum to zero. The absolute defect rate still records both. If the evaluator and weight both fail to factor, retain all four terms:\n",
    "\n",
    "$$E_gw_g=E_1E_2w_1w_2+\\Delta_Ew_1w_2+E_1E_2\\Delta_w+\\Delta_E\\Delta_w.$$"
   ]
  },
  {
   "cell_type": "code",
   "execution_count": null,
   "id": "falsify-residual",
   "metadata": {},
   "outputs": [],
   "source": [
    "sample = [\n",
    "    epk.EvaluatorVerdictTriple(1, 1, 0),\n",
    "    epk.EvaluatorVerdictTriple(0, 1, 1),\n",
    "]\n",
    "report = epk.EPKMetrics.compute(sample)\n",
    "expanded = epk.EvaluatedPathKernel.four_term_contribution(1, 1, 2.0, 3.0, -1, 5.0)\n",
    "print({'signed sum': report.delta_sum, 'EGD': report.egd, 'four-term value': expanded})\n",
    "assert report.delta_sum == 0 and report.egd == 1.0\n",
    "assert expanded == (1 * 1 - 1) * (2.0 * 3.0 + 5.0) == 0.0\n",
    "# Nonzero four-term contribution check (PGD case from review)\n",
    "nonzero_expanded = epk.EvaluatedPathKernel.four_term_contribution(0, 1, 2.0, 3.0, 1, 5.0)\n",
    "assert nonzero_expanded == 11.0\n",
    "\n",
    "# Execute checklist item 3: Disjoint-support refusal test\n",
    "try:\n",
    "    epk.ReliabilityModels.normalized_product_of_experts([[1.0, 0.0], [0.0, 1.0]])\n",
    "    assert False, \"Expected ValueError on disjoint supports\"\n",
    "except ValueError as err:\n",
    "    assert \"positive normalization denominator\" in str(err)\n",
    "    print({'disjoint-support refusal': 'PASS', 'error': str(err)})\n",
    "\n",
    "fig, ax = plt.subplots(figsize=(6, 3))\n",
    "ax.bar(['signed mean', 'absolute defect rate'], [report.mean_delta_e, report.egd], color=['#e45756', '#72b7b2'])\n",
    "ax.set_ylim(-0.1, 1.1)\n",
    "ax.set_title('Cancellation hides pointwise disagreement')\n",
    "plt.show()"
   ]
  },
  {
   "cell_type": "markdown",
   "id": "falsify-widget-text",
   "metadata": {},
   "source": [
    "## Toggle the missing path\n",
    "\n",
    "The control inserts or removes the sole compatible concatenation. In a headless run it exercises the failing case."
   ]
  },
  {
   "cell_type": "code",
   "execution_count": null,
   "id": "falsify-widget",
   "metadata": {},
   "outputs": [],
   "source": [
    "def probe_g1(include_global_path: bool) -> None:\n",
    "    paths = [epk.ComposedTrajectory(left, right)] if include_global_path else []\n",
    "    ok, messages = boundary.validate_unique_decomposition(\n",
    "        paths, left_segments=[left], right_segments=[right]\n",
    "    )\n",
    "    print({'G1': ok, 'violation count': len(messages)})\n",
    "\n",
    "if HAS_WIDGETS:\n",
    "    import ipywidgets as widgets\n",
    "    from IPython.display import display\n",
    "    display(widgets.interactive(probe_g1, include_global_path=widgets.Checkbox(value=False, description='include global path')))\n",
    "else:\n",
    "    probe_g1(False)"
   ]
  },
  {
   "cell_type": "markdown",
   "id": "falsify-checklist",
   "metadata": {},
   "source": [
    "## Reviewer checklist\n",
    "\n",
    "1. Remove one compatible concatenation and require G1 to fail.\n",
    "2. Pair an NGD with a PGD and require the signed residual to vanish while EGD remains positive.\n",
    "3. Give normalized Product of Experts disjoint supports and require a positive-denominator error.\n",
    "4. Compare the manuscript statements with `C1c_g1_set_isomorphism`, `D3_fully_corrected_kernel_identity`, `D4_cancellation_not_pointwise_zero`, `E2_count_gap_eq_delta_sum`, and `E6_egd_zero_iff_all_zdr`.\n",
    "\n",
    "Passing these finite checks does not establish evaluator adequacy or deployment reliability."
   ]
  }
 ],
 "metadata": {
  "kernelspec": {
   "display_name": "Python 3",
   "language": "python",
   "name": "python3"
  },
  "language_info": {
   "name": "python"
  }
 },
 "nbformat": 4,
 "nbformat_minor": 5
}

```

## `atlas/archive/100_lggr/010_lggr_i_evaluated_path_kernels/jupyter_notebooks/07_llm_and_agentic_pipelines.ipynb`

- original: `atlas/archive/100_lggr/010_lggr_i_evaluated_path_kernels/jupyter_notebooks/07_llm_and_agentic_pipelines.ipynb`
- sha256: `7ab01a155b15552c6ee2d955452efe39c8db671de43ac9d5345e608054cc3bf8`
- words: 1462

```text
{
 "cells": [
  {
   "cell_type": "markdown",
   "id": "dfb8efe0",
   "metadata": {},
   "source": [
    "# 07 — Local Green, Global Red in LLM and agentic pipelines\n",
    "\n",
    "> **Claim-typing legend**\n",
    "> - **[Pinned]**: produced by `code/epk_core.py` and named tests.\n",
    "> - **[Proved]**: a named Lean theorem in `lean4/` (`PaperAE004`).\n",
    "> - **[Declared]**: a teaching model or convention. Not forced.\n",
    "> - **[Open]**: recorded open in the ledger (empirical frontier-LLM validation).\n",
    "\n",
    "This notebook is the LLM / agentic reading of Paper 012. It uses the **same**\n",
    "shipped engine as the Five-Trace Phone Test. It does **not** measure GPT-class\n",
    "models.\n",
    "\n",
    "**A receipt is never its payload.** A green cell means the arithmetic ran.\n"
   ]
  },
  {
   "cell_type": "code",
   "execution_count": null,
   "id": "dcb06fbf",
   "metadata": {},
   "outputs": [],
   "source": [
    "from pathlib import Path\n",
    "import sys\n",
    "import numpy as np\n",
    "import pandas as pd\n",
    "import matplotlib.pyplot as plt\n",
    "from IPython.display import display, HTML, Markdown\n",
    "\n",
    "nb_dir = Path.cwd().resolve()\n",
    "if (nb_dir / \"epk_nb.py\").is_file():\n",
    "    sys.path.insert(0, str(nb_dir))\n",
    "elif (nb_dir / \"jupyter_notebooks\" / \"epk_nb.py\").is_file():\n",
    "    sys.path.insert(0, str(nb_dir / \"jupyter_notebooks\"))\n",
    "from epk_nb import import_epk, widgets_available\n",
    "\n",
    "epk = import_epk()\n",
    "HAS_WIDGETS = widgets_available()\n",
    "\n",
    "from epk_core import *  # shipped names; notebooks must not reimplement the engine\n",
    "\n",
    "print(\"Python ready.\")\n",
    "print(\"epk_core imported from shipped code/ (filesystem path omitted).\")\n",
    "print(\"HAS_WIDGETS =\", HAS_WIDGETS)\n"
   ]
  },
  {
   "cell_type": "code",
   "execution_count": null,
   "id": "8773062d",
   "metadata": {},
   "outputs": [],
   "source": [
    "def explain_delta(e1, e2, eg):\n",
    "    d = calculate_evaluator_defect(int(e1), int(e2), int(eg))\n",
    "    kind = {\n",
    "        -1: \"NGD — local steps green, composed task red\",\n",
    "        0: \"ZDR — local product agrees with global\",\n",
    "        1: \"PGD — local product red, global green\",\n",
    "    }[d]\n",
    "    print(f\"E1={int(e1)}  E2={int(e2)}  Eg={int(eg)}  =>  Delta_E={d}  ({kind})\")\n",
    "    return d\n",
    "\n",
    "if HAS_WIDGETS:\n",
    "    import ipywidgets as widgets\n",
    "    from IPython.display import display\n",
    "    print(\"Interactive: flip local and global verdicts. Headless runs skip this widget.\")\n",
    "    widgets.interact(explain_delta, e1=[0, 1], e2=[0, 1], eg=[0, 1])\n",
    "else:\n",
    "    print(\"Headless fallback — every Boolean triple:\")\n",
    "    for e1 in (0, 1):\n",
    "        for e2 in (0, 1):\n",
    "            for eg in (0, 1):\n",
    "                explain_delta(e1, e2, eg)\n"
   ]
  },
  {
   "cell_type": "markdown",
   "id": "c13d3532",
   "metadata": {},
   "source": [
    "## 1. The mapping, in one table [Declared]\n",
    "\n",
    "Think of an agentic run as a composed trajectory \\(\\gamma = \\gamma_2 \\star \\gamma_1\\).\n",
    "\n",
    "| Paper object | LLM / agentic reading |\n",
    "|---|---|\n",
    "| Local evaluator \\(E_1\\) | Did step 1 pass its *own* check? (schema valid, tool returned 200, unit test green) |\n",
    "| Local evaluator \\(E_2\\) | Did step 2 pass *its* check? (patch compiles, linter clean, SQL parses) |\n",
    "| Global evaluator \\(E_g\\) | Did the *task* succeed? (integration test, user-visible goal, SWE-bench instance) |\n",
    "| \\(\\Delta_E = E_g - E_1 E_2\\) | Did local greens compose? |\n",
    "| NGD (\\(\\Delta_E=-1\\)) | Both steps look fine; the job is still wrong. **Local green, global red.** |\n",
    "| ZDR (\\(\\Delta_E=0\\)) | Local product and global verdict agree (both fail, or both succeed). |\n",
    "| PGD (\\(\\Delta_E=+1\\)) | A local check failed, yet the task still passed (rescue / skipped gate). |\n",
    "| Detector adequacy | Are the local checks even capable of failing? Vacuous unit tests force fake NGD. |\n",
    "\n",
    "[Pinned] The Phone Test is this table with five hand traces. Same numbers, same functions.\n"
   ]
  },
  {
   "cell_type": "markdown",
   "id": "351563bf",
   "metadata": {},
   "source": [
    "## 2. A tiny agent story [Declared]\n",
    "\n",
    "Two agents work on a repo:\n",
    "\n",
    "1. **Planner** writes an interface change. Local check: \"the spec JSON is valid.\" \\(E_1=1\\).\n",
    "2. **Coder** implements against yesterday's interface. Local check: \"the file compiles.\" \\(E_2=1\\).\n",
    "3. **CI** runs the product test. It fails. \\(E_g=0\\).\n",
    "\n",
    "That is NGD: \\(\\Delta_E = 0 - 1\\cdot 1 = -1\\). [Pinned] `calculate_evaluator_defect(1, 1, 0) == -1`. [Proved] Lean `local_green_global_red_counterexample`.\n",
    "\n",
    "The same arithmetic covers:\n",
    "\n",
    "- a tool-using agent whose `read_file` and `search_replace` both \"succeeded\" while the user goal did not;\n",
    "- a multi-hop RAG chain whose retrieval and citation format both passed while the answer was false;\n",
    "- a SWE-bench style patch that is locally well-formed and globally failing.\n",
    "\n",
    "None of those stories is an empirical score. They are **the same finite identity**.\n"
   ]
  },
  {
   "cell_type": "code",
   "execution_count": null,
   "id": "96125af9",
   "metadata": {},
   "outputs": [],
   "source": [
    "phone = make_five_trace_phone_test()\n",
    "report = EPKMetrics.compute(phone)\n",
    "assert report.lpr == 0.6\n",
    "assert report.gpr == 0.2\n",
    "assert report.mean_delta_e == -0.4\n",
    "assert report.ngd_all + report.pgd + report.zdr == 1.0\n",
    "assert abs((report.gpr - report.lpr) - report.mean_delta_e) < 1e-12\n",
    "print(\"Phone Test via shipped epk_core:\")\n",
    "print(\"  LPR\", report.lpr, \"GPR\", report.gpr, \"mean Delta_E\", report.mean_delta_e)\n",
    "print(\"  NGD\", report.ngd_all, \"PGD\", report.pgd, \"ZDR\", report.zdr)\n"
   ]
  },
  {
   "cell_type": "markdown",
   "id": "ba89c81f",
   "metadata": {},
   "source": [
    "## 3. Picture: local greens vs the task [Pinned]\n",
    "\n",
    "The bar chart uses **only** `make_five_trace_phone_test()`. Read it as five\n",
    "agent runs. Traces 2 and 3 are the scary ones: both local gates green, task red.\n"
   ]
  },
  {
   "cell_type": "code",
   "execution_count": null,
   "id": "25074693",
   "metadata": {},
   "outputs": [],
   "source": [
    "phone = make_five_trace_phone_test()\n",
    "labels = [f\"run {i+1}\" for i in range(5)]\n",
    "e1 = [t.e1 for t in phone]\n",
    "e2 = [t.e2 for t in phone]\n",
    "eg = [t.eg for t in phone]\n",
    "delta = [t.delta_eval for t in phone]\n",
    "\n",
    "fig, ax = plt.subplots(figsize=(8, 3.8))\n",
    "x = np.arange(5)\n",
    "w = 0.2\n",
    "ax.bar(x - w, e1, w, label=\"E1 local step 1\", color=\"#5cb85c\")\n",
    "ax.bar(x, e2, w, label=\"E2 local step 2\", color=\"#5bc0de\")\n",
    "ax.bar(x + w, eg, w, label=\"Eg task / CI\", color=\"#d9534f\")\n",
    "ax.set_xticks(x)\n",
    "ax.set_xticklabels(labels)\n",
    "ax.set_ylim(-0.05, 1.35)\n",
    "ax.set_ylabel(\"verdict (0 or 1)\")\n",
    "ax.set_title(\"Five agent runs: local checks vs the task\")\n",
    "ax.legend(loc=\"upper right\", fontsize=8)\n",
    "for i, d in enumerate(delta):\n",
    "    if d == -1:\n",
    "        ax.annotate(\"NGD\", (i, 1.12), ha=\"center\", color=\"#841a18\", fontsize=9)\n",
    "plt.show()\n",
    "print(\"Delta_E per run:\", delta)\n"
   ]
  },
  {
   "cell_type": "markdown",
   "id": "2e8fc378",
   "metadata": {},
   "source": [
    "## 4. Why a dashboard of \"tool success rate\" lies [Proved]\n",
    "\n",
    "If you only plot local pass rate, you cannot see NGD. Lean proves that the\n",
    "same local-pass count can hide different global counts (`E3` in\n",
    "`07_dashboard_insufficiency.lean`). Python agrees:\n",
    "\n",
    "Two samples, same LPR, different GPR.\n"
   ]
  },
  {
   "cell_type": "code",
   "execution_count": null,
   "id": "dc362c0f",
   "metadata": {},
   "outputs": [],
   "source": [
    "clean = [EvaluatorVerdictTriple(1, 1, 1)]\n",
    "lggr = [EvaluatorVerdictTriple(1, 1, 0)]\n",
    "r_clean = EPKMetrics.compute(clean)\n",
    "r_lggr = EPKMetrics.compute(lggr)\n",
    "assert r_clean.local_pass_count == r_lggr.local_pass_count == 1\n",
    "assert r_clean.gpr != r_lggr.gpr\n",
    "print(\"same local pass count =\", r_clean.local_pass_count)\n",
    "print(\"clean GPR\", r_clean.gpr, \"LGGR GPR\", r_lggr.gpr, \"NGD\", r_lggr.ngd_all)\n"
   ]
  },
  {
   "cell_type": "markdown",
   "id": "a9cd22ee",
   "metadata": {},
   "source": [
    "## 5. Detector adequacy for agents [Pinned]\n",
    "\n",
    "If every local check is hard-wired to pass, NGD becomes a costume for ordinary\n",
    "task failure. `DetectorAdequacyGuard.audit` refuses that collapse.\n",
    "\n",
    "[Declared] This is why \"the linter is always green\" is not evidence that the\n",
    "agent is composing.\n"
   ]
  },
  {
   "cell_type": "code",
   "execution_count": null,
   "id": "c979082d",
   "metadata": {},
   "outputs": [],
   "source": [
    "vacuous = [EvaluatorVerdictTriple(1, 1, 0)] * 4\n",
    "flags = DetectorAdequacyGuard.audit(vacuous)\n",
    "assert DetectorAdequacyStatus.VACUOUS_LOCAL in flags\n",
    "print(\"vacuous local gates:\", [f.name for f in flags])\n",
    "\n",
    "honest = make_five_trace_phone_test()\n",
    "print(\"phone-test flags:\", [f.name for f in DetectorAdequacyGuard.audit(honest)])\n"
   ]
  },
  {
   "cell_type": "markdown",
   "id": "f1c9b427",
   "metadata": {},
   "source": [
    "## 6. CAN-show / CANNOT-show\n",
    "\n",
    "**CAN show**\n",
    "\n",
    "- The identity \\(\\mathrm{GPR}-\\mathrm{LPR}=\\mathrm{mean}\\,\\Delta_E\\) on any finite sample of binary verdicts.\n",
    "- That local-step green plus local-step green need not imply task green.\n",
    "- That vacuous or tautological evaluators make the dashboard uninformative.\n",
    "- How to *talk* about planner/coder/CI, tool-call chains, and RAG hops in this language.\n",
    "\n",
    "**CANNOT show**\n",
    "\n",
    "- That any named frontier LLM fails at a measured NGD rate. `[Open]` / `[CONJECTURE]` (Prediction 1).\n",
    "- That \\(\\Delta_E=0\\) means the answer is true, aligned, or authorized.\n",
    "- Quantum, Born-rule, or thermodynamic readings of token probabilities.\n",
    "- Authority. Evaluators are declared finite verdicts, not a descent packet.\n"
   ]
  },
  {
   "cell_type": "markdown",
   "id": "2955e996",
   "metadata": {},
   "source": [
    "## 7. Student exercises\n",
    "\n",
    "### Exercise 1\n",
    "An agent: retrieval \\(E_1=1\\), citation formatter \\(E_2=1\\), fact-check \\(E_g=0\\).\n",
    "What is \\(\\Delta_E\\), and which defect kind?\n",
    "\n",
    "<details><summary>Answer</summary>\n",
    "\\(\\Delta_E = 0 - 1\\cdot 1 = -1\\), NGD. Same as Phone Test traces 2 and 3.\n",
    "</details>\n",
    "\n",
    "### Exercise 2\n",
    "Every unit test in a repo is `assert True`. Integration still fails half the time.\n",
    "Which adequacy flag fires, and why is NGD not a \"composition bug\" here?\n",
    "\n",
    "<details><summary>Answer</summary>\n",
    "`VACUOUS_LOCAL`. Local greens are not discriminating, so NGD only restates\n",
    "global failure. Detector adequacy is the fence.\n",
    "</details>\n"
   ]
  },
  {
   "cell_type": "markdown",
   "id": "22e08d9d",
   "metadata": {},
   "source": [
    "## Anchors\n",
    "\n",
    "- Paper: `lggr_i_evaluated_path_kernels.md` §§1–2, §5, §8–§9\n",
    "- Ledger: B1, B2, B3 (scope fence), E2, E3\n",
    "- Python: `make_five_trace_phone_test`, `EPKMetrics.compute`, `calculate_evaluator_defect`, `DetectorAdequacyGuard.audit`\n",
    "- Tests: `test_canonical_phone_test_exact_values`, `test_detector_adequacy_audits`\n",
    "- Lean: `local_green_global_red_counterexample`, `phone_identity_global_minus_local`, `same_local_pass_count_different_global_ngd_and_delta`\n",
    "- Map: `docs/lean_claim_map.md`\n"
   ]
  }
 ],
 "metadata": {
  "kernelspec": {
   "display_name": "Python 3",
   "language": "python",
   "name": "python3"
  },
  "language_info": {
   "name": "python",
   "pygments_lexer": "ipython3"
  }
 },
 "nbformat": 4,
 "nbformat_minor": 5
}

```

## `atlas/archive/100_lggr/010_lggr_i_evaluated_path_kernels/jupyter_notebooks/NOTEBOOK_PLAN.md`

- original: `atlas/archive/100_lggr/010_lggr_i_evaluated_path_kernels/jupyter_notebooks/NOTEBOOK_PLAN.md`
- sha256: `e3d294ad5bdd4b2eaee2c991795b76e66e774dca1ae008b99ed42072b219e52d`
- words: 244

```markdown
# Notebook curriculum

Version 1.2.4 — 2026-10-15

The notebooks take a reader from a concrete five-row table to the finite
composition theorem and its falsification protocol. Each lesson contains:

- a plain-language intuition;
- one hand calculation before automation;
- production-code replay;
- a plot or an interactive control;
- an exercise with a solution;
- links to the manuscript, claim ledger, Python test, and Lean declaration;
- a short statement of what the example cannot establish.

## Learning path

| Order | Notebook | Purpose |
|---:|---|---|
| 0 | 00_how_to_read_this_series.ipynb | orient the reader and select a route |
| 1 | 01_the_five_trace_phone_test.ipynb | compute the basic defect by hand |
| 2 | 02_the_evaluator_defect_trichotomy.ipynb | visualize negative, positive, and zero defects |
| 3 | 03_boundary_slices_and_composition.ipynb | explore G1–G3 and the residual |
| 4 | 04_why_green_evaluators_can_lie.ipynb | break degenerate evaluator configurations |
| 5 | 05_cancellation_and_poe_vs_moe.ipynb | expose signed cancellation and model tradeoffs |
| 6 | 06_reviewer_reference_verification.ipynb | rerun and falsify the main finite claims |
| 7 | 07_llm_and_agentic_pipelines.ipynb | map the model to multi-step agent traces |

The sequence is supplemental; a reader can complete 00 and 06 for a compact
entry/falsification route. Those two notebooks are the only notebook members
of the public archive.

## Execution

The notebooks import the shipped code through epk_nb.py and use no
machine-local paths. Interactive controls are optional; EPK_HEADLESS=1 selects
deterministic non-interactive execution.

    python code/run_notebook.py
    python -m pytest -n 8 code/tests/test_notebooks.py

```

## `atlas/archive/100_lggr/010_lggr_i_evaluated_path_kernels/lean4/axiom_report.txt`

- original: `atlas/archive/100_lggr/010_lggr_i_evaluated_path_kernels/lean4/axiom_report.txt`
- sha256: `604679e609fc65e8913206a9f412ace42a24cc2031c113847ff1d7ca0aa96942`
- words: 329

```text
Local Green, Global Red I — theorem-level Lean axiom report
Date: 2026-10-15
Toolchain: Lean (version 4.33.1, x86_64-w64-windows-gnu, commit 819816b2e0a3bf405af45ae5c7af2491d8f5bee6, Release)
Build command: lake build
Census command: lake env lean lggr_i_evaluated_path_kernels.lean
Axiom report count: 44
Allowed dependencies: Classical.choice, Quot.sound, propext

'n_001_finite_obstruction_calculus_012_lggr_i_evaluated_path_kernels.B1_local_green_global_red_witness' does not depend on any axioms
'n_001_finite_obstruction_calculus_012_lggr_i_evaluated_path_kernels.B1b_delta_range' does not depend on any axioms
'n_001_finite_obstruction_calculus_012_lggr_i_evaluated_path_kernels.B2_phone_identity' does not depend on any axioms
'n_001_finite_obstruction_calculus_012_lggr_i_evaluated_path_kernels.B2b_phone_local_passes' does not depend on any axioms
'n_001_finite_obstruction_calculus_012_lggr_i_evaluated_path_kernels.B2c_phone_global_passes' does not depend on any axioms
'n_001_finite_obstruction_calculus_012_lggr_i_evaluated_path_kernels.B2d_phone_delta_sum' does not depend on any axioms
'n_001_finite_obstruction_calculus_012_lggr_i_evaluated_path_kernels.B2e_phone_ngd_count' does not depend on any axioms
'n_001_finite_obstruction_calculus_012_lggr_i_evaluated_path_kernels.C1_kernel_composition_under_G1_G2_G3' depends on axioms: [propext]
'n_001_finite_obstruction_calculus_012_lggr_i_evaluated_path_kernels.C1b_kernel_pair_sum_reindexing_under_G1_G2_G3' depends on axioms: [propext]
'n_001_finite_obstruction_calculus_012_lggr_i_evaluated_path_kernels.C1c_g1_set_isomorphism' does not depend on any axioms
'n_001_finite_obstruction_calculus_012_lggr_i_evaluated_path_kernels.C1d_raw_kernel_composition_under_G1_G2_G3' depends on axioms: [propext, Quot.sound]
'n_001_finite_obstruction_calculus_012_lggr_i_evaluated_path_kernels.D1_delta_trichotomy' does not depend on any axioms
'n_001_finite_obstruction_calculus_012_lggr_i_evaluated_path_kernels.D2_defect_corrected_kernel_identity' depends on axioms: [propext]
'n_001_finite_obstruction_calculus_012_lggr_i_evaluated_path_kernels.D3_fully_corrected_kernel_identity' depends on axioms: [propext]
'n_001_finite_obstruction_calculus_012_lggr_i_evaluated_path_kernels.D4_cancellation_not_pointwise_zero' does not depend on any axioms
'n_001_finite_obstruction_calculus_012_lggr_i_evaluated_path_kernels.E1_ngd_pgd_zdr_partition' depends on axioms: [propext, Classical.choice, Quot.sound]
'n_001_finite_obstruction_calculus_012_lggr_i_evaluated_path_kernels.E2_count_gap_eq_delta_sum' depends on axioms: [propext, Classical.choice, Quot.sound]
'n_001_finite_obstruction_calculus_012_lggr_i_evaluated_path_kernels.E3_local_pass_count_does_not_determine_global' does not depend on any axioms
'n_001_finite_obstruction_calculus_012_lggr_i_evaluated_path_kernels.E4_local_dashboard_does_not_carry_global_or_delta' does not depend on any axioms
'n_001_finite_obstruction_calculus_012_lggr_i_evaluated_path_kernels.E5_defect_class_semantic_normal_forms' does not depend on any axioms
'n_001_finite_obstruction_calculus_012_lggr_i_evaluated_path_kernels.E6_egd_zero_iff_all_zdr' depends on axioms: [propext, Classical.choice, Quot.sound]
'n_001_finite_obstruction_calculus_012_lggr_i_evaluated_path_kernels.E7_egd_decomposition' depends on axioms: [propext, Classical.choice, Quot.sound]
'n_001_finite_obstruction_calculus_012_lggr_i_evaluated_path_kernels.E8_signed_defect_balance' depends on axioms: [propext, Classical.choice, Quot.sound]
'n_001_finite_obstruction_calculus_012_lggr_i_evaluated_path_kernels.E9_pass_rates_do_not_determine_egd' does not depend on any axioms
'n_001_finite_obstruction_calculus_012_lggr_i_evaluated_path_kernels.E10_defect_moment_reconstruction' depends on axioms: [propext, Classical.choice, Quot.sound]
'n_001_finite_obstruction_calculus_012_lggr_i_evaluated_path_kernels.E11_ngd_bounded_by_local_pass_count' depends on axioms: [propext, Classical.choice, Quot.sound]
'n_001_finite_obstruction_calculus_012_lggr_i_evaluated_path_kernels.E12_diagnostic_dashboard_factors' depends on axioms: [propext, Classical.choice, Quot.sound]
'n_001_finite_obstruction_calculus_012_lggr_i_evaluated_path_kernels.E13_defect_packet_non_sufficiency' does not depend on any axioms
'n_001_finite_obstruction_calculus_012_lggr_i_evaluated_path_kernels.E14_defect_packet_plus_local_determines_global' depends on axioms: [propext, Classical.choice, Quot.sound]
'n_001_finite_obstruction_calculus_012_lggr_i_evaluated_path_kernels.E15_defect_packet_eq_iff_defect_kind_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'n_001_finite_obstruction_calculus_012_lggr_i_evaluated_path_kernels.E16_bool_dashboard_cannot_be_exact' depends on axioms: [propext, Classical.choice, Quot.sound]
'n_001_finite_obstruction_calculus_012_lggr_i_evaluated_path_kernels.E17_carrier_collision_induces_zero_relation' does not depend on any axioms
'n_001_finite_obstruction_calculus_012_lggr_i_evaluated_path_kernels.E17_carrier_cannot_separate_witness' does not depend on any axioms
'n_001_finite_obstruction_calculus_012_lggr_i_evaluated_path_kernels.E18_global_failure_decomposition' depends on axioms: [propext, Quot.sound]
'n_001_finite_obstruction_calculus_012_lggr_i_evaluated_path_kernels.P5_proposal_weighted_composition_under_G1_G2_G3_G4' depends on axioms: [propext]
'n_001_finite_obstruction_calculus_012_lggr_i_evaluated_path_kernels.H2_structural_guard_implies_ngd_strictly_below_global_failure' depends on axioms: [propext, Classical.choice, Quot.sound]
'n_001_finite_obstruction_calculus_012_lggr_i_evaluated_path_kernels.H2b_one_minus_gpr_eq_ngd_add_lrgr' depends on axioms: [propext, Quot.sound]
'n_001_finite_obstruction_calculus_012_lggr_i_evaluated_path_kernels.I1_verdict_ceiling' depends on axioms: [propext, Classical.choice, Quot.sound]
'n_001_finite_obstruction_calculus_012_lggr_i_evaluated_path_kernels.I3_local_product_invariant' does not depend on any axioms
'n_001_finite_obstruction_calculus_012_lggr_i_evaluated_path_kernels.I4_green_mixed_forces_negative_defect' does not depend on any axioms
'n_001_finite_obstruction_calculus_012_lggr_i_evaluated_path_kernels.I5_green_mixed_strict_pass_gap' depends on axioms: [propext, Quot.sound]
'n_001_finite_obstruction_calculus_012_lggr_i_evaluated_path_kernels.I6_no_downstream_refinement' does not depend on any axioms
'n_001_finite_obstruction_calculus_012_lggr_i_evaluated_path_kernels.I7a_diagnostic_pair_factors_when_Eg_invariant' depends on axioms: [Quot.sound]
'n_001_finite_obstruction_calculus_012_lggr_i_evaluated_path_kernels.I7b_Eg_no_factor_through_packet_quotient_of_mixed' depends on axioms: [Quot.sound]

```

## `atlas/archive/100_lggr/010_lggr_i_evaluated_path_kernels/lean4/lake-manifest.json`

- original: `atlas/archive/100_lggr/010_lggr_i_evaluated_path_kernels/lean4/lake-manifest.json`
- sha256: `0fd59c790fbea0ad865301872b0146c5d4f89d1e72ef5898d0b1d9756e6523c2`
- words: 12

```json
{"version": "1.2.0",
 "packagesDir": ".lake/packages",
 "packages": [],
 "name": "LGGR",
 "lakeDir": ".lake",
 "fixedToolchain": false}

```

## `atlas/archive/100_lggr/010_lggr_i_evaluated_path_kernels/public_export/run_notebook.bat`

- original: `atlas/archive/100_lggr/010_lggr_i_evaluated_path_kernels/public_export/run_notebook.bat`
- sha256: `ebcec4e6915babedbb5f8b7a6c0fbf3f65205e551fa88b270d1bbac342e4b449`
- words: 12

```text
@echo off
cd /d "%~dp0\.."
set EPK_HEADLESS=1
set MPLBACKEND=Agg
python code\run_notebook.py %*

```

## `atlas/archive/100_lggr/010_lggr_i_evaluated_path_kernels/public_export/run_notebook.ps1`

- original: `atlas/archive/100_lggr/010_lggr_i_evaluated_path_kernels/public_export/run_notebook.ps1`
- sha256: `7a9c892b5459efd2e9df7af7b67cc3a53b0cf501386adb037f892df9ed5c017d`
- words: 16

```text
$ErrorActionPreference = "Stop"
Set-Location (Join-Path $PSScriptRoot "..")
$env:EPK_HEADLESS = "1"
$env:MPLBACKEND = "Agg"
python code/run_notebook.py @args

```

## `atlas/archive/100_lggr/010_lggr_i_evaluated_path_kernels/public_export/run_notebook.sh`

- original: `atlas/archive/100_lggr/010_lggr_i_evaluated_path_kernels/public_export/run_notebook.sh`
- sha256: `e4071116023e81f2a4ef54408770782d798fa797937c2f27ebc514bcc2ca8cad`
- words: 15

```text
#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
export EPK_HEADLESS=1
export MPLBACKEND=Agg
python code/run_notebook.py "$@"

```

## `atlas/archive/100_lggr/010_lggr_i_evaluated_path_kernels/scripts/obstruction-preamble.tex`

- original: `atlas/archive/100_lggr/010_lggr_i_evaluated_path_kernels/scripts/obstruction-preamble.tex`
- sha256: `e2a8ac43c7abd8b971916d51e68f126798352d1bc0f2f05e3b2764c8176fb6dd`
- words: 688
- also_byte_identical:
  - `atlas/archive/100_lggr/020_lggr_ii_organizational_gluing/scripts/obstruction-preamble.tex`
  - `atlas/archive/100_lggr/030_lggr_iii_epk_gtla_overlay/scripts/obstruction-preamble.tex`
  - `atlas/archive/100_lggr/040_lggr_iv_finite_presentations_completion_relative/scripts/obstruction-preamble.tex`

```tex
% obstruction_preamble.tex — shared house style for ALL papers.
% Engine: pdfLaTeX (portable, no font cache). Injected by pandoc (see makefile).
% pandoc loads fontenc(T1)+inputenc(utf8) before this; hyperref after (so we set
% link colors via pandoc -V flags, not here).

% ---- Fonts & math ----
\IfFileExists{lmodern.sty}{\usepackage{lmodern}}{}   % Latin Modern if present
\usepackage{amsmath,amssymb,amsthm}                  % \mathbb \mathfrak \square ...
\usepackage{microtype}

% ---- Over-wide \boxed kernel statements shrink to fit the text width ----
% A long \boxed{\text{...}} line can exceed \linewidth because \text does not
% line-break in math mode. "max width=\linewidth" scales down ONLY boxes that
% are wider than the text block; short math boxes are left at natural size.
% One place, all papers.
\usepackage{adjustbox}
\let\oboldboxed\boxed
\renewcommand{\boxed}[1]{\adjustbox{max width=\linewidth}{\oboldboxed{#1}}}
\setlength{\emergencystretch}{3em}

% ---- Line breaking for verbatim and code blocks ----
\usepackage{fancyvrb}

% ---- Safe line breaking for typewriter font & long URLs/DOIs ----
\usepackage[htt]{hyphenat}
\usepackage{xurl}
\usepackage[hyphens]{url}


% ---- Flawless fix: literal Unicode (ℓ¹ Φ₁ κ¹ ⊗ →) in TEXT mode ----
% In $...$ these already work; this maps stray text-mode glyphs to math so
% nothing renders blank and you never rewrite source. If a build ever says
% "Unicode character X not set up", add one line here for that glyph.
\usepackage{newunicodechar}
\newcommand{\um}[1]{\ensuremath{#1}}
\newunicodechar{ℓ}{\um{\ell}}
\newunicodechar{Φ}{\um{\Phi}}\newunicodechar{φ}{\um{\varphi}}
\newunicodechar{Ψ}{\um{\Psi}}\newunicodechar{ψ}{\um{\psi}}
\newunicodechar{⇔}{\um{\Leftrightarrow}}
\newunicodechar{Γ}{\um{\Gamma}}\newunicodechar{γ}{\um{\gamma}}
\newunicodechar{Ω}{\um{\Omega}}\newunicodechar{ω}{\um{\omega}}
\newunicodechar{κ}{\um{\kappa}}\newunicodechar{χ}{\um{\chi}}
\newunicodechar{Λ}{\um{\Lambda}}\newunicodechar{λ}{\um{\lambda}}
\newunicodechar{Θ}{\um{\Theta}}\newunicodechar{θ}{\um{\theta}}
\newunicodechar{Δ}{\um{\Delta}}\newunicodechar{δ}{\um{\delta}}
\newunicodechar{Σ}{\um{\Sigma}}\newunicodechar{σ}{\um{\sigma}}
\newunicodechar{Π}{\um{\Pi}}\newunicodechar{π}{\um{\pi}}
\newunicodechar{α}{\um{\alpha}}\newunicodechar{β}{\um{\beta}}
\newunicodechar{ε}{\um{\varepsilon}}\newunicodechar{μ}{\um{\mu}}
\newunicodechar{ρ}{\um{\rho}}\newunicodechar{τ}{\um{\tau}}
\newunicodechar{ν}{\um{\nu}}\newunicodechar{ξ}{\um{\xi}}
\newunicodechar{ζ}{\um{\zeta}}\newunicodechar{η}{\um{\eta}}
\newunicodechar{ℝ}{\um{\mathbb{R}}}\newunicodechar{ℚ}{\um{\mathbb{Q}}}
\newunicodechar{ℤ}{\um{\mathbb{Z}}}\newunicodechar{ℕ}{\um{\mathbb{N}}}
\newunicodechar{ℂ}{\um{\mathbb{C}}}
\newunicodechar{𝒟}{\um{\mathcal{D}}}
\newunicodechar{→}{\um{\to}}\newunicodechar{↦}{\um{\mapsto}}
\newunicodechar{≤}{\um{\leq}}\newunicodechar{≥}{\um{\geq}}
\newunicodechar{≠}{\um{\neq}}\newunicodechar{≈}{\um{\approx}}
\newunicodechar{≅}{\um{\cong}}\newunicodechar{≡}{\um{\equiv}}
\newunicodechar{⊗}{\um{\otimes}}\newunicodechar{⊕}{\um{\oplus}}
\newunicodechar{∘}{\um{\circ}}\newunicodechar{∂}{\um{\partial}}
\newunicodechar{∇}{\um{\nabla}}\newunicodechar{∑}{\um{\sum}}
\newunicodechar{∏}{\um{\prod}}\newunicodechar{∞}{\um{\infty}}
\newunicodechar{⊆}{\um{\subseteq}}\newunicodechar{⊂}{\um{\subset}}
\newunicodechar{⊇}{\um{\supseteq}}\newunicodechar{∈}{\um{\in}}
\newunicodechar{∉}{\um{\notin}}\newunicodechar{∩}{\um{\cap}}
\newunicodechar{∪}{\um{\cup}}\newunicodechar{∖}{\um{\setminus}}
\newunicodechar{∅}{\um{\varnothing}}\newunicodechar{⊥}{\um{\perp}}
\newunicodechar{∀}{\um{\forall}}\newunicodechar{∃}{\um{\exists}}
\newunicodechar{±}{\um{\pm}}\newunicodechar{×}{\um{\times}}\newunicodechar{−}{\um{-}}
\newunicodechar{·}{\um{\cdot}}\newunicodechar{√}{\um{\surd}}
\newunicodechar{⟨}{\um{\langle}}\newunicodechar{⟩}{\um{\rangle}}
\newunicodechar{≪}{\um{\ll}}\newunicodechar{≫}{\um{\gg}}
\newunicodechar{∝}{\um{\propto}}\newunicodechar{≜}{\um{\triangleq}}
\newunicodechar{⇒}{\um{\Rightarrow}}\newunicodechar{⇐}{\um{\Leftarrow}}
\newunicodechar{∧}{\um{\wedge}}\newunicodechar{∨}{\um{\vee}}
\newunicodechar{⟺}{\um{\iff}}\newunicodechar{□}{\um{\square}}
\newunicodechar{⊔}{\um{\sqcup}}\newunicodechar{…}{\dots}\newunicodechar{‖}{\um{\Vert}}
\newunicodechar{▼}{\um{\blacktriangledown}}\newunicodechar{«}{\guillemotleft}\newunicodechar{»}{\guillemotright}
\newunicodechar{─}{--}\newunicodechar{│}{|}\newunicodechar{┌}{+}\newunicodechar{┐}{+}\newunicodechar{┼}{+}
\newunicodechar{═}{=}\newunicodechar{║}{\um{\parallel}}\newunicodechar{̄}{\={}}
\newunicodechar{⟹}{\um{\implies}}\newunicodechar{⟸}{\um{\impliedby}}
\newunicodechar{⁰}{\textsuperscript{0}}\newunicodechar{¹}{\textsuperscript{1}}
\newunicodechar{²}{\textsuperscript{2}}\newunicodechar{³}{\textsuperscript{3}}
\newunicodechar{⁴}{\textsuperscript{4}}\newunicodechar{⁵}{\textsuperscript{5}}
\newunicodechar{⁶}{\textsuperscript{6}}\newunicodechar{⁷}{\textsuperscript{7}}
\newunicodechar{⁸}{\textsuperscript{8}}\newunicodechar{⁹}{\textsuperscript{9}}
\newunicodechar{⁻}{\textsuperscript{-}}\newunicodechar{⁺}{\textsuperscript{+}}
\newunicodechar{ⁿ}{\textsuperscript{n}}
\newunicodechar{₀}{\textsubscript{0}}\newunicodechar{₁}{\textsubscript{1}}\newunicodechar{ᵀ}{\textsuperscript{T}}
\newunicodechar{₂}{\textsubscript{2}}\newunicodechar{₃}{\textsubscript{3}}
\newunicodechar{ₜ}{\textsubscript{t}}\newunicodechar{ₑ}{\textsubscript{e}}\newunicodechar{ₙ}{\textsubscript{n}}

% ---- Geometry & spacing ----
\usepackage{geometry}\geometry{letterpaper,margin=1in}
\setlength{\parindent}{0pt}\setlength{\parskip}{0.55\baselineskip}\linespread{1.04}

% ---- Palette ----
\usepackage{xcolor}
\definecolor{oblink}{HTML}{1A4D8F}\definecolor{obrule}{HTML}{C2CCD6}
\definecolor{obboxbg}{HTML}{F6F8FA}
\definecolor{obproven}{HTML}{1B7F4B}   % PROVEN / DERIVED / STANDARD
\definecolor{obconj}{HTML}{B45309}     % CONJECTURE / OPEN / FALSE
\definecolor{obdef}{HTML}{6B21A8}      % DEFINITION / INTERPRETIVE
\definecolor{obneutral}{HTML}{475569}

% ---- Headings ----
\usepackage{titlesec}
\titleformat{\section}{\Large\bfseries}{\thesection}{0.6em}{}
\titleformat{\subsection}{\large\bfseries}{\thesubsection}{0.6em}{}
\titleformat{\subsubsection}{\normalsize\bfseries}{\thesubsubsection}{0.6em}{}
\titlespacing*{\section}{0pt}{1.4em}{0.5em}
\titlespacing*{\subsection}{0pt}{1.1em}{0.4em}

% ---- Theorem environments (for when you adopt semantic theorems) ----
\theoremstyle{plain}
\newtheorem{theorem}{Theorem}[section]
\newtheorem{lemma}[theorem]{Lemma}
\newtheorem{proposition}[theorem]{Proposition}
\newtheorem{corollary}[theorem]{Corollary}
\newtheorem{conjecture}[theorem]{Conjecture}
\theoremstyle{definition}\newtheorem{definition}[theorem]{Definition}
\theoremstyle{remark}\newtheorem*{remark}{Remark}

% ---- Blockquotes -> one uniform left-ruled callout ----
% pandoc wraps every `>` block (your theorems, Status notes, caveats) in `quote`.
\usepackage{mdframed}
\renewenvironment{quote}{%
  \begin{mdframed}[linewidth=0pt,leftline=true,linecolor=obrule,
    rightline=false,topline=false,bottomline=false,
    innerleftmargin=1em,innerrightmargin=0.8em,innertopmargin=0.5em,
    innerbottommargin=0.5em,skipabove=0.6em,skipbelow=0.6em,
    backgroundcolor=obboxbg]\small}{\end{mdframed}}

% ---- Claim-type tag macro ----
\newcommand{\claimtag}[2]{{\small\sffamily\bfseries\color{#1}[#2]}}

% ---- Inline code / file references -> standard breakable typewriter font ----
\DeclareRobustCommand{\texttt}[1]{%
  \ifmmode
    \mathtt{#1}%
  \else
    {\ttfamily\small\renewcommand{\_}{\symbol{95}\allowbreak}#1}%
  \fi}



% ---- "What this does not claim" box ----
\usepackage[most]{tcolorbox}
\newtcolorbox{nonclaim}{colback=obboxbg,colframe=obrule,boxrule=0.6pt,arc=2pt,
  left=1em,right=1em,top=0.5em,bottom=0.5em,
  title={What this does not claim},fonttitle=\bfseries,
  coltitle=black,colbacktitle=obboxbg}

% ---- Tables ----
\usepackage{booktabs}\renewcommand{\arraystretch}{1.15}
\usepackage{etoolbox}
% Compact tables, and let over-long \mathsf{CamelCase} status identifiers wrap
% inside cells. In math, \mathsf{ContinuumShadowBecomesFakeAuthority} is a single
% unbreakable atom and overruns narrow pandoc columns. Scoped to tables only, we
% re-render \mathsf as a sequence of per-word \mathsf atoms split before each
% interior capital and joined by \allowbreak, so the identifier wraps at the math
% top level (an \allowbreak between atoms IS a legal break in inline math; a text
% \mbox/\seqsplit is not). Also shrink the table font and tighten column padding.
% Body math is untouched; table cells carry only plain ASCII identifiers, so the
% splitter is emoji-safe. One place, all papers.
\let\obmathsforig\mathsf
\ExplSyntaxOn
\tl_new:N \l__obt_run_tl
\int_new:N \l__obt_i_int
\cs_new_protected:Npn \__obt_emit:
  {
    \tl_if_empty:NF \l__obt_run_tl
      {
        \int_compare:nNnT { \l__obt_i_int } > { 1 } { \allowbreak }
        \exp_args:NV \obmathsforig \l__obt_run_tl
        \int_incr:N \l__obt_i_int
        \tl_clear:N \l__obt_run_tl
      }
  }
\cs_new_protected:Npn \obtablesf #1
  {
    \tl_clear:N \l__obt_run_tl
    \int_set:Nn \l__obt_i_int { 1 }
    \tl_map_inline:nn {#1}
      {
        \str_if_eq:eeT { \str_uppercase:n {##1} } {##1}
          { \str_if_eq:eeF { \str_lowercase:n {##1} } {##1} { \__obt_emit: } }
        \tl_put_right:Nn \l__obt_run_tl {##1}
      }
    \__obt_emit:
  }
\ExplSyntaxOff
\AtBeginEnvironment{longtable}{\small\setlength{\tabcolsep}{4pt}\let\mathsf\obtablesf}
\AtBeginEnvironment{tabular}{\let\mathsf\obtablesf}

% ---- Title block polish (pandoc \maketitle) ----
% Title and subtitle both centered under each other. Body metadata stays plain
% roman (never a monospaced identity dump). Public monographs must not put
% internal programme IDs (PO-xxx, GS-xxx, …) in the title line.
\usepackage{titling}
\newcommand{\obsubtitle}{}
% Capture pandoc's \subtitle{...} (provide later is a no-op once this is defined).
\newcommand{\subtitle}[1]{\gdef\obsubtitle{#1}}
\pretitle{\begin{center}\LARGE\bfseries}
\posttitle{%
  \par
  \ifx\obsubtitle\empty\else
    \vskip0.4em
    {\large\itshape \obsubtitle\par}%
  \fi
  \end{center}\vskip0.75em}
\preauthor{\begin{center}\large}\postauthor{\par\end{center}}
\predate{\begin{center}\normalsize}\postdate{\par\end{center}\vskip0.5em\hrule\vskip1em}

% ---- Status-box markers (emoji rendered as text glyphs; one place, all papers) ----
\newunicodechar{§}{\S}
\newunicodechar{–}{--}
\newunicodechar{—}{---}
\newunicodechar{‘}{`}
\newunicodechar{’}{'}
\newunicodechar{“}{``}
\newunicodechar{”}{''}
\newunicodechar{✅}{\um{\checkmark}}
\newunicodechar{⚠}{\textbf{!}}
\newunicodechar{☣}{\um{\boxtimes}}
\newunicodechar{⊣}{\um{\dashv}}
\newunicodechar{🔷}{\textcolor{oblink}{\um{\blacklozenge}}}
\newunicodechar{️}{}

```
