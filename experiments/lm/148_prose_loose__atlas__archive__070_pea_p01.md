# prose bundle for loose/atlas/archive/070_pea

Part 1. Unique sources: 145.

## `atlas/archive/070_pea/110_conditional_density_lift_and_dual_witness_xi_functional/.gitattributes`

- original: `atlas/archive/070_pea/110_conditional_density_lift_and_dual_witness_xi_functional/.gitattributes`
- sha256: `48747480eddba024928d03be9bf83dc579e5515768647507a767e8187a85c9ab`
- words: 2
- also_byte_identical:
  - `atlas/archive/070_pea/140_observer_robust_control_of_obstruction_diagnostics/.gitattributes`
  - `atlas/archive/070_pea/150_operator_proposal_layer_for_finite_l1_obstruction_systems/.gitattributes`
  - `atlas/archive/100_cognitive_warfare/030_institutions_that_can_know/.gitattributes`

```text
** -text

```

## `atlas/archive/070_pea/110_conditional_density_lift_and_dual_witness_xi_functional/CITATION.cff`

- original: `atlas/archive/070_pea/110_conditional_density_lift_and_dual_witness_xi_functional/CITATION.cff`
- sha256: `369d97c66bf0b434ae2dd49a2d3a1c7f2d10fa5cba0086c80a4c5900bb068635`
- words: 37
- also_byte_identical:
  - `atlas/archive/090_finite_obstruction_calculus/080_conditional_density_lift_and_dual_witness_xi_functional/CITATION.cff`

```text
cff-version: 1.2.0
message: "Please cite the published version DOI."
title: "Conditional density lifts and a primal–dual alignment statistic"
type: article
authors:
  - family-names: Carroll
    given-names: Jeremy H.
version: 2.0.5
date-released: 2026-10-23
doi: 10.5281/zenodo.23604860
url: https://zenodo.org/records/23604860
license: CC-BY-4.0

```

## `atlas/archive/070_pea/110_conditional_density_lift_and_dual_witness_xi_functional/density_lift.md`

- original: `atlas/archive/070_pea/110_conditional_density_lift_and_dual_witness_xi_functional/density_lift.md`
- sha256: `39b240b2592290928123eb7f457c8e0ceacfb513a59042eba77418841a6bdb37`
- words: 1249
- also_byte_identical:
  - `atlas/archive/090_finite_obstruction_calculus/080_conditional_density_lift_and_dual_witness_xi_functional/density_lift.md`

```markdown
<div align="center"># Conditional density lifts and a primal–dual alignment statistic</div>
<div align="center">Jeremy H. Carroll</div>
<div align="center">2026-10-23</div>
<div align="center">Version 2.0.5</div>

## Abstract

A nonzero real vector can be mapped to a unit vector by taking signed square
roots of its normalized absolute coordinates. The associated rank-one projector
retains relative magnitudes and signs while forgetting total mass and common
sign. We apply this construction to an optimal residual and an optimal dual
witness for a finite-dimensional minimum-distance problem in the sum norm.
Their trace distance defines an alignment statistic. Complementary slackness
gives a strict upper bound below one for every optimal pair, and characterizes
the zero-distance case. Successive coordinate minimization selects a unique
pair once a coordinate order is fixed. The construction is undefined at a zero
residual; a separate convention assigns the statistic the value zero there.
We give proofs, an explicit example, and a selection policy that uses the
statistic only after primary residual comparisons. The accompanying numerical
implementation and discrete Lean results have distinct, stated scopes.

## 1. Problem and relation to existing methods

Let $B:\mathbb R^n\to\mathbb R^m$ be a fixed linear map, with $m\ge1$, and
let $\omega\in\mathbb R^m$. Define

$$
\Phi(\omega)=\min_{a\in\mathbb R^n}\|\omega-Ba\|_1.
$$

For a graph, $B$ may be its vertex-to-edge incidence map. The minimum is a norm
on the quotient by $\operatorname{im}B$ and a seminorm on the original vector
space. Linear programming supplies optimality and duality statements [1].
The finite-dimensional projector distance used below is standard [2]. The
contribution here is the specified combination of these constructions and its
primal–dual bound, rather than a new duality or trace-distance theorem.

## 2. The signed square-root map

For $v\ne0$, put $M(v)=\sum_i|v_i|$ and

$$
\psi(v)_i=\operatorname{sgn}(v_i)\sqrt{|v_i|/M(v)},\qquad
\rho(v)=\psi(v)\psi(v)^T.
$$

The sign at zero is immaterial because that coordinate of $\psi$ is zero.
We use $\operatorname{sgn}(0)=1$ in the implementation.

**Proposition 2.1.** The matrix $\rho(v)$ is positive semidefinite, has trace
one and rank one, and satisfies $\rho(v)^2=\rho(v)$. For $c>0$,
$\rho(cv)=\rho(v)=\rho(-v)$.

**Proof.** The squared Euclidean norm of $\psi(v)$ is
$\sum_i|v_i|/M(v)=1$. Thus $x^T\rho(v)x=(x^T\psi(v))^2\ge0$,
the trace is one, and multiplication of the two outer products gives
$\rho(v)^2=\psi(v)(\psi(v)^T\psi(v))\psi(v)^T=\rho(v)$.
Positive scaling cancels in the normalized weights; negation changes the unit
vector's common sign and leaves its outer product unchanged.

For real unit vectors $u,v$, the trace norm gives

$$
\frac12\|uu^T-vv^T\|_{\mathrm{tr}}
 =\sqrt{1-|u^Tv|^2}.
$$

Indeed, outside their span the difference is zero. On their span it has trace
zero and eigenvalues $\pm\sqrt{1-|u^Tv|^2}$, with the coincident-ray case
obtained directly. This is a finite matrix identity, with no physical
interpretation assumed.

## 3. Selecting an optimal pair

The residual and dual optimal sets are

$$
H^*(\omega)=\{h\in\omega-\operatorname{im}B:\|h\|_1=\Phi(\omega)\},
$$

$$
W^*(\omega)=\{\varphi:\|\varphi\|_\infty\le1,\ B^T\varphi=0,
\ \varphi^T\omega=\Phi(\omega)\}.
$$

Both sets are nonempty and compact. For the primal, the affine residual space
is closed and its intersection with any sufficiently large norm ball is
compact; a continuous norm attains its minimum there. The dual feasible set is
compact, and finite-dimensional norm duality gives the stated equality of
optimal values [1]. An optimal potential need not be unique, but its residual
belongs to $H^*$.

Fix a coordinate order $1,\ldots,m$. On either optimal set, minimize the first
coordinate, then the second on the remaining minimizers, and continue. Each
stage is nonempty and compact. At the last stage all coordinates are fixed,
so the remaining set contains exactly one vector. Denote the resulting pair
by $(h^*,\varphi^*)$. It is unique relative to the declared coordinate order;
it is not invariant under an arbitrary change of that convention.

Support-first minimization is not a substitute for this construction. On two
disjoint directed triangles, a residual class can have optimal set

$$
\{h\ge0:h_1+h_2+h_3=1,\ h_4+h_5+h_6=1\}.
$$

Its lexicographically first possible sorted support is $(1,2,3,4)$. Within
that support, the first coordinate has infimum zero without attaining it:
$h=(t,(1-t)/2,(1-t)/2,1,0,0)$ for $0<t<1$. The stratum is not closed.

## 4. Alignment and its bounds

When $\Phi(\omega)>0$, define

$$
\Xi(\omega)=\frac12\|\rho(h^*)-\rho(\varphi^*)\|_{\mathrm{tr}}.
$$

When $\Phi(\omega)=0$, define $\Xi(\omega)=0$ separately. This value is a
convention: the density lift of the zero residual does not exist.

**Theorem 4.1.** For any optimal primal–dual pair $(h,\varphi)$ with
$\Phi>0$ and $N=\|\varphi\|_1$,

$$
1\le N\le m,\qquad
0\le\frac12\|\rho(h)-\rho(\varphi)\|_{\mathrm{tr}}
\le\sqrt{1-1/N}\le\sqrt{1-1/m}<1.
$$

**Proof.** Dual feasibility and optimality imply
$\varphi^Th=\varphi^T\omega=\|h\|_1$. Each summand
$|h_i|-\varphi_i h_i$ is nonnegative, so it is zero. Thus
$\varphi_i=\operatorname{sgn}(h_i)$ whenever $h_i\ne0$. In particular
$\|\varphi\|_\infty=1$, whence $1\le N\le m$. Consequently

$$
\langle\psi(h),\psi(\varphi)\rangle
=\frac{\sum_{h_i\ne0}\sqrt{|h_i|}}{\sqrt{\Phi N}}
\ge\frac{\sqrt{\sum_i|h_i|}}{\sqrt{\Phi N}}
=\frac1{\sqrt N}.
$$

The trace-distance identity gives the result.

**Corollary 4.2.** The distance is zero exactly when the two supports coincide
and $|h_i|=\Phi/N$ on that support. Their signs then agree automatically.

**Proof.** Zero distance means equal rank-one projectors, hence equal unit
vectors up to a common sign. Their overlap is positive by Theorem 4.1, so the
common sign is positive. Comparing their squared coordinates gives
$|h_i|/\Phi=|\varphi_i|/N$. On the primal support, $|\varphi_i|=1$;
outside it equality requires $\varphi_i=0$. The converse follows by substitution.

## 5. Worked example and a selection policy

On a directed triangle take $h=(2,1,1)$ and $\varphi=(1,1,1)$.
Their pairing and primal mass are both four, and the circulation constraint
$B^T\varphi=0$ holds. These are an optimal pair for the class of $h$.
Here $N=3$ and

$$
\langle\psi(h),\psi(\varphi)\rangle=\frac{1+\sqrt2}{\sqrt6},\qquad
\Xi=\sqrt{\frac{3-2\sqrt2}{6}}>0.
$$

This pair illustrates why sign and support agreement alone do not imply zero
distance. It need not be the pair selected by coordinate minimization.

One possible decision policy compares tuples $(\Phi,\Gamma,R,\Xi)$ with a
resolution $\epsilon>0$. It accepts a candidate if one of these conditions holds:

1. $\Phi'<\Phi-\epsilon$.
2. $\Phi-\epsilon\le\Phi'\le\Phi$ and $\Gamma'<\Gamma-\epsilon$.
3. $\Phi-\epsilon\le\Phi'\le\Phi$, $\Gamma-\epsilon\le\Gamma'\le\Gamma$,
   $R'\le R_{\max}$ and $\Xi'<\Xi-\epsilon$.

This policy never increases the primary coordinate. The ratio condition is
applied only in the third branch; primary or secondary improvement can be
accepted without it. This is the specified behavior, rather than a general
feasibility or convergence result. All tuple entries must be computed or
validated for their stated mathematical roles before interpreting a decision.

## 6. Implementation and formal scope

The Python module `code/mod_conditional_density_lift_core.py` implements the
numerical square-root lift and trace distance. Its numerical function accepts
supplied vectors; it does not certify their optimality or perform the successive
coordinate selector. The linear-program examples use floating-point optimization
and cannot serve as exact certificates merely because a solver reports success.
The explicit unverified-override option is outside the mathematical definition.

An optional zero-obstruction certificate is bound to the supplied cochain and
checks its coboundary equality over the exact rational values represented by
the finite binary inputs. A numerical near-equality does not certify an exact
zero class. The numerical lift refuses inputs whose total mass cannot be stored
as a finite floating-point number, rather than returning a clipped mass.

The module also contains exact integer/rational checks for normalized absolute
weights, the Cauchy inequality, complementary slackness and rational decision
comparisons. `lean4/Xi.lean` formalizes corresponding discrete statements.
The real rank-one matrix construction, compactness argument and square-root
bound above are prose proofs, not results of the discrete Lean development.
The supplied census lists the declarations audited by the pinned compiler.

## 7. Limitations

The statistic depends on a selected optimal pair and a coordinate convention.
It discards total residual mass and cannot replace the quotient residual as a
measure of that mass. Its definition at zero is separate from the density formula.
A small statistic does not imply feasibility, convergence, or preservation of
constraints. The finite matrix encoding does not derive quantum mechanics or
any law of physical measurement.

## Publication information

Version DOI: [10.5281/zenodo.23604860](https://doi.org/10.5281/zenodo.23604860).
Concept DOI: [10.5281/zenodo.20192296](https://doi.org/10.5281/zenodo.20192296).
The public record identifies the October 23, 2026 edition as version 2.0.5.

## References

1. S. Boyd and L. Vandenberghe, *Convex Optimization*, Cambridge University Press,
   2004, Chapters 4–5. [Author-hosted book](https://web.stanford.edu/~boyd/cvxbook/).
2. J. Watrous, *The Theory of Quantum Information*, Cambridge University Press,
   2018, Chapter 3. [Author-hosted text and chapters](https://cs.uwaterloo.ca/~watrous/TQI/).

```

## `atlas/archive/070_pea/110_conditional_density_lift_and_dual_witness_xi_functional/density_lift.tex`

- original: `atlas/archive/070_pea/110_conditional_density_lift_and_dual_witness_xi_functional/density_lift.tex`
- sha256: `e7dffd44639d6150e9f3579065c810894082bcf6abab5b5812045b1050c7fb9b`
- words: 1380
- also_byte_identical:
  - `atlas/archive/090_finite_obstruction_calculus/080_conditional_density_lift_and_dual_witness_xi_functional/density_lift.tex`

```tex
% manuscript-sha256: 39b240b2592290928123eb7f457c8e0ceacfb513a59042eba77418841a6bdb37
% Options for packages loaded elsewhere
\PassOptionsToPackage{unicode}{hyperref}
\PassOptionsToPackage{hyphens}{url}
\documentclass[
]{article}
\usepackage{xcolor}
\usepackage[margin=1in]{geometry}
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
  \setmainfont[]{Times New Roman}
  \setmonofont[]{Consolas}
  \setmathfont[]{Latin Modern Math}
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
\setlength{\emergencystretch}{3em} % prevent overfull lines
\providecommand{\tightlist}{%
  \setlength{\itemsep}{0pt}\setlength{\parskip}{0pt}}
\usepackage{bookmark}
\IfFileExists{xurl.sty}{\usepackage{xurl}}{} % add URL line breaks if available
\urlstyle{same}
\hypersetup{
  hidelinks,
  pdfcreator={LaTeX via pandoc}}

\author{}
\date{}

\allowdisplaybreaks
\begin{document}

\begin{center}
{\LARGE\bfseries Conditional density lifts and a primal–dual alignment statistic\par}
Jeremy H. Carroll\par
2026-10-23\par
Version 2.0.5\par
\end{center}

\subsection{Abstract}\label{abstract}

A nonzero real vector can be mapped to a unit vector by taking signed
square roots of its normalized absolute coordinates. The associated
rank-one projector retains relative magnitudes and signs while
forgetting total mass and common sign. We apply this construction to an
optimal residual and an optimal dual witness for a finite-dimensional
minimum-distance problem in the sum norm. Their trace distance defines
an alignment statistic. Complementary slackness gives a strict upper
bound below one for every optimal pair, and characterizes the
zero-distance case. Successive coordinate minimization selects a unique
pair once a coordinate order is fixed. The construction is undefined at
a zero residual; a separate convention assigns the statistic the value
zero there. We give proofs, an explicit example, and a selection policy
that uses the statistic only after primary residual comparisons. The
accompanying numerical implementation and discrete Lean results have
distinct, stated scopes.

\subsection{1. Problem and relation to existing
methods}\label{problem-and-relation-to-existing-methods}

Let \(B:\mathbb R^n\to\mathbb R^m\) be a fixed linear map, with
\(m\ge1\), and let \(\omega\in\mathbb R^m\). Define

\[
\Phi(\omega)=\min_{a\in\mathbb R^n}\|\omega-Ba\|_1.
\]

For a graph, \(B\) may be its vertex-to-edge incidence map. The minimum
is a norm on the quotient by \(\operatorname{im}B\) and a seminorm on
the original vector space. Linear programming supplies optimality and
duality statements {[}1{]}. The finite-dimensional projector distance
used below is standard {[}2{]}. The contribution here is the specified
combination of these constructions and its primal--dual bound, rather
than a new duality or trace-distance theorem.

\subsection{2. The signed square-root
map}\label{the-signed-square-root-map}

For \(v\ne0\), put \(M(v)=\sum_i|v_i|\) and

\[
\psi(v)_i=\operatorname{sgn}(v_i)\sqrt{|v_i|/M(v)},\qquad
\rho(v)=\psi(v)\psi(v)^T.
\]

The sign at zero is immaterial because that coordinate of \(\psi\) is
zero. We use \(\operatorname{sgn}(0)=1\) in the implementation.

\textbf{Proposition 2.1.} The matrix \(\rho(v)\) is positive
semidefinite, has trace one and rank one, and satisfies
\(\rho(v)^2=\rho(v)\). For \(c>0\), \(\rho(cv)=\rho(v)=\rho(-v)\).

\textbf{Proof.} The squared Euclidean norm of \(\psi(v)\) is
\(\sum_i|v_i|/M(v)=1\). Thus \(x^T\rho(v)x=(x^T\psi(v))^2\ge0\), the
trace is one, and multiplication of the two outer products gives
\(\rho(v)^2=\psi(v)(\psi(v)^T\psi(v))\psi(v)^T=\rho(v)\). Positive
scaling cancels in the normalized weights; negation changes the unit
vector's common sign and leaves its outer product unchanged.

For real unit vectors \(u,v\), the trace norm gives

\[
\frac12\|uu^T-vv^T\|_{\mathrm{tr}}
 =\sqrt{1-|u^Tv|^2}.
\]

Indeed, outside their span the difference is zero. On their span it has
trace zero and eigenvalues \(\pm\sqrt{1-|u^Tv|^2}\), with the
coincident-ray case obtained directly. This is a finite matrix identity,
with no physical interpretation assumed.

\subsection{3. Selecting an optimal
pair}\label{selecting-an-optimal-pair}

The residual and dual optimal sets are

\[
H^*(\omega)=\{h\in\omega-\operatorname{im}B:\|h\|_1=\Phi(\omega)\},
\]

\[
W^*(\omega)=\{\varphi:\|\varphi\|_\infty\le1,\ B^T\varphi=0,
\ \varphi^T\omega=\Phi(\omega)\}.
\]

Both sets are nonempty and compact. For the primal, the affine residual
space is closed and its intersection with any sufficiently large norm
ball is compact; a continuous norm attains its minimum there. The dual
feasible set is compact, and finite-dimensional norm duality gives the
stated equality of optimal values {[}1{]}. An optimal potential need not
be unique, but its residual belongs to \(H^*\).

Fix a coordinate order \(1,\ldots,m\). On either optimal set, minimize
the first coordinate, then the second on the remaining minimizers, and
continue. Each stage is nonempty and compact. At the last stage all
coordinates are fixed, so the remaining set contains exactly one vector.
Denote the resulting pair by \((h^*,\varphi^*)\). It is unique relative
to the declared coordinate order; it is not invariant under an arbitrary
change of that convention.

Support-first minimization is not a substitute for this construction. On
two disjoint directed triangles, a residual class can have optimal set

\[
\{h\ge0:h_1+h_2+h_3=1,\ h_4+h_5+h_6=1\}.
\]

Its lexicographically first possible sorted support is \((1,2,3,4)\).
Within that support, the first coordinate has infimum zero without
attaining it: \(h=(t,(1-t)/2,(1-t)/2,1,0,0)\) for \(0<t<1\). The stratum
is not closed.

\subsection{4. Alignment and its bounds}\label{alignment-and-its-bounds}

When \(\Phi(\omega)>0\), define

\[
\Xi(\omega)=\frac12\|\rho(h^*)-\rho(\varphi^*)\|_{\mathrm{tr}}.
\]

When \(\Phi(\omega)=0\), define \(\Xi(\omega)=0\) separately. This value
is a convention: the density lift of the zero residual does not exist.

\textbf{Theorem 4.1.} For any optimal primal--dual pair \((h,\varphi)\)
with \(\Phi>0\) and \(N=\|\varphi\|_1\),

\[
1\le N\le m,\qquad
0\le\frac12\|\rho(h)-\rho(\varphi)\|_{\mathrm{tr}}
\le\sqrt{1-1/N}\le\sqrt{1-1/m}<1.
\]

\textbf{Proof.} Dual feasibility and optimality imply
\(\varphi^Th=\varphi^T\omega=\|h\|_1\). Each summand
\(|h_i|-\varphi_i h_i\) is nonnegative, so it is zero. Thus
\(\varphi_i=\operatorname{sgn}(h_i)\) whenever \(h_i\ne0\). In
particular \(\|\varphi\|_\infty=1\), whence \(1\le N\le m\).
Consequently

\[
\langle\psi(h),\psi(\varphi)\rangle
=\frac{\sum_{h_i\ne0}\sqrt{|h_i|}}{\sqrt{\Phi N}}
\ge\frac{\sqrt{\sum_i|h_i|}}{\sqrt{\Phi N}}
=\frac1{\sqrt N}.
\]

The trace-distance identity gives the result.

\textbf{Corollary 4.2.} The distance is zero exactly when the two
supports coincide and \(|h_i|=\Phi/N\) on that support. Their signs then
agree automatically.

\textbf{Proof.} Zero distance means equal rank-one projectors, hence
equal unit vectors up to a common sign. Their overlap is positive by
Theorem 4.1, so the common sign is positive. Comparing their squared
coordinates gives \(|h_i|/\Phi=|\varphi_i|/N\). On the primal support,
\(|\varphi_i|=1\); outside it equality requires \(\varphi_i=0\). The
converse follows by substitution.

\subsection{5. Worked example and a selection
policy}\label{worked-example-and-a-selection-policy}

On a directed triangle take \(h=(2,1,1)\) and \(\varphi=(1,1,1)\). Their
pairing and primal mass are both four, and the circulation constraint
\(B^T\varphi=0\) holds. These are an optimal pair for the class of
\(h\). Here \(N=3\) and

\[
\langle\psi(h),\psi(\varphi)\rangle=\frac{1+\sqrt2}{\sqrt6},\qquad
\Xi=\sqrt{\frac{3-2\sqrt2}{6}}>0.
\]

This pair illustrates why sign and support agreement alone do not imply
zero distance. It need not be the pair selected by coordinate
minimization.

One possible decision policy compares tuples \((\Phi,\Gamma,R,\Xi)\)
with a resolution \(\epsilon>0\). It accepts a candidate if one of these
conditions holds:

\begin{enumerate}
\def\labelenumi{\arabic{enumi}.}
\tightlist
\item
  \(\Phi'<\Phi-\epsilon\).
\item
  \(\Phi-\epsilon\le\Phi'\le\Phi\) and \(\Gamma'<\Gamma-\epsilon\).
\item
  \(\Phi-\epsilon\le\Phi'\le\Phi\),
  \(\Gamma-\epsilon\le\Gamma'\le\Gamma\), \(R'\le R_{\max}\) and
  \(\Xi'<\Xi-\epsilon\).
\end{enumerate}

This policy never increases the primary coordinate. The ratio condition
is applied only in the third branch; primary or secondary improvement
can be accepted without it. This is the specified behavior, rather than
a general feasibility or convergence result. All tuple entries must be
computed or validated for their stated mathematical roles before
interpreting a decision.

\subsection{6. Implementation and formal
scope}\label{implementation-and-formal-scope}

The Python module \nolinkurl{code/mod_conditional_density_lift_core.py}
implements the numerical square-root lift and trace distance. Its
numerical function accepts supplied vectors; it does not certify their
optimality or perform the successive coordinate selector. The
linear-program examples use floating-point optimization and cannot serve
as exact certificates merely because a solver reports success. The
explicit unverified-override option is outside the mathematical
definition.

An optional zero-obstruction certificate is bound to the supplied
cochain and checks its coboundary equality over the exact rational
values represented by the finite binary inputs. A numerical
near-equality does not certify an exact zero class. The numerical lift
refuses inputs whose total mass cannot be stored as a finite
floating-point number, rather than returning a clipped mass.

The module also contains exact integer/rational checks for normalized
absolute weights, the Cauchy inequality, complementary slackness and
rational decision comparisons. \nolinkurl{lean4/Xi.lean} formalizes
corresponding discrete statements. The real rank-one matrix
construction, compactness argument and square-root bound above are prose
proofs, not results of the discrete Lean development. The supplied
census lists the declarations audited by the pinned compiler.

\subsection{7. Limitations}\label{limitations}

The statistic depends on a selected optimal pair and a coordinate
convention. It discards total residual mass and cannot replace the
quotient residual as a measure of that mass. Its definition at zero is
separate from the density formula. A small statistic does not imply
feasibility, convergence, or preservation of constraints. The finite
matrix encoding does not derive quantum mechanics or any law of physical
measurement.

\subsection{Publication information}\label{publication-information}

Version DOI:
\href{https://doi.org/10.5281/zenodo.23604860}{10.5281/zenodo.23604860}.
Concept DOI:
\href{https://doi.org/10.5281/zenodo.20192296}{10.5281/zenodo.20192296}.
The public record identifies the October 23, 2026 edition as version
2.0.5.

\subsection{References}\label{references}

\begin{enumerate}
\def\labelenumi{\arabic{enumi}.}
\tightlist
\item
  S. Boyd and L. Vandenberghe, \emph{Convex Optimization}, Cambridge
  University Press, 2004, Chapters 4--5.
  \href{https://web.stanford.edu/~boyd/cvxbook/}{Author-hosted book}.
\item
  J. Watrous, \emph{The Theory of Quantum Information}, Cambridge
  University Press, 2018, Chapter 3.
  \href{https://cs.uwaterloo.ca/~watrous/TQI/}{Author-hosted text and
  chapters}.
\end{enumerate}

\end{document}

```

## `atlas/archive/070_pea/110_conditional_density_lift_and_dual_witness_xi_functional/density_lift.zip.sha256`

- original: `atlas/archive/070_pea/110_conditional_density_lift_and_dual_witness_xi_functional/density_lift.zip.sha256`
- sha256: `d040e4b2c2d908618273170894f746fda72e8d703ffc402eb705925e423d3747`
- words: 2
- also_byte_identical:
  - `atlas/archive/090_finite_obstruction_calculus/080_conditional_density_lift_and_dual_witness_xi_functional/density_lift.zip.sha256`

```text
aa2537fb710074813f13a8df134a3811da2fe626cbe6478aafe2a0efaef5f955  density_lift.zip

```

## `atlas/archive/070_pea/110_conditional_density_lift_and_dual_witness_xi_functional/density_lift_change_log.md`

- original: `atlas/archive/070_pea/110_conditional_density_lift_and_dual_witness_xi_functional/density_lift_change_log.md`
- sha256: `80b4537fe6eedf0036a009da80e1710a0e76bce52aae96c2870780d11d48c8b8`
- words: 151
- also_byte_identical:
  - `atlas/archive/090_finite_obstruction_calculus/080_conditional_density_lift_and_dual_witness_xi_functional/density_lift_change_log.md`

```markdown
# Revision history

## Version 2.0.5 — 2026-10-23

- Prepared republication metadata and reader-facing artifacts for this date.
- Retained mathematical claims, proof scope and the Lean 4.35.0 pin.
- Initial preparation preserved the earlier package before DOI assignment.
- Recorded published DOI `10.5281/zenodo.23604860` and confirmed its concept DOI to `10.5281/zenodo.20192296`, verified against Zenodo and DataCite.
- Preserved the downloaded published PDF and ZIP, which matched the pre-refresh local bytes. Rebuilt local DOI-bearing artifacts; no replacement upload was performed.

## Version 2.0.4 — 2026-10-16

- Rewrote the manuscript as public mathematical exposition with explicit
  hypotheses, proofs, counterexamples and implementation boundaries.
- Removed unsupported external formal-source references and unverified
  scholarly citations from the current paper.
- Added source-bound TeX/PDF rendering, complete local declaration auditing,
  reproducibility instructions and a sealed archive of the revised sources.
- Retained previous release bytes outside the new public archive. No new
  Zenodo record or DOI is asserted.

```

## `atlas/archive/070_pea/110_conditional_density_lift_and_dual_witness_xi_functional/LICENSE-CODE`

- original: `atlas/archive/070_pea/110_conditional_density_lift_and_dual_witness_xi_functional/LICENSE-CODE`
- sha256: `871dc897b5eaccc672a5200768dc0a8e9e088d25a93eac9d2415a0ac953c0bea`
- words: 170
- also_byte_identical:
  - `atlas/archive/070_pea/130_constraint_level_regulation_via_multi_channel_obstruction_diagnostics/LICENSE-CODE`
  - `atlas/archive/070_pea/190_authority_firewall_and_verification_limits/LICENSE-CODE`
  - `atlas/archive/090_finite_obstruction_calculus/080_conditional_density_lift_and_dual_witness_xi_functional/LICENSE-CODE`

```text
MIT License

Copyright (c) 2026 Jeremy H. Carroll

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the "Software"), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.

```

## `atlas/archive/070_pea/110_conditional_density_lift_and_dual_witness_xi_functional/MANIFEST.sha256`

- original: `atlas/archive/070_pea/110_conditional_density_lift_and_dual_witness_xi_functional/MANIFEST.sha256`
- sha256: `e46eac0abd04769a43ccba43152e35310fa1e8effd9f86953ef0115de956b5ed`
- words: 80
- also_byte_identical:
  - `atlas/archive/090_finite_obstruction_calculus/080_conditional_density_lift_and_dual_witness_xi_functional/MANIFEST.sha256`

```text
48747480eddba024928d03be9bf83dc579e5515768647507a767e8187a85c9ab  .gitattributes
369d97c66bf0b434ae2dd49a2d3a1c7f2d10fa5cba0086c80a4c5900bb068635  CITATION.cff
9e5f1b3c610b9c2da5c313bf81d577a7d1acec686bdb0384edefa6df0f90cd94  LICENSE
871dc897b5eaccc672a5200768dc0a8e9e088d25a93eac9d2415a0ac953c0bea  LICENSE-CODE
c71d239df91726fc519c6eb72d318ec65820627232b2f796219e87dcf35d0ab4  LICENSE-TOOLS
289d6552f2130afb90c4bc6314accbc227fa4df22dbfe82cb2406404a591050b  README.md
c109aca88bc747b8578442a644adbdb6378a2bf8f42a95c14840535494898892  code/deposit_paths.py
fb5a4e8f80f2d7d1c3eeb3ca3fa90bda36f4897d6dd18918c2e326c2d1cb8fc0  code/mod_conditional_density_lift_core.py
e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855  code/tests/__init__.py
3b2b32c3f53d9cfb3cffc65872ea056b5e3dde639fe5f420f856699d5dc8d66c  code/tests/test_conditional_density_lift.py
93ff652622cc99cf697c3f3e19a0aa7ea490f230598e59226dee42128a66ae74  code/tests/test_lp_solver_integration.py
e4c2c69848e5628beadf674789d04d0060c0dbc3b200c8da9d6e225de8381034  code/tests/test_publication_boundaries.py
112b85c0909a06765671a9ed0d2aaee28c993e5b027310fec6d7abe483368e31  code/tests/test_release_envelope.py
39b240b2592290928123eb7f457c8e0ceacfb513a59042eba77418841a6bdb37  density_lift.md
02ecd39b21a417ec1c6c07d65638fb27276b64b354c33206bddf669617ea0787  density_lift.pdf
e7dffd44639d6150e9f3579065c810894082bcf6abab5b5812045b1050c7fb9b  density_lift.tex
80b4537fe6eedf0036a009da80e1710a0e76bce52aae96c2870780d11d48c8b8  density_lift_change_log.md
db44d4647f130782aa24e079771db8cbe6a27bf38b5d9ed467cf7fe8e8846d78  docs/descriptions.md
7b00ced010061a83bdab0b724ea669b5f59ab5861db378814c46089a7f5cccfd  docs/keywords.md
a0d0f244aed66a80fde945ad9b3a5ce06b881ab2a04a84a5f40c04110be1ecc4  docs/publication_record.json
f6581b18b875c0973f55abb01d25ddafc27b2b369619e0a3ff65313e10159c37  docs/quick_start.md
3aa820a753c6801c519f798fa0e48c75f6b8613a842990666565163cd9f3ac8b  docs/references.md
0316b2c9fca467171c80922bea2d560292663f089f10d67cea365b110d332e25  lean4/Census.lean
857916859b96f8198f723ea349ff576a33c14a38abfcfafed050830138a58322  lean4/Xi.lean
e41e44a84fb1591581e28d37f3c35fff650e322d3c34babdaf8a8225e89af9d0  lean4/axiom_binding.json
1c2f51ba6aa88fe61f875f8d198cced43cfe42486664622187b6e31e439bd328  lean4/axiom_report.txt
a9d5ba2e4151f59ad0a4938c339f5adf7136048d1dd2dde21fbc2a651bbf5754  lean4/lake-manifest.json
c38eb2fed6c11fff3a3a20c3cb75b8afa57f562f9a6d9a9f2f30750c39e5731d  lean4/lakefile.lean
ca5f1f601d34c49079e38d7e7041eb0f2a9c227fbc1df0f404820069a052330c  lean4/lean-toolchain
96aa5998e7610b6e9b710e63d0adabb36f1929d6c3b5b4f8cd88a3b38c3aab10  pyproject.toml
e00b62e6fba46b703d2383951f8420cef49916e7b3c738bd5e76334dff0c5a06  release_identity.json
b9064f39ce410750f8212ada2469142e7239efecd6b6393c98170c46347fd1c4  render_binding.json
07789f9bbce7b3cbff123470b957318d638bdd8e58a7c7aa14c774502c771274  scripts/build_pdf.py
49aa40211133c471072887d6b4d86b20456af19c69af1e9c41e336041fd8d051  scripts/paper_code_wrap.lua
3dc2086cb1f07224d9e1d9d986179f06a35939333fdcb304753511e29cbdbd0b  scripts/regen_sha256sums.py
a74a1471a16e6b13d6310a88bd9fd19dead153e3f7d458b483f75cac7a5e79cd  tools/rebuild_release.py
d28818649897af1e24e5e12325941e40a7373b772224b2eb492e3ab91e5bba7f  tools/replay_lean_axiom_census.py
0b5e2ffb2e22c20192af97e018bd6a48e9528ebff951d47fc0cfd6c567f471ec  tools/validate_release.py
a828cde689edb027b274c7df62cdef9d1d036863b486e22789482b0935cb4355  verify_deposit.py
21e559feec27a273be63b45ec279a3f3fe0813db303e7a5afc3273cff1ae61b8  zenodo_metadata.json

```

## `atlas/archive/070_pea/110_conditional_density_lift_and_dual_witness_xi_functional/pyproject.toml`

- original: `atlas/archive/070_pea/110_conditional_density_lift_and_dual_witness_xi_functional/pyproject.toml`
- sha256: `96aa5998e7610b6e9b710e63d0adabb36f1929d6c3b5b4f8cd88a3b38c3aab10`
- words: 62
- also_byte_identical:
  - `atlas/archive/090_finite_obstruction_calculus/080_conditional_density_lift_and_dual_witness_xi_functional/pyproject.toml`

```text
[build-system]
requires = ["setuptools>=61"]
build-backend = "setuptools.build_meta"

[project]
name = "paper-009-density-lift"
version = "2.0.5"
description = "Conditional density lifts and a primal–dual alignment statistic"
readme = "README.md"
requires-python = ">=3.12"
dependencies = ["numpy>=1.26", "scipy>=1.11"]

[project.optional-dependencies]
dev = ["pytest>=8.3,<10"]

[tool.setuptools]
package-dir = {"" = "code"}
py-modules = ["mod_conditional_density_lift_core", "deposit_paths"]

[tool.pytest.ini_options]
testpaths = ["code/tests"]
pythonpath = ["code"]

[tool.ruff]
target-version = "py312"
line-length = 100

```

## `atlas/archive/070_pea/110_conditional_density_lift_and_dual_witness_xi_functional/README.md`

- original: `atlas/archive/070_pea/110_conditional_density_lift_and_dual_witness_xi_functional/README.md`
- sha256: `289d6552f2130afb90c4bc6314accbc227fa4df22dbfe82cb2406404a591050b`
- words: 299
- also_byte_identical:
  - `atlas/archive/090_finite_obstruction_calculus/080_conditional_density_lift_and_dual_witness_xi_functional/README.md`

```markdown
# Conditional density lifts and a primal–dual alignment statistic

Jeremy H. Carroll. Version 2.0.5, 2026-10-23.

Read [density_lift.md](density_lift.md) or `density_lift.pdf`. The archive is `density_lift.zip` and its
checksum sidecar is `density_lift.zip.sha256`. Published version DOI: [10.5281/zenodo.23604860](https://doi.org/10.5281/zenodo.23604860). The local package now records the DOI and confirmed concept lineage; these refreshed files have not been uploaded to replace the deposited files.

The real projector construction and strict primal-dual distance bound have prose proofs. Lean checks discrete integer and rational statements. Numerical vector evaluation does not establish optimality or compute the canonical selector.

## Reproduction

``​`text
python -m pip install ".[dev]"
python -m pytest code/tests -p no:cacheprovider --runxfail
python verify_deposit.py --lean --require-archive
``​`

See [the quick start](docs/quick_start.md), [description](docs/descriptions.md)
and [references](docs/references.md). The two checksum manifests cover the
complete payload. Archive verification checks the complete deterministic ZIP,
its member bytes and its external SHA-256 sidecar.

## Licenses

| Material | License |
| --- | --- |
| Manuscript, renders and documentation | CC-BY-4.0, see LICENSE |
| Reference module, mathematical tests and Lean sources | MIT, see LICENSE-CODE |
| Renderer, Lua filter and code/deposit_paths.py | Apache-2.0, see LICENSE-TOOLS |

Previous sources and identifiers are retained under `_support/history/` in the
research checkout. That directory is excluded from the new public archive.
It is not a dependency of the extracted package.

## Version lineage

The current record is [10.5281/zenodo.23604860](https://doi.org/10.5281/zenodo.23604860), under concept DOI
[10.5281/zenodo.20192296](https://doi.org/10.5281/zenodo.20192296). Both were verified against Zenodo and DataCite on 2026-10-23. The registry labels this edition `v2.0.5 Pre-Print`; the package uses semantic version `2.0.5`.

The earlier record `10.5281/zenodo.20192297` belongs to the same concept DOI. The existing concept lineage is preserved. The [publication record](docs/publication_record.json) binds the downloaded published PDF and ZIP, which matched the local files before this DOI refresh.

For an extracted download whose ZIP remains in its parent directory, use
`python verify_deposit.py --lean --archive ../density_lift.zip`.

```

## `atlas/archive/070_pea/110_conditional_density_lift_and_dual_witness_xi_functional/release_identity.json`

- original: `atlas/archive/070_pea/110_conditional_density_lift_and_dual_witness_xi_functional/release_identity.json`
- sha256: `e00b62e6fba46b703d2383951f8420cef49916e7b3c738bd5e76334dff0c5a06`
- words: 75
- also_byte_identical:
  - `atlas/archive/090_finite_obstruction_calculus/080_conditional_density_lift_and_dual_witness_xi_functional/release_identity.json`

```json
{
  "title": "Conditional density lifts and a primal–dual alignment statistic",
  "version": "2.0.5",
  "publication_date": "2026-10-23",
  "manuscript": "density_lift.md",
  "archive": "density_lift.zip",
  "creators": [
    {
      "name": "Carroll, Jeremy H."
    }
  ],
  "upload_type": "publication",
  "publication_type": "preprint",
  "component_licenses": {
    "text": "CC-BY-4.0",
    "reference_code_tests_and_lean": "MIT",
    "renderer_lua_and_path_helper": "Apache-2.0"
  },
  "doi": "10.5281/zenodo.23604860",
  "concept_doi": "10.5281/zenodo.20192296",
  "status": "published_record_verified",
  "external_deposit_performed": false,
  "prior_record_verification": {
    "record_doi": "10.5281/zenodo.20192297",
    "concept_doi": "10.5281/zenodo.20192296",
    "source": "https://api.datacite.org/dois/10.5281/zenodo.20192297",
    "verified_on": "2026-10-16"
  },
  "source_baseline_commit": "a93efbd5f432bc91f88e27d85c1ad99436147b52",
  "local_artifact_state": "doi_metadata_refresh_not_uploaded",
  "current_record_verification": {
    "record": "docs/publication_record.json",
    "source": "https://zenodo.org/api/records/23604860",
    "datacite_source": "https://api.datacite.org/dois/10.5281/zenodo.23604860",
    "verified_on": "2026-10-23"
  }
}

```

## `atlas/archive/070_pea/110_conditional_density_lift_and_dual_witness_xi_functional/render_binding.json`

- original: `atlas/archive/070_pea/110_conditional_density_lift_and_dual_witness_xi_functional/render_binding.json`
- sha256: `b9064f39ce410750f8212ada2469142e7239efecd6b6393c98170c46347fd1c4`
- words: 39
- also_byte_identical:
  - `atlas/archive/090_finite_obstruction_calculus/080_conditional_density_lift_and_dual_witness_xi_functional/render_binding.json`

```json
{
  "source": "density_lift.md",
  "tex": "density_lift.tex",
  "pdf": "density_lift.pdf",
  "sha256": {
    "density_lift.md": "39b240b2592290928123eb7f457c8e0ceacfb513a59042eba77418841a6bdb37",
    "density_lift.tex": "e7dffd44639d6150e9f3579065c810894082bcf6abab5b5812045b1050c7fb9b",
    "density_lift.pdf": "02ecd39b21a417ec1c6c07d65638fb27276b64b354c33206bddf669617ea0787",
    "scripts/build_pdf.py": "07789f9bbce7b3cbff123470b957318d638bdd8e58a7c7aa14c774502c771274",
    "scripts/paper_code_wrap.lua": "49aa40211133c471072887d6b4d86b20456af19c69af1e9c41e336041fd8d051"
  },
  "pages": 4,
  "missing_glyphs": 0,
  "overfull_hbox_gt_10pt": 0,
  "pandoc": "pandoc 3.7.0.2",
  "xelatex": "MiKTeX-XeTeX 4.16 (MiKTeX 25.12)",
  "passes": 3,
  "formal_replay": "NOT_PERFORMED"
}

```

## `atlas/archive/070_pea/110_conditional_density_lift_and_dual_witness_xi_functional/SHA256SUMS`

- original: `atlas/archive/070_pea/110_conditional_density_lift_and_dual_witness_xi_functional/SHA256SUMS`
- sha256: `2435e2fec42d1c1dd066c7bf944d205f386e27ee3659b87f8b069c7a18cde52e`
- words: 82
- also_byte_identical:
  - `atlas/archive/090_finite_obstruction_calculus/080_conditional_density_lift_and_dual_witness_xi_functional/SHA256SUMS`

```text
48747480eddba024928d03be9bf83dc579e5515768647507a767e8187a85c9ab  .gitattributes
369d97c66bf0b434ae2dd49a2d3a1c7f2d10fa5cba0086c80a4c5900bb068635  CITATION.cff
9e5f1b3c610b9c2da5c313bf81d577a7d1acec686bdb0384edefa6df0f90cd94  LICENSE
871dc897b5eaccc672a5200768dc0a8e9e088d25a93eac9d2415a0ac953c0bea  LICENSE-CODE
c71d239df91726fc519c6eb72d318ec65820627232b2f796219e87dcf35d0ab4  LICENSE-TOOLS
e46eac0abd04769a43ccba43152e35310fa1e8effd9f86953ef0115de956b5ed  MANIFEST.sha256
289d6552f2130afb90c4bc6314accbc227fa4df22dbfe82cb2406404a591050b  README.md
c109aca88bc747b8578442a644adbdb6378a2bf8f42a95c14840535494898892  code/deposit_paths.py
fb5a4e8f80f2d7d1c3eeb3ca3fa90bda36f4897d6dd18918c2e326c2d1cb8fc0  code/mod_conditional_density_lift_core.py
e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855  code/tests/__init__.py
3b2b32c3f53d9cfb3cffc65872ea056b5e3dde639fe5f420f856699d5dc8d66c  code/tests/test_conditional_density_lift.py
93ff652622cc99cf697c3f3e19a0aa7ea490f230598e59226dee42128a66ae74  code/tests/test_lp_solver_integration.py
e4c2c69848e5628beadf674789d04d0060c0dbc3b200c8da9d6e225de8381034  code/tests/test_publication_boundaries.py
112b85c0909a06765671a9ed0d2aaee28c993e5b027310fec6d7abe483368e31  code/tests/test_release_envelope.py
39b240b2592290928123eb7f457c8e0ceacfb513a59042eba77418841a6bdb37  density_lift.md
02ecd39b21a417ec1c6c07d65638fb27276b64b354c33206bddf669617ea0787  density_lift.pdf
e7dffd44639d6150e9f3579065c810894082bcf6abab5b5812045b1050c7fb9b  density_lift.tex
80b4537fe6eedf0036a009da80e1710a0e76bce52aae96c2870780d11d48c8b8  density_lift_change_log.md
db44d4647f130782aa24e079771db8cbe6a27bf38b5d9ed467cf7fe8e8846d78  docs/descriptions.md
7b00ced010061a83bdab0b724ea669b5f59ab5861db378814c46089a7f5cccfd  docs/keywords.md
a0d0f244aed66a80fde945ad9b3a5ce06b881ab2a04a84a5f40c04110be1ecc4  docs/publication_record.json
f6581b18b875c0973f55abb01d25ddafc27b2b369619e0a3ff65313e10159c37  docs/quick_start.md
3aa820a753c6801c519f798fa0e48c75f6b8613a842990666565163cd9f3ac8b  docs/references.md
0316b2c9fca467171c80922bea2d560292663f089f10d67cea365b110d332e25  lean4/Census.lean
857916859b96f8198f723ea349ff576a33c14a38abfcfafed050830138a58322  lean4/Xi.lean
e41e44a84fb1591581e28d37f3c35fff650e322d3c34babdaf8a8225e89af9d0  lean4/axiom_binding.json
1c2f51ba6aa88fe61f875f8d198cced43cfe42486664622187b6e31e439bd328  lean4/axiom_report.txt
a9d5ba2e4151f59ad0a4938c339f5adf7136048d1dd2dde21fbc2a651bbf5754  lean4/lake-manifest.json
c38eb2fed6c11fff3a3a20c3cb75b8afa57f562f9a6d9a9f2f30750c39e5731d  lean4/lakefile.lean
ca5f1f601d34c49079e38d7e7041eb0f2a9c227fbc1df0f404820069a052330c  lean4/lean-toolchain
96aa5998e7610b6e9b710e63d0adabb36f1929d6c3b5b4f8cd88a3b38c3aab10  pyproject.toml
e00b62e6fba46b703d2383951f8420cef49916e7b3c738bd5e76334dff0c5a06  release_identity.json
b9064f39ce410750f8212ada2469142e7239efecd6b6393c98170c46347fd1c4  render_binding.json
07789f9bbce7b3cbff123470b957318d638bdd8e58a7c7aa14c774502c771274  scripts/build_pdf.py
49aa40211133c471072887d6b4d86b20456af19c69af1e9c41e336041fd8d051  scripts/paper_code_wrap.lua
3dc2086cb1f07224d9e1d9d986179f06a35939333fdcb304753511e29cbdbd0b  scripts/regen_sha256sums.py
a74a1471a16e6b13d6310a88bd9fd19dead153e3f7d458b483f75cac7a5e79cd  tools/rebuild_release.py
d28818649897af1e24e5e12325941e40a7373b772224b2eb492e3ab91e5bba7f  tools/replay_lean_axiom_census.py
0b5e2ffb2e22c20192af97e018bd6a48e9528ebff951d47fc0cfd6c567f471ec  tools/validate_release.py
a828cde689edb027b274c7df62cdef9d1d036863b486e22789482b0935cb4355  verify_deposit.py
21e559feec27a273be63b45ec279a3f3fe0813db303e7a5afc3273cff1ae61b8  zenodo_metadata.json

```

## `atlas/archive/070_pea/110_conditional_density_lift_and_dual_witness_xi_functional/zenodo_metadata.json`

- original: `atlas/archive/070_pea/110_conditional_density_lift_and_dual_witness_xi_functional/zenodo_metadata.json`
- sha256: `21e559feec27a273be63b45ec279a3f3fe0813db303e7a5afc3273cff1ae61b8`
- words: 296
- also_byte_identical:
  - `atlas/archive/090_finite_obstruction_calculus/080_conditional_density_lift_and_dual_witness_xi_functional/zenodo_metadata.json`

```json
{
  "title": "Conditional density lifts and a primal–dual alignment statistic",
  "upload_type": "publication",
  "publication_type": "preprint",
  "creators": [
    {
      "name": "Carroll, Jeremy H."
    }
  ],
  "publication_date": "2026-10-23",
  "version": "2.0.5",
  "language": "eng",
  "access_right": "open",
  "license": "cc-by-4.0",
  "description": "A nonzero real vector can be mapped to a unit vector by taking signed square\nroots of its normalized absolute coordinates. The associated rank-one projector\nretains relative magnitudes and signs while forgetting total mass and common\nsign. We apply this construction to an optimal residual and an optimal dual\nwitness for a finite-dimensional minimum-distance problem in the sum norm.\nTheir trace distance defines an alignment statistic. Complementary slackness\ngives a strict upper bound below one for every optimal pair, and characterizes\nthe zero-distance case. Successive coordinate minimization selects a unique\npair once a coordinate order is fixed. The construction is undefined at a zero\nresidual; a separate convention assigns the statistic the value zero there.\nWe give proofs, an explicit example, and a selection policy that uses the\nstatistic only after primary residual comparisons. The accompanying numerical\nimplementation and discrete Lean results have distinct, stated scopes.\n\nThe real projector construction and strict primal-dual distance bound have prose proofs. Lean checks discrete integer and rational statements. Numerical vector evaluation does not establish optimality or compute the canonical selector.",
  "keywords": [
    "primal-dual optimization",
    "trace distance",
    "signed square-root map",
    "finite-dimensional quotient norm"
  ],
  "notes": "Manuscript and documentation: CC-BY-4.0. Reference software and tests: MIT. Renderer, Lua filter and path helper: Apache-2.0. Published record DOI and concept DOI verified on 2026-10-23. This local DOI metadata refresh has not replaced the files deposited on Zenodo.",
  "related_identifiers": [
    {
      "identifier": "https://web.stanford.edu/~boyd/cvxbook/",
      "relation": "cites",
      "resource_type": "publication-book",
      "scheme": "url"
    },
    {
      "identifier": "https://cs.uwaterloo.ca/~watrous/TQI/",
      "relation": "cites",
      "resource_type": "publication-book",
      "scheme": "url"
    },
    {
      "identifier": "10.5281/zenodo.20192297",
      "relation": "isNewVersionOf",
      "resource_type": "publication-preprint",
      "scheme": "doi"
    },
    {
      "identifier": "10.5281/zenodo.20192296",
      "relation": "isVersionOf",
      "resource_type": "publication-preprint",
      "scheme": "doi"
    }
  ],
  "doi": "10.5281/zenodo.23604860"
}

```

## `atlas/archive/070_pea/110_conditional_density_lift_and_dual_witness_xi_functional/docs/descriptions.md`

- original: `atlas/archive/070_pea/110_conditional_density_lift_and_dual_witness_xi_functional/docs/descriptions.md`
- sha256: `db44d4647f130782aa24e079771db8cbe6a27bf38b5d9ed467cf7fe8e8846d78`
- words: 412
- also_byte_identical:
  - `atlas/archive/090_finite_obstruction_calculus/080_conditional_density_lift_and_dual_witness_xi_functional/docs/descriptions.md`

```markdown
# Conditional density lifts and a primal–dual alignment statistic

Subtitle: A finite mathematical construction with explicit evidence boundaries

## Abstract

A nonzero real vector can be mapped to a unit vector by taking signed square
roots of its normalized absolute coordinates. The associated rank-one projector
retains relative magnitudes and signs while forgetting total mass and common
sign. We apply this construction to an optimal residual and an optimal dual
witness for a finite-dimensional minimum-distance problem in the sum norm.
Their trace distance defines an alignment statistic. Complementary slackness
gives a strict upper bound below one for every optimal pair, and characterizes
the zero-distance case. Successive coordinate minimization selects a unique
pair once a coordinate order is fixed. The construction is undefined at a zero
residual; a separate convention assigns the statistic the value zero there.
We give proofs, an explicit example, and a selection policy that uses the
statistic only after primary residual comparisons. The accompanying numerical
implementation and discrete Lean results have distinct, stated scopes.

## Why This Matters

The paper distinguishes what its diagnostic inequalities measure from stronger
claims that do not follow. Explicit definitions and counterexamples make the
selection policy and its limits inspectable.

## Core Theorems

The numbered propositions and proofs in the manuscript state their domains and
hypotheses. The revision separates quotient residuals, input norms, discrete
formal lemmas and numerical evaluations rather than treating them as equivalent.

## Formal Verification and Computational Artifacts

The package includes source code, tests, a pinned standalone Lean project, an
explicit declaration census and source-bound rendered files. The quick start
gives commands for replay. Each formal result retains the scope described in the
manuscript; test outcomes do not supply a theorem beyond that scope.

## Scope Boundaries and Non-Claims

The real projector construction and strict primal-dual distance bound have prose proofs. Lean checks discrete integer and rational statements. Numerical vector evaluation does not establish optimality or compute the canonical selector.

## Reproduction

See [quick_start.md](quick_start.md) for installation, tests, the Lean census,
rendering and independent archive checks. The manuscript and documentation use
CC-BY-4.0; reference software and tests use MIT. The renderer, Lua filter and path helper
retain Apache-2.0; see the component table in README.md.

## Related Identifiers and Citations

Verified scholarly sources are listed in [references.md](references.md).
The version DOI is [10.5281/zenodo.23604860](https://doi.org/10.5281/zenodo.23604860); its verified concept DOI is [10.5281/zenodo.20192296](https://doi.org/10.5281/zenodo.20192296). Zenodo and DataCite identify this as the published October 23, 2026 edition. The earlier record 10.5281/zenodo.20192297 belongs to the same concept DOI; the existing lineage is preserved.

```

## `atlas/archive/070_pea/110_conditional_density_lift_and_dual_witness_xi_functional/docs/keywords.md`

- original: `atlas/archive/070_pea/110_conditional_density_lift_and_dual_witness_xi_functional/docs/keywords.md`
- sha256: `7b00ced010061a83bdab0b724ea669b5f59ab5861db378814c46089a7f5cccfd`
- words: 16
- also_byte_identical:
  - `atlas/archive/090_finite_obstruction_calculus/080_conditional_density_lift_and_dual_witness_xi_functional/docs/keywords.md`

```markdown
# Keywords

- primal-dual optimization
- trace distance
- signed square-root map
- finite-dimensional quotient norm

```

## `atlas/archive/070_pea/110_conditional_density_lift_and_dual_witness_xi_functional/docs/publication_record.json`

- original: `atlas/archive/070_pea/110_conditional_density_lift_and_dual_witness_xi_functional/docs/publication_record.json`
- sha256: `a0d0f244aed66a80fde945ad9b3a5ce06b881ab2a04a84a5f40c04110be1ecc4`
- words: 112
- also_byte_identical:
  - `atlas/archive/090_finite_obstruction_calculus/080_conditional_density_lift_and_dual_witness_xi_functional/docs/publication_record.json`

```json
{
  "schema": "density-lift.publication-record.v1",
  "verified_on": "2026-10-23",
  "record_id": "23604860",
  "record_doi": "10.5281/zenodo.23604860",
  "concept_doi": "10.5281/zenodo.20192296",
  "status": "published",
  "datacite_state": "findable",
  "record_url": "https://zenodo.org/records/23604860",
  "doi_url": "https://doi.org/10.5281/zenodo.23604860",
  "registry_title": "Conditional Density Lift and Dual-Witness Xi Functional",
  "registry_version": "v2.0.5 Pre-Print",
  "publication_date": "2026-10-23",
  "sources": [
    {
      "url": "https://zenodo.org/api/records/23604860",
      "sha256": "d35463ace787395c1a41894d3837cfe0829459eeacf22eb6704d1688829dbefa"
    },
    {
      "url": "https://api.datacite.org/dois/10.5281/zenodo.23604860",
      "sha256": "1d1c8d20094f8bdabcbc1c901c3e692db9ba5fbf9eb4ecfa46c21ae868828b5c"
    }
  ],
  "published_files": [
    {
      "name": "density_lift.pdf",
      "bytes": 102651,
      "md5": "md5:5d080ca0ae7deaf69547547693701b0d",
      "sha256": "a644bbdf4cd642ae47e628145d9ca8d1a9433cea0ac2014ffa44c51d66b7fcb0",
      "download_url": "https://zenodo.org/api/records/23604860/files/density_lift.pdf/content",
      "matched_local_before_refresh": true
    },
    {
      "name": "density_lift.zip",
      "bytes": 178510,
      "md5": "md5:5220229cf1759506236038b42a28205a",
      "sha256": "8b9776a56b333adab93be4d125b81f73d2617d550999d81216a5c4cc13947d3a",
      "download_url": "https://zenodo.org/api/records/23604860/files/density_lift.zip/content",
      "matched_local_before_refresh": true
    }
  ],
  "local_refresh_uploaded": false,
  "scope": "Public record and downloaded file bytes verified. Refreshed local DOI metadata and renders have not been uploaded. Historical raw responses and published bytes are retained under _support, outside the deposit."
}

```

## `atlas/archive/070_pea/110_conditional_density_lift_and_dual_witness_xi_functional/docs/quick_start.md`

- original: `atlas/archive/070_pea/110_conditional_density_lift_and_dual_witness_xi_functional/docs/quick_start.md`
- sha256: `f6581b18b875c0973f55abb01d25ddafc27b2b369619e0a3ff65313e10159c37`
- words: 171
- also_byte_identical:
  - `atlas/archive/090_finite_obstruction_calculus/080_conditional_density_lift_and_dual_witness_xi_functional/docs/quick_start.md`

```markdown
# Reproduction

This is version 2.0.5, dated 2026-10-23, associated with DOI [10.5281/zenodo.23604860](https://doi.org/10.5281/zenodo.23604860). This local metadata refresh has not replaced the deposited files. Keep `density_lift.zip` and its `.sha256` sidecar in the same download
directory, extract the ZIP there, and enter the extracted package folder.

Use Python 3.12 or later with the dependencies in `pyproject.toml`:

``​`text
python -m pip install ".[dev]"
python -m pytest code/tests -p no:cacheprovider --runxfail
python verify_deposit.py --lean --archive ../density_lift.zip
``​`

Lean is pinned in `lean4/lean-toolchain` and has no external package dependency.
Run `python tools/replay_lean_axiom_census.py --check` to replay the declaration
census. The checker compares the requested names, allowed axioms and source
hashes; it does not turn discrete lemmas into unproved real-valued statements.

Rendering requires Pandoc, XeLaTeX, Times New Roman, Consolas and Latin Modern
Math. Run `python scripts/build_pdf.py` from the package root. A source edit
invalidates its render binding and checksum manifests. After all validation,
`python tools/rebuild_release.py` refreshes the archive; use `--check` for
read-only envelope verification. Tests and builds write only excluded caches
and scratch outputs. Checksum agreement establishes byte identity.

```

## `atlas/archive/070_pea/110_conditional_density_lift_and_dual_witness_xi_functional/docs/references.md`

- original: `atlas/archive/070_pea/110_conditional_density_lift_and_dual_witness_xi_functional/docs/references.md`
- sha256: `3aa820a753c6801c519f798fa0e48c75f6b8613a842990666565163cd9f3ac8b`
- words: 36
- also_byte_identical:
  - `atlas/archive/090_finite_obstruction_calculus/080_conditional_density_lift_and_dual_witness_xi_functional/docs/references.md`

```markdown
# References

1. S. Boyd and L. Vandenberghe, *Convex Optimization*, Cambridge University Press,
   2004, Chapters 4–5. [Author-hosted book](https://web.stanford.edu/~boyd/cvxbook/).
2. J. Watrous, *The Theory of Quantum Information*, Cambridge University Press,
   2018, Chapter 3. [Author-hosted text and chapters](https://cs.uwaterloo.ca/~watrous/TQI/).

```

## `atlas/archive/070_pea/110_conditional_density_lift_and_dual_witness_xi_functional/lean4/axiom_binding.json`

- original: `atlas/archive/070_pea/110_conditional_density_lift_and_dual_witness_xi_functional/lean4/axiom_binding.json`
- sha256: `e41e44a84fb1591581e28d37f3c35fff650e322d3c34babdaf8a8225e89af9d0`
- words: 67
- also_byte_identical:
  - `atlas/archive/090_finite_obstruction_calculus/080_conditional_density_lift_and_dual_witness_xi_functional/lean4/axiom_binding.json`

```json
{
  "declarations": [
    "nsum",
    "weightSum",
    "mass",
    "sumSq",
    "dotp",
    "term",
    "slack",
    "linfOk",
    "xiIfZero",
    "admissible",
    "natCast_mul",
    "sq_nonneg",
    "add_nonneg_pair",
    "add_div_same",
    "cast_ne_zero",
    "div_self",
    "mass_eq_nsum",
    "weight_div",
    "weights_sum_to_one",
    "natAbs_neg",
    "mass_neg",
    "weight_sign_cross",
    "natAbs_nsmul",
    "mass_scale",
    "weight_scale_cross",
    "expand_gap",
    "cross_id",
    "sq_eq_zero",
    "nonneg_of_mul_pos_left",
    "cross_nonneg",
    "sumSq_nonneg",
    "cauchy_gap_nonneg",
    "trichotomy_unit",
    "term_nonneg",
    "slack_nonneg",
    "forced_sign",
    "dual_mass_at_least_one",
    "zero_mass_convention",
    "not_lt_of_gt",
    "primary_decrease_accepts",
    "primary_increase_rejects",
    "secondary_increase_rejects",
    "guardrail_rejects"
  ],
  "source_sha256": {
    "lean4/Census.lean": "0316b2c9fca467171c80922bea2d560292663f089f10d67cea365b110d332e25",
    "lean4/lakefile.lean": "c38eb2fed6c11fff3a3a20c3cb75b8afa57f562f9a6d9a9f2f30750c39e5731d",
    "lean4/Xi.lean": "857916859b96f8198f723ea349ff576a33c14a38abfcfafed050830138a58322",
    "lean4/lean-toolchain": "ca5f1f601d34c49079e38d7e7041eb0f2a9c227fbc1df0f404820069a052330c",
    "lean4/lake-manifest.json": "a9d5ba2e4151f59ad0a4938c339f5adf7136048d1dd2dde21fbc2a651bbf5754",
    "tools/replay_lean_axiom_census.py": "d28818649897af1e24e5e12325941e40a7373b772224b2eb492e3ab91e5bba7f"
  },
  "axiom_report_sha256": "1c2f51ba6aa88fe61f875f8d198cced43cfe42486664622187b6e31e439bd328",
  "toolchain": "leanprover/lean4:v4.35.0"
}

```

## `atlas/archive/070_pea/110_conditional_density_lift_and_dual_witness_xi_functional/lean4/axiom_report.txt`

- original: `atlas/archive/070_pea/110_conditional_density_lift_and_dual_witness_xi_functional/lean4/axiom_report.txt`
- sha256: `1c2f51ba6aa88fe61f875f8d198cced43cfe42486664622187b6e31e439bd328`
- words: 261
- also_byte_identical:
  - `atlas/archive/090_finite_obstruction_calculus/080_conditional_density_lift_and_dual_witness_xi_functional/lean4/axiom_report.txt`

```text
'nsum' depends on axioms: []
'weightSum' depends on axioms: [Classical.choice, Quot.sound, propext]
'mass' depends on axioms: []
'sumSq' depends on axioms: []
'dotp' depends on axioms: [propext]
'term' depends on axioms: []
'slack' depends on axioms: [propext]
'linfOk' depends on axioms: []
'xiIfZero' depends on axioms: [Quot.sound, propext]
'admissible' depends on axioms: [Classical.choice, Quot.sound, propext]
'natCast_mul' depends on axioms: [propext]
'sq_nonneg' depends on axioms: [propext]
'add_nonneg_pair' depends on axioms: [Classical.choice, Quot.sound, propext]
'add_div_same' depends on axioms: [Classical.choice, Quot.sound, propext]
'cast_ne_zero' depends on axioms: [Quot.sound, propext]
'div_self' depends on axioms: [Classical.choice, Quot.sound, propext]
'mass_eq_nsum' depends on axioms: [propext]
'weight_div' depends on axioms: [Classical.choice, Quot.sound, propext]
'weights_sum_to_one' depends on axioms: [Classical.choice, Quot.sound, propext]
'natAbs_neg' depends on axioms: [propext]
'mass_neg' depends on axioms: [propext]
'weight_sign_cross' depends on axioms: [propext]
'natAbs_nsmul' depends on axioms: [propext]
'mass_scale' depends on axioms: [propext]
'weight_scale_cross' depends on axioms: [Classical.choice, Quot.sound, propext]
'expand_gap' depends on axioms: [Classical.choice, Quot.sound, propext]
'cross_id' depends on axioms: [Classical.choice, Quot.sound, propext]
'sq_eq_zero' depends on axioms: [propext]
'nonneg_of_mul_pos_left' depends on axioms: [Quot.sound, propext]
'cross_nonneg' depends on axioms: [Classical.choice, Quot.sound, propext]
'sumSq_nonneg' depends on axioms: [propext]
'cauchy_gap_nonneg' depends on axioms: [Classical.choice, Quot.sound, propext]
'trichotomy_unit' depends on axioms: [propext]
'term_nonneg' depends on axioms: [Classical.choice, Quot.sound, propext]
'slack_nonneg' depends on axioms: [Classical.choice, Quot.sound, propext]
'forced_sign' depends on axioms: [Classical.choice, Quot.sound, propext]
'dual_mass_at_least_one' depends on axioms: [Classical.choice, Quot.sound, propext]
'zero_mass_convention' depends on axioms: [Quot.sound, propext]
'not_lt_of_gt' depends on axioms: [Classical.choice, Quot.sound, propext]
'primary_decrease_accepts' depends on axioms: [Classical.choice, Quot.sound, propext]
'primary_increase_rejects' depends on axioms: [Classical.choice, Quot.sound, propext]
'secondary_increase_rejects' depends on axioms: [Classical.choice, Quot.sound, propext]
'guardrail_rejects' depends on axioms: [Classical.choice, Quot.sound, propext]

```

## `atlas/archive/070_pea/110_conditional_density_lift_and_dual_witness_xi_functional/lean4/lake-manifest.json`

- original: `atlas/archive/070_pea/110_conditional_density_lift_and_dual_witness_xi_functional/lean4/lake-manifest.json`
- sha256: `a9d5ba2e4151f59ad0a4938c339f5adf7136048d1dd2dde21fbc2a651bbf5754`
- words: 12
- also_byte_identical:
  - `atlas/archive/090_finite_obstruction_calculus/080_conditional_density_lift_and_dual_witness_xi_functional/lean4/lake-manifest.json`

```json
{"version": "1.2.0",
 "packagesDir": ".lake/packages",
 "packages": [],
 "name": "conditional_density_lift",
 "lakeDir": ".lake",
 "fixedToolchain": false}

```

## `atlas/archive/070_pea/110_conditional_density_lift_and_dual_witness_xi_functional/scripts/paper_code_wrap.lua`

- original: `atlas/archive/070_pea/110_conditional_density_lift_and_dual_witness_xi_functional/scripts/paper_code_wrap.lua`
- sha256: `49aa40211133c471072887d6b4d86b20456af19c69af1e9c41e336041fd8d051`
- words: 30
- also_byte_identical:
  - `atlas/archive/070_pea/130_constraint_level_regulation_via_multi_channel_obstruction_diagnostics/scripts/paper_code_wrap.lua`
  - `atlas/archive/070_pea/140_observer_robust_control_of_obstruction_diagnostics/scripts/paper_code_wrap.lua`
  - `atlas/archive/070_pea/150_operator_proposal_layer_for_finite_l1_obstruction_systems/scripts/paper_code_wrap.lua`
  - `atlas/archive/090_finite_obstruction_calculus/080_conditional_density_lift_and_dual_witness_xi_functional/scripts/paper_code_wrap.lua`

```text
-- Preserve inline identifiers and hashes while allowing TeX to break long lines.
function Code(el)
  if FORMAT:match('latex') and not el.text:find('[{}\\]') then
    return pandoc.RawInline('latex', '\\nolinkurl{' .. el.text .. '}')
  end
end

```

## `atlas/archive/070_pea/110_conditional_density_lift_and_dual_witness_xi_functional/_support/publication_review.md`

- original: `atlas/archive/070_pea/110_conditional_density_lift_and_dual_witness_xi_functional/_support/publication_review.md`
- sha256: `dfd64570de860f59495a8bb84b8c4cb18cd1bc00cd4cddfe5931070c77bd017a`
- words: 477
- also_byte_identical:
  - `atlas/archive/090_finite_obstruction_calculus/080_conditional_density_lift_and_dual_witness_xi_functional/_support/publication_review.md`

```markdown
# Publication preparation review

Reviewed 2026-10-16 against source baseline `a93efbd5f432bc91f88e27d85c1ad99436147b52`.

The public candidate is **Conditional density lifts and a primal–dual alignment statistic**, version 2.0.4.
Its PDF is `density_lift.pdf`; its standalone archive is
`density_lift.zip`. No Zenodo upload or newly assigned version DOI is claimed.

## Mathematical and editorial changes

Proved the compact coordinate selector and the primal-dual trace-distance bound. Distinguished those prose proofs from discrete Lean statements. Corrected unbound or approximate zero certificates, strict integer validation and overflowed mass handling.

The public manuscript uses standard mathematical terminology and verified external
book references. Prior manuscripts, metadata and archives remain byte-for-byte
under `history/` and are excluded from the new ZIP. All deleted tracked publication
files were matched by SHA-256 against that historical copy.

## Executed validation

- Cold ZIP extraction: `python -I verify_deposit.py --lean --archive <original-archive>` passed.
- Each local `code/tests/test_*.py` was run separately with `--runxfail`, explicit writable `--basetemp`, and no cache plugin: **33 passed**, no skips.
- Pinned `leanprover/lean4:v4.33.1`: Lake build and a complete census of **43 explicit named declarations** replayed. Only the declared standard kernel axioms were allowed. Real-valued prose theorems are not represented as mechanized when the package only proves discrete cases.
- Isolated wheel installation with declared build dependencies and import from outside the repository passed.
- Markdown lint passed for all 28 active Markdown files across the four papers. Ruff correctness rules `E9,F63,F7,F82` passed for all 48 active Python files.
- PDF: **3 pages**, zero missing glyphs, zero overfull boxes above 10 pt. Every page was visually inspected. Source, TeX, PDF and renderer hashes agree.
- Complete ZIP bytes, Unix member attributes, membership, order, timestamps, both manifests and external sidecar agree with a deterministic reconstruction. Stale source, omitted census requests, extra files and resealed ZIP suffixes have rejecting regression tests.

Exact replay output, archive digest, render binding and the broader checklist
result are in [verification_results.json](verification_results.json).

## DOI lineage

DataCite verified the previous record `10.5281/zenodo.20192297`
and concept `10.5281/zenodo.20192296` on 2026-10-16. Metadata records both prior-version
and concept relationships. The new version DOI remains unassigned.

## Publication checklist limits

The repository's 52-item checklist on a clean extracted payload returned
**BLOCKED: 18 PASS, 3 FAIL, 25 NOT_VERIFIED, 6 NOT_APPLICABLE**.
The failures A03/D01/D03 require an internal mechanism inventory or retired claim
ledger and explicit test locators in public prose. The inventory rule requires
`AuthorityEffect: None`, which conflicts with the user's public-language boundary.
The public manuscript was not filled with that vocabulary to obtain a passing label.
The unverified entries include mathematical/referee assessment, runtime coverage,
render regeneration, visual review, execution evidence and author authorization;
this report records the executions actually performed without promoting imported
reports into independent verification. The package verifier is a separate bounded
integrity check and does pass.

The invoked [publication skill](../../../../../../.agents/skills/governance-research-paper-edit-publish/SKILL.md)
says publication “stops for the human author.” This is a prepared candidate for
author review, not a claim that all 52 obligations or external publication are complete.

```

## `atlas/archive/070_pea/110_conditional_density_lift_and_dual_witness_xi_functional/_support/verification_results.json`

- original: `atlas/archive/070_pea/110_conditional_density_lift_and_dual_witness_xi_functional/_support/verification_results.json`
- sha256: `af8019cf6f8335befb5e18187922c5c5af366f33eaf745657a28a447ce054ea3`
- words: 2667

```json
{
  "review_date": "2026-10-16",
  "source_baseline_commit": "a93efbd5f432bc91f88e27d85c1ad99436147b52",
  "publication_status": "PREPARED_REVISION_NOT_UPLOADED",
  "external_deposit_performed": false,
  "cold_archive_replay": {
    "paper": "009_conditional_density_lift_and_dual_witness_xi_functional",
    "verification_exit": 0,
    "tests_exit": 0,
    "verification_output": "OK: complete archive, sidecar and member bytes verified.\nOK: Manifest and two-way sweep checks passed.\nOK: Lean proofs and axiom census verified.\n\nVerification PASSED.\n",
    "test_output": ".............                                                            [100%]\n13 passed in 0.15s\n\n........                                                                 [100%]\n8 passed in 1.07s\n\n.......                                                                  [100%]\n7 passed in 0.16s\n\n.....                                                                    [100%]\n5 passed in 9.57s\n",
    "archive_sha256": "4d3d7c2e5dfc0814afae0d4fb5e255e1e9adf8284f53e4ab8451750b65b144c3"
  },
  "isolated_distribution_install": {
    "paper": "009_conditional_density_lift_and_dual_witness_xi_functional",
    "install_exit": 0,
    "install_output": "Using CPython 3.13.11 interpreter at: C:\\Users\\a343o\\source\\repos\\the_symbol_game\\.venv\\Scripts\\python.exe\nResolved 1 package in 10ms\n   Building paper-009-density-lift @ file:///C:/Users/a343o/.codex/worktrees/222a/the_symbol_game/omega_engine_atlas/coda_atlas/F004_papers/001_finite_obstruction_calculus/009_conditional_density_lift_and_dual_witness_xi_functional\nWARN Skipping file for setuptools: setuptools-0.6b1-py2.3.egg\nWARN Skipping file for setuptools: setuptools-0.6b1-py2.4.egg\nWARN Skipping file for setuptools: setuptools-0.6b2-py2.3.egg\nWARN Skipping file for setuptools: setuptools-0.6b2-py2.4.egg\nWARN Skipping file for setuptools: setuptools-0.6b3-py2.3.egg\nWARN Skipping file for setuptools: setuptools-0.6b3-py2.4.egg\nWARN Skipping file for setuptools: setuptools-0.6b4-py2.3.egg\nWARN Skipping file for setuptools: setuptools-0.6b4-py2.4.egg\nWARN Skipping file for setuptools: setuptools-0.6c1-py2.3.egg\nWARN Skipping file for setuptools: setuptools-0.6c1-py2.4.egg\nWARN Skipping file for setuptools: setuptools-0.6c10-1.src.rpm\nWARN Skipping file for setuptools: setuptools-0.6c10-py2.3.egg\nWARN Skipping file for setuptools: setuptools-0.6c10-py2.4.egg\nWARN Skipping file for setuptools: setuptools-0.6c10-py2.5.egg\nWARN Skipping file for setuptools: setuptools-0.6c10-py2.6.egg\nWARN Skipping file for setuptools: setuptools-0.6c10.win32-py2.3.exe\nWARN Skipping file for setuptools: setuptools-0.6c10.win32-py2.4.exe\nWARN Skipping file for setuptools: setuptools-0.6c10.win32-py2.5.exe\nWARN Skipping file for setuptools: setuptools-0.6c10.win32-py2.6.exe\nWARN Skipping file for setuptools: setuptools-0.6c11-1.src.rpm\nWARN Skipping file for setuptools: setuptools-0.6c11-py2.3.egg\nWARN Skipping file for setuptools: setuptools-0.6c11-py2.4.egg\nWARN Skipping file for setuptools: setuptools-0.6c11-py2.5.egg\nWARN Skipping file for setuptools: setuptools-0.6c11-py2.6.egg\nWARN Skipping file for setuptools: setuptools-0.6c11-py2.7.egg\nWARN Skipping file for setuptools: setuptools-0.6c11.win32-py2.3.exe\nWARN Skipping file for setuptools: setuptools-0.6c11.win32-py2.4.exe\nWARN Skipping file for setuptools: setuptools-0.6c11.win32-py2.5.exe\nWARN Skipping file for setuptools: setuptools-0.6c11.win32-py2.6.exe\nWARN Skipping file for setuptools: setuptools-0.6c11.win32-py2.7.exe\nWARN Skipping file for setuptools: setuptools-0.6c2-py2.3.egg\nWARN Skipping file for setuptools: setuptools-0.6c2-py2.4.egg\nWARN Skipping file for setuptools: setuptools-0.6c3-py2.3.egg\nWARN Skipping file for setuptools: setuptools-0.6c3-py2.4.egg\nWARN Skipping file for setuptools: setuptools-0.6c3-py2.5.egg\nWARN Skipping file for setuptools: setuptools-0.6c4-1.src.rpm\nWARN Skipping file for setuptools: setuptools-0.6c4-py2.3.egg\nWARN Skipping file for setuptools: setuptools-0.6c4-py2.4.egg\nWARN Skipping file for setuptools: setuptools-0.6c4-py2.5.egg\nWARN Skipping file for setuptools: setuptools-0.6c4.win32-py2.3.exe\nWARN Skipping file for setuptools: setuptools-0.6c4.win32-py2.4.exe\nWARN Skipping file for setuptools: setuptools-0.6c4.win32-py2.5.exe\nWARN Skipping file for setuptools: setuptools-0.6c5-1.src.rpm\nWARN Skipping file for setuptools: setuptools-0.6c5-py2.3.egg\nWARN Skipping file for setuptools: setuptools-0.6c5-py2.4.egg\nWARN Skipping file for setuptools: setuptools-0.6c5-py2.5.egg\nWARN Skipping file for setuptools: setuptools-0.6c5.win32-py2.3.exe\nWARN Skipping file for setuptools: setuptools-0.6c5.win32-py2.4.exe\nWARN Skipping file for setuptools: setuptools-0.6c5.win32-py2.5.exe\nWARN Skipping file for setuptools: setuptools-0.6c6-1.src.rpm\nWARN Skipping file for setuptools: setuptools-0.6c6-py2.3.egg\nWARN Skipping file for setuptools: setuptools-0.6c6-py2.4.egg\nWARN Skipping file for setuptools: setuptools-0.6c6-py2.5.egg\nWARN Skipping file for setuptools: setuptools-0.6c6.win32-py2.3.exe\nWARN Skipping file for setuptools: setuptools-0.6c6.win32-py2.4.exe\nWARN Skipping file for setuptools: setuptools-0.6c6.win32-py2.5.exe\nWARN Skipping file for setuptools: setuptools-0.6c7-1.src.rpm\nWARN Skipping file for setuptools: setuptools-0.6c7-py2.3.egg\nWARN Skipping file for setuptools: setuptools-0.6c7-py2.4.egg\nWARN Skipping file for setuptools: setuptools-0.6c7-py2.5.egg\nWARN Skipping file for setuptools: setuptools-0.6c7.win32-py2.3.exe\nWARN Skipping file for setuptools: setuptools-0.6c7.win32-py2.4.exe\nWARN Skipping file for setuptools: setuptools-0.6c7.win32-py2.5.exe\nWARN Skipping file for setuptools: setuptools-0.6c8-1.src.rpm\nWARN Skipping file for setuptools: setuptools-0.6c8-py2.3.egg\nWARN Skipping file for setuptools: setuptools-0.6c8-py2.4.egg\nWARN Skipping file for setuptools: setuptools-0.6c8-py2.5.egg\nWARN Skipping file for setuptools: setuptools-0.6c8.win32-py2.3.exe\nWARN Skipping file for setuptools: setuptools-0.6c8.win32-py2.4.exe\nWARN Skipping file for setuptools: setuptools-0.6c8.win32-py2.5.exe\nWARN Skipping file for setuptools: setuptools-0.6c9-1.src.rpm\nWARN Skipping file for setuptools: setuptools-0.6c9-py2.3.egg\nWARN Skipping file for setuptools: setuptools-0.6c9-py2.4.egg\nWARN Skipping file for setuptools: setuptools-0.6c9-py2.5.egg\nWARN Skipping file for setuptools: setuptools-0.6c9-py2.6.egg\nWARN Skipping file for setuptools: setuptools-0.6c9.win32-py2.3.exe\nWARN Skipping file for setuptools: setuptools-0.6c9.win32-py2.4.exe\nWARN Skipping file for setuptools: setuptools-0.6c9.win32-py2.5.exe\nWARN Skipping file for setuptools: setuptools-18.3.1-py3.4.egg\n      Built paper-009-density-lift @ file:///C:/Users/a343o/.codex/worktrees/222a/the_symbol_game/omega_engine_atlas/coda_atlas/F004_papers/001_finite_obstruction_calculus/009_conditional_density_lift_and_dual_witness_xi_functional\nPrepared 1 package in 2.11s\nInstalled 1 package in 6ms\n + paper-009-density-lift==2.0.4 (from file:///C:/Users/a343o/.codex/worktrees/222a/the_symbol_game/omega_engine_atlas/coda_atlas/F004_papers/001_finite_obstruction_calculus/009_conditional_density_lift_and_dual_witness_xi_functional)\n",
    "import_exit": 0,
    "import_output": "C:\\Users\\a343o\\.codex\\visualizations\\2026\\10\\16\\01a145cd-4246-7653-965f-396e1a731f67\\installed-009\\mod_conditional_density_lift_core.py\n"
  },
  "python_version": "3.13.11",
  "python_tests_passed": 33,
  "lean_toolchain": "leanprover/lean4:v4.33.1",
  "lean_declarations_audited": 43,
  "render": {
    "source": "density_lift.md",
    "tex": "density_lift.tex",
    "pdf": "density_lift.pdf",
    "sha256": {
      "density_lift.md": "a7752a7065ac3d9153117b95d2498ebabdbfc5254a8e19f7045862b89cc59ea8",
      "density_lift.tex": "8514bf897193547eae70ca96bd9a12607d814cc0742150c63bdc59c303963d1c",
      "density_lift.pdf": "151bbd6befa81a152384be3a796675ad8f5c8c4e8ed39d6b1062eab1bb20fedd",
      "scripts/build_pdf.py": "07789f9bbce7b3cbff123470b957318d638bdd8e58a7c7aa14c774502c771274",
      "scripts/paper_code_wrap.lua": "49aa40211133c471072887d6b4d86b20456af19c69af1e9c41e336041fd8d051"
    },
    "pages": 3,
    "missing_glyphs": 0,
    "overfull_hbox_gt_10pt": 0,
    "pandoc": "pandoc 3.7.0.2",
    "xelatex": "MiKTeX-XeTeX 4.16 (MiKTeX 25.12)",
    "passes": 3,
    "formal_replay": "NOT_PERFORMED"
  },
  "visual_review": {
    "all_pages_inspected": true,
    "pages": 3,
    "finding": "No clipped mathematics, missing text or stranded references observed."
  },
  "lint": {
    "markdown_files_across_four_packages": 28,
    "markdown_exit": 0,
    "python_files_across_four_packages": 48,
    "ruff_rule_selection": "E9,F63,F7,F82",
    "ruff_exit": 0
  },
  "broader_republication_checklist": {
    "catalog_version": "omega.paper-republication-checklist.v1",
    "catalog_origin": "new enumeration derived from canonical A-I obligations",
    "snapshot_sha256": "89585b7d9d4cc204e153ffc81c9d68edfd31fefd05ea73c1db6b87ee800a6508",
    "files": [
      {
        "path": "LICENSE",
        "bytes": 18656,
        "sha256": "9e5f1b3c610b9c2da5c313bf81d577a7d1acec686bdb0384edefa6df0f90cd94"
      },
      {
        "path": "LICENSE-CODE",
        "bytes": 1074,
        "sha256": "871dc897b5eaccc672a5200768dc0a8e9e088d25a93eac9d2415a0ac953c0bea"
      },
      {
        "path": "LICENSE-TOOLS",
        "bytes": 11357,
        "sha256": "c71d239df91726fc519c6eb72d318ec65820627232b2f796219e87dcf35d0ab4"
      },
      {
        "path": "MANIFEST.sha256",
        "bytes": 3295,
        "sha256": "b295784eb4e50c978b1902907b1c115f91be1cecc101f045efa7b1e526795bfe"
      },
      {
        "path": "README.md",
        "bytes": 1965,
        "sha256": "75648fcf62e65c776e1fb44aaf5111ac62076da72bffab7d53e454fac3ab4271"
      },
      {
        "path": "SHA256SUMS",
        "bytes": 3377,
        "sha256": "ea88d6d6ebfa9b940f2f7542d75524c157a35958b88b79c84ee0d4b43494c8ff"
      },
      {
        "path": "code/deposit_paths.py",
        "bytes": 4124,
        "sha256": "c109aca88bc747b8578442a644adbdb6378a2bf8f42a95c14840535494898892"
      },
      {
        "path": "code/mod_conditional_density_lift_core.py",
        "bytes": 19706,
        "sha256": "fb5a4e8f80f2d7d1c3eeb3ca3fa90bda36f4897d6dd18918c2e326c2d1cb8fc0"
      },
      {
        "path": "code/tests/__init__.py",
        "bytes": 0,
        "sha256": "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"
      },
      {
        "path": "code/tests/test_conditional_density_lift.py",
        "bytes": 16413,
        "sha256": "3b2b32c3f53d9cfb3cffc65872ea056b5e3dde639fe5f420f856699d5dc8d66c"
      },
      {
        "path": "code/tests/test_lp_solver_integration.py",
        "bytes": 20111,
        "sha256": "93ff652622cc99cf697c3f3e19a0aa7ea490f230598e59226dee42128a66ae74"
      },
      {
        "path": "code/tests/test_publication_boundaries.py",
        "bytes": 1197,
        "sha256": "e4c2c69848e5628beadf674789d04d0060c0dbc3b200c8da9d6e225de8381034"
      },
      {
        "path": "code/tests/test_release_envelope.py",
        "bytes": 3510,
        "sha256": "f5269d15270e9ddd44d9bd774d144e8dee62988b0e9308327c2e93facc410c05"
      },
      {
        "path": "density_lift.md",
        "bytes": 9573,
        "sha256": "a7752a7065ac3d9153117b95d2498ebabdbfc5254a8e19f7045862b89cc59ea8"
      },
      {
        "path": "density_lift.pdf",
        "bytes": 102652,
        "sha256": "151bbd6befa81a152384be3a796675ad8f5c8c4e8ed39d6b1062eab1bb20fedd"
      },
      {
        "path": "density_lift.tex",
        "bytes": 12112,
        "sha256": "8514bf897193547eae70ca96bd9a12607d814cc0742150c63bdc59c303963d1c"
      },
      {
        "path": "density_lift_change_log.md",
        "bytes": 574,
        "sha256": "a4ddb6d4ae853d3149358cf38a4f5566620777e985dc2d8dbc5cdb07b6bb63cf"
      },
      {
        "path": "docs/descriptions.md",
        "bytes": 2972,
        "sha256": "cfa098d457614aeb6ebfc87bf64d5686926bc1a7b191de78ab950a5e31058b2e"
      },
      {
        "path": "docs/keywords.md",
        "bytes": 116,
        "sha256": "7b00ced010061a83bdab0b724ea669b5f59ab5861db378814c46089a7f5cccfd"
      },
      {
        "path": "docs/quick_start.md",
        "bytes": 1273,
        "sha256": "75033d75bb10e3bd11ef0a4f4022394e35486896906a9ca6f5f1e490961fdcf9"
      },
      {
        "path": "docs/references.md",
        "bytes": 359,
        "sha256": "3aa820a753c6801c519f798fa0e48c75f6b8613a842990666565163cd9f3ac8b"
      },
      {
        "path": "lean4/Census.lean",
        "bytes": 1182,
        "sha256": "0316b2c9fca467171c80922bea2d560292663f089f10d67cea365b110d332e25"
      },
      {
        "path": "lean4/Xi.lean",
        "bytes": 13661,
        "sha256": "857916859b96f8198f723ea349ff576a33c14a38abfcfafed050830138a58322"
      },
      {
        "path": "lean4/axiom_binding.json",
        "bytes": 1640,
        "sha256": "7cc042638f49d1b55d6ca5f90fcc0905785b671e0bf73f1d35fa2ea61e9bb0ec"
      },
      {
        "path": "lean4/axiom_report.txt",
        "bytes": 2515,
        "sha256": "4078c04040ccb3c6ec07710c0263269ce7bf2522fe250faf204cf635a1db74f7"
      },
      {
        "path": "lean4/lake-manifest.json",
        "bytes": 156,
        "sha256": "a9d5ba2e4151f59ad0a4938c339f5adf7136048d1dd2dde21fbc2a651bbf5754"
      },
      {
        "path": "lean4/lakefile.lean",
        "bytes": 197,
        "sha256": "c38eb2fed6c11fff3a3a20c3cb75b8afa57f562f9a6d9a9f2f30750c39e5731d"
      },
      {
        "path": "lean4/lean-toolchain",
        "bytes": 25,
        "sha256": "3aac669c7a910ec2389f4e4f921b605adf6ebf2d1e0c9b9cd0be4d33f3f5db71"
      },
      {
        "path": "pyproject.toml",
        "bytes": 628,
        "sha256": "1860c86faddc189d0025be87576c6102692b3801f2fd4f578934233a1576c219"
      },
      {
        "path": "release_identity.json",
        "bytes": 927,
        "sha256": "f6df6ba6163d77e1b30953f328c14828e9994e8a4acee0a5f1e9c9a40e7f546c"
      },
      {
        "path": "render_binding.json",
        "bytes": 781,
        "sha256": "f38c164dd84fb027c4ade4b220449970fe00c51c3fb05698989ab883324af443"
      },
      {
        "path": "scripts/build_pdf.py",
        "bytes": 3359,
        "sha256": "07789f9bbce7b3cbff123470b957318d638bdd8e58a7c7aa14c774502c771274"
      },
      {
        "path": "scripts/paper_code_wrap.lua",
        "bytes": 244,
        "sha256": "49aa40211133c471072887d6b4d86b20456af19c69af1e9c41e336041fd8d051"
      },
      {
        "path": "scripts/regen_sha256sums.py",
        "bytes": 3167,
        "sha256": "3dc2086cb1f07224d9e1d9d986179f06a35939333fdcb304753511e29cbdbd0b"
      },
      {
        "path": "tools/rebuild_release.py",
        "bytes": 14766,
        "sha256": "a74a1471a16e6b13d6310a88bd9fd19dead153e3f7d458b483f75cac7a5e79cd"
      },
      {
        "path": "tools/replay_lean_axiom_census.py",
        "bytes": 4534,
        "sha256": "d28818649897af1e24e5e12325941e40a7373b772224b2eb492e3ab91e5bba7f"
      },
      {
        "path": "tools/validate_release.py",
        "bytes": 3796,
        "sha256": "a8d0c1f9be1a04f95e4efdb373ad3daa17d34c1547de1a942d5dc4edb6a01425"
      },
      {
        "path": "verify_deposit.py",
        "bytes": 8495,
        "sha256": "a828cde689edb027b274c7df62cdef9d1d036863b486e22789482b0935cb4355"
      },
      {
        "path": "zenodo_metadata.json",
        "bytes": 2651,
        "sha256": "d6b75f9e817161f77f130cf5ecc5d2be1a7c20b73e92359c70c8410185ec5ebb"
      }
    ],
    "checks": [
      {
        "id": "A01",
        "channel": "A",
        "method": "static",
        "requirement": "Regular files and safe relative paths",
        "source": ".agents/skills/omega-paper-review-swarm/references/canonical_zenodo_republication_gate_prompt.md#required-evidence-channels",
        "status": "PASS",
        "detail": "Snapshot contains only regular files with canonical relative names; cache directories were pruned before descent."
      },
      {
        "id": "A02",
        "channel": "A",
        "method": "static",
        "requirement": "Paths fit the declared Windows depth limit",
        "source": ".agents/skills/omega-paper-review-swarm/references/canonical_zenodo_republication_gate_prompt.md#required-evidence-channels",
        "status": "PASS",
        "detail": "All audited absolute paths must fit 250 characters."
      },
      {
        "id": "A03",
        "channel": "A",
        "method": "static",
        "requirement": "Canonical manuscript and release companions exist",
        "source": ".agents/skills/omega-paper-review-swarm/references/canonical_zenodo_republication_gate_prompt.md#required-evidence-channels",
        "status": "FAIL",
        "detail": "Missing/empty required files: []; scoped inventory: False; legacy claim ledgers: 0; change log required."
      },
      {
        "id": "A04",
        "channel": "A",
        "method": "static",
        "requirement": "Two-way manifest file sets agree",
        "source": ".agents/skills/omega-paper-review-swarm/references/canonical_zenodo_republication_gate_prompt.md#required-evidence-channels",
        "status": "PASS",
        "detail": "Compared both complete file sets with the actual snapshot."
      },
      {
        "id": "A05",
        "channel": "A",
        "method": "static",
        "requirement": "Every manifest digest matches current bytes",
        "source": ".agents/skills/omega-paper-review-swarm/references/canonical_zenodo_republication_gate_prompt.md#required-evidence-channels",
        "status": "PASS",
        "detail": "Checksum mismatches or missing files: []"
      },
      {
        "id": "A06",
        "channel": "A",
        "method": "static",
        "requirement": "Checksum manifests exclude themselves and outer archives",
        "source": ".agents/skills/omega-paper-review-swarm/references/canonical_zenodo_republication_gate_prompt.md#required-evidence-channels",
        "status": "PASS",
        "detail": "No self-reference or release ZIP is checksum payload."
      },
      {
        "id": "A07",
        "channel": "A",
        "method": "static",
        "requirement": "ZIP members are unique regular files matching the payload",
        "source": ".agents/skills/omega-paper-review-swarm/references/canonical_zenodo_republication_gate_prompt.md#required-evidence-channels",
        "status": "NOT_APPLICABLE",
        "detail": "No outer ZIP is present; an extracted package can still verify its payload."
      },
      {
        "id": "A08",
        "channel": "A",
        "method": "static",
        "requirement": "Declared release version and date agree across available metadata",
        "source": ".agents/skills/omega-paper-review-swarm/references/canonical_zenodo_republication_gate_prompt.md#required-evidence-channels",
        "status": "PASS",
        "detail": "Compared metadata version/date with manuscript, README and available citation/project versions."
      },
      {
        "id": "B01",
        "channel": "B",
        "method": "review",
        "requirement": "Definitions, domains and hypotheses are mathematically adequate",
        "source": ".agents/skills/omega-paper-review-swarm/references/canonical_zenodo_republication_gate_prompt.md#required-evidence-channels",
        "status": "NOT_VERIFIED",
        "detail": "Requires independent review evidence; file presence or a claimed PASS is insufficient."
      },
      {
        "id": "B02",
        "channel": "B",
        "method": "review",
        "requirement": "Proof steps establish the stated conclusions",
        "source": ".agents/skills/omega-paper-review-swarm/references/canonical_zenodo_republication_gate_prompt.md#required-evidence-channels",
        "status": "NOT_VERIFIED",
        "detail": "Requires independent review evidence; file presence or a claimed PASS is insufficient."
      },
      {
        "id": "B03",
        "channel": "B",
        "method": "review",
        "requirement": "Degenerate and adversarial mathematical cases were examined",
        "source": ".agents/skills/omega-paper-review-swarm/references/canonical_zenodo_republication_gate_prompt.md#required-evidence-channels",
        "status": "NOT_VERIFIED",
        "detail": "Requires independent review evidence; file presence or a claimed PASS is insufficient."
      },
      {
        "id": "B04",
        "channel": "B",
        "method": "review",
        "requirement": "Evidence ceilings match all substantive claims",
        "source": ".agents/skills/omega-paper-review-swarm/references/canonical_zenodo_republication_gate_prompt.md#required-evidence-channels",
        "status": "NOT_VERIFIED",
        "detail": "Requires independent review evidence; file presence or a claimed PASS is insufficient."
      },
      {
        "id": "B05",
        "channel": "B",
        "method": "review",
        "requirement": "Citations resolve to the claimed external works and support their use",
        "source": ".agents/skills/omega-paper-review-swarm/references/canonical_zenodo_republication_gate_prompt.md#required-evidence-channels",
        "status": "NOT_VERIFIED",
        "detail": "Requires independent review evidence; file presence or a claimed PASS is insufficient."
      },
      {
        "id": "B06",
        "channel": "B",
        "method": "review",
        "requirement": "Limitations and open obligations remain explicit",
        "source": ".agents/skills/omega-paper-review-swarm/references/canonical_zenodo_republication_gate_prompt.md#required-evidence-channels",
        "status": "NOT_VERIFIED",
        "detail": "Requires independent review evidence; file presence or a claimed PASS is insufficient."
      },
      {
        "id": "C01",
        "channel": "C",
        "method": "static",
        "requirement": "Deposited PDF parses and contains pages",
        "source": ".agents/skills/omega-paper-review-swarm/references/canonical_zenodo_republication_gate_prompt.md#required-evidence-channels",
        "status": "NOT_VERIFIED",
        "detail": "PyMuPDF is unavailable; PDF parsing/text comparison was not run."
      },
      {
        "id": "C02",
        "channel": "C",
        "method": "static",
        "requirement": "PDF text includes the declared title, version and date",
        "source": ".agents/skills/omega-paper-review-swarm/references/canonical_zenodo_republication_gate_prompt.md#required-evidence-channels",
        "status": "NOT_VERIFIED",
        "detail": "PyMuPDF is unavailable; PDF parsing/text comparison was not run."
      },
      {
        "id": "C03",
        "channel": "C",
        "method": "static",
        "requirement": "TeX source exists and avoids a generated maketitle block",
        "source": ".agents/skills/omega-paper-review-swarm/references/canonical_zenodo_republication_gate_prompt.md#required-evidence-channels",
        "status": "PASS",
        "detail": "TeX presence, title-command, missing-glyph log, and Markdown MD004/MD034 checks passed."
      },
      {
        "id": "C04",
        "channel": "C",
        "method": "execution",
        "requirement": "Current source regenerates the deposited publication content",
        "source": ".agents/skills/omega-paper-review-swarm/references/canonical_zenodo_republication_gate_prompt.md#required-evidence-channels",
        "status": "NOT_VERIFIED",
        "detail": "Requires independent execution evidence; file presence or a claimed PASS is insufficient."
      },
      {
        "id": "C05",
        "channel": "C",
        "method": "review",
        "requirement": "Every PDF page was visually inspected",
        "source": ".agents/skills/omega-paper-review-swarm/references/canonical_zenodo_republication_gate_prompt.md#required-evidence-channels",
        "status": "NOT_VERIFIED",
        "detail": "Requires independent review evidence; file presence or a claimed PASS is insufficient."
      },
      {
        "id": "D01",
        "channel": "D",
        "method": "static",
        "requirement": "Claim ledger has nonempty unique identifiers",
        "source": ".agents/skills/omega-paper-review-swarm/references/canonical_zenodo_republication_gate_prompt.md#required-evidence-channels",
        "status": "FAIL",
        "detail": "0 ledger identifiers; checked nonempty uniqueness."
      },
      {
        "id": "D02",
        "channel": "D",
        "method": "review",
        "requirement": "Material claims and evidence map in both directions",
        "source": ".agents/skills/omega-paper-review-swarm/references/canonical_zenodo_republication_gate_prompt.md#required-evidence-channels",
        "status": "NOT_VERIFIED",
        "detail": "Requires independent review evidence; file presence or a claimed PASS is insufficient."
      },
      {
        "id": "D03",
        "channel": "D",
        "method": "static",
        "requirement": "Explicit pytest references resolve to local functions",
        "source": ".agents/skills/omega-paper-review-swarm/references/canonical_zenodo_republication_gate_prompt.md#required-evidence-channels",
        "status": "FAIL",
        "detail": "Unresolved pytest references: []; inspected 0 references."
      },
      {
        "id": "D04",
        "channel": "D",
        "method": "review",
        "requirement": "Formal statements match prose and ledger scope",
        "source": ".agents/skills/omega-paper-review-swarm/references/canonical_zenodo_republication_gate_prompt.md#required-evidence-channels",
        "status": "NOT_VERIFIED",
        "detail": "Requires independent review evidence; file presence or a claimed PASS is insufficient."
      },
      {
        "id": "D05",
        "channel": "D",
        "method": "execution",
        "requirement": "Advertised numerical metrics match actual collection and results",
        "source": ".agents/skills/omega-paper-review-swarm/references/canonical_zenodo_republication_gate_prompt.md#required-evidence-channels",
        "status": "NOT_VERIFIED",
        "detail": "Requires independent execution evidence; file presence or a claimed PASS is insufficient."
      },
      {
        "id": "E01",
        "channel": "E",
        "method": "static",
        "requirement": "Python tests use the package code/tests location",
        "source": ".agents/skills/omega-paper-review-swarm/references/canonical_zenodo_republication_gate_prompt.md#required-evidence-channels",
        "status": "PASS",
        "detail": "4 named test files under code/tests; no execution inferred."
      },
      {
        "id": "E02",
        "channel": "E",
        "method": "execution",
        "requirement": "Named tests pass within bounded subprocess runs",
        "source": ".agents/skills/omega-paper-review-swarm/references/canonical_zenodo_republication_gate_prompt.md#required-evidence-channels",
        "status": "NOT_VERIFIED",
        "detail": "Requires independent execution evidence; file presence or a claimed PASS is insufficient."
      },
      {
        "id": "E03",
        "channel": "E",
        "method": "execution",
        "requirement": "Runtime line and branch coverage meet the declared threshold",
        "source": ".agents/skills/omega-paper-review-swarm/references/canonical_zenodo_republication_gate_prompt.md#required-evidence-channels",
        "status": "NOT_VERIFIED",
        "detail": "Requires independent execution evidence; file presence or a claimed PASS is insufficient."
      },
      {
        "id": "E04",
        "channel": "E",
        "method": "execution",
        "requirement": "Exact arithmetic and malformed inputs pass adversarial checks",
        "source": ".agents/skills/omega-paper-review-swarm/references/canonical_zenodo_republication_gate_prompt.md#required-evidence-channels",
        "status": "NOT_VERIFIED",
        "detail": "Requires independent execution evidence; file presence or a claimed PASS is insufficient."
      },
      {
        "id": "E05",
        "channel": "E",
        "method": "execution",
        "requirement": "Certificate and verifier tamper attacks fail for intended reasons",
        "source": ".agents/skills/omega-paper-review-swarm/references/canonical_zenodo_republication_gate_prompt.md#required-evidence-channels",
        "status": "NOT_VERIFIED",
        "detail": "Requires independent execution evidence; file presence or a claimed PASS is insufficient."
      },
      {
        "id": "E06",
        "channel": "E",
        "method": "execution",
        "requirement": "Declared lint and type gates pass",
        "source": ".agents/skills/omega-paper-review-swarm/references/canonical_zenodo_republication_gate_prompt.md#required-evidence-channels",
        "status": "NOT_VERIFIED",
        "detail": "Requires independent execution evidence; file presence or a claimed PASS is insufficient."
      },
      {
        "id": "E07",
        "channel": "E",
        "method": "static",
        "requirement": "Pytest sources do not directly import notebook execution clients",
        "source": ".agents/skills/omega-paper-review-swarm/references/canonical_zenodo_republication_gate_prompt.md#required-evidence-channels",
        "status": "PASS",
        "detail": "Direct notebook-client imports in test sources: []; dynamic imports require review."
      },
      {
        "id": "E08",
        "channel": "E",
        "method": "execution",
        "requirement": "Documented installation and imports work in isolation",
        "source": ".agents/skills/omega-paper-review-swarm/references/canonical_zenodo_republication_gate_prompt.md#required-evidence-channels",
        "status": "NOT_VERIFIED",
        "detail": "Requires independent execution evidence; file presence or a claimed PASS is insufficient."
      },
      {
        "id": "F01",
        "channel": "F",
        "method": "static",
        "requirement": "Notebook JSON has supported cell structure",
        "source": ".agents/skills/omega-paper-review-swarm/references/canonical_zenodo_republication_gate_prompt.md#required-evidence-channels",
        "status": "NOT_APPLICABLE",
        "detail": "No corresponding artifacts or explicit claims were found; this is a scoped applicability decision."
      },
      {
        "id": "F02",
        "channel": "F",
        "method": "static",
        "requirement": "Stored code cells have execution counts and no error outputs",
        "source": ".agents/skills/omega-paper-review-swarm/references/canonical_zenodo_republication_gate_prompt.md#required-evidence-channels",
        "status": "NOT_APPLICABLE",
        "detail": "No corresponding artifacts or explicit claims were found; this is a scoped applicability decision."
      },
      {
        "id": "F03",
        "channel": "F",
        "method": "execution",
        "requirement": "Fresh replay matches deposited notebook outputs",
        "source": ".agents/skills/omega-paper-review-swarm/references/canonical_zenodo_republication_gate_prompt.md#required-evidence-channels",
        "status": "NOT_APPLICABLE",
        "detail": "No corresponding artifacts or explicit claims were found; this is a scoped applicability decision."
      },
      {
        "id": "F04",
        "channel": "F",
        "method": "static",
        "requirement": "Notebook code has no machine-specific absolute user paths",
        "source": ".agents/skills/omega-paper-review-swarm/references/canonical_zenodo_republication_gate_prompt.md#required-evidence-channels",
        "status": "NOT_APPLICABLE",
        "detail": "No corresponding artifacts or explicit claims were found; this is a scoped applicability decision."
      },
      {
        "id": "F05",
        "channel": "F",
        "method": "execution",
        "requirement": "Notebooks execute independently with the declared interpreter",
        "source": ".agents/skills/omega-paper-review-swarm/references/canonical_zenodo_republication_gate_prompt.md#required-evidence-channels",
        "status": "NOT_APPLICABLE",
        "detail": "No corresponding artifacts or explicit claims were found; this is a scoped applicability decision."
      },
      {
        "id": "G01",
        "channel": "G",
        "method": "static",
        "requirement": "Claimed Lean project has one local top-level Lake configuration",
        "source": ".agents/skills/omega-paper-review-swarm/references/canonical_zenodo_republication_gate_prompt.md#required-evidence-channels",
        "status": "PASS",
        "detail": "Local Lake configurations: ['lean4/lakefile.lean']"
      },
      {
        "id": "G02",
        "channel": "G",
        "method": "static",
        "requirement": "Lean toolchain is pinned to a version or commit",
        "source": ".agents/skills/omega-paper-review-swarm/references/canonical_zenodo_republication_gate_prompt.md#required-evidence-channels",
        "status": "PASS",
        "detail": "Pinned toolchain: 'leanprover/lean4:v4.33.1'"
      },
      {
        "id": "G03",
        "channel": "G",
        "method": "static",
        "requirement": "Lean source scan finds no unresolved proof escape hatches",
        "source": ".agents/skills/omega-paper-review-swarm/references/canonical_zenodo_republication_gate_prompt.md#required-evidence-channels",
        "status": "PASS",
        "detail": "Potential proof escape hatches: []; lexical scan is not a kernel check."
      },
      {
        "id": "G04",
        "channel": "G",
        "method": "execution",
        "requirement": "The pinned Lean project actually builds",
        "source": ".agents/skills/omega-paper-review-swarm/references/canonical_zenodo_republication_gate_prompt.md#required-evidence-channels",
        "status": "NOT_VERIFIED",
        "detail": "Requires independent execution evidence; file presence or a claimed PASS is insufficient."
      },
      {
        "id": "G05",
        "channel": "G",
        "method": "static",
        "requirement": "A nonempty axiom report excludes platform target triples",
        "source": ".agents/skills/omega-paper-review-swarm/references/canonical_zenodo_republication_gate_prompt.md#required-evidence-channels",
        "status": "PASS",
        "detail": "Checked report presence and absence of target triples; actual build/census provenance remains a separate obligation."
      },
      {
        "id": "G06",
        "channel": "G",
        "method": "review",
        "requirement": "Actual theorem census and imported axioms match supported claims",
        "source": ".agents/skills/omega-paper-review-swarm/references/canonical_zenodo_republication_gate_prompt.md#required-evidence-channels",
        "status": "NOT_VERIFIED",
        "detail": "Requires independent review evidence; file presence or a claimed PASS is insufficient."
      },
      {
        "id": "H01",
        "channel": "H",
        "method": "static",
        "requirement": "README supplies local verification instructions",
        "source": ".agents/skills/omega-paper-review-swarm/references/canonical_zenodo_republication_gate_prompt.md#required-evidence-channels",
        "status": "PASS",
        "detail": "README contains a local verification command; execution and completeness require replay."
      },
      {
        "id": "H02",
        "channel": "H",
        "method": "review",
        "requirement": "Command evidence is current and bound to exact reviewed inputs",
        "source": ".agents/skills/omega-paper-review-swarm/references/canonical_zenodo_republication_gate_prompt.md#required-evidence-channels",
        "status": "NOT_VERIFIED",
        "detail": "Requires independent review evidence; file presence or a claimed PASS is insufficient."
      },
      {
        "id": "H03",
        "channel": "H",
        "method": "execution",
        "requirement": "Clean archive extraction reproduces the claimed workflow",
        "source": ".agents/skills/omega-paper-review-swarm/references/canonical_zenodo_republication_gate_prompt.md#required-evidence-channels",
        "status": "NOT_VERIFIED",
        "detail": "Requires independent execution evidence; file presence or a claimed PASS is insufficient."
      },
      {
        "id": "H04",
        "channel": "H",
        "method": "static",
        "requirement": "Release bytes remain unchanged throughout this audit",
        "source": ".agents/skills/omega-paper-review-swarm/references/canonical_zenodo_republication_gate_prompt.md#required-evidence-channels",
        "status": "PASS",
        "detail": "Recomputed complete snapshot after inspection; compared path/size/digest identity."
      },
      {
        "id": "H05",
        "channel": "H",
        "method": "static",
        "requirement": "Payload excludes empty placeholders and internal review dossiers",
        "source": ".agents/skills/omega-paper-review-swarm/references/canonical_zenodo_republication_gate_prompt.md#required-evidence-channels",
        "status": "PASS",
        "detail": "Internal dossier/placeholder/forbidden envelope paths: []"
      },
      {
        "id": "I01",
        "channel": "I",
        "method": "static",
        "requirement": "Publication metadata has the required identity fields",
        "source": ".agents/skills/omega-paper-review-swarm/references/canonical_zenodo_republication_gate_prompt.md#required-evidence-channels",
        "status": "PASS",
        "detail": "Required identity fields and named creators exist; external record identity is not inferred."
      },
      {
        "id": "I02",
        "channel": "I",
        "method": "static",
        "requirement": "License artifacts exist for the declared distribution",
        "source": ".agents/skills/omega-paper-review-swarm/references/canonical_zenodo_republication_gate_prompt.md#required-evidence-channels",
        "status": "PASS",
        "detail": "License artifacts exist; no legal or external authorization judgment is inferred."
      },
      {
        "id": "I03",
        "channel": "I",
        "method": "review",
        "requirement": "Actual DOI and version/concept relationships are established",
        "source": ".agents/skills/omega-paper-review-swarm/references/canonical_zenodo_republication_gate_prompt.md#required-evidence-channels",
        "status": "NOT_VERIFIED",
        "detail": "Requires independent review evidence; file presence or a claimed PASS is insufficient."
      },
      {
        "id": "I04",
        "channel": "I",
        "method": "authorization",
        "requirement": "Explicit author publication authorization is present",
        "source": ".agents/skills/omega-paper-review-swarm/references/canonical_zenodo_republication_gate_prompt.md#required-evidence-channels",
        "status": "NOT_VERIFIED",
        "detail": "Requires independent authorization evidence; file presence or a claimed PASS is insufficient."
      }
    ],
    "counts": {
      "PASS": 18,
      "FAIL": 3,
      "NOT_APPLICABLE": 6,
      "NOT_VERIFIED": 25
    },
    "recorded_evidence": [],
    "errors": [],
    "status": "BLOCKED",
    "verdict": "NOT READY FOR ZENODO REPUBLICATION",
    "authority_effect": "None",
    "limitations": [
      "Static PASS establishes only its named predicate.",
      "Imported reports and PASS fields are provenance, never independently verified execution or proof.",
      "Semantic, execution and authorization obligations need separate independent assessment."
    ]
  },
  "semantic_review_limit": "Prose derivations reviewed by the preparing agent; no independent human referee or author sign-off is represented."
}

```

## `atlas/archive/070_pea/110_conditional_density_lift_and_dual_witness_xi_functional/_support/doi_assignment_2026_10_23_23604860/datacite_record.json`

- original: `atlas/archive/070_pea/110_conditional_density_lift_and_dual_witness_xi_functional/_support/doi_assignment_2026_10_23_23604860/datacite_record.json`
- sha256: `1d1c8d20094f8bdabcbc1c901c3e692db9ba5fbf9eb4ecfa46c21ae868828b5c`
- words: 384
- also_byte_identical:
  - `atlas/archive/090_finite_obstruction_calculus/080_conditional_density_lift_and_dual_witness_xi_functional/_support/doi_assignment_2026_10_23_23604860/datacite_record.json`

```json
{"data":{"id":"10.5281/zenodo.23604860","type":"dois","attributes":{"doi":"10.5281/zenodo.23604860","prefix":"10.5281","suffix":"zenodo.23604860","identifiers":[{"identifier":"oai:zenodo.org:23604860","identifierType":"oai"}],"alternateIdentifiers":[{"alternateIdentifierType":"oai","alternateIdentifier":"oai:zenodo.org:23604860"}],"creators":[{"name":"Carroll, Jeremy H.","nameType":"Personal","givenName":"Jeremy H.","familyName":"Carroll","nameIdentifiers":[],"affiliation":[]}],"titles":[{"title":"Conditional Density Lift and Dual-Witness Xi Functional"},{"title":"A finite mathematical construction with explicit evidence boundaries","titleType":"Subtitle"}],"publisher":"Zenodo","container":{},"publicationYear":2026,"subjects":[{"subject":"cohomology"},{"subject":"primal-dual optimization"},{"subject":"finite cochain complex"},{"subject":"gauge invariance"},{"subject":"topological data mechanics"},{"subject":"quantum information correspondence"},{"subject":"primal residual"},{"subject":"dual circulation"},{"subject":"operator-valued lift"},{"subject":"finite descent authority"},{"subject":"deterministic tie-breaking"},{"subject":"LP duality"}],"contributors":[],"dates":[{"date":"2026-10-23","dateType":"Issued"}],"language":"en","types":{"ris":"GEN","bibtex":"misc","citeproc":"article","schemaOrg":"CreativeWork","resourceType":"","resourceTypeGeneral":"Preprint"},"relatedIdentifiers":[{"relationType":"IsVersionOf","relatedIdentifier":"10.5281/zenodo.20192296","relatedIdentifierType":"DOI"}],"relatedItems":[],"sizes":[],"formats":[],"version":"v2.0.5 Pre-Print","rightsList":[{"rights":"Creative Commons Attribution 4.0 International","rightsUri":"https://creativecommons.org/licenses/by/4.0/legalcode","schemeUri":"https://spdx.org/licenses/","rightsIdentifier":"cc-by-4.0","rightsIdentifierScheme":"SPDX"},{"rights":"Copyright (C) 2026 Jeremy H. Carroll, Author","rightsUri":"http://rightsstatements.org/vocab/InC/1.0/"}],"descriptions":[{"description":"Abstract\n\nA nonzero real vector can be mapped to a unit vector by taking signed square roots of its normalized absolute coordinates. The associated rank-one projector retains relative magnitudes and signs while forgetting total mass and common sign. We apply this construction to an optimal residual and an optimal dual witness for a finite-dimensional minimum-distance problem in the sum norm. Their trace distance defines an alignment statistic. Complementary slackness gives a strict upper bound below one for every optimal pair, and characterizes the zero-distance case. Successive coordinate minimization selects a unique pair once a coordinate order is fixed. The construction is undefined at a zero residual; a separate convention assigns the statistic the value zero there. We give proofs, an explicit example, and a selection policy that uses the statistic only after primary residual comparisons. The accompanying numerical implementation and discrete Lean results have distinct, stated scopes.\n\nWhy This Matters\n\nThe paper distinguishes what its diagnostic inequalities measure from stronger claims that do not follow. Explicit definitions and counterexamples make the selection policy and its limits inspectable.\n\nCore Theorems\n\nThe numbered propositions and proofs in the manuscript state their domains and hypotheses. The revision separates quotient residuals, input norms, discrete formal lemmas and numerical evaluations rather than treating them as equivalent.\n\nFormal Verification and Computational Artifacts\n\nThe package includes source code, tests, a pinned standalone Lean project, an explicit declaration census and source-bound rendered files. The quick start gives commands for replay. Each formal result retains the scope described in the manuscript; test outcomes do not supply a theorem beyond that scope.\n\nScope Boundaries and Non-Claims\n\nThe real projector construction and strict primal-dual distance bound have prose proofs. Lean checks discrete integer and rational statements. Numerical vector evaluation does not establish optimality or compute the canonical selector.\n\nReproduction\n\nSee [quick_start.md](quick_start.md) for installation, tests, the Lean census, rendering and independent archive checks. The manuscript and documentation use CC-BY-4.0; reference software and tests use MIT. The renderer, Lua filter and path helperretain Apache-2.0; see the component table in README.md.\n\nRelated Identifiers and Citations\n\nVerified scholarly sources are listed in [references.md](references.md).The new revision has no assigned DOI. The previous record is [10.5281/zenodo.20192297](https://doi.org/10.5281/zenodo.20192297); its verified parent is [10.5281/zenodo.20192296](https://doi.org/10.5281/zenodo.20192296). The metadata records these version relationships.","descriptionType":"Abstract"}],"geoLocations":[],"fundingReferences":[],"xml":"PD94bWwgdmVyc2lvbj0iMS4wIiBlbmNvZGluZz0iVVRGLTgiPz4KPHJlc291cmNlIHhtbG5zOnhzaT0iaHR0cDovL3d3dy53My5vcmcvMjAwMS9YTUxTY2hlbWEtaW5zdGFuY2UiIHhtbG5zPSJodHRwOi8vZGF0YWNpdGUub3JnL3NjaGVtYS9rZXJuZWwtNCIgeHNpOnNjaGVtYUxvY2F0aW9uPSJodHRwOi8vZGF0YWNpdGUub3JnL3NjaGVtYS9rZXJuZWwtNCBodHRwOi8vc2NoZW1hLmRhdGFjaXRlLm9yZy9tZXRhL2tlcm5lbC00L21ldGFkYXRhLnhzZCI+CiAgPGlkZW50aWZpZXIgaWRlbnRpZmllclR5cGU9IkRPSSI+MTAuNTI4MS9aRU5PRE8uMjM2MDQ4NjA8L2lkZW50aWZpZXI+CiAgPGNyZWF0b3JzPgogICAgPGNyZWF0b3I+CiAgICAgIDxjcmVhdG9yTmFtZSBuYW1lVHlwZT0iUGVyc29uYWwiPkNhcnJvbGwsIEplcmVteSBILjwvY3JlYXRvck5hbWU+CiAgICAgIDxnaXZlbk5hbWU+SmVyZW15IEguPC9naXZlbk5hbWU+CiAgICAgIDxmYW1pbHlOYW1lPkNhcnJvbGw8L2ZhbWlseU5hbWU+CiAgICA8L2NyZWF0b3I+CiAgPC9jcmVhdG9ycz4KICA8dGl0bGVzPgogICAgPHRpdGxlPkNvbmRpdGlvbmFsIERlbnNpdHkgTGlmdCBhbmQgRHVhbC1XaXRuZXNzIFhpIEZ1bmN0aW9uYWw8L3RpdGxlPgogICAgPHRpdGxlIHRpdGxlVHlwZT0iU3VidGl0bGUiPkEgZmluaXRlIG1hdGhlbWF0aWNhbCBjb25zdHJ1Y3Rpb24gd2l0aCBleHBsaWNpdCBldmlkZW5jZSBib3VuZGFyaWVzPC90aXRsZT4KICA8L3RpdGxlcz4KICA8cHVibGlzaGVyPlplbm9kbzwvcHVibGlzaGVyPgogIDxwdWJsaWNhdGlvblllYXI+MjAyNjwvcHVibGljYXRpb25ZZWFyPgogIDxyZXNvdXJjZVR5cGUgcmVzb3VyY2VUeXBlR2VuZXJhbD0iUHJlcHJpbnQiLz4KICA8c3ViamVjdHM+CiAgICA8c3ViamVjdD5jb2hvbW9sb2d5PC9zdWJqZWN0PgogICAgPHN1YmplY3Q+cHJpbWFsLWR1YWwgb3B0aW1pemF0aW9uPC9zdWJqZWN0PgogICAgPHN1YmplY3Q+ZmluaXRlIGNvY2hhaW4gY29tcGxleDwvc3ViamVjdD4KICAgIDxzdWJqZWN0PmdhdWdlIGludmFyaWFuY2U8L3N1YmplY3Q+CiAgICA8c3ViamVjdD50b3BvbG9naWNhbCBkYXRhIG1lY2hhbmljczwvc3ViamVjdD4KICAgIDxzdWJqZWN0PnF1YW50dW0gaW5mb3JtYXRpb24gY29ycmVzcG9uZGVuY2U8L3N1YmplY3Q+CiAgICA8c3ViamVjdD5wcmltYWwgcmVzaWR1YWw8L3N1YmplY3Q+CiAgICA8c3ViamVjdD5kdWFsIGNpcmN1bGF0aW9uPC9zdWJqZWN0PgogICAgPHN1YmplY3Q+b3BlcmF0b3ItdmFsdWVkIGxpZnQ8L3N1YmplY3Q+CiAgICA8c3ViamVjdD5maW5pdGUgZGVzY2VudCBhdXRob3JpdHk8L3N1YmplY3Q+CiAgICA8c3ViamVjdD5kZXRlcm1pbmlzdGljIHRpZS1icmVha2luZzwvc3ViamVjdD4KICAgIDxzdWJqZWN0PkxQIGR1YWxpdHk8L3N1YmplY3Q+CiAgPC9zdWJqZWN0cz4KICA8ZGF0ZXM+CiAgICA8ZGF0ZSBkYXRlVHlwZT0iSXNzdWVkIj4yMDI2LTEwLTIzPC9kYXRlPgogIDwvZGF0ZXM+CiAgPGxhbmd1YWdlPmVuPC9sYW5ndWFnZT4KICA8YWx0ZXJuYXRlSWRlbnRpZmllcnM+CiAgICA8YWx0ZXJuYXRlSWRlbnRpZmllciBhbHRlcm5hdGVJZGVudGlmaWVyVHlwZT0ib2FpIj5vYWk6emVub2RvLm9yZzoyMzYwNDg2MDwvYWx0ZXJuYXRlSWRlbnRpZmllcj4KICA8L2FsdGVybmF0ZUlkZW50aWZpZXJzPgogIDxyZWxhdGVkSWRlbnRpZmllcnM+CiAgICA8cmVsYXRlZElkZW50aWZpZXIgcmVsYXRlZElkZW50aWZpZXJUeXBlPSJET0kiIHJlbGF0aW9uVHlwZT0iSXNWZXJzaW9uT2YiPjEwLjUyODEvemVub2RvLjIwMTkyMjk2PC9yZWxhdGVkSWRlbnRpZmllcj4KICA8L3JlbGF0ZWRJZGVudGlmaWVycz4KICA8c2l6ZXMvPgogIDxmb3JtYXRzLz4KICA8dmVyc2lvbj52Mi4wLjUgUHJlLVByaW50PC92ZXJzaW9uPgogIDxyaWdodHNMaXN0PgogICAgPHJpZ2h0cyByaWdodHNVUkk9Imh0dHBzOi8vY3JlYXRpdmVjb21tb25zLm9yZy9saWNlbnNlcy9ieS80LjAvbGVnYWxjb2RlIiByaWdodHNJZGVudGlmaWVyPSJjYy1ieS00LjAiIHJpZ2h0c0lkZW50aWZpZXJTY2hlbWU9IlNQRFgiIHNjaGVtZVVSST0iaHR0cHM6Ly9zcGR4Lm9yZy9saWNlbnNlcy8iPkNyZWF0aXZlIENvbW1vbnMgQXR0cmlidXRpb24gNC4wIEludGVybmF0aW9uYWw8L3JpZ2h0cz4KICAgIDxyaWdodHMgcmlnaHRzVVJJPSJodHRwOi8vcmlnaHRzc3RhdGVtZW50cy5vcmcvdm9jYWIvSW5DLzEuMC8iPkNvcHlyaWdodCAoQykgMjAyNiBKZXJlbXkgSC4gQ2Fycm9sbCwgQXV0aG9yPC9yaWdodHM+CiAgPC9yaWdodHNMaXN0PgogIDxkZXNjcmlwdGlvbnM+CiAgICA8ZGVzY3JpcHRpb24gZGVzY3JpcHRpb25UeXBlPSJBYnN0cmFjdCI+QWJzdHJhY3QKCkEgbm9uemVybyByZWFsIHZlY3RvciBjYW4gYmUgbWFwcGVkIHRvIGEgdW5pdCB2ZWN0b3IgYnkgdGFraW5nIHNpZ25lZCBzcXVhcmXCoHJvb3RzIG9mIGl0cyBub3JtYWxpemVkIGFic29sdXRlIGNvb3JkaW5hdGVzLiBUaGUgYXNzb2NpYXRlZCByYW5rLW9uZSBwcm9qZWN0b3LCoHJldGFpbnMgcmVsYXRpdmUgbWFnbml0dWRlcyBhbmQgc2lnbnMgd2hpbGUgZm9yZ2V0dGluZyB0b3RhbCBtYXNzIGFuZCBjb21tb27CoHNpZ24uIFdlIGFwcGx5IHRoaXMgY29uc3RydWN0aW9uIHRvIGFuIG9wdGltYWwgcmVzaWR1YWwgYW5kIGFuIG9wdGltYWwgZHVhbMKgd2l0bmVzcyBmb3IgYSBmaW5pdGUtZGltZW5zaW9uYWwgbWluaW11bS1kaXN0YW5jZSBwcm9ibGVtIGluIHRoZSBzdW0gbm9ybS4gVGhlaXIgdHJhY2UgZGlzdGFuY2UgZGVmaW5lcyBhbiBhbGlnbm1lbnQgc3RhdGlzdGljLiBDb21wbGVtZW50YXJ5IHNsYWNrbmVzcyBnaXZlcyBhIHN0cmljdCB1cHBlciBib3VuZCBiZWxvdyBvbmUgZm9yIGV2ZXJ5IG9wdGltYWwgcGFpciwgYW5kIGNoYXJhY3Rlcml6ZXMgdGhlIHplcm8tZGlzdGFuY2UgY2FzZS4gU3VjY2Vzc2l2ZSBjb29yZGluYXRlIG1pbmltaXphdGlvbiBzZWxlY3RzIGEgdW5pcXVlIHBhaXIgb25jZSBhIGNvb3JkaW5hdGUgb3JkZXIgaXMgZml4ZWQuIFRoZSBjb25zdHJ1Y3Rpb24gaXMgdW5kZWZpbmVkIGF0IGEgemVybyByZXNpZHVhbDsgYSBzZXBhcmF0ZSBjb252ZW50aW9uIGFzc2lnbnMgdGhlIHN0YXRpc3RpYyB0aGUgdmFsdWUgemVybyB0aGVyZS7CoFdlIGdpdmUgcHJvb2ZzLCBhbiBleHBsaWNpdCBleGFtcGxlLCBhbmQgYSBzZWxlY3Rpb24gcG9saWN5IHRoYXQgdXNlcyB0aGUgc3RhdGlzdGljIG9ubHkgYWZ0ZXIgcHJpbWFyeSByZXNpZHVhbCBjb21wYXJpc29ucy4gVGhlIGFjY29tcGFueWluZyBudW1lcmljYWzCoGltcGxlbWVudGF0aW9uIGFuZCBkaXNjcmV0ZSBMZWFuIHJlc3VsdHMgaGF2ZSBkaXN0aW5jdCwgc3RhdGVkIHNjb3Blcy4KCldoeSBUaGlzIE1hdHRlcnMKClRoZSBwYXBlciBkaXN0aW5ndWlzaGVzIHdoYXQgaXRzIGRpYWdub3N0aWMgaW5lcXVhbGl0aWVzIG1lYXN1cmUgZnJvbSBzdHJvbmdlcsKgY2xhaW1zIHRoYXQgZG8gbm90IGZvbGxvdy4gRXhwbGljaXQgZGVmaW5pdGlvbnMgYW5kIGNvdW50ZXJleGFtcGxlcyBtYWtlIHRoZcKgc2VsZWN0aW9uIHBvbGljeSBhbmQgaXRzIGxpbWl0cyBpbnNwZWN0YWJsZS4KCkNvcmUgVGhlb3JlbXMKClRoZSBudW1iZXJlZCBwcm9wb3NpdGlvbnMgYW5kIHByb29mcyBpbiB0aGUgbWFudXNjcmlwdCBzdGF0ZSB0aGVpciBkb21haW5zIGFuZMKgaHlwb3RoZXNlcy4gVGhlIHJldmlzaW9uIHNlcGFyYXRlcyBxdW90aWVudCByZXNpZHVhbHMsIGlucHV0IG5vcm1zLCBkaXNjcmV0ZcKgZm9ybWFsIGxlbW1hcyBhbmQgbnVtZXJpY2FsIGV2YWx1YXRpb25zIHJhdGhlciB0aGFuIHRyZWF0aW5nIHRoZW0gYXMgZXF1aXZhbGVudC4KCkZvcm1hbCBWZXJpZmljYXRpb24gYW5kIENvbXB1dGF0aW9uYWwgQXJ0aWZhY3RzCgpUaGUgcGFja2FnZSBpbmNsdWRlcyBzb3VyY2UgY29kZSwgdGVzdHMsIGEgcGlubmVkIHN0YW5kYWxvbmUgTGVhbiBwcm9qZWN0LCBhbsKgZXhwbGljaXQgZGVjbGFyYXRpb24gY2Vuc3VzIGFuZCBzb3VyY2UtYm91bmQgcmVuZGVyZWQgZmlsZXMuIFRoZSBxdWljayBzdGFydMKgZ2l2ZXMgY29tbWFuZHMgZm9yIHJlcGxheS4gRWFjaCBmb3JtYWwgcmVzdWx0IHJldGFpbnMgdGhlIHNjb3BlIGRlc2NyaWJlZCBpbiB0aGXCoG1hbnVzY3JpcHQ7IHRlc3Qgb3V0Y29tZXMgZG8gbm90IHN1cHBseSBhIHRoZW9yZW0gYmV5b25kIHRoYXQgc2NvcGUuCgpTY29wZSBCb3VuZGFyaWVzIGFuZCBOb24tQ2xhaW1zCgpUaGUgcmVhbCBwcm9qZWN0b3IgY29uc3RydWN0aW9uIGFuZCBzdHJpY3QgcHJpbWFsLWR1YWwgZGlzdGFuY2UgYm91bmQgaGF2ZSBwcm9zZSBwcm9vZnMuIExlYW4gY2hlY2tzIGRpc2NyZXRlIGludGVnZXIgYW5kIHJhdGlvbmFsIHN0YXRlbWVudHMuIE51bWVyaWNhbCB2ZWN0b3IgZXZhbHVhdGlvbiBkb2VzIG5vdCBlc3RhYmxpc2ggb3B0aW1hbGl0eSBvciBjb21wdXRlIHRoZSBjYW5vbmljYWwgc2VsZWN0b3IuCgpSZXByb2R1Y3Rpb24KClNlZSBbcXVpY2tfc3RhcnQubWRdKHF1aWNrX3N0YXJ0Lm1kKSBmb3IgaW5zdGFsbGF0aW9uLCB0ZXN0cywgdGhlIExlYW4gY2Vuc3VzLMKgcmVuZGVyaW5nIGFuZCBpbmRlcGVuZGVudCBhcmNoaXZlIGNoZWNrcy4gVGhlIG1hbnVzY3JpcHQgYW5kIGRvY3VtZW50YXRpb24gdXNlwqBDQy1CWS00LjA7IHJlZmVyZW5jZSBzb2Z0d2FyZSBhbmQgdGVzdHMgdXNlIE1JVC4gVGhlIHJlbmRlcmVyLCBMdWEgZmlsdGVyIGFuZCBwYXRoIGhlbHBlcnJldGFpbiBBcGFjaGUtMi4wOyBzZWUgdGhlIGNvbXBvbmVudCB0YWJsZSBpbiBSRUFETUUubWQuCgpSZWxhdGVkIElkZW50aWZpZXJzIGFuZCBDaXRhdGlvbnMKClZlcmlmaWVkIHNjaG9sYXJseSBzb3VyY2VzIGFyZSBsaXN0ZWQgaW4gW3JlZmVyZW5jZXMubWRdKHJlZmVyZW5jZXMubWQpLlRoZSBuZXcgcmV2aXNpb24gaGFzIG5vIGFzc2lnbmVkIERPSS4gVGhlIHByZXZpb3VzIHJlY29yZCBpcyBbMTAuNTI4MS96ZW5vZG8uMjAxOTIyOTddKGh0dHBzOi8vZG9pLm9yZy8xMC41MjgxL3plbm9kby4yMDE5MjI5Nyk7IGl0cyB2ZXJpZmllZCBwYXJlbnQgaXMgWzEwLjUyODEvemVub2RvLjIwMTkyMjk2XShodHRwczovL2RvaS5vcmcvMTAuNTI4MS96ZW5vZG8uMjAxOTIyOTYpLiBUaGUgbWV0YWRhdGEgcmVjb3JkcyB0aGVzZSB2ZXJzaW9uIHJlbGF0aW9uc2hpcHMuPC9kZXNjcmlwdGlvbj4KICA8L2Rlc2NyaXB0aW9ucz4KPC9yZXNvdXJjZT4K","url":"https://zenodo.org/doi/10.5281/zenodo.23604860","contentUrl":null,"metadataVersion":0,"schemaVersion":"http://datacite.org/schema/kernel-4","source":"api","isActive":true,"state":"findable","reason":null,"viewCount":0,"viewsOverTime":[],"downloadCount":0,"downloadsOverTime":[],"referenceCount":0,"citationCount":0,"citationsOverTime":[],"partCount":0,"partOfCount":0,"versionCount":0,"versionOfCount":1,"created":"2026-10-23T21:19:16.000Z","registered":"2026-10-23T21:19:17.000Z","published":"2026","updated":"2026-10-23T21:19:17.000Z"},"relationships":{"client":{"data":{"id":"cern.zenodo","type":"clients"}},"provider":{"data":{"id":"cern","type":"providers"}},"media":{"data":{"id":"10.5281/zenodo.23604860","type":"media"}},"references":{"data":[]},"citations":{"data":[]},"parts":{"data":[]},"partOf":{"data":[]},"versions":{"data":[]},"versionOf":{"data":[{"id":"10.5281/zenodo.20192296","type":"dois"}]}}}}
```

## `atlas/archive/070_pea/110_conditional_density_lift_and_dual_witness_xi_functional/_support/doi_assignment_2026_10_23_23604860/final_verification.txt`

- original: `atlas/archive/070_pea/110_conditional_density_lift_and_dual_witness_xi_functional/_support/doi_assignment_2026_10_23_23604860/final_verification.txt`
- sha256: `5764693b4b45df41f157c0391b8b6e105a899758ae1513aab6b9ebef6a51be73`
- words: 17
- also_byte_identical:
  - `atlas/archive/070_pea/140_observer_robust_control_of_obstruction_diagnostics/_support/doi_assignment_2026_10_23_23604797/final_verification.txt`
  - `atlas/archive/070_pea/150_operator_proposal_layer_for_finite_l1_obstruction_systems/_support/doi_assignment_2026_10_23_23604900/final_verification.txt`

```text
OK: complete archive, sidecar and member bytes verified.
OK: Manifest and two-way sweep checks passed.

Verification PASSED.


```

## `atlas/archive/070_pea/110_conditional_density_lift_and_dual_witness_xi_functional/_support/doi_assignment_2026_10_23_23604860/staged_rebuild.txt`

- original: `atlas/archive/070_pea/110_conditional_density_lift_and_dual_witness_xi_functional/_support/doi_assignment_2026_10_23_23604860/staged_rebuild.txt`
- sha256: `bdefd75d6aa6fe42429e5c28f03d202244d1bf00c310020a5d8a23933422cbd0`
- words: 7
- also_byte_identical:
  - `atlas/archive/070_pea/110_conditional_density_lift_and_dual_witness_xi_functional/_support/doi_assignment_2026_10_23_23604860/staged_repeat_build.txt`

```text
OK 009_conditional_density_lift_and_dual_witness_xi_functional: manifests and deterministic ZIP agree


```

## `atlas/archive/070_pea/110_conditional_density_lift_and_dual_witness_xi_functional/_support/doi_assignment_2026_10_23_23604860/staged_tests.txt`

- original: `atlas/archive/070_pea/110_conditional_density_lift_and_dual_witness_xi_functional/_support/doi_assignment_2026_10_23_23604860/staged_tests.txt`
- sha256: `eaf238949826be9446583cb6f48c3c0c225a52a83289449c1a6f3f7b3e09e208`
- words: 70

```text
.....................................                                    [100%]
37 passed in 4.25s

C:\Users\a343o\AppData\Local\Packages\PythonSoftwareFoundation.Python.3.12_qbz5n2kfra8p0\LocalCache\local-packages\Python312\site-packages\pytest_asyncio\plugin.py:247: PytestDeprecationWarning: The configuration option "asyncio_default_fixture_loop_scope" is unset.
The event loop scope for asynchronous fixtures will default to the fixture caching scope. Future versions of pytest-asyncio will default the loop scope for asynchronous fixtures to function scope. Set the default fixture loop scope explicitly in order to avoid unexpected behavior in the future. Valid fixture loop scopes are: "function", "class", "module", "package", "session"

  warnings.warn(PytestDeprecationWarning(_DEFAULT_FIXTURE_LOOP_SCOPE_UNSET))

```

## `atlas/archive/070_pea/110_conditional_density_lift_and_dual_witness_xi_functional/_support/doi_assignment_2026_10_23_23604860/staged_verification.txt`

- original: `atlas/archive/070_pea/110_conditional_density_lift_and_dual_witness_xi_functional/_support/doi_assignment_2026_10_23_23604860/staged_verification.txt`
- sha256: `642d6cfa6b68c908fafe627f845524a0bab3452b28c2fa20cc2d5b652b4a4d4c`
- words: 24
- also_byte_identical:
  - `atlas/archive/070_pea/140_observer_robust_control_of_obstruction_diagnostics/_support/doi_assignment_2026_10_23_23604797/staged_verification.txt`
  - `atlas/archive/070_pea/150_operator_proposal_layer_for_finite_l1_obstruction_systems/_support/doi_assignment_2026_10_23_23604900/staged_verification.txt`

```text
OK: complete archive, sidecar and member bytes verified.
OK: Manifest and two-way sweep checks passed.
OK: Lean proofs and axiom census verified.

Verification PASSED.


```

## `atlas/archive/070_pea/110_conditional_density_lift_and_dual_witness_xi_functional/_support/doi_assignment_2026_10_23_23604860/unchanged_lean_sources.json`

- original: `atlas/archive/070_pea/110_conditional_density_lift_and_dual_witness_xi_functional/_support/doi_assignment_2026_10_23_23604860/unchanged_lean_sources.json`
- sha256: `68231305e3830030cc4fc62f35e83fe373cabdf8754e8df75b4ac402988bb205`
- words: 16

```json
{
  "lean4/axiom_binding.json": "e41e44a84fb1591581e28d37f3c35fff650e322d3c34babdaf8a8225e89af9d0",
  "lean4/axiom_report.txt": "1c2f51ba6aa88fe61f875f8d198cced43cfe42486664622187b6e31e439bd328",
  "lean4/Census.lean": "0316b2c9fca467171c80922bea2d560292663f089f10d67cea365b110d332e25",
  "lean4/lake-manifest.json": "a9d5ba2e4151f59ad0a4938c339f5adf7136048d1dd2dde21fbc2a651bbf5754",
  "lean4/lakefile.lean": "c38eb2fed6c11fff3a3a20c3cb75b8afa57f562f9a6d9a9f2f30750c39e5731d",
  "lean4/lean-toolchain": "ca5f1f601d34c49079e38d7e7041eb0f2a9c227fbc1df0f404820069a052330c",
  "lean4/Xi.lean": "857916859b96f8198f723ea349ff576a33c14a38abfcfafed050830138a58322"
}

```

## `atlas/archive/070_pea/110_conditional_density_lift_and_dual_witness_xi_functional/_support/doi_assignment_2026_10_23_23604860/verification.json`

- original: `atlas/archive/070_pea/110_conditional_density_lift_and_dual_witness_xi_functional/_support/doi_assignment_2026_10_23_23604860/verification.json`
- sha256: `fd7918770bcc21a41d8ebbe71da6187706c0c189df84cd199537fafcc6898027`
- words: 102

```json
{
  "doi": "10.5281/zenodo.23604860",
  "concept_doi": "10.5281/zenodo.20192296",
  "version": "2.0.5",
  "date": "2026-10-23",
  "archive": "density_lift.zip",
  "archive_sha256": "aa2537fb710074813f13a8df134a3811da2fe626cbe6478aafe2a0efaef5f955",
  "archive_bytes": 183032,
  "pdf_sha256": "02ecd39b21a417ec1c6c07d65638fb27276b64b354c33206bddf669617ea0787",
  "published_bytes_preserved": true,
  "local_refresh_uploaded": false,
  "staging_lean_cache_absent_initially": true,
  "lean_source_hashes_unchanged": true,
  "staged_rebuild_repeat_identical": true,
  "checks": {
    "staged_rebuild": {
      "return_code": 0,
      "command": [
        "tools/rebuild_release.py"
      ],
      "log_sha256": "bdefd75d6aa6fe42429e5c28f03d202244d1bf00c310020a5d8a23933422cbd0"
    },
    "staged_verification": {
      "return_code": 0,
      "command": [
        "verify_deposit.py",
        "--lean",
        "--require-archive"
      ],
      "log_sha256": "642d6cfa6b68c908fafe627f845524a0bab3452b28c2fa20cc2d5b652b4a4d4c"
    },
    "staged_tests": {
      "return_code": 0,
      "command": [
        "-m",
        "pytest",
        "code/tests",
        "-q",
        "-p",
        "no:cacheprovider",
        "--runxfail",
        "--basetemp",
        "C:\\Users\\a343o\\.codex\\visualizations\\2026\\10\\21\\01a15f49-0b77-7152-8513-136fd3bd1071\\density_doi_23604860\\pytest_tmp"
      ],
      "log_sha256": "eaf238949826be9446583cb6f48c3c0c225a52a83289449c1a6f3f7b3e09e208"
    },
    "final_verification": {
      "return_code": 0,
      "command": [
        "verify_deposit.py",
        "--require-archive"
      ],
      "log_sha256": "5764693b4b45df41f157c0391b8b6e105a899758ae1513aab6b9ebef6a51be73"
    },
    "staged_repeat_build": {
      "return_code": 0,
      "command": [
        "tools/rebuild_release.py"
      ],
      "log_sha256": "bdefd75d6aa6fe42429e5c28f03d202244d1bf00c310020a5d8a23933422cbd0"
    }
  },
  "pytest_summary": "37 passed in 4.25s"
}

```

## `atlas/archive/070_pea/110_conditional_density_lift_and_dual_witness_xi_functional/_support/doi_assignment_2026_10_23_23604860/zenodo_record.json`

- original: `atlas/archive/070_pea/110_conditional_density_lift_and_dual_witness_xi_functional/_support/doi_assignment_2026_10_23_23604860/zenodo_record.json`
- sha256: `d35463ace787395c1a41894d3837cfe0829459eeacf22eb6704d1688829dbefa`
- words: 590
- also_byte_identical:
  - `atlas/archive/090_finite_obstruction_calculus/080_conditional_density_lift_and_dual_witness_xi_functional/_support/doi_assignment_2026_10_23_23604860/zenodo_record.json`

```json
{"created": "2026-10-23T21:19:15.736827+00:00", "modified": "2026-10-23T21:19:16.176823+00:00", "id": 23604860, "conceptrecid": "20192296", "doi": "10.5281/zenodo.23604860", "conceptdoi": "10.5281/zenodo.20192296", "doi_url": "https://doi.org/10.5281/zenodo.23604860", "metadata": {"title": "Conditional Density Lift and Dual-Witness Xi Functional", "doi": "10.5281/zenodo.23604860", "publication_date": "2026-10-23", "description": "<p><strong>Abstract</strong></p>\n<p>A nonzero real vector can be mapped to a unit vector by taking signed square&nbsp;roots of its normalized absolute coordinates. The associated rank-one projector&nbsp;retains relative magnitudes and signs while forgetting total mass and common&nbsp;sign. We apply this construction to an optimal residual and an optimal dual&nbsp;witness for a finite-dimensional minimum-distance problem in the sum norm. Their trace distance defines an alignment statistic. Complementary slackness gives a strict upper bound below one for every optimal pair, and characterizes the zero-distance case. Successive coordinate minimization selects a unique pair once a coordinate order is fixed. The construction is undefined at a zero residual; a separate convention assigns the statistic the value zero there.&nbsp;We give proofs, an explicit example, and a selection policy that uses the statistic only after primary residual comparisons. The accompanying numerical&nbsp;implementation and discrete Lean results have distinct, stated scopes.</p>\n<p><strong>Why This Matters</strong></p>\n<p>The paper distinguishes what its diagnostic inequalities measure from stronger&nbsp;claims that do not follow. Explicit definitions and counterexamples make the&nbsp;selection policy and its limits inspectable.</p>\n<p><strong>Core Theorems</strong></p>\n<p>The numbered propositions and proofs in the manuscript state their domains and&nbsp;hypotheses. The revision separates quotient residuals, input norms, discrete&nbsp;formal lemmas and numerical evaluations rather than treating them as equivalent.</p>\n<p><strong>Formal Verification and Computational Artifacts</strong></p>\n<p>The package includes source code, tests, a pinned standalone Lean project, an&nbsp;explicit declaration census and source-bound rendered files. The quick start&nbsp;gives commands for replay. Each formal result retains the scope described in the&nbsp;manuscript; test outcomes do not supply a theorem beyond that scope.</p>\n<p><strong>Scope Boundaries and Non-Claims</strong></p>\n<p>The real projector construction and strict primal-dual distance bound have prose proofs. Lean checks discrete integer and rational statements. Numerical vector evaluation does not establish optimality or compute the canonical selector.</p>\n<p><strong>Reproduction</strong></p>\n<p>See [quick_start.md](quick_start.md) for installation, tests, the Lean census,&nbsp;rendering and independent archive checks. The manuscript and documentation use&nbsp;CC-BY-4.0; reference software and tests use MIT. The renderer, Lua filter and path helper<br>retain Apache-2.0; see the component table in README.md.</p>\n<p><strong>Related Identifiers and Citations</strong></p>\n<p>Verified scholarly sources are listed in [references.md](references.md).<br>The new revision has no assigned DOI. The previous record is [10.5281/zenodo.20192297](https://doi.org/10.5281/zenodo.20192297); its verified parent is [10.5281/zenodo.20192296](https://doi.org/10.5281/zenodo.20192296). The metadata records these version relationships.</p>", "access_right": "open", "creators": [{"name": "Carroll, Jeremy H.", "affiliation": null}], "keywords": ["cohomology", "primal-dual optimization", "finite cochain complex", "gauge invariance", "topological data mechanics", "quantum information correspondence", "primal residual", "dual circulation", "operator-valued lift", "finite descent authority", "deterministic tie-breaking", "LP duality"], "version": "v2.0.5 Pre-Print", "language": "eng", "custom": {"code:programmingLanguage": [{"id": "python", "title": {"en": "Python"}}, {"id": "lean", "title": {"en": "Lean"}}], "code:developmentStatus": {"id": "active", "title": {"en": "Active"}}}, "resource_type": {"title": "Preprint", "type": "publication", "subtype": "preprint"}, "license": {"id": "cc-by-4.0"}, "relations": {"version": [{"index": 1, "is_last": true, "parent": {"pid_type": "recid", "pid_value": "20192296"}}]}}, "title": "Conditional Density Lift and Dual-Witness Xi Functional", "links": {"self": "https://zenodo.org/api/records/23604860", "self_html": "https://zenodo.org/records/23604860", "preview_html": "https://zenodo.org/records/23604860?preview=1", "doi": "https://doi.org/10.5281/zenodo.23604860", "self_doi": "https://doi.org/10.5281/zenodo.23604860", "self_doi_html": "https://zenodo.org/doi/10.5281/zenodo.23604860", "reserve_doi": "https://zenodo.org/api/records/23604860/draft/pids/doi", "parent": "https://zenodo.org/api/records/20192296", "parent_html": "https://zenodo.org/records/20192296", "parent_doi": "https://doi.org/10.5281/zenodo.20192296", "parent_doi_html": "https://zenodo.org/doi/10.5281/zenodo.20192296", "self_iiif_manifest": "https://zenodo.org/api/iiif/record:23604860/manifest", "self_iiif_sequence": "https://zenodo.org/api/iiif/record:23604860/sequence/default", "files": "https://zenodo.org/api/records/23604860/files", "media_files": "https://zenodo.org/api/records/23604860/media-files", "thumbnails": {"10": "https://zenodo.org/api/iiif/record:23604860:density_lift.pdf/full/%5E10,/0/default.jpg", "50": "https://zenodo.org/api/iiif/record:23604860:density_lift.pdf/full/%5E50,/0/default.jpg", "100": "https://zenodo.org/api/iiif/record:23604860:density_lift.pdf/full/%5E100,/0/default.jpg", "250": "https://zenodo.org/api/iiif/record:23604860:density_lift.pdf/full/%5E250,/0/default.jpg", "750": "https://zenodo.org/api/iiif/record:23604860:density_lift.pdf/full/%5E750,/0/default.jpg", "1200": "https://zenodo.org/api/iiif/record:23604860:density_lift.pdf/full/%5E1200,/0/default.jpg"}, "latest": "https://zenodo.org/api/records/23604860/versions/latest", "latest_html": "https://zenodo.org/records/23604860/latest", "versions": "https://zenodo.org/api/records/23604860/versions", "draft": "https://zenodo.org/api/records/23604860/draft", "access_links": "https://zenodo.org/api/records/23604860/access/links", "access_grants": "https://zenodo.org/api/records/23604860/access/grants", "access_users": "https://zenodo.org/api/records/23604860/access/users", "access_request": "https://zenodo.org/api/records/23604860/access/request", "access": "https://zenodo.org/api/records/23604860/access", "communities": "https://zenodo.org/api/records/23604860/communities", "communities-suggestions": "https://zenodo.org/api/records/23604860/communities-suggestions", "request_deletion": "https://zenodo.org/api/records/23604860/request-deletion", "file_modification": "https://zenodo.org/api/records/23604860/file-modification", "quota_increase": "https://zenodo.org/api/records/23604860/quota-increase", "requests": "https://zenodo.org/api/records/23604860/requests"}, "updated": "2026-10-23T21:19:16.176823+00:00", "recid": "23604860", "revision": 3, "files": [{"id": "41ff43a3-ce11-4c0c-82e4-712eb95322be", "key": "density_lift.pdf", "size": 102651, "checksum": "md5:5d080ca0ae7deaf69547547693701b0d", "links": {"self": "https://zenodo.org/api/records/23604860/files/density_lift.pdf/content"}}, {"id": "be373646-f4ef-4692-9939-2a786069e9f1", "key": "density_lift.zip", "size": 178510, "checksum": "md5:5220229cf1759506236038b42a28205a", "links": {"self": "https://zenodo.org/api/records/23604860/files/density_lift.zip/content"}}], "swh": {}, "owners": [{"id": "1567288"}], "status": "published", "stats": {"downloads": 20, "unique_downloads": 18, "views": 22, "unique_views": 22, "version_downloads": 0, "version_unique_downloads": 0, "version_unique_views": 0, "version_views": 0}, "state": "done", "submitted": true}
```

## `atlas/archive/070_pea/110_conditional_density_lift_and_dual_witness_xi_functional/_support/doi_assignment_2026_10_23_23604860/before/density_lift.md`

- original: `atlas/archive/070_pea/110_conditional_density_lift_and_dual_witness_xi_functional/_support/doi_assignment_2026_10_23_23604860/before/density_lift.md`
- sha256: `2da03e4dd18a865ed19dc9735ecbbc1d8d80f67c810200a6282a52326585fcab`
- words: 1228
- also_byte_identical:
  - `atlas/archive/090_finite_obstruction_calculus/080_conditional_density_lift_and_dual_witness_xi_functional/_support/doi_assignment_2026_10_23_23604860/before/density_lift.md`

```markdown
<div align="center"># Conditional density lifts and a primal–dual alignment statistic</div>
<div align="center">Jeremy H. Carroll</div>
<div align="center">2026-10-23</div>
<div align="center">Version 2.0.5</div>

## Abstract

A nonzero real vector can be mapped to a unit vector by taking signed square
roots of its normalized absolute coordinates. The associated rank-one projector
retains relative magnitudes and signs while forgetting total mass and common
sign. We apply this construction to an optimal residual and an optimal dual
witness for a finite-dimensional minimum-distance problem in the sum norm.
Their trace distance defines an alignment statistic. Complementary slackness
gives a strict upper bound below one for every optimal pair, and characterizes
the zero-distance case. Successive coordinate minimization selects a unique
pair once a coordinate order is fixed. The construction is undefined at a zero
residual; a separate convention assigns the statistic the value zero there.
We give proofs, an explicit example, and a selection policy that uses the
statistic only after primary residual comparisons. The accompanying numerical
implementation and discrete Lean results have distinct, stated scopes.

## 1. Problem and relation to existing methods

Let $B:\mathbb R^n\to\mathbb R^m$ be a fixed linear map, with $m\ge1$, and
let $\omega\in\mathbb R^m$. Define

$$
\Phi(\omega)=\min_{a\in\mathbb R^n}\|\omega-Ba\|_1.
$$

For a graph, $B$ may be its vertex-to-edge incidence map. The minimum is a norm
on the quotient by $\operatorname{im}B$ and a seminorm on the original vector
space. Linear programming supplies optimality and duality statements [1].
The finite-dimensional projector distance used below is standard [2]. The
contribution here is the specified combination of these constructions and its
primal–dual bound, rather than a new duality or trace-distance theorem.

## 2. The signed square-root map

For $v\ne0$, put $M(v)=\sum_i|v_i|$ and

$$
\psi(v)_i=\operatorname{sgn}(v_i)\sqrt{|v_i|/M(v)},\qquad
\rho(v)=\psi(v)\psi(v)^T.
$$

The sign at zero is immaterial because that coordinate of $\psi$ is zero.
We use $\operatorname{sgn}(0)=1$ in the implementation.

**Proposition 2.1.** The matrix $\rho(v)$ is positive semidefinite, has trace
one and rank one, and satisfies $\rho(v)^2=\rho(v)$. For $c>0$,
$\rho(cv)=\rho(v)=\rho(-v)$.

**Proof.** The squared Euclidean norm of $\psi(v)$ is
$\sum_i|v_i|/M(v)=1$. Thus $x^T\rho(v)x=(x^T\psi(v))^2\ge0$,
the trace is one, and multiplication of the two outer products gives
$\rho(v)^2=\psi(v)(\psi(v)^T\psi(v))\psi(v)^T=\rho(v)$.
Positive scaling cancels in the normalized weights; negation changes the unit
vector's common sign and leaves its outer product unchanged.

For real unit vectors $u,v$, the trace norm gives

$$
\frac12\|uu^T-vv^T\|_{\mathrm{tr}}
 =\sqrt{1-|u^Tv|^2}.
$$

Indeed, outside their span the difference is zero. On their span it has trace
zero and eigenvalues $\pm\sqrt{1-|u^Tv|^2}$, with the coincident-ray case
obtained directly. This is a finite matrix identity, with no physical
interpretation assumed.

## 3. Selecting an optimal pair

The residual and dual optimal sets are

$$
H^*(\omega)=\{h\in\omega-\operatorname{im}B:\|h\|_1=\Phi(\omega)\},
$$

$$
W^*(\omega)=\{\varphi:\|\varphi\|_\infty\le1,\ B^T\varphi=0,
\ \varphi^T\omega=\Phi(\omega)\}.
$$

Both sets are nonempty and compact. For the primal, the affine residual space
is closed and its intersection with any sufficiently large norm ball is
compact; a continuous norm attains its minimum there. The dual feasible set is
compact, and finite-dimensional norm duality gives the stated equality of
optimal values [1]. An optimal potential need not be unique, but its residual
belongs to $H^*$.

Fix a coordinate order $1,\ldots,m$. On either optimal set, minimize the first
coordinate, then the second on the remaining minimizers, and continue. Each
stage is nonempty and compact. At the last stage all coordinates are fixed,
so the remaining set contains exactly one vector. Denote the resulting pair
by $(h^*,\varphi^*)$. It is unique relative to the declared coordinate order;
it is not invariant under an arbitrary change of that convention.

Support-first minimization is not a substitute for this construction. On two
disjoint directed triangles, a residual class can have optimal set

$$
\{h\ge0:h_1+h_2+h_3=1,\ h_4+h_5+h_6=1\}.
$$

Its lexicographically first possible sorted support is $(1,2,3,4)$. Within
that support, the first coordinate has infimum zero without attaining it:
$h=(t,(1-t)/2,(1-t)/2,1,0,0)$ for $0<t<1$. The stratum is not closed.

## 4. Alignment and its bounds

When $\Phi(\omega)>0$, define

$$
\Xi(\omega)=\frac12\|\rho(h^*)-\rho(\varphi^*)\|_{\mathrm{tr}}.
$$

When $\Phi(\omega)=0$, define $\Xi(\omega)=0$ separately. This value is a
convention: the density lift of the zero residual does not exist.

**Theorem 4.1.** For any optimal primal–dual pair $(h,\varphi)$ with
$\Phi>0$ and $N=\|\varphi\|_1$,

$$
1\le N\le m,\qquad
0\le\frac12\|\rho(h)-\rho(\varphi)\|_{\mathrm{tr}}
\le\sqrt{1-1/N}\le\sqrt{1-1/m}<1.
$$

**Proof.** Dual feasibility and optimality imply
$\varphi^Th=\varphi^T\omega=\|h\|_1$. Each summand
$|h_i|-\varphi_i h_i$ is nonnegative, so it is zero. Thus
$\varphi_i=\operatorname{sgn}(h_i)$ whenever $h_i\ne0$. In particular
$\|\varphi\|_\infty=1$, whence $1\le N\le m$. Consequently

$$
\langle\psi(h),\psi(\varphi)\rangle
=\frac{\sum_{h_i\ne0}\sqrt{|h_i|}}{\sqrt{\Phi N}}
\ge\frac{\sqrt{\sum_i|h_i|}}{\sqrt{\Phi N}}
=\frac1{\sqrt N}.
$$

The trace-distance identity gives the result.

**Corollary 4.2.** The distance is zero exactly when the two supports coincide
and $|h_i|=\Phi/N$ on that support. Their signs then agree automatically.

**Proof.** Zero distance means equal rank-one projectors, hence equal unit
vectors up to a common sign. Their overlap is positive by Theorem 4.1, so the
common sign is positive. Comparing their squared coordinates gives
$|h_i|/\Phi=|\varphi_i|/N$. On the primal support, $|\varphi_i|=1$;
outside it equality requires $\varphi_i=0$. The converse follows by substitution.

## 5. Worked example and a selection policy

On a directed triangle take $h=(2,1,1)$ and $\varphi=(1,1,1)$.
Their pairing and primal mass are both four, and the circulation constraint
$B^T\varphi=0$ holds. These are an optimal pair for the class of $h$.
Here $N=3$ and

$$
\langle\psi(h),\psi(\varphi)\rangle=\frac{1+\sqrt2}{\sqrt6},\qquad
\Xi=\sqrt{\frac{3-2\sqrt2}{6}}>0.
$$

This pair illustrates why sign and support agreement alone do not imply zero
distance. It need not be the pair selected by coordinate minimization.

One possible decision policy compares tuples $(\Phi,\Gamma,R,\Xi)$ with a
resolution $\epsilon>0$. It accepts a candidate if one of these conditions holds:

1. $\Phi'<\Phi-\epsilon$.
2. $\Phi-\epsilon\le\Phi'\le\Phi$ and $\Gamma'<\Gamma-\epsilon$.
3. $\Phi-\epsilon\le\Phi'\le\Phi$, $\Gamma-\epsilon\le\Gamma'\le\Gamma$,
   $R'\le R_{\max}$ and $\Xi'<\Xi-\epsilon$.

This policy never increases the primary coordinate. The ratio condition is
applied only in the third branch; primary or secondary improvement can be
accepted without it. This is the specified behavior, rather than a general
feasibility or convergence result. All tuple entries must be computed or
validated for their stated mathematical roles before interpreting a decision.

## 6. Implementation and formal scope

The Python module `code/mod_conditional_density_lift_core.py` implements the
numerical square-root lift and trace distance. Its numerical function accepts
supplied vectors; it does not certify their optimality or perform the successive
coordinate selector. The linear-program examples use floating-point optimization
and cannot serve as exact certificates merely because a solver reports success.
The explicit unverified-override option is outside the mathematical definition.

An optional zero-obstruction certificate is bound to the supplied cochain and
checks its coboundary equality over the exact rational values represented by
the finite binary inputs. A numerical near-equality does not certify an exact
zero class. The numerical lift refuses inputs whose total mass cannot be stored
as a finite floating-point number, rather than returning a clipped mass.

The module also contains exact integer/rational checks for normalized absolute
weights, the Cauchy inequality, complementary slackness and rational decision
comparisons. `lean4/Xi.lean` formalizes corresponding discrete statements.
The real rank-one matrix construction, compactness argument and square-root
bound above are prose proofs, not results of the discrete Lean development.
The supplied census lists the declarations audited by the pinned compiler.

## 7. Limitations

The statistic depends on a selected optimal pair and a coordinate convention.
It discards total residual mass and cannot replace the quotient residual as a
measure of that mass. Its definition at zero is separate from the density formula.
A small statistic does not imply feasibility, convergence, or preservation of
constraints. The finite matrix encoding does not derive quantum mechanics or
any law of physical measurement.

## References

1. S. Boyd and L. Vandenberghe, *Convex Optimization*, Cambridge University Press,
   2004, Chapters 4–5. [Author-hosted book](https://web.stanford.edu/~boyd/cvxbook/).
2. J. Watrous, *The Theory of Quantum Information*, Cambridge University Press,
   2018, Chapter 3. [Author-hosted text and chapters](https://cs.uwaterloo.ca/~watrous/TQI/).

```

## `atlas/archive/070_pea/110_conditional_density_lift_and_dual_witness_xi_functional/_support/doi_assignment_2026_10_23_23604860/before/density_lift.tex`

- original: `atlas/archive/070_pea/110_conditional_density_lift_and_dual_witness_xi_functional/_support/doi_assignment_2026_10_23_23604860/before/density_lift.tex`
- sha256: `1f8d5bb979e76a49dedbdea37ccf659806451178e691e7a02d60c3a6a3127204`
- words: 1360
- also_byte_identical:
  - `atlas/archive/090_finite_obstruction_calculus/080_conditional_density_lift_and_dual_witness_xi_functional/_support/doi_assignment_2026_10_23_23604860/before/density_lift.tex`

```tex
% manuscript-sha256: 2da03e4dd18a865ed19dc9735ecbbc1d8d80f67c810200a6282a52326585fcab
% Options for packages loaded elsewhere
\PassOptionsToPackage{unicode}{hyperref}
\PassOptionsToPackage{hyphens}{url}
\documentclass[
]{article}
\usepackage{xcolor}
\usepackage[margin=1in]{geometry}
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
  \setmainfont[]{Times New Roman}
  \setmonofont[]{Consolas}
  \setmathfont[]{Latin Modern Math}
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
\setlength{\emergencystretch}{3em} % prevent overfull lines
\providecommand{\tightlist}{%
  \setlength{\itemsep}{0pt}\setlength{\parskip}{0pt}}
\usepackage{bookmark}
\IfFileExists{xurl.sty}{\usepackage{xurl}}{} % add URL line breaks if available
\urlstyle{same}
\hypersetup{
  hidelinks,
  pdfcreator={LaTeX via pandoc}}

\author{}
\date{}

\allowdisplaybreaks
\begin{document}

\begin{center}
{\LARGE\bfseries Conditional density lifts and a primal–dual alignment statistic\par}
Jeremy H. Carroll\par
2026-10-23\par
Version 2.0.5\par
\end{center}

\subsection{Abstract}\label{abstract}

A nonzero real vector can be mapped to a unit vector by taking signed
square roots of its normalized absolute coordinates. The associated
rank-one projector retains relative magnitudes and signs while
forgetting total mass and common sign. We apply this construction to an
optimal residual and an optimal dual witness for a finite-dimensional
minimum-distance problem in the sum norm. Their trace distance defines
an alignment statistic. Complementary slackness gives a strict upper
bound below one for every optimal pair, and characterizes the
zero-distance case. Successive coordinate minimization selects a unique
pair once a coordinate order is fixed. The construction is undefined at
a zero residual; a separate convention assigns the statistic the value
zero there. We give proofs, an explicit example, and a selection policy
that uses the statistic only after primary residual comparisons. The
accompanying numerical implementation and discrete Lean results have
distinct, stated scopes.

\subsection{1. Problem and relation to existing
methods}\label{problem-and-relation-to-existing-methods}

Let \(B:\mathbb R^n\to\mathbb R^m\) be a fixed linear map, with
\(m\ge1\), and let \(\omega\in\mathbb R^m\). Define

\[
\Phi(\omega)=\min_{a\in\mathbb R^n}\|\omega-Ba\|_1.
\]

For a graph, \(B\) may be its vertex-to-edge incidence map. The minimum
is a norm on the quotient by \(\operatorname{im}B\) and a seminorm on
the original vector space. Linear programming supplies optimality and
duality statements {[}1{]}. The finite-dimensional projector distance
used below is standard {[}2{]}. The contribution here is the specified
combination of these constructions and its primal--dual bound, rather
than a new duality or trace-distance theorem.

\subsection{2. The signed square-root
map}\label{the-signed-square-root-map}

For \(v\ne0\), put \(M(v)=\sum_i|v_i|\) and

\[
\psi(v)_i=\operatorname{sgn}(v_i)\sqrt{|v_i|/M(v)},\qquad
\rho(v)=\psi(v)\psi(v)^T.
\]

The sign at zero is immaterial because that coordinate of \(\psi\) is
zero. We use \(\operatorname{sgn}(0)=1\) in the implementation.

\textbf{Proposition 2.1.} The matrix \(\rho(v)\) is positive
semidefinite, has trace one and rank one, and satisfies
\(\rho(v)^2=\rho(v)\). For \(c>0\), \(\rho(cv)=\rho(v)=\rho(-v)\).

\textbf{Proof.} The squared Euclidean norm of \(\psi(v)\) is
\(\sum_i|v_i|/M(v)=1\). Thus \(x^T\rho(v)x=(x^T\psi(v))^2\ge0\), the
trace is one, and multiplication of the two outer products gives
\(\rho(v)^2=\psi(v)(\psi(v)^T\psi(v))\psi(v)^T=\rho(v)\). Positive
scaling cancels in the normalized weights; negation changes the unit
vector's common sign and leaves its outer product unchanged.

For real unit vectors \(u,v\), the trace norm gives

\[
\frac12\|uu^T-vv^T\|_{\mathrm{tr}}
 =\sqrt{1-|u^Tv|^2}.
\]

Indeed, outside their span the difference is zero. On their span it has
trace zero and eigenvalues \(\pm\sqrt{1-|u^Tv|^2}\), with the
coincident-ray case obtained directly. This is a finite matrix identity,
with no physical interpretation assumed.

\subsection{3. Selecting an optimal
pair}\label{selecting-an-optimal-pair}

The residual and dual optimal sets are

\[
H^*(\omega)=\{h\in\omega-\operatorname{im}B:\|h\|_1=\Phi(\omega)\},
\]

\[
W^*(\omega)=\{\varphi:\|\varphi\|_\infty\le1,\ B^T\varphi=0,
\ \varphi^T\omega=\Phi(\omega)\}.
\]

Both sets are nonempty and compact. For the primal, the affine residual
space is closed and its intersection with any sufficiently large norm
ball is compact; a continuous norm attains its minimum there. The dual
feasible set is compact, and finite-dimensional norm duality gives the
stated equality of optimal values {[}1{]}. An optimal potential need not
be unique, but its residual belongs to \(H^*\).

Fix a coordinate order \(1,\ldots,m\). On either optimal set, minimize
the first coordinate, then the second on the remaining minimizers, and
continue. Each stage is nonempty and compact. At the last stage all
coordinates are fixed, so the remaining set contains exactly one vector.
Denote the resulting pair by \((h^*,\varphi^*)\). It is unique relative
to the declared coordinate order; it is not invariant under an arbitrary
change of that convention.

Support-first minimization is not a substitute for this construction. On
two disjoint directed triangles, a residual class can have optimal set

\[
\{h\ge0:h_1+h_2+h_3=1,\ h_4+h_5+h_6=1\}.
\]

Its lexicographically first possible sorted support is \((1,2,3,4)\).
Within that support, the first coordinate has infimum zero without
attaining it: \(h=(t,(1-t)/2,(1-t)/2,1,0,0)\) for \(0<t<1\). The stratum
is not closed.

\subsection{4. Alignment and its bounds}\label{alignment-and-its-bounds}

When \(\Phi(\omega)>0\), define

\[
\Xi(\omega)=\frac12\|\rho(h^*)-\rho(\varphi^*)\|_{\mathrm{tr}}.
\]

When \(\Phi(\omega)=0\), define \(\Xi(\omega)=0\) separately. This value
is a convention: the density lift of the zero residual does not exist.

\textbf{Theorem 4.1.} For any optimal primal--dual pair \((h,\varphi)\)
with \(\Phi>0\) and \(N=\|\varphi\|_1\),

\[
1\le N\le m,\qquad
0\le\frac12\|\rho(h)-\rho(\varphi)\|_{\mathrm{tr}}
\le\sqrt{1-1/N}\le\sqrt{1-1/m}<1.
\]

\textbf{Proof.} Dual feasibility and optimality imply
\(\varphi^Th=\varphi^T\omega=\|h\|_1\). Each summand
\(|h_i|-\varphi_i h_i\) is nonnegative, so it is zero. Thus
\(\varphi_i=\operatorname{sgn}(h_i)\) whenever \(h_i\ne0\). In
particular \(\|\varphi\|_\infty=1\), whence \(1\le N\le m\).
Consequently

\[
\langle\psi(h),\psi(\varphi)\rangle
=\frac{\sum_{h_i\ne0}\sqrt{|h_i|}}{\sqrt{\Phi N}}
\ge\frac{\sqrt{\sum_i|h_i|}}{\sqrt{\Phi N}}
=\frac1{\sqrt N}.
\]

The trace-distance identity gives the result.

\textbf{Corollary 4.2.} The distance is zero exactly when the two
supports coincide and \(|h_i|=\Phi/N\) on that support. Their signs then
agree automatically.

\textbf{Proof.} Zero distance means equal rank-one projectors, hence
equal unit vectors up to a common sign. Their overlap is positive by
Theorem 4.1, so the common sign is positive. Comparing their squared
coordinates gives \(|h_i|/\Phi=|\varphi_i|/N\). On the primal support,
\(|\varphi_i|=1\); outside it equality requires \(\varphi_i=0\). The
converse follows by substitution.

\subsection{5. Worked example and a selection
policy}\label{worked-example-and-a-selection-policy}

On a directed triangle take \(h=(2,1,1)\) and \(\varphi=(1,1,1)\). Their
pairing and primal mass are both four, and the circulation constraint
\(B^T\varphi=0\) holds. These are an optimal pair for the class of
\(h\). Here \(N=3\) and

\[
\langle\psi(h),\psi(\varphi)\rangle=\frac{1+\sqrt2}{\sqrt6},\qquad
\Xi=\sqrt{\frac{3-2\sqrt2}{6}}>0.
\]

This pair illustrates why sign and support agreement alone do not imply
zero distance. It need not be the pair selected by coordinate
minimization.

One possible decision policy compares tuples \((\Phi,\Gamma,R,\Xi)\)
with a resolution \(\epsilon>0\). It accepts a candidate if one of these
conditions holds:

\begin{enumerate}
\def\labelenumi{\arabic{enumi}.}
\tightlist
\item
  \(\Phi'<\Phi-\epsilon\).
\item
  \(\Phi-\epsilon\le\Phi'\le\Phi\) and \(\Gamma'<\Gamma-\epsilon\).
\item
  \(\Phi-\epsilon\le\Phi'\le\Phi\),
  \(\Gamma-\epsilon\le\Gamma'\le\Gamma\), \(R'\le R_{\max}\) and
  \(\Xi'<\Xi-\epsilon\).
\end{enumerate}

This policy never increases the primary coordinate. The ratio condition
is applied only in the third branch; primary or secondary improvement
can be accepted without it. This is the specified behavior, rather than
a general feasibility or convergence result. All tuple entries must be
computed or validated for their stated mathematical roles before
interpreting a decision.

\subsection{6. Implementation and formal
scope}\label{implementation-and-formal-scope}

The Python module \nolinkurl{code/mod_conditional_density_lift_core.py}
implements the numerical square-root lift and trace distance. Its
numerical function accepts supplied vectors; it does not certify their
optimality or perform the successive coordinate selector. The
linear-program examples use floating-point optimization and cannot serve
as exact certificates merely because a solver reports success. The
explicit unverified-override option is outside the mathematical
definition.

An optional zero-obstruction certificate is bound to the supplied
cochain and checks its coboundary equality over the exact rational
values represented by the finite binary inputs. A numerical
near-equality does not certify an exact zero class. The numerical lift
refuses inputs whose total mass cannot be stored as a finite
floating-point number, rather than returning a clipped mass.

The module also contains exact integer/rational checks for normalized
absolute weights, the Cauchy inequality, complementary slackness and
rational decision comparisons. \nolinkurl{lean4/Xi.lean} formalizes
corresponding discrete statements. The real rank-one matrix
construction, compactness argument and square-root bound above are prose
proofs, not results of the discrete Lean development. The supplied
census lists the declarations audited by the pinned compiler.

\subsection{7. Limitations}\label{limitations}

The statistic depends on a selected optimal pair and a coordinate
convention. It discards total residual mass and cannot replace the
quotient residual as a measure of that mass. Its definition at zero is
separate from the density formula. A small statistic does not imply
feasibility, convergence, or preservation of constraints. The finite
matrix encoding does not derive quantum mechanics or any law of physical
measurement.

\subsection{References}\label{references}

\begin{enumerate}
\def\labelenumi{\arabic{enumi}.}
\tightlist
\item
  S. Boyd and L. Vandenberghe, \emph{Convex Optimization}, Cambridge
  University Press, 2004, Chapters 4--5.
  \href{https://web.stanford.edu/~boyd/cvxbook/}{Author-hosted book}.
\item
  J. Watrous, \emph{The Theory of Quantum Information}, Cambridge
  University Press, 2018, Chapter 3.
  \href{https://cs.uwaterloo.ca/~watrous/TQI/}{Author-hosted text and
  chapters}.
\end{enumerate}

\end{document}

```

## `atlas/archive/070_pea/110_conditional_density_lift_and_dual_witness_xi_functional/_support/doi_assignment_2026_10_23_23604860/before/density_lift.zip.sha256`

- original: `atlas/archive/070_pea/110_conditional_density_lift_and_dual_witness_xi_functional/_support/doi_assignment_2026_10_23_23604860/before/density_lift.zip.sha256`
- sha256: `d3c225d0ac5f5dea09753b6ea98b5df17efb2e46cb32731c9ba35f165259d3ae`
- words: 2
- also_byte_identical:
  - `atlas/archive/090_finite_obstruction_calculus/080_conditional_density_lift_and_dual_witness_xi_functional/_support/doi_assignment_2026_10_23_23604860/before/density_lift.zip.sha256`

```text
8b9776a56b333adab93be4d125b81f73d2617d550999d81216a5c4cc13947d3a  density_lift.zip

```

## `atlas/archive/070_pea/110_conditional_density_lift_and_dual_witness_xi_functional/_support/doi_assignment_2026_10_23_23604860/before/density_lift_change_log.md`

- original: `atlas/archive/070_pea/110_conditional_density_lift_and_dual_witness_xi_functional/_support/doi_assignment_2026_10_23_23604860/before/density_lift_change_log.md`
- sha256: `96fa1a3e83514693e61984ee9812bb1151f8f008b713ef1307e5d704c8d90fd3`
- words: 117
- also_byte_identical:
  - `atlas/archive/070_pea/150_operator_proposal_layer_for_finite_l1_obstruction_systems/_support/doi_assignment_2026_10_23_23604900/before/operator_proposals_change_log.md`
  - `atlas/archive/090_finite_obstruction_calculus/080_conditional_density_lift_and_dual_witness_xi_functional/_support/doi_assignment_2026_10_23_23604860/before/density_lift_change_log.md`

```markdown
# Revision history

## Version 2.0.5 — 2026-10-23

- Prepared republication metadata and reader-facing artifacts for this date.
- Retained mathematical claims, proof scope and the Lean 4.35.0 pin.
- Preserved the pre-preparation package outside the new deposit. No upload or new DOI is asserted.

## Version 2.0.4 — 2026-10-16

- Rewrote the manuscript as public mathematical exposition with explicit
  hypotheses, proofs, counterexamples and implementation boundaries.
- Removed unsupported external formal-source references and unverified
  scholarly citations from the current paper.
- Added source-bound TeX/PDF rendering, complete local declaration auditing,
  reproducibility instructions and a sealed archive of the revised sources.
- Retained previous release bytes outside the new public archive. No new
  Zenodo record or DOI is asserted.

```

## `atlas/archive/070_pea/110_conditional_density_lift_and_dual_witness_xi_functional/_support/doi_assignment_2026_10_23_23604860/before/MANIFEST.sha256`

- original: `atlas/archive/070_pea/110_conditional_density_lift_and_dual_witness_xi_functional/_support/doi_assignment_2026_10_23_23604860/before/MANIFEST.sha256`
- sha256: `f5104fcef8d9cec05b76f26440033e49fd57a028e0fa9d2b685dca8981ccb813`
- words: 74
- also_byte_identical:
  - `atlas/archive/090_finite_obstruction_calculus/080_conditional_density_lift_and_dual_witness_xi_functional/_support/doi_assignment_2026_10_23_23604860/before/MANIFEST.sha256`

```text
9e5f1b3c610b9c2da5c313bf81d577a7d1acec686bdb0384edefa6df0f90cd94  LICENSE
871dc897b5eaccc672a5200768dc0a8e9e088d25a93eac9d2415a0ac953c0bea  LICENSE-CODE
c71d239df91726fc519c6eb72d318ec65820627232b2f796219e87dcf35d0ab4  LICENSE-TOOLS
0b9ca9fd81b57bb94249b8c639089615291b4c8f6610cf786a631dad918d70da  README.md
c109aca88bc747b8578442a644adbdb6378a2bf8f42a95c14840535494898892  code/deposit_paths.py
fb5a4e8f80f2d7d1c3eeb3ca3fa90bda36f4897d6dd18918c2e326c2d1cb8fc0  code/mod_conditional_density_lift_core.py
e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855  code/tests/__init__.py
3b2b32c3f53d9cfb3cffc65872ea056b5e3dde639fe5f420f856699d5dc8d66c  code/tests/test_conditional_density_lift.py
93ff652622cc99cf697c3f3e19a0aa7ea490f230598e59226dee42128a66ae74  code/tests/test_lp_solver_integration.py
e4c2c69848e5628beadf674789d04d0060c0dbc3b200c8da9d6e225de8381034  code/tests/test_publication_boundaries.py
f5269d15270e9ddd44d9bd774d144e8dee62988b0e9308327c2e93facc410c05  code/tests/test_release_envelope.py
2da03e4dd18a865ed19dc9735ecbbc1d8d80f67c810200a6282a52326585fcab  density_lift.md
a644bbdf4cd642ae47e628145d9ca8d1a9433cea0ac2014ffa44c51d66b7fcb0  density_lift.pdf
1f8d5bb979e76a49dedbdea37ccf659806451178e691e7a02d60c3a6a3127204  density_lift.tex
96fa1a3e83514693e61984ee9812bb1151f8f008b713ef1307e5d704c8d90fd3  density_lift_change_log.md
cfa098d457614aeb6ebfc87bf64d5686926bc1a7b191de78ab950a5e31058b2e  docs/descriptions.md
7b00ced010061a83bdab0b724ea669b5f59ab5861db378814c46089a7f5cccfd  docs/keywords.md
070088778d961ca6e131d97c8145766a0eb3e9dc8c1977aad31c4f2809d1b0b6  docs/quick_start.md
3aa820a753c6801c519f798fa0e48c75f6b8613a842990666565163cd9f3ac8b  docs/references.md
0316b2c9fca467171c80922bea2d560292663f089f10d67cea365b110d332e25  lean4/Census.lean
857916859b96f8198f723ea349ff576a33c14a38abfcfafed050830138a58322  lean4/Xi.lean
e41e44a84fb1591581e28d37f3c35fff650e322d3c34babdaf8a8225e89af9d0  lean4/axiom_binding.json
1c2f51ba6aa88fe61f875f8d198cced43cfe42486664622187b6e31e439bd328  lean4/axiom_report.txt
a9d5ba2e4151f59ad0a4938c339f5adf7136048d1dd2dde21fbc2a651bbf5754  lean4/lake-manifest.json
c38eb2fed6c11fff3a3a20c3cb75b8afa57f562f9a6d9a9f2f30750c39e5731d  lean4/lakefile.lean
ca5f1f601d34c49079e38d7e7041eb0f2a9c227fbc1df0f404820069a052330c  lean4/lean-toolchain
96aa5998e7610b6e9b710e63d0adabb36f1929d6c3b5b4f8cd88a3b38c3aab10  pyproject.toml
73c80f4a54fd675b0ad3d7d3e7ea39e8ccbf61f5c5e56f879abf74c00d70e307  release_identity.json
87075f2245951433ad84d8e3df80d2bbb692eeb03be449816364b2baa2e1886d  render_binding.json
07789f9bbce7b3cbff123470b957318d638bdd8e58a7c7aa14c774502c771274  scripts/build_pdf.py
49aa40211133c471072887d6b4d86b20456af19c69af1e9c41e336041fd8d051  scripts/paper_code_wrap.lua
3dc2086cb1f07224d9e1d9d986179f06a35939333fdcb304753511e29cbdbd0b  scripts/regen_sha256sums.py
a74a1471a16e6b13d6310a88bd9fd19dead153e3f7d458b483f75cac7a5e79cd  tools/rebuild_release.py
d28818649897af1e24e5e12325941e40a7373b772224b2eb492e3ab91e5bba7f  tools/replay_lean_axiom_census.py
a8d0c1f9be1a04f95e4efdb373ad3daa17d34c1547de1a942d5dc4edb6a01425  tools/validate_release.py
a828cde689edb027b274c7df62cdef9d1d036863b486e22789482b0935cb4355  verify_deposit.py
476e7640198d13b9b0a962b33e628918dc0ad08a99e6066c3474c9bf42d3a933  zenodo_metadata.json

```

## `atlas/archive/070_pea/110_conditional_density_lift_and_dual_witness_xi_functional/_support/doi_assignment_2026_10_23_23604860/before/README.md`

- original: `atlas/archive/070_pea/110_conditional_density_lift_and_dual_witness_xi_functional/_support/doi_assignment_2026_10_23_23604860/before/README.md`
- sha256: `0b9ca9fd81b57bb94249b8c639089615291b4c8f6610cf786a631dad918d70da`
- words: 243
- also_byte_identical:
  - `atlas/archive/090_finite_obstruction_calculus/080_conditional_density_lift_and_dual_witness_xi_functional/_support/doi_assignment_2026_10_23_23604860/before/README.md`

```markdown
# Conditional density lifts and a primal–dual alignment statistic

Jeremy H. Carroll. Version 2.0.5, 2026-10-23.

Read [density_lift.md](density_lift.md) or `density_lift.pdf`. The archive is `density_lift.zip` and its
checksum sidecar is `density_lift.zip.sha256`. This is a prepared revision; no new
publication or DOI is claimed.

The real projector construction and strict primal-dual distance bound have prose proofs. Lean checks discrete integer and rational statements. Numerical vector evaluation does not establish optimality or compute the canonical selector.

## Reproduction

``​`text
python -m pip install ".[dev]"
python -m pytest code/tests -p no:cacheprovider --runxfail
python verify_deposit.py --lean --require-archive
``​`

See [the quick start](docs/quick_start.md), [description](docs/descriptions.md)
and [references](docs/references.md). The two checksum manifests cover the
complete payload. Archive verification checks the complete deterministic ZIP,
its member bytes and its external SHA-256 sidecar.

## Licenses

| Material | License |
| --- | --- |
| Manuscript, renders and documentation | CC-BY-4.0, see LICENSE |
| Reference module, mathematical tests and Lean sources | MIT, see LICENSE-CODE |
| Renderer, Lua filter and code/deposit_paths.py | Apache-2.0, see LICENSE-TOOLS |

Previous sources and identifiers are retained under `_support/history/` in the
research checkout. That directory is excluded from the new public archive.
It is not a dependency of the extracted package.

## Version lineage

The previous record is [10.5281/zenodo.20192297](https://doi.org/10.5281/zenodo.20192297), under concept
DOI [10.5281/zenodo.20192296](https://doi.org/10.5281/zenodo.20192296). These identifiers were checked
against DataCite on 2026-10-23. The prepared revision has no assigned version DOI.

For an extracted download whose ZIP remains in its parent directory, use
`python verify_deposit.py --lean --archive ../density_lift.zip`.

```

## `atlas/archive/070_pea/110_conditional_density_lift_and_dual_witness_xi_functional/_support/doi_assignment_2026_10_23_23604860/before/release_identity.json`

- original: `atlas/archive/070_pea/110_conditional_density_lift_and_dual_witness_xi_functional/_support/doi_assignment_2026_10_23_23604860/before/release_identity.json`
- sha256: `73c80f4a54fd675b0ad3d7d3e7ea39e8ccbf61f5c5e56f879abf74c00d70e307`
- words: 62
- also_byte_identical:
  - `atlas/archive/090_finite_obstruction_calculus/080_conditional_density_lift_and_dual_witness_xi_functional/_support/doi_assignment_2026_10_23_23604860/before/release_identity.json`

```json
{
  "title": "Conditional density lifts and a primal–dual alignment statistic",
  "version": "2.0.5",
  "publication_date": "2026-10-23",
  "manuscript": "density_lift.md",
  "archive": "density_lift.zip",
  "creators": [
    {
      "name": "Carroll, Jeremy H."
    }
  ],
  "upload_type": "publication",
  "publication_type": "preprint",
  "component_licenses": {
    "text": "CC-BY-4.0",
    "reference_code_tests_and_lean": "MIT",
    "renderer_lua_and_path_helper": "Apache-2.0"
  },
  "doi": null,
  "concept_doi": "10.5281/zenodo.20192296",
  "status": "prepared_revision",
  "external_deposit_performed": false,
  "prior_record_verification": {
    "record_doi": "10.5281/zenodo.20192297",
    "concept_doi": "10.5281/zenodo.20192296",
    "source": "https://api.datacite.org/dois/10.5281/zenodo.20192297",
    "verified_on": "2026-10-16"
  },
  "source_baseline_commit": "a93efbd5f432bc91f88e27d85c1ad99436147b52"
}

```

## `atlas/archive/070_pea/110_conditional_density_lift_and_dual_witness_xi_functional/_support/doi_assignment_2026_10_23_23604860/before/render_binding.json`

- original: `atlas/archive/070_pea/110_conditional_density_lift_and_dual_witness_xi_functional/_support/doi_assignment_2026_10_23_23604860/before/render_binding.json`
- sha256: `87075f2245951433ad84d8e3df80d2bbb692eeb03be449816364b2baa2e1886d`
- words: 39
- also_byte_identical:
  - `atlas/archive/090_finite_obstruction_calculus/080_conditional_density_lift_and_dual_witness_xi_functional/_support/doi_assignment_2026_10_23_23604860/before/render_binding.json`

```json
{
  "source": "density_lift.md",
  "tex": "density_lift.tex",
  "pdf": "density_lift.pdf",
  "sha256": {
    "density_lift.md": "2da03e4dd18a865ed19dc9735ecbbc1d8d80f67c810200a6282a52326585fcab",
    "density_lift.tex": "1f8d5bb979e76a49dedbdea37ccf659806451178e691e7a02d60c3a6a3127204",
    "density_lift.pdf": "a644bbdf4cd642ae47e628145d9ca8d1a9433cea0ac2014ffa44c51d66b7fcb0",
    "scripts/build_pdf.py": "07789f9bbce7b3cbff123470b957318d638bdd8e58a7c7aa14c774502c771274",
    "scripts/paper_code_wrap.lua": "49aa40211133c471072887d6b4d86b20456af19c69af1e9c41e336041fd8d051"
  },
  "pages": 3,
  "missing_glyphs": 0,
  "overfull_hbox_gt_10pt": 0,
  "pandoc": "pandoc 3.7.0.2",
  "xelatex": "MiKTeX-XeTeX 4.16 (MiKTeX 25.12)",
  "passes": 3,
  "formal_replay": "NOT_PERFORMED"
}

```

## `atlas/archive/070_pea/110_conditional_density_lift_and_dual_witness_xi_functional/_support/doi_assignment_2026_10_23_23604860/before/SHA256SUMS`

- original: `atlas/archive/070_pea/110_conditional_density_lift_and_dual_witness_xi_functional/_support/doi_assignment_2026_10_23_23604860/before/SHA256SUMS`
- sha256: `0e65415bea5d007e771f228c7b686af6e052a460069472db10239bbb0e89328e`
- words: 76
- also_byte_identical:
  - `atlas/archive/090_finite_obstruction_calculus/080_conditional_density_lift_and_dual_witness_xi_functional/_support/doi_assignment_2026_10_23_23604860/before/SHA256SUMS`

```text
9e5f1b3c610b9c2da5c313bf81d577a7d1acec686bdb0384edefa6df0f90cd94  LICENSE
871dc897b5eaccc672a5200768dc0a8e9e088d25a93eac9d2415a0ac953c0bea  LICENSE-CODE
c71d239df91726fc519c6eb72d318ec65820627232b2f796219e87dcf35d0ab4  LICENSE-TOOLS
f5104fcef8d9cec05b76f26440033e49fd57a028e0fa9d2b685dca8981ccb813  MANIFEST.sha256
0b9ca9fd81b57bb94249b8c639089615291b4c8f6610cf786a631dad918d70da  README.md
c109aca88bc747b8578442a644adbdb6378a2bf8f42a95c14840535494898892  code/deposit_paths.py
fb5a4e8f80f2d7d1c3eeb3ca3fa90bda36f4897d6dd18918c2e326c2d1cb8fc0  code/mod_conditional_density_lift_core.py
e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855  code/tests/__init__.py
3b2b32c3f53d9cfb3cffc65872ea056b5e3dde639fe5f420f856699d5dc8d66c  code/tests/test_conditional_density_lift.py
93ff652622cc99cf697c3f3e19a0aa7ea490f230598e59226dee42128a66ae74  code/tests/test_lp_solver_integration.py
e4c2c69848e5628beadf674789d04d0060c0dbc3b200c8da9d6e225de8381034  code/tests/test_publication_boundaries.py
f5269d15270e9ddd44d9bd774d144e8dee62988b0e9308327c2e93facc410c05  code/tests/test_release_envelope.py
2da03e4dd18a865ed19dc9735ecbbc1d8d80f67c810200a6282a52326585fcab  density_lift.md
a644bbdf4cd642ae47e628145d9ca8d1a9433cea0ac2014ffa44c51d66b7fcb0  density_lift.pdf
1f8d5bb979e76a49dedbdea37ccf659806451178e691e7a02d60c3a6a3127204  density_lift.tex
96fa1a3e83514693e61984ee9812bb1151f8f008b713ef1307e5d704c8d90fd3  density_lift_change_log.md
cfa098d457614aeb6ebfc87bf64d5686926bc1a7b191de78ab950a5e31058b2e  docs/descriptions.md
7b00ced010061a83bdab0b724ea669b5f59ab5861db378814c46089a7f5cccfd  docs/keywords.md
070088778d961ca6e131d97c8145766a0eb3e9dc8c1977aad31c4f2809d1b0b6  docs/quick_start.md
3aa820a753c6801c519f798fa0e48c75f6b8613a842990666565163cd9f3ac8b  docs/references.md
0316b2c9fca467171c80922bea2d560292663f089f10d67cea365b110d332e25  lean4/Census.lean
857916859b96f8198f723ea349ff576a33c14a38abfcfafed050830138a58322  lean4/Xi.lean
e41e44a84fb1591581e28d37f3c35fff650e322d3c34babdaf8a8225e89af9d0  lean4/axiom_binding.json
1c2f51ba6aa88fe61f875f8d198cced43cfe42486664622187b6e31e439bd328  lean4/axiom_report.txt
a9d5ba2e4151f59ad0a4938c339f5adf7136048d1dd2dde21fbc2a651bbf5754  lean4/lake-manifest.json
c38eb2fed6c11fff3a3a20c3cb75b8afa57f562f9a6d9a9f2f30750c39e5731d  lean4/lakefile.lean
ca5f1f601d34c49079e38d7e7041eb0f2a9c227fbc1df0f404820069a052330c  lean4/lean-toolchain
96aa5998e7610b6e9b710e63d0adabb36f1929d6c3b5b4f8cd88a3b38c3aab10  pyproject.toml
73c80f4a54fd675b0ad3d7d3e7ea39e8ccbf61f5c5e56f879abf74c00d70e307  release_identity.json
87075f2245951433ad84d8e3df80d2bbb692eeb03be449816364b2baa2e1886d  render_binding.json
07789f9bbce7b3cbff123470b957318d638bdd8e58a7c7aa14c774502c771274  scripts/build_pdf.py
49aa40211133c471072887d6b4d86b20456af19c69af1e9c41e336041fd8d051  scripts/paper_code_wrap.lua
3dc2086cb1f07224d9e1d9d986179f06a35939333fdcb304753511e29cbdbd0b  scripts/regen_sha256sums.py
a74a1471a16e6b13d6310a88bd9fd19dead153e3f7d458b483f75cac7a5e79cd  tools/rebuild_release.py
d28818649897af1e24e5e12325941e40a7373b772224b2eb492e3ab91e5bba7f  tools/replay_lean_axiom_census.py
a8d0c1f9be1a04f95e4efdb373ad3daa17d34c1547de1a942d5dc4edb6a01425  tools/validate_release.py
a828cde689edb027b274c7df62cdef9d1d036863b486e22789482b0935cb4355  verify_deposit.py
476e7640198d13b9b0a962b33e628918dc0ad08a99e6066c3474c9bf42d3a933  zenodo_metadata.json

```

## `atlas/archive/070_pea/110_conditional_density_lift_and_dual_witness_xi_functional/_support/doi_assignment_2026_10_23_23604860/before/zenodo_metadata.json`

- original: `atlas/archive/070_pea/110_conditional_density_lift_and_dual_witness_xi_functional/_support/doi_assignment_2026_10_23_23604860/before/zenodo_metadata.json`
- sha256: `476e7640198d13b9b0a962b33e628918dc0ad08a99e6066c3474c9bf42d3a933`
- words: 283
- also_byte_identical:
  - `atlas/archive/090_finite_obstruction_calculus/080_conditional_density_lift_and_dual_witness_xi_functional/_support/doi_assignment_2026_10_23_23604860/before/zenodo_metadata.json`

```json
{
  "title": "Conditional density lifts and a primal–dual alignment statistic",
  "upload_type": "publication",
  "publication_type": "preprint",
  "creators": [
    {
      "name": "Carroll, Jeremy H."
    }
  ],
  "publication_date": "2026-10-23",
  "version": "2.0.5",
  "language": "eng",
  "access_right": "open",
  "license": "cc-by-4.0",
  "description": "A nonzero real vector can be mapped to a unit vector by taking signed square\nroots of its normalized absolute coordinates. The associated rank-one projector\nretains relative magnitudes and signs while forgetting total mass and common\nsign. We apply this construction to an optimal residual and an optimal dual\nwitness for a finite-dimensional minimum-distance problem in the sum norm.\nTheir trace distance defines an alignment statistic. Complementary slackness\ngives a strict upper bound below one for every optimal pair, and characterizes\nthe zero-distance case. Successive coordinate minimization selects a unique\npair once a coordinate order is fixed. The construction is undefined at a zero\nresidual; a separate convention assigns the statistic the value zero there.\nWe give proofs, an explicit example, and a selection policy that uses the\nstatistic only after primary residual comparisons. The accompanying numerical\nimplementation and discrete Lean results have distinct, stated scopes.\n\nThe real projector construction and strict primal-dual distance bound have prose proofs. Lean checks discrete integer and rational statements. Numerical vector evaluation does not establish optimality or compute the canonical selector.",
  "keywords": [
    "primal-dual optimization",
    "trace distance",
    "signed square-root map",
    "finite-dimensional quotient norm"
  ],
  "notes": "Manuscript and documentation: CC-BY-4.0. Reference software and tests: MIT. Renderer, Lua filter and path helper: Apache-2.0. Prepared revision; not an assertion of a new deposit or DOI.",
  "related_identifiers": [
    {
      "identifier": "https://web.stanford.edu/~boyd/cvxbook/",
      "relation": "cites",
      "resource_type": "publication-book",
      "scheme": "url"
    },
    {
      "identifier": "https://cs.uwaterloo.ca/~watrous/TQI/",
      "relation": "cites",
      "resource_type": "publication-book",
      "scheme": "url"
    },
    {
      "identifier": "10.5281/zenodo.20192296",
      "relation": "isVersionOf",
      "resource_type": "publication-preprint",
      "scheme": "doi"
    },
    {
      "identifier": "10.5281/zenodo.20192297",
      "relation": "isNewVersionOf",
      "resource_type": "publication-preprint",
      "scheme": "doi"
    }
  ]
}

```

## `atlas/archive/070_pea/110_conditional_density_lift_and_dual_witness_xi_functional/_support/doi_assignment_2026_10_23_23604860/before/docs/descriptions.md`

- original: `atlas/archive/070_pea/110_conditional_density_lift_and_dual_witness_xi_functional/_support/doi_assignment_2026_10_23_23604860/before/docs/descriptions.md`
- sha256: `cfa098d457614aeb6ebfc87bf64d5686926bc1a7b191de78ab950a5e31058b2e`
- words: 397
- also_byte_identical:
  - `atlas/archive/090_finite_obstruction_calculus/080_conditional_density_lift_and_dual_witness_xi_functional/_support/doi_assignment_2026_10_23_23604860/before/docs/descriptions.md`

```markdown
# Conditional density lifts and a primal–dual alignment statistic

Subtitle: A finite mathematical construction with explicit evidence boundaries

## Abstract

A nonzero real vector can be mapped to a unit vector by taking signed square
roots of its normalized absolute coordinates. The associated rank-one projector
retains relative magnitudes and signs while forgetting total mass and common
sign. We apply this construction to an optimal residual and an optimal dual
witness for a finite-dimensional minimum-distance problem in the sum norm.
Their trace distance defines an alignment statistic. Complementary slackness
gives a strict upper bound below one for every optimal pair, and characterizes
the zero-distance case. Successive coordinate minimization selects a unique
pair once a coordinate order is fixed. The construction is undefined at a zero
residual; a separate convention assigns the statistic the value zero there.
We give proofs, an explicit example, and a selection policy that uses the
statistic only after primary residual comparisons. The accompanying numerical
implementation and discrete Lean results have distinct, stated scopes.

## Why This Matters

The paper distinguishes what its diagnostic inequalities measure from stronger
claims that do not follow. Explicit definitions and counterexamples make the
selection policy and its limits inspectable.

## Core Theorems

The numbered propositions and proofs in the manuscript state their domains and
hypotheses. The revision separates quotient residuals, input norms, discrete
formal lemmas and numerical evaluations rather than treating them as equivalent.

## Formal Verification and Computational Artifacts

The package includes source code, tests, a pinned standalone Lean project, an
explicit declaration census and source-bound rendered files. The quick start
gives commands for replay. Each formal result retains the scope described in the
manuscript; test outcomes do not supply a theorem beyond that scope.

## Scope Boundaries and Non-Claims

The real projector construction and strict primal-dual distance bound have prose proofs. Lean checks discrete integer and rational statements. Numerical vector evaluation does not establish optimality or compute the canonical selector.

## Reproduction

See [quick_start.md](quick_start.md) for installation, tests, the Lean census,
rendering and independent archive checks. The manuscript and documentation use
CC-BY-4.0; reference software and tests use MIT. The renderer, Lua filter and path helper
retain Apache-2.0; see the component table in README.md.

## Related Identifiers and Citations

Verified scholarly sources are listed in [references.md](references.md).
The new revision has no assigned DOI. The previous record is [10.5281/zenodo.20192297](https://doi.org/10.5281/zenodo.20192297); its verified parent is [10.5281/zenodo.20192296](https://doi.org/10.5281/zenodo.20192296). The metadata records these version relationships.

```

## `atlas/archive/070_pea/110_conditional_density_lift_and_dual_witness_xi_functional/_support/doi_assignment_2026_10_23_23604860/before/docs/quick_start.md`

- original: `atlas/archive/070_pea/110_conditional_density_lift_and_dual_witness_xi_functional/_support/doi_assignment_2026_10_23_23604860/before/docs/quick_start.md`
- sha256: `070088778d961ca6e131d97c8145766a0eb3e9dc8c1977aad31c4f2809d1b0b6`
- words: 168
- also_byte_identical:
  - `atlas/archive/090_finite_obstruction_calculus/080_conditional_density_lift_and_dual_witness_xi_functional/_support/doi_assignment_2026_10_23_23604860/before/docs/quick_start.md`

```markdown
# Reproduction

This is a prepared revision, version 2.0.5, dated 2026-10-23. No new deposit or
DOI assignment is implied. Keep `density_lift.zip` and its `.sha256` sidecar in the same download
directory, extract the ZIP there, and enter the extracted package folder.

Use Python 3.12 or later with the dependencies in `pyproject.toml`:

``​`text
python -m pip install ".[dev]"
python -m pytest code/tests -p no:cacheprovider --runxfail
python verify_deposit.py --lean --archive ../density_lift.zip
``​`

Lean is pinned in `lean4/lean-toolchain` and has no external package dependency.
Run `python tools/replay_lean_axiom_census.py --check` to replay the declaration
census. The checker compares the requested names, allowed axioms and source
hashes; it does not turn discrete lemmas into unproved real-valued statements.

Rendering requires Pandoc, XeLaTeX, Times New Roman, Consolas and Latin Modern
Math. Run `python scripts/build_pdf.py` from the package root. A source edit
invalidates its render binding and checksum manifests. After all validation,
`python tools/rebuild_release.py` refreshes the archive; use `--check` for
read-only envelope verification. Tests and builds write only excluded caches
and scratch outputs. Checksum agreement establishes byte identity.

```

## `atlas/archive/070_pea/130_constraint_level_regulation_via_multi_channel_obstruction_diagnostics/constraint_regulation.md`

- original: `atlas/archive/070_pea/130_constraint_level_regulation_via_multi_channel_obstruction_diagnostics/constraint_regulation.md`
- sha256: `e68bf550e9a6da50d05af1fd9cf82ea2ef4b9550aa5eaba3bd0b987a798ecf74`
- words: 1024

```markdown
<div align="center"># Candidate selection with residual and constraint diagnostics</div>
<div align="center">Jeremy H. Carroll</div>
<div align="center">2026-10-23</div>
<div align="center">Version 2.0.4</div>

## Abstract

We specify a finite candidate-selection rule using a quotient residual,
constraint violations, a closure residual, interface discrepancies and a
secondary alignment statistic. The quotient and closure residuals satisfy an
operator-norm inequality, so these channels are not algebraically independent.
Candidates must satisfy literal non-increase of the quotient residual and an
exact ratio ceiling before entering a two-stage tolerance ranking. A separate
inequality can screen representation-expanding proposals. We establish the
residual bound, explain the ranking rule and give counterexamples to stronger
interpretations: a ratio ceiling does not preserve constraints against deletion,
and greedy candidate selection does not establish convergence. The implementation
provides exact rational decision routines alongside a numerical interface.

## 1. Introduction

A repair proposal can improve one diagnostic while worsening another. A
selection rule must therefore state which comparisons are mandatory and which
are permitted trade-offs. The rule studied here is a finite filtering and
ranking procedure. Its acceptance conditions are definitions of a policy;
they are not theorems that selected proposals solve the underlying problem.
The geometric setup uses a finite cochain complex, while the optimization
ingredients are finite-dimensional norm minimization and ordered comparisons [1,2].

## 2. State variables and the residual inequality

Let $C^0\xrightarrow{B}C^1\xrightarrow{D}C^2$ be finite-dimensional real
coordinate spaces with $DB=0$. For a field $\omega\in C^1$, define

$$
\Phi(\omega)=\min_a\|\omega-Ba\|_1,\qquad
\Gamma(\omega)=\|D\omega\|_1.
$$

Additional channels are a nonnegative clause-violation count $S$, an interface
discrepancy

$$
J=\sum_{(i,j)}\|r_{ij}(\omega_i)-r_{ji}(\omega_j)\|_1,
$$

and a supplied alignment statistic $X\in[0,1]$. If $X$ is obtained by a
normalized residual construction, we use the separate convention $X=0$ when
$\Phi=0$. A tuple $(\Phi,S,\Gamma,J,X)$ does not by itself establish that its
entries are realized by a particular field or constraint system.

**Proposition 2.1.** For the induced sum-norm operator bound $L=\|D\|_{1\to1}$,

$$
\Gamma(\omega)\le L\Phi(\omega).
$$

**Proof.** For every $a$, $D(\omega-Ba)=D\omega$, and hence
$\|D\omega\|_1\le L\|\omega-Ba\|_1$. Minimization gives the result.
In finite dimensions $\operatorname{im}B$ is closed and the residual minimum
is attained. In particular $\Phi=0$ implies $\Gamma=0$.

Different channels can nevertheless distinguish different defects. A logical
assignment can violate a clause even when the cochain is exact. A directed cycle
without faces has $\Gamma=0$ for every field but can have $\Phi>0$. On a filled
directed triangle,

$$
\Phi(\omega)=|\omega_1+\omega_2+\omega_3|=\Gamma(\omega).
$$

The lower bound is the triangle inequality for every representative; a potential
can move the whole cycle sum onto a single edge, attaining it. These examples
show distinct diagnostic roles, rather than complete independence.

## 3. Admissible candidates

For abstract nonnegative diagnostic pairs define

$$
R(\Phi,\Gamma)=
\begin{cases}
\Gamma/\Phi,&\Phi>0,\\
0,&\Phi=\Gamma=0,\\
+\infty,&\Phi=0<\Gamma.
\end{cases}
$$

The last case is incompatible with a realized field in the fixed complex above.
It is retained to reject inconsistent supplied data. Likewise $\Phi=0<X$ is
rejected under the stated alignment convention.

Fix $R_{\max}>0$. A candidate with primed diagnostics must satisfy

$$
\Phi'\le\Phi,\qquad R(\Phi',\Gamma')\le R_{\max}.
$$

These are literal comparisons. The ranking tolerance introduced below does not
relax them. For positive $\Phi'$ the ratio comparison can be evaluated exactly
as $\Gamma'\le R_{\max}\Phi'$ without division.

**Counterexample 3.1: deletion.** Removing one edge and the incident face of a
filled triangle leaves a path. Every field on that path is exact and there are
no face residuals. Both diagnostics become zero and the ratio test passes.
Consequently this ratio condition does not detect constraint deletion. Any
required preservation of the carrier, clauses or interfaces is a separate
condition on the proposed transformation.

For a candidate that expands a representation, an optional additional condition is

$$
(\Phi-\Phi')+\frac12(S-S')>c_{\mathrm{dim}},
$$

where $c_{\mathrm{dim}}\ge0$ is a specified dimension penalty. This is another
policy condition, not a consequence of the residual inequality.

## 4. Global tolerance ranking

Let $A$ be a finite, nonempty set of candidates that passed the required checks.
For candidate $o$, let its nonnegative execution cost be $c_o$ and define

$$
F_o=\Phi_o+\tfrac12S_o+\tfrac15\Gamma_o+\tfrac1{10}J_o+c_o.
$$

The coefficients are specified choices. No mathematical optimality of these
particular weights is asserted. For a tolerance $\epsilon>0$ form

$$
F_{\min}=\min_{o\in A}F_o,\qquad
C=\{o\in A:F_o\le F_{\min}+\epsilon\},
$$

$$
X_{\min}=\min_{o\in C}X_o,\qquad
T=\{o\in C:X_o\le X_{\min}+\epsilon\}.
$$

Select the lexicographically smallest $(F_o,X_o,\operatorname{name}(o))$
among candidates in $T$, using a fixed ordering of names. This is a global
set-based rule. Pairwise approximate equality is not used as a comparator.
Identical records can share a name; distinct selected transformations require
distinct names or another declared final ordering.

**Proposition 4.1.** The selected candidate has $F_o\le F_{\min}+\epsilon$
and $X_o\le X_{\min}+\epsilon$. It need not minimize either coordinate exactly.

**Proof.** Both bands contain a minimizer and are nonempty. The final choice is
made within $T\subseteq C$, so both inequalities follow from membership.

For example, with $\epsilon=1/10$, scores and alignment values $(0,1/2)$ and
$(1/20,0)$ both enter the score band, but only the second enters the alignment
band. It is selected although its score is larger. This is the intended
tolerance rule. It does not permit the primary residual to increase, because
the admission comparison was applied before ranking.

## 5. Implementation and formal verification

The exact rational methods of `code/mod_constraint_regulation_core.py` implement
signature validation, the cross-multiplied ratio comparison, the expansion
condition and the global ranking rule. They reject malformed rational inputs.
The numerical interface uses floating-point diagnostics and rejects nonfinite
states or scores. Numerical evaluations are not exact proofs about the field
from which those diagnostics are said to originate.

`lean4/Regulate.lean` verifies rational comparison statements, selected ranking
cases and classifications of rejected candidates. It does not construct a
general cochain complex or prove Proposition 2.1; that proposition has the prose
proof in Section 2. The bundled census records the checked declaration set.
Tests exercise the reference implementation, including invalid inputs and the
constraint-deletion limitation.

## 6. Limitations and discussion

Selection uses a finite supplied candidate set. It does not establish that this
set contains a feasible repair. The policy does not certify the diagnostic
computation, preserve constraints against deletion or guarantee termination.
Even literal non-increase of a real residual allows repeated equal-score steps
and does not imply finite termination. Applications needing an absolute closure
bound must specify one separately from the ratio ceiling.

## References

1. S. Boyd and L. Vandenberghe, *Convex Optimization*, Cambridge University Press,
   2004. [Author-hosted book](https://web.stanford.edu/~boyd/cvxbook/).
2. A. Hatcher, *Algebraic Topology*, Cambridge University Press, 2002, Sections
   2.1 and 3.1. [Author-hosted book](https://pi.math.cornell.edu/~hatcher/AT/ATpage.html).

```

## `atlas/archive/070_pea/130_constraint_level_regulation_via_multi_channel_obstruction_diagnostics/constraint_regulation.tex`

- original: `atlas/archive/070_pea/130_constraint_level_regulation_via_multi_channel_obstruction_diagnostics/constraint_regulation.tex`
- sha256: `b72f04bca81dd671abe4a0f5c486b167f4f1cffd5655f062170a762df13e3288`
- words: 1158

```tex
% manuscript-sha256: e68bf550e9a6da50d05af1fd9cf82ea2ef4b9550aa5eaba3bd0b987a798ecf74
% Options for packages loaded elsewhere
\PassOptionsToPackage{unicode}{hyperref}
\PassOptionsToPackage{hyphens}{url}
\documentclass[
]{article}
\usepackage{xcolor}
\usepackage[margin=1in]{geometry}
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
  \setmainfont[]{Times New Roman}
  \setmonofont[]{Consolas}
  \setmathfont[]{Latin Modern Math}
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
\setlength{\emergencystretch}{3em} % prevent overfull lines
\providecommand{\tightlist}{%
  \setlength{\itemsep}{0pt}\setlength{\parskip}{0pt}}
\usepackage{bookmark}
\IfFileExists{xurl.sty}{\usepackage{xurl}}{} % add URL line breaks if available
\urlstyle{same}
\hypersetup{
  hidelinks,
  pdfcreator={LaTeX via pandoc}}

\author{}
\date{}

\allowdisplaybreaks
\begin{document}

\begin{center}
{\LARGE\bfseries Candidate selection with residual and constraint diagnostics\par}
Jeremy H. Carroll\par
2026-10-23\par
Version 2.0.4\par
\end{center}

\subsection{Abstract}\label{abstract}

We specify a finite candidate-selection rule using a quotient residual,
constraint violations, a closure residual, interface discrepancies and a
secondary alignment statistic. The quotient and closure residuals
satisfy an operator-norm inequality, so these channels are not
algebraically independent. Candidates must satisfy literal non-increase
of the quotient residual and an exact ratio ceiling before entering a
two-stage tolerance ranking. A separate inequality can screen
representation-expanding proposals. We establish the residual bound,
explain the ranking rule and give counterexamples to stronger
interpretations: a ratio ceiling does not preserve constraints against
deletion, and greedy candidate selection does not establish convergence.
The implementation provides exact rational decision routines alongside a
numerical interface.

\subsection{1. Introduction}\label{introduction}

A repair proposal can improve one diagnostic while worsening another. A
selection rule must therefore state which comparisons are mandatory and
which are permitted trade-offs. The rule studied here is a finite
filtering and ranking procedure. Its acceptance conditions are
definitions of a policy; they are not theorems that selected proposals
solve the underlying problem. The geometric setup uses a finite cochain
complex, while the optimization ingredients are finite-dimensional norm
minimization and ordered comparisons {[}1,2{]}.

\subsection{2. State variables and the residual
inequality}\label{state-variables-and-the-residual-inequality}

Let \(C^0\xrightarrow{B}C^1\xrightarrow{D}C^2\) be finite-dimensional
real coordinate spaces with \(DB=0\). For a field \(\omega\in C^1\),
define

\[
\Phi(\omega)=\min_a\|\omega-Ba\|_1,\qquad
\Gamma(\omega)=\|D\omega\|_1.
\]

Additional channels are a nonnegative clause-violation count \(S\), an
interface discrepancy

\[
J=\sum_{(i,j)}\|r_{ij}(\omega_i)-r_{ji}(\omega_j)\|_1,
\]

and a supplied alignment statistic \(X\in[0,1]\). If \(X\) is obtained
by a normalized residual construction, we use the separate convention
\(X=0\) when \(\Phi=0\). A tuple \((\Phi,S,\Gamma,J,X)\) does not by
itself establish that its entries are realized by a particular field or
constraint system.

\textbf{Proposition 2.1.} For the induced sum-norm operator bound
\(L=\|D\|_{1\to1}\),

\[
\Gamma(\omega)\le L\Phi(\omega).
\]

\textbf{Proof.} For every \(a\), \(D(\omega-Ba)=D\omega\), and hence
\(\|D\omega\|_1\le L\|\omega-Ba\|_1\). Minimization gives the result. In
finite dimensions \(\operatorname{im}B\) is closed and the residual
minimum is attained. In particular \(\Phi=0\) implies \(\Gamma=0\).

Different channels can nevertheless distinguish different defects. A
logical assignment can violate a clause even when the cochain is exact.
A directed cycle without faces has \(\Gamma=0\) for every field but can
have \(\Phi>0\). On a filled directed triangle,

\[
\Phi(\omega)=|\omega_1+\omega_2+\omega_3|=\Gamma(\omega).
\]

The lower bound is the triangle inequality for every representative; a
potential can move the whole cycle sum onto a single edge, attaining it.
These examples show distinct diagnostic roles, rather than complete
independence.

\subsection{3. Admissible candidates}\label{admissible-candidates}

For abstract nonnegative diagnostic pairs define

\[
R(\Phi,\Gamma)=
\begin{cases}
\Gamma/\Phi,&\Phi>0,\\
0,&\Phi=\Gamma=0,\\
+\infty,&\Phi=0<\Gamma.
\end{cases}
\]

The last case is incompatible with a realized field in the fixed complex
above. It is retained to reject inconsistent supplied data. Likewise
\(\Phi=0<X\) is rejected under the stated alignment convention.

Fix \(R_{\max}>0\). A candidate with primed diagnostics must satisfy

\[
\Phi'\le\Phi,\qquad R(\Phi',\Gamma')\le R_{\max}.
\]

These are literal comparisons. The ranking tolerance introduced below
does not relax them. For positive \(\Phi'\) the ratio comparison can be
evaluated exactly as \(\Gamma'\le R_{\max}\Phi'\) without division.

\textbf{Counterexample 3.1: deletion.} Removing one edge and the
incident face of a filled triangle leaves a path. Every field on that
path is exact and there are no face residuals. Both diagnostics become
zero and the ratio test passes. Consequently this ratio condition does
not detect constraint deletion. Any required preservation of the
carrier, clauses or interfaces is a separate condition on the proposed
transformation.

For a candidate that expands a representation, an optional additional
condition is

\[
(\Phi-\Phi')+\frac12(S-S')>c_{\mathrm{dim}},
\]

where \(c_{\mathrm{dim}}\ge0\) is a specified dimension penalty. This is
another policy condition, not a consequence of the residual inequality.

\subsection{4. Global tolerance ranking}\label{global-tolerance-ranking}

Let \(A\) be a finite, nonempty set of candidates that passed the
required checks. For candidate \(o\), let its nonnegative execution cost
be \(c_o\) and define

\[
F_o=\Phi_o+\tfrac12S_o+\tfrac15\Gamma_o+\tfrac1{10}J_o+c_o.
\]

The coefficients are specified choices. No mathematical optimality of
these particular weights is asserted. For a tolerance \(\epsilon>0\)
form

\[
F_{\min}=\min_{o\in A}F_o,\qquad
C=\{o\in A:F_o\le F_{\min}+\epsilon\},
\]

\[
X_{\min}=\min_{o\in C}X_o,\qquad
T=\{o\in C:X_o\le X_{\min}+\epsilon\}.
\]

Select the lexicographically smallest
\((F_o,X_o,\operatorname{name}(o))\) among candidates in \(T\), using a
fixed ordering of names. This is a global set-based rule. Pairwise
approximate equality is not used as a comparator. Identical records can
share a name; distinct selected transformations require distinct names
or another declared final ordering.

\textbf{Proposition 4.1.} The selected candidate has
\(F_o\le F_{\min}+\epsilon\) and \(X_o\le X_{\min}+\epsilon\). It need
not minimize either coordinate exactly.

\textbf{Proof.} Both bands contain a minimizer and are nonempty. The
final choice is made within \(T\subseteq C\), so both inequalities
follow from membership.

For example, with \(\epsilon=1/10\), scores and alignment values
\((0,1/2)\) and \((1/20,0)\) both enter the score band, but only the
second enters the alignment band. It is selected although its score is
larger. This is the intended tolerance rule. It does not permit the
primary residual to increase, because the admission comparison was
applied before ranking.

\subsection{5. Implementation and formal
verification}\label{implementation-and-formal-verification}

The exact rational methods of
\nolinkurl{code/mod_constraint_regulation_core.py} implement signature
validation, the cross-multiplied ratio comparison, the expansion
condition and the global ranking rule. They reject malformed rational
inputs. The numerical interface uses floating-point diagnostics and
rejects nonfinite states or scores. Numerical evaluations are not exact
proofs about the field from which those diagnostics are said to
originate.

\nolinkurl{lean4/Regulate.lean} verifies rational comparison statements,
selected ranking cases and classifications of rejected candidates. It
does not construct a general cochain complex or prove Proposition 2.1;
that proposition has the prose proof in Section 2. The bundled census
records the checked declaration set. Tests exercise the reference
implementation, including invalid inputs and the constraint-deletion
limitation.

\subsection{6. Limitations and
discussion}\label{limitations-and-discussion}

Selection uses a finite supplied candidate set. It does not establish
that this set contains a feasible repair. The policy does not certify
the diagnostic computation, preserve constraints against deletion or
guarantee termination. Even literal non-increase of a real residual
allows repeated equal-score steps and does not imply finite termination.
Applications needing an absolute closure bound must specify one
separately from the ratio ceiling.

\subsection{References}\label{references}

\begin{enumerate}
\def\labelenumi{\arabic{enumi}.}
\tightlist
\item
  S. Boyd and L. Vandenberghe, \emph{Convex Optimization}, Cambridge
  University Press,

  \begin{enumerate}
  \def\labelenumii{\arabic{enumii}.}
  \setcounter{enumii}{2003}
  \tightlist
  \item
    \href{https://web.stanford.edu/~boyd/cvxbook/}{Author-hosted book}.
  \end{enumerate}
\item
  A. Hatcher, \emph{Algebraic Topology}, Cambridge University Press,
  2002, Sections 2.1 and 3.1.
  \href{https://pi.math.cornell.edu/~hatcher/AT/ATpage.html}{Author-hosted
  book}.
\end{enumerate}

\end{document}

```

## `atlas/archive/070_pea/130_constraint_level_regulation_via_multi_channel_obstruction_diagnostics/constraint_regulation.zip.sha256`

- original: `atlas/archive/070_pea/130_constraint_level_regulation_via_multi_channel_obstruction_diagnostics/constraint_regulation.zip.sha256`
- sha256: `2b18596ff073f27f2ec68a45823ef663ba2be618b0714d4fdbb7a71489773702`
- words: 2

```text
edfc58105030549b4efcea9a7fc7653c08507bcd5e677fa21f99a332f896a11b  constraint_regulation.zip

```

## `atlas/archive/070_pea/130_constraint_level_regulation_via_multi_channel_obstruction_diagnostics/constraint_regulation_change_log.md`

- original: `atlas/archive/070_pea/130_constraint_level_regulation_via_multi_channel_obstruction_diagnostics/constraint_regulation_change_log.md`
- sha256: `3c74d179ed6c3929023da61dec9a4fba853a3d3c3f4bd5975166944b9eab58fb`
- words: 117

```markdown
# Revision history

## Version 2.0.4 — 2026-10-23

- Prepared republication metadata and reader-facing artifacts for this date.
- Retained mathematical claims, proof scope and the Lean 4.35.0 pin.
- Preserved the pre-preparation package outside the new deposit. No upload or new DOI is asserted.

## Version 2.0.3 — 2026-10-16

- Rewrote the manuscript as public mathematical exposition with explicit
  hypotheses, proofs, counterexamples and implementation boundaries.
- Removed unsupported external formal-source references and unverified
  scholarly citations from the current paper.
- Added source-bound TeX/PDF rendering, complete local declaration auditing,
  reproducibility instructions and a sealed archive of the revised sources.
- Retained previous release bytes outside the new public archive. No new
  Zenodo record or DOI is asserted.

```

## `atlas/archive/070_pea/130_constraint_level_regulation_via_multi_channel_obstruction_diagnostics/MANIFEST.sha256`

- original: `atlas/archive/070_pea/130_constraint_level_regulation_via_multi_channel_obstruction_diagnostics/MANIFEST.sha256`
- sha256: `66b421562b7b40c6c8787470d9879592f109913adf5e20b5c3c9bba603d7876f`
- words: 70

```text
9e5f1b3c610b9c2da5c313bf81d577a7d1acec686bdb0384edefa6df0f90cd94  LICENSE
871dc897b5eaccc672a5200768dc0a8e9e088d25a93eac9d2415a0ac953c0bea  LICENSE-CODE
c71d239df91726fc519c6eb72d318ec65820627232b2f796219e87dcf35d0ab4  LICENSE-TOOLS
dbf8af3f0a656ed7555b59a3da47907800d07241da2d873be978e3f57322cebd  README.md
c109aca88bc747b8578442a644adbdb6378a2bf8f42a95c14840535494898892  code/deposit_paths.py
e7923b30f4f432393ab7d42187c36d359d9fe1b500d36018726602feeeac92ce  code/mod_constraint_regulation_core.py
e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855  code/tests/__init__.py
f5e544cfbd39e820c76d71e3c0e5ff61011faec72d78ed84b8f8ca27485ed728  code/tests/test_constraint_regulation.py
f5269d15270e9ddd44d9bd774d144e8dee62988b0e9308327c2e93facc410c05  code/tests/test_release_envelope.py
e68bf550e9a6da50d05af1fd9cf82ea2ef4b9550aa5eaba3bd0b987a798ecf74  constraint_regulation.md
819a30734f24b27a8867c09433f2ee55170d29dac3bd87b6049cb508166ac9ad  constraint_regulation.pdf
b72f04bca81dd671abe4a0f5c486b167f4f1cffd5655f062170a762df13e3288  constraint_regulation.tex
3c74d179ed6c3929023da61dec9a4fba853a3d3c3f4bd5975166944b9eab58fb  constraint_regulation_change_log.md
95495a6ba6af32a9cebcb88e76d79eae251ca1918dad8d679d483baa1525898b  docs/descriptions.md
c9ea098becac0e5ce8972cad6c609ea6f39bdba070c562353fed059ef810d571  docs/keywords.md
5088b3edf796ef5710b41f81de3902da59e6a951277f2677f102b9fb04dc511f  docs/quick_start.md
13bad4faeb36eb290bef5349ab9240d21f3d9c6e5d4ed81e0238a6cce5d1f0dc  docs/references.md
90668e8e1806794e2f4c1b84a8c5fe90384f6ea5107f4723b86fa6b0827a47e3  lean4/Census.lean
ae143c0e9942f083c10cb45fb511fdd0f434bbae40574d6b0f53647b71979aec  lean4/Regulate.lean
e10d9a6abfaaaf1fc45a76e62455255f9a614cc0144318432a9f0b7f8f2aa7d1  lean4/axiom_binding.json
0b9ac6642e12d3cbd59096ed5b6eb3b5535f2342b49c71a7cfa6a27948634e2b  lean4/axiom_report.txt
50ede3eccbb9257dab3adb58b55edc724bdc6d23adf513c9d54811dccaa52203  lean4/lake-manifest.json
b64bf7319eab14740e095aea35e56350083f2d26ce826522ad648f77e5d9f5b9  lean4/lakefile.lean
ca5f1f601d34c49079e38d7e7041eb0f2a9c227fbc1df0f404820069a052330c  lean4/lean-toolchain
5ac49b73ba08f55549945d2139d1b5f71e33c9490723a171e3947298d4c5503c  pyproject.toml
cafe5efb948c7d98d7539d709fcef58101ad3394601a087774808259c5fd6226  release_identity.json
2c29c0d8ff3e5e1c3f81a23e955cabf7781fcbfe1b946f74daf4b6680cfd9890  render_binding.json
bf9eab5388de77777b2a77043689c9c28de08c30966e4c0d9d8a0b82e8c3b122  scripts/build_pdf.py
49aa40211133c471072887d6b4d86b20456af19c69af1e9c41e336041fd8d051  scripts/paper_code_wrap.lua
e504a9764c6a2ecf86f327a5ef36afd332f94a3fb21a61c1d27f19cad2e56f62  scripts/regen_sha256sums.py
ca85917619d6016ba8a849ca0b4f1a8e93a6e6f2d7df50bfd18c60afd9893078  tools/rebuild_release.py
d28818649897af1e24e5e12325941e40a7373b772224b2eb492e3ab91e5bba7f  tools/replay_lean_axiom_census.py
a8d0c1f9be1a04f95e4efdb373ad3daa17d34c1547de1a942d5dc4edb6a01425  tools/validate_release.py
c2bea912ffe005276c7cba1d2ae2712a925073395cd1b1530e1a213ef3cb7b32  verify_deposit.py
8e819238bb222181352e3ee6dfa6fb0d3e3600bebcac3e570bcd7520c6178b5a  zenodo_metadata.json

```

## `atlas/archive/070_pea/130_constraint_level_regulation_via_multi_channel_obstruction_diagnostics/pyproject.toml`

- original: `atlas/archive/070_pea/130_constraint_level_regulation_via_multi_channel_obstruction_diagnostics/pyproject.toml`
- sha256: `5ac49b73ba08f55549945d2139d1b5f71e33c9490723a171e3947298d4c5503c`
- words: 61

```text
[build-system]
requires = ["setuptools>=61"]
build-backend = "setuptools.build_meta"

[project]
name = "paper-018-constraint-regulation"
version = "2.0.4"
description = "Candidate selection with residual and constraint diagnostics"
readme = "README.md"
requires-python = ">=3.12"
dependencies = ["numpy>=1.26", "scipy>=1.11"]

[project.optional-dependencies]
dev = ["pytest>=8.3,<10"]

[tool.setuptools]
package-dir = {"" = "code"}
py-modules = ["mod_constraint_regulation_core", "deposit_paths"]

[tool.pytest.ini_options]
testpaths = ["code/tests"]
pythonpath = ["code"]

[tool.ruff]
target-version = "py312"
line-length = 100

```

## `atlas/archive/070_pea/130_constraint_level_regulation_via_multi_channel_obstruction_diagnostics/README.md`

- original: `atlas/archive/070_pea/130_constraint_level_regulation_via_multi_channel_obstruction_diagnostics/README.md`
- sha256: `dbf8af3f0a656ed7555b59a3da47907800d07241da2d873be978e3f57322cebd`
- words: 240

```markdown
# Candidate selection with residual and constraint diagnostics

Jeremy H. Carroll. Version 2.0.4, 2026-10-23.

Read [constraint_regulation.md](constraint_regulation.md) or `constraint_regulation.pdf`. The archive is `constraint_regulation.zip` and its
checksum sidecar is `constraint_regulation.zip.sha256`. This is a prepared revision; no new
publication or DOI is claimed.

Selection does not establish feasibility, constraint preservation or convergence. The ratio test does not detect deletion. Lean verifies discrete comparisons; the general cochain inequality has a separate prose proof.

## Reproduction

``​`text
python -m pip install ".[dev]"
python -m pytest code/tests -p no:cacheprovider --runxfail
python verify_deposit.py --lean --require-archive
``​`

See [the quick start](docs/quick_start.md), [description](docs/descriptions.md)
and [references](docs/references.md). The two checksum manifests cover the
complete payload. Archive verification checks the complete deterministic ZIP,
its member bytes and its external SHA-256 sidecar.

## Licenses

| Material | License |
| --- | --- |
| Manuscript, renders and documentation | CC-BY-4.0, see LICENSE |
| Reference module, mathematical tests and Lean sources | MIT, see LICENSE-CODE |
| Renderer, Lua filter and code/deposit_paths.py | Apache-2.0, see LICENSE-TOOLS |

Previous sources and identifiers are retained under `_support/history/` in the
research checkout. That directory is excluded from the new public archive.
It is not a dependency of the extracted package.

## Version lineage

The previous record is [10.5281/zenodo.20214310](https://doi.org/10.5281/zenodo.20214310), under concept
DOI [10.5281/zenodo.19322638](https://doi.org/10.5281/zenodo.19322638). These identifiers were checked
against DataCite on 2026-10-23. The prepared revision has no assigned version DOI.

For an extracted download whose ZIP remains in its parent directory, use
`python verify_deposit.py --lean --archive ../constraint_regulation.zip`.

```

## `atlas/archive/070_pea/130_constraint_level_regulation_via_multi_channel_obstruction_diagnostics/release_identity.json`

- original: `atlas/archive/070_pea/130_constraint_level_regulation_via_multi_channel_obstruction_diagnostics/release_identity.json`
- sha256: `cafe5efb948c7d98d7539d709fcef58101ad3394601a087774808259c5fd6226`
- words: 61

```json
{
  "title": "Candidate selection with residual and constraint diagnostics",
  "version": "2.0.4",
  "publication_date": "2026-10-23",
  "manuscript": "constraint_regulation.md",
  "archive": "constraint_regulation.zip",
  "creators": [
    {
      "name": "Carroll, Jeremy H."
    }
  ],
  "upload_type": "publication",
  "publication_type": "preprint",
  "component_licenses": {
    "text": "CC-BY-4.0",
    "reference_code_tests_and_lean": "MIT",
    "renderer_lua_and_path_helper": "Apache-2.0"
  },
  "doi": null,
  "concept_doi": "10.5281/zenodo.19322638",
  "status": "prepared_revision",
  "external_deposit_performed": false,
  "prior_record_verification": {
    "record_doi": "10.5281/zenodo.20214310",
    "concept_doi": "10.5281/zenodo.19322638",
    "source": "https://api.datacite.org/dois/10.5281/zenodo.20214310",
    "verified_on": "2026-10-16"
  },
  "source_baseline_commit": "a93efbd5f432bc91f88e27d85c1ad99436147b52"
}

```

## `atlas/archive/070_pea/130_constraint_level_regulation_via_multi_channel_obstruction_diagnostics/render_binding.json`

- original: `atlas/archive/070_pea/130_constraint_level_regulation_via_multi_channel_obstruction_diagnostics/render_binding.json`
- sha256: `2c29c0d8ff3e5e1c3f81a23e955cabf7781fcbfe1b946f74daf4b6680cfd9890`
- words: 39

```json
{
  "source": "constraint_regulation.md",
  "tex": "constraint_regulation.tex",
  "pdf": "constraint_regulation.pdf",
  "sha256": {
    "constraint_regulation.md": "e68bf550e9a6da50d05af1fd9cf82ea2ef4b9550aa5eaba3bd0b987a798ecf74",
    "constraint_regulation.tex": "b72f04bca81dd671abe4a0f5c486b167f4f1cffd5655f062170a762df13e3288",
    "constraint_regulation.pdf": "819a30734f24b27a8867c09433f2ee55170d29dac3bd87b6049cb508166ac9ad",
    "scripts/build_pdf.py": "bf9eab5388de77777b2a77043689c9c28de08c30966e4c0d9d8a0b82e8c3b122",
    "scripts/paper_code_wrap.lua": "49aa40211133c471072887d6b4d86b20456af19c69af1e9c41e336041fd8d051"
  },
  "pages": 3,
  "missing_glyphs": 0,
  "overfull_hbox_gt_10pt": 0,
  "pandoc": "pandoc 3.7.0.2",
  "xelatex": "MiKTeX-XeTeX 4.16 (MiKTeX 25.12)",
  "passes": 3,
  "formal_replay": "NOT_PERFORMED"
}

```

## `atlas/archive/070_pea/130_constraint_level_regulation_via_multi_channel_obstruction_diagnostics/SHA256SUMS`

- original: `atlas/archive/070_pea/130_constraint_level_regulation_via_multi_channel_obstruction_diagnostics/SHA256SUMS`
- sha256: `2ae5f60c360f6892e9014f59ee14870fed1b142f8eb1ea4f58013dbf79c63b0a`
- words: 72

```text
9e5f1b3c610b9c2da5c313bf81d577a7d1acec686bdb0384edefa6df0f90cd94  LICENSE
871dc897b5eaccc672a5200768dc0a8e9e088d25a93eac9d2415a0ac953c0bea  LICENSE-CODE
c71d239df91726fc519c6eb72d318ec65820627232b2f796219e87dcf35d0ab4  LICENSE-TOOLS
66b421562b7b40c6c8787470d9879592f109913adf5e20b5c3c9bba603d7876f  MANIFEST.sha256
dbf8af3f0a656ed7555b59a3da47907800d07241da2d873be978e3f57322cebd  README.md
c109aca88bc747b8578442a644adbdb6378a2bf8f42a95c14840535494898892  code/deposit_paths.py
e7923b30f4f432393ab7d42187c36d359d9fe1b500d36018726602feeeac92ce  code/mod_constraint_regulation_core.py
e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855  code/tests/__init__.py
f5e544cfbd39e820c76d71e3c0e5ff61011faec72d78ed84b8f8ca27485ed728  code/tests/test_constraint_regulation.py
f5269d15270e9ddd44d9bd774d144e8dee62988b0e9308327c2e93facc410c05  code/tests/test_release_envelope.py
e68bf550e9a6da50d05af1fd9cf82ea2ef4b9550aa5eaba3bd0b987a798ecf74  constraint_regulation.md
819a30734f24b27a8867c09433f2ee55170d29dac3bd87b6049cb508166ac9ad  constraint_regulation.pdf
b72f04bca81dd671abe4a0f5c486b167f4f1cffd5655f062170a762df13e3288  constraint_regulation.tex
3c74d179ed6c3929023da61dec9a4fba853a3d3c3f4bd5975166944b9eab58fb  constraint_regulation_change_log.md
95495a6ba6af32a9cebcb88e76d79eae251ca1918dad8d679d483baa1525898b  docs/descriptions.md
c9ea098becac0e5ce8972cad6c609ea6f39bdba070c562353fed059ef810d571  docs/keywords.md
5088b3edf796ef5710b41f81de3902da59e6a951277f2677f102b9fb04dc511f  docs/quick_start.md
13bad4faeb36eb290bef5349ab9240d21f3d9c6e5d4ed81e0238a6cce5d1f0dc  docs/references.md
90668e8e1806794e2f4c1b84a8c5fe90384f6ea5107f4723b86fa6b0827a47e3  lean4/Census.lean
ae143c0e9942f083c10cb45fb511fdd0f434bbae40574d6b0f53647b71979aec  lean4/Regulate.lean
e10d9a6abfaaaf1fc45a76e62455255f9a614cc0144318432a9f0b7f8f2aa7d1  lean4/axiom_binding.json
0b9ac6642e12d3cbd59096ed5b6eb3b5535f2342b49c71a7cfa6a27948634e2b  lean4/axiom_report.txt
50ede3eccbb9257dab3adb58b55edc724bdc6d23adf513c9d54811dccaa52203  lean4/lake-manifest.json
b64bf7319eab14740e095aea35e56350083f2d26ce826522ad648f77e5d9f5b9  lean4/lakefile.lean
ca5f1f601d34c49079e38d7e7041eb0f2a9c227fbc1df0f404820069a052330c  lean4/lean-toolchain
5ac49b73ba08f55549945d2139d1b5f71e33c9490723a171e3947298d4c5503c  pyproject.toml
cafe5efb948c7d98d7539d709fcef58101ad3394601a087774808259c5fd6226  release_identity.json
2c29c0d8ff3e5e1c3f81a23e955cabf7781fcbfe1b946f74daf4b6680cfd9890  render_binding.json
bf9eab5388de77777b2a77043689c9c28de08c30966e4c0d9d8a0b82e8c3b122  scripts/build_pdf.py
49aa40211133c471072887d6b4d86b20456af19c69af1e9c41e336041fd8d051  scripts/paper_code_wrap.lua
e504a9764c6a2ecf86f327a5ef36afd332f94a3fb21a61c1d27f19cad2e56f62  scripts/regen_sha256sums.py
ca85917619d6016ba8a849ca0b4f1a8e93a6e6f2d7df50bfd18c60afd9893078  tools/rebuild_release.py
d28818649897af1e24e5e12325941e40a7373b772224b2eb492e3ab91e5bba7f  tools/replay_lean_axiom_census.py
a8d0c1f9be1a04f95e4efdb373ad3daa17d34c1547de1a942d5dc4edb6a01425  tools/validate_release.py
c2bea912ffe005276c7cba1d2ae2712a925073395cd1b1530e1a213ef3cb7b32  verify_deposit.py
8e819238bb222181352e3ee6dfa6fb0d3e3600bebcac3e570bcd7520c6178b5a  zenodo_metadata.json

```

## `atlas/archive/070_pea/130_constraint_level_regulation_via_multi_channel_obstruction_diagnostics/zenodo_metadata.json`

- original: `atlas/archive/070_pea/130_constraint_level_regulation_via_multi_channel_obstruction_diagnostics/zenodo_metadata.json`
- sha256: `8e819238bb222181352e3ee6dfa6fb0d3e3600bebcac3e570bcd7520c6178b5a`
- words: 242

```json
{
  "title": "Candidate selection with residual and constraint diagnostics",
  "upload_type": "publication",
  "publication_type": "preprint",
  "creators": [
    {
      "name": "Carroll, Jeremy H."
    }
  ],
  "publication_date": "2026-10-23",
  "version": "2.0.4",
  "language": "eng",
  "access_right": "open",
  "license": "cc-by-4.0",
  "description": "We specify a finite candidate-selection rule using a quotient residual,\nconstraint violations, a closure residual, interface discrepancies and a\nsecondary alignment statistic. The quotient and closure residuals satisfy an\noperator-norm inequality, so these channels are not algebraically independent.\nCandidates must satisfy literal non-increase of the quotient residual and an\nexact ratio ceiling before entering a two-stage tolerance ranking. A separate\ninequality can screen representation-expanding proposals. We establish the\nresidual bound, explain the ranking rule and give counterexamples to stronger\ninterpretations: a ratio ceiling does not preserve constraints against deletion,\nand greedy candidate selection does not establish convergence. The implementation\nprovides exact rational decision routines alongside a numerical interface.\n\nSelection does not establish feasibility, constraint preservation or convergence. The ratio test does not detect deletion. Lean verifies discrete comparisons; the general cochain inequality has a separate prose proof.",
  "keywords": [
    "candidate selection",
    "cochain residual",
    "constraint diagnostics",
    "rational comparisons"
  ],
  "notes": "Manuscript and documentation: CC-BY-4.0. Reference software and tests: MIT. Renderer, Lua filter and path helper: Apache-2.0. Prepared revision; not an assertion of a new deposit or DOI.",
  "related_identifiers": [
    {
      "identifier": "https://web.stanford.edu/~boyd/cvxbook/",
      "relation": "cites",
      "resource_type": "publication-book",
      "scheme": "url"
    },
    {
      "identifier": "https://pi.math.cornell.edu/~hatcher/AT/ATpage.html",
      "relation": "cites",
      "resource_type": "publication-book",
      "scheme": "url"
    },
    {
      "identifier": "10.5281/zenodo.19322638",
      "relation": "isVersionOf",
      "resource_type": "publication-preprint",
      "scheme": "doi"
    },
    {
      "identifier": "10.5281/zenodo.20214310",
      "relation": "isNewVersionOf",
      "resource_type": "publication-preprint",
      "scheme": "doi"
    }
  ]
}

```

## `atlas/archive/070_pea/130_constraint_level_regulation_via_multi_channel_obstruction_diagnostics/docs/descriptions.md`

- original: `atlas/archive/070_pea/130_constraint_level_regulation_via_multi_channel_obstruction_diagnostics/docs/descriptions.md`
- sha256: `95495a6ba6af32a9cebcb88e76d79eae251ca1918dad8d679d483baa1525898b`
- words: 356

```markdown
# Candidate selection with residual and constraint diagnostics

Subtitle: A finite mathematical construction with explicit evidence boundaries

## Abstract

We specify a finite candidate-selection rule using a quotient residual,
constraint violations, a closure residual, interface discrepancies and a
secondary alignment statistic. The quotient and closure residuals satisfy an
operator-norm inequality, so these channels are not algebraically independent.
Candidates must satisfy literal non-increase of the quotient residual and an
exact ratio ceiling before entering a two-stage tolerance ranking. A separate
inequality can screen representation-expanding proposals. We establish the
residual bound, explain the ranking rule and give counterexamples to stronger
interpretations: a ratio ceiling does not preserve constraints against deletion,
and greedy candidate selection does not establish convergence. The implementation
provides exact rational decision routines alongside a numerical interface.

## Why This Matters

The paper distinguishes what its diagnostic inequalities measure from stronger
claims that do not follow. Explicit definitions and counterexamples make the
selection policy and its limits inspectable.

## Core Theorems

The numbered propositions and proofs in the manuscript state their domains and
hypotheses. The revision separates quotient residuals, input norms, discrete
formal lemmas and numerical evaluations rather than treating them as equivalent.

## Formal Verification and Computational Artifacts

The package includes source code, tests, a pinned standalone Lean project, an
explicit declaration census and source-bound rendered files. The quick start
gives commands for replay. Each formal result retains the scope described in the
manuscript; test outcomes do not supply a theorem beyond that scope.

## Scope Boundaries and Non-Claims

Selection does not establish feasibility, constraint preservation or convergence. The ratio test does not detect deletion. Lean verifies discrete comparisons; the general cochain inequality has a separate prose proof.

## Reproduction

See [quick_start.md](quick_start.md) for installation, tests, the Lean census,
rendering and independent archive checks. The manuscript and documentation use
CC-BY-4.0; reference software and tests use MIT. The renderer, Lua filter and path helper
retain Apache-2.0; see the component table in README.md.

## Related Identifiers and Citations

Verified scholarly sources are listed in [references.md](references.md).
The new revision has no assigned DOI. The previous record is [10.5281/zenodo.20214310](https://doi.org/10.5281/zenodo.20214310); its verified parent is [10.5281/zenodo.19322638](https://doi.org/10.5281/zenodo.19322638). The metadata records these version relationships.

```

## `atlas/archive/070_pea/130_constraint_level_regulation_via_multi_channel_obstruction_diagnostics/docs/keywords.md`

- original: `atlas/archive/070_pea/130_constraint_level_regulation_via_multi_channel_obstruction_diagnostics/docs/keywords.md`
- sha256: `c9ea098becac0e5ce8972cad6c609ea6f39bdba070c562353fed059ef810d571`
- words: 14

```markdown
# Keywords

- candidate selection
- cochain residual
- constraint diagnostics
- rational comparisons

```

## `atlas/archive/070_pea/130_constraint_level_regulation_via_multi_channel_obstruction_diagnostics/docs/quick_start.md`

- original: `atlas/archive/070_pea/130_constraint_level_regulation_via_multi_channel_obstruction_diagnostics/docs/quick_start.md`
- sha256: `5088b3edf796ef5710b41f81de3902da59e6a951277f2677f102b9fb04dc511f`
- words: 168

```markdown
# Reproduction

This is a prepared revision, version 2.0.4, dated 2026-10-23. No new deposit or
DOI assignment is implied. Keep `constraint_regulation.zip` and its `.sha256` sidecar in the same download
directory, extract the ZIP there, and enter the extracted package folder.

Use Python 3.12 or later with the dependencies in `pyproject.toml`:

``​`text
python -m pip install ".[dev]"
python -m pytest code/tests -p no:cacheprovider --runxfail
python verify_deposit.py --lean --archive ../constraint_regulation.zip
``​`

Lean is pinned in `lean4/lean-toolchain` and has no external package dependency.
Run `python tools/replay_lean_axiom_census.py --check` to replay the declaration
census. The checker compares the requested names, allowed axioms and source
hashes; it does not turn discrete lemmas into unproved real-valued statements.

Rendering requires Pandoc, XeLaTeX, Times New Roman, Consolas and Latin Modern
Math. Run `python scripts/build_pdf.py` from the package root. A source edit
invalidates its render binding and checksum manifests. After all validation,
`python tools/rebuild_release.py` refreshes the archive; use `--check` for
read-only envelope verification. Tests and builds write only excluded caches
and scratch outputs. Checksum agreement establishes byte identity.

```

## `atlas/archive/070_pea/130_constraint_level_regulation_via_multi_channel_obstruction_diagnostics/docs/references.md`

- original: `atlas/archive/070_pea/130_constraint_level_regulation_via_multi_channel_obstruction_diagnostics/docs/references.md`
- sha256: `13bad4faeb36eb290bef5349ab9240d21f3d9c6e5d4ed81e0238a6cce5d1f0dc`
- words: 31

```markdown
# References

1. S. Boyd and L. Vandenberghe, *Convex Optimization*, Cambridge University Press,
   2004. [Author-hosted book](https://web.stanford.edu/~boyd/cvxbook/).
2. A. Hatcher, *Algebraic Topology*, Cambridge University Press, 2002, Sections
   2.1 and 3.1. [Author-hosted book](https://pi.math.cornell.edu/~hatcher/AT/ATpage.html).

```

## `atlas/archive/070_pea/130_constraint_level_regulation_via_multi_channel_obstruction_diagnostics/lean4/axiom_binding.json`

- original: `atlas/archive/070_pea/130_constraint_level_regulation_via_multi_channel_obstruction_diagnostics/lean4/axiom_binding.json`
- sha256: `e10d9a6abfaaaf1fc45a76e62455255f9a614cc0144318432a9f0b7f8f2aa7d1`
- words: 66

```json
{
  "declarations": [
    "Chan",
    "signatureOk",
    "ratioAdmits",
    "descentOk",
    "passesGuards",
    "half",
    "liftAdmitted",
    "Scored",
    "better",
    "select2",
    "allEq",
    "anyEq",
    "stripInvalid",
    "classify",
    "zero_geom_rejects_curvature",
    "zero_geom_rejects_xi",
    "separated_sat_accepts",
    "not_nonpos_of_pos",
    "not_neg_of_pos",
    "not_neg_of_nonneg",
    "ratio_infinite_rejects",
    "collapsed_pair_passes",
    "ratio_positive_rejects",
    "ratio_positive_admits",
    "descent_rejects",
    "tearing_after_descent",
    "deletion_shaped_passes",
    "lift_rejects",
    "lift_accepts",
    "outside_eps_loses",
    "lower_xi_in_score_tie",
    "name_orders_exact_tie",
    "empty_is_stalled",
    "strip_uniform",
    "any_of_uniform",
    "not_invalid_uniform",
    "not_other_uniform",
    "classify_uniform",
    "classify_all_tearing",
    "classify_all_descent",
    "classify_all_invalid",
    "mixed_stalls"
  ],
  "source_sha256": {
    "lean4/Census.lean": "90668e8e1806794e2f4c1b84a8c5fe90384f6ea5107f4723b86fa6b0827a47e3",
    "lean4/lakefile.lean": "b64bf7319eab14740e095aea35e56350083f2d26ce826522ad648f77e5d9f5b9",
    "lean4/Regulate.lean": "ae143c0e9942f083c10cb45fb511fdd0f434bbae40574d6b0f53647b71979aec",
    "lean4/lean-toolchain": "ca5f1f601d34c49079e38d7e7041eb0f2a9c227fbc1df0f404820069a052330c",
    "lean4/lake-manifest.json": "50ede3eccbb9257dab3adb58b55edc724bdc6d23adf513c9d54811dccaa52203",
    "tools/replay_lean_axiom_census.py": "d28818649897af1e24e5e12325941e40a7373b772224b2eb492e3ab91e5bba7f"
  },
  "axiom_report_sha256": "0b9ac6642e12d3cbd59096ed5b6eb3b5535f2342b49c71a7cfa6a27948634e2b",
  "toolchain": "leanprover/lean4:v4.35.0"
}

```

## `atlas/archive/070_pea/130_constraint_level_regulation_via_multi_channel_obstruction_diagnostics/lean4/axiom_report.txt`

- original: `atlas/archive/070_pea/130_constraint_level_regulation_via_multi_channel_obstruction_diagnostics/lean4/axiom_report.txt`
- sha256: `0b9ac6642e12d3cbd59096ed5b6eb3b5535f2342b49c71a7cfa6a27948634e2b`
- words: 258

```text
'Chan' depends on axioms: []
'signatureOk' depends on axioms: [Quot.sound, propext]
'ratioAdmits' depends on axioms: [Classical.choice, Quot.sound, propext]
'descentOk' depends on axioms: []
'passesGuards' depends on axioms: [Classical.choice, Quot.sound, propext]
'half' depends on axioms: [Classical.choice, Quot.sound, propext]
'liftAdmitted' depends on axioms: [Classical.choice, Quot.sound, propext]
'Scored' depends on axioms: []
'better' depends on axioms: [Classical.choice, Quot.sound, propext]
'select2' depends on axioms: [Classical.choice, Quot.sound, propext]
'allEq' depends on axioms: []
'anyEq' depends on axioms: []
'stripInvalid' depends on axioms: []
'classify' depends on axioms: []
'zero_geom_rejects_curvature' depends on axioms: [Quot.sound, propext]
'zero_geom_rejects_xi' depends on axioms: [Quot.sound, propext]
'separated_sat_accepts' depends on axioms: [Quot.sound, propext]
'not_nonpos_of_pos' depends on axioms: [Classical.choice, Quot.sound, propext]
'not_neg_of_pos' depends on axioms: [Classical.choice, Quot.sound, propext]
'not_neg_of_nonneg' depends on axioms: [Classical.choice, Quot.sound, propext]
'ratio_infinite_rejects' depends on axioms: [Classical.choice, Quot.sound, propext]
'collapsed_pair_passes' depends on axioms: [Classical.choice, Quot.sound, propext]
'ratio_positive_rejects' depends on axioms: [Classical.choice, Quot.sound, propext]
'ratio_positive_admits' depends on axioms: [Classical.choice, Quot.sound, propext]
'descent_rejects' depends on axioms: [Classical.choice, Quot.sound, propext]
'tearing_after_descent' depends on axioms: [Classical.choice, Quot.sound, propext]
'deletion_shaped_passes' depends on axioms: [Classical.choice, Quot.sound, propext]
'lift_rejects' depends on axioms: [Classical.choice, Quot.sound, propext]
'lift_accepts' depends on axioms: [Classical.choice, Quot.sound, propext]
'outside_eps_loses' depends on axioms: [Classical.choice, Quot.sound, propext]
'lower_xi_in_score_tie' depends on axioms: [Classical.choice, Quot.sound, propext]
'name_orders_exact_tie' depends on axioms: [Classical.choice, Quot.sound, propext]
'empty_is_stalled' depends on axioms: [Classical.choice, Quot.sound, propext]
'strip_uniform' depends on axioms: [propext]
'any_of_uniform' depends on axioms: [propext]
'not_invalid_uniform' depends on axioms: [propext]
'not_other_uniform' depends on axioms: [propext]
'classify_uniform' depends on axioms: [propext]
'classify_all_tearing' depends on axioms: [propext]
'classify_all_descent' depends on axioms: [propext]
'classify_all_invalid' depends on axioms: [propext]
'mixed_stalls' depends on axioms: []

```

## `atlas/archive/070_pea/130_constraint_level_regulation_via_multi_channel_obstruction_diagnostics/lean4/lake-manifest.json`

- original: `atlas/archive/070_pea/130_constraint_level_regulation_via_multi_channel_obstruction_diagnostics/lean4/lake-manifest.json`
- sha256: `50ede3eccbb9257dab3adb58b55edc724bdc6d23adf513c9d54811dccaa52203`
- words: 12

```json
{"version": "1.2.0",
 "packagesDir": ".lake/packages",
 "packages": [],
 "name": "constraint_regulation",
 "lakeDir": ".lake",
 "fixedToolchain": false}

```

## `atlas/archive/070_pea/130_constraint_level_regulation_via_multi_channel_obstruction_diagnostics/_support/publication_review.md`

- original: `atlas/archive/070_pea/130_constraint_level_regulation_via_multi_channel_obstruction_diagnostics/_support/publication_review.md`
- sha256: `8c989b336d25660bb76adabaa342d8490cb9845ed84cb0f09a25d27a68a9cdaa`
- words: 468

```markdown
# Publication preparation review

Reviewed 2026-10-16 against source baseline `a93efbd5f432bc91f88e27d85c1ad99436147b52`.

The public candidate is **Candidate selection with residual and constraint diagnostics**, version 2.0.3.
Its PDF is `constraint_regulation.pdf`; its standalone archive is
`constraint_regulation.zip`. No Zenodo upload or newly assigned version DOI is claimed.

## Mathematical and editorial changes

Replaced claims of independent channels or guaranteed preservation/convergence with the cochain operator bound, exact admission comparisons, global tolerance ranking and a constraint-deletion counterexample.

The public manuscript uses standard mathematical terminology and verified external
book references. Prior manuscripts, metadata and archives remain byte-for-byte
under `history/` and are excluded from the new ZIP. All deleted tracked publication
files were matched by SHA-256 against that historical copy.

## Executed validation

- Cold ZIP extraction: `python -I verify_deposit.py --lean --archive <original-archive>` passed.
- Each local `code/tests/test_*.py` was run separately with `--runxfail`, explicit writable `--basetemp`, and no cache plugin: **20 passed**, no skips.
- Pinned `leanprover/lean4:v4.33.1`: Lake build and a complete census of **42 explicit named declarations** replayed. Only the declared standard kernel axioms were allowed. Real-valued prose theorems are not represented as mechanized when the package only proves discrete cases.
- Isolated wheel installation with declared build dependencies and import from outside the repository passed.
- Markdown lint passed for all 28 active Markdown files across the four papers. Ruff correctness rules `E9,F63,F7,F82` passed for all 48 active Python files.
- PDF: **3 pages**, zero missing glyphs, zero overfull boxes above 10 pt. Every page was visually inspected. Source, TeX, PDF and renderer hashes agree.
- Complete ZIP bytes, Unix member attributes, membership, order, timestamps, both manifests and external sidecar agree with a deterministic reconstruction. Stale source, omitted census requests, extra files and resealed ZIP suffixes have rejecting regression tests.

Exact replay output, archive digest, render binding and the broader checklist
result are in [verification_results.json](verification_results.json).

## DOI lineage

DataCite verified the previous record `10.5281/zenodo.20214310`
and concept `10.5281/zenodo.19322638` on 2026-10-16. Metadata records both prior-version
and concept relationships. The new version DOI remains unassigned.

## Publication checklist limits

The repository's 52-item checklist on a clean extracted payload returned
**BLOCKED: 18 PASS, 3 FAIL, 25 NOT_VERIFIED, 6 NOT_APPLICABLE**.
The failures A03/D01/D03 require an internal mechanism inventory or retired claim
ledger and explicit test locators in public prose. The inventory rule requires
`AuthorityEffect: None`, which conflicts with the user's public-language boundary.
The public manuscript was not filled with that vocabulary to obtain a passing label.
The unverified entries include mathematical/referee assessment, runtime coverage,
render regeneration, visual review, execution evidence and author authorization;
this report records the executions actually performed without promoting imported
reports into independent verification. The package verifier is a separate bounded
integrity check and does pass.

The invoked [publication skill](../../../../../../.agents/skills/governance-research-paper-edit-publish/SKILL.md)
says publication “stops for the human author.” This is a prepared candidate for
author review, not a claim that all 52 obligations or external publication are complete.

```

## `atlas/archive/070_pea/130_constraint_level_regulation_via_multi_channel_obstruction_diagnostics/_support/verification_results.json`

- original: `atlas/archive/070_pea/130_constraint_level_regulation_via_multi_channel_obstruction_diagnostics/_support/verification_results.json`
- sha256: `4b2e0eaaea3a8c68cc1bb2909b6557ba3c5e7fb83f005c5f1c3ab2d5c0694540`
- words: 2248

```json
{
  "review_date": "2026-10-16",
  "source_baseline_commit": "a93efbd5f432bc91f88e27d85c1ad99436147b52",
  "publication_status": "PREPARED_REVISION_NOT_UPLOADED",
  "external_deposit_performed": false,
  "cold_archive_replay": {
    "paper": "018_constraint_level_regulation_via_multi_channel_obstruction_diagnostics",
    "verification_exit": 0,
    "tests_exit": 0,
    "verification_output": "OK: complete archive, sidecar and member bytes verified.\nOK: Manifest and two-way sweep checks passed.\nOK: Lean proofs and axiom census verified.\n\nVerification PASSED.\n",
    "test_output": "...............                                                          [100%]\n15 passed in 0.13s\n\n.....                                                                    [100%]\n5 passed in 1.65s\n",
    "archive_sha256": "ea77f48aea468a93394b07bdb6852c3d69f225d3533b572a8de75b4f7c79539d"
  },
  "isolated_distribution_install": {
    "paper": "018_constraint_level_regulation_via_multi_channel_obstruction_diagnostics",
    "install_exit": 0,
    "install_output": "Using CPython 3.13.11 interpreter at: C:\\Users\\a343o\\source\\repos\\the_symbol_game\\.venv\\Scripts\\python.exe\nResolved 1 package in 2ms\n   Building paper-018-constraint-regulation @ file:///C:/Users/a343o/.codex/worktrees/222a/the_symbol_game/omega_engine_atlas/coda_atlas/F004_papers/001_finite_obstruction_calculus/018_constraint_level_regulation_via_multi_channel_obstruction_diagnostics\n      Built paper-018-constraint-regulation @ file:///C:/Users/a343o/.codex/worktrees/222a/the_symbol_game/omega_engine_atlas/coda_atlas/F004_papers/001_finite_obstruction_calculus/018_constraint_level_regulation_via_multi_channel_obstruction_diagnostics\nPrepared 1 package in 1.21s\nInstalled 1 package in 5ms\n + paper-018-constraint-regulation==2.0.3 (from file:///C:/Users/a343o/.codex/worktrees/222a/the_symbol_game/omega_engine_atlas/coda_atlas/F004_papers/001_finite_obstruction_calculus/018_constraint_level_regulation_via_multi_channel_obstruction_diagnostics)\n",
    "import_exit": 0,
    "import_output": "C:\\Users\\a343o\\.codex\\visualizations\\2026\\10\\16\\01a145cd-4246-7653-965f-396e1a731f67\\installed-018\\mod_constraint_regulation_core.py\n"
  },
  "python_version": "3.13.11",
  "python_tests_passed": 20,
  "lean_toolchain": "leanprover/lean4:v4.33.1",
  "lean_declarations_audited": 42,
  "render": {
    "source": "constraint_regulation.md",
    "tex": "constraint_regulation.tex",
    "pdf": "constraint_regulation.pdf",
    "sha256": {
      "constraint_regulation.md": "d34356496f4aa96351175d0d335e3d762029c9b29795cf307e0002c659e42608",
      "constraint_regulation.tex": "b57e1ce2ac0f6a4dcf5b6d766dd80f16a875e92222231a3329fe67b5a211405b",
      "constraint_regulation.pdf": "154b27d41816f4ca7c6a1c7e6684dba30d1ec7cdef047d9eb98bd43c2fcffb70",
      "scripts/build_pdf.py": "bf9eab5388de77777b2a77043689c9c28de08c30966e4c0d9d8a0b82e8c3b122",
      "scripts/paper_code_wrap.lua": "49aa40211133c471072887d6b4d86b20456af19c69af1e9c41e336041fd8d051"
    },
    "pages": 3,
    "missing_glyphs": 0,
    "overfull_hbox_gt_10pt": 0,
    "pandoc": "pandoc 3.7.0.2",
    "xelatex": "MiKTeX-XeTeX 4.16 (MiKTeX 25.12)",
    "passes": 3,
    "formal_replay": "NOT_PERFORMED"
  },
  "visual_review": {
    "all_pages_inspected": true,
    "pages": 3,
    "finding": "No clipped mathematics, missing text or stranded references observed."
  },
  "lint": {
    "markdown_files_across_four_packages": 28,
    "markdown_exit": 0,
    "python_files_across_four_packages": 48,
    "ruff_rule_selection": "E9,F63,F7,F82",
    "ruff_exit": 0
  },
  "broader_republication_checklist": {
    "catalog_version": "omega.paper-republication-checklist.v1",
    "catalog_origin": "new enumeration derived from canonical A-I obligations",
    "snapshot_sha256": "13c0e6d0cbacfae80ec8e9e438425299c550596d7be25ccea46eee8e53ef3a35",
    "files": [
      {
        "path": "LICENSE",
        "bytes": 18656,
        "sha256": "9e5f1b3c610b9c2da5c313bf81d577a7d1acec686bdb0384edefa6df0f90cd94"
      },
      {
        "path": "LICENSE-CODE",
        "bytes": 1074,
        "sha256": "871dc897b5eaccc672a5200768dc0a8e9e088d25a93eac9d2415a0ac953c0bea"
      },
      {
        "path": "LICENSE-TOOLS",
        "bytes": 11357,
        "sha256": "c71d239df91726fc519c6eb72d318ec65820627232b2f796219e87dcf35d0ab4"
      },
      {
        "path": "MANIFEST.sha256",
        "bytes": 3116,
        "sha256": "3614f941f2e99cb80ad949966e432a471eac21de36882ee273e375a6a3947702"
      },
      {
        "path": "README.md",
        "bytes": 1996,
        "sha256": "a62d8431bdcd28c09179081d056dbec2f5ee31b3d814e9140608bfcb237d033f"
      },
      {
        "path": "SHA256SUMS",
        "bytes": 3198,
        "sha256": "70aaf2c9918ea3bb58061765c33114f7a9b51bb10a51bf1cf908547d1d16ebfd"
      },
      {
        "path": "code/deposit_paths.py",
        "bytes": 4124,
        "sha256": "c109aca88bc747b8578442a644adbdb6378a2bf8f42a95c14840535494898892"
      },
      {
        "path": "code/mod_constraint_regulation_core.py",
        "bytes": 20667,
        "sha256": "e7923b30f4f432393ab7d42187c36d359d9fe1b500d36018726602feeeac92ce"
      },
      {
        "path": "code/tests/__init__.py",
        "bytes": 0,
        "sha256": "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"
      },
      {
        "path": "code/tests/test_constraint_regulation.py",
        "bytes": 25670,
        "sha256": "f5e544cfbd39e820c76d71e3c0e5ff61011faec72d78ed84b8f8ca27485ed728"
      },
      {
        "path": "code/tests/test_release_envelope.py",
        "bytes": 3510,
        "sha256": "f5269d15270e9ddd44d9bd774d144e8dee62988b0e9308327c2e93facc410c05"
      },
      {
        "path": "constraint_regulation.md",
        "bytes": 8025,
        "sha256": "d34356496f4aa96351175d0d335e3d762029c9b29795cf307e0002c659e42608"
      },
      {
        "path": "constraint_regulation.pdf",
        "bytes": 98114,
        "sha256": "154b27d41816f4ca7c6a1c7e6684dba30d1ec7cdef047d9eb98bd43c2fcffb70"
      },
      {
        "path": "constraint_regulation.tex",
        "bytes": 10493,
        "sha256": "b57e1ce2ac0f6a4dcf5b6d766dd80f16a875e92222231a3329fe67b5a211405b"
      },
      {
        "path": "constraint_regulation_change_log.md",
        "bytes": 574,
        "sha256": "f72a85e82021d6026a974b08d7a1d199b9b0b3e43680f1d828cbe6587966c3df"
      },
      {
        "path": "docs/descriptions.md",
        "bytes": 2801,
        "sha256": "95495a6ba6af32a9cebcb88e76d79eae251ca1918dad8d679d483baa1525898b"
      },
      {
        "path": "docs/keywords.md",
        "bytes": 101,
        "sha256": "c9ea098becac0e5ce8972cad6c609ea6f39bdba070c562353fed059ef810d571"
      },
      {
        "path": "docs/quick_start.md",
        "bytes": 1291,
        "sha256": "a6354afd224cf0a1927a29f0bb156dde9254a30c206e07316a32663207b18365"
      },
      {
        "path": "docs/references.md",
        "bytes": 340,
        "sha256": "13bad4faeb36eb290bef5349ab9240d21f3d9c6e5d4ed81e0238a6cce5d1f0dc"
      },
      {
        "path": "lean4/Census.lean",
        "bytes": 1269,
        "sha256": "90668e8e1806794e2f4c1b84a8c5fe90384f6ea5107f4723b86fa6b0827a47e3"
      },
      {
        "path": "lean4/Regulate.lean",
        "bytes": 11294,
        "sha256": "ae143c0e9942f083c10cb45fb511fdd0f434bbae40574d6b0f53647b71979aec"
      },
      {
        "path": "lean4/axiom_binding.json",
        "bytes": 1734,
        "sha256": "8dae94055486b004695b05d044e32a454b776e539c9d2b19014fa7725b410535"
      },
      {
        "path": "lean4/axiom_report.txt",
        "bytes": 2618,
        "sha256": "0b9ac6642e12d3cbd59096ed5b6eb3b5535f2342b49c71a7cfa6a27948634e2b"
      },
      {
        "path": "lean4/lake-manifest.json",
        "bytes": 153,
        "sha256": "50ede3eccbb9257dab3adb58b55edc724bdc6d23adf513c9d54811dccaa52203"
      },
      {
        "path": "lean4/lakefile.lean",
        "bytes": 198,
        "sha256": "b64bf7319eab14740e095aea35e56350083f2d26ce826522ad648f77e5d9f5b9"
      },
      {
        "path": "lean4/lean-toolchain",
        "bytes": 25,
        "sha256": "3aac669c7a910ec2389f4e4f921b605adf6ebf2d1e0c9b9cd0be4d33f3f5db71"
      },
      {
        "path": "pyproject.toml",
        "bytes": 629,
        "sha256": "48c0c17939f678f9fc8eb16bb866ed980720691c96f2700ebedfeac6d0ba37db"
      },
      {
        "path": "release_identity.json",
        "bytes": 940,
        "sha256": "d7daa6f7ec68be627694e3eaaaf7508969eb357d6f34a2143a7ae7ce1eed52ed"
      },
      {
        "path": "render_binding.json",
        "bytes": 835,
        "sha256": "b808f6967e89229100a1fa11caa443172e6cb7c6b982754a24db0876bf089941"
      },
      {
        "path": "scripts/build_pdf.py",
        "bytes": 3458,
        "sha256": "bf9eab5388de77777b2a77043689c9c28de08c30966e4c0d9d8a0b82e8c3b122"
      },
      {
        "path": "scripts/paper_code_wrap.lua",
        "bytes": 244,
        "sha256": "49aa40211133c471072887d6b4d86b20456af19c69af1e9c41e336041fd8d051"
      },
      {
        "path": "scripts/regen_sha256sums.py",
        "bytes": 3176,
        "sha256": "e504a9764c6a2ecf86f327a5ef36afd332f94a3fb21a61c1d27f19cad2e56f62"
      },
      {
        "path": "tools/rebuild_release.py",
        "bytes": 14775,
        "sha256": "ca85917619d6016ba8a849ca0b4f1a8e93a6e6f2d7df50bfd18c60afd9893078"
      },
      {
        "path": "tools/replay_lean_axiom_census.py",
        "bytes": 4534,
        "sha256": "d28818649897af1e24e5e12325941e40a7373b772224b2eb492e3ab91e5bba7f"
      },
      {
        "path": "tools/validate_release.py",
        "bytes": 3796,
        "sha256": "a8d0c1f9be1a04f95e4efdb373ad3daa17d34c1547de1a942d5dc4edb6a01425"
      },
      {
        "path": "verify_deposit.py",
        "bytes": 8117,
        "sha256": "c2bea912ffe005276c7cba1d2ae2712a925073395cd1b1530e1a213ef3cb7b32"
      },
      {
        "path": "zenodo_metadata.json",
        "bytes": 2477,
        "sha256": "71f8eac60ccf6332cf11107f7041843843146ce321856edd4b6204c479eb8bae"
      }
    ],
    "checks": [
      {
        "id": "A01",
        "channel": "A",
        "method": "static",
        "requirement": "Regular files and safe relative paths",
        "source": ".agents/skills/omega-paper-review-swarm/references/canonical_zenodo_republication_gate_prompt.md#required-evidence-channels",
        "status": "PASS",
        "detail": "Snapshot contains only regular files with canonical relative names; cache directories were pruned before descent."
      },
      {
        "id": "A02",
        "channel": "A",
        "method": "static",
        "requirement": "Paths fit the declared Windows depth limit",
        "source": ".agents/skills/omega-paper-review-swarm/references/canonical_zenodo_republication_gate_prompt.md#required-evidence-channels",
        "status": "PASS",
        "detail": "All audited absolute paths must fit 250 characters."
      },
      {
        "id": "A03",
        "channel": "A",
        "method": "static",
        "requirement": "Canonical manuscript and release companions exist",
        "source": ".agents/skills/omega-paper-review-swarm/references/canonical_zenodo_republication_gate_prompt.md#required-evidence-channels",
        "status": "FAIL",
        "detail": "Missing/empty required files: []; scoped inventory: False; legacy claim ledgers: 0; change log required."
      },
      {
        "id": "A04",
        "channel": "A",
        "method": "static",
        "requirement": "Two-way manifest file sets agree",
        "source": ".agents/skills/omega-paper-review-swarm/references/canonical_zenodo_republication_gate_prompt.md#required-evidence-channels",
        "status": "PASS",
        "detail": "Compared both complete file sets with the actual snapshot."
      },
      {
        "id": "A05",
        "channel": "A",
        "method": "static",
        "requirement": "Every manifest digest matches current bytes",
        "source": ".agents/skills/omega-paper-review-swarm/references/canonical_zenodo_republication_gate_prompt.md#required-evidence-channels",
        "status": "PASS",
        "detail": "Checksum mismatches or missing files: []"
      },
      {
        "id": "A06",
        "channel": "A",
        "method": "static",
        "requirement": "Checksum manifests exclude themselves and outer archives",
        "source": ".agents/skills/omega-paper-review-swarm/references/canonical_zenodo_republication_gate_prompt.md#required-evidence-channels",
        "status": "PASS",
        "detail": "No self-reference or release ZIP is checksum payload."
      },
      {
        "id": "A07",
        "channel": "A",
        "method": "static",
        "requirement": "ZIP members are unique regular files matching the payload",
        "source": ".agents/skills/omega-paper-review-swarm/references/canonical_zenodo_republication_gate_prompt.md#required-evidence-channels",
        "status": "NOT_APPLICABLE",
        "detail": "No outer ZIP is present; an extracted package can still verify its payload."
      },
      {
        "id": "A08",
        "channel": "A",
        "method": "static",
        "requirement": "Declared release version and date agree across available metadata",
        "source": ".agents/skills/omega-paper-review-swarm/references/canonical_zenodo_republication_gate_prompt.md#required-evidence-channels",
        "status": "PASS",
        "detail": "Compared metadata version/date with manuscript, README and available citation/project versions."
      },
      {
        "id": "B01",
        "channel": "B",
        "method": "review",
        "requirement": "Definitions, domains and hypotheses are mathematically adequate",
        "source": ".agents/skills/omega-paper-review-swarm/references/canonical_zenodo_republication_gate_prompt.md#required-evidence-channels",
        "status": "NOT_VERIFIED",
        "detail": "Requires independent review evidence; file presence or a claimed PASS is insufficient."
      },
      {
        "id": "B02",
        "channel": "B",
        "method": "review",
        "requirement": "Proof steps establish the stated conclusions",
        "source": ".agents/skills/omega-paper-review-swarm/references/canonical_zenodo_republication_gate_prompt.md#required-evidence-channels",
        "status": "NOT_VERIFIED",
        "detail": "Requires independent review evidence; file presence or a claimed PASS is insufficient."
      },
      {
        "id": "B03",
        "channel": "B",
        "method": "review",
        "requirement": "Degenerate and adversarial mathematical cases were examined",
        "source": ".agents/skills/omega-paper-review-swarm/references/canonical_zenodo_republication_gate_prompt.md#required-evidence-channels",
        "status": "NOT_VERIFIED",
        "detail": "Requires independent review evidence; file presence or a claimed PASS is insufficient."
      },
      {
        "id": "B04",
        "channel": "B",
        "method": "review",
        "requirement": "Evidence ceilings match all substantive claims",
        "source": ".agents/skills/omega-paper-review-swarm/references/canonical_zenodo_republication_gate_prompt.md#required-evidence-channels",
        "status": "NOT_VERIFIED",
        "detail": "Requires independent review evidence; file presence or a claimed PASS is insufficient."
      },
      {
        "id": "B05",
        "channel": "B",
        "method": "review",
        "requirement": "Citations resolve to the claimed external works and support their use",
        "source": ".agents/skills/omega-paper-review-swarm/references/canonical_zenodo_republication_gate_prompt.md#required-evidence-channels",
        "status": "NOT_VERIFIED",
        "detail": "Requires independent review evidence; file presence or a claimed PASS is insufficient."
      },
      {
        "id": "B06",
        "channel": "B",
        "method": "review",
        "requirement": "Limitations and open obligations remain explicit",
        "source": ".agents/skills/omega-paper-review-swarm/references/canonical_zenodo_republication_gate_prompt.md#required-evidence-channels",
        "status": "NOT_VERIFIED",
        "detail": "Requires independent review evidence; file presence or a claimed PASS is insufficient."
      },
      {
        "id": "C01",
        "channel": "C",
        "method": "static",
        "requirement": "Deposited PDF parses and contains pages",
        "source": ".agents/skills/omega-paper-review-swarm/references/canonical_zenodo_republication_gate_prompt.md#required-evidence-channels",
        "status": "NOT_VERIFIED",
        "detail": "PyMuPDF is unavailable; PDF parsing/text comparison was not run."
      },
      {
        "id": "C02",
        "channel": "C",
        "method": "static",
        "requirement": "PDF text includes the declared title, version and date",
        "source": ".agents/skills/omega-paper-review-swarm/references/canonical_zenodo_republication_gate_prompt.md#required-evidence-channels",
        "status": "NOT_VERIFIED",
        "detail": "PyMuPDF is unavailable; PDF parsing/text comparison was not run."
      },
      {
        "id": "C03",
        "channel": "C",
        "method": "static",
        "requirement": "TeX source exists and avoids a generated maketitle block",
        "source": ".agents/skills/omega-paper-review-swarm/references/canonical_zenodo_republication_gate_prompt.md#required-evidence-channels",
        "status": "PASS",
        "detail": "TeX presence, title-command, missing-glyph log, and Markdown MD004/MD034 checks passed."
      },
      {
        "id": "C04",
        "channel": "C",
        "method": "execution",
        "requirement": "Current source regenerates the deposited publication content",
        "source": ".agents/skills/omega-paper-review-swarm/references/canonical_zenodo_republication_gate_prompt.md#required-evidence-channels",
        "status": "NOT_VERIFIED",
        "detail": "Requires independent execution evidence; file presence or a claimed PASS is insufficient."
      },
      {
        "id": "C05",
        "channel": "C",
        "method": "review",
        "requirement": "Every PDF page was visually inspected",
        "source": ".agents/skills/omega-paper-review-swarm/references/canonical_zenodo_republication_gate_prompt.md#required-evidence-channels",
        "status": "NOT_VERIFIED",
        "detail": "Requires independent review evidence; file presence or a claimed PASS is insufficient."
      },
      {
        "id": "D01",
        "channel": "D",
        "method": "static",
        "requirement": "Claim ledger has nonempty unique identifiers",
        "source": ".agents/skills/omega-paper-review-swarm/references/canonical_zenodo_republication_gate_prompt.md#required-evidence-channels",
        "status": "FAIL",
        "detail": "0 ledger identifiers; checked nonempty uniqueness."
      },
      {
        "id": "D02",
        "channel": "D",
        "method": "review",
        "requirement": "Material claims and evidence map in both directions",
        "source": ".agents/skills/omega-paper-review-swarm/references/canonical_zenodo_republication_gate_prompt.md#required-evidence-channels",
        "status": "NOT_VERIFIED",
        "detail": "Requires independent review evidence; file presence or a claimed PASS is insufficient."
      },
      {
        "id": "D03",
        "channel": "D",
        "method": "static",
        "requirement": "Explicit pytest references resolve to local functions",
        "source": ".agents/skills/omega-paper-review-swarm/references/canonical_zenodo_republication_gate_prompt.md#required-evidence-channels",
        "status": "FAIL",
        "detail": "Unresolved pytest references: []; inspected 0 references."
      },
      {
        "id": "D04",
        "channel": "D",
        "method": "review",
        "requirement": "Formal statements match prose and ledger scope",
        "source": ".agents/skills/omega-paper-review-swarm/references/canonical_zenodo_republication_gate_prompt.md#required-evidence-channels",
        "status": "NOT_VERIFIED",
        "detail": "Requires independent review evidence; file presence or a claimed PASS is insufficient."
      },
      {
        "id": "D05",
        "channel": "D",
        "method": "execution",
        "requirement": "Advertised numerical metrics match actual collection and results",
        "source": ".agents/skills/omega-paper-review-swarm/references/canonical_zenodo_republication_gate_prompt.md#required-evidence-channels",
        "status": "NOT_VERIFIED",
        "detail": "Requires independent execution evidence; file presence or a claimed PASS is insufficient."
      },
      {
        "id": "E01",
        "channel": "E",
        "method": "static",
        "requirement": "Python tests use the package code/tests location",
        "source": ".agents/skills/omega-paper-review-swarm/references/canonical_zenodo_republication_gate_prompt.md#required-evidence-channels",
        "status": "PASS",
        "detail": "2 named test files under code/tests; no execution inferred."
      },
      {
        "id": "E02",
        "channel": "E",
        "method": "execution",
        "requirement": "Named tests pass within bounded subprocess runs",
        "source": ".agents/skills/omega-paper-review-swarm/references/canonical_zenodo_republication_gate_prompt.md#required-evidence-channels",
        "status": "NOT_VERIFIED",
        "detail": "Requires independent execution evidence; file presence or a claimed PASS is insufficient."
      },
      {
        "id": "E03",
        "channel": "E",
        "method": "execution",
        "requirement": "Runtime line and branch coverage meet the declared threshold",
        "source": ".agents/skills/omega-paper-review-swarm/references/canonical_zenodo_republication_gate_prompt.md#required-evidence-channels",
        "status": "NOT_VERIFIED",
        "detail": "Requires independent execution evidence; file presence or a claimed PASS is insufficient."
      },
      {
        "id": "E04",
        "channel": "E",
        "method": "execution",
        "requirement": "Exact arithmetic and malformed inputs pass adversarial checks",
        "source": ".agents/skills/omega-paper-review-swarm/references/canonical_zenodo_republication_gate_prompt.md#required-evidence-channels",
        "status": "NOT_VERIFIED",
        "detail": "Requires independent execution evidence; file presence or a claimed PASS is insufficient."
      },
      {
        "id": "E05",
        "channel": "E",
        "method": "execution",
        "requirement": "Certificate and verifier tamper attacks fail for intended reasons",
        "source": ".agents/skills/omega-paper-review-swarm/references/canonical_zenodo_republication_gate_prompt.md#required-evidence-channels",
        "status": "NOT_VERIFIED",
        "detail": "Requires independent execution evidence; file presence or a claimed PASS is insufficient."
      },
      {
        "id": "E06",
        "channel": "E",
        "method": "execution",
        "requirement": "Declared lint and type gates pass",
        "source": ".agents/skills/omega-paper-review-swarm/references/canonical_zenodo_republication_gate_prompt.md#required-evidence-channels",
        "status": "NOT_VERIFIED",
        "detail": "Requires independent execution evidence; file presence or a claimed PASS is insufficient."
      },
      {
        "id": "E07",
        "channel": "E",
        "method": "static",
        "requirement": "Pytest sources do not directly import notebook execution clients",
        "source": ".agents/skills/omega-paper-review-swarm/references/canonical_zenodo_republication_gate_prompt.md#required-evidence-channels",
        "status": "PASS",
        "detail": "Direct notebook-client imports in test sources: []; dynamic imports require review."
      },
      {
        "id": "E08",
        "channel": "E",
        "method": "execution",
        "requirement": "Documented installation and imports work in isolation",
        "source": ".agents/skills/omega-paper-review-swarm/references/canonical_zenodo_republication_gate_prompt.md#required-evidence-channels",
        "status": "NOT_VERIFIED",
        "detail": "Requires independent execution evidence; file presence or a claimed PASS is insufficient."
      },
      {
        "id": "F01",
        "channel": "F",
        "method": "static",
        "requirement": "Notebook JSON has supported cell structure",
        "source": ".agents/skills/omega-paper-review-swarm/references/canonical_zenodo_republication_gate_prompt.md#required-evidence-channels",
        "status": "NOT_APPLICABLE",
        "detail": "No corresponding artifacts or explicit claims were found; this is a scoped applicability decision."
      },
      {
        "id": "F02",
        "channel": "F",
        "method": "static",
        "requirement": "Stored code cells have execution counts and no error outputs",
        "source": ".agents/skills/omega-paper-review-swarm/references/canonical_zenodo_republication_gate_prompt.md#required-evidence-channels",
        "status": "NOT_APPLICABLE",
        "detail": "No corresponding artifacts or explicit claims were found; this is a scoped applicability decision."
      },
      {
        "id": "F03",
        "channel": "F",
        "method": "execution",
        "requirement": "Fresh replay matches deposited notebook outputs",
        "source": ".agents/skills/omega-paper-review-swarm/references/canonical_zenodo_republication_gate_prompt.md#required-evidence-channels",
        "status": "NOT_APPLICABLE",
        "detail": "No corresponding artifacts or explicit claims were found; this is a scoped applicability decision."
      },
      {
        "id": "F04",
        "channel": "F",
        "method": "static",
        "requirement": "Notebook code has no machine-specific absolute user paths",
        "source": ".agents/skills/omega-paper-review-swarm/references/canonical_zenodo_republication_gate_prompt.md#required-evidence-channels",
        "status": "NOT_APPLICABLE",
        "detail": "No corresponding artifacts or explicit claims were found; this is a scoped applicability decision."
      },
      {
        "id": "F05",
        "channel": "F",
        "method": "execution",
        "requirement": "Notebooks execute independently with the declared interpreter",
        "source": ".agents/skills/omega-paper-review-swarm/references/canonical_zenodo_republication_gate_prompt.md#required-evidence-channels",
        "status": "NOT_APPLICABLE",
        "detail": "No corresponding artifacts or explicit claims were found; this is a scoped applicability decision."
      },
      {
        "id": "G01",
        "channel": "G",
        "method": "static",
        "requirement": "Claimed Lean project has one local top-level Lake configuration",
        "source": ".agents/skills/omega-paper-review-swarm/references/canonical_zenodo_republication_gate_prompt.md#required-evidence-channels",
        "status": "PASS",
        "detail": "Local Lake configurations: ['lean4/lakefile.lean']"
      },
      {
        "id": "G02",
        "channel": "G",
        "method": "static",
        "requirement": "Lean toolchain is pinned to a version or commit",
        "source": ".agents/skills/omega-paper-review-swarm/references/canonical_zenodo_republication_gate_prompt.md#required-evidence-channels",
        "status": "PASS",
        "detail": "Pinned toolchain: 'leanprover/lean4:v4.33.1'"
      },
      {
        "id": "G03",
        "channel": "G",
        "method": "static",
        "requirement": "Lean source scan finds no unresolved proof escape hatches",
        "source": ".agents/skills/omega-paper-review-swarm/references/canonical_zenodo_republication_gate_prompt.md#required-evidence-channels",
        "status": "PASS",
        "detail": "Potential proof escape hatches: []; lexical scan is not a kernel check."
      },
      {
        "id": "G04",
        "channel": "G",
        "method": "execution",
        "requirement": "The pinned Lean project actually builds",
        "source": ".agents/skills/omega-paper-review-swarm/references/canonical_zenodo_republication_gate_prompt.md#required-evidence-channels",
        "status": "NOT_VERIFIED",
        "detail": "Requires independent execution evidence; file presence or a claimed PASS is insufficient."
      },
      {
        "id": "G05",
        "channel": "G",
        "method": "static",
        "requirement": "A nonempty axiom report excludes platform target triples",
        "source": ".agents/skills/omega-paper-review-swarm/references/canonical_zenodo_republication_gate_prompt.md#required-evidence-channels",
        "status": "PASS",
        "detail": "Checked report presence and absence of target triples; actual build/census provenance remains a separate obligation."
      },
      {
        "id": "G06",
        "channel": "G",
        "method": "review",
        "requirement": "Actual theorem census and imported axioms match supported claims",
        "source": ".agents/skills/omega-paper-review-swarm/references/canonical_zenodo_republication_gate_prompt.md#required-evidence-channels",
        "status": "NOT_VERIFIED",
        "detail": "Requires independent review evidence; file presence or a claimed PASS is insufficient."
      },
      {
        "id": "H01",
        "channel": "H",
        "method": "static",
        "requirement": "README supplies local verification instructions",
        "source": ".agents/skills/omega-paper-review-swarm/references/canonical_zenodo_republication_gate_prompt.md#required-evidence-channels",
        "status": "PASS",
        "detail": "README contains a local verification command; execution and completeness require replay."
      },
      {
        "id": "H02",
        "channel": "H",
        "method": "review",
        "requirement": "Command evidence is current and bound to exact reviewed inputs",
        "source": ".agents/skills/omega-paper-review-swarm/references/canonical_zenodo_republication_gate_prompt.md#required-evidence-channels",
        "status": "NOT_VERIFIED",
        "detail": "Requires independent review evidence; file presence or a claimed PASS is insufficient."
      },
      {
        "id": "H03",
        "channel": "H",
        "method": "execution",
        "requirement": "Clean archive extraction reproduces the claimed workflow",
        "source": ".agents/skills/omega-paper-review-swarm/references/canonical_zenodo_republication_gate_prompt.md#required-evidence-channels",
        "status": "NOT_VERIFIED",
        "detail": "Requires independent execution evidence; file presence or a claimed PASS is insufficient."
      },
      {
        "id": "H04",
        "channel": "H",
        "method": "static",
        "requirement": "Release bytes remain unchanged throughout this audit",
        "source": ".agents/skills/omega-paper-review-swarm/references/canonical_zenodo_republication_gate_prompt.md#required-evidence-channels",
        "status": "PASS",
        "detail": "Recomputed complete snapshot after inspection; compared path/size/digest identity."
      },
      {
        "id": "H05",
        "channel": "H",
        "method": "static",
        "requirement": "Payload excludes empty placeholders and internal review dossiers",
        "source": ".agents/skills/omega-paper-review-swarm/references/canonical_zenodo_republication_gate_prompt.md#required-evidence-channels",
        "status": "PASS",
        "detail": "Internal dossier/placeholder/forbidden envelope paths: []"
      },
      {
        "id": "I01",
        "channel": "I",
        "method": "static",
        "requirement": "Publication metadata has the required identity fields",
        "source": ".agents/skills/omega-paper-review-swarm/references/canonical_zenodo_republication_gate_prompt.md#required-evidence-channels",
        "status": "PASS",
        "detail": "Required identity fields and named creators exist; external record identity is not inferred."
      },
      {
        "id": "I02",
        "channel": "I",
        "method": "static",
        "requirement": "License artifacts exist for the declared distribution",
        "source": ".agents/skills/omega-paper-review-swarm/references/canonical_zenodo_republication_gate_prompt.md#required-evidence-channels",
        "status": "PASS",
        "detail": "License artifacts exist; no legal or external authorization judgment is inferred."
      },
      {
        "id": "I03",
        "channel": "I",
        "method": "review",
        "requirement": "Actual DOI and version/concept relationships are established",
        "source": ".agents/skills/omega-paper-review-swarm/references/canonical_zenodo_republication_gate_prompt.md#required-evidence-channels",
        "status": "NOT_VERIFIED",
        "detail": "Requires independent review evidence; file presence or a claimed PASS is insufficient."
      },
      {
        "id": "I04",
        "channel": "I",
        "method": "authorization",
        "requirement": "Explicit author publication authorization is present",
        "source": ".agents/skills/omega-paper-review-swarm/references/canonical_zenodo_republication_gate_prompt.md#required-evidence-channels",
        "status": "NOT_VERIFIED",
        "detail": "Requires independent authorization evidence; file presence or a claimed PASS is insufficient."
      }
    ],
    "counts": {
      "PASS": 18,
      "FAIL": 3,
      "NOT_APPLICABLE": 6,
      "NOT_VERIFIED": 25
    },
    "recorded_evidence": [],
    "errors": [],
    "status": "BLOCKED",
    "verdict": "NOT READY FOR ZENODO REPUBLICATION",
    "authority_effect": "None",
    "limitations": [
      "Static PASS establishes only its named predicate.",
      "Imported reports and PASS fields are provenance, never independently verified execution or proof.",
      "Semantic, execution and authorization obligations need separate independent assessment."
    ]
  },
  "semantic_review_limit": "Prose derivations reviewed by the preparing agent; no independent human referee or author sign-off is represented."
}

```

## `atlas/archive/070_pea/140_observer_robust_control_of_obstruction_diagnostics/CITATION.cff`

- original: `atlas/archive/070_pea/140_observer_robust_control_of_obstruction_diagnostics/CITATION.cff`
- sha256: `590de1f3ea216ac09f26b7369e18a1e12b0d97260d4581524504f3d93ea106ad`
- words: 34

```text
cff-version: 1.2.0
message: "Please cite the published version DOI."
title: "Observer-relative control of cochain residuals"
type: article
authors:
  - family-names: Carroll
    given-names: Jeremy H.
version: 2.1.3
date-released: 2026-10-23
doi: 10.5281/zenodo.23604797
url: https://zenodo.org/records/23604797
license: CC-BY-4.0

```

## `atlas/archive/070_pea/140_observer_robust_control_of_obstruction_diagnostics/LICENSE-CODE`

- original: `atlas/archive/070_pea/140_observer_robust_control_of_obstruction_diagnostics/LICENSE-CODE`
- sha256: `dd34e7cd31897051ac37dc4f90708b1f120c778c6261c057122a47c9c050f338`
- words: 1580
- also_byte_identical:
  - `atlas/archive/070_pea/150_operator_proposal_layer_for_finite_l1_obstruction_systems/LICENSE-CODE`
  - `atlas/archive/070_pea/170_finite_authority_and_non_terminal_computation/LICENSE-CODE`

```text
                                 Apache License
                           Version 2.0, January 2004
                        http://www.apache.org/licenses/

   TERMS AND CONDITIONS FOR USE, REPRODUCTION, AND DISTRIBUTION

   1. Definitions.

      "License" shall mean the terms and conditions for use, reproduction,
      and distribution as defined by Sections 1 through 9 of this document.

      "Licensor" shall mean the copyright owner or entity authorized by
      the copyright owner that is granting the License.

      "Legal Entity" shall mean the union of the acting entity and all
      other entities that control, are controlled by, or are under common
      control with that entity. For the purposes of this definition,
      "control" means (i) the power, direct or indirect, to cause the
      direction or management of such entity, whether by contract or
      otherwise, or (ii) ownership of fifty percent (50%) or more of the
      outstanding shares, or (iii) beneficial ownership of such entity.

      "You" (or "Your") shall mean an individual or Legal Entity
      exercising permissions granted by this License.

      "Source" form shall mean the preferred form for making modifications,
      including but not limited to software source code, documentation
      source, and configuration files.

      "Object" form shall mean any form resulting from mechanical
      transformation or translation of a Source form, including but
      not limited to compiled object code, generated documentation,
      and conversions to other media types.

      "Work" shall mean the work of authorship, whether in Source or
      Object form, made available under the License, as indicated by a
      copyright notice that is included in or attached to the work
      (an example is provided in the Appendix below).

      "Derivative Works" shall mean any work, whether in Source or Object
      form, that is based on (or derived from) the Work and for which the
      editorial revisions, annotations, elaborations, or other modifications
      represent, as a whole, an original work of authorship. For the purposes
      of this License, Derivative Works shall not include works that remain
      separable from, or merely link (or bind by name) to the interfaces of,
      the Work and Derivative Works thereof.

      "Contribution" shall mean any work of authorship, including
      the original version of the Work and any modifications or additions
      to that Work or Derivative Works thereof, that is intentionally
      submitted to Licensor for inclusion in the Work by the copyright owner
      or by an individual or Legal Entity authorized to submit on behalf of
      the copyright owner. For the purposes of this definition, "submitted"
      means any form of electronic, verbal, or written communication sent
      to the Licensor or its representatives, including but not limited to
      communication on electronic mailing lists, source code control systems,
      and issue tracking systems that are managed by, or on behalf of, the
      Licensor for the purpose of discussing and improving the Work, but
      excluding communication that is conspicuously marked or otherwise
      designated in writing by the copyright owner as "Not a Contribution."

      "Contributor" shall mean Licensor and any individual or Legal Entity
      on behalf of whom a Contribution has been received by Licensor and
      subsequently incorporated within the Work.

   2. Grant of Copyright License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      copyright license to reproduce, prepare Derivative Works of,
      publicly display, publicly perform, sublicense, and distribute the
      Work and such Derivative Works in Source or Object form.

   3. Grant of Patent License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      (except as stated in this section) patent license to make, have made,
      use, offer to sell, sell, import, and otherwise transfer the Work,
      where such license applies only to those patent claims licensable
      by such Contributor that are necessarily infringed by their
      Contribution(s) alone or by combination of their Contribution(s)
      with the Work to which such Contribution(s) was submitted. If You
      institute patent litigation against any entity (including a
      cross-claim or counterclaim in a lawsuit) alleging that the Work
      or a Contribution incorporated within the Work constitutes direct
      or contributory patent infringement, then any patent licenses
      granted to You under this License for that Work shall terminate
      as of the date such litigation is filed.

   4. Redistribution. You may reproduce and distribute copies of the
      Work or Derivative Works thereof in any medium, with or without
      modifications, and in Source or Object form, provided that You
      meet the following conditions:

      (a) You must give any other recipients of the Work or
          Derivative Works a copy of this License; and

      (b) You must cause any modified files to carry prominent notices
          stating that You changed the files; and

      (c) You must retain, in the Source form of any Derivative Works
          that You distribute, all copyright, patent, trademark, and
          attribution notices from the Source form of the Work,
          excluding those notices that do not pertain to any part of
          the Derivative Works; and

      (d) If the Work includes a "NOTICE" text file as part of its
          distribution, then any Derivative Works that You distribute must
          include a readable copy of the attribution notices contained
          within such NOTICE file, excluding those notices that do not
          pertain to any part of the Derivative Works, in at least one
          of the following places: within a NOTICE text file distributed
          as part of the Derivative Works; within the Source form or
          documentation, if provided along with the Derivative Works; or,
          within a display generated by the Derivative Works, if and
          wherever such third-party notices normally appear. The contents
          of the NOTICE file are for informational purposes only and
          do not modify the License. You may add Your own attribution
          notices within Derivative Works that You distribute, alongside
          or as an addendum to the NOTICE text from the Work, provided
          that such additional attribution notices cannot be construed
          as modifying the License.

      You may add Your own copyright statement to Your modifications and
      may provide additional or different license terms and conditions
      for use, reproduction, or distribution of Your modifications, or
      for any such Derivative Works as a whole, provided Your use,
      reproduction, and distribution of the Work otherwise complies with
      the conditions stated in this License.

   5. Submission of Contributions. Unless You explicitly state otherwise,
      any Contribution intentionally submitted for inclusion in the Work
      by You to the Licensor shall be under the terms and conditions of
      this License, without any additional terms or conditions.
      Notwithstanding the above, nothing herein shall supersede or modify
      the terms of any separate license agreement you may have executed
      with Licensor regarding such Contributions.

   6. Trademarks. This License does not grant permission to use the trade
      names, trademarks, service marks, or product names of the Licensor,
      except as required for reasonable and customary use in describing the
      origin of the Work and reproducing the content of the NOTICE file.

   7. Disclaimer of Warranty. Unless required by applicable law or
      agreed to in writing, Licensor provides the Work (and each
      Contributor provides its Contributions) on an "AS IS" BASIS,
      WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or
      implied, including, without limitation, any warranties or conditions
      of TITLE, NON-INFRINGEMENT, MERCHANTABILITY, or FITNESS FOR A
      PARTICULAR PURPOSE. You are solely responsible for determining the
      appropriateness of using or redistributing the Work and assume any
      risks associated with Your exercise of permissions under this License.

   8. Limitation of Liability. In no event and under no legal theory,
      whether in tort (including negligence), contract, or otherwise,
      unless required by applicable law (such as deliberate and grossly
      negligent acts) or agreed to in writing, shall any Contributor be
      liable to You for damages, including any direct, indirect, special,
      incidental, or consequential damages of any character arising as a
      result of this License or out of the use or inability to use the
      Work (including but not limited to damages for loss of goodwill,
      work stoppage, computer failure or malfunction, or any and all
      other commercial damages or losses), even if such Contributor
      has been advised of the possibility of such damages.

   9. Accepting Warranty or Additional Liability. While redistributing
      the Work or Derivative Works thereof, You may choose to offer,
      and charge a fee for, acceptance of support, warranty, indemnity,
      or other liability obligations and/or rights consistent with this
      License. However, in accepting such obligations, You may act only
      on Your own behalf and on Your sole responsibility, not on behalf
      of any other Contributor, and only if You agree to indemnify,
      defend, and hold each Contributor harmless for any liability
      incurred by, or claims asserted against, such Contributor by reason
      of your accepting any such warranty or additional liability.

   END OF TERMS AND CONDITIONS

   APPENDIX: How to apply the Apache License to your work.

      To apply the Apache License to your work, attach the following
      boilerplate notice, with the fields enclosed by brackets "[]"
      replaced with your own identifying information. (Don't include
      the brackets!)  The text should be enclosed in the appropriate
      comment syntax for the file format. We also recommend that a
      file or class name and description of purpose be included on the
      same "printed page" as the copyright notice for easier
      identification within third-party archives.

   Copyright 2026 Jeremy H. Carroll

   Licensed under the Apache License, Version 2.0 (the "License");
   you may not use this file except in compliance with the License.
   You may obtain a copy of the License at

       http://www.apache.org/licenses/LICENSE-2.0

   Unless required by applicable law or agreed to in writing, software
   distributed under the License is distributed on an "AS IS" BASIS,
   WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
   See the License for the specific language governing permissions and
   limitations under the License.

```

## `atlas/archive/070_pea/140_observer_robust_control_of_obstruction_diagnostics/MANIFEST.sha256`

- original: `atlas/archive/070_pea/140_observer_robust_control_of_obstruction_diagnostics/MANIFEST.sha256`
- sha256: `eb43d2b15cf3237ff70dc2a739e7230de9f4627ea0514d3c7585cb0a1579f2a1`
- words: 78

```text
48747480eddba024928d03be9bf83dc579e5515768647507a767e8187a85c9ab  .gitattributes
590de1f3ea216ac09f26b7369e18a1e12b0d97260d4581524504f3d93ea106ad  CITATION.cff
9e5f1b3c610b9c2da5c313bf81d577a7d1acec686bdb0384edefa6df0f90cd94  LICENSE
dd34e7cd31897051ac37dc4f90708b1f120c778c6261c057122a47c9c050f338  LICENSE-CODE
6daac7378944ef8ba813fc0584f39394a9c60312c8523f5cd31a3dc020ee2b7e  README.md
c109aca88bc747b8578442a644adbdb6378a2bf8f42a95c14840535494898892  code/deposit_paths.py
a073a4a5fa9721c67bdded2ef106821045cb5137228144a2c8273ace243dd244  code/mod_observer_robust_control_core.py
e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855  code/tests/__init__.py
8ee9533ae953380bf7174e227433e89d1a48ba0d6886027b891e18c5e69af1f6  code/tests/test_coordinate_scope.py
d198a58068448c4ad421f5e1b518960735036cf113d999e8e7bd8b7b85cac061  code/tests/test_observer_robust_control.py
a7778c55faceb5749021658436e56a2b8ae7736e97bec4d61d416b493397551a  code/tests/test_release_envelope.py
58cc0383ef66c6e5e015ef1acf6788f8707e87c2f517005a0d066745a6be57f5  docs/descriptions.md
1b3d0a7473fd31feaca89275e590da9a8eb691742cb11a5c8dab8380286c24dd  docs/keywords.md
c706361b9ed6b2a9cd427ad847fee9e8b06ac6231923a750e2c5dad3d641aee8  docs/publication_record.json
5b97fa748af16489b4bfca4d8a2e7bc7f4c3ef6018c640408d0892a39dcc41f0  docs/quick_start.md
eab74a962ed55b7d60a6ed5bbba54919936737c2753cab99fa2b857edb6e311f  docs/references.md
3ac3c5eaafeb7df371b9a12145f3786a1f6b3ab638e3c138ac7d853ede366d25  lean4/Census.lean
a5b53fbb99a2a1d8f9d143c5c911961660d8e90b7577cde56a6191c697f48dab  lean4/JointDetectorAdequacy.lean
fa5e5a6ada5304d4fe1576e57f6712624b2465b06d0e99cdc534f98cf387cbc0  lean4/ObserverRobustControlCore.lean
0577b69b14981831dcba6919366c7a7d91bc7b70648c9e95839b29f12e5b5f9e  lean4/axiom_binding.json
9e82f2d3151f87fe9cb2131116c481459b67a9fe31cde1a859b7f390b845bf73  lean4/axiom_report.txt
9bb2dc663406c9706067297da0455ea30d63065bf9b2c8f2514e3670b850ad86  lean4/lake-manifest.json
8de736e18723e6473e332d1249889ed458fc3ad65588a8f2a53e3d7f2ca88ad9  lean4/lakefile.lean
ca5f1f601d34c49079e38d7e7041eb0f2a9c227fbc1df0f404820069a052330c  lean4/lean-toolchain
8240b49b7e9dbb5f6287244437d91de9c1ee5731189b922f3fbf47d29889891a  observer_control.md
4abd0d9fbe31cb73eb446e457d3a63cc3352fbed9f475c4975b9edeac883c4c0  observer_control.pdf
bf79accde83bfbcaedf1889aaea3673e9b41247ead7e61bbeaf4544a09c1e962  observer_control.tex
81d004712c359a18fd443aa22fe2485e17913d1f62a915231edfa617c4a2e64f  observer_control_change_log.md
e12b75f86e9b038b49b28f94598e14304fbcccf3c291f86119fd26c8a4d0a784  pyproject.toml
ba1d38d280c6e2580d7782889e35062b74f158e713f4915650420a1e282d28b6  release_identity.json
d388373bc459a7d0e16ac978730506c14a36f479cfbd8416486a9e4441629d36  render_binding.json
c39dd7c84fa3bd3a108bff9fb7f50bdc22327943407bb33109dae6f61611f2b4  scripts/build_pdf.py
49aa40211133c471072887d6b4d86b20456af19c69af1e9c41e336041fd8d051  scripts/paper_code_wrap.lua
e70ac60626e51034c3feff95fd68054bec6c949cd600eedafa1dbbc11b837527  scripts/regen_sha256sums.py
1b00949fdf8f1e9af56db87c0923a7b9d4f2418bc8e467faf12e75791fd1f886  tools/rebuild_release.py
d28818649897af1e24e5e12325941e40a7373b772224b2eb492e3ab91e5bba7f  tools/replay_lean_axiom_census.py
0b5e2ffb2e22c20192af97e018bd6a48e9528ebff951d47fc0cfd6c567f471ec  tools/validate_release.py
f9f458cb87729fa9e513ceba6577bcf7d7beddcda4b10bfabaed785d130a2498  verify_deposit.py
e3ed728f1d7ad887076e57600b5f44218f74afb156621c78f156e194ad9c2e64  zenodo_metadata.json

```

## `atlas/archive/070_pea/140_observer_robust_control_of_obstruction_diagnostics/observer_control.md`

- original: `atlas/archive/070_pea/140_observer_robust_control_of_obstruction_diagnostics/observer_control.md`
- sha256: `8240b49b7e9dbb5f6287244437d91de9c1ee5731189b922f3fbf47d29889891a`
- words: 1285

```markdown
<div align="center"># Observer-relative control of cochain residuals</div>
<div align="center">Jeremy H. Carroll</div>
<div align="center">2026-10-23</div>
<div align="center">Version 2.1.3</div>

## Abstract

We study finite candidate-selection policies constrained by several coordinate
observers. Each observer specifies a projection, positive weights, a space of
removable differences and a closure map. The policy bounds the observer-relative
quotient residual, the closure residual and their ratio. We distinguish two
coordinate estimates: a weighted norm bounds the coordinates of its input,
whereas a quotient seminorm bounds coordinates only of a selected minimizing
residual. Complete coordinate coverage does not remove this distinction.
A one-edge example has zero quotient residual and arbitrarily large raw
coordinates, even with complete observation. We give the corrected estimates,
counterexamples to stronger transfer claims and a finite ranking rule. The
supplied Lean development treats integer weighted norms; a numerical reference
implementation additionally evaluates projected quotient problems.

## 1. Introduction

Several observation maps can impose simultaneous constraints on a proposed
repair. Such constraints are relative to the declared maps: they do not establish
stability under all possible measurements or transformations. The mathematical
question is what these inequalities actually control.

Finite-dimensional quotient norms and linear-program duality are standard [1].
The cochain condition used for closure residuals is standard as well [2]. Our
purpose is to specify a policy and identify the distinction between coordinate
coverage, residual bounds and bounds on the original field. In particular, a
bound on distance to a subspace is not a bound on the vector itself.

## 2. Observer data and diagnostics

Let $\omega\in\mathbb R^m$ and let $\mathcal O$ be a finite nonempty family
of observers. Observer $o$ selects a coordinate set $I_o$, with coordinate
restriction $\pi_o$, positive weights $w_{o,k}$ on those coordinates, a linear
map $B_o$ into the observed coordinate space, and a linear closure map $D_o$.
Assume $D_oB_o=0$. Choose positive face weights $v_{o,j}$ when that space is nonzero.

Define

$$
\Phi_o(\omega)=\min_a\sum_{k\in I_o}w_{o,k}
 |(\pi_o\omega-B_oa)_k|,
\qquad
\Gamma_o(\omega)=\sum_jv_{o,j}|(D_o\pi_o\omega)_j|.
$$

The first minimum is attained because the image of $B_o$ is a closed subspace
of a finite-dimensional normed space. Write $r_o(\omega)=\pi_o\omega-B_oa_o^*$
for a selected minimizing residual. The closure residual is unchanged by
subtracting $B_oa_o^*$.

The family has complete coordinate coverage if $\bigcup_o I_o=\{1,\ldots,m\}$.
This is a condition on the coordinate restrictions. For arbitrary linear
projections, a positivity statement about coordinate weights is not a substitute
for checking the common kernel of the observation maps.

## 3. A finite-observer policy

Fix nonnegative tolerances $\epsilon_o$, positive ceilings $M$ and $R$, and
nonnegative closure limits $G$ and $\delta$. For a candidate $\omega'$ require,
for every observer,

$$
\Phi_o(\omega')\le\Phi_o(\omega)+\epsilon_o,\qquad
\Phi_o(\omega')\le M,
$$

$$
\Gamma_o(\omega')\le\Gamma_o(\omega)+\delta,\qquad
\Gamma_o(\omega')\le G.
$$

We also specify a resolution-dependent ratio

$$
R_o(\omega')=
\begin{cases}
\Gamma_o(\omega')/\Phi_o(\omega'),&\Phi_o(\omega')>\epsilon_o,\\
0,&\Phi_o(\omega')\le\epsilon_o\ \text{and}\ \Gamma_o(\omega')\le\epsilon_o,\\
+\infty,&\Phi_o(\omega')\le\epsilon_o<\Gamma_o(\omega'),
\end{cases}
$$

and require $R_o(\omega')\le R$. This is a policy definition. Its middle
branch can differ from the exact positive-denominator ratio: for
$\Phi=1/4000$, $\Gamma=1/2000$ and $\epsilon=1/1000$, it is zero although
$\Gamma/\Phi=2$. Thus this test alone does not establish an exact ratio ceiling.

After $T$ transitions satisfying the first inequality,

$$
\Phi_o(\omega_T)\le\Phi_o(\omega_0)+
\sum_{t=0}^{T-1}\epsilon_{o,t}.
$$

This follows by summing the step inequalities. A fixed positive tolerance gives
a possible increase proportional to $T$, rather than a uniform infinite-time
bound. A uniform bound requires the explicit ceiling or a bounded cumulative
tolerance. Strict non-increase is obtained by setting each tolerance to zero.

## 4. Coordinate estimates and their limits

**Proposition 4.1: minimizing residuals.** If the quotient-residual comparison
in Section 3 holds, then for each observer and each of its observed coordinates,

$$
w_{o,k}|r_o(\omega')_k|
\le\Phi_o(\omega')\le\Phi_o(\omega)+\epsilon_o.
$$

**Proof.** The first term is one nonnegative summand in the weighted norm of
the minimizing residual. The second inequality is the assumed policy comparison.

The conclusion concerns $r_o(\omega')$, not $\pi_o\omega'$. Different observers
can select different minimizing residuals. Coordinate coverage alone does not
turn these observer-relative residuals into a single raw-coordinate bound.

**Counterexample 4.2: complete coverage with unbounded raw coordinates.**
Take one directed edge with $B=(-1,1)$, identity coordinate observation and
weight one. Every scalar field $\omega_t=(t)$ is $B(0,t)^T$, so

$$
\Phi(\omega_t)=0,\qquad \Gamma(\omega_t)=0
$$

when there are no faces. The observer covers the only coordinate. A transition
from zero to $\omega_t$ passes the residual comparisons and zero-ratio convention
for every $t$, while $|\omega_t|=|t|$ is arbitrarily large. The statement
$|\omega'_k|\le\Phi_o(\omega)+\epsilon_o$ is therefore false for quotient
residuals, even with complete coordinate coverage.

There is a valid raw-coordinate theorem for weighted norms. Define

$$
N_o(c)=\sum_{k\in I_o}w_{o,k}|c_k|.
$$

**Proposition 4.3: weighted input norms.** Suppose coverage is complete and
$N_o(c')\le N_o(c)+\epsilon_o$ for every observer. For every coordinate $k$
choose an observer with $k\in I_o$. Then

$$
w_{o,k}|c'_k|\le N_o(c)+\epsilon_o.
$$

**Proof.** The coordinate term is at most the full weighted input norm, which
is bounded by the assumed comparison. If $w_{o,k}\ge1$, the same budget bounds
$|c'_k|$. More generally divide by the specified positive weight.

This applies when no quotient minimization is performed, or when the supplied
vectors are explicitly the residuals to which the weighted norms apply. It does
not justify replacing $N_o$ by a quotient seminorm on arbitrary raw fields.

## 5. Transfer examples and candidate ranking

Complete coverage does not prohibit transfer between observed components. On
two disjoint cycle coordinates with weights $(2,1)$, changing $(1,0)$ to
$(0,1)$ reduces the weighted norm from two to one. Both coordinates are observed,
yet the defect changes location. To forbid that transfer, a policy must include
appropriate componentwise or partition constraints.

Coverage also matters for input norms. Observers that see only the first two
of three coordinates assign zero observed norm to $(0,0,K)$ for every $K$.
No bound on the third coordinate follows from those observations.

For a finite set of candidates that passed the specified tests, one possible
ranking score is

$$
L(o)=\max_{a\in\mathcal O}\Phi_a(\omega'_o)+
\frac{\lambda}{|\mathcal O|}\sum_{a\in\mathcal O}
 \bigl(S_{a,o}+R_a(\omega'_o)\bigr)+c_o,
$$

where $\lambda\ge0$, $c_o\ge0$ is a supplied cost, and $S_{a,o}\ge0$ is a
supplied constraint penalty. An implementation without a clause evaluator may
use $S_{a,o}=\min(\Phi_a(\omega'_o),1)$ as a surrogate; that surrogate is not
a count of violated clauses. Select a least-score candidate. An empty surviving
set produces no selection. These choices specify one algorithm, not an optimal
controller over an unspecified future trajectory.

## 6. Numerical and formal evidence

`code/mod_observer_robust_control_core.py` implements finite-observer comparisons
and a floating-point linear program when a matrix $B_o$ is supplied. This linear
program is a numerical computation, not an exact rational solver. The numerical
observer object checks matrix shapes but does not independently certify
$D_oB_o=0$; that identity is a hypothesis of the cochain interpretation and must
be checked separately for supplied matrices. The numerical
controller also permits its configured comparison margin on ratio and absolute
ceilings. To interpret those checks mathematically, use the corresponding
inflated ceilings or set the comparison margin to zero; the observer's residual
tolerance remains a separate parameter.

`lean4/ObserverRobustControlCore.lean` and `lean4/JointDetectorAdequacy.lean`
verify statements about integer vectors, natural-number weights and weighted
input norms. Their coordinate estimate instantiates Proposition 4.3, not a
raw-coordinate theorem for a quotient linear program. The zero-weight entries
in their finite examples represent omitted coordinates. The supplied census
records the actual declaration set and admitted kernel axioms.

The tests include the quotient/raw-coordinate counterexample and distinguish
numerical LP observations from exact arithmetic identities. A successful
finite test run does not establish statements about undeclared observers.

## 7. Discussion

The policy controls precisely the diagnostics it compares. Quotient residuals
ignore removable components; raw weighted norms do not. Complete coordinate
coverage helps obtain coordinate estimates for raw input norms, but it cannot
bound arbitrary components removed by quotient minimization. Neither condition
prevents all transfers, constraint deletion or divergence under an unbounded
cumulative tolerance. Those properties require additional hypotheses and checks.

## Publication information

Version DOI: [10.5281/zenodo.23604797](https://doi.org/10.5281/zenodo.23604797).
Concept DOI: [10.5281/zenodo.20652483](https://doi.org/10.5281/zenodo.20652483).
The public record identifies the October 23, 2026 edition as version 2.1.3.

## References

1. S. Boyd and L. Vandenberghe, *Convex Optimization*, Cambridge University Press,
   2004. [Author-hosted book](https://web.stanford.edu/~boyd/cvxbook/).
2. A. Hatcher, *Algebraic Topology*, Cambridge University Press, 2002, Section 3.1.
   [Author-hosted book](https://pi.math.cornell.edu/~hatcher/AT/ATpage.html).

```

## `atlas/archive/070_pea/140_observer_robust_control_of_obstruction_diagnostics/observer_control.tex`

- original: `atlas/archive/070_pea/140_observer_robust_control_of_obstruction_diagnostics/observer_control.tex`
- sha256: `bf79accde83bfbcaedf1889aaea3673e9b41247ead7e61bbeaf4544a09c1e962`
- words: 1417

```tex
% manuscript-sha256: 8240b49b7e9dbb5f6287244437d91de9c1ee5731189b922f3fbf47d29889891a
% Options for packages loaded elsewhere
\PassOptionsToPackage{unicode}{hyperref}
\PassOptionsToPackage{hyphens}{url}
\documentclass[
]{article}
\usepackage{xcolor}
\usepackage[margin=0.9in]{geometry}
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
  \setmainfont[]{Times New Roman}
  \setmonofont[]{Consolas}
  \setmathfont[]{Latin Modern Math}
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
\setlength{\emergencystretch}{3em} % prevent overfull lines
\providecommand{\tightlist}{%
  \setlength{\itemsep}{0pt}\setlength{\parskip}{0pt}}
\usepackage{bookmark}
\IfFileExists{xurl.sty}{\usepackage{xurl}}{} % add URL line breaks if available
\urlstyle{same}
\hypersetup{
  hidelinks,
  pdfcreator={LaTeX via pandoc}}

\author{}
\date{}

\allowdisplaybreaks
\begin{document}

\begin{center}
{\LARGE\bfseries Observer-relative control of cochain residuals\par}
Jeremy H. Carroll\par
2026-10-23\par
Version 2.1.3\par
\end{center}

\subsection{Abstract}\label{abstract}

We study finite candidate-selection policies constrained by several
coordinate observers. Each observer specifies a projection, positive
weights, a space of removable differences and a closure map. The policy
bounds the observer-relative quotient residual, the closure residual and
their ratio. We distinguish two coordinate estimates: a weighted norm
bounds the coordinates of its input, whereas a quotient seminorm bounds
coordinates only of a selected minimizing residual. Complete coordinate
coverage does not remove this distinction. A one-edge example has zero
quotient residual and arbitrarily large raw coordinates, even with
complete observation. We give the corrected estimates, counterexamples
to stronger transfer claims and a finite ranking rule. The supplied Lean
development treats integer weighted norms; a numerical reference
implementation additionally evaluates projected quotient problems.

\subsection{1. Introduction}\label{introduction}

Several observation maps can impose simultaneous constraints on a
proposed repair. Such constraints are relative to the declared maps:
they do not establish stability under all possible measurements or
transformations. The mathematical question is what these inequalities
actually control.

Finite-dimensional quotient norms and linear-program duality are
standard {[}1{]}. The cochain condition used for closure residuals is
standard as well {[}2{]}. Our purpose is to specify a policy and
identify the distinction between coordinate coverage, residual bounds
and bounds on the original field. In particular, a bound on distance to
a subspace is not a bound on the vector itself.

\subsection{2. Observer data and
diagnostics}\label{observer-data-and-diagnostics}

Let \(\omega\in\mathbb R^m\) and let \(\mathcal O\) be a finite nonempty
family of observers. Observer \(o\) selects a coordinate set \(I_o\),
with coordinate restriction \(\pi_o\), positive weights \(w_{o,k}\) on
those coordinates, a linear map \(B_o\) into the observed coordinate
space, and a linear closure map \(D_o\). Assume \(D_oB_o=0\). Choose
positive face weights \(v_{o,j}\) when that space is nonzero.

Define

\[
\Phi_o(\omega)=\min_a\sum_{k\in I_o}w_{o,k}
 |(\pi_o\omega-B_oa)_k|,
\qquad
\Gamma_o(\omega)=\sum_jv_{o,j}|(D_o\pi_o\omega)_j|.
\]

The first minimum is attained because the image of \(B_o\) is a closed
subspace of a finite-dimensional normed space. Write
\(r_o(\omega)=\pi_o\omega-B_oa_o^*\) for a selected minimizing residual.
The closure residual is unchanged by subtracting \(B_oa_o^*\).

The family has complete coordinate coverage if
\(\bigcup_o I_o=\{1,\ldots,m\}\). This is a condition on the coordinate
restrictions. For arbitrary linear projections, a positivity statement
about coordinate weights is not a substitute for checking the common
kernel of the observation maps.

\subsection{3. A finite-observer policy}\label{a-finite-observer-policy}

Fix nonnegative tolerances \(\epsilon_o\), positive ceilings \(M\) and
\(R\), and nonnegative closure limits \(G\) and \(\delta\). For a
candidate \(\omega'\) require, for every observer,

\[
\Phi_o(\omega')\le\Phi_o(\omega)+\epsilon_o,\qquad
\Phi_o(\omega')\le M,
\]

\[
\Gamma_o(\omega')\le\Gamma_o(\omega)+\delta,\qquad
\Gamma_o(\omega')\le G.
\]

We also specify a resolution-dependent ratio

\[
R_o(\omega')=
\begin{cases}
\Gamma_o(\omega')/\Phi_o(\omega'),&\Phi_o(\omega')>\epsilon_o,\\
0,&\Phi_o(\omega')\le\epsilon_o\ \text{and}\ \Gamma_o(\omega')\le\epsilon_o,\\
+\infty,&\Phi_o(\omega')\le\epsilon_o<\Gamma_o(\omega'),
\end{cases}
\]

and require \(R_o(\omega')\le R\). This is a policy definition. Its
middle branch can differ from the exact positive-denominator ratio: for
\(\Phi=1/4000\), \(\Gamma=1/2000\) and \(\epsilon=1/1000\), it is zero
although \(\Gamma/\Phi=2\). Thus this test alone does not establish an
exact ratio ceiling.

After \(T\) transitions satisfying the first inequality,

\[
\Phi_o(\omega_T)\le\Phi_o(\omega_0)+
\sum_{t=0}^{T-1}\epsilon_{o,t}.
\]

This follows by summing the step inequalities. A fixed positive
tolerance gives a possible increase proportional to \(T\), rather than a
uniform infinite-time bound. A uniform bound requires the explicit
ceiling or a bounded cumulative tolerance. Strict non-increase is
obtained by setting each tolerance to zero.

\subsection{4. Coordinate estimates and their
limits}\label{coordinate-estimates-and-their-limits}

\textbf{Proposition 4.1: minimizing residuals.} If the quotient-residual
comparison in Section 3 holds, then for each observer and each of its
observed coordinates,

\[
w_{o,k}|r_o(\omega')_k|
\le\Phi_o(\omega')\le\Phi_o(\omega)+\epsilon_o.
\]

\textbf{Proof.} The first term is one nonnegative summand in the
weighted norm of the minimizing residual. The second inequality is the
assumed policy comparison.

The conclusion concerns \(r_o(\omega')\), not \(\pi_o\omega'\).
Different observers can select different minimizing residuals.
Coordinate coverage alone does not turn these observer-relative
residuals into a single raw-coordinate bound.

\textbf{Counterexample 4.2: complete coverage with unbounded raw
coordinates.} Take one directed edge with \(B=(-1,1)\), identity
coordinate observation and weight one. Every scalar field
\(\omega_t=(t)\) is \(B(0,t)^T\), so

\[
\Phi(\omega_t)=0,\qquad \Gamma(\omega_t)=0
\]

when there are no faces. The observer covers the only coordinate. A
transition from zero to \(\omega_t\) passes the residual comparisons and
zero-ratio convention for every \(t\), while \(|\omega_t|=|t|\) is
arbitrarily large. The statement
\(|\omega'_k|\le\Phi_o(\omega)+\epsilon_o\) is therefore false for
quotient residuals, even with complete coordinate coverage.

There is a valid raw-coordinate theorem for weighted norms. Define

\[
N_o(c)=\sum_{k\in I_o}w_{o,k}|c_k|.
\]

\textbf{Proposition 4.3: weighted input norms.} Suppose coverage is
complete and \(N_o(c')\le N_o(c)+\epsilon_o\) for every observer. For
every coordinate \(k\) choose an observer with \(k\in I_o\). Then

\[
w_{o,k}|c'_k|\le N_o(c)+\epsilon_o.
\]

\textbf{Proof.} The coordinate term is at most the full weighted input
norm, which is bounded by the assumed comparison. If \(w_{o,k}\ge1\),
the same budget bounds \(|c'_k|\). More generally divide by the
specified positive weight.

This applies when no quotient minimization is performed, or when the
supplied vectors are explicitly the residuals to which the weighted
norms apply. It does not justify replacing \(N_o\) by a quotient
seminorm on arbitrary raw fields.

\subsection{5. Transfer examples and candidate
ranking}\label{transfer-examples-and-candidate-ranking}

Complete coverage does not prohibit transfer between observed
components. On two disjoint cycle coordinates with weights \((2,1)\),
changing \((1,0)\) to \((0,1)\) reduces the weighted norm from two to
one. Both coordinates are observed, yet the defect changes location. To
forbid that transfer, a policy must include appropriate componentwise or
partition constraints.

Coverage also matters for input norms. Observers that see only the first
two of three coordinates assign zero observed norm to \((0,0,K)\) for
every \(K\). No bound on the third coordinate follows from those
observations.

For a finite set of candidates that passed the specified tests, one
possible ranking score is

\[
L(o)=\max_{a\in\mathcal O}\Phi_a(\omega'_o)+
\frac{\lambda}{|\mathcal O|}\sum_{a\in\mathcal O}
 \bigl(S_{a,o}+R_a(\omega'_o)\bigr)+c_o,
\]

where \(\lambda\ge0\), \(c_o\ge0\) is a supplied cost, and
\(S_{a,o}\ge0\) is a supplied constraint penalty. An implementation
without a clause evaluator may use \(S_{a,o}=\min(\Phi_a(\omega'_o),1)\)
as a surrogate; that surrogate is not a count of violated clauses.
Select a least-score candidate. An empty surviving set produces no
selection. These choices specify one algorithm, not an optimal
controller over an unspecified future trajectory.

\subsection{6. Numerical and formal
evidence}\label{numerical-and-formal-evidence}

\nolinkurl{code/mod_observer_robust_control_core.py} implements
finite-observer comparisons and a floating-point linear program when a
matrix \(B_o\) is supplied. This linear program is a numerical
computation, not an exact rational solver. The numerical observer object
checks matrix shapes but does not independently certify \(D_oB_o=0\);
that identity is a hypothesis of the cochain interpretation and must be
checked separately for supplied matrices. The numerical controller also
permits its configured comparison margin on ratio and absolute ceilings.
To interpret those checks mathematically, use the corresponding inflated
ceilings or set the comparison margin to zero; the observer's residual
tolerance remains a separate parameter.

\nolinkurl{lean4/ObserverRobustControlCore.lean} and
\nolinkurl{lean4/JointDetectorAdequacy.lean} verify statements about
integer vectors, natural-number weights and weighted input norms. Their
coordinate estimate instantiates Proposition 4.3, not a raw-coordinate
theorem for a quotient linear program. The zero-weight entries in their
finite examples represent omitted coordinates. The supplied census
records the actual declaration set and admitted kernel axioms.

The tests include the quotient/raw-coordinate counterexample and
distinguish numerical LP observations from exact arithmetic identities.
A successful finite test run does not establish statements about
undeclared observers.

\subsection{7. Discussion}\label{discussion}

The policy controls precisely the diagnostics it compares. Quotient
residuals ignore removable components; raw weighted norms do not.
Complete coordinate coverage helps obtain coordinate estimates for raw
input norms, but it cannot bound arbitrary components removed by
quotient minimization. Neither condition prevents all transfers,
constraint deletion or divergence under an unbounded cumulative
tolerance. Those properties require additional hypotheses and checks.

\subsection{Publication information}\label{publication-information}

Version DOI:
\href{https://doi.org/10.5281/zenodo.23604797}{10.5281/zenodo.23604797}.
Concept DOI:
\href{https://doi.org/10.5281/zenodo.20652483}{10.5281/zenodo.20652483}.
The public record identifies the October 23, 2026 edition as version
2.1.3.

\subsection{References}\label{references}

\begin{enumerate}
\def\labelenumi{\arabic{enumi}.}
\tightlist
\item
  S. Boyd and L. Vandenberghe, \emph{Convex Optimization}, Cambridge
  University Press,

  \begin{enumerate}
  \def\labelenumii{\arabic{enumii}.}
  \setcounter{enumii}{2003}
  \tightlist
  \item
    \href{https://web.stanford.edu/~boyd/cvxbook/}{Author-hosted book}.
  \end{enumerate}
\item
  A. Hatcher, \emph{Algebraic Topology}, Cambridge University Press,
  2002, Section 3.1.
  \href{https://pi.math.cornell.edu/~hatcher/AT/ATpage.html}{Author-hosted
  book}.
\end{enumerate}

\end{document}

```

## `atlas/archive/070_pea/140_observer_robust_control_of_obstruction_diagnostics/observer_control.zip.sha256`

- original: `atlas/archive/070_pea/140_observer_robust_control_of_obstruction_diagnostics/observer_control.zip.sha256`
- sha256: `8b90b0927a0f91fbe8109f2ad3179b06889b81e98b5ad8d403ce5f84ec85bef5`
- words: 2

```text
fa415fcc70531ecc18245ab020b25db10c2f4ddad598b3f8884fdd8f6eaaa128  observer_control.zip

```

## `atlas/archive/070_pea/140_observer_robust_control_of_obstruction_diagnostics/observer_control_change_log.md`

- original: `atlas/archive/070_pea/140_observer_robust_control_of_obstruction_diagnostics/observer_control_change_log.md`
- sha256: `81d004712c359a18fd443aa22fe2485e17913d1f62a915231edfa617c4a2e64f`
- words: 151

```markdown
# Revision history

## Version 2.1.3 — 2026-10-23

- Prepared republication metadata and reader-facing artifacts for this date.
- Retained mathematical claims, proof scope and the Lean 4.35.0 pin.
- Initial preparation preserved the earlier package before DOI assignment.
- Recorded published DOI `10.5281/zenodo.23604797` and corrected its concept DOI to `10.5281/zenodo.20652483`, verified against Zenodo and DataCite.
- Preserved the downloaded published PDF and ZIP, which matched the pre-refresh local bytes. Rebuilt local DOI-bearing artifacts; no replacement upload was performed.

## Version 2.1.2 — 2026-10-16

- Rewrote the manuscript as public mathematical exposition with explicit
  hypotheses, proofs, counterexamples and implementation boundaries.
- Removed unsupported external formal-source references and unverified
  scholarly citations from the current paper.
- Added source-bound TeX/PDF rendering, complete local declaration auditing,
  reproducibility instructions and a sealed archive of the revised sources.
- Retained previous release bytes outside the new public archive. No new
  Zenodo record or DOI is asserted.

```

## `atlas/archive/070_pea/140_observer_robust_control_of_obstruction_diagnostics/pyproject.toml`

- original: `atlas/archive/070_pea/140_observer_robust_control_of_obstruction_diagnostics/pyproject.toml`
- sha256: `e12b75f86e9b038b49b28f94598e14304fbcccf3c291f86119fd26c8a4d0a784`
- words: 59

```text
[build-system]
requires = ["setuptools>=61"]
build-backend = "setuptools.build_meta"

[project]
name = "paper-019-observer-control"
version = "2.1.3"
description = "Observer-relative control of cochain residuals"
readme = "README.md"
requires-python = ">=3.12"
dependencies = ["numpy>=1.26", "scipy>=1.11"]

[project.optional-dependencies]
dev = ["pytest>=8.3,<10"]

[tool.setuptools]
package-dir = {"" = "code"}
py-modules = ["mod_observer_robust_control_core", "deposit_paths"]

[tool.pytest.ini_options]
testpaths = ["code/tests"]
pythonpath = ["code"]

[tool.ruff]
target-version = "py312"
line-length = 100

```

## `atlas/archive/070_pea/140_observer_robust_control_of_obstruction_diagnostics/README.md`

- original: `atlas/archive/070_pea/140_observer_robust_control_of_obstruction_diagnostics/README.md`
- sha256: `6daac7378944ef8ba813fc0584f39394a9c60312c8523f5cd31a3dc020ee2b7e`
- words: 287

```markdown
# Observer-relative control of cochain residuals

Jeremy H. Carroll. Version 2.1.3, 2026-10-23.

Read [observer_control.md](observer_control.md) or `observer_control.pdf`. The archive is `observer_control.zip` and its
checksum sidecar is `observer_control.zip.sha256`. Published version DOI: [10.5281/zenodo.23604797](https://doi.org/10.5281/zenodo.23604797). The local package now records the DOI and corrected concept lineage; these refreshed files have not been uploaded to replace the deposited files.

Coordinate coverage does not bound raw cochains by a quotient residual. The corrected theorem bounds selected residuals, or raw vectors under an explicit weighted-input-norm assumption. The reference linear program uses floating-point arithmetic.

## Reproduction

``​`text
python -m pip install ".[dev]"
python -m pytest code/tests -p no:cacheprovider --runxfail
python verify_deposit.py --lean --require-archive
``​`

See [the quick start](docs/quick_start.md), [description](docs/descriptions.md)
and [references](docs/references.md). The two checksum manifests cover the
complete payload. Archive verification checks the complete deterministic ZIP,
its member bytes and its external SHA-256 sidecar.

## Licenses

| Material | License |
| --- | --- |
| Manuscript, renders and documentation | CC-BY-4.0, see LICENSE |
| Software, tests and Lean sources | Apache-2.0, see LICENSE-CODE |

Previous sources and identifiers are retained under `_support/history/` in the
research checkout. That directory is excluded from the new public archive.
It is not a dependency of the extracted package.

## Version lineage

The current record is [10.5281/zenodo.23604797](https://doi.org/10.5281/zenodo.23604797), under concept DOI
[10.5281/zenodo.20652483](https://doi.org/10.5281/zenodo.20652483). Both were verified against Zenodo and DataCite on 2026-10-23. The registry labels this edition `v2.1.3 Pre-Print`; the package uses semantic version `2.1.3`.

The earlier package cited record `10.5281/zenodo.20214468` and concept `10.5281/zenodo.20214467`. Those remain historical identifiers, not the current record's concept lineage. The [publication record](docs/publication_record.json) binds the downloaded published PDF and ZIP, which matched the local files before this DOI refresh.

For an extracted download whose ZIP remains in its parent directory, use
`python verify_deposit.py --lean --archive ../observer_control.zip`.

```

## `atlas/archive/070_pea/140_observer_robust_control_of_obstruction_diagnostics/release_identity.json`

- original: `atlas/archive/070_pea/140_observer_robust_control_of_obstruction_diagnostics/release_identity.json`
- sha256: `ba1d38d280c6e2580d7782889e35062b74f158e713f4915650420a1e282d28b6`
- words: 70

```json
{
  "title": "Observer-relative control of cochain residuals",
  "version": "2.1.3",
  "publication_date": "2026-10-23",
  "manuscript": "observer_control.md",
  "archive": "observer_control.zip",
  "creators": [
    {
      "name": "Carroll, Jeremy H."
    }
  ],
  "upload_type": "publication",
  "publication_type": "preprint",
  "component_licenses": {
    "text": "CC-BY-4.0",
    "software": "Apache-2.0"
  },
  "doi": "10.5281/zenodo.23604797",
  "concept_doi": "10.5281/zenodo.20652483",
  "status": "published_record_verified",
  "external_deposit_performed": false,
  "prior_record_verification": {
    "record_doi": "10.5281/zenodo.20214468",
    "concept_doi": "10.5281/zenodo.20214467",
    "source": "https://api.datacite.org/dois/10.5281/zenodo.20214468",
    "verified_on": "2026-10-16"
  },
  "source_baseline_commit": "a93efbd5f432bc91f88e27d85c1ad99436147b52",
  "local_artifact_state": "doi_metadata_refresh_not_uploaded",
  "current_record_verification": {
    "record": "docs/publication_record.json",
    "source": "https://zenodo.org/api/records/23604797",
    "datacite_source": "https://api.datacite.org/dois/10.5281/zenodo.23604797",
    "verified_on": "2026-10-23"
  }
}

```

## `atlas/archive/070_pea/140_observer_robust_control_of_obstruction_diagnostics/render_binding.json`

- original: `atlas/archive/070_pea/140_observer_robust_control_of_obstruction_diagnostics/render_binding.json`
- sha256: `d388373bc459a7d0e16ac978730506c14a36f479cfbd8416486a9e4441629d36`
- words: 39

```json
{
  "source": "observer_control.md",
  "tex": "observer_control.tex",
  "pdf": "observer_control.pdf",
  "sha256": {
    "observer_control.md": "8240b49b7e9dbb5f6287244437d91de9c1ee5731189b922f3fbf47d29889891a",
    "observer_control.tex": "bf79accde83bfbcaedf1889aaea3673e9b41247ead7e61bbeaf4544a09c1e962",
    "observer_control.pdf": "4abd0d9fbe31cb73eb446e457d3a63cc3352fbed9f475c4975b9edeac883c4c0",
    "scripts/build_pdf.py": "c39dd7c84fa3bd3a108bff9fb7f50bdc22327943407bb33109dae6f61611f2b4",
    "scripts/paper_code_wrap.lua": "49aa40211133c471072887d6b4d86b20456af19c69af1e9c41e336041fd8d051"
  },
  "pages": 3,
  "missing_glyphs": 0,
  "overfull_hbox_gt_10pt": 0,
  "pandoc": "pandoc 3.7.0.2",
  "xelatex": "MiKTeX-XeTeX 4.16 (MiKTeX 25.12)",
  "passes": 3,
  "formal_replay": "NOT_PERFORMED"
}

```

## `atlas/archive/070_pea/140_observer_robust_control_of_obstruction_diagnostics/SHA256SUMS`

- original: `atlas/archive/070_pea/140_observer_robust_control_of_obstruction_diagnostics/SHA256SUMS`
- sha256: `e2fe9d25b8733baf65ad998a020f4296b49f1a31f47255a45b6bacb1d6bb4c8b`
- words: 80

```text
48747480eddba024928d03be9bf83dc579e5515768647507a767e8187a85c9ab  .gitattributes
590de1f3ea216ac09f26b7369e18a1e12b0d97260d4581524504f3d93ea106ad  CITATION.cff
9e5f1b3c610b9c2da5c313bf81d577a7d1acec686bdb0384edefa6df0f90cd94  LICENSE
dd34e7cd31897051ac37dc4f90708b1f120c778c6261c057122a47c9c050f338  LICENSE-CODE
eb43d2b15cf3237ff70dc2a739e7230de9f4627ea0514d3c7585cb0a1579f2a1  MANIFEST.sha256
6daac7378944ef8ba813fc0584f39394a9c60312c8523f5cd31a3dc020ee2b7e  README.md
c109aca88bc747b8578442a644adbdb6378a2bf8f42a95c14840535494898892  code/deposit_paths.py
a073a4a5fa9721c67bdded2ef106821045cb5137228144a2c8273ace243dd244  code/mod_observer_robust_control_core.py
e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855  code/tests/__init__.py
8ee9533ae953380bf7174e227433e89d1a48ba0d6886027b891e18c5e69af1f6  code/tests/test_coordinate_scope.py
d198a58068448c4ad421f5e1b518960735036cf113d999e8e7bd8b7b85cac061  code/tests/test_observer_robust_control.py
a7778c55faceb5749021658436e56a2b8ae7736e97bec4d61d416b493397551a  code/tests/test_release_envelope.py
58cc0383ef66c6e5e015ef1acf6788f8707e87c2f517005a0d066745a6be57f5  docs/descriptions.md
1b3d0a7473fd31feaca89275e590da9a8eb691742cb11a5c8dab8380286c24dd  docs/keywords.md
c706361b9ed6b2a9cd427ad847fee9e8b06ac6231923a750e2c5dad3d641aee8  docs/publication_record.json
5b97fa748af16489b4bfca4d8a2e7bc7f4c3ef6018c640408d0892a39dcc41f0  docs/quick_start.md
eab74a962ed55b7d60a6ed5bbba54919936737c2753cab99fa2b857edb6e311f  docs/references.md
3ac3c5eaafeb7df371b9a12145f3786a1f6b3ab638e3c138ac7d853ede366d25  lean4/Census.lean
a5b53fbb99a2a1d8f9d143c5c911961660d8e90b7577cde56a6191c697f48dab  lean4/JointDetectorAdequacy.lean
fa5e5a6ada5304d4fe1576e57f6712624b2465b06d0e99cdc534f98cf387cbc0  lean4/ObserverRobustControlCore.lean
0577b69b14981831dcba6919366c7a7d91bc7b70648c9e95839b29f12e5b5f9e  lean4/axiom_binding.json
9e82f2d3151f87fe9cb2131116c481459b67a9fe31cde1a859b7f390b845bf73  lean4/axiom_report.txt
9bb2dc663406c9706067297da0455ea30d63065bf9b2c8f2514e3670b850ad86  lean4/lake-manifest.json
8de736e18723e6473e332d1249889ed458fc3ad65588a8f2a53e3d7f2ca88ad9  lean4/lakefile.lean
ca5f1f601d34c49079e38d7e7041eb0f2a9c227fbc1df0f404820069a052330c  lean4/lean-toolchain
8240b49b7e9dbb5f6287244437d91de9c1ee5731189b922f3fbf47d29889891a  observer_control.md
4abd0d9fbe31cb73eb446e457d3a63cc3352fbed9f475c4975b9edeac883c4c0  observer_control.pdf
bf79accde83bfbcaedf1889aaea3673e9b41247ead7e61bbeaf4544a09c1e962  observer_control.tex
81d004712c359a18fd443aa22fe2485e17913d1f62a915231edfa617c4a2e64f  observer_control_change_log.md
e12b75f86e9b038b49b28f94598e14304fbcccf3c291f86119fd26c8a4d0a784  pyproject.toml
ba1d38d280c6e2580d7782889e35062b74f158e713f4915650420a1e282d28b6  release_identity.json
d388373bc459a7d0e16ac978730506c14a36f479cfbd8416486a9e4441629d36  render_binding.json
c39dd7c84fa3bd3a108bff9fb7f50bdc22327943407bb33109dae6f61611f2b4  scripts/build_pdf.py
49aa40211133c471072887d6b4d86b20456af19c69af1e9c41e336041fd8d051  scripts/paper_code_wrap.lua
e70ac60626e51034c3feff95fd68054bec6c949cd600eedafa1dbbc11b837527  scripts/regen_sha256sums.py
1b00949fdf8f1e9af56db87c0923a7b9d4f2418bc8e467faf12e75791fd1f886  tools/rebuild_release.py
d28818649897af1e24e5e12325941e40a7373b772224b2eb492e3ab91e5bba7f  tools/replay_lean_axiom_census.py
0b5e2ffb2e22c20192af97e018bd6a48e9528ebff951d47fc0cfd6c567f471ec  tools/validate_release.py
f9f458cb87729fa9e513ceba6577bcf7d7beddcda4b10bfabaed785d130a2498  verify_deposit.py
e3ed728f1d7ad887076e57600b5f44218f74afb156621c78f156e194ad9c2e64  zenodo_metadata.json

```

## `atlas/archive/070_pea/140_observer_robust_control_of_obstruction_diagnostics/zenodo_metadata.json`

- original: `atlas/archive/070_pea/140_observer_robust_control_of_obstruction_diagnostics/zenodo_metadata.json`
- sha256: `e3ed728f1d7ad887076e57600b5f44218f74afb156621c78f156e194ad9c2e64`
- words: 254

```json
{
  "title": "Observer-relative control of cochain residuals",
  "upload_type": "publication",
  "publication_type": "preprint",
  "creators": [
    {
      "name": "Carroll, Jeremy H."
    }
  ],
  "publication_date": "2026-10-23",
  "version": "2.1.3",
  "language": "eng",
  "access_right": "open",
  "license": "cc-by-4.0",
  "description": "We study finite candidate-selection policies constrained by several coordinate\nobservers. Each observer specifies a projection, positive weights, a space of\nremovable differences and a closure map. The policy bounds the observer-relative\nquotient residual, the closure residual and their ratio. We distinguish two\ncoordinate estimates: a weighted norm bounds the coordinates of its input,\nwhereas a quotient seminorm bounds coordinates only of a selected minimizing\nresidual. Complete coordinate coverage does not remove this distinction.\nA one-edge example has zero quotient residual and arbitrarily large raw\ncoordinates, even with complete observation. We give the corrected estimates,\ncounterexamples to stronger transfer claims and a finite ranking rule. The\nsupplied Lean development treats integer weighted norms; a numerical reference\nimplementation additionally evaluates projected quotient problems.\n\nCoordinate coverage does not bound raw cochains by a quotient residual. The corrected theorem bounds selected residuals, or raw vectors under an explicit weighted-input-norm assumption. The reference linear program uses floating-point arithmetic.",
  "keywords": [
    "coordinate observers",
    "quotient seminorm",
    "weighted norm",
    "residual control",
    "coordinate coverage",
    "linear programming"
  ],
  "notes": "Manuscript and documentation: CC-BY-4.0. Software and tests: Apache-2.0. Published record DOI and concept DOI verified on 2026-10-23. This local DOI metadata refresh has not replaced the files deposited on Zenodo.",
  "related_identifiers": [
    {
      "identifier": "https://web.stanford.edu/~boyd/cvxbook/",
      "relation": "cites",
      "resource_type": "publication-book",
      "scheme": "url"
    },
    {
      "identifier": "https://pi.math.cornell.edu/~hatcher/AT/ATpage.html",
      "relation": "cites",
      "resource_type": "publication-book",
      "scheme": "url"
    },
    {
      "identifier": "10.5281/zenodo.20652483",
      "relation": "isVersionOf",
      "resource_type": "publication-preprint",
      "scheme": "doi"
    }
  ],
  "doi": "10.5281/zenodo.23604797"
}

```

## `atlas/archive/070_pea/140_observer_robust_control_of_obstruction_diagnostics/docs/descriptions.md`

- original: `atlas/archive/070_pea/140_observer_robust_control_of_obstruction_diagnostics/docs/descriptions.md`
- sha256: `58cc0383ef66c6e5e015ef1acf6788f8707e87c2f517005a0d066745a6be57f5`
- words: 368

```markdown
# Observer-relative control of cochain residuals

Subtitle: A finite mathematical construction with explicit evidence boundaries

## Abstract

We study finite candidate-selection policies constrained by several coordinate
observers. Each observer specifies a projection, positive weights, a space of
removable differences and a closure map. The policy bounds the observer-relative
quotient residual, the closure residual and their ratio. We distinguish two
coordinate estimates: a weighted norm bounds the coordinates of its input,
whereas a quotient seminorm bounds coordinates only of a selected minimizing
residual. Complete coordinate coverage does not remove this distinction.
A one-edge example has zero quotient residual and arbitrarily large raw
coordinates, even with complete observation. We give the corrected estimates,
counterexamples to stronger transfer claims and a finite ranking rule. The
supplied Lean development treats integer weighted norms; a numerical reference
implementation additionally evaluates projected quotient problems.

## Why This Matters

The paper distinguishes what its diagnostic inequalities measure from stronger
claims that do not follow. Explicit definitions and counterexamples make the
selection policy and its limits inspectable.

## Core Theorems

The numbered propositions and proofs in the manuscript state their domains and
hypotheses. The revision separates quotient residuals, input norms, discrete
formal lemmas and numerical evaluations rather than treating them as equivalent.

## Formal Verification and Computational Artifacts

The package includes source code, tests, a pinned standalone Lean project, an
explicit declaration census and source-bound rendered files. The quick start
gives commands for replay. Each formal result retains the scope described in the
manuscript; test outcomes do not supply a theorem beyond that scope.

## Scope Boundaries and Non-Claims

Coordinate coverage does not bound raw cochains by a quotient residual. The corrected theorem bounds selected residuals, or raw vectors under an explicit weighted-input-norm assumption. The reference linear program uses floating-point arithmetic.

## Reproduction

See [quick_start.md](quick_start.md) for installation, tests, the Lean census,
rendering and independent archive checks. The manuscript and documentation use
CC-BY-4.0; software and tests use Apache-2.0.

## Related Identifiers and Citations

Verified scholarly sources are listed in [references.md](references.md).
The version DOI is [10.5281/zenodo.23604797](https://doi.org/10.5281/zenodo.23604797); its verified concept DOI is [10.5281/zenodo.20652483](https://doi.org/10.5281/zenodo.20652483). Zenodo and DataCite identify this as the published October 23, 2026 edition. Earlier package identifiers remain historical and are not asserted as the current concept lineage.

```

## `atlas/archive/070_pea/140_observer_robust_control_of_obstruction_diagnostics/docs/keywords.md`

- original: `atlas/archive/070_pea/140_observer_robust_control_of_obstruction_diagnostics/docs/keywords.md`
- sha256: `1b3d0a7473fd31feaca89275e590da9a8eb691742cb11a5c8dab8380286c24dd`
- words: 20

```markdown
# Keywords

- coordinate observers
- quotient seminorm
- weighted norm
- residual control
- coordinate coverage
- linear programming

```

## `atlas/archive/070_pea/140_observer_robust_control_of_obstruction_diagnostics/docs/publication_record.json`

- original: `atlas/archive/070_pea/140_observer_robust_control_of_obstruction_diagnostics/docs/publication_record.json`
- sha256: `c706361b9ed6b2a9cd427ad847fee9e8b06ac6231923a750e2c5dad3d641aee8`
- words: 112

```json
{
  "schema": "observer-control.publication-record.v1",
  "verified_on": "2026-10-23",
  "record_id": "23604797",
  "record_doi": "10.5281/zenodo.23604797",
  "concept_doi": "10.5281/zenodo.20652483",
  "status": "published",
  "datacite_state": "findable",
  "record_url": "https://zenodo.org/records/23604797",
  "doi_url": "https://doi.org/10.5281/zenodo.23604797",
  "registry_title": "Observer - Relative Control of Cochain Residuals",
  "registry_version": "v2.1.3 Pre-Print",
  "publication_date": "2026-10-23",
  "sources": [
    {
      "url": "https://zenodo.org/api/records/23604797",
      "sha256": "c074879647434a427c37e7ea7a6d56d77459776798373108444e46dd1b1e6e6f"
    },
    {
      "url": "https://api.datacite.org/dois/10.5281/zenodo.23604797",
      "sha256": "cfef9e37951d5a44178e7f31427fbc290a2cc76fbdc7da91b494316cbcfc5be3"
    }
  ],
  "published_files": [
    {
      "name": "observer_control.pdf",
      "bytes": 102907,
      "md5": "md5:a85998bd6dd0398facc85ed1fb8362f4",
      "sha256": "c199bc68337b3078cb8f75b0b9eba7b3555c94d637f894736d20633e6b71af4d",
      "download_url": "https://zenodo.org/api/records/23604797/files/observer_control.pdf/content",
      "matched_local_before_refresh": true
    },
    {
      "name": "observer_control.zip",
      "bytes": 172208,
      "md5": "md5:2b311efca28142f49ef08bae80036e68",
      "sha256": "d2fb30c916a68862fb1b41f3703f68960afb4ab05f4cfda53e5a358adb85b3c6",
      "download_url": "https://zenodo.org/api/records/23604797/files/observer_control.zip/content",
      "matched_local_before_refresh": true
    }
  ],
  "local_refresh_uploaded": false,
  "scope": "Public record and downloaded file bytes verified. Refreshed local DOI metadata and renders have not been uploaded. Historical raw responses and published bytes are retained under _support, outside the deposit."
}

```

## `atlas/archive/070_pea/140_observer_robust_control_of_obstruction_diagnostics/docs/quick_start.md`

- original: `atlas/archive/070_pea/140_observer_robust_control_of_obstruction_diagnostics/docs/quick_start.md`
- sha256: `5b97fa748af16489b4bfca4d8a2e7bc7f4c3ef6018c640408d0892a39dcc41f0`
- words: 171

```markdown
# Reproduction

This is version 2.1.3, dated 2026-10-23, associated with DOI [10.5281/zenodo.23604797](https://doi.org/10.5281/zenodo.23604797). This local metadata refresh has not replaced the deposited files. Keep `observer_control.zip` and its `.sha256` sidecar in the same download
directory, extract the ZIP there, and enter the extracted package folder.

Use Python 3.12 or later with the dependencies in `pyproject.toml`:

``​`text
python -m pip install ".[dev]"
python -m pytest code/tests -p no:cacheprovider --runxfail
python verify_deposit.py --lean --archive ../observer_control.zip
``​`

Lean is pinned in `lean4/lean-toolchain` and has no external package dependency.
Run `python tools/replay_lean_axiom_census.py --check` to replay the declaration
census. The checker compares the requested names, allowed axioms and source
hashes; it does not turn discrete lemmas into unproved real-valued statements.

Rendering requires Pandoc, XeLaTeX, Times New Roman, Consolas and Latin Modern
Math. Run `python scripts/build_pdf.py` from the package root. A source edit
invalidates its render binding and checksum manifests. After all validation,
`python tools/rebuild_release.py` refreshes the archive; use `--check` for
read-only envelope verification. Tests and builds write only excluded caches
and scratch outputs. Checksum agreement establishes byte identity.

```

## `atlas/archive/070_pea/140_observer_robust_control_of_obstruction_diagnostics/docs/references.md`

- original: `atlas/archive/070_pea/140_observer_robust_control_of_obstruction_diagnostics/docs/references.md`
- sha256: `eab74a962ed55b7d60a6ed5bbba54919936737c2753cab99fa2b857edb6e311f`
- words: 29

```markdown
# References

1. S. Boyd and L. Vandenberghe, *Convex Optimization*, Cambridge University Press,
   2004. [Author-hosted book](https://web.stanford.edu/~boyd/cvxbook/).
2. A. Hatcher, *Algebraic Topology*, Cambridge University Press, 2002, Section 3.1.
   [Author-hosted book](https://pi.math.cornell.edu/~hatcher/AT/ATpage.html).

```

## `atlas/archive/070_pea/140_observer_robust_control_of_obstruction_diagnostics/lean4/axiom_binding.json`

- original: `atlas/archive/070_pea/140_observer_robust_control_of_obstruction_diagnostics/lean4/axiom_binding.json`
- sha256: `0577b69b14981831dcba6919366c7a7d91bc7b70648c9e95839b29f12e5b5f9e`
- words: 54

```json
{
  "declarations": [
    "ObserverRobustControl.JointlyAdequate",
    "ObserverRobustControl.bundle_relative_non_tearing",
    "ObserverRobustControl.bundle_non_tearing_unit_bound",
    "ObserverRobustControl.transfer_detected_and_rejected",
    "ObserverRobustControl.O1",
    "ObserverRobustControl.O2",
    "ObserverRobustControl.O3",
    "ObserverRobustControl.blindBundle",
    "ObserverRobustControl.adequateBundle",
    "ObserverRobustControl.blindBundle_unmonitored_coord2",
    "ObserverRobustControl.blind_transfer_admitted",
    "ObserverRobustControl.adequate_bundle_rejects_transfer",
    "ObserverRobustControl.adequateBundle_is_jointly_adequate",
    "ObserverRobustControl.worstPhi",
    "ObserverRobustControl.CeilingAdmitted",
    "ObserverRobustControl.worstPhi_ge_mem",
    "ObserverRobustControl.ceiling_bounds_each",
    "ObserverRobustControl.excess_not_ceiling",
    "ObserverRobustControl.empty_not_jointly_adequate",
    "ObserverRobustControl.getCoord",
    "ObserverRobustControl.weightedNorm",
    "ObserverRobustControl.totalNorm",
    "ObserverRobustControl.Observer",
    "ObserverRobustControl.ObserverBundle",
    "ObserverRobustControl.AdmissibleObserver",
    "ObserverRobustControl.BundleAdmissible",
    "ObserverRobustControl.coord_le_weightedNorm",
    "ObserverRobustControl.observer_bounds_coordinate"
  ],
  "source_sha256": {
    "lean4/Census.lean": "3ac3c5eaafeb7df371b9a12145f3786a1f6b3ab638e3c138ac7d853ede366d25",
    "lean4/JointDetectorAdequacy.lean": "a5b53fbb99a2a1d8f9d143c5c911961660d8e90b7577cde56a6191c697f48dab",
    "lean4/lakefile.lean": "8de736e18723e6473e332d1249889ed458fc3ad65588a8f2a53e3d7f2ca88ad9",
    "lean4/ObserverRobustControlCore.lean": "fa5e5a6ada5304d4fe1576e57f6712624b2465b06d0e99cdc534f98cf387cbc0",
    "lean4/lean-toolchain": "ca5f1f601d34c49079e38d7e7041eb0f2a9c227fbc1df0f404820069a052330c",
    "lean4/lake-manifest.json": "9bb2dc663406c9706067297da0455ea30d63065bf9b2c8f2514e3670b850ad86",
    "tools/replay_lean_axiom_census.py": "d28818649897af1e24e5e12325941e40a7373b772224b2eb492e3ab91e5bba7f"
  },
  "axiom_report_sha256": "9e82f2d3151f87fe9cb2131116c481459b67a9fe31cde1a859b7f390b845bf73",
  "toolchain": "leanprover/lean4:v4.35.0"
}

```

## `atlas/archive/070_pea/140_observer_robust_control_of_obstruction_diagnostics/lean4/axiom_report.txt`

- original: `atlas/archive/070_pea/140_observer_robust_control_of_obstruction_diagnostics/lean4/axiom_report.txt`
- sha256: `9e82f2d3151f87fe9cb2131116c481459b67a9fe31cde1a859b7f390b845bf73`
- words: 149

```text
'ObserverRobustControl.JointlyAdequate' depends on axioms: []
'ObserverRobustControl.bundle_relative_non_tearing' depends on axioms: [Quot.sound, propext]
'ObserverRobustControl.bundle_non_tearing_unit_bound' depends on axioms: [Quot.sound, propext]
'ObserverRobustControl.transfer_detected_and_rejected' depends on axioms: [Quot.sound, propext]
'ObserverRobustControl.O1' depends on axioms: []
'ObserverRobustControl.O2' depends on axioms: []
'ObserverRobustControl.O3' depends on axioms: []
'ObserverRobustControl.blindBundle' depends on axioms: []
'ObserverRobustControl.adequateBundle' depends on axioms: []
'ObserverRobustControl.blindBundle_unmonitored_coord2' depends on axioms: [propext]
'ObserverRobustControl.blind_transfer_admitted' depends on axioms: [Quot.sound, propext]
'ObserverRobustControl.adequate_bundle_rejects_transfer' depends on axioms: [Quot.sound, propext]
'ObserverRobustControl.adequateBundle_is_jointly_adequate' depends on axioms: [Quot.sound, propext]
'ObserverRobustControl.worstPhi' depends on axioms: []
'ObserverRobustControl.CeilingAdmitted' depends on axioms: []
'ObserverRobustControl.worstPhi_ge_mem' depends on axioms: [propext]
'ObserverRobustControl.ceiling_bounds_each' depends on axioms: [propext]
'ObserverRobustControl.excess_not_ceiling' depends on axioms: [Quot.sound, propext]
'ObserverRobustControl.empty_not_jointly_adequate' depends on axioms: []
'ObserverRobustControl.getCoord' depends on axioms: []
'ObserverRobustControl.weightedNorm' depends on axioms: []
'ObserverRobustControl.totalNorm' depends on axioms: []
'ObserverRobustControl.Observer' depends on axioms: []
'ObserverRobustControl.ObserverBundle' depends on axioms: []
'ObserverRobustControl.AdmissibleObserver' depends on axioms: []
'ObserverRobustControl.BundleAdmissible' depends on axioms: []
'ObserverRobustControl.coord_le_weightedNorm' depends on axioms: [Quot.sound, propext]
'ObserverRobustControl.observer_bounds_coordinate' depends on axioms: [Quot.sound, propext]

```

## `atlas/archive/070_pea/140_observer_robust_control_of_obstruction_diagnostics/lean4/lake-manifest.json`

- original: `atlas/archive/070_pea/140_observer_robust_control_of_obstruction_diagnostics/lean4/lake-manifest.json`
- sha256: `9bb2dc663406c9706067297da0455ea30d63065bf9b2c8f2514e3670b850ad86`
- words: 12

```json
{"version": "1.2.0",
 "packagesDir": ".lake/packages",
 "packages": [],
 "name": "observer_robust_control",
 "lakeDir": ".lake",
 "fixedToolchain": false}

```

## `atlas/archive/070_pea/140_observer_robust_control_of_obstruction_diagnostics/_support/publication_review.md`

- original: `atlas/archive/070_pea/140_observer_robust_control_of_obstruction_diagnostics/_support/publication_review.md`
- sha256: `98d3f6390073cac85f46d9bffde08ab044a6b06c16e835818ba90db60fba52dd`
- words: 477

```markdown
# Publication preparation review

Reviewed 2026-10-16 against source baseline `a93efbd5f432bc91f88e27d85c1ad99436147b52`.

The public candidate is **Observer-relative control of cochain residuals**, version 2.1.2.
Its PDF is `observer_control.pdf`; its standalone archive is
`observer_control.zip`. No Zenodo upload or newly assigned version DOI is claimed.

## Mathematical and editorial changes

Removed the false inference from quotient residuals to raw coordinate bounds, even under complete observation. Added the exact one-edge counterexample and the valid residual/input-norm statements. Rejected negative costs, nonfinite current diagnostics and overflowed scores.

The public manuscript uses standard mathematical terminology and verified external
book references. Prior manuscripts, metadata and archives remain byte-for-byte
under `history/` and are excluded from the new ZIP. All deleted tracked publication
files were matched by SHA-256 against that historical copy.

## Executed validation

- Cold ZIP extraction: `python -I verify_deposit.py --lean --archive <original-archive>` passed.
- Each local `code/tests/test_*.py` was run separately with `--runxfail`, explicit writable `--basetemp`, and no cache plugin: **31 passed**, no skips.
- Pinned `leanprover/lean4:v4.33.1`: Lake build and a complete census of **28 explicit named declarations** replayed. Only the declared standard kernel axioms were allowed. Real-valued prose theorems are not represented as mechanized when the package only proves discrete cases.
- Isolated wheel installation with declared build dependencies and import from outside the repository passed.
- Markdown lint passed for all 28 active Markdown files across the four papers. Ruff correctness rules `E9,F63,F7,F82` passed for all 48 active Python files.
- PDF: **3 pages**, zero missing glyphs, zero overfull boxes above 10 pt. Every page was visually inspected. Source, TeX, PDF and renderer hashes agree.
- Complete ZIP bytes, Unix member attributes, membership, order, timestamps, both manifests and external sidecar agree with a deterministic reconstruction. Stale source, omitted census requests, extra files and resealed ZIP suffixes have rejecting regression tests.

Exact replay output, archive digest, render binding and the broader checklist
result are in [verification_results.json](verification_results.json).

## DOI lineage

DataCite verified the previous record `10.5281/zenodo.20214468`
and concept `10.5281/zenodo.20214467` on 2026-10-16. Metadata records both prior-version
and concept relationships. The new version DOI remains unassigned.

## Publication checklist limits

The repository's 52-item checklist on a clean extracted payload returned
**BLOCKED: 18 PASS, 3 FAIL, 25 NOT_VERIFIED, 6 NOT_APPLICABLE**.
The failures A03/D01/D03 require an internal mechanism inventory or retired claim
ledger and explicit test locators in public prose. The inventory rule requires
`AuthorityEffect: None`, which conflicts with the user's public-language boundary.
The public manuscript was not filled with that vocabulary to obtain a passing label.
The unverified entries include mathematical/referee assessment, runtime coverage,
render regeneration, visual review, execution evidence and author authorization;
this report records the executions actually performed without promoting imported
reports into independent verification. The package verifier is a separate bounded
integrity check and does pass.

The invoked [publication skill](../../../../../../.agents/skills/governance-research-paper-edit-publish/SKILL.md)
says publication “stops for the human author.” This is a prepared candidate for
author review, not a claim that all 52 obligations or external publication are complete.

```

## `atlas/archive/070_pea/140_observer_robust_control_of_obstruction_diagnostics/_support/verification_results.json`

- original: `atlas/archive/070_pea/140_observer_robust_control_of_obstruction_diagnostics/_support/verification_results.json`
- sha256: `e908cb83aed2664ed62d6a50347b5e059bd65bca5ae17178f9b38640b4091d48`
- words: 2260

```json
{
  "review_date": "2026-10-16",
  "source_baseline_commit": "a93efbd5f432bc91f88e27d85c1ad99436147b52",
  "publication_status": "PREPARED_REVISION_NOT_UPLOADED",
  "external_deposit_performed": false,
  "cold_archive_replay": {
    "paper": "019_observer_robust_control_of_obstruction_diagnostics",
    "verification_exit": 0,
    "tests_exit": 0,
    "verification_output": "OK: complete archive, sidecar and member bytes verified.\nOK: Manifest and two-way sweep checks passed.\nOK: Lean proofs and axiom census verified.\n\nVerification PASSED.\n",
    "test_output": "......                                                                   [100%]\n6 passed in 1.22s\n\n....................                                                     [100%]\n20 passed in 1.19s\n\n.....                                                                    [100%]\n5 passed in 1.57s\n",
    "archive_sha256": "4db7872577bcacfffa6d5a62dd76909fe5725d6300b5f33d62f9bb8d7fa20690"
  },
  "isolated_distribution_install": {
    "paper": "019_observer_robust_control_of_obstruction_diagnostics",
    "install_exit": 0,
    "install_output": "Using CPython 3.13.11 interpreter at: C:\\Users\\a343o\\source\\repos\\the_symbol_game\\.venv\\Scripts\\python.exe\nResolved 1 package in 2ms\n   Building paper-019-observer-control @ file:///C:/Users/a343o/.codex/worktrees/222a/the_symbol_game/omega_engine_atlas/coda_atlas/F004_papers/001_finite_obstruction_calculus/019_observer_robust_control_of_obstruction_diagnostics\n      Built paper-019-observer-control @ file:///C:/Users/a343o/.codex/worktrees/222a/the_symbol_game/omega_engine_atlas/coda_atlas/F004_papers/001_finite_obstruction_calculus/019_observer_robust_control_of_obstruction_diagnostics\nPrepared 1 package in 1.28s\nInstalled 1 package in 5ms\n + paper-019-observer-control==2.1.2 (from file:///C:/Users/a343o/.codex/worktrees/222a/the_symbol_game/omega_engine_atlas/coda_atlas/F004_papers/001_finite_obstruction_calculus/019_observer_robust_control_of_obstruction_diagnostics)\n",
    "import_exit": 0,
    "import_output": "C:\\Users\\a343o\\.codex\\visualizations\\2026\\10\\16\\01a145cd-4246-7653-965f-396e1a731f67\\installed-019\\mod_observer_robust_control_core.py\n"
  },
  "python_version": "3.13.11",
  "python_tests_passed": 31,
  "lean_toolchain": "leanprover/lean4:v4.33.1",
  "lean_declarations_audited": 28,
  "render": {
    "source": "observer_control.md",
    "tex": "observer_control.tex",
    "pdf": "observer_control.pdf",
    "sha256": {
      "observer_control.md": "aa20e9dad3ddc19a6d5b964bec0725fce0d037641b9efe8447aa375e2eaa5038",
      "observer_control.tex": "8ccc604a132ea2c5f3893e0c6247553e6f84b1452f9500b2da93e09286a3de1f",
      "observer_control.pdf": "ab927e1c5b6fbff8a91a5386491627c5fdd9f3a2afe3b27c95ba0fa543af1559",
      "scripts/build_pdf.py": "c39dd7c84fa3bd3a108bff9fb7f50bdc22327943407bb33109dae6f61611f2b4",
      "scripts/paper_code_wrap.lua": "49aa40211133c471072887d6b4d86b20456af19c69af1e9c41e336041fd8d051"
    },
    "pages": 3,
    "missing_glyphs": 0,
    "overfull_hbox_gt_10pt": 0,
    "pandoc": "pandoc 3.7.0.2",
    "xelatex": "MiKTeX-XeTeX 4.16 (MiKTeX 25.12)",
    "passes": 3,
    "formal_replay": "NOT_PERFORMED"
  },
  "visual_review": {
    "all_pages_inspected": true,
    "pages": 3,
    "finding": "No clipped mathematics, missing text or stranded references observed."
  },
  "lint": {
    "markdown_files_across_four_packages": 28,
    "markdown_exit": 0,
    "python_files_across_four_packages": 48,
    "ruff_rule_selection": "E9,F63,F7,F82",
    "ruff_exit": 0
  },
  "broader_republication_checklist": {
    "catalog_version": "omega.paper-republication-checklist.v1",
    "catalog_origin": "new enumeration derived from canonical A-I obligations",
    "snapshot_sha256": "9c5d0db77519665b0ad45ed6c465670b376d3362cc4f174338288ed93d03db0f",
    "files": [
      {
        "path": "LICENSE",
        "bytes": 18656,
        "sha256": "9e5f1b3c610b9c2da5c313bf81d577a7d1acec686bdb0384edefa6df0f90cd94"
      },
      {
        "path": "LICENSE-CODE",
        "bytes": 11347,
        "sha256": "dd34e7cd31897051ac37dc4f90708b1f120c778c6261c057122a47c9c050f338"
      },
      {
        "path": "MANIFEST.sha256",
        "bytes": 3238,
        "sha256": "95c78fecf841c66fb542f40ea5e0ece7a165a430cdd95f074d33d0ca2304b305"
      },
      {
        "path": "README.md",
        "bytes": 1884,
        "sha256": "ae9350ae3a79238fdd154d8a0522bb7bb482c6ab97455add85524c9d42183d41"
      },
      {
        "path": "SHA256SUMS",
        "bytes": 3320,
        "sha256": "cff79a855a28203cd2e56a82d9d15b5c1b85c52f2879200a84ddff1dd1bcf38d"
      },
      {
        "path": "code/deposit_paths.py",
        "bytes": 4124,
        "sha256": "c109aca88bc747b8578442a644adbdb6378a2bf8f42a95c14840535494898892"
      },
      {
        "path": "code/mod_observer_robust_control_core.py",
        "bytes": 19605,
        "sha256": "a073a4a5fa9721c67bdded2ef106821045cb5137228144a2c8273ace243dd244"
      },
      {
        "path": "code/tests/__init__.py",
        "bytes": 0,
        "sha256": "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"
      },
      {
        "path": "code/tests/test_coordinate_scope.py",
        "bytes": 2152,
        "sha256": "8ee9533ae953380bf7174e227433e89d1a48ba0d6886027b891e18c5e69af1f6"
      },
      {
        "path": "code/tests/test_observer_robust_control.py",
        "bytes": 21846,
        "sha256": "d198a58068448c4ad421f5e1b518960735036cf113d999e8e7bd8b7b85cac061"
      },
      {
        "path": "code/tests/test_release_envelope.py",
        "bytes": 3510,
        "sha256": "f5269d15270e9ddd44d9bd774d144e8dee62988b0e9308327c2e93facc410c05"
      },
      {
        "path": "docs/descriptions.md",
        "bytes": 2778,
        "sha256": "14f3f32f6a6cbef1926dcd9d7fc986880834c6dc7b456c32248636c7dcc18536"
      },
      {
        "path": "docs/keywords.md",
        "bytes": 133,
        "sha256": "1b3d0a7473fd31feaca89275e590da9a8eb691742cb11a5c8dab8380286c24dd"
      },
      {
        "path": "docs/quick_start.md",
        "bytes": 1281,
        "sha256": "07bc68953a1c145b1640b9a82be48136e878a17084eccf28a6465f27b4f317b6"
      },
      {
        "path": "docs/references.md",
        "bytes": 331,
        "sha256": "eab74a962ed55b7d60a6ed5bbba54919936737c2753cab99fa2b857edb6e311f"
      },
      {
        "path": "lean4/Census.lean",
        "bytes": 1583,
        "sha256": "3ac3c5eaafeb7df371b9a12145f3786a1f6b3ab638e3c138ac7d853ede366d25"
      },
      {
        "path": "lean4/JointDetectorAdequacy.lean",
        "bytes": 8033,
        "sha256": "a5b53fbb99a2a1d8f9d143c5c911961660d8e90b7577cde56a6191c697f48dab"
      },
      {
        "path": "lean4/ObserverRobustControlCore.lean",
        "bytes": 3553,
        "sha256": "fa5e5a6ada5304d4fe1576e57f6712624b2465b06d0e99cdc534f98cf387cbc0"
      },
      {
        "path": "lean4/axiom_binding.json",
        "bytes": 2225,
        "sha256": "8050c433646f78a5531995f4f964ab86635694960030c87208ea1cfdb836d9f7"
      },
      {
        "path": "lean4/axiom_report.txt",
        "bytes": 1992,
        "sha256": "9e82f2d3151f87fe9cb2131116c481459b67a9fe31cde1a859b7f390b845bf73"
      },
      {
        "path": "lean4/lake-manifest.json",
        "bytes": 155,
        "sha256": "9bb2dc663406c9706067297da0455ea30d63065bf9b2c8f2514e3670b850ad86"
      },
      {
        "path": "lean4/lakefile.lean",
        "bytes": 258,
        "sha256": "8de736e18723e6473e332d1249889ed458fc3ad65588a8f2a53e3d7f2ca88ad9"
      },
      {
        "path": "lean4/lean-toolchain",
        "bytes": 25,
        "sha256": "3aac669c7a910ec2389f4e4f921b605adf6ebf2d1e0c9b9cd0be4d33f3f5db71"
      },
      {
        "path": "observer_control.md",
        "bytes": 10018,
        "sha256": "aa20e9dad3ddc19a6d5b964bec0725fce0d037641b9efe8447aa375e2eaa5038"
      },
      {
        "path": "observer_control.pdf",
        "bytes": 102908,
        "sha256": "ab927e1c5b6fbff8a91a5386491627c5fdd9f3a2afe3b27c95ba0fa543af1559"
      },
      {
        "path": "observer_control.tex",
        "bytes": 12572,
        "sha256": "8ccc604a132ea2c5f3893e0c6247553e6f84b1452f9500b2da93e09286a3de1f"
      },
      {
        "path": "observer_control_change_log.md",
        "bytes": 574,
        "sha256": "8a72e5961069469535c45c7f7b9237fc2664471f3d7e28fa99e4a23bb6600843"
      },
      {
        "path": "pyproject.toml",
        "bytes": 612,
        "sha256": "c06789bc916726333fd68c70270549a9a9d9a2def46418227ca8080debdd8318"
      },
      {
        "path": "release_identity.json",
        "bytes": 852,
        "sha256": "120d6720c5a0b0bb12f37fe0d37b8719552363153f98c1452ea17011b73c29bb"
      },
      {
        "path": "render_binding.json",
        "bytes": 805,
        "sha256": "24e600f296c82bdcb179d469d27c0adc06930cfea78c5568642e2dc44d694b3f"
      },
      {
        "path": "scripts/build_pdf.py",
        "bytes": 3405,
        "sha256": "c39dd7c84fa3bd3a108bff9fb7f50bdc22327943407bb33109dae6f61611f2b4"
      },
      {
        "path": "scripts/paper_code_wrap.lua",
        "bytes": 244,
        "sha256": "49aa40211133c471072887d6b4d86b20456af19c69af1e9c41e336041fd8d051"
      },
      {
        "path": "scripts/regen_sha256sums.py",
        "bytes": 3171,
        "sha256": "e70ac60626e51034c3feff95fd68054bec6c949cd600eedafa1dbbc11b837527"
      },
      {
        "path": "tools/rebuild_release.py",
        "bytes": 14770,
        "sha256": "1b00949fdf8f1e9af56db87c0923a7b9d4f2418bc8e467faf12e75791fd1f886"
      },
      {
        "path": "tools/replay_lean_axiom_census.py",
        "bytes": 4534,
        "sha256": "d28818649897af1e24e5e12325941e40a7373b772224b2eb492e3ab91e5bba7f"
      },
      {
        "path": "tools/validate_release.py",
        "bytes": 3796,
        "sha256": "a8d0c1f9be1a04f95e4efdb373ad3daa17d34c1547de1a942d5dc4edb6a01425"
      },
      {
        "path": "verify_deposit.py",
        "bytes": 8112,
        "sha256": "f9f458cb87729fa9e513ceba6577bcf7d7beddcda4b10bfabaed785d130a2498"
      },
      {
        "path": "zenodo_metadata.json",
        "bytes": 2545,
        "sha256": "efc232eceddf9c682e3a084460ba19655fc5567f7ac413fdedfaf781bb3a5c29"
      }
    ],
    "checks": [
      {
        "id": "A01",
        "channel": "A",
        "method": "static",
        "requirement": "Regular files and safe relative paths",
        "source": ".agents/skills/omega-paper-review-swarm/references/canonical_zenodo_republication_gate_prompt.md#required-evidence-channels",
        "status": "PASS",
        "detail": "Snapshot contains only regular files with canonical relative names; cache directories were pruned before descent."
      },
      {
        "id": "A02",
        "channel": "A",
        "method": "static",
        "requirement": "Paths fit the declared Windows depth limit",
        "source": ".agents/skills/omega-paper-review-swarm/references/canonical_zenodo_republication_gate_prompt.md#required-evidence-channels",
        "status": "PASS",
        "detail": "All audited absolute paths must fit 250 characters."
      },
      {
        "id": "A03",
        "channel": "A",
        "method": "static",
        "requirement": "Canonical manuscript and release companions exist",
        "source": ".agents/skills/omega-paper-review-swarm/references/canonical_zenodo_republication_gate_prompt.md#required-evidence-channels",
        "status": "FAIL",
        "detail": "Missing/empty required files: []; scoped inventory: False; legacy claim ledgers: 0; change log required."
      },
      {
        "id": "A04",
        "channel": "A",
        "method": "static",
        "requirement": "Two-way manifest file sets agree",
        "source": ".agents/skills/omega-paper-review-swarm/references/canonical_zenodo_republication_gate_prompt.md#required-evidence-channels",
        "status": "PASS",
        "detail": "Compared both complete file sets with the actual snapshot."
      },
      {
        "id": "A05",
        "channel": "A",
        "method": "static",
        "requirement": "Every manifest digest matches current bytes",
        "source": ".agents/skills/omega-paper-review-swarm/references/canonical_zenodo_republication_gate_prompt.md#required-evidence-channels",
        "status": "PASS",
        "detail": "Checksum mismatches or missing files: []"
      },
      {
        "id": "A06",
        "channel": "A",
        "method": "static",
        "requirement": "Checksum manifests exclude themselves and outer archives",
        "source": ".agents/skills/omega-paper-review-swarm/references/canonical_zenodo_republication_gate_prompt.md#required-evidence-channels",
        "status": "PASS",
        "detail": "No self-reference or release ZIP is checksum payload."
      },
      {
        "id": "A07",
        "channel": "A",
        "method": "static",
        "requirement": "ZIP members are unique regular files matching the payload",
        "source": ".agents/skills/omega-paper-review-swarm/references/canonical_zenodo_republication_gate_prompt.md#required-evidence-channels",
        "status": "NOT_APPLICABLE",
        "detail": "No outer ZIP is present; an extracted package can still verify its payload."
      },
      {
        "id": "A08",
        "channel": "A",
        "method": "static",
        "requirement": "Declared release version and date agree across available metadata",
        "source": ".agents/skills/omega-paper-review-swarm/references/canonical_zenodo_republication_gate_prompt.md#required-evidence-channels",
        "status": "PASS",
        "detail": "Compared metadata version/date with manuscript, README and available citation/project versions."
      },
      {
        "id": "B01",
        "channel": "B",
        "method": "review",
        "requirement": "Definitions, domains and hypotheses are mathematically adequate",
        "source": ".agents/skills/omega-paper-review-swarm/references/canonical_zenodo_republication_gate_prompt.md#required-evidence-channels",
        "status": "NOT_VERIFIED",
        "detail": "Requires independent review evidence; file presence or a claimed PASS is insufficient."
      },
      {
        "id": "B02",
        "channel": "B",
        "method": "review",
        "requirement": "Proof steps establish the stated conclusions",
        "source": ".agents/skills/omega-paper-review-swarm/references/canonical_zenodo_republication_gate_prompt.md#required-evidence-channels",
        "status": "NOT_VERIFIED",
        "detail": "Requires independent review evidence; file presence or a claimed PASS is insufficient."
      },
      {
        "id": "B03",
        "channel": "B",
        "method": "review",
        "requirement": "Degenerate and adversarial mathematical cases were examined",
        "source": ".agents/skills/omega-paper-review-swarm/references/canonical_zenodo_republication_gate_prompt.md#required-evidence-channels",
        "status": "NOT_VERIFIED",
        "detail": "Requires independent review evidence; file presence or a claimed PASS is insufficient."
      },
      {
        "id": "B04",
        "channel": "B",
        "method": "review",
        "requirement": "Evidence ceilings match all substantive claims",
        "source": ".agents/skills/omega-paper-review-swarm/references/canonical_zenodo_republication_gate_prompt.md#required-evidence-channels",
        "status": "NOT_VERIFIED",
        "detail": "Requires independent review evidence; file presence or a claimed PASS is insufficient."
      },
      {
        "id": "B05",
        "channel": "B",
        "method": "review",
        "requirement": "Citations resolve to the claimed external works and support their use",
        "source": ".agents/skills/omega-paper-review-swarm/references/canonical_zenodo_republication_gate_prompt.md#required-evidence-channels",
        "status": "NOT_VERIFIED",
        "detail": "Requires independent review evidence; file presence or a claimed PASS is insufficient."
      },
      {
        "id": "B06",
        "channel": "B",
        "method": "review",
        "requirement": "Limitations and open obligations remain explicit",
        "source": ".agents/skills/omega-paper-review-swarm/references/canonical_zenodo_republication_gate_prompt.md#required-evidence-channels",
        "status": "NOT_VERIFIED",
        "detail": "Requires independent review evidence; file presence or a claimed PASS is insufficient."
      },
      {
        "id": "C01",
        "channel": "C",
        "method": "static",
        "requirement": "Deposited PDF parses and contains pages",
        "source": ".agents/skills/omega-paper-review-swarm/references/canonical_zenodo_republication_gate_prompt.md#required-evidence-channels",
        "status": "NOT_VERIFIED",
        "detail": "PyMuPDF is unavailable; PDF parsing/text comparison was not run."
      },
      {
        "id": "C02",
        "channel": "C",
        "method": "static",
        "requirement": "PDF text includes the declared title, version and date",
        "source": ".agents/skills/omega-paper-review-swarm/references/canonical_zenodo_republication_gate_prompt.md#required-evidence-channels",
        "status": "NOT_VERIFIED",
        "detail": "PyMuPDF is unavailable; PDF parsing/text comparison was not run."
      },
      {
        "id": "C03",
        "channel": "C",
        "method": "static",
        "requirement": "TeX source exists and avoids a generated maketitle block",
        "source": ".agents/skills/omega-paper-review-swarm/references/canonical_zenodo_republication_gate_prompt.md#required-evidence-channels",
        "status": "PASS",
        "detail": "TeX presence, title-command, missing-glyph log, and Markdown MD004/MD034 checks passed."
      },
      {
        "id": "C04",
        "channel": "C",
        "method": "execution",
        "requirement": "Current source regenerates the deposited publication content",
        "source": ".agents/skills/omega-paper-review-swarm/references/canonical_zenodo_republication_gate_prompt.md#required-evidence-channels",
        "status": "NOT_VERIFIED",
        "detail": "Requires independent execution evidence; file presence or a claimed PASS is insufficient."
      },
      {
        "id": "C05",
        "channel": "C",
        "method": "review",
        "requirement": "Every PDF page was visually inspected",
        "source": ".agents/skills/omega-paper-review-swarm/references/canonical_zenodo_republication_gate_prompt.md#required-evidence-channels",
        "status": "NOT_VERIFIED",
        "detail": "Requires independent review evidence; file presence or a claimed PASS is insufficient."
      },
      {
        "id": "D01",
        "channel": "D",
        "method": "static",
        "requirement": "Claim ledger has nonempty unique identifiers",
        "source": ".agents/skills/omega-paper-review-swarm/references/canonical_zenodo_republication_gate_prompt.md#required-evidence-channels",
        "status": "FAIL",
        "detail": "0 ledger identifiers; checked nonempty uniqueness."
      },
      {
        "id": "D02",
        "channel": "D",
        "method": "review",
        "requirement": "Material claims and evidence map in both directions",
        "source": ".agents/skills/omega-paper-review-swarm/references/canonical_zenodo_republication_gate_prompt.md#required-evidence-channels",
        "status": "NOT_VERIFIED",
        "detail": "Requires independent review evidence; file presence or a claimed PASS is insufficient."
      },
      {
        "id": "D03",
        "channel": "D",
        "method": "static",
        "requirement": "Explicit pytest references resolve to local functions",
        "source": ".agents/skills/omega-paper-review-swarm/references/canonical_zenodo_republication_gate_prompt.md#required-evidence-channels",
        "status": "FAIL",
        "detail": "Unresolved pytest references: []; inspected 0 references."
      },
      {
        "id": "D04",
        "channel": "D",
        "method": "review",
        "requirement": "Formal statements match prose and ledger scope",
        "source": ".agents/skills/omega-paper-review-swarm/references/canonical_zenodo_republication_gate_prompt.md#required-evidence-channels",
        "status": "NOT_VERIFIED",
        "detail": "Requires independent review evidence; file presence or a claimed PASS is insufficient."
      },
      {
        "id": "D05",
        "channel": "D",
        "method": "execution",
        "requirement": "Advertised numerical metrics match actual collection and results",
        "source": ".agents/skills/omega-paper-review-swarm/references/canonical_zenodo_republication_gate_prompt.md#required-evidence-channels",
        "status": "NOT_VERIFIED",
        "detail": "Requires independent execution evidence; file presence or a claimed PASS is insufficient."
      },
      {
        "id": "E01",
        "channel": "E",
        "method": "static",
        "requirement": "Python tests use the package code/tests location",
        "source": ".agents/skills/omega-paper-review-swarm/references/canonical_zenodo_republication_gate_prompt.md#required-evidence-channels",
        "status": "PASS",
        "detail": "3 named test files under code/tests; no execution inferred."
      },
      {
        "id": "E02",
        "channel": "E",
        "method": "execution",
        "requirement": "Named tests pass within bounded subprocess runs",
        "source": ".agents/skills/omega-paper-review-swarm/references/canonical_zenodo_republication_gate_prompt.md#required-evidence-channels",
        "status": "NOT_VERIFIED",
        "detail": "Requires independent execution evidence; file presence or a claimed PASS is insufficient."
      },
      {
        "id": "E03",
        "channel": "E",
        "method": "execution",
        "requirement": "Runtime line and branch coverage meet the declared threshold",
        "source": ".agents/skills/omega-paper-review-swarm/references/canonical_zenodo_republication_gate_prompt.md#required-evidence-channels",
        "status": "NOT_VERIFIED",
        "detail": "Requires independent execution evidence; file presence or a claimed PASS is insufficient."
      },
      {
        "id": "E04",
        "channel": "E",
        "method": "execution",
        "requirement": "Exact arithmetic and malformed inputs pass adversarial checks",
        "source": ".agents/skills/omega-paper-review-swarm/references/canonical_zenodo_republication_gate_prompt.md#required-evidence-channels",
        "status": "NOT_VERIFIED",
        "detail": "Requires independent execution evidence; file presence or a claimed PASS is insufficient."
      },
      {
        "id": "E05",
        "channel": "E",
        "method": "execution",
        "requirement": "Certificate and verifier tamper attacks fail for intended reasons",
        "source": ".agents/skills/omega-paper-review-swarm/references/canonical_zenodo_republication_gate_prompt.md#required-evidence-channels",
        "status": "NOT_VERIFIED",
        "detail": "Requires independent execution evidence; file presence or a claimed PASS is insufficient."
      },
      {
        "id": "E06",
        "channel": "E",
        "method": "execution",
        "requirement": "Declared lint and type gates pass",
        "source": ".agents/skills/omega-paper-review-swarm/references/canonical_zenodo_republication_gate_prompt.md#required-evidence-channels",
        "status": "NOT_VERIFIED",
        "detail": "Requires independent execution evidence; file presence or a claimed PASS is insufficient."
      },
      {
        "id": "E07",
        "channel": "E",
        "method": "static",
        "requirement": "Pytest sources do not directly import notebook execution clients",
        "source": ".agents/skills/omega-paper-review-swarm/references/canonical_zenodo_republication_gate_prompt.md#required-evidence-channels",
        "status": "PASS",
        "detail": "Direct notebook-client imports in test sources: []; dynamic imports require review."
      },
      {
        "id": "E08",
        "channel": "E",
        "method": "execution",
        "requirement": "Documented installation and imports work in isolation",
        "source": ".agents/skills/omega-paper-review-swarm/references/canonical_zenodo_republication_gate_prompt.md#required-evidence-channels",
        "status": "NOT_VERIFIED",
        "detail": "Requires independent execution evidence; file presence or a claimed PASS is insufficient."
      },
      {
        "id": "F01",
        "channel": "F",
        "method": "static",
        "requirement": "Notebook JSON has supported cell structure",
        "source": ".agents/skills/omega-paper-review-swarm/references/canonical_zenodo_republication_gate_prompt.md#required-evidence-channels",
        "status": "NOT_APPLICABLE",
        "detail": "No corresponding artifacts or explicit claims were found; this is a scoped applicability decision."
      },
      {
        "id": "F02",
        "channel": "F",
        "method": "static",
        "requirement": "Stored code cells have execution counts and no error outputs",
        "source": ".agents/skills/omega-paper-review-swarm/references/canonical_zenodo_republication_gate_prompt.md#required-evidence-channels",
        "status": "NOT_APPLICABLE",
        "detail": "No corresponding artifacts or explicit claims were found; this is a scoped applicability decision."
      },
      {
        "id": "F03",
        "channel": "F",
        "method": "execution",
        "requirement": "Fresh replay matches deposited notebook outputs",
        "source": ".agents/skills/omega-paper-review-swarm/references/canonical_zenodo_republication_gate_prompt.md#required-evidence-channels",
        "status": "NOT_APPLICABLE",
        "detail": "No corresponding artifacts or explicit claims were found; this is a scoped applicability decision."
      },
      {
        "id": "F04",
        "channel": "F",
        "method": "static",
        "requirement": "Notebook code has no machine-specific absolute user paths",
        "source": ".agents/skills/omega-paper-review-swarm/references/canonical_zenodo_republication_gate_prompt.md#required-evidence-channels",
        "status": "NOT_APPLICABLE",
        "detail": "No corresponding artifacts or explicit claims were found; this is a scoped applicability decision."
      },
      {
        "id": "F05",
        "channel": "F",
        "method": "execution",
        "requirement": "Notebooks execute independently with the declared interpreter",
        "source": ".agents/skills/omega-paper-review-swarm/references/canonical_zenodo_republication_gate_prompt.md#required-evidence-channels",
        "status": "NOT_APPLICABLE",
        "detail": "No corresponding artifacts or explicit claims were found; this is a scoped applicability decision."
      },
      {
        "id": "G01",
        "channel": "G",
        "method": "static",
        "requirement": "Claimed Lean project has one local top-level Lake configuration",
        "source": ".agents/skills/omega-paper-review-swarm/references/canonical_zenodo_republication_gate_prompt.md#required-evidence-channels",
        "status": "PASS",
        "detail": "Local Lake configurations: ['lean4/lakefile.lean']"
      },
      {
        "id": "G02",
        "channel": "G",
        "method": "static",
        "requirement": "Lean toolchain is pinned to a version or commit",
        "source": ".agents/skills/omega-paper-review-swarm/references/canonical_zenodo_republication_gate_prompt.md#required-evidence-channels",
        "status": "PASS",
        "detail": "Pinned toolchain: 'leanprover/lean4:v4.33.1'"
      },
      {
        "id": "G03",
        "channel": "G",
        "method": "static",
        "requirement": "Lean source scan finds no unresolved proof escape hatches",
        "source": ".agents/skills/omega-paper-review-swarm/references/canonical_zenodo_republication_gate_prompt.md#required-evidence-channels",
        "status": "PASS",
        "detail": "Potential proof escape hatches: []; lexical scan is not a kernel check."
      },
      {
        "id": "G04",
        "channel": "G",
        "method": "execution",
        "requirement": "The pinned Lean project actually builds",
        "source": ".agents/skills/omega-paper-review-swarm/references/canonical_zenodo_republication_gate_prompt.md#required-evidence-channels",
        "status": "NOT_VERIFIED",
        "detail": "Requires independent execution evidence; file presence or a claimed PASS is insufficient."
      },
      {
        "id": "G05",
        "channel": "G",
        "method": "static",
        "requirement": "A nonempty axiom report excludes platform target triples",
        "source": ".agents/skills/omega-paper-review-swarm/references/canonical_zenodo_republication_gate_prompt.md#required-evidence-channels",
        "status": "PASS",
        "detail": "Checked report presence and absence of target triples; actual build/census provenance remains a separate obligation."
      },
      {
        "id": "G06",
        "channel": "G",
        "method": "review",
        "requirement": "Actual theorem census and imported axioms match supported claims",
        "source": ".agents/skills/omega-paper-review-swarm/references/canonical_zenodo_republication_gate_prompt.md#required-evidence-channels",
        "status": "NOT_VERIFIED",
        "detail": "Requires independent review evidence; file presence or a claimed PASS is insufficient."
      },
      {
        "id": "H01",
        "channel": "H",
        "method": "static",
        "requirement": "README supplies local verification instructions",
        "source": ".agents/skills/omega-paper-review-swarm/references/canonical_zenodo_republication_gate_prompt.md#required-evidence-channels",
        "status": "PASS",
        "detail": "README contains a local verification command; execution and completeness require replay."
      },
      {
        "id": "H02",
        "channel": "H",
        "method": "review",
        "requirement": "Command evidence is current and bound to exact reviewed inputs",
        "source": ".agents/skills/omega-paper-review-swarm/references/canonical_zenodo_republication_gate_prompt.md#required-evidence-channels",
        "status": "NOT_VERIFIED",
        "detail": "Requires independent review evidence; file presence or a claimed PASS is insufficient."
      },
      {
        "id": "H03",
        "channel": "H",
        "method": "execution",
        "requirement": "Clean archive extraction reproduces the claimed workflow",
        "source": ".agents/skills/omega-paper-review-swarm/references/canonical_zenodo_republication_gate_prompt.md#required-evidence-channels",
        "status": "NOT_VERIFIED",
        "detail": "Requires independent execution evidence; file presence or a claimed PASS is insufficient."
      },
      {
        "id": "H04",
        "channel": "H",
        "method": "static",
        "requirement": "Release bytes remain unchanged throughout this audit",
        "source": ".agents/skills/omega-paper-review-swarm/references/canonical_zenodo_republication_gate_prompt.md#required-evidence-channels",
        "status": "PASS",
        "detail": "Recomputed complete snapshot after inspection; compared path/size/digest identity."
      },
      {
        "id": "H05",
        "channel": "H",
        "method": "static",
        "requirement": "Payload excludes empty placeholders and internal review dossiers",
        "source": ".agents/skills/omega-paper-review-swarm/references/canonical_zenodo_republication_gate_prompt.md#required-evidence-channels",
        "status": "PASS",
        "detail": "Internal dossier/placeholder/forbidden envelope paths: []"
      },
      {
        "id": "I01",
        "channel": "I",
        "method": "static",
        "requirement": "Publication metadata has the required identity fields",
        "source": ".agents/skills/omega-paper-review-swarm/references/canonical_zenodo_republication_gate_prompt.md#required-evidence-channels",
        "status": "PASS",
        "detail": "Required identity fields and named creators exist; external record identity is not inferred."
      },
      {
        "id": "I02",
        "channel": "I",
        "method": "static",
        "requirement": "License artifacts exist for the declared distribution",
        "source": ".agents/skills/omega-paper-review-swarm/references/canonical_zenodo_republication_gate_prompt.md#required-evidence-channels",
        "status": "PASS",
        "detail": "License artifacts exist; no legal or external authorization judgment is inferred."
      },
      {
        "id": "I03",
        "channel": "I",
        "method": "review",
        "requirement": "Actual DOI and version/concept relationships are established",
        "source": ".agents/skills/omega-paper-review-swarm/references/canonical_zenodo_republication_gate_prompt.md#required-evidence-channels",
        "status": "NOT_VERIFIED",
        "detail": "Requires independent review evidence; file presence or a claimed PASS is insufficient."
      },
      {
        "id": "I04",
        "channel": "I",
        "method": "authorization",
        "requirement": "Explicit author publication authorization is present",
        "source": ".agents/skills/omega-paper-review-swarm/references/canonical_zenodo_republication_gate_prompt.md#required-evidence-channels",
        "status": "NOT_VERIFIED",
        "detail": "Requires independent authorization evidence; file presence or a claimed PASS is insufficient."
      }
    ],
    "counts": {
      "PASS": 18,
      "FAIL": 3,
      "NOT_APPLICABLE": 6,
      "NOT_VERIFIED": 25
    },
    "recorded_evidence": [],
    "errors": [],
    "status": "BLOCKED",
    "verdict": "NOT READY FOR ZENODO REPUBLICATION",
    "authority_effect": "None",
    "limitations": [
      "Static PASS establishes only its named predicate.",
      "Imported reports and PASS fields are provenance, never independently verified execution or proof.",
      "Semantic, execution and authorization obligations need separate independent assessment."
    ]
  },
  "semantic_review_limit": "Prose derivations reviewed by the preparing agent; no independent human referee or author sign-off is represented."
}

```

## `atlas/archive/070_pea/140_observer_robust_control_of_obstruction_diagnostics/_support/doi_assignment_2026_10_23_23604797/datacite_record.json`

- original: `atlas/archive/070_pea/140_observer_robust_control_of_obstruction_diagnostics/_support/doi_assignment_2026_10_23_23604797/datacite_record.json`
- sha256: `cfef9e37951d5a44178e7f31427fbc290a2cc76fbdc7da91b494316cbcfc5be3`
- words: 349

```json
{"data":{"id":"10.5281/zenodo.23604797","type":"dois","attributes":{"doi":"10.5281/zenodo.23604797","prefix":"10.5281","suffix":"zenodo.23604797","identifiers":[{"identifier":"oai:zenodo.org:23604797","identifierType":"oai"}],"alternateIdentifiers":[{"alternateIdentifierType":"oai","alternateIdentifier":"oai:zenodo.org:23604797"}],"creators":[{"name":"Carroll, Jeremy H.","nameType":"Personal","givenName":"Jeremy H.","familyName":"Carroll","nameIdentifiers":[],"affiliation":[]}],"titles":[{"title":"Observer - Relative Control of Cochain Residuals"},{"title":"A finite mathematical construction with explicit evidence boundaries","titleType":"Subtitle"}],"publisher":"Zenodo","container":{},"publicationYear":2026,"subjects":[{"subject":"observer object"},{"subject":"finite evaluation"},{"subject":"finite obstruction calculus"},{"subject":"obstruction theory"},{"subject":"observer-relative-measurement"},{"subject":"authority firewall"},{"subject":"finite descent"},{"subject":"proposer checker separation"},{"subject":"proof-carrying evaluation"},{"subject":"evaluation structure"},{"subject":"finite cochain complex"},{"subject":"gauge-dependent magnitude"},{"subject":"declared observer"},{"subject":"terminalizer"},{"subject":"quotient residual"},{"subject":"repair coboundary"}],"contributors":[],"dates":[{"date":"2026-10-23","dateType":"Issued"}],"language":"en","types":{"ris":"GEN","bibtex":"misc","citeproc":"article","schemaOrg":"CreativeWork","resourceType":"","resourceTypeGeneral":"Preprint"},"relatedIdentifiers":[{"relationType":"IsVersionOf","relatedIdentifier":"10.5281/zenodo.20652483","relatedIdentifierType":"DOI"}],"relatedItems":[],"sizes":[],"formats":[],"version":"v2.1.3 Pre-Print","rightsList":[{"rights":"Creative Commons Attribution 4.0 International","rightsUri":"https://creativecommons.org/licenses/by/4.0/legalcode","schemeUri":"https://spdx.org/licenses/","rightsIdentifier":"cc-by-4.0","rightsIdentifierScheme":"SPDX"},{"rights":"Copyright (C) 2026 Jeremy H. Carroll, Author","rightsUri":"http://rightsstatements.org/vocab/InC/1.0/"}],"descriptions":[{"description":"Abstract\n\nWe study finite candidate-selection policies constrained by several coordinate observers. Each observer specifies a projection, positive weights, a space of removable differences and a closure map. The policy bounds the observer-relative quotient residual, the closure residual and their ratio. We distinguish two coordinate estimates: a weighted norm bounds the coordinates of its input, whereas a quotient seminorm bounds coordinates only of a selected minimizing residual. Complete coordinate coverage does not remove this distinction. A one-edge example has zero quotient residual and arbitrarily large raw coordinates, even with complete observation. We give the corrected estimates, counterexamples to stronger transfer claims and a finite ranking rule. The supplied Lean development treats integer weighted norms; a numerical reference implementation additionally evaluates projected quotient problems.\n\nWhy This Matters\n\nThe paper distinguishes what its diagnostic inequalities measure from stronger claims that do not follow. Explicit definitions and counterexamples make the selection policy and its limits inspectable.\n\nCore Theorems\n\nThe numbered propositions and proofs in the manuscript state their domains and hypotheses. The revision separates quotient residuals, input norms, discrete formal lemmas and numerical evaluations rather than treating them as equivalent.\n\nFormal Verification and Computational Artifacts\n\nThe package includes source code, tests, a pinned standalone Lean project, an explicit declaration census and source-bound rendered files. The quick start gives commands for replay. Each formal result retains the scope described in the manuscript; test outcomes do not supply a theorem beyond that scope.\n\nScope Boundaries and Non-Claims\n\nCoordinate coverage does not bound raw cochains by a quotient residual. The corrected theorem bounds selected residuals, or raw vectors under an explicit weighted-input-norm assumption. The reference linear program uses floating-point arithmetic.\n\nReproduction\n\nSee [quick_start.md](quick_start.md) for installation, tests, the Lean census, rendering and independent archive checks. The manuscript and documentation use CC-BY-4.0; software and tests use Apache-2.0.\n\nRelated Identifiers and Citations\n\nVerified scholarly sources are listed in [references.md](references.md).The new revision has no assigned DOI. The previous record is [10.5281/zenodo.20214468](https://doi.org/10.5281/zenodo.20214468); its verified parent is [10.5281/zenodo.20214467](https://doi.org/10.5281/zenodo.20214467). The metadata records these version relationships.","descriptionType":"Abstract"}],"geoLocations":[],"fundingReferences":[],"xml":"PD94bWwgdmVyc2lvbj0iMS4wIiBlbmNvZGluZz0iVVRGLTgiPz4KPHJlc291cmNlIHhtbG5zOnhzaT0iaHR0cDovL3d3dy53My5vcmcvMjAwMS9YTUxTY2hlbWEtaW5zdGFuY2UiIHhtbG5zPSJodHRwOi8vZGF0YWNpdGUub3JnL3NjaGVtYS9rZXJuZWwtNCIgeHNpOnNjaGVtYUxvY2F0aW9uPSJodHRwOi8vZGF0YWNpdGUub3JnL3NjaGVtYS9rZXJuZWwtNCBodHRwOi8vc2NoZW1hLmRhdGFjaXRlLm9yZy9tZXRhL2tlcm5lbC00L21ldGFkYXRhLnhzZCI+CiAgPGlkZW50aWZpZXIgaWRlbnRpZmllclR5cGU9IkRPSSI+MTAuNTI4MS9aRU5PRE8uMjM2MDQ3OTc8L2lkZW50aWZpZXI+CiAgPGNyZWF0b3JzPgogICAgPGNyZWF0b3I+CiAgICAgIDxjcmVhdG9yTmFtZSBuYW1lVHlwZT0iUGVyc29uYWwiPkNhcnJvbGwsIEplcmVteSBILjwvY3JlYXRvck5hbWU+CiAgICAgIDxnaXZlbk5hbWU+SmVyZW15IEguPC9naXZlbk5hbWU+CiAgICAgIDxmYW1pbHlOYW1lPkNhcnJvbGw8L2ZhbWlseU5hbWU+CiAgICA8L2NyZWF0b3I+CiAgPC9jcmVhdG9ycz4KICA8dGl0bGVzPgogICAgPHRpdGxlPk9ic2VydmVyIC0gUmVsYXRpdmUgQ29udHJvbCBvZiBDb2NoYWluIFJlc2lkdWFsczwvdGl0bGU+CiAgICA8dGl0bGUgdGl0bGVUeXBlPSJTdWJ0aXRsZSI+QSBmaW5pdGUgbWF0aGVtYXRpY2FsIGNvbnN0cnVjdGlvbiB3aXRoIGV4cGxpY2l0IGV2aWRlbmNlIGJvdW5kYXJpZXM8L3RpdGxlPgogIDwvdGl0bGVzPgogIDxwdWJsaXNoZXI+WmVub2RvPC9wdWJsaXNoZXI+CiAgPHB1YmxpY2F0aW9uWWVhcj4yMDI2PC9wdWJsaWNhdGlvblllYXI+CiAgPHJlc291cmNlVHlwZSByZXNvdXJjZVR5cGVHZW5lcmFsPSJQcmVwcmludCIvPgogIDxzdWJqZWN0cz4KICAgIDxzdWJqZWN0Pm9ic2VydmVyIG9iamVjdDwvc3ViamVjdD4KICAgIDxzdWJqZWN0PmZpbml0ZSBldmFsdWF0aW9uPC9zdWJqZWN0PgogICAgPHN1YmplY3Q+ZmluaXRlIG9ic3RydWN0aW9uIGNhbGN1bHVzPC9zdWJqZWN0PgogICAgPHN1YmplY3Q+b2JzdHJ1Y3Rpb24gdGhlb3J5PC9zdWJqZWN0PgogICAgPHN1YmplY3Q+b2JzZXJ2ZXItcmVsYXRpdmUtbWVhc3VyZW1lbnQ8L3N1YmplY3Q+CiAgICA8c3ViamVjdD5hdXRob3JpdHkgZmlyZXdhbGw8L3N1YmplY3Q+CiAgICA8c3ViamVjdD5maW5pdGUgZGVzY2VudDwvc3ViamVjdD4KICAgIDxzdWJqZWN0PnByb3Bvc2VyIGNoZWNrZXIgc2VwYXJhdGlvbjwvc3ViamVjdD4KICAgIDxzdWJqZWN0PnByb29mLWNhcnJ5aW5nIGV2YWx1YXRpb248L3N1YmplY3Q+CiAgICA8c3ViamVjdD5ldmFsdWF0aW9uIHN0cnVjdHVyZTwvc3ViamVjdD4KICAgIDxzdWJqZWN0PmZpbml0ZSBjb2NoYWluIGNvbXBsZXg8L3N1YmplY3Q+CiAgICA8c3ViamVjdD5nYXVnZS1kZXBlbmRlbnQgbWFnbml0dWRlPC9zdWJqZWN0PgogICAgPHN1YmplY3Q+ZGVjbGFyZWQgb2JzZXJ2ZXI8L3N1YmplY3Q+CiAgICA8c3ViamVjdD50ZXJtaW5hbGl6ZXI8L3N1YmplY3Q+CiAgICA8c3ViamVjdD5xdW90aWVudCByZXNpZHVhbDwvc3ViamVjdD4KICAgIDxzdWJqZWN0PnJlcGFpciBjb2JvdW5kYXJ5PC9zdWJqZWN0PgogIDwvc3ViamVjdHM+CiAgPGRhdGVzPgogICAgPGRhdGUgZGF0ZVR5cGU9Iklzc3VlZCI+MjAyNi0xMC0yMzwvZGF0ZT4KICA8L2RhdGVzPgogIDxsYW5ndWFnZT5lbjwvbGFuZ3VhZ2U+CiAgPGFsdGVybmF0ZUlkZW50aWZpZXJzPgogICAgPGFsdGVybmF0ZUlkZW50aWZpZXIgYWx0ZXJuYXRlSWRlbnRpZmllclR5cGU9Im9haSI+b2FpOnplbm9kby5vcmc6MjM2MDQ3OTc8L2FsdGVybmF0ZUlkZW50aWZpZXI+CiAgPC9hbHRlcm5hdGVJZGVudGlmaWVycz4KICA8cmVsYXRlZElkZW50aWZpZXJzPgogICAgPHJlbGF0ZWRJZGVudGlmaWVyIHJlbGF0ZWRJZGVudGlmaWVyVHlwZT0iRE9JIiByZWxhdGlvblR5cGU9IklzVmVyc2lvbk9mIj4xMC41MjgxL3plbm9kby4yMDY1MjQ4MzwvcmVsYXRlZElkZW50aWZpZXI+CiAgPC9yZWxhdGVkSWRlbnRpZmllcnM+CiAgPHNpemVzLz4KICA8Zm9ybWF0cy8+CiAgPHZlcnNpb24+djIuMS4zIFByZS1QcmludDwvdmVyc2lvbj4KICA8cmlnaHRzTGlzdD4KICAgIDxyaWdodHMgcmlnaHRzVVJJPSJodHRwczovL2NyZWF0aXZlY29tbW9ucy5vcmcvbGljZW5zZXMvYnkvNC4wL2xlZ2FsY29kZSIgcmlnaHRzSWRlbnRpZmllcj0iY2MtYnktNC4wIiByaWdodHNJZGVudGlmaWVyU2NoZW1lPSJTUERYIiBzY2hlbWVVUkk9Imh0dHBzOi8vc3BkeC5vcmcvbGljZW5zZXMvIj5DcmVhdGl2ZSBDb21tb25zIEF0dHJpYnV0aW9uIDQuMCBJbnRlcm5hdGlvbmFsPC9yaWdodHM+CiAgICA8cmlnaHRzIHJpZ2h0c1VSST0iaHR0cDovL3JpZ2h0c3N0YXRlbWVudHMub3JnL3ZvY2FiL0luQy8xLjAvIj5Db3B5cmlnaHQgKEMpIDIwMjYgSmVyZW15IEguIENhcnJvbGwsIEF1dGhvcjwvcmlnaHRzPgogIDwvcmlnaHRzTGlzdD4KICA8ZGVzY3JpcHRpb25zPgogICAgPGRlc2NyaXB0aW9uIGRlc2NyaXB0aW9uVHlwZT0iQWJzdHJhY3QiPkFic3RyYWN0CgpXZSBzdHVkeSBmaW5pdGUgY2FuZGlkYXRlLXNlbGVjdGlvbiBwb2xpY2llcyBjb25zdHJhaW5lZCBieSBzZXZlcmFsIGNvb3JkaW5hdGUgb2JzZXJ2ZXJzLiBFYWNoIG9ic2VydmVyIHNwZWNpZmllcyBhIHByb2plY3Rpb24sIHBvc2l0aXZlIHdlaWdodHMsIGEgc3BhY2Ugb2YgcmVtb3ZhYmxlIGRpZmZlcmVuY2VzIGFuZCBhIGNsb3N1cmUgbWFwLiBUaGUgcG9saWN5IGJvdW5kcyB0aGUgb2JzZXJ2ZXItcmVsYXRpdmUgcXVvdGllbnQgcmVzaWR1YWwsIHRoZSBjbG9zdXJlIHJlc2lkdWFsIGFuZCB0aGVpciByYXRpby4gV2UgZGlzdGluZ3Vpc2ggdHdvIGNvb3JkaW5hdGUgZXN0aW1hdGVzOiBhIHdlaWdodGVkIG5vcm0gYm91bmRzIHRoZSBjb29yZGluYXRlcyBvZiBpdHMgaW5wdXQswqB3aGVyZWFzIGEgcXVvdGllbnQgc2VtaW5vcm0gYm91bmRzIGNvb3JkaW5hdGVzIG9ubHkgb2YgYSBzZWxlY3RlZCBtaW5pbWl6aW5nwqByZXNpZHVhbC4gQ29tcGxldGUgY29vcmRpbmF0ZSBjb3ZlcmFnZSBkb2VzIG5vdCByZW1vdmUgdGhpcyBkaXN0aW5jdGlvbi7CoEEgb25lLWVkZ2UgZXhhbXBsZSBoYXMgemVybyBxdW90aWVudCByZXNpZHVhbCBhbmQgYXJiaXRyYXJpbHkgbGFyZ2UgcmF3wqBjb29yZGluYXRlcywgZXZlbiB3aXRoIGNvbXBsZXRlIG9ic2VydmF0aW9uLiBXZSBnaXZlIHRoZSBjb3JyZWN0ZWQgZXN0aW1hdGVzLCBjb3VudGVyZXhhbXBsZXMgdG8gc3Ryb25nZXIgdHJhbnNmZXIgY2xhaW1zIGFuZCBhIGZpbml0ZSByYW5raW5nIHJ1bGUuIFRoZcKgc3VwcGxpZWQgTGVhbiBkZXZlbG9wbWVudCB0cmVhdHMgaW50ZWdlciB3ZWlnaHRlZCBub3JtczsgYSBudW1lcmljYWwgcmVmZXJlbmNlIGltcGxlbWVudGF0aW9uIGFkZGl0aW9uYWxseSBldmFsdWF0ZXMgcHJvamVjdGVkIHF1b3RpZW50IHByb2JsZW1zLgoKV2h5IFRoaXMgTWF0dGVycwoKVGhlIHBhcGVyIGRpc3Rpbmd1aXNoZXMgd2hhdCBpdHMgZGlhZ25vc3RpYyBpbmVxdWFsaXRpZXMgbWVhc3VyZSBmcm9tIHN0cm9uZ2VywqBjbGFpbXMgdGhhdCBkbyBub3QgZm9sbG93LiBFeHBsaWNpdCBkZWZpbml0aW9ucyBhbmQgY291bnRlcmV4YW1wbGVzIG1ha2UgdGhlwqBzZWxlY3Rpb24gcG9saWN5IGFuZCBpdHMgbGltaXRzIGluc3BlY3RhYmxlLgoKQ29yZSBUaGVvcmVtcwoKVGhlIG51bWJlcmVkIHByb3Bvc2l0aW9ucyBhbmQgcHJvb2ZzIGluIHRoZSBtYW51c2NyaXB0IHN0YXRlIHRoZWlyIGRvbWFpbnMgYW5kwqBoeXBvdGhlc2VzLiBUaGUgcmV2aXNpb24gc2VwYXJhdGVzIHF1b3RpZW50IHJlc2lkdWFscywgaW5wdXQgbm9ybXMsIGRpc2NyZXRlwqBmb3JtYWwgbGVtbWFzIGFuZCBudW1lcmljYWwgZXZhbHVhdGlvbnMgcmF0aGVyIHRoYW4gdHJlYXRpbmcgdGhlbSBhcyBlcXVpdmFsZW50LgoKRm9ybWFsIFZlcmlmaWNhdGlvbiBhbmQgQ29tcHV0YXRpb25hbCBBcnRpZmFjdHMKClRoZSBwYWNrYWdlIGluY2x1ZGVzIHNvdXJjZSBjb2RlLCB0ZXN0cywgYSBwaW5uZWQgc3RhbmRhbG9uZSBMZWFuIHByb2plY3QsIGFuwqBleHBsaWNpdCBkZWNsYXJhdGlvbiBjZW5zdXMgYW5kIHNvdXJjZS1ib3VuZCByZW5kZXJlZCBmaWxlcy4gVGhlIHF1aWNrIHN0YXJ0wqBnaXZlcyBjb21tYW5kcyBmb3IgcmVwbGF5LiBFYWNoIGZvcm1hbCByZXN1bHQgcmV0YWlucyB0aGUgc2NvcGUgZGVzY3JpYmVkIGluIHRoZcKgbWFudXNjcmlwdDsgdGVzdCBvdXRjb21lcyBkbyBub3Qgc3VwcGx5IGEgdGhlb3JlbSBiZXlvbmQgdGhhdCBzY29wZS4KClNjb3BlIEJvdW5kYXJpZXMgYW5kIE5vbi1DbGFpbXMKCkNvb3JkaW5hdGUgY292ZXJhZ2UgZG9lcyBub3QgYm91bmQgcmF3IGNvY2hhaW5zIGJ5IGEgcXVvdGllbnQgcmVzaWR1YWwuIFRoZSBjb3JyZWN0ZWQgdGhlb3JlbSBib3VuZHMgc2VsZWN0ZWQgcmVzaWR1YWxzLCBvciByYXcgdmVjdG9ycyB1bmRlciBhbiBleHBsaWNpdCB3ZWlnaHRlZC1pbnB1dC1ub3JtIGFzc3VtcHRpb24uIFRoZSByZWZlcmVuY2UgbGluZWFyIHByb2dyYW0gdXNlcyBmbG9hdGluZy1wb2ludCBhcml0aG1ldGljLgoKUmVwcm9kdWN0aW9uCgpTZWUgW3F1aWNrX3N0YXJ0Lm1kXShxdWlja19zdGFydC5tZCkgZm9yIGluc3RhbGxhdGlvbiwgdGVzdHMsIHRoZSBMZWFuIGNlbnN1cywgcmVuZGVyaW5nIGFuZCBpbmRlcGVuZGVudCBhcmNoaXZlIGNoZWNrcy4gVGhlIG1hbnVzY3JpcHQgYW5kIGRvY3VtZW50YXRpb24gdXNlwqBDQy1CWS00LjA7IHNvZnR3YXJlIGFuZCB0ZXN0cyB1c2UgQXBhY2hlLTIuMC4KClJlbGF0ZWQgSWRlbnRpZmllcnMgYW5kIENpdGF0aW9ucwoKVmVyaWZpZWQgc2Nob2xhcmx5IHNvdXJjZXMgYXJlIGxpc3RlZCBpbiBbcmVmZXJlbmNlcy5tZF0ocmVmZXJlbmNlcy5tZCkuVGhlIG5ldyByZXZpc2lvbiBoYXMgbm8gYXNzaWduZWQgRE9JLiBUaGUgcHJldmlvdXMgcmVjb3JkIGlzIFsxMC41MjgxL3plbm9kby4yMDIxNDQ2OF0oaHR0cHM6Ly9kb2kub3JnLzEwLjUyODEvemVub2RvLjIwMjE0NDY4KTsgaXRzIHZlcmlmaWVkIHBhcmVudCBpcyBbMTAuNTI4MS96ZW5vZG8uMjAyMTQ0NjddKGh0dHBzOi8vZG9pLm9yZy8xMC41MjgxL3plbm9kby4yMDIxNDQ2NykuIFRoZSBtZXRhZGF0YSByZWNvcmRzIHRoZXNlIHZlcnNpb24gcmVsYXRpb25zaGlwcy48L2Rlc2NyaXB0aW9uPgogIDwvZGVzY3JpcHRpb25zPgo8L3Jlc291cmNlPgo=","url":"https://zenodo.org/doi/10.5281/zenodo.23604797","contentUrl":null,"metadataVersion":0,"schemaVersion":"http://datacite.org/schema/kernel-4","source":"api","isActive":true,"state":"findable","reason":null,"viewCount":0,"viewsOverTime":[],"downloadCount":0,"downloadsOverTime":[],"referenceCount":0,"citationCount":0,"citationsOverTime":[],"partCount":0,"partOfCount":0,"versionCount":0,"versionOfCount":1,"created":"2026-10-23T21:14:21.000Z","registered":"2026-10-23T21:14:22.000Z","published":"2026","updated":"2026-10-23T21:14:22.000Z"},"relationships":{"client":{"data":{"id":"cern.zenodo","type":"clients"}},"provider":{"data":{"id":"cern","type":"providers"}},"media":{"data":{"id":"10.5281/zenodo.23604797","type":"media"}},"references":{"data":[]},"citations":{"data":[]},"parts":{"data":[]},"partOf":{"data":[]},"versions":{"data":[]},"versionOf":{"data":[{"id":"10.5281/zenodo.20652483","type":"dois"}]}}}}
```

## `atlas/archive/070_pea/140_observer_robust_control_of_obstruction_diagnostics/_support/doi_assignment_2026_10_23_23604797/staged_rebuild.txt`

- original: `atlas/archive/070_pea/140_observer_robust_control_of_obstruction_diagnostics/_support/doi_assignment_2026_10_23_23604797/staged_rebuild.txt`
- sha256: `db66eede18ceb7176f456bfd85e90844ed0e0f3ee152b23b4fba9d05ebc9acdf`
- words: 7
- also_byte_identical:
  - `atlas/archive/070_pea/140_observer_robust_control_of_obstruction_diagnostics/_support/doi_assignment_2026_10_23_23604797/staged_repeat_build.txt`

```text
OK 019_observer_robust_control_of_obstruction_diagnostics: manifests and deterministic ZIP agree


```

## `atlas/archive/070_pea/140_observer_robust_control_of_obstruction_diagnostics/_support/doi_assignment_2026_10_23_23604797/staged_tests.txt`

- original: `atlas/archive/070_pea/140_observer_robust_control_of_obstruction_diagnostics/_support/doi_assignment_2026_10_23_23604797/staged_tests.txt`
- sha256: `c0ef9d734605fa5454f0616aebf67b6a71215b73d07504d2bffb5af8062642d8`
- words: 70

```text
...................................                                      [100%]
35 passed in 11.82s

C:\Users\a343o\AppData\Local\Packages\PythonSoftwareFoundation.Python.3.12_qbz5n2kfra8p0\LocalCache\local-packages\Python312\site-packages\pytest_asyncio\plugin.py:247: PytestDeprecationWarning: The configuration option "asyncio_default_fixture_loop_scope" is unset.
The event loop scope for asynchronous fixtures will default to the fixture caching scope. Future versions of pytest-asyncio will default the loop scope for asynchronous fixtures to function scope. Set the default fixture loop scope explicitly in order to avoid unexpected behavior in the future. Valid fixture loop scopes are: "function", "class", "module", "package", "session"

  warnings.warn(PytestDeprecationWarning(_DEFAULT_FIXTURE_LOOP_SCOPE_UNSET))

```

## `atlas/archive/070_pea/140_observer_robust_control_of_obstruction_diagnostics/_support/doi_assignment_2026_10_23_23604797/unchanged_lean_sources.json`

- original: `atlas/archive/070_pea/140_observer_robust_control_of_obstruction_diagnostics/_support/doi_assignment_2026_10_23_23604797/unchanged_lean_sources.json`
- sha256: `f2f305a6b4b6adde6e492e9f4d1a5c259822df1af84fd0214e681d5ecbebb23b`
- words: 18

```json
{
  "lean4/axiom_binding.json": "0577b69b14981831dcba6919366c7a7d91bc7b70648c9e95839b29f12e5b5f9e",
  "lean4/axiom_report.txt": "9e82f2d3151f87fe9cb2131116c481459b67a9fe31cde1a859b7f390b845bf73",
  "lean4/Census.lean": "3ac3c5eaafeb7df371b9a12145f3786a1f6b3ab638e3c138ac7d853ede366d25",
  "lean4/JointDetectorAdequacy.lean": "a5b53fbb99a2a1d8f9d143c5c911961660d8e90b7577cde56a6191c697f48dab",
  "lean4/lake-manifest.json": "9bb2dc663406c9706067297da0455ea30d63065bf9b2c8f2514e3670b850ad86",
  "lean4/lakefile.lean": "8de736e18723e6473e332d1249889ed458fc3ad65588a8f2a53e3d7f2ca88ad9",
  "lean4/lean-toolchain": "ca5f1f601d34c49079e38d7e7041eb0f2a9c227fbc1df0f404820069a052330c",
  "lean4/ObserverRobustControlCore.lean": "fa5e5a6ada5304d4fe1576e57f6712624b2465b06d0e99cdc534f98cf387cbc0"
}

```

## `atlas/archive/070_pea/140_observer_robust_control_of_obstruction_diagnostics/_support/doi_assignment_2026_10_23_23604797/verification.json`

- original: `atlas/archive/070_pea/140_observer_robust_control_of_obstruction_diagnostics/_support/doi_assignment_2026_10_23_23604797/verification.json`
- sha256: `e7a4858549f24a0319101bf22e34ef574eebf77663ecc09b5be5d294656bc5c1`
- words: 102

```json
{
  "doi": "10.5281/zenodo.23604797",
  "concept_doi": "10.5281/zenodo.20652483",
  "version": "2.1.3",
  "date": "2026-10-23",
  "archive": "observer_control.zip",
  "archive_sha256": "fa415fcc70531ecc18245ab020b25db10c2f4ddad598b3f8884fdd8f6eaaa128",
  "archive_bytes": 177436,
  "pdf_sha256": "4abd0d9fbe31cb73eb446e457d3a63cc3352fbed9f475c4975b9edeac883c4c0",
  "published_bytes_preserved": true,
  "local_refresh_uploaded": false,
  "staging_lean_cache_absent_initially": true,
  "lean_source_hashes_unchanged": true,
  "staged_rebuild_repeat_identical": true,
  "checks": {
    "staged_rebuild": {
      "return_code": 0,
      "command": [
        "tools/rebuild_release.py"
      ],
      "log_sha256": "db66eede18ceb7176f456bfd85e90844ed0e0f3ee152b23b4fba9d05ebc9acdf"
    },
    "staged_verification": {
      "return_code": 0,
      "command": [
        "verify_deposit.py",
        "--lean",
        "--require-archive"
      ],
      "log_sha256": "642d6cfa6b68c908fafe627f845524a0bab3452b28c2fa20cc2d5b652b4a4d4c"
    },
    "staged_tests": {
      "return_code": 0,
      "command": [
        "-m",
        "pytest",
        "code/tests",
        "-q",
        "-p",
        "no:cacheprovider",
        "--runxfail",
        "--basetemp",
        "C:\\Users\\a343o\\.codex\\visualizations\\2026\\10\\21\\01a15f49-0b77-7152-8513-136fd3bd1071\\observer_doi_23604797\\pytest_tmp"
      ],
      "log_sha256": "c0ef9d734605fa5454f0616aebf67b6a71215b73d07504d2bffb5af8062642d8"
    },
    "final_verification": {
      "return_code": 0,
      "command": [
        "verify_deposit.py",
        "--require-archive"
      ],
      "log_sha256": "5764693b4b45df41f157c0391b8b6e105a899758ae1513aab6b9ebef6a51be73"
    },
    "staged_repeat_build": {
      "return_code": 0,
      "command": [
        "tools/rebuild_release.py"
      ],
      "log_sha256": "db66eede18ceb7176f456bfd85e90844ed0e0f3ee152b23b4fba9d05ebc9acdf"
    }
  },
  "pytest_summary": "35 passed in 11.82s"
}

```

## `atlas/archive/070_pea/140_observer_robust_control_of_obstruction_diagnostics/_support/doi_assignment_2026_10_23_23604797/zenodo_record.json`

- original: `atlas/archive/070_pea/140_observer_robust_control_of_obstruction_diagnostics/_support/doi_assignment_2026_10_23_23604797/zenodo_record.json`
- sha256: `c074879647434a427c37e7ea7a6d56d77459776798373108444e46dd1b1e6e6f`
- words: 559

```json
{"created": "2026-10-23T21:14:20.828791+00:00", "modified": "2026-10-23T21:14:21.216001+00:00", "id": 23604797, "conceptrecid": "20652483", "doi": "10.5281/zenodo.23604797", "conceptdoi": "10.5281/zenodo.20652483", "doi_url": "https://doi.org/10.5281/zenodo.23604797", "metadata": {"title": "Observer - Relative Control of Cochain Residuals", "doi": "10.5281/zenodo.23604797", "publication_date": "2026-10-23", "description": "<p><strong>Abstract</strong></p>\n<p>We study finite candidate-selection policies constrained by several coordinate observers. Each observer specifies a projection, positive weights, a space of removable differences and a closure map. The policy bounds the observer-relative quotient residual, the closure residual and their ratio. We distinguish two coordinate estimates: a weighted norm bounds the coordinates of its input,&nbsp;whereas a quotient seminorm bounds coordinates only of a selected minimizing&nbsp;residual. Complete coordinate coverage does not remove this distinction.&nbsp;A one-edge example has zero quotient residual and arbitrarily large raw&nbsp;coordinates, even with complete observation. We give the corrected estimates, counterexamples to stronger transfer claims and a finite ranking rule. The&nbsp;supplied Lean development treats integer weighted norms; a numerical reference implementation additionally evaluates projected quotient problems.</p>\n<p><strong>Why This Matters</strong></p>\n<p>The paper distinguishes what its diagnostic inequalities measure from stronger&nbsp;claims that do not follow. Explicit definitions and counterexamples make the&nbsp;selection policy and its limits inspectable.</p>\n<p><strong>Core Theorems</strong></p>\n<p>The numbered propositions and proofs in the manuscript state their domains and&nbsp;hypotheses. The revision separates quotient residuals, input norms, discrete&nbsp;formal lemmas and numerical evaluations rather than treating them as equivalent.</p>\n<p><strong>Formal Verification and Computational Artifacts</strong></p>\n<p>The package includes source code, tests, a pinned standalone Lean project, an&nbsp;explicit declaration census and source-bound rendered files. The quick start&nbsp;gives commands for replay. Each formal result retains the scope described in the&nbsp;manuscript; test outcomes do not supply a theorem beyond that scope.</p>\n<p><strong>Scope Boundaries and Non-Claims</strong></p>\n<p>Coordinate coverage does not bound raw cochains by a quotient residual. The corrected theorem bounds selected residuals, or raw vectors under an explicit weighted-input-norm assumption. The reference linear program uses floating-point arithmetic.</p>\n<p><strong>Reproduction</strong></p>\n<p>See [quick_start.md](quick_start.md) for installation, tests, the Lean census, rendering and independent archive checks. The manuscript and documentation use&nbsp;CC-BY-4.0; software and tests use Apache-2.0.</p>\n<p><strong>Related Identifiers and Citations</strong></p>\n<p>Verified scholarly sources are listed in [references.md](references.md).<br>The new revision has no assigned DOI. The previous record is [10.5281/zenodo.20214468](https://doi.org/10.5281/zenodo.20214468); its verified parent is [10.5281/zenodo.20214467](https://doi.org/10.5281/zenodo.20214467). The metadata records these version relationships.</p>", "access_right": "open", "creators": [{"name": "Carroll, Jeremy H.", "affiliation": null}], "keywords": ["observer object", "finite evaluation", "finite obstruction calculus", "obstruction theory", "observer-relative-measurement", "authority firewall", "finite descent", "proposer checker separation", "proof-carrying evaluation", "evaluation structure", "finite cochain complex", "gauge-dependent magnitude", "declared observer", "terminalizer", "quotient residual", "repair coboundary"], "version": "v2.1.3 Pre-Print", "language": "eng", "custom": {"code:programmingLanguage": [{"id": "python", "title": {"en": "Python"}}, {"id": "lean", "title": {"en": "Lean"}}], "code:developmentStatus": {"id": "active", "title": {"en": "Active"}}}, "resource_type": {"title": "Preprint", "type": "publication", "subtype": "preprint"}, "license": {"id": "cc-by-4.0"}, "relations": {"version": [{"index": 1, "is_last": true, "parent": {"pid_type": "recid", "pid_value": "20652483"}}]}}, "title": "Observer - Relative Control of Cochain Residuals", "links": {"self": "https://zenodo.org/api/records/23604797", "self_html": "https://zenodo.org/records/23604797", "preview_html": "https://zenodo.org/records/23604797?preview=1", "doi": "https://doi.org/10.5281/zenodo.23604797", "self_doi": "https://doi.org/10.5281/zenodo.23604797", "self_doi_html": "https://zenodo.org/doi/10.5281/zenodo.23604797", "reserve_doi": "https://zenodo.org/api/records/23604797/draft/pids/doi", "parent": "https://zenodo.org/api/records/20652483", "parent_html": "https://zenodo.org/records/20652483", "parent_doi": "https://doi.org/10.5281/zenodo.20652483", "parent_doi_html": "https://zenodo.org/doi/10.5281/zenodo.20652483", "self_iiif_manifest": "https://zenodo.org/api/iiif/record:23604797/manifest", "self_iiif_sequence": "https://zenodo.org/api/iiif/record:23604797/sequence/default", "files": "https://zenodo.org/api/records/23604797/files", "media_files": "https://zenodo.org/api/records/23604797/media-files", "thumbnails": {"10": "https://zenodo.org/api/iiif/record:23604797:observer_control.pdf/full/%5E10,/0/default.jpg", "50": "https://zenodo.org/api/iiif/record:23604797:observer_control.pdf/full/%5E50,/0/default.jpg", "100": "https://zenodo.org/api/iiif/record:23604797:observer_control.pdf/full/%5E100,/0/default.jpg", "250": "https://zenodo.org/api/iiif/record:23604797:observer_control.pdf/full/%5E250,/0/default.jpg", "750": "https://zenodo.org/api/iiif/record:23604797:observer_control.pdf/full/%5E750,/0/default.jpg", "1200": "https://zenodo.org/api/iiif/record:23604797:observer_control.pdf/full/%5E1200,/0/default.jpg"}, "latest": "https://zenodo.org/api/records/23604797/versions/latest", "latest_html": "https://zenodo.org/records/23604797/latest", "versions": "https://zenodo.org/api/records/23604797/versions", "draft": "https://zenodo.org/api/records/23604797/draft", "access_links": "https://zenodo.org/api/records/23604797/access/links", "access_grants": "https://zenodo.org/api/records/23604797/access/grants", "access_users": "https://zenodo.org/api/records/23604797/access/users", "access_request": "https://zenodo.org/api/records/23604797/access/request", "access": "https://zenodo.org/api/records/23604797/access", "communities": "https://zenodo.org/api/records/23604797/communities", "communities-suggestions": "https://zenodo.org/api/records/23604797/communities-suggestions", "request_deletion": "https://zenodo.org/api/records/23604797/request-deletion", "file_modification": "https://zenodo.org/api/records/23604797/file-modification", "quota_increase": "https://zenodo.org/api/records/23604797/quota-increase", "requests": "https://zenodo.org/api/records/23604797/requests"}, "updated": "2026-10-23T21:14:21.216001+00:00", "recid": "23604797", "revision": 3, "files": [{"id": "cf9989f9-917d-4665-9033-9e8e44ab86f9", "key": "observer_control.pdf", "size": 102907, "checksum": "md5:a85998bd6dd0398facc85ed1fb8362f4", "links": {"self": "https://zenodo.org/api/records/23604797/files/observer_control.pdf/content"}}, {"id": "533ea5bf-4a70-409b-abcd-6ac27eb8cfb5", "key": "observer_control.zip", "size": 172208, "checksum": "md5:2b311efca28142f49ef08bae80036e68", "links": {"self": "https://zenodo.org/api/records/23604797/files/observer_control.zip/content"}}], "swh": {}, "owners": [{"id": "1567288"}], "status": "published", "stats": {"downloads": 19, "unique_downloads": 16, "views": 23, "unique_views": 20, "version_downloads": 0, "version_unique_downloads": 0, "version_unique_views": 0, "version_views": 0}, "state": "done", "submitted": true}
```

## `atlas/archive/070_pea/140_observer_robust_control_of_obstruction_diagnostics/_support/doi_assignment_2026_10_23_23604797/before/MANIFEST.sha256`

- original: `atlas/archive/070_pea/140_observer_robust_control_of_obstruction_diagnostics/_support/doi_assignment_2026_10_23_23604797/before/MANIFEST.sha256`
- sha256: `dcf7947f07c04a299cbe9a72934278e2497f28c563bec1beb3e1db11e45bfc40`
- words: 72

```text
9e5f1b3c610b9c2da5c313bf81d577a7d1acec686bdb0384edefa6df0f90cd94  LICENSE
dd34e7cd31897051ac37dc4f90708b1f120c778c6261c057122a47c9c050f338  LICENSE-CODE
515dc602480fd87ac6f234ce5b784d754e389b4e0211fc55af48dc3bd9df24e8  README.md
c109aca88bc747b8578442a644adbdb6378a2bf8f42a95c14840535494898892  code/deposit_paths.py
a073a4a5fa9721c67bdded2ef106821045cb5137228144a2c8273ace243dd244  code/mod_observer_robust_control_core.py
e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855  code/tests/__init__.py
8ee9533ae953380bf7174e227433e89d1a48ba0d6886027b891e18c5e69af1f6  code/tests/test_coordinate_scope.py
d198a58068448c4ad421f5e1b518960735036cf113d999e8e7bd8b7b85cac061  code/tests/test_observer_robust_control.py
f5269d15270e9ddd44d9bd774d144e8dee62988b0e9308327c2e93facc410c05  code/tests/test_release_envelope.py
14f3f32f6a6cbef1926dcd9d7fc986880834c6dc7b456c32248636c7dcc18536  docs/descriptions.md
1b3d0a7473fd31feaca89275e590da9a8eb691742cb11a5c8dab8380286c24dd  docs/keywords.md
0cbf22cf6bae15cf9236aed4acfcae9a025eaaa39953b5cadf078ddfe74f8ed2  docs/quick_start.md
eab74a962ed55b7d60a6ed5bbba54919936737c2753cab99fa2b857edb6e311f  docs/references.md
3ac3c5eaafeb7df371b9a12145f3786a1f6b3ab638e3c138ac7d853ede366d25  lean4/Census.lean
a5b53fbb99a2a1d8f9d143c5c911961660d8e90b7577cde56a6191c697f48dab  lean4/JointDetectorAdequacy.lean
fa5e5a6ada5304d4fe1576e57f6712624b2465b06d0e99cdc534f98cf387cbc0  lean4/ObserverRobustControlCore.lean
0577b69b14981831dcba6919366c7a7d91bc7b70648c9e95839b29f12e5b5f9e  lean4/axiom_binding.json
9e82f2d3151f87fe9cb2131116c481459b67a9fe31cde1a859b7f390b845bf73  lean4/axiom_report.txt
9bb2dc663406c9706067297da0455ea30d63065bf9b2c8f2514e3670b850ad86  lean4/lake-manifest.json
8de736e18723e6473e332d1249889ed458fc3ad65588a8f2a53e3d7f2ca88ad9  lean4/lakefile.lean
ca5f1f601d34c49079e38d7e7041eb0f2a9c227fbc1df0f404820069a052330c  lean4/lean-toolchain
bf403d6a95dd77ce92d14851ec9b6a26529e4991820aa20d1ec158e3defcc3cf  observer_control.md
c199bc68337b3078cb8f75b0b9eba7b3555c94d637f894736d20633e6b71af4d  observer_control.pdf
afde1d70a604ec3fdd6c3953b31ad0bc3f6f4ce3139600af33447e5b6f9acf5e  observer_control.tex
80cd3dc773cc1d37dd7172f4e6d0adf47c7220f6751b77f95ec539d2d4aee5f7  observer_control_change_log.md
e12b75f86e9b038b49b28f94598e14304fbcccf3c291f86119fd26c8a4d0a784  pyproject.toml
4cf580b7cf373ea11e0ad77a5439f8586a1523eec494bd0a55201240380c99ef  release_identity.json
c5a9bf772973ddec05e05826b01c2dc48275417c09ea74d183665a3560ce23dd  render_binding.json
c39dd7c84fa3bd3a108bff9fb7f50bdc22327943407bb33109dae6f61611f2b4  scripts/build_pdf.py
49aa40211133c471072887d6b4d86b20456af19c69af1e9c41e336041fd8d051  scripts/paper_code_wrap.lua
e70ac60626e51034c3feff95fd68054bec6c949cd600eedafa1dbbc11b837527  scripts/regen_sha256sums.py
1b00949fdf8f1e9af56db87c0923a7b9d4f2418bc8e467faf12e75791fd1f886  tools/rebuild_release.py
d28818649897af1e24e5e12325941e40a7373b772224b2eb492e3ab91e5bba7f  tools/replay_lean_axiom_census.py
a8d0c1f9be1a04f95e4efdb373ad3daa17d34c1547de1a942d5dc4edb6a01425  tools/validate_release.py
f9f458cb87729fa9e513ceba6577bcf7d7beddcda4b10bfabaed785d130a2498  verify_deposit.py
052d27d9e8bbfa4143cfa0764d4fdbbcc2d76d34a55432f3b12bee50f7a47b97  zenodo_metadata.json

```

## `atlas/archive/070_pea/140_observer_robust_control_of_obstruction_diagnostics/_support/doi_assignment_2026_10_23_23604797/before/observer_control.md`

- original: `atlas/archive/070_pea/140_observer_robust_control_of_obstruction_diagnostics/_support/doi_assignment_2026_10_23_23604797/before/observer_control.md`
- sha256: `bf403d6a95dd77ce92d14851ec9b6a26529e4991820aa20d1ec158e3defcc3cf`
- words: 1264

```markdown
<div align="center"># Observer-relative control of cochain residuals</div>
<div align="center">Jeremy H. Carroll</div>
<div align="center">2026-10-23</div>
<div align="center">Version 2.1.3</div>

## Abstract

We study finite candidate-selection policies constrained by several coordinate
observers. Each observer specifies a projection, positive weights, a space of
removable differences and a closure map. The policy bounds the observer-relative
quotient residual, the closure residual and their ratio. We distinguish two
coordinate estimates: a weighted norm bounds the coordinates of its input,
whereas a quotient seminorm bounds coordinates only of a selected minimizing
residual. Complete coordinate coverage does not remove this distinction.
A one-edge example has zero quotient residual and arbitrarily large raw
coordinates, even with complete observation. We give the corrected estimates,
counterexamples to stronger transfer claims and a finite ranking rule. The
supplied Lean development treats integer weighted norms; a numerical reference
implementation additionally evaluates projected quotient problems.

## 1. Introduction

Several observation maps can impose simultaneous constraints on a proposed
repair. Such constraints are relative to the declared maps: they do not establish
stability under all possible measurements or transformations. The mathematical
question is what these inequalities actually control.

Finite-dimensional quotient norms and linear-program duality are standard [1].
The cochain condition used for closure residuals is standard as well [2]. Our
purpose is to specify a policy and identify the distinction between coordinate
coverage, residual bounds and bounds on the original field. In particular, a
bound on distance to a subspace is not a bound on the vector itself.

## 2. Observer data and diagnostics

Let $\omega\in\mathbb R^m$ and let $\mathcal O$ be a finite nonempty family
of observers. Observer $o$ selects a coordinate set $I_o$, with coordinate
restriction $\pi_o$, positive weights $w_{o,k}$ on those coordinates, a linear
map $B_o$ into the observed coordinate space, and a linear closure map $D_o$.
Assume $D_oB_o=0$. Choose positive face weights $v_{o,j}$ when that space is nonzero.

Define

$$
\Phi_o(\omega)=\min_a\sum_{k\in I_o}w_{o,k}
 |(\pi_o\omega-B_oa)_k|,
\qquad
\Gamma_o(\omega)=\sum_jv_{o,j}|(D_o\pi_o\omega)_j|.
$$

The first minimum is attained because the image of $B_o$ is a closed subspace
of a finite-dimensional normed space. Write $r_o(\omega)=\pi_o\omega-B_oa_o^*$
for a selected minimizing residual. The closure residual is unchanged by
subtracting $B_oa_o^*$.

The family has complete coordinate coverage if $\bigcup_o I_o=\{1,\ldots,m\}$.
This is a condition on the coordinate restrictions. For arbitrary linear
projections, a positivity statement about coordinate weights is not a substitute
for checking the common kernel of the observation maps.

## 3. A finite-observer policy

Fix nonnegative tolerances $\epsilon_o$, positive ceilings $M$ and $R$, and
nonnegative closure limits $G$ and $\delta$. For a candidate $\omega'$ require,
for every observer,

$$
\Phi_o(\omega')\le\Phi_o(\omega)+\epsilon_o,\qquad
\Phi_o(\omega')\le M,
$$

$$
\Gamma_o(\omega')\le\Gamma_o(\omega)+\delta,\qquad
\Gamma_o(\omega')\le G.
$$

We also specify a resolution-dependent ratio

$$
R_o(\omega')=
\begin{cases}
\Gamma_o(\omega')/\Phi_o(\omega'),&\Phi_o(\omega')>\epsilon_o,\\
0,&\Phi_o(\omega')\le\epsilon_o\ \text{and}\ \Gamma_o(\omega')\le\epsilon_o,\\
+\infty,&\Phi_o(\omega')\le\epsilon_o<\Gamma_o(\omega'),
\end{cases}
$$

and require $R_o(\omega')\le R$. This is a policy definition. Its middle
branch can differ from the exact positive-denominator ratio: for
$\Phi=1/4000$, $\Gamma=1/2000$ and $\epsilon=1/1000$, it is zero although
$\Gamma/\Phi=2$. Thus this test alone does not establish an exact ratio ceiling.

After $T$ transitions satisfying the first inequality,

$$
\Phi_o(\omega_T)\le\Phi_o(\omega_0)+
\sum_{t=0}^{T-1}\epsilon_{o,t}.
$$

This follows by summing the step inequalities. A fixed positive tolerance gives
a possible increase proportional to $T$, rather than a uniform infinite-time
bound. A uniform bound requires the explicit ceiling or a bounded cumulative
tolerance. Strict non-increase is obtained by setting each tolerance to zero.

## 4. Coordinate estimates and their limits

**Proposition 4.1: minimizing residuals.** If the quotient-residual comparison
in Section 3 holds, then for each observer and each of its observed coordinates,

$$
w_{o,k}|r_o(\omega')_k|
\le\Phi_o(\omega')\le\Phi_o(\omega)+\epsilon_o.
$$

**Proof.** The first term is one nonnegative summand in the weighted norm of
the minimizing residual. The second inequality is the assumed policy comparison.

The conclusion concerns $r_o(\omega')$, not $\pi_o\omega'$. Different observers
can select different minimizing residuals. Coordinate coverage alone does not
turn these observer-relative residuals into a single raw-coordinate bound.

**Counterexample 4.2: complete coverage with unbounded raw coordinates.**
Take one directed edge with $B=(-1,1)$, identity coordinate observation and
weight one. Every scalar field $\omega_t=(t)$ is $B(0,t)^T$, so

$$
\Phi(\omega_t)=0,\qquad \Gamma(\omega_t)=0
$$

when there are no faces. The observer covers the only coordinate. A transition
from zero to $\omega_t$ passes the residual comparisons and zero-ratio convention
for every $t$, while $|\omega_t|=|t|$ is arbitrarily large. The statement
$|\omega'_k|\le\Phi_o(\omega)+\epsilon_o$ is therefore false for quotient
residuals, even with complete coordinate coverage.

There is a valid raw-coordinate theorem for weighted norms. Define

$$
N_o(c)=\sum_{k\in I_o}w_{o,k}|c_k|.
$$

**Proposition 4.3: weighted input norms.** Suppose coverage is complete and
$N_o(c')\le N_o(c)+\epsilon_o$ for every observer. For every coordinate $k$
choose an observer with $k\in I_o$. Then

$$
w_{o,k}|c'_k|\le N_o(c)+\epsilon_o.
$$

**Proof.** The coordinate term is at most the full weighted input norm, which
is bounded by the assumed comparison. If $w_{o,k}\ge1$, the same budget bounds
$|c'_k|$. More generally divide by the specified positive weight.

This applies when no quotient minimization is performed, or when the supplied
vectors are explicitly the residuals to which the weighted norms apply. It does
not justify replacing $N_o$ by a quotient seminorm on arbitrary raw fields.

## 5. Transfer examples and candidate ranking

Complete coverage does not prohibit transfer between observed components. On
two disjoint cycle coordinates with weights $(2,1)$, changing $(1,0)$ to
$(0,1)$ reduces the weighted norm from two to one. Both coordinates are observed,
yet the defect changes location. To forbid that transfer, a policy must include
appropriate componentwise or partition constraints.

Coverage also matters for input norms. Observers that see only the first two
of three coordinates assign zero observed norm to $(0,0,K)$ for every $K$.
No bound on the third coordinate follows from those observations.

For a finite set of candidates that passed the specified tests, one possible
ranking score is

$$
L(o)=\max_{a\in\mathcal O}\Phi_a(\omega'_o)+
\frac{\lambda}{|\mathcal O|}\sum_{a\in\mathcal O}
 \bigl(S_{a,o}+R_a(\omega'_o)\bigr)+c_o,
$$

where $\lambda\ge0$, $c_o\ge0$ is a supplied cost, and $S_{a,o}\ge0$ is a
supplied constraint penalty. An implementation without a clause evaluator may
use $S_{a,o}=\min(\Phi_a(\omega'_o),1)$ as a surrogate; that surrogate is not
a count of violated clauses. Select a least-score candidate. An empty surviving
set produces no selection. These choices specify one algorithm, not an optimal
controller over an unspecified future trajectory.

## 6. Numerical and formal evidence

`code/mod_observer_robust_control_core.py` implements finite-observer comparisons
and a floating-point linear program when a matrix $B_o$ is supplied. This linear
program is a numerical computation, not an exact rational solver. The numerical
observer object checks matrix shapes but does not independently certify
$D_oB_o=0$; that identity is a hypothesis of the cochain interpretation and must
be checked separately for supplied matrices. The numerical
controller also permits its configured comparison margin on ratio and absolute
ceilings. To interpret those checks mathematically, use the corresponding
inflated ceilings or set the comparison margin to zero; the observer's residual
tolerance remains a separate parameter.

`lean4/ObserverRobustControlCore.lean` and `lean4/JointDetectorAdequacy.lean`
verify statements about integer vectors, natural-number weights and weighted
input norms. Their coordinate estimate instantiates Proposition 4.3, not a
raw-coordinate theorem for a quotient linear program. The zero-weight entries
in their finite examples represent omitted coordinates. The supplied census
records the actual declaration set and admitted kernel axioms.

The tests include the quotient/raw-coordinate counterexample and distinguish
numerical LP observations from exact arithmetic identities. A successful
finite test run does not establish statements about undeclared observers.

## 7. Discussion

The policy controls precisely the diagnostics it compares. Quotient residuals
ignore removable components; raw weighted norms do not. Complete coordinate
coverage helps obtain coordinate estimates for raw input norms, but it cannot
bound arbitrary components removed by quotient minimization. Neither condition
prevents all transfers, constraint deletion or divergence under an unbounded
cumulative tolerance. Those properties require additional hypotheses and checks.

## References

1. S. Boyd and L. Vandenberghe, *Convex Optimization*, Cambridge University Press,
   2004. [Author-hosted book](https://web.stanford.edu/~boyd/cvxbook/).
2. A. Hatcher, *Algebraic Topology*, Cambridge University Press, 2002, Section 3.1.
   [Author-hosted book](https://pi.math.cornell.edu/~hatcher/AT/ATpage.html).

```

## `atlas/archive/070_pea/140_observer_robust_control_of_obstruction_diagnostics/_support/doi_assignment_2026_10_23_23604797/before/observer_control.tex`

- original: `atlas/archive/070_pea/140_observer_robust_control_of_obstruction_diagnostics/_support/doi_assignment_2026_10_23_23604797/before/observer_control.tex`
- sha256: `afde1d70a604ec3fdd6c3953b31ad0bc3f6f4ce3139600af33447e5b6f9acf5e`
- words: 1397

```tex
% manuscript-sha256: bf403d6a95dd77ce92d14851ec9b6a26529e4991820aa20d1ec158e3defcc3cf
% Options for packages loaded elsewhere
\PassOptionsToPackage{unicode}{hyperref}
\PassOptionsToPackage{hyphens}{url}
\documentclass[
]{article}
\usepackage{xcolor}
\usepackage[margin=0.9in]{geometry}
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
  \setmainfont[]{Times New Roman}
  \setmonofont[]{Consolas}
  \setmathfont[]{Latin Modern Math}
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
\setlength{\emergencystretch}{3em} % prevent overfull lines
\providecommand{\tightlist}{%
  \setlength{\itemsep}{0pt}\setlength{\parskip}{0pt}}
\usepackage{bookmark}
\IfFileExists{xurl.sty}{\usepackage{xurl}}{} % add URL line breaks if available
\urlstyle{same}
\hypersetup{
  hidelinks,
  pdfcreator={LaTeX via pandoc}}

\author{}
\date{}

\allowdisplaybreaks
\begin{document}

\begin{center}
{\LARGE\bfseries Observer-relative control of cochain residuals\par}
Jeremy H. Carroll\par
2026-10-23\par
Version 2.1.3\par
\end{center}

\subsection{Abstract}\label{abstract}

We study finite candidate-selection policies constrained by several
coordinate observers. Each observer specifies a projection, positive
weights, a space of removable differences and a closure map. The policy
bounds the observer-relative quotient residual, the closure residual and
their ratio. We distinguish two coordinate estimates: a weighted norm
bounds the coordinates of its input, whereas a quotient seminorm bounds
coordinates only of a selected minimizing residual. Complete coordinate
coverage does not remove this distinction. A one-edge example has zero
quotient residual and arbitrarily large raw coordinates, even with
complete observation. We give the corrected estimates, counterexamples
to stronger transfer claims and a finite ranking rule. The supplied Lean
development treats integer weighted norms; a numerical reference
implementation additionally evaluates projected quotient problems.

\subsection{1. Introduction}\label{introduction}

Several observation maps can impose simultaneous constraints on a
proposed repair. Such constraints are relative to the declared maps:
they do not establish stability under all possible measurements or
transformations. The mathematical question is what these inequalities
actually control.

Finite-dimensional quotient norms and linear-program duality are
standard {[}1{]}. The cochain condition used for closure residuals is
standard as well {[}2{]}. Our purpose is to specify a policy and
identify the distinction between coordinate coverage, residual bounds
and bounds on the original field. In particular, a bound on distance to
a subspace is not a bound on the vector itself.

\subsection{2. Observer data and
diagnostics}\label{observer-data-and-diagnostics}

Let \(\omega\in\mathbb R^m\) and let \(\mathcal O\) be a finite nonempty
family of observers. Observer \(o\) selects a coordinate set \(I_o\),
with coordinate restriction \(\pi_o\), positive weights \(w_{o,k}\) on
those coordinates, a linear map \(B_o\) into the observed coordinate
space, and a linear closure map \(D_o\). Assume \(D_oB_o=0\). Choose
positive face weights \(v_{o,j}\) when that space is nonzero.

Define

\[
\Phi_o(\omega)=\min_a\sum_{k\in I_o}w_{o,k}
 |(\pi_o\omega-B_oa)_k|,
\qquad
\Gamma_o(\omega)=\sum_jv_{o,j}|(D_o\pi_o\omega)_j|.
\]

The first minimum is attained because the image of \(B_o\) is a closed
subspace of a finite-dimensional normed space. Write
\(r_o(\omega)=\pi_o\omega-B_oa_o^*\) for a selected minimizing residual.
The closure residual is unchanged by subtracting \(B_oa_o^*\).

The family has complete coordinate coverage if
\(\bigcup_o I_o=\{1,\ldots,m\}\). This is a condition on the coordinate
restrictions. For arbitrary linear projections, a positivity statement
about coordinate weights is not a substitute for checking the common
kernel of the observation maps.

\subsection{3. A finite-observer policy}\label{a-finite-observer-policy}

Fix nonnegative tolerances \(\epsilon_o\), positive ceilings \(M\) and
\(R\), and nonnegative closure limits \(G\) and \(\delta\). For a
candidate \(\omega'\) require, for every observer,

\[
\Phi_o(\omega')\le\Phi_o(\omega)+\epsilon_o,\qquad
\Phi_o(\omega')\le M,
\]

\[
\Gamma_o(\omega')\le\Gamma_o(\omega)+\delta,\qquad
\Gamma_o(\omega')\le G.
\]

We also specify a resolution-dependent ratio

\[
R_o(\omega')=
\begin{cases}
\Gamma_o(\omega')/\Phi_o(\omega'),&\Phi_o(\omega')>\epsilon_o,\\
0,&\Phi_o(\omega')\le\epsilon_o\ \text{and}\ \Gamma_o(\omega')\le\epsilon_o,\\
+\infty,&\Phi_o(\omega')\le\epsilon_o<\Gamma_o(\omega'),
\end{cases}
\]

and require \(R_o(\omega')\le R\). This is a policy definition. Its
middle branch can differ from the exact positive-denominator ratio: for
\(\Phi=1/4000\), \(\Gamma=1/2000\) and \(\epsilon=1/1000\), it is zero
although \(\Gamma/\Phi=2\). Thus this test alone does not establish an
exact ratio ceiling.

After \(T\) transitions satisfying the first inequality,

\[
\Phi_o(\omega_T)\le\Phi_o(\omega_0)+
\sum_{t=0}^{T-1}\epsilon_{o,t}.
\]

This follows by summing the step inequalities. A fixed positive
tolerance gives a possible increase proportional to \(T\), rather than a
uniform infinite-time bound. A uniform bound requires the explicit
ceiling or a bounded cumulative tolerance. Strict non-increase is
obtained by setting each tolerance to zero.

\subsection{4. Coordinate estimates and their
limits}\label{coordinate-estimates-and-their-limits}

\textbf{Proposition 4.1: minimizing residuals.} If the quotient-residual
comparison in Section 3 holds, then for each observer and each of its
observed coordinates,

\[
w_{o,k}|r_o(\omega')_k|
\le\Phi_o(\omega')\le\Phi_o(\omega)+\epsilon_o.
\]

\textbf{Proof.} The first term is one nonnegative summand in the
weighted norm of the minimizing residual. The second inequality is the
assumed policy comparison.

The conclusion concerns \(r_o(\omega')\), not \(\pi_o\omega'\).
Different observers can select different minimizing residuals.
Coordinate coverage alone does not turn these observer-relative
residuals into a single raw-coordinate bound.

\textbf{Counterexample 4.2: complete coverage with unbounded raw
coordinates.} Take one directed edge with \(B=(-1,1)\), identity
coordinate observation and weight one. Every scalar field
\(\omega_t=(t)\) is \(B(0,t)^T\), so

\[
\Phi(\omega_t)=0,\qquad \Gamma(\omega_t)=0
\]

when there are no faces. The observer covers the only coordinate. A
transition from zero to \(\omega_t\) passes the residual comparisons and
zero-ratio convention for every \(t\), while \(|\omega_t|=|t|\) is
arbitrarily large. The statement
\(|\omega'_k|\le\Phi_o(\omega)+\epsilon_o\) is therefore false for
quotient residuals, even with complete coordinate coverage.

There is a valid raw-coordinate theorem for weighted norms. Define

\[
N_o(c)=\sum_{k\in I_o}w_{o,k}|c_k|.
\]

\textbf{Proposition 4.3: weighted input norms.} Suppose coverage is
complete and \(N_o(c')\le N_o(c)+\epsilon_o\) for every observer. For
every coordinate \(k\) choose an observer with \(k\in I_o\). Then

\[
w_{o,k}|c'_k|\le N_o(c)+\epsilon_o.
\]

\textbf{Proof.} The coordinate term is at most the full weighted input
norm, which is bounded by the assumed comparison. If \(w_{o,k}\ge1\),
the same budget bounds \(|c'_k|\). More generally divide by the
specified positive weight.

This applies when no quotient minimization is performed, or when the
supplied vectors are explicitly the residuals to which the weighted
norms apply. It does not justify replacing \(N_o\) by a quotient
seminorm on arbitrary raw fields.

\subsection{5. Transfer examples and candidate
ranking}\label{transfer-examples-and-candidate-ranking}

Complete coverage does not prohibit transfer between observed
components. On two disjoint cycle coordinates with weights \((2,1)\),
changing \((1,0)\) to \((0,1)\) reduces the weighted norm from two to
one. Both coordinates are observed, yet the defect changes location. To
forbid that transfer, a policy must include appropriate componentwise or
partition constraints.

Coverage also matters for input norms. Observers that see only the first
two of three coordinates assign zero observed norm to \((0,0,K)\) for
every \(K\). No bound on the third coordinate follows from those
observations.

For a finite set of candidates that passed the specified tests, one
possible ranking score is

\[
L(o)=\max_{a\in\mathcal O}\Phi_a(\omega'_o)+
\frac{\lambda}{|\mathcal O|}\sum_{a\in\mathcal O}
 \bigl(S_{a,o}+R_a(\omega'_o)\bigr)+c_o,
\]

where \(\lambda\ge0\), \(c_o\ge0\) is a supplied cost, and
\(S_{a,o}\ge0\) is a supplied constraint penalty. An implementation
without a clause evaluator may use \(S_{a,o}=\min(\Phi_a(\omega'_o),1)\)
as a surrogate; that surrogate is not a count of violated clauses.
Select a least-score candidate. An empty surviving set produces no
selection. These choices specify one algorithm, not an optimal
controller over an unspecified future trajectory.

\subsection{6. Numerical and formal
evidence}\label{numerical-and-formal-evidence}

\nolinkurl{code/mod_observer_robust_control_core.py} implements
finite-observer comparisons and a floating-point linear program when a
matrix \(B_o\) is supplied. This linear program is a numerical
computation, not an exact rational solver. The numerical observer object
checks matrix shapes but does not independently certify \(D_oB_o=0\);
that identity is a hypothesis of the cochain interpretation and must be
checked separately for supplied matrices. The numerical controller also
permits its configured comparison margin on ratio and absolute ceilings.
To interpret those checks mathematically, use the corresponding inflated
ceilings or set the comparison margin to zero; the observer's residual
tolerance remains a separate parameter.

\nolinkurl{lean4/ObserverRobustControlCore.lean} and
\nolinkurl{lean4/JointDetectorAdequacy.lean} verify statements about
integer vectors, natural-number weights and weighted input norms. Their
coordinate estimate instantiates Proposition 4.3, not a raw-coordinate
theorem for a quotient linear program. The zero-weight entries in their
finite examples represent omitted coordinates. The supplied census
records the actual declaration set and admitted kernel axioms.

The tests include the quotient/raw-coordinate counterexample and
distinguish numerical LP observations from exact arithmetic identities.
A successful finite test run does not establish statements about
undeclared observers.

\subsection{7. Discussion}\label{discussion}

The policy controls precisely the diagnostics it compares. Quotient
residuals ignore removable components; raw weighted norms do not.
Complete coordinate coverage helps obtain coordinate estimates for raw
input norms, but it cannot bound arbitrary components removed by
quotient minimization. Neither condition prevents all transfers,
constraint deletion or divergence under an unbounded cumulative
tolerance. Those properties require additional hypotheses and checks.

\subsection{References}\label{references}

\begin{enumerate}
\def\labelenumi{\arabic{enumi}.}
\tightlist
\item
  S. Boyd and L. Vandenberghe, \emph{Convex Optimization}, Cambridge
  University Press,

  \begin{enumerate}
  \def\labelenumii{\arabic{enumii}.}
  \setcounter{enumii}{2003}
  \tightlist
  \item
    \href{https://web.stanford.edu/~boyd/cvxbook/}{Author-hosted book}.
  \end{enumerate}
\item
  A. Hatcher, \emph{Algebraic Topology}, Cambridge University Press,
  2002, Section 3.1.
  \href{https://pi.math.cornell.edu/~hatcher/AT/ATpage.html}{Author-hosted
  book}.
\end{enumerate}

\end{document}

```

## `atlas/archive/070_pea/140_observer_robust_control_of_obstruction_diagnostics/_support/doi_assignment_2026_10_23_23604797/before/observer_control.zip.sha256`

- original: `atlas/archive/070_pea/140_observer_robust_control_of_obstruction_diagnostics/_support/doi_assignment_2026_10_23_23604797/before/observer_control.zip.sha256`
- sha256: `c1c808b536087a027b11fcc20692fc1b44716f4047d4317c98059562a53bcbbc`
- words: 2

```text
d2fb30c916a68862fb1b41f3703f68960afb4ab05f4cfda53e5a358adb85b3c6  observer_control.zip

```

## `atlas/archive/070_pea/140_observer_robust_control_of_obstruction_diagnostics/_support/doi_assignment_2026_10_23_23604797/before/observer_control_change_log.md`

- original: `atlas/archive/070_pea/140_observer_robust_control_of_obstruction_diagnostics/_support/doi_assignment_2026_10_23_23604797/before/observer_control_change_log.md`
- sha256: `80cd3dc773cc1d37dd7172f4e6d0adf47c7220f6751b77f95ec539d2d4aee5f7`
- words: 117

```markdown
# Revision history

## Version 2.1.3 — 2026-10-23

- Prepared republication metadata and reader-facing artifacts for this date.
- Retained mathematical claims, proof scope and the Lean 4.35.0 pin.
- Preserved the pre-preparation package outside the new deposit. No upload or new DOI is asserted.

## Version 2.1.2 — 2026-10-16

- Rewrote the manuscript as public mathematical exposition with explicit
  hypotheses, proofs, counterexamples and implementation boundaries.
- Removed unsupported external formal-source references and unverified
  scholarly citations from the current paper.
- Added source-bound TeX/PDF rendering, complete local declaration auditing,
  reproducibility instructions and a sealed archive of the revised sources.
- Retained previous release bytes outside the new public archive. No new
  Zenodo record or DOI is asserted.

```

## `atlas/archive/070_pea/140_observer_robust_control_of_obstruction_diagnostics/_support/doi_assignment_2026_10_23_23604797/before/README.md`

- original: `atlas/archive/070_pea/140_observer_robust_control_of_obstruction_diagnostics/_support/doi_assignment_2026_10_23_23604797/before/README.md`
- sha256: `515dc602480fd87ac6f234ce5b784d754e389b4e0211fc55af48dc3bd9df24e8`
- words: 228

```markdown
# Observer-relative control of cochain residuals

Jeremy H. Carroll. Version 2.1.3, 2026-10-23.

Read [observer_control.md](observer_control.md) or `observer_control.pdf`. The archive is `observer_control.zip` and its
checksum sidecar is `observer_control.zip.sha256`. This is a prepared revision; no new
publication or DOI is claimed.

Coordinate coverage does not bound raw cochains by a quotient residual. The corrected theorem bounds selected residuals, or raw vectors under an explicit weighted-input-norm assumption. The reference linear program uses floating-point arithmetic.

## Reproduction

``​`text
python -m pip install ".[dev]"
python -m pytest code/tests -p no:cacheprovider --runxfail
python verify_deposit.py --lean --require-archive
``​`

See [the quick start](docs/quick_start.md), [description](docs/descriptions.md)
and [references](docs/references.md). The two checksum manifests cover the
complete payload. Archive verification checks the complete deterministic ZIP,
its member bytes and its external SHA-256 sidecar.

## Licenses

| Material | License |
| --- | --- |
| Manuscript, renders and documentation | CC-BY-4.0, see LICENSE |
| Software, tests and Lean sources | Apache-2.0, see LICENSE-CODE |

Previous sources and identifiers are retained under `_support/history/` in the
research checkout. That directory is excluded from the new public archive.
It is not a dependency of the extracted package.

## Version lineage

The previous record is [10.5281/zenodo.20214468](https://doi.org/10.5281/zenodo.20214468), under concept
DOI [10.5281/zenodo.20214467](https://doi.org/10.5281/zenodo.20214467). These identifiers were checked
against DataCite on 2026-10-23. The prepared revision has no assigned version DOI.

For an extracted download whose ZIP remains in its parent directory, use
`python verify_deposit.py --lean --archive ../observer_control.zip`.

```

## `atlas/archive/070_pea/140_observer_robust_control_of_obstruction_diagnostics/_support/doi_assignment_2026_10_23_23604797/before/release_identity.json`

- original: `atlas/archive/070_pea/140_observer_robust_control_of_obstruction_diagnostics/_support/doi_assignment_2026_10_23_23604797/before/release_identity.json`
- sha256: `4cf580b7cf373ea11e0ad77a5439f8586a1523eec494bd0a55201240380c99ef`
- words: 57

```json
{
  "title": "Observer-relative control of cochain residuals",
  "version": "2.1.3",
  "publication_date": "2026-10-23",
  "manuscript": "observer_control.md",
  "archive": "observer_control.zip",
  "creators": [
    {
      "name": "Carroll, Jeremy H."
    }
  ],
  "upload_type": "publication",
  "publication_type": "preprint",
  "component_licenses": {
    "text": "CC-BY-4.0",
    "software": "Apache-2.0"
  },
  "doi": null,
  "concept_doi": "10.5281/zenodo.20214467",
  "status": "prepared_revision",
  "external_deposit_performed": false,
  "prior_record_verification": {
    "record_doi": "10.5281/zenodo.20214468",
    "concept_doi": "10.5281/zenodo.20214467",
    "source": "https://api.datacite.org/dois/10.5281/zenodo.20214468",
    "verified_on": "2026-10-16"
  },
  "source_baseline_commit": "a93efbd5f432bc91f88e27d85c1ad99436147b52"
}

```

## `atlas/archive/070_pea/140_observer_robust_control_of_obstruction_diagnostics/_support/doi_assignment_2026_10_23_23604797/before/render_binding.json`

- original: `atlas/archive/070_pea/140_observer_robust_control_of_obstruction_diagnostics/_support/doi_assignment_2026_10_23_23604797/before/render_binding.json`
- sha256: `c5a9bf772973ddec05e05826b01c2dc48275417c09ea74d183665a3560ce23dd`
- words: 39

```json
{
  "source": "observer_control.md",
  "tex": "observer_control.tex",
  "pdf": "observer_control.pdf",
  "sha256": {
    "observer_control.md": "bf403d6a95dd77ce92d14851ec9b6a26529e4991820aa20d1ec158e3defcc3cf",
    "observer_control.tex": "afde1d70a604ec3fdd6c3953b31ad0bc3f6f4ce3139600af33447e5b6f9acf5e",
    "observer_control.pdf": "c199bc68337b3078cb8f75b0b9eba7b3555c94d637f894736d20633e6b71af4d",
    "scripts/build_pdf.py": "c39dd7c84fa3bd3a108bff9fb7f50bdc22327943407bb33109dae6f61611f2b4",
    "scripts/paper_code_wrap.lua": "49aa40211133c471072887d6b4d86b20456af19c69af1e9c41e336041fd8d051"
  },
  "pages": 3,
  "missing_glyphs": 0,
  "overfull_hbox_gt_10pt": 0,
  "pandoc": "pandoc 3.7.0.2",
  "xelatex": "MiKTeX-XeTeX 4.16 (MiKTeX 25.12)",
  "passes": 3,
  "formal_replay": "NOT_PERFORMED"
}

```

## `atlas/archive/070_pea/140_observer_robust_control_of_obstruction_diagnostics/_support/doi_assignment_2026_10_23_23604797/before/SHA256SUMS`

- original: `atlas/archive/070_pea/140_observer_robust_control_of_obstruction_diagnostics/_support/doi_assignment_2026_10_23_23604797/before/SHA256SUMS`
- sha256: `7c6c0dcdc0b6f5e63297c93eaa1bbc61122af95d914895f41d6da61aee82e114`
- words: 74

```text
9e5f1b3c610b9c2da5c313bf81d577a7d1acec686bdb0384edefa6df0f90cd94  LICENSE
dd34e7cd31897051ac37dc4f90708b1f120c778c6261c057122a47c9c050f338  LICENSE-CODE
dcf7947f07c04a299cbe9a72934278e2497f28c563bec1beb3e1db11e45bfc40  MANIFEST.sha256
515dc602480fd87ac6f234ce5b784d754e389b4e0211fc55af48dc3bd9df24e8  README.md
c109aca88bc747b8578442a644adbdb6378a2bf8f42a95c14840535494898892  code/deposit_paths.py
a073a4a5fa9721c67bdded2ef106821045cb5137228144a2c8273ace243dd244  code/mod_observer_robust_control_core.py
e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855  code/tests/__init__.py
8ee9533ae953380bf7174e227433e89d1a48ba0d6886027b891e18c5e69af1f6  code/tests/test_coordinate_scope.py
d198a58068448c4ad421f5e1b518960735036cf113d999e8e7bd8b7b85cac061  code/tests/test_observer_robust_control.py
f5269d15270e9ddd44d9bd774d144e8dee62988b0e9308327c2e93facc410c05  code/tests/test_release_envelope.py
14f3f32f6a6cbef1926dcd9d7fc986880834c6dc7b456c32248636c7dcc18536  docs/descriptions.md
1b3d0a7473fd31feaca89275e590da9a8eb691742cb11a5c8dab8380286c24dd  docs/keywords.md
0cbf22cf6bae15cf9236aed4acfcae9a025eaaa39953b5cadf078ddfe74f8ed2  docs/quick_start.md
eab74a962ed55b7d60a6ed5bbba54919936737c2753cab99fa2b857edb6e311f  docs/references.md
3ac3c5eaafeb7df371b9a12145f3786a1f6b3ab638e3c138ac7d853ede366d25  lean4/Census.lean
a5b53fbb99a2a1d8f9d143c5c911961660d8e90b7577cde56a6191c697f48dab  lean4/JointDetectorAdequacy.lean
fa5e5a6ada5304d4fe1576e57f6712624b2465b06d0e99cdc534f98cf387cbc0  lean4/ObserverRobustControlCore.lean
0577b69b14981831dcba6919366c7a7d91bc7b70648c9e95839b29f12e5b5f9e  lean4/axiom_binding.json
9e82f2d3151f87fe9cb2131116c481459b67a9fe31cde1a859b7f390b845bf73  lean4/axiom_report.txt
9bb2dc663406c9706067297da0455ea30d63065bf9b2c8f2514e3670b850ad86  lean4/lake-manifest.json
8de736e18723e6473e332d1249889ed458fc3ad65588a8f2a53e3d7f2ca88ad9  lean4/lakefile.lean
ca5f1f601d34c49079e38d7e7041eb0f2a9c227fbc1df0f404820069a052330c  lean4/lean-toolchain
bf403d6a95dd77ce92d14851ec9b6a26529e4991820aa20d1ec158e3defcc3cf  observer_control.md
c199bc68337b3078cb8f75b0b9eba7b3555c94d637f894736d20633e6b71af4d  observer_control.pdf
afde1d70a604ec3fdd6c3953b31ad0bc3f6f4ce3139600af33447e5b6f9acf5e  observer_control.tex
80cd3dc773cc1d37dd7172f4e6d0adf47c7220f6751b77f95ec539d2d4aee5f7  observer_control_change_log.md
e12b75f86e9b038b49b28f94598e14304fbcccf3c291f86119fd26c8a4d0a784  pyproject.toml
4cf580b7cf373ea11e0ad77a5439f8586a1523eec494bd0a55201240380c99ef  release_identity.json
c5a9bf772973ddec05e05826b01c2dc48275417c09ea74d183665a3560ce23dd  render_binding.json
c39dd7c84fa3bd3a108bff9fb7f50bdc22327943407bb33109dae6f61611f2b4  scripts/build_pdf.py
49aa40211133c471072887d6b4d86b20456af19c69af1e9c41e336041fd8d051  scripts/paper_code_wrap.lua
e70ac60626e51034c3feff95fd68054bec6c949cd600eedafa1dbbc11b837527  scripts/regen_sha256sums.py
1b00949fdf8f1e9af56db87c0923a7b9d4f2418bc8e467faf12e75791fd1f886  tools/rebuild_release.py
d28818649897af1e24e5e12325941e40a7373b772224b2eb492e3ab91e5bba7f  tools/replay_lean_axiom_census.py
a8d0c1f9be1a04f95e4efdb373ad3daa17d34c1547de1a942d5dc4edb6a01425  tools/validate_release.py
f9f458cb87729fa9e513ceba6577bcf7d7beddcda4b10bfabaed785d130a2498  verify_deposit.py
052d27d9e8bbfa4143cfa0764d4fdbbcc2d76d34a55432f3b12bee50f7a47b97  zenodo_metadata.json

```

## `atlas/archive/070_pea/140_observer_robust_control_of_obstruction_diagnostics/_support/doi_assignment_2026_10_23_23604797/before/zenodo_metadata.json`

- original: `atlas/archive/070_pea/140_observer_robust_control_of_obstruction_diagnostics/_support/doi_assignment_2026_10_23_23604797/before/zenodo_metadata.json`
- sha256: `052d27d9e8bbfa4143cfa0764d4fdbbcc2d76d34a55432f3b12bee50f7a47b97`
- words: 251

```json
{
  "title": "Observer-relative control of cochain residuals",
  "upload_type": "publication",
  "publication_type": "preprint",
  "creators": [
    {
      "name": "Carroll, Jeremy H."
    }
  ],
  "publication_date": "2026-10-23",
  "version": "2.1.3",
  "language": "eng",
  "access_right": "open",
  "license": "cc-by-4.0",
  "description": "We study finite candidate-selection policies constrained by several coordinate\nobservers. Each observer specifies a projection, positive weights, a space of\nremovable differences and a closure map. The policy bounds the observer-relative\nquotient residual, the closure residual and their ratio. We distinguish two\ncoordinate estimates: a weighted norm bounds the coordinates of its input,\nwhereas a quotient seminorm bounds coordinates only of a selected minimizing\nresidual. Complete coordinate coverage does not remove this distinction.\nA one-edge example has zero quotient residual and arbitrarily large raw\ncoordinates, even with complete observation. We give the corrected estimates,\ncounterexamples to stronger transfer claims and a finite ranking rule. The\nsupplied Lean development treats integer weighted norms; a numerical reference\nimplementation additionally evaluates projected quotient problems.\n\nCoordinate coverage does not bound raw cochains by a quotient residual. The corrected theorem bounds selected residuals, or raw vectors under an explicit weighted-input-norm assumption. The reference linear program uses floating-point arithmetic.",
  "keywords": [
    "coordinate observers",
    "quotient seminorm",
    "weighted norm",
    "residual control",
    "coordinate coverage",
    "linear programming"
  ],
  "notes": "Manuscript and documentation: CC-BY-4.0. Software and tests: Apache-2.0. Prepared revision; not an assertion of a new deposit or DOI.",
  "related_identifiers": [
    {
      "identifier": "https://web.stanford.edu/~boyd/cvxbook/",
      "relation": "cites",
      "resource_type": "publication-book",
      "scheme": "url"
    },
    {
      "identifier": "https://pi.math.cornell.edu/~hatcher/AT/ATpage.html",
      "relation": "cites",
      "resource_type": "publication-book",
      "scheme": "url"
    },
    {
      "identifier": "10.5281/zenodo.20214467",
      "relation": "isVersionOf",
      "resource_type": "publication-preprint",
      "scheme": "doi"
    },
    {
      "identifier": "10.5281/zenodo.20214468",
      "relation": "isNewVersionOf",
      "resource_type": "publication-preprint",
      "scheme": "doi"
    }
  ]
}

```

## `atlas/archive/070_pea/140_observer_robust_control_of_obstruction_diagnostics/_support/doi_assignment_2026_10_23_23604797/before/docs/descriptions.md`

- original: `atlas/archive/070_pea/140_observer_robust_control_of_obstruction_diagnostics/_support/doi_assignment_2026_10_23_23604797/before/docs/descriptions.md`
- sha256: `14f3f32f6a6cbef1926dcd9d7fc986880834c6dc7b456c32248636c7dcc18536`
- words: 354

```markdown
# Observer-relative control of cochain residuals

Subtitle: A finite mathematical construction with explicit evidence boundaries

## Abstract

We study finite candidate-selection policies constrained by several coordinate
observers. Each observer specifies a projection, positive weights, a space of
removable differences and a closure map. The policy bounds the observer-relative
quotient residual, the closure residual and their ratio. We distinguish two
coordinate estimates: a weighted norm bounds the coordinates of its input,
whereas a quotient seminorm bounds coordinates only of a selected minimizing
residual. Complete coordinate coverage does not remove this distinction.
A one-edge example has zero quotient residual and arbitrarily large raw
coordinates, even with complete observation. We give the corrected estimates,
counterexamples to stronger transfer claims and a finite ranking rule. The
supplied Lean development treats integer weighted norms; a numerical reference
implementation additionally evaluates projected quotient problems.

## Why This Matters

The paper distinguishes what its diagnostic inequalities measure from stronger
claims that do not follow. Explicit definitions and counterexamples make the
selection policy and its limits inspectable.

## Core Theorems

The numbered propositions and proofs in the manuscript state their domains and
hypotheses. The revision separates quotient residuals, input norms, discrete
formal lemmas and numerical evaluations rather than treating them as equivalent.

## Formal Verification and Computational Artifacts

The package includes source code, tests, a pinned standalone Lean project, an
explicit declaration census and source-bound rendered files. The quick start
gives commands for replay. Each formal result retains the scope described in the
manuscript; test outcomes do not supply a theorem beyond that scope.

## Scope Boundaries and Non-Claims

Coordinate coverage does not bound raw cochains by a quotient residual. The corrected theorem bounds selected residuals, or raw vectors under an explicit weighted-input-norm assumption. The reference linear program uses floating-point arithmetic.

## Reproduction

See [quick_start.md](quick_start.md) for installation, tests, the Lean census,
rendering and independent archive checks. The manuscript and documentation use
CC-BY-4.0; software and tests use Apache-2.0.

## Related Identifiers and Citations

Verified scholarly sources are listed in [references.md](references.md).
The new revision has no assigned DOI. The previous record is [10.5281/zenodo.20214468](https://doi.org/10.5281/zenodo.20214468); its verified parent is [10.5281/zenodo.20214467](https://doi.org/10.5281/zenodo.20214467). The metadata records these version relationships.

```

## `atlas/archive/070_pea/140_observer_robust_control_of_obstruction_diagnostics/_support/doi_assignment_2026_10_23_23604797/before/docs/quick_start.md`

- original: `atlas/archive/070_pea/140_observer_robust_control_of_obstruction_diagnostics/_support/doi_assignment_2026_10_23_23604797/before/docs/quick_start.md`
- sha256: `0cbf22cf6bae15cf9236aed4acfcae9a025eaaa39953b5cadf078ddfe74f8ed2`
- words: 168

```markdown
# Reproduction

This is a prepared revision, version 2.1.3, dated 2026-10-23. No new deposit or
DOI assignment is implied. Keep `observer_control.zip` and its `.sha256` sidecar in the same download
directory, extract the ZIP there, and enter the extracted package folder.

Use Python 3.12 or later with the dependencies in `pyproject.toml`:

``​`text
python -m pip install ".[dev]"
python -m pytest code/tests -p no:cacheprovider --runxfail
python verify_deposit.py --lean --archive ../observer_control.zip
``​`

Lean is pinned in `lean4/lean-toolchain` and has no external package dependency.
Run `python tools/replay_lean_axiom_census.py --check` to replay the declaration
census. The checker compares the requested names, allowed axioms and source
hashes; it does not turn discrete lemmas into unproved real-valued statements.

Rendering requires Pandoc, XeLaTeX, Times New Roman, Consolas and Latin Modern
Math. Run `python scripts/build_pdf.py` from the package root. A source edit
invalidates its render binding and checksum manifests. After all validation,
`python tools/rebuild_release.py` refreshes the archive; use `--check` for
read-only envelope verification. Tests and builds write only excluded caches
and scratch outputs. Checksum agreement establishes byte identity.

```

## `atlas/archive/070_pea/150_operator_proposal_layer_for_finite_l1_obstruction_systems/CITATION.cff`

- original: `atlas/archive/070_pea/150_operator_proposal_layer_for_finite_l1_obstruction_systems/CITATION.cff`
- sha256: `66bebae72db5784b9c427c9e01b0f5c2e5ce22bbee9e0ef75b26f32588af27d9`
- words: 37

```text
cff-version: 1.2.0
message: "Please cite the published version DOI."
title: "Proposal selection and continuation-stable diagnostics on finite graphs"
type: article
authors:
  - family-names: Carroll
    given-names: Jeremy H.
version: 2.0.5
date-released: 2026-10-23
doi: 10.5281/zenodo.23604900
url: https://zenodo.org/records/23604900
license: CC-BY-4.0

```

## `atlas/archive/070_pea/150_operator_proposal_layer_for_finite_l1_obstruction_systems/MANIFEST.sha256`

- original: `atlas/archive/070_pea/150_operator_proposal_layer_for_finite_l1_obstruction_systems/MANIFEST.sha256`
- sha256: `47ef0d63da60aa7ea941bfda63154fa68737c6140c34fab0b8c1817438579d8e`
- words: 76

```text
48747480eddba024928d03be9bf83dc579e5515768647507a767e8187a85c9ab  .gitattributes
66bebae72db5784b9c427c9e01b0f5c2e5ce22bbee9e0ef75b26f32588af27d9  CITATION.cff
9e5f1b3c610b9c2da5c313bf81d577a7d1acec686bdb0384edefa6df0f90cd94  LICENSE
dd34e7cd31897051ac37dc4f90708b1f120c778c6261c057122a47c9c050f338  LICENSE-CODE
c53590784cfa55e77694c6f99c7f0735eea16f1ad29589e582d906451191a557  README.md
c109aca88bc747b8578442a644adbdb6378a2bf8f42a95c14840535494898892  code/deposit_paths.py
a033347ef4c4a8c8c1c0d3a8f29c1e835a5a13881b9d0051bd0093dfbcd67b27  code/mod_operator_proposal_core.py
2955b67ebdd6a894482f8bf3b0c7583add42e31131ab3ca20794d6670074ad0e  code/tests/__init__.py
fc2844d7eea033f0ec345a8f54c59fde2c56b2fe0d0f157298d5ab7495e6a412  code/tests/test_operator_proposal.py
f1d5b1268a183b4d6e4c1441e5382bd5c9f98b9bdb6827c57573b03b5db3a392  code/tests/test_release_envelope.py
e70fc525d6e13f7194d18f2a48295c1232e40524384c979f232acd61c38c1c58  code/tests/test_self_loop_incidence.py
0f91f9a92ce8d18d38cdedda2cac67ebe3330c8ac93c8635381592eed432a284  docs/descriptions.md
ea3b60f98f9a6704b2631a67dc77b2dc778ae771cdcca3b1d1acf795ae06fbd7  docs/keywords.md
196e01167807505d689bb7cdf274b37b509e58abca7677b5c9b0717732143543  docs/publication_record.json
fdfa643461d79454f8e2a46c2535db8bc61a21e86ce87e571ab0b30ab8f38e1e  docs/quick_start.md
b48b5ff2990c7d9f7521106d8e087f3f418a80504d3274bf2ff22209eda5d6e1  docs/references.md
0ec993ae5678fdd07a5c3cdecec055a1cef79ae553a59d8666130b4be22bfde0  lean4/Census.lean
cc3cef35e1133abd161489354d3c4043111268abaa1bfbb4afac8c27719e620a  lean4/Proposal.lean
26ff6c05ea48cbae9a85e9879b0111380aca932e1a642ab92d3bf8db4688bda5  lean4/axiom_binding.json
4f785f5cff55caff44e1e73594fd3605bc6a3c3b577d842616da7d3a44e94d4e  lean4/axiom_report.txt
20ac583ce8770897d32ffa101872badf1861cda0046cf7238eb68268f053ddb4  lean4/lake-manifest.json
9bb23b83602b34f1e696612e2f41e28a55ab75cdf4969e94361760e25f1a3879  lean4/lakefile.lean
ca5f1f601d34c49079e38d7e7041eb0f2a9c227fbc1df0f404820069a052330c  lean4/lean-toolchain
f255ebb9d3c1e3b026d626e573e07912ebf7bb82e7dcd92cd78f5bc72314bab1  operator_proposals.md
f52766c27ec4f39a60a09e2224943b2b301119e2a5166f0dd402a73666e58ad9  operator_proposals.pdf
4fb27ab8724474dbfca0da7688a96f53ecc08fdacc5ccf06bcbb4d3a12130cd2  operator_proposals.tex
fbd2393b364a1afa756fd6621fcc9a83e66e694f12ed2b9abfebab792fa64e8c  operator_proposals_change_log.md
30758169d0e794dd3c9f655184f056d669cf7b52d092adc053831c9045292656  pyproject.toml
871249177eadff131a4a72f29f81b3c21a0f85662f8eda16c3e55ceaba848cc0  release_identity.json
4efa0547fbd819b07062914e90089ed765c8f4f019944941a0fffaef33047d5c  render_binding.json
aa00afe11bd6b92e5b396b0212eca00ab1925d8fea456051c41dd9d673bac484  scripts/build_pdf.py
49aa40211133c471072887d6b4d86b20456af19c69af1e9c41e336041fd8d051  scripts/paper_code_wrap.lua
25de4c9ab9ec80a19ee7d3ab346b5b1db086647c9788d6518b36925edf35aab5  scripts/regen_sha256sums.py
850f89d29c8b4aab8bb1267487b3eef777bb7444197563bcd34e79e8269bfa8e  tools/rebuild_release.py
d28818649897af1e24e5e12325941e40a7373b772224b2eb492e3ab91e5bba7f  tools/replay_lean_axiom_census.py
0b5e2ffb2e22c20192af97e018bd6a48e9528ebff951d47fc0cfd6c567f471ec  tools/validate_release.py
afc753f532e0a780c097944cbf5057680b78b4d2d199d1e51e4c05b0858644e5  verify_deposit.py
ef57df821ba2ed956e29698a1b0bab584433dc607a5d37ed7d7acb45c67b2227  zenodo_metadata.json

```

## `atlas/archive/070_pea/150_operator_proposal_layer_for_finite_l1_obstruction_systems/operator_proposals.md`

- original: `atlas/archive/070_pea/150_operator_proposal_layer_for_finite_l1_obstruction_systems/operator_proposals.md`
- sha256: `f255ebb9d3c1e3b026d626e573e07912ebf7bb82e7dcd92cd78f5bc72314bab1`
- words: 1745

```markdown
<div align="center"># Proposal selection and continuation-stable diagnostics on finite graphs</div>
<div align="center">Jeremy H. Carroll</div>
<div align="center">2026-10-23</div>
<div align="center">Version 2.0.5</div>

## Abstract

We separate the generation of candidate edge fields from a decision rule based
on independently computed diagnostics. On a finite connected graph, distance
to the image of the incidence map measures failure of exactness. A declared
face map supplies a closure residual. A lexicographic comparison of diagnostics,
subject to a ratio condition, defines one proposal-selection policy. Equal
diagnostic traces have equal decisions by construction, but equal current
diagnostics need not remain equal after further proposals. For a declared
family of transformations, we characterize the largest equivalence relation
inside diagnostic equality that is preserved by every finite continuation.
We give explicit cycle examples distinguishing local exactness from global
exactness, and one-step decisions from continuation-stable state compression.
Executable paths additionally require agreement of adjacent endpoint states.
The accompanying exact rational checks and Lean results are scoped to their
stated finite and abstract objects.

## 1. Setting and purpose

Let $P=(V,E)$ be a finite directed graph whose underlying undirected graph is
connected. A field $\omega\in\mathbb R^E$ assigns a real value to each directed
edge. Reversing the orientation of an edge reverses the sign used in a path sum.
The incidence map is

$$
(Bf)_{ij}=f(j)-f(i).
$$

A proposal is a specified map $T$ taking a field to a candidate field. The
selection rule studied here evaluates the candidate field rather than the
proposal's name or description. This separation is an interface definition;
it does not establish that an arbitrary software system follows that definition.
The graph and convex-optimization foundations are standard [1,2].

## 2. Quotient residuals and cycle consistency

Define

$$
\Phi(\omega)=\min_f\|\omega-Bf\|_1.
$$

The minimum is attained: the residual space is affine and closed, and its
intersection with a sufficiently large norm ball is compact. Potentials need
not be unique; fixing one vertex removes the additive constant but does not
in general remove all minimizer nonuniqueness.

For a signed graph cycle $C$, write
$\Delta_C(\omega)=\sum_{e\in C}\epsilon_e\omega_e$, where the sign records
agreement with the traversal orientation.

**Theorem 2.1.** The following are equivalent:

1. $\Phi(\omega)=0$.
2. $\omega=Bf$ for some potential $f$.
3. $\Delta_C(\omega)=0$ for every cycle $C$.

**Proof.** Attainment makes the first two equivalent. If $\omega=Bf$, summing
around a cycle telescopes to zero. Conversely choose a root and define $f(v)$
as the signed sum along a path from that root to $v$. Two such paths differ
by a cycle-space element; the zero-cycle condition makes the sum independent
of the path. Applying this to the endpoints of an edge gives $Bf=\omega$.
Checking a cycle basis suffices by linearity.

On a tree every field is exact. On a cyclically oriented triangle,

$$
\Phi(\omega)=|\omega_1+\omega_2+\omega_3|.
$$

Every residual has this same signed sum, giving the lower bound by the triangle
inequality. A potential can set two residual coordinates to zero, attaining it.

For rational data, an exact primal–dual witness consists of a potential $f$,
residual $h=\omega-Bf$ and vector $\varphi$ such that

$$
B^T\varphi=0,\qquad \|\varphi\|_\infty\le1,\qquad
\varphi^T\omega=\|h\|_1.
$$

For any other potential $a$, dual feasibility gives
$\varphi^T\omega=\varphi^T(\omega-Ba)\le\|\omega-Ba\|_1$.
Thus the equality certifies optimality without trusting the solver that supplied
the witness. Existence of a witness for every arbitrary numerical input is a
separate solver question.

## 3. Closure residuals and ratio conventions

When faces are specified, let $D$ be their signed edge-to-face map and require
$DB=0$. For any minimizing residual $h=\omega-Bf^*$,

$$
\Gamma(\omega)=\|Dh\|_1=\|D\omega\|_1
\le\|D\|_{1\to1}\Phi(\omega).
$$

The equality follows from $DB=0$; the inequality is the induced norm bound.
Closure is therefore independent of the chosen minimizer. Without faces one
may use a zero-dimensional target and $D=0$, giving $\Gamma=0$ by explicit
convention; no additional face information is thereby recovered.

For $\Phi>0$ the exact ratio is $\Gamma/\Phi$. A numerical policy can instead
define, for $\epsilon\ge0$,

$$
R_\epsilon=
\begin{cases}
\Gamma/\Phi,&\Phi>\epsilon,\\
0,&\Phi\le\epsilon\ \text{and}\ \Gamma\le\epsilon,\\
+\infty,&\Phi\le\epsilon<\Gamma.
\end{cases}
$$

The infinity value marks rejection under the policy; it is not an infinite
geometric curvature. With $\Phi=1/4000$, $\Gamma=1/2000$ and
$\epsilon=1/1000$, the policy ratio is zero while the exact ratio is two.
Passing a ceiling on $R_\epsilon$ consequently does not establish the same
ceiling on the exact ratio.

## 4. Decisions based on diagnostic traces

Let $d(\omega)=(\Phi(\omega),\Gamma(\omega),X(\omega))$, where $X$ is a
declared auxiliary function. If it depends on a selected minimizing residual,
the selection convention is part of the definition of $d$. If no such function
has been independently specified, setting $X=0$ supplies no extra information.

One exact policy accepts $\omega\to\omega'$ when $R_\epsilon(\omega')\le R_{\max}$
is finite and the triple $d(\omega')$ is strictly lexicographically smaller than
$d(\omega)$. This means a decrease of the first coordinate, or a tie there and
a decrease of the second, or ties in both and a decrease of the third.

**Proposition 4.1.** Two proposals with the same before/after diagnostics and
the same ratio-test value receive the same decision under this policy.

**Proof.** The decision is the stated function of those values. The proposal
label is not an argument of that function.

This is a property of the specified interface, not a claim that identical labels
have identical effects. An implementation must compute or verify the diagnostic
values from the candidate fields. Caller-supplied numbers alone do not certify
the connection to those fields. Strict real-valued descent also need not
terminate: the sequence $1,1/2,1/3,\ldots$ strictly decreases indefinitely.

## 5. Examples of information lost by a diagnostic

### Local exactness does not imply global exactness

On a directed triangle take $\omega=(1,0,0)$. Restrict it to each of the two-edge
path subgraphs. Each path is a tree, so each restriction has zero quotient
residual. The restrictions agree on shared edges and assemble into the given
global field, whose residual is one. Compatible local edge values can therefore
form a global field without making that field exact. This example distinguishes
gluing of data from the additional cycle condition for gluing potentials.

### A periodic proposal need not be selected

Cyclically shifting the three coordinates of $(1,0,0)$ produces a period-three
orbit. Every field in that orbit has cycle sum one and the same quotient
residual. With $D=0$ and $X=0$, none of those steps meets the strict selection
rule. Noncommuting transformations likewise need not be distinguished by a
diagnostic: their different outputs may be mapped to the same diagnostic value.

### Equal current diagnostics can separate after a continuation

Let $x=(1,0,0)$ and $y=(-1,0,0)$ on the triangle, again with $D=0$ and $X=0$.
Both have $d=(1,0,0)$. For the translation $T(w)=w+(1,0,0)$,

$$
\Phi(Tx)=2,\qquad \Phi(Ty)=0.
$$

Thus equality of current diagnostics does not permit identification of the two
states if subsequent translations must be represented correctly.

## 6. Continuation-stable equivalence

Let $X$ be any state set, $d:X\to Y$ an observation map and $\mathcal T$ a
declared family of total maps $X\to X$. Write $\mathcal T^*$ for finite
compositions, including the identity. Define

$$
x\sim y\quad\Longleftrightarrow\quad
d(Wx)=d(Wy)\text{ for every }W\in\mathcal T^*.
$$

**Theorem 6.1.** This is the largest equivalence relation contained in
$\ker d$ that is preserved by each map in $\mathcal T$.

**Proof.** Reflexivity, symmetry and transitivity hold pointwise after every
continuation. The identity continuation gives $\sim\,\subseteq\ker d$.
If $x\sim y$ and $T\in\mathcal T$, then every $W\circ T$ is another finite
continuation, so $d(WTx)=d(WTy)$; hence $Tx\sim Ty$.

Let $R\subseteq\ker d$ be an equivalence relation preserved by all admitted
maps. Induction on word length gives $Wx\,R\,Wy$ whenever $x\,R\,y$.
Containment in $\ker d$ gives $d(Wx)=d(Wy)$ for each word, so $R\subseteq\sim$.
This establishes maximality.

The quotient supports well-defined maps $[T]([x])=[Tx]$ and
$\bar d([x])=d(x)$. It is the coarsest state quotient preserving all the
specified finite observations and transformations. If $\ker d$ is already
preserved by every admitted map, it equals $\sim$. At the other extreme, if
$d$ is nonconstant and all total maps are admitted, $\sim$ is equality: any two
distinct states can be sent to two states distinguished by $d$.

These statements are relative to the specified family. They do not provide an
algorithm for computing this relation on an arbitrary infinite state space.

## 7. Finite vector-valued fields

The residual definition extends to a fixed norm $g$ on $\mathbb R^k$:

$$
\Phi_g(\omega)=\min_{f:V\to\mathbb R^k}
\sum_{e\in E}g\bigl(\omega_e-(Bf)_e\bigr).
$$

Finite-dimensionality again gives attainment. Coordinatewise application of
the path-sum argument shows that this residual is zero exactly when the
vector-valued field is exact. Choosing $g=\|\cdot\|_1$ separates the problem
into scalar channels; choosing $g=\|\cdot\|_2$ couples them within each edge.
Neither choice is selected by the scalar quotient construction alone.
The bundled reference solver is scalar; this formula is a mathematical extension,
not a claim that the solver implements every vector-valued norm problem.

Matrix-based proposals need no privileged role in selection. For example, if
$A^T=-A$ and $B^T=-B$, then $[A,B]^T=-[A,B]$. Commutators therefore stay in
the space of real skew-symmetric matrices. A particular generating family
need not generate that entire Lie algebra, and this closure observation imposes
no residual decrease on a proposed field.

## 8. Paths, implementation and formal scope

A list of individually accepted steps need not be an executable trajectory.
Adjacent steps must also satisfy equality of the preceding target state and
following source state. Diagnostic equality at the boundary does not imply
state equality, as the translation example demonstrates.

`code/mod_operator_proposal_core.py` implements exact rational witness checks,
the diagnostic comparison and endpoint checks. Its general graph solver uses
a two-phase simplex over rational numbers and independently checks the resulting
primal–dual equality. The existence of the mathematical optimum does not imply
that every possible input representation or solver implementation is correct;
the witness checker supplies a separate condition on each returned result.

`lean4/Proposal.lean` verifies integer triangle identities, preservation of a
finite path predicate under label erasure, and the continuation-equivalence
properties for arbitrary state and observation types. Its finite path example
uses natural-number before/after values; it is not a mechanization of every
real-valued graph diagnostic or numerical solver. No external formal theorem
names or absent source files are needed for the results cited here.

## 9. Discussion

Diagnostic equality has several distinct uses: defining equal one-step decisions,
assembling compatible edge data, and identifying states under future transformations.
The first does not imply the other two. A selected proposal satisfies the stated
comparison policy; further properties such as feasibility, constraint preservation
and convergence require their own evidence. The continuation relation gives an
exact criterion for state identification relative to a declared transformation
family, without turning that criterion into an unrestricted compression claim.

## Publication information

Version DOI: [10.5281/zenodo.23604900](https://doi.org/10.5281/zenodo.23604900).
Concept DOI: [10.5281/zenodo.20213063](https://doi.org/10.5281/zenodo.20213063).
The public record identifies the October 23, 2026 edition as version 2.0.5.

## References

1. A. Hatcher, *Algebraic Topology*, Cambridge University Press, 2002, Sections
   2.1 and 3.1. [Author-hosted book](https://pi.math.cornell.edu/~hatcher/AT/ATpage.html).
2. S. Boyd and L. Vandenberghe, *Convex Optimization*, Cambridge University Press,
   2004, Chapters 4–5. [Author-hosted book](https://web.stanford.edu/~boyd/cvxbook/).

```

## `atlas/archive/070_pea/150_operator_proposal_layer_for_finite_l1_obstruction_systems/operator_proposals.tex`

- original: `atlas/archive/070_pea/150_operator_proposal_layer_for_finite_l1_obstruction_systems/operator_proposals.tex`
- sha256: `4fb27ab8724474dbfca0da7688a96f53ecc08fdacc5ccf06bcbb4d3a12130cd2`
- words: 1871

```tex
% manuscript-sha256: f255ebb9d3c1e3b026d626e573e07912ebf7bb82e7dcd92cd78f5bc72314bab1
% Options for packages loaded elsewhere
\PassOptionsToPackage{unicode}{hyperref}
\PassOptionsToPackage{hyphens}{url}
\documentclass[
]{article}
\usepackage{xcolor}
\usepackage[margin=1in]{geometry}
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
  \setmainfont[]{Times New Roman}
  \setmonofont[]{Consolas}
  \setmathfont[]{Latin Modern Math}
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
\setlength{\emergencystretch}{3em} % prevent overfull lines
\providecommand{\tightlist}{%
  \setlength{\itemsep}{0pt}\setlength{\parskip}{0pt}}
\usepackage{bookmark}
\IfFileExists{xurl.sty}{\usepackage{xurl}}{} % add URL line breaks if available
\urlstyle{same}
\hypersetup{
  hidelinks,
  pdfcreator={LaTeX via pandoc}}

\author{}
\date{}

\allowdisplaybreaks
\begin{document}

\begin{center}
{\LARGE\bfseries Proposal selection and continuation-stable diagnostics on finite graphs\par}
Jeremy H. Carroll\par
2026-10-23\par
Version 2.0.5\par
\end{center}

\subsection{Abstract}\label{abstract}

We separate the generation of candidate edge fields from a decision rule
based on independently computed diagnostics. On a finite connected
graph, distance to the image of the incidence map measures failure of
exactness. A declared face map supplies a closure residual. A
lexicographic comparison of diagnostics, subject to a ratio condition,
defines one proposal-selection policy. Equal diagnostic traces have
equal decisions by construction, but equal current diagnostics need not
remain equal after further proposals. For a declared family of
transformations, we characterize the largest equivalence relation inside
diagnostic equality that is preserved by every finite continuation. We
give explicit cycle examples distinguishing local exactness from global
exactness, and one-step decisions from continuation-stable state
compression. Executable paths additionally require agreement of adjacent
endpoint states. The accompanying exact rational checks and Lean results
are scoped to their stated finite and abstract objects.

\subsection{1. Setting and purpose}\label{setting-and-purpose}

Let \(P=(V,E)\) be a finite directed graph whose underlying undirected
graph is connected. A field \(\omega\in\mathbb R^E\) assigns a real
value to each directed edge. Reversing the orientation of an edge
reverses the sign used in a path sum. The incidence map is

\[
(Bf)_{ij}=f(j)-f(i).
\]

A proposal is a specified map \(T\) taking a field to a candidate field.
The selection rule studied here evaluates the candidate field rather
than the proposal's name or description. This separation is an interface
definition; it does not establish that an arbitrary software system
follows that definition. The graph and convex-optimization foundations
are standard {[}1,2{]}.

\subsection{2. Quotient residuals and cycle
consistency}\label{quotient-residuals-and-cycle-consistency}

Define

\[
\Phi(\omega)=\min_f\|\omega-Bf\|_1.
\]

The minimum is attained: the residual space is affine and closed, and
its intersection with a sufficiently large norm ball is compact.
Potentials need not be unique; fixing one vertex removes the additive
constant but does not in general remove all minimizer nonuniqueness.

For a signed graph cycle \(C\), write
\(\Delta_C(\omega)=\sum_{e\in C}\epsilon_e\omega_e\), where the sign
records agreement with the traversal orientation.

\textbf{Theorem 2.1.} The following are equivalent:

\begin{enumerate}
\def\labelenumi{\arabic{enumi}.}
\tightlist
\item
  \(\Phi(\omega)=0\).
\item
  \(\omega=Bf\) for some potential \(f\).
\item
  \(\Delta_C(\omega)=0\) for every cycle \(C\).
\end{enumerate}

\textbf{Proof.} Attainment makes the first two equivalent. If
\(\omega=Bf\), summing around a cycle telescopes to zero. Conversely
choose a root and define \(f(v)\) as the signed sum along a path from
that root to \(v\). Two such paths differ by a cycle-space element; the
zero-cycle condition makes the sum independent of the path. Applying
this to the endpoints of an edge gives \(Bf=\omega\). Checking a cycle
basis suffices by linearity.

On a tree every field is exact. On a cyclically oriented triangle,

\[
\Phi(\omega)=|\omega_1+\omega_2+\omega_3|.
\]

Every residual has this same signed sum, giving the lower bound by the
triangle inequality. A potential can set two residual coordinates to
zero, attaining it.

For rational data, an exact primal--dual witness consists of a potential
\(f\), residual \(h=\omega-Bf\) and vector \(\varphi\) such that

\[
B^T\varphi=0,\qquad \|\varphi\|_\infty\le1,\qquad
\varphi^T\omega=\|h\|_1.
\]

For any other potential \(a\), dual feasibility gives
\(\varphi^T\omega=\varphi^T(\omega-Ba)\le\|\omega-Ba\|_1\). Thus the
equality certifies optimality without trusting the solver that supplied
the witness. Existence of a witness for every arbitrary numerical input
is a separate solver question.

\subsection{3. Closure residuals and ratio
conventions}\label{closure-residuals-and-ratio-conventions}

When faces are specified, let \(D\) be their signed edge-to-face map and
require \(DB=0\). For any minimizing residual \(h=\omega-Bf^*\),

\[
\Gamma(\omega)=\|Dh\|_1=\|D\omega\|_1
\le\|D\|_{1\to1}\Phi(\omega).
\]

The equality follows from \(DB=0\); the inequality is the induced norm
bound. Closure is therefore independent of the chosen minimizer. Without
faces one may use a zero-dimensional target and \(D=0\), giving
\(\Gamma=0\) by explicit convention; no additional face information is
thereby recovered.

For \(\Phi>0\) the exact ratio is \(\Gamma/\Phi\). A numerical policy
can instead define, for \(\epsilon\ge0\),

\[
R_\epsilon=
\begin{cases}
\Gamma/\Phi,&\Phi>\epsilon,\\
0,&\Phi\le\epsilon\ \text{and}\ \Gamma\le\epsilon,\\
+\infty,&\Phi\le\epsilon<\Gamma.
\end{cases}
\]

The infinity value marks rejection under the policy; it is not an
infinite geometric curvature. With \(\Phi=1/4000\), \(\Gamma=1/2000\)
and \(\epsilon=1/1000\), the policy ratio is zero while the exact ratio
is two. Passing a ceiling on \(R_\epsilon\) consequently does not
establish the same ceiling on the exact ratio.

\subsection{4. Decisions based on diagnostic
traces}\label{decisions-based-on-diagnostic-traces}

Let \(d(\omega)=(\Phi(\omega),\Gamma(\omega),X(\omega))\), where \(X\)
is a declared auxiliary function. If it depends on a selected minimizing
residual, the selection convention is part of the definition of \(d\).
If no such function has been independently specified, setting \(X=0\)
supplies no extra information.

One exact policy accepts \(\omega\to\omega'\) when
\(R_\epsilon(\omega')\le R_{\max}\) is finite and the triple
\(d(\omega')\) is strictly lexicographically smaller than \(d(\omega)\).
This means a decrease of the first coordinate, or a tie there and a
decrease of the second, or ties in both and a decrease of the third.

\textbf{Proposition 4.1.} Two proposals with the same before/after
diagnostics and the same ratio-test value receive the same decision
under this policy.

\textbf{Proof.} The decision is the stated function of those values. The
proposal label is not an argument of that function.

This is a property of the specified interface, not a claim that
identical labels have identical effects. An implementation must compute
or verify the diagnostic values from the candidate fields.
Caller-supplied numbers alone do not certify the connection to those
fields. Strict real-valued descent also need not terminate: the sequence
\(1,1/2,1/3,\ldots\) strictly decreases indefinitely.

\subsection{5. Examples of information lost by a
diagnostic}\label{examples-of-information-lost-by-a-diagnostic}

\subsubsection{Local exactness does not imply global
exactness}\label{local-exactness-does-not-imply-global-exactness}

On a directed triangle take \(\omega=(1,0,0)\). Restrict it to each of
the two-edge path subgraphs. Each path is a tree, so each restriction
has zero quotient residual. The restrictions agree on shared edges and
assemble into the given global field, whose residual is one. Compatible
local edge values can therefore form a global field without making that
field exact. This example distinguishes gluing of data from the
additional cycle condition for gluing potentials.

\subsubsection{A periodic proposal need not be
selected}\label{a-periodic-proposal-need-not-be-selected}

Cyclically shifting the three coordinates of \((1,0,0)\) produces a
period-three orbit. Every field in that orbit has cycle sum one and the
same quotient residual. With \(D=0\) and \(X=0\), none of those steps
meets the strict selection rule. Noncommuting transformations likewise
need not be distinguished by a diagnostic: their different outputs may
be mapped to the same diagnostic value.

\subsubsection{Equal current diagnostics can separate after a
continuation}\label{equal-current-diagnostics-can-separate-after-a-continuation}

Let \(x=(1,0,0)\) and \(y=(-1,0,0)\) on the triangle, again with \(D=0\)
and \(X=0\). Both have \(d=(1,0,0)\). For the translation
\(T(w)=w+(1,0,0)\),

\[
\Phi(Tx)=2,\qquad \Phi(Ty)=0.
\]

Thus equality of current diagnostics does not permit identification of
the two states if subsequent translations must be represented correctly.

\subsection{6. Continuation-stable
equivalence}\label{continuation-stable-equivalence}

Let \(X\) be any state set, \(d:X\to Y\) an observation map and
\(\mathcal T\) a declared family of total maps \(X\to X\). Write
\(\mathcal T^*\) for finite compositions, including the identity. Define

\[
x\sim y\quad\Longleftrightarrow\quad
d(Wx)=d(Wy)\text{ for every }W\in\mathcal T^*.
\]

\textbf{Theorem 6.1.} This is the largest equivalence relation contained
in \(\ker d\) that is preserved by each map in \(\mathcal T\).

\textbf{Proof.} Reflexivity, symmetry and transitivity hold pointwise
after every continuation. The identity continuation gives
\(\sim\,\subseteq\ker d\). If \(x\sim y\) and \(T\in\mathcal T\), then
every \(W\circ T\) is another finite continuation, so \(d(WTx)=d(WTy)\);
hence \(Tx\sim Ty\).

Let \(R\subseteq\ker d\) be an equivalence relation preserved by all
admitted maps. Induction on word length gives \(Wx\,R\,Wy\) whenever
\(x\,R\,y\). Containment in \(\ker d\) gives \(d(Wx)=d(Wy)\) for each
word, so \(R\subseteq\sim\). This establishes maximality.

The quotient supports well-defined maps \([T]([x])=[Tx]\) and
\(\bar d([x])=d(x)\). It is the coarsest state quotient preserving all
the specified finite observations and transformations. If \(\ker d\) is
already preserved by every admitted map, it equals \(\sim\). At the
other extreme, if \(d\) is nonconstant and all total maps are admitted,
\(\sim\) is equality: any two distinct states can be sent to two states
distinguished by \(d\).

These statements are relative to the specified family. They do not
provide an algorithm for computing this relation on an arbitrary
infinite state space.

\subsection{7. Finite vector-valued
fields}\label{finite-vector-valued-fields}

The residual definition extends to a fixed norm \(g\) on
\(\mathbb R^k\):

\[
\Phi_g(\omega)=\min_{f:V\to\mathbb R^k}
\sum_{e\in E}g\bigl(\omega_e-(Bf)_e\bigr).
\]

Finite-dimensionality again gives attainment. Coordinatewise application
of the path-sum argument shows that this residual is zero exactly when
the vector-valued field is exact. Choosing \(g=\|\cdot\|_1\) separates
the problem into scalar channels; choosing \(g=\|\cdot\|_2\) couples
them within each edge. Neither choice is selected by the scalar quotient
construction alone. The bundled reference solver is scalar; this formula
is a mathematical extension, not a claim that the solver implements
every vector-valued norm problem.

Matrix-based proposals need no privileged role in selection. For
example, if \(A^T=-A\) and \(B^T=-B\), then \([A,B]^T=-[A,B]\).
Commutators therefore stay in the space of real skew-symmetric matrices.
A particular generating family need not generate that entire Lie
algebra, and this closure observation imposes no residual decrease on a
proposed field.

\subsection{8. Paths, implementation and formal
scope}\label{paths-implementation-and-formal-scope}

A list of individually accepted steps need not be an executable
trajectory. Adjacent steps must also satisfy equality of the preceding
target state and following source state. Diagnostic equality at the
boundary does not imply state equality, as the translation example
demonstrates.

\nolinkurl{code/mod_operator_proposal_core.py} implements exact rational
witness checks, the diagnostic comparison and endpoint checks. Its
general graph solver uses a two-phase simplex over rational numbers and
independently checks the resulting primal--dual equality. The existence
of the mathematical optimum does not imply that every possible input
representation or solver implementation is correct; the witness checker
supplies a separate condition on each returned result.

\nolinkurl{lean4/Proposal.lean} verifies integer triangle identities,
preservation of a finite path predicate under label erasure, and the
continuation-equivalence properties for arbitrary state and observation
types. Its finite path example uses natural-number before/after values;
it is not a mechanization of every real-valued graph diagnostic or
numerical solver. No external formal theorem names or absent source
files are needed for the results cited here.

\subsection{9. Discussion}\label{discussion}

Diagnostic equality has several distinct uses: defining equal one-step
decisions, assembling compatible edge data, and identifying states under
future transformations. The first does not imply the other two. A
selected proposal satisfies the stated comparison policy; further
properties such as feasibility, constraint preservation and convergence
require their own evidence. The continuation relation gives an exact
criterion for state identification relative to a declared transformation
family, without turning that criterion into an unrestricted compression
claim.

\subsection{Publication information}\label{publication-information}

Version DOI:
\href{https://doi.org/10.5281/zenodo.23604900}{10.5281/zenodo.23604900}.
Concept DOI:
\href{https://doi.org/10.5281/zenodo.20213063}{10.5281/zenodo.20213063}.
The public record identifies the October 23, 2026 edition as version
2.0.5.

\subsection{References}\label{references}

\begin{enumerate}
\def\labelenumi{\arabic{enumi}.}
\tightlist
\item
  A. Hatcher, \emph{Algebraic Topology}, Cambridge University Press,
  2002, Sections 2.1 and 3.1.
  \href{https://pi.math.cornell.edu/~hatcher/AT/ATpage.html}{Author-hosted
  book}.
\item
  S. Boyd and L. Vandenberghe, \emph{Convex Optimization}, Cambridge
  University Press, 2004, Chapters 4--5.
  \href{https://web.stanford.edu/~boyd/cvxbook/}{Author-hosted book}.
\end{enumerate}

\end{document}

```

## `atlas/archive/070_pea/150_operator_proposal_layer_for_finite_l1_obstruction_systems/operator_proposals.zip.sha256`

- original: `atlas/archive/070_pea/150_operator_proposal_layer_for_finite_l1_obstruction_systems/operator_proposals.zip.sha256`
- sha256: `c1afe6043d253c19fe2b21c47a7541fd4f81d788ba930c74d383230a35a12fbe`
- words: 2

```text
59eb7c79a137fd2295be204bb9c9ba5049f96f5177620f34ee0f8e3df61844d7  operator_proposals.zip

```

## `atlas/archive/070_pea/150_operator_proposal_layer_for_finite_l1_obstruction_systems/operator_proposals_change_log.md`

- original: `atlas/archive/070_pea/150_operator_proposal_layer_for_finite_l1_obstruction_systems/operator_proposals_change_log.md`
- sha256: `fbd2393b364a1afa756fd6621fcc9a83e66e694f12ed2b9abfebab792fa64e8c`
- words: 151

```markdown
# Revision history

## Version 2.0.5 — 2026-10-23

- Prepared republication metadata and reader-facing artifacts for this date.
- Retained mathematical claims, proof scope and the Lean 4.35.0 pin.
- Initial preparation preserved the earlier package before DOI assignment.
- Recorded published DOI `10.5281/zenodo.23604900` and confirmed its concept DOI as `10.5281/zenodo.20213063`, verified against Zenodo and DataCite.
- Preserved the downloaded published PDF and ZIP, which matched the pre-refresh local bytes. Rebuilt local DOI-bearing artifacts; no replacement upload was performed.

## Version 2.0.4 — 2026-10-16

- Rewrote the manuscript as public mathematical exposition with explicit
  hypotheses, proofs, counterexamples and implementation boundaries.
- Removed unsupported external formal-source references and unverified
  scholarly citations from the current paper.
- Added source-bound TeX/PDF rendering, complete local declaration auditing,
  reproducibility instructions and a sealed archive of the revised sources.
- Retained previous release bytes outside the new public archive. No new
  Zenodo record or DOI is asserted.

```

## `atlas/archive/070_pea/150_operator_proposal_layer_for_finite_l1_obstruction_systems/pyproject.toml`

- original: `atlas/archive/070_pea/150_operator_proposal_layer_for_finite_l1_obstruction_systems/pyproject.toml`
- sha256: `30758169d0e794dd3c9f655184f056d669cf7b52d092adc053831c9045292656`
- words: 61

```text
[build-system]
requires = ["setuptools>=61"]
build-backend = "setuptools.build_meta"

[project]
name = "paper-026-operator-proposals"
version = "2.0.5"
description = "Proposal selection and continuation-stable diagnostics on finite graphs"
readme = "README.md"
requires-python = ">=3.12"
dependencies = []

[project.optional-dependencies]
dev = ["pytest>=8.3,<10"]

[tool.setuptools]
package-dir = {"" = "code"}
py-modules = ["mod_operator_proposal_core", "deposit_paths"]

[tool.pytest.ini_options]
testpaths = ["code/tests"]
pythonpath = ["code"]

[tool.ruff]
target-version = "py312"
line-length = 100

```

## `atlas/archive/070_pea/150_operator_proposal_layer_for_finite_l1_obstruction_systems/README.md`

- original: `atlas/archive/070_pea/150_operator_proposal_layer_for_finite_l1_obstruction_systems/README.md`
- sha256: `c53590784cfa55e77694c6f99c7f0735eea16f1ad29589e582d906451191a557`
- words: 287

```markdown
# Proposal selection and continuation-stable diagnostics on finite graphs

Jeremy H. Carroll. Version 2.0.5, 2026-10-23.

Read [operator_proposals.md](operator_proposals.md) or `operator_proposals.pdf`. The archive is `operator_proposals.zip` and its
checksum sidecar is `operator_proposals.zip.sha256`. Published version DOI: [10.5281/zenodo.23604900](https://doi.org/10.5281/zenodo.23604900). The local package now records the DOI and confirmed concept lineage; these refreshed files have not been uploaded to replace the deposited files.

The scalar graph solver uses exact rational witnesses. The vector-valued extension is mathematical, not a generic numerical implementation. Label erasure for one-step decisions does not imply stable state compression under arbitrary continuations.

## Reproduction

``​`text
python -m pip install ".[dev]"
python -m pytest code/tests -p no:cacheprovider --runxfail
python verify_deposit.py --lean --require-archive
``​`

See [the quick start](docs/quick_start.md), [description](docs/descriptions.md)
and [references](docs/references.md). The two checksum manifests cover the
complete payload. Archive verification checks the complete deterministic ZIP,
its member bytes and its external SHA-256 sidecar.

## Licenses

| Material | License |
| --- | --- |
| Manuscript, renders and documentation | CC-BY-4.0, see LICENSE |
| Software, tests and Lean sources | Apache-2.0, see LICENSE-CODE |

Previous sources and identifiers are retained under `_support/history/` in the
research checkout. That directory is excluded from the new public archive.
It is not a dependency of the extracted package.

## Version lineage

The current record is [10.5281/zenodo.23604900](https://doi.org/10.5281/zenodo.23604900), under concept DOI
[10.5281/zenodo.20213063](https://doi.org/10.5281/zenodo.20213063). Both were verified against Zenodo and DataCite on 2026-10-23. The registry labels this edition `v2.0.5 Pre-Print`; the package uses semantic version `2.0.5`.

The earlier record `10.5281/zenodo.20213064` belongs to the same concept DOI. The existing concept lineage is preserved. The [publication record](docs/publication_record.json) binds the downloaded published PDF and ZIP, which matched the local files before this DOI refresh.

For an extracted download whose ZIP remains in its parent directory, use
`python verify_deposit.py --lean --archive ../operator_proposals.zip`.

```

## `atlas/archive/070_pea/150_operator_proposal_layer_for_finite_l1_obstruction_systems/release_identity.json`

- original: `atlas/archive/070_pea/150_operator_proposal_layer_for_finite_l1_obstruction_systems/release_identity.json`
- sha256: `871249177eadff131a4a72f29f81b3c21a0f85662f8eda16c3e55ceaba848cc0`
- words: 73

```json
{
  "title": "Proposal selection and continuation-stable diagnostics on finite graphs",
  "version": "2.0.5",
  "publication_date": "2026-10-23",
  "manuscript": "operator_proposals.md",
  "archive": "operator_proposals.zip",
  "creators": [
    {
      "name": "Carroll, Jeremy H."
    }
  ],
  "upload_type": "publication",
  "publication_type": "preprint",
  "component_licenses": {
    "text": "CC-BY-4.0",
    "software": "Apache-2.0"
  },
  "doi": "10.5281/zenodo.23604900",
  "concept_doi": "10.5281/zenodo.20213063",
  "status": "published_record_verified",
  "external_deposit_performed": false,
  "prior_record_verification": {
    "record_doi": "10.5281/zenodo.20213064",
    "concept_doi": "10.5281/zenodo.20213063",
    "source": "https://api.datacite.org/dois/10.5281/zenodo.20213064",
    "verified_on": "2026-10-16"
  },
  "source_baseline_commit": "a93efbd5f432bc91f88e27d85c1ad99436147b52",
  "local_artifact_state": "doi_metadata_refresh_not_uploaded",
  "current_record_verification": {
    "record": "docs/publication_record.json",
    "source": "https://zenodo.org/api/records/23604900",
    "datacite_source": "https://api.datacite.org/dois/10.5281/zenodo.23604900",
    "verified_on": "2026-10-23"
  }
}

```

## `atlas/archive/070_pea/150_operator_proposal_layer_for_finite_l1_obstruction_systems/render_binding.json`

- original: `atlas/archive/070_pea/150_operator_proposal_layer_for_finite_l1_obstruction_systems/render_binding.json`
- sha256: `4efa0547fbd819b07062914e90089ed765c8f4f019944941a0fffaef33047d5c`
- words: 39

```json
{
  "source": "operator_proposals.md",
  "tex": "operator_proposals.tex",
  "pdf": "operator_proposals.pdf",
  "sha256": {
    "operator_proposals.md": "f255ebb9d3c1e3b026d626e573e07912ebf7bb82e7dcd92cd78f5bc72314bab1",
    "operator_proposals.tex": "4fb27ab8724474dbfca0da7688a96f53ecc08fdacc5ccf06bcbb4d3a12130cd2",
    "operator_proposals.pdf": "f52766c27ec4f39a60a09e2224943b2b301119e2a5166f0dd402a73666e58ad9",
    "scripts/build_pdf.py": "aa00afe11bd6b92e5b396b0212eca00ab1925d8fea456051c41dd9d673bac484",
    "scripts/paper_code_wrap.lua": "49aa40211133c471072887d6b4d86b20456af19c69af1e9c41e336041fd8d051"
  },
  "pages": 4,
  "missing_glyphs": 0,
  "overfull_hbox_gt_10pt": 0,
  "pandoc": "pandoc 3.7.0.2",
  "xelatex": "MiKTeX-XeTeX 4.16 (MiKTeX 25.12)",
  "passes": 3,
  "formal_replay": "NOT_PERFORMED"
}

```

## `atlas/archive/070_pea/150_operator_proposal_layer_for_finite_l1_obstruction_systems/SHA256SUMS`

- original: `atlas/archive/070_pea/150_operator_proposal_layer_for_finite_l1_obstruction_systems/SHA256SUMS`
- sha256: `76d37929f07572605d9bb2b005b1e19cc38afc5a1c891c039959adc44d5c1450`
- words: 78

```text
48747480eddba024928d03be9bf83dc579e5515768647507a767e8187a85c9ab  .gitattributes
66bebae72db5784b9c427c9e01b0f5c2e5ce22bbee9e0ef75b26f32588af27d9  CITATION.cff
9e5f1b3c610b9c2da5c313bf81d577a7d1acec686bdb0384edefa6df0f90cd94  LICENSE
dd34e7cd31897051ac37dc4f90708b1f120c778c6261c057122a47c9c050f338  LICENSE-CODE
47ef0d63da60aa7ea941bfda63154fa68737c6140c34fab0b8c1817438579d8e  MANIFEST.sha256
c53590784cfa55e77694c6f99c7f0735eea16f1ad29589e582d906451191a557  README.md
c109aca88bc747b8578442a644adbdb6378a2bf8f42a95c14840535494898892  code/deposit_paths.py
a033347ef4c4a8c8c1c0d3a8f29c1e835a5a13881b9d0051bd0093dfbcd67b27  code/mod_operator_proposal_core.py
2955b67ebdd6a894482f8bf3b0c7583add42e31131ab3ca20794d6670074ad0e  code/tests/__init__.py
fc2844d7eea033f0ec345a8f54c59fde2c56b2fe0d0f157298d5ab7495e6a412  code/tests/test_operator_proposal.py
f1d5b1268a183b4d6e4c1441e5382bd5c9f98b9bdb6827c57573b03b5db3a392  code/tests/test_release_envelope.py
e70fc525d6e13f7194d18f2a48295c1232e40524384c979f232acd61c38c1c58  code/tests/test_self_loop_incidence.py
0f91f9a92ce8d18d38cdedda2cac67ebe3330c8ac93c8635381592eed432a284  docs/descriptions.md
ea3b60f98f9a6704b2631a67dc77b2dc778ae771cdcca3b1d1acf795ae06fbd7  docs/keywords.md
196e01167807505d689bb7cdf274b37b509e58abca7677b5c9b0717732143543  docs/publication_record.json
fdfa643461d79454f8e2a46c2535db8bc61a21e86ce87e571ab0b30ab8f38e1e  docs/quick_start.md
b48b5ff2990c7d9f7521106d8e087f3f418a80504d3274bf2ff22209eda5d6e1  docs/references.md
0ec993ae5678fdd07a5c3cdecec055a1cef79ae553a59d8666130b4be22bfde0  lean4/Census.lean
cc3cef35e1133abd161489354d3c4043111268abaa1bfbb4afac8c27719e620a  lean4/Proposal.lean
26ff6c05ea48cbae9a85e9879b0111380aca932e1a642ab92d3bf8db4688bda5  lean4/axiom_binding.json
4f785f5cff55caff44e1e73594fd3605bc6a3c3b577d842616da7d3a44e94d4e  lean4/axiom_report.txt
20ac583ce8770897d32ffa101872badf1861cda0046cf7238eb68268f053ddb4  lean4/lake-manifest.json
9bb23b83602b34f1e696612e2f41e28a55ab75cdf4969e94361760e25f1a3879  lean4/lakefile.lean
ca5f1f601d34c49079e38d7e7041eb0f2a9c227fbc1df0f404820069a052330c  lean4/lean-toolchain
f255ebb9d3c1e3b026d626e573e07912ebf7bb82e7dcd92cd78f5bc72314bab1  operator_proposals.md
f52766c27ec4f39a60a09e2224943b2b301119e2a5166f0dd402a73666e58ad9  operator_proposals.pdf
4fb27ab8724474dbfca0da7688a96f53ecc08fdacc5ccf06bcbb4d3a12130cd2  operator_proposals.tex
fbd2393b364a1afa756fd6621fcc9a83e66e694f12ed2b9abfebab792fa64e8c  operator_proposals_change_log.md
30758169d0e794dd3c9f655184f056d669cf7b52d092adc053831c9045292656  pyproject.toml
871249177eadff131a4a72f29f81b3c21a0f85662f8eda16c3e55ceaba848cc0  release_identity.json
4efa0547fbd819b07062914e90089ed765c8f4f019944941a0fffaef33047d5c  render_binding.json
aa00afe11bd6b92e5b396b0212eca00ab1925d8fea456051c41dd9d673bac484  scripts/build_pdf.py
49aa40211133c471072887d6b4d86b20456af19c69af1e9c41e336041fd8d051  scripts/paper_code_wrap.lua
25de4c9ab9ec80a19ee7d3ab346b5b1db086647c9788d6518b36925edf35aab5  scripts/regen_sha256sums.py
850f89d29c8b4aab8bb1267487b3eef777bb7444197563bcd34e79e8269bfa8e  tools/rebuild_release.py
d28818649897af1e24e5e12325941e40a7373b772224b2eb492e3ab91e5bba7f  tools/replay_lean_axiom_census.py
0b5e2ffb2e22c20192af97e018bd6a48e9528ebff951d47fc0cfd6c567f471ec  tools/validate_release.py
afc753f532e0a780c097944cbf5057680b78b4d2d199d1e51e4c05b0858644e5  verify_deposit.py
ef57df821ba2ed956e29698a1b0bab584433dc607a5d37ed7d7acb45c67b2227  zenodo_metadata.json

```

## `atlas/archive/070_pea/150_operator_proposal_layer_for_finite_l1_obstruction_systems/zenodo_metadata.json`

- original: `atlas/archive/070_pea/150_operator_proposal_layer_for_finite_l1_obstruction_systems/zenodo_metadata.json`
- sha256: `ef57df821ba2ed956e29698a1b0bab584433dc607a5d37ed7d7acb45c67b2227`
- words: 281

```json
{
  "title": "Proposal selection and continuation-stable diagnostics on finite graphs",
  "upload_type": "publication",
  "publication_type": "preprint",
  "creators": [
    {
      "name": "Carroll, Jeremy H."
    }
  ],
  "publication_date": "2026-10-23",
  "version": "2.0.5",
  "language": "eng",
  "access_right": "open",
  "license": "cc-by-4.0",
  "description": "We separate the generation of candidate edge fields from a decision rule based\non independently computed diagnostics. On a finite connected graph, distance\nto the image of the incidence map measures failure of exactness. A declared\nface map supplies a closure residual. A lexicographic comparison of diagnostics,\nsubject to a ratio condition, defines one proposal-selection policy. Equal\ndiagnostic traces have equal decisions by construction, but equal current\ndiagnostics need not remain equal after further proposals. For a declared\nfamily of transformations, we characterize the largest equivalence relation\ninside diagnostic equality that is preserved by every finite continuation.\nWe give explicit cycle examples distinguishing local exactness from global\nexactness, and one-step decisions from continuation-stable state compression.\nExecutable paths additionally require agreement of adjacent endpoint states.\nThe accompanying exact rational checks and Lean results are scoped to their\nstated finite and abstract objects.\n\nThe scalar graph solver uses exact rational witnesses. The vector-valued extension is mathematical, not a generic numerical implementation. Label erasure for one-step decisions does not imply stable state compression under arbitrary continuations.",
  "keywords": [
    "finite graphs",
    "primal-dual witness",
    "diagnostic equivalence",
    "continuation-stable quotient"
  ],
  "notes": "Manuscript and documentation: CC-BY-4.0. Software and tests: Apache-2.0. Published record DOI and concept DOI verified on 2026-10-23. This local DOI metadata refresh has not replaced the files deposited on Zenodo.",
  "related_identifiers": [
    {
      "identifier": "https://pi.math.cornell.edu/~hatcher/AT/ATpage.html",
      "relation": "cites",
      "resource_type": "publication-book",
      "scheme": "url"
    },
    {
      "identifier": "https://web.stanford.edu/~boyd/cvxbook/",
      "relation": "cites",
      "resource_type": "publication-book",
      "scheme": "url"
    },
    {
      "identifier": "10.5281/zenodo.20213064",
      "relation": "isNewVersionOf",
      "resource_type": "publication-preprint",
      "scheme": "doi"
    },
    {
      "identifier": "10.5281/zenodo.20213063",
      "relation": "isVersionOf",
      "resource_type": "publication-preprint",
      "scheme": "doi"
    }
  ],
  "doi": "10.5281/zenodo.23604900"
}

```

## `atlas/archive/070_pea/150_operator_proposal_layer_for_finite_l1_obstruction_systems/docs/descriptions.md`

- original: `atlas/archive/070_pea/150_operator_proposal_layer_for_finite_l1_obstruction_systems/docs/descriptions.md`
- sha256: `0f91f9a92ce8d18d38cdedda2cac67ebe3330c8ac93c8635381592eed432a284`
- words: 392

```markdown
# Proposal selection and continuation-stable diagnostics on finite graphs

Subtitle: A finite mathematical construction with explicit evidence boundaries

## Abstract

We separate the generation of candidate edge fields from a decision rule based
on independently computed diagnostics. On a finite connected graph, distance
to the image of the incidence map measures failure of exactness. A declared
face map supplies a closure residual. A lexicographic comparison of diagnostics,
subject to a ratio condition, defines one proposal-selection policy. Equal
diagnostic traces have equal decisions by construction, but equal current
diagnostics need not remain equal after further proposals. For a declared
family of transformations, we characterize the largest equivalence relation
inside diagnostic equality that is preserved by every finite continuation.
We give explicit cycle examples distinguishing local exactness from global
exactness, and one-step decisions from continuation-stable state compression.
Executable paths additionally require agreement of adjacent endpoint states.
The accompanying exact rational checks and Lean results are scoped to their
stated finite and abstract objects.

## Why This Matters

The paper distinguishes what its diagnostic inequalities measure from stronger
claims that do not follow. Explicit definitions and counterexamples make the
selection policy and its limits inspectable.

## Core Theorems

The numbered propositions and proofs in the manuscript state their domains and
hypotheses. The revision separates quotient residuals, input norms, discrete
formal lemmas and numerical evaluations rather than treating them as equivalent.

## Formal Verification and Computational Artifacts

The package includes source code, tests, a pinned standalone Lean project, an
explicit declaration census and source-bound rendered files. The quick start
gives commands for replay. Each formal result retains the scope described in the
manuscript; test outcomes do not supply a theorem beyond that scope.

## Scope Boundaries and Non-Claims

The scalar graph solver uses exact rational witnesses. The vector-valued extension is mathematical, not a generic numerical implementation. Label erasure for one-step decisions does not imply stable state compression under arbitrary continuations.

## Reproduction

See [quick_start.md](quick_start.md) for installation, tests, the Lean census,
rendering and independent archive checks. The manuscript and documentation use
CC-BY-4.0; software and tests use Apache-2.0.

## Related Identifiers and Citations

Verified scholarly sources are listed in [references.md](references.md).
The version DOI is [10.5281/zenodo.23604900](https://doi.org/10.5281/zenodo.23604900); its verified concept DOI is [10.5281/zenodo.20213063](https://doi.org/10.5281/zenodo.20213063). Zenodo and DataCite identify this as the published October 23, 2026 edition. The earlier record 10.5281/zenodo.20213064 belongs to the same concept DOI; the existing lineage is preserved.

```

## `atlas/archive/070_pea/150_operator_proposal_layer_for_finite_l1_obstruction_systems/docs/keywords.md`

- original: `atlas/archive/070_pea/150_operator_proposal_layer_for_finite_l1_obstruction_systems/docs/keywords.md`
- sha256: `ea3b60f98f9a6704b2631a67dc77b2dc778ae771cdcca3b1d1acf795ae06fbd7`
- words: 14

```markdown
# Keywords

- finite graphs
- primal-dual witness
- diagnostic equivalence
- continuation-stable quotient

```

## `atlas/archive/070_pea/150_operator_proposal_layer_for_finite_l1_obstruction_systems/docs/publication_record.json`

- original: `atlas/archive/070_pea/150_operator_proposal_layer_for_finite_l1_obstruction_systems/docs/publication_record.json`
- sha256: `196e01167807505d689bb7cdf274b37b509e58abca7677b5c9b0717732143543`
- words: 113

```json
{
  "schema": "operator-proposals.publication-record.v1",
  "verified_on": "2026-10-23",
  "record_id": "23604900",
  "record_doi": "10.5281/zenodo.23604900",
  "concept_doi": "10.5281/zenodo.20213063",
  "status": "published",
  "datacite_state": "findable",
  "record_url": "https://zenodo.org/records/23604900",
  "doi_url": "https://doi.org/10.5281/zenodo.23604900",
  "registry_title": "Proposal Selection and Continuation-Stable Diagnostics on Finite Graphs",
  "registry_version": "v2.0.5 Pre-Print",
  "publication_date": "2026-10-23",
  "sources": [
    {
      "url": "https://zenodo.org/api/records/23604900",
      "sha256": "ed2ca8b27eaf76355d0a97f11822584693c3563e5ce848166aaacc5de363b829"
    },
    {
      "url": "https://api.datacite.org/dois/10.5281/zenodo.23604900",
      "sha256": "5ad9c51b06b2ad430e9da8070945fe2b376c8ae3b1680ac4a47b9ff460ed2d5b"
    }
  ],
  "published_files": [
    {
      "name": "operator_proposals.pdf",
      "bytes": 108477,
      "md5": "md5:eb5c4fed973b7c59a83881df32e03fa5",
      "sha256": "bcf7d3f098c1a2796a056039de059f98398f40e0c26db6916e83ad69b928651d",
      "download_url": "https://zenodo.org/api/records/23604900/files/operator_proposals.pdf/content",
      "matched_local_before_refresh": true
    },
    {
      "name": "operator_proposals.zip",
      "bytes": 184599,
      "md5": "md5:70f2e8872001b1a10f444300e984cf21",
      "sha256": "d621423af5560be99320c0a02d311882c8209141b624f2dc976688dd135ea04b",
      "download_url": "https://zenodo.org/api/records/23604900/files/operator_proposals.zip/content",
      "matched_local_before_refresh": true
    }
  ],
  "local_refresh_uploaded": false,
  "scope": "Public record and downloaded file bytes verified. Refreshed local DOI metadata and renders have not been uploaded. Historical raw responses and published bytes are retained under _support, outside the deposit."
}

```

## `atlas/archive/070_pea/150_operator_proposal_layer_for_finite_l1_obstruction_systems/docs/quick_start.md`

- original: `atlas/archive/070_pea/150_operator_proposal_layer_for_finite_l1_obstruction_systems/docs/quick_start.md`
- sha256: `fdfa643461d79454f8e2a46c2535db8bc61a21e86ce87e571ab0b30ab8f38e1e`
- words: 171

```markdown
# Reproduction

This is version 2.0.5, dated 2026-10-23, associated with DOI [10.5281/zenodo.23604900](https://doi.org/10.5281/zenodo.23604900). This local metadata refresh has not replaced the deposited files. Keep `operator_proposals.zip` and its `.sha256` sidecar in the same download
directory, extract the ZIP there, and enter the extracted package folder.

Use Python 3.12 or later with the dependencies in `pyproject.toml`:

``​`text
python -m pip install ".[dev]"
python -m pytest code/tests -p no:cacheprovider --runxfail
python verify_deposit.py --lean --archive ../operator_proposals.zip
``​`

Lean is pinned in `lean4/lean-toolchain` and has no external package dependency.
Run `python tools/replay_lean_axiom_census.py --check` to replay the declaration
census. The checker compares the requested names, allowed axioms and source
hashes; it does not turn discrete lemmas into unproved real-valued statements.

Rendering requires Pandoc, XeLaTeX, Times New Roman, Consolas and Latin Modern
Math. Run `python scripts/build_pdf.py` from the package root. A source edit
invalidates its render binding and checksum manifests. After all validation,
`python tools/rebuild_release.py` refreshes the archive; use `--check` for
read-only envelope verification. Tests and builds write only excluded caches
and scratch outputs. Checksum agreement establishes byte identity.

```

## `atlas/archive/070_pea/150_operator_proposal_layer_for_finite_l1_obstruction_systems/docs/references.md`

- original: `atlas/archive/070_pea/150_operator_proposal_layer_for_finite_l1_obstruction_systems/docs/references.md`
- sha256: `b48b5ff2990c7d9f7521106d8e087f3f418a80504d3274bf2ff22209eda5d6e1`
- words: 33

```markdown
# References

1. A. Hatcher, *Algebraic Topology*, Cambridge University Press, 2002, Sections
   2.1 and 3.1. [Author-hosted book](https://pi.math.cornell.edu/~hatcher/AT/ATpage.html).
2. S. Boyd and L. Vandenberghe, *Convex Optimization*, Cambridge University Press,
   2004, Chapters 4–5. [Author-hosted book](https://web.stanford.edu/~boyd/cvxbook/).

```

## `atlas/archive/070_pea/150_operator_proposal_layer_for_finite_l1_obstruction_systems/lean4/axiom_binding.json`

- original: `atlas/archive/070_pea/150_operator_proposal_layer_for_finite_l1_obstruction_systems/lean4/axiom_binding.json`
- sha256: `26ff6c05ea48cbae9a85e9879b0111380aca932e1a642ab92d3bf8db4688bda5`
- words: 65

```json
{
  "declarations": [
    "OperatorProposal.sum3",
    "OperatorProposal.phiCycle",
    "OperatorProposal.gammaAllOnes",
    "OperatorProposal.triangle_coboundary_sums_zero",
    "OperatorProposal.gamma_independent_of_potential",
    "OperatorProposal.phi_zero_implies_gamma_zero",
    "OperatorProposal.exact_field_gamma_zero",
    "OperatorProposal.chart1_is_coboundary",
    "OperatorProposal.chart2_is_coboundary",
    "OperatorProposal.global_cycle_obstructed",
    "OperatorProposal.zero_cycle_exact",
    "OperatorProposal.global_step_not_descent",
    "OperatorProposal.cyclic_shift_preserves_cycle_sum",
    "OperatorProposal.Step",
    "OperatorProposal.stepOk",
    "OperatorProposal.bridgeOk",
    "OperatorProposal.pathOk",
    "OperatorProposal.erase",
    "OperatorProposal.stepOk_erase",
    "OperatorProposal.bridgeOk_erase",
    "OperatorProposal.all_stepOk_erase",
    "OperatorProposal.map_isEmpty",
    "OperatorProposal.pathOk_erase",
    "OperatorProposal.demoAuth",
    "OperatorProposal.demoErased",
    "OperatorProposal.both_paths_accept",
    "OperatorProposal.applyAll",
    "OperatorProposal.wordOf",
    "OperatorProposal.ContEq",
    "OperatorProposal.contEq_refl",
    "OperatorProposal.contEq_symm",
    "OperatorProposal.contEq_trans",
    "OperatorProposal.contEq_in_kernel",
    "OperatorProposal.contEq_stable",
    "OperatorProposal.contEq_maximal",
    "OperatorProposal.Tri",
    "OperatorProposal.phiTri",
    "OperatorProposal.translate",
    "OperatorProposal.transFam",
    "OperatorProposal.same_phi_split_by_translation",
    "OperatorProposal.translation_splits_kernel"
  ],
  "source_sha256": {
    "lean4/Census.lean": "0ec993ae5678fdd07a5c3cdecec055a1cef79ae553a59d8666130b4be22bfde0",
    "lean4/lakefile.lean": "9bb23b83602b34f1e696612e2f41e28a55ab75cdf4969e94361760e25f1a3879",
    "lean4/Proposal.lean": "cc3cef35e1133abd161489354d3c4043111268abaa1bfbb4afac8c27719e620a",
    "lean4/lean-toolchain": "ca5f1f601d34c49079e38d7e7041eb0f2a9c227fbc1df0f404820069a052330c",
    "lean4/lake-manifest.json": "20ac583ce8770897d32ffa101872badf1861cda0046cf7238eb68268f053ddb4",
    "tools/replay_lean_axiom_census.py": "d28818649897af1e24e5e12325941e40a7373b772224b2eb492e3ab91e5bba7f"
  },
  "axiom_report_sha256": "4f785f5cff55caff44e1e73594fd3605bc6a3c3b577d842616da7d3a44e94d4e",
  "toolchain": "leanprover/lean4:v4.35.0"
}

```

## `atlas/archive/070_pea/150_operator_proposal_layer_for_finite_l1_obstruction_systems/lean4/axiom_report.txt`

- original: `atlas/archive/070_pea/150_operator_proposal_layer_for_finite_l1_obstruction_systems/lean4/axiom_report.txt`
- sha256: `4f785f5cff55caff44e1e73594fd3605bc6a3c3b577d842616da7d3a44e94d4e`
- words: 207

```text
'OperatorProposal.sum3' depends on axioms: []
'OperatorProposal.phiCycle' depends on axioms: []
'OperatorProposal.gammaAllOnes' depends on axioms: []
'OperatorProposal.triangle_coboundary_sums_zero' depends on axioms: [Quot.sound, propext]
'OperatorProposal.gamma_independent_of_potential' depends on axioms: [Quot.sound, propext]
'OperatorProposal.phi_zero_implies_gamma_zero' depends on axioms: []
'OperatorProposal.exact_field_gamma_zero' depends on axioms: []
'OperatorProposal.chart1_is_coboundary' depends on axioms: []
'OperatorProposal.chart2_is_coboundary' depends on axioms: []
'OperatorProposal.global_cycle_obstructed' depends on axioms: []
'OperatorProposal.zero_cycle_exact' depends on axioms: []
'OperatorProposal.global_step_not_descent' depends on axioms: []
'OperatorProposal.cyclic_shift_preserves_cycle_sum' depends on axioms: []
'OperatorProposal.Step' depends on axioms: []
'OperatorProposal.stepOk' depends on axioms: []
'OperatorProposal.bridgeOk' depends on axioms: []
'OperatorProposal.pathOk' depends on axioms: []
'OperatorProposal.erase' depends on axioms: []
'OperatorProposal.stepOk_erase' depends on axioms: []
'OperatorProposal.bridgeOk_erase' depends on axioms: []
'OperatorProposal.all_stepOk_erase' depends on axioms: [propext]
'OperatorProposal.map_isEmpty' depends on axioms: []
'OperatorProposal.pathOk_erase' depends on axioms: [propext]
'OperatorProposal.demoAuth' depends on axioms: []
'OperatorProposal.demoErased' depends on axioms: []
'OperatorProposal.both_paths_accept' depends on axioms: []
'OperatorProposal.applyAll' depends on axioms: []
'OperatorProposal.wordOf' depends on axioms: []
'OperatorProposal.ContEq' depends on axioms: []
'OperatorProposal.contEq_refl' depends on axioms: []
'OperatorProposal.contEq_symm' depends on axioms: []
'OperatorProposal.contEq_trans' depends on axioms: []
'OperatorProposal.contEq_in_kernel' depends on axioms: []
'OperatorProposal.contEq_stable' depends on axioms: [propext]
'OperatorProposal.contEq_maximal' depends on axioms: []
'OperatorProposal.Tri' depends on axioms: []
'OperatorProposal.phiTri' depends on axioms: []
'OperatorProposal.translate' depends on axioms: []
'OperatorProposal.transFam' depends on axioms: []
'OperatorProposal.same_phi_split_by_translation' depends on axioms: []
'OperatorProposal.translation_splits_kernel' depends on axioms: [propext]

```

## `atlas/archive/070_pea/150_operator_proposal_layer_for_finite_l1_obstruction_systems/lean4/lake-manifest.json`

- original: `atlas/archive/070_pea/150_operator_proposal_layer_for_finite_l1_obstruction_systems/lean4/lake-manifest.json`
- sha256: `20ac583ce8770897d32ffa101872badf1861cda0046cf7238eb68268f053ddb4`
- words: 12

```json
{"version": "1.2.0",
 "packagesDir": ".lake/packages",
 "packages": [],
 "name": "operator_proposal",
 "lakeDir": ".lake",
 "fixedToolchain": false}

```

## `atlas/archive/070_pea/150_operator_proposal_layer_for_finite_l1_obstruction_systems/_support/publication_review.md`

- original: `atlas/archive/070_pea/150_operator_proposal_layer_for_finite_l1_obstruction_systems/_support/publication_review.md`
- sha256: `69d43f6d6e1a5c554c03b0fb1aabd1a1916f8a0f46efb21151c3d7492c6d301f`
- words: 479

```markdown
# Publication preparation review

Reviewed 2026-10-16 against source baseline `a93efbd5f432bc91f88e27d85c1ad99436147b52`.

The public candidate is **Proposal selection and continuation-stable diagnostics on finite graphs**, version 2.0.4.
Its PDF is `operator_proposals.pdf`; its standalone archive is
`operator_proposals.zip`. No Zenodo upload or newly assigned version DOI is claimed.

## Mathematical and editorial changes

Removed absent external theorem/source references and internal terminology. Proved cycle exactness and continuation-stable equivalence with explicit hypotheses. Corrected self-loop incidence validation and separated graph proofs, abstract Lean results and the scalar exact solver.

The public manuscript uses standard mathematical terminology and verified external
book references. Prior manuscripts, metadata and archives remain byte-for-byte
under `history/` and are excluded from the new ZIP. All deleted tracked publication
files were matched by SHA-256 against that historical copy.

## Executed validation

- Cold ZIP extraction: `python -I verify_deposit.py --lean --archive <original-archive>` passed.
- Each local `code/tests/test_*.py` was run separately with `--runxfail`, explicit writable `--basetemp`, and no cache plugin: **36 passed**, no skips.
- Pinned `leanprover/lean4:v4.33.1`: Lake build and a complete census of **41 explicit named declarations** replayed. Only the declared standard kernel axioms were allowed. Real-valued prose theorems are not represented as mechanized when the package only proves discrete cases.
- Isolated wheel installation with declared build dependencies and import from outside the repository passed.
- Markdown lint passed for all 28 active Markdown files across the four papers. Ruff correctness rules `E9,F63,F7,F82` passed for all 48 active Python files.
- PDF: **4 pages**, zero missing glyphs, zero overfull boxes above 10 pt. Every page was visually inspected. Source, TeX, PDF and renderer hashes agree.
- Complete ZIP bytes, Unix member attributes, membership, order, timestamps, both manifests and external sidecar agree with a deterministic reconstruction. Stale source, omitted census requests, extra files and resealed ZIP suffixes have rejecting regression tests.

Exact replay output, archive digest, render binding and the broader checklist
result are in [verification_results.json](verification_results.json).

## DOI lineage

DataCite verified the previous record `10.5281/zenodo.20213064`
and concept `10.5281/zenodo.20213063` on 2026-10-16. Metadata records both prior-version
and concept relationships. The new version DOI remains unassigned.

## Publication checklist limits

The repository's 52-item checklist on a clean extracted payload returned
**BLOCKED: 18 PASS, 3 FAIL, 25 NOT_VERIFIED, 6 NOT_APPLICABLE**.
The failures A03/D01/D03 require an internal mechanism inventory or retired claim
ledger and explicit test locators in public prose. The inventory rule requires
`AuthorityEffect: None`, which conflicts with the user's public-language boundary.
The public manuscript was not filled with that vocabulary to obtain a passing label.
The unverified entries include mathematical/referee assessment, runtime coverage,
render regeneration, visual review, execution evidence and author authorization;
this report records the executions actually performed without promoting imported
reports into independent verification. The package verifier is a separate bounded
integrity check and does pass.

The invoked [publication skill](../../../../../../.agents/skills/governance-research-paper-edit-publish/SKILL.md)
says publication “stops for the human author.” This is a prepared candidate for
author review, not a claim that all 52 obligations or external publication are complete.

```

## `atlas/archive/070_pea/150_operator_proposal_layer_for_finite_l1_obstruction_systems/_support/verification_results.json`

- original: `atlas/archive/070_pea/150_operator_proposal_layer_for_finite_l1_obstruction_systems/_support/verification_results.json`
- sha256: `3cc4b69d5507ad2683905b4e8018bbf602711d94ee5584811f26b8ae62aea665`
- words: 2252

```json
{
  "review_date": "2026-10-16",
  "source_baseline_commit": "a93efbd5f432bc91f88e27d85c1ad99436147b52",
  "publication_status": "PREPARED_REVISION_NOT_UPLOADED",
  "external_deposit_performed": false,
  "cold_archive_replay": {
    "paper": "026_operator_proposal_layer_for_finite_l1_obstruction_systems",
    "verification_exit": 0,
    "tests_exit": 0,
    "verification_output": "OK: complete archive, sidecar and member bytes verified.\nOK: Manifest and two-way sweep checks passed.\nOK: Lean proofs and axiom census verified.\n\nVerification PASSED.\n",
    "test_output": ".............................                                            [100%]\n29 passed in 0.12s\n\n.....                                                                    [100%]\n5 passed in 1.47s\n\n..                                                                       [100%]\n2 passed in 0.03s\n",
    "archive_sha256": "18f7a1a4569b64255a420ead8f9c3e8bcd2c1c7afa67d53397d1422674686d19"
  },
  "isolated_distribution_install": {
    "paper": "026_operator_proposal_layer_for_finite_l1_obstruction_systems",
    "install_exit": 0,
    "install_output": "Using CPython 3.13.11 interpreter at: C:\\Users\\a343o\\source\\repos\\the_symbol_game\\.venv\\Scripts\\python.exe\nResolved 1 package in 3ms\n   Building paper-026-operator-proposals @ file:///C:/Users/a343o/.codex/worktrees/222a/the_symbol_game/omega_engine_atlas/coda_atlas/F004_papers/001_finite_obstruction_calculus/026_operator_proposal_layer_for_finite_l1_obstruction_systems\n      Built paper-026-operator-proposals @ file:///C:/Users/a343o/.codex/worktrees/222a/the_symbol_game/omega_engine_atlas/coda_atlas/F004_papers/001_finite_obstruction_calculus/026_operator_proposal_layer_for_finite_l1_obstruction_systems\nPrepared 1 package in 2.53s\nInstalled 1 package in 5ms\n + paper-026-operator-proposals==2.0.4 (from file:///C:/Users/a343o/.codex/worktrees/222a/the_symbol_game/omega_engine_atlas/coda_atlas/F004_papers/001_finite_obstruction_calculus/026_operator_proposal_layer_for_finite_l1_obstruction_systems)\n",
    "import_exit": 0,
    "import_output": "C:\\Users\\a343o\\.codex\\visualizations\\2026\\10\\16\\01a145cd-4246-7653-965f-396e1a731f67\\installed-026\\mod_operator_proposal_core.py\n"
  },
  "python_version": "3.13.11",
  "python_tests_passed": 36,
  "lean_toolchain": "leanprover/lean4:v4.33.1",
  "lean_declarations_audited": 41,
  "render": {
    "source": "operator_proposals.md",
    "tex": "operator_proposals.tex",
    "pdf": "operator_proposals.pdf",
    "sha256": {
      "operator_proposals.md": "6acd1be5e0d06fc7cdade4f0fbde1a82f5d33ca0cdc62e181ea224e57d176f29",
      "operator_proposals.tex": "5d8490752e37b6efb9e4dc338c73539330bcd0d0f939ab97f33e833451327d6b",
      "operator_proposals.pdf": "ff4a47c5bddaeb3e694aacdcb2779e7b966af08e5bdd6052bfed04783a640978",
      "scripts/build_pdf.py": "aa00afe11bd6b92e5b396b0212eca00ab1925d8fea456051c41dd9d673bac484",
      "scripts/paper_code_wrap.lua": "49aa40211133c471072887d6b4d86b20456af19c69af1e9c41e336041fd8d051"
    },
    "pages": 4,
    "missing_glyphs": 0,
    "overfull_hbox_gt_10pt": 0,
    "pandoc": "pandoc 3.7.0.2",
    "xelatex": "MiKTeX-XeTeX 4.16 (MiKTeX 25.12)",
    "passes": 3,
    "formal_replay": "NOT_PERFORMED"
  },
  "visual_review": {
    "all_pages_inspected": true,
    "pages": 4,
    "finding": "No clipped mathematics, missing text or stranded references observed."
  },
  "lint": {
    "markdown_files_across_four_packages": 28,
    "markdown_exit": 0,
    "python_files_across_four_packages": 48,
    "ruff_rule_selection": "E9,F63,F7,F82",
    "ruff_exit": 0
  },
  "broader_republication_checklist": {
    "catalog_version": "omega.paper-republication-checklist.v1",
    "catalog_origin": "new enumeration derived from canonical A-I obligations",
    "snapshot_sha256": "8ca7e8b9654ad0906f4e6228779b161b1557f1f8dee358cdba5fb64ae19e77cf",
    "files": [
      {
        "path": "LICENSE",
        "bytes": 18656,
        "sha256": "9e5f1b3c610b9c2da5c313bf81d577a7d1acec686bdb0384edefa6df0f90cd94"
      },
      {
        "path": "LICENSE-CODE",
        "bytes": 11347,
        "sha256": "dd34e7cd31897051ac37dc4f90708b1f120c778c6261c057122a47c9c050f338"
      },
      {
        "path": "MANIFEST.sha256",
        "bytes": 3121,
        "sha256": "8877ecc769050da69b494242923c5174417b973f2d38caa71d8194557ba45f1b"
      },
      {
        "path": "README.md",
        "bytes": 1922,
        "sha256": "637bca78ddf2cc3afb4559d48fe6b71f915d8a0014c972bc91ccadf8a6895fd1"
      },
      {
        "path": "SHA256SUMS",
        "bytes": 3203,
        "sha256": "d068ec9dd0c6fe11a978d69166af66f4b3d0439a6f7d9938f2c021b46950c2a4"
      },
      {
        "path": "code/deposit_paths.py",
        "bytes": 4124,
        "sha256": "c109aca88bc747b8578442a644adbdb6378a2bf8f42a95c14840535494898892"
      },
      {
        "path": "code/mod_operator_proposal_core.py",
        "bytes": 38848,
        "sha256": "a033347ef4c4a8c8c1c0d3a8f29c1e835a5a13881b9d0051bd0093dfbcd67b27"
      },
      {
        "path": "code/tests/__init__.py",
        "bytes": 31,
        "sha256": "2955b67ebdd6a894482f8bf3b0c7583add42e31131ab3ca20794d6670074ad0e"
      },
      {
        "path": "code/tests/test_operator_proposal.py",
        "bytes": 35574,
        "sha256": "fc2844d7eea033f0ec345a8f54c59fde2c56b2fe0d0f157298d5ab7495e6a412"
      },
      {
        "path": "code/tests/test_release_envelope.py",
        "bytes": 3510,
        "sha256": "f5269d15270e9ddd44d9bd774d144e8dee62988b0e9308327c2e93facc410c05"
      },
      {
        "path": "code/tests/test_self_loop_incidence.py",
        "bytes": 748,
        "sha256": "e70fc525d6e13f7194d18f2a48295c1232e40524384c979f232acd61c38c1c58"
      },
      {
        "path": "docs/descriptions.md",
        "bytes": 2923,
        "sha256": "d787d252598520a6b991aee740d9d6b95143d82d977fd12dd5927b11d76d704e"
      },
      {
        "path": "docs/keywords.md",
        "bytes": 106,
        "sha256": "ea3b60f98f9a6704b2631a67dc77b2dc778ae771cdcca3b1d1acf795ae06fbd7"
      },
      {
        "path": "docs/quick_start.md",
        "bytes": 1285,
        "sha256": "514f8602f52221eaf3258496067886792ba00df36396b0791a9d92120cecf97d"
      },
      {
        "path": "docs/references.md",
        "bytes": 356,
        "sha256": "b48b5ff2990c7d9f7521106d8e087f3f418a80504d3274bf2ff22209eda5d6e1"
      },
      {
        "path": "lean4/Census.lean",
        "bytes": 1901,
        "sha256": "0ec993ae5678fdd07a5c3cdecec055a1cef79ae553a59d8666130b4be22bfde0"
      },
      {
        "path": "lean4/Proposal.lean",
        "bytes": 6024,
        "sha256": "cc3cef35e1133abd161489354d3c4043111268abaa1bfbb4afac8c27719e620a"
      },
      {
        "path": "lean4/axiom_binding.json",
        "bytes": 2373,
        "sha256": "f9301e82cb405160dccba3129a32b8c6c8a2c688bd9127f96bc38f4df83a146a"
      },
      {
        "path": "lean4/axiom_report.txt",
        "bytes": 2360,
        "sha256": "4f785f5cff55caff44e1e73594fd3605bc6a3c3b577d842616da7d3a44e94d4e"
      },
      {
        "path": "lean4/lake-manifest.json",
        "bytes": 149,
        "sha256": "20ac583ce8770897d32ffa101872badf1861cda0046cf7238eb68268f053ddb4"
      },
      {
        "path": "lean4/lakefile.lean",
        "bytes": 190,
        "sha256": "9bb23b83602b34f1e696612e2f41e28a55ab75cdf4969e94361760e25f1a3879"
      },
      {
        "path": "lean4/lean-toolchain",
        "bytes": 25,
        "sha256": "3aac669c7a910ec2389f4e4f921b605adf6ebf2d1e0c9b9cd0be4d33f3f5db71"
      },
      {
        "path": "operator_proposals.md",
        "bytes": 12552,
        "sha256": "6acd1be5e0d06fc7cdade4f0fbde1a82f5d33ca0cdc62e181ea224e57d176f29"
      },
      {
        "path": "operator_proposals.pdf",
        "bytes": 108478,
        "sha256": "ff4a47c5bddaeb3e694aacdcb2779e7b966af08e5bdd6052bfed04783a640978"
      },
      {
        "path": "operator_proposals.tex",
        "bytes": 15471,
        "sha256": "5d8490752e37b6efb9e4dc338c73539330bcd0d0f939ab97f33e833451327d6b"
      },
      {
        "path": "operator_proposals_change_log.md",
        "bytes": 574,
        "sha256": "a4ddb6d4ae853d3149358cf38a4f5566620777e985dc2d8dbc5cdb07b6bb63cf"
      },
      {
        "path": "pyproject.toml",
        "bytes": 605,
        "sha256": "0e7ef8948e1260f4080d153a12ae7f575a2bea0936be74459e59f5dab6746c02"
      },
      {
        "path": "release_identity.json",
        "bytes": 881,
        "sha256": "f127758af41ff6ca5fec7f30f38ba9aa246786fa16c87c46ea12cb6674560991"
      },
      {
        "path": "render_binding.json",
        "bytes": 817,
        "sha256": "69e68e400f1c6d1edeb7662c83040ce1645ae262f9d973726052012a01173c35"
      },
      {
        "path": "scripts/build_pdf.py",
        "bytes": 3425,
        "sha256": "aa00afe11bd6b92e5b396b0212eca00ab1925d8fea456051c41dd9d673bac484"
      },
      {
        "path": "scripts/paper_code_wrap.lua",
        "bytes": 244,
        "sha256": "49aa40211133c471072887d6b4d86b20456af19c69af1e9c41e336041fd8d051"
      },
      {
        "path": "scripts/regen_sha256sums.py",
        "bytes": 3173,
        "sha256": "25de4c9ab9ec80a19ee7d3ab346b5b1db086647c9788d6518b36925edf35aab5"
      },
      {
        "path": "tools/rebuild_release.py",
        "bytes": 14772,
        "sha256": "850f89d29c8b4aab8bb1267487b3eef777bb7444197563bcd34e79e8269bfa8e"
      },
      {
        "path": "tools/replay_lean_axiom_census.py",
        "bytes": 4534,
        "sha256": "d28818649897af1e24e5e12325941e40a7373b772224b2eb492e3ab91e5bba7f"
      },
      {
        "path": "tools/validate_release.py",
        "bytes": 3796,
        "sha256": "a8d0c1f9be1a04f95e4efdb373ad3daa17d34c1547de1a942d5dc4edb6a01425"
      },
      {
        "path": "verify_deposit.py",
        "bytes": 8114,
        "sha256": "afc753f532e0a780c097944cbf5057680b78b4d2d199d1e51e4c05b0858644e5"
      },
      {
        "path": "zenodo_metadata.json",
        "bytes": 2655,
        "sha256": "737e1cdeb93763d6c16e4901c47a14627a6c0b7e0fbe308bbe7983966b362bb5"
      }
    ],
    "checks": [
      {
        "id": "A01",
        "channel": "A",
        "method": "static",
        "requirement": "Regular files and safe relative paths",
        "source": ".agents/skills/omega-paper-review-swarm/references/canonical_zenodo_republication_gate_prompt.md#required-evidence-channels",
        "status": "PASS",
        "detail": "Snapshot contains only regular files with canonical relative names; cache directories were pruned before descent."
      },
      {
        "id": "A02",
        "channel": "A",
        "method": "static",
        "requirement": "Paths fit the declared Windows depth limit",
        "source": ".agents/skills/omega-paper-review-swarm/references/canonical_zenodo_republication_gate_prompt.md#required-evidence-channels",
        "status": "PASS",
        "detail": "All audited absolute paths must fit 250 characters."
      },
      {
        "id": "A03",
        "channel": "A",
        "method": "static",
        "requirement": "Canonical manuscript and release companions exist",
        "source": ".agents/skills/omega-paper-review-swarm/references/canonical_zenodo_republication_gate_prompt.md#required-evidence-channels",
        "status": "FAIL",
        "detail": "Missing/empty required files: []; scoped inventory: False; legacy claim ledgers: 0; change log required."
      },
      {
        "id": "A04",
        "channel": "A",
        "method": "static",
        "requirement": "Two-way manifest file sets agree",
        "source": ".agents/skills/omega-paper-review-swarm/references/canonical_zenodo_republication_gate_prompt.md#required-evidence-channels",
        "status": "PASS",
        "detail": "Compared both complete file sets with the actual snapshot."
      },
      {
        "id": "A05",
        "channel": "A",
        "method": "static",
        "requirement": "Every manifest digest matches current bytes",
        "source": ".agents/skills/omega-paper-review-swarm/references/canonical_zenodo_republication_gate_prompt.md#required-evidence-channels",
        "status": "PASS",
        "detail": "Checksum mismatches or missing files: []"
      },
      {
        "id": "A06",
        "channel": "A",
        "method": "static",
        "requirement": "Checksum manifests exclude themselves and outer archives",
        "source": ".agents/skills/omega-paper-review-swarm/references/canonical_zenodo_republication_gate_prompt.md#required-evidence-channels",
        "status": "PASS",
        "detail": "No self-reference or release ZIP is checksum payload."
      },
      {
        "id": "A07",
        "channel": "A",
        "method": "static",
        "requirement": "ZIP members are unique regular files matching the payload",
        "source": ".agents/skills/omega-paper-review-swarm/references/canonical_zenodo_republication_gate_prompt.md#required-evidence-channels",
        "status": "NOT_APPLICABLE",
        "detail": "No outer ZIP is present; an extracted package can still verify its payload."
      },
      {
        "id": "A08",
        "channel": "A",
        "method": "static",
        "requirement": "Declared release version and date agree across available metadata",
        "source": ".agents/skills/omega-paper-review-swarm/references/canonical_zenodo_republication_gate_prompt.md#required-evidence-channels",
        "status": "PASS",
        "detail": "Compared metadata version/date with manuscript, README and available citation/project versions."
      },
      {
        "id": "B01",
        "channel": "B",
        "method": "review",
        "requirement": "Definitions, domains and hypotheses are mathematically adequate",
        "source": ".agents/skills/omega-paper-review-swarm/references/canonical_zenodo_republication_gate_prompt.md#required-evidence-channels",
        "status": "NOT_VERIFIED",
        "detail": "Requires independent review evidence; file presence or a claimed PASS is insufficient."
      },
      {
        "id": "B02",
        "channel": "B",
        "method": "review",
        "requirement": "Proof steps establish the stated conclusions",
        "source": ".agents/skills/omega-paper-review-swarm/references/canonical_zenodo_republication_gate_prompt.md#required-evidence-channels",
        "status": "NOT_VERIFIED",
        "detail": "Requires independent review evidence; file presence or a claimed PASS is insufficient."
      },
      {
        "id": "B03",
        "channel": "B",
        "method": "review",
        "requirement": "Degenerate and adversarial mathematical cases were examined",
        "source": ".agents/skills/omega-paper-review-swarm/references/canonical_zenodo_republication_gate_prompt.md#required-evidence-channels",
        "status": "NOT_VERIFIED",
        "detail": "Requires independent review evidence; file presence or a claimed PASS is insufficient."
      },
      {
        "id": "B04",
        "channel": "B",
        "method": "review",
        "requirement": "Evidence ceilings match all substantive claims",
        "source": ".agents/skills/omega-paper-review-swarm/references/canonical_zenodo_republication_gate_prompt.md#required-evidence-channels",
        "status": "NOT_VERIFIED",
        "detail": "Requires independent review evidence; file presence or a claimed PASS is insufficient."
      },
      {
        "id": "B05",
        "channel": "B",
        "method": "review",
        "requirement": "Citations resolve to the claimed external works and support their use",
        "source": ".agents/skills/omega-paper-review-swarm/references/canonical_zenodo_republication_gate_prompt.md#required-evidence-channels",
        "status": "NOT_VERIFIED",
        "detail": "Requires independent review evidence; file presence or a claimed PASS is insufficient."
      },
      {
        "id": "B06",
        "channel": "B",
        "method": "review",
        "requirement": "Limitations and open obligations remain explicit",
        "source": ".agents/skills/omega-paper-review-swarm/references/canonical_zenodo_republication_gate_prompt.md#required-evidence-channels",
        "status": "NOT_VERIFIED",
        "detail": "Requires independent review evidence; file presence or a claimed PASS is insufficient."
      },
      {
        "id": "C01",
        "channel": "C",
        "method": "static",
        "requirement": "Deposited PDF parses and contains pages",
        "source": ".agents/skills/omega-paper-review-swarm/references/canonical_zenodo_republication_gate_prompt.md#required-evidence-channels",
        "status": "NOT_VERIFIED",
        "detail": "PyMuPDF is unavailable; PDF parsing/text comparison was not run."
      },
      {
        "id": "C02",
        "channel": "C",
        "method": "static",
        "requirement": "PDF text includes the declared title, version and date",
        "source": ".agents/skills/omega-paper-review-swarm/references/canonical_zenodo_republication_gate_prompt.md#required-evidence-channels",
        "status": "NOT_VERIFIED",
        "detail": "PyMuPDF is unavailable; PDF parsing/text comparison was not run."
      },
      {
        "id": "C03",
        "channel": "C",
        "method": "static",
        "requirement": "TeX source exists and avoids a generated maketitle block",
        "source": ".agents/skills/omega-paper-review-swarm/references/canonical_zenodo_republication_gate_prompt.md#required-evidence-channels",
        "status": "PASS",
        "detail": "TeX presence, title-command, missing-glyph log, and Markdown MD004/MD034 checks passed."
      },
      {
        "id": "C04",
        "channel": "C",
        "method": "execution",
        "requirement": "Current source regenerates the deposited publication content",
        "source": ".agents/skills/omega-paper-review-swarm/references/canonical_zenodo_republication_gate_prompt.md#required-evidence-channels",
        "status": "NOT_VERIFIED",
        "detail": "Requires independent execution evidence; file presence or a claimed PASS is insufficient."
      },
      {
        "id": "C05",
        "channel": "C",
        "method": "review",
        "requirement": "Every PDF page was visually inspected",
        "source": ".agents/skills/omega-paper-review-swarm/references/canonical_zenodo_republication_gate_prompt.md#required-evidence-channels",
        "status": "NOT_VERIFIED",
        "detail": "Requires independent review evidence; file presence or a claimed PASS is insufficient."
      },
      {
        "id": "D01",
        "channel": "D",
        "method": "static",
        "requirement": "Claim ledger has nonempty unique identifiers",
        "source": ".agents/skills/omega-paper-review-swarm/references/canonical_zenodo_republication_gate_prompt.md#required-evidence-channels",
        "status": "FAIL",
        "detail": "0 ledger identifiers; checked nonempty uniqueness."
      },
      {
        "id": "D02",
        "channel": "D",
        "method": "review",
        "requirement": "Material claims and evidence map in both directions",
        "source": ".agents/skills/omega-paper-review-swarm/references/canonical_zenodo_republication_gate_prompt.md#required-evidence-channels",
        "status": "NOT_VERIFIED",
        "detail": "Requires independent review evidence; file presence or a claimed PASS is insufficient."
      },
      {
        "id": "D03",
        "channel": "D",
        "method": "static",
        "requirement": "Explicit pytest references resolve to local functions",
        "source": ".agents/skills/omega-paper-review-swarm/references/canonical_zenodo_republication_gate_prompt.md#required-evidence-channels",
        "status": "FAIL",
        "detail": "Unresolved pytest references: []; inspected 0 references."
      },
      {
        "id": "D04",
        "channel": "D",
        "method": "review",
        "requirement": "Formal statements match prose and ledger scope",
        "source": ".agents/skills/omega-paper-review-swarm/references/canonical_zenodo_republication_gate_prompt.md#required-evidence-channels",
        "status": "NOT_VERIFIED",
        "detail": "Requires independent review evidence; file presence or a claimed PASS is insufficient."
      },
      {
        "id": "D05",
        "channel": "D",
        "method": "execution",
        "requirement": "Advertised numerical metrics match actual collection and results",
        "source": ".agents/skills/omega-paper-review-swarm/references/canonical_zenodo_republication_gate_prompt.md#required-evidence-channels",
        "status": "NOT_VERIFIED",
        "detail": "Requires independent execution evidence; file presence or a claimed PASS is insufficient."
      },
      {
        "id": "E01",
        "channel": "E",
        "method": "static",
        "requirement": "Python tests use the package code/tests location",
        "source": ".agents/skills/omega-paper-review-swarm/references/canonical_zenodo_republication_gate_prompt.md#required-evidence-channels",
        "status": "PASS",
        "detail": "3 named test files under code/tests; no execution inferred."
      },
      {
        "id": "E02",
        "channel": "E",
        "method": "execution",
        "requirement": "Named tests pass within bounded subprocess runs",
        "source": ".agents/skills/omega-paper-review-swarm/references/canonical_zenodo_republication_gate_prompt.md#required-evidence-channels",
        "status": "NOT_VERIFIED",
        "detail": "Requires independent execution evidence; file presence or a claimed PASS is insufficient."
      },
      {
        "id": "E03",
        "channel": "E",
        "method": "execution",
        "requirement": "Runtime line and branch coverage meet the declared threshold",
        "source": ".agents/skills/omega-paper-review-swarm/references/canonical_zenodo_republication_gate_prompt.md#required-evidence-channels",
        "status": "NOT_VERIFIED",
        "detail": "Requires independent execution evidence; file presence or a claimed PASS is insufficient."
      },
      {
        "id": "E04",
        "channel": "E",
        "method": "execution",
        "requirement": "Exact arithmetic and malformed inputs pass adversarial checks",
        "source": ".agents/skills/omega-paper-review-swarm/references/canonical_zenodo_republication_gate_prompt.md#required-evidence-channels",
        "status": "NOT_VERIFIED",
        "detail": "Requires independent execution evidence; file presence or a claimed PASS is insufficient."
      },
      {
        "id": "E05",
        "channel": "E",
        "method": "execution",
        "requirement": "Certificate and verifier tamper attacks fail for intended reasons",
        "source": ".agents/skills/omega-paper-review-swarm/references/canonical_zenodo_republication_gate_prompt.md#required-evidence-channels",
        "status": "NOT_VERIFIED",
        "detail": "Requires independent execution evidence; file presence or a claimed PASS is insufficient."
      },
      {
        "id": "E06",
        "channel": "E",
        "method": "execution",
        "requirement": "Declared lint and type gates pass",
        "source": ".agents/skills/omega-paper-review-swarm/references/canonical_zenodo_republication_gate_prompt.md#required-evidence-channels",
        "status": "NOT_VERIFIED",
        "detail": "Requires independent execution evidence; file presence or a claimed PASS is insufficient."
      },
      {
        "id": "E07",
        "channel": "E",
        "method": "static",
        "requirement": "Pytest sources do not directly import notebook execution clients",
        "source": ".agents/skills/omega-paper-review-swarm/references/canonical_zenodo_republication_gate_prompt.md#required-evidence-channels",
        "status": "PASS",
        "detail": "Direct notebook-client imports in test sources: []; dynamic imports require review."
      },
      {
        "id": "E08",
        "channel": "E",
        "method": "execution",
        "requirement": "Documented installation and imports work in isolation",
        "source": ".agents/skills/omega-paper-review-swarm/references/canonical_zenodo_republication_gate_prompt.md#required-evidence-channels",
        "status": "NOT_VERIFIED",
        "detail": "Requires independent execution evidence; file presence or a claimed PASS is insufficient."
      },
      {
        "id": "F01",
        "channel": "F",
        "method": "static",
        "requirement": "Notebook JSON has supported cell structure",
        "source": ".agents/skills/omega-paper-review-swarm/references/canonical_zenodo_republication_gate_prompt.md#required-evidence-channels",
        "status": "NOT_APPLICABLE",
        "detail": "No corresponding artifacts or explicit claims were found; this is a scoped applicability decision."
      },
      {
        "id": "F02",
        "channel": "F",
        "method": "static",
        "requirement": "Stored code cells have execution counts and no error outputs",
        "source": ".agents/skills/omega-paper-review-swarm/references/canonical_zenodo_republication_gate_prompt.md#required-evidence-channels",
        "status": "NOT_APPLICABLE",
        "detail": "No corresponding artifacts or explicit claims were found; this is a scoped applicability decision."
      },
      {
        "id": "F03",
        "channel": "F",
        "method": "execution",
        "requirement": "Fresh replay matches deposited notebook outputs",
        "source": ".agents/skills/omega-paper-review-swarm/references/canonical_zenodo_republication_gate_prompt.md#required-evidence-channels",
        "status": "NOT_APPLICABLE",
        "detail": "No corresponding artifacts or explicit claims were found; this is a scoped applicability decision."
      },
      {
        "id": "F04",
        "channel": "F",
        "method": "static",
        "requirement": "Notebook code has no machine-specific absolute user paths",
        "source": ".agents/skills/omega-paper-review-swarm/references/canonical_zenodo_republication_gate_prompt.md#required-evidence-channels",
        "status": "NOT_APPLICABLE",
        "detail": "No corresponding artifacts or explicit claims were found; this is a scoped applicability decision."
      },
      {
        "id": "F05",
        "channel": "F",
        "method": "execution",
        "requirement": "Notebooks execute independently with the declared interpreter",
        "source": ".agents/skills/omega-paper-review-swarm/references/canonical_zenodo_republication_gate_prompt.md#required-evidence-channels",
        "status": "NOT_APPLICABLE",
        "detail": "No corresponding artifacts or explicit claims were found; this is a scoped applicability decision."
      },
      {
        "id": "G01",
        "channel": "G",
        "method": "static",
        "requirement": "Claimed Lean project has one local top-level Lake configuration",
        "source": ".agents/skills/omega-paper-review-swarm/references/canonical_zenodo_republication_gate_prompt.md#required-evidence-channels",
        "status": "PASS",
        "detail": "Local Lake configurations: ['lean4/lakefile.lean']"
      },
      {
        "id": "G02",
        "channel": "G",
        "method": "static",
        "requirement": "Lean toolchain is pinned to a version or commit",
        "source": ".agents/skills/omega-paper-review-swarm/references/canonical_zenodo_republication_gate_prompt.md#required-evidence-channels",
        "status": "PASS",
        "detail": "Pinned toolchain: 'leanprover/lean4:v4.33.1'"
      },
      {
        "id": "G03",
        "channel": "G",
        "method": "static",
        "requirement": "Lean source scan finds no unresolved proof escape hatches",
        "source": ".agents/skills/omega-paper-review-swarm/references/canonical_zenodo_republication_gate_prompt.md#required-evidence-channels",
        "status": "PASS",
        "detail": "Potential proof escape hatches: []; lexical scan is not a kernel check."
      },
      {
        "id": "G04",
        "channel": "G",
        "method": "execution",
        "requirement": "The pinned Lean project actually builds",
        "source": ".agents/skills/omega-paper-review-swarm/references/canonical_zenodo_republication_gate_prompt.md#required-evidence-channels",
        "status": "NOT_VERIFIED",
        "detail": "Requires independent execution evidence; file presence or a claimed PASS is insufficient."
      },
      {
        "id": "G05",
        "channel": "G",
        "method": "static",
        "requirement": "A nonempty axiom report excludes platform target triples",
        "source": ".agents/skills/omega-paper-review-swarm/references/canonical_zenodo_republication_gate_prompt.md#required-evidence-channels",
        "status": "PASS",
        "detail": "Checked report presence and absence of target triples; actual build/census provenance remains a separate obligation."
      },
      {
        "id": "G06",
        "channel": "G",
        "method": "review",
        "requirement": "Actual theorem census and imported axioms match supported claims",
        "source": ".agents/skills/omega-paper-review-swarm/references/canonical_zenodo_republication_gate_prompt.md#required-evidence-channels",
        "status": "NOT_VERIFIED",
        "detail": "Requires independent review evidence; file presence or a claimed PASS is insufficient."
      },
      {
        "id": "H01",
        "channel": "H",
        "method": "static",
        "requirement": "README supplies local verification instructions",
        "source": ".agents/skills/omega-paper-review-swarm/references/canonical_zenodo_republication_gate_prompt.md#required-evidence-channels",
        "status": "PASS",
        "detail": "README contains a local verification command; execution and completeness require replay."
      },
      {
        "id": "H02",
        "channel": "H",
        "method": "review",
        "requirement": "Command evidence is current and bound to exact reviewed inputs",
        "source": ".agents/skills/omega-paper-review-swarm/references/canonical_zenodo_republication_gate_prompt.md#required-evidence-channels",
        "status": "NOT_VERIFIED",
        "detail": "Requires independent review evidence; file presence or a claimed PASS is insufficient."
      },
      {
        "id": "H03",
        "channel": "H",
        "method": "execution",
        "requirement": "Clean archive extraction reproduces the claimed workflow",
        "source": ".agents/skills/omega-paper-review-swarm/references/canonical_zenodo_republication_gate_prompt.md#required-evidence-channels",
        "status": "NOT_VERIFIED",
        "detail": "Requires independent execution evidence; file presence or a claimed PASS is insufficient."
      },
      {
        "id": "H04",
        "channel": "H",
        "method": "static",
        "requirement": "Release bytes remain unchanged throughout this audit",
        "source": ".agents/skills/omega-paper-review-swarm/references/canonical_zenodo_republication_gate_prompt.md#required-evidence-channels",
        "status": "PASS",
        "detail": "Recomputed complete snapshot after inspection; compared path/size/digest identity."
      },
      {
        "id": "H05",
        "channel": "H",
        "method": "static",
        "requirement": "Payload excludes empty placeholders and internal review dossiers",
        "source": ".agents/skills/omega-paper-review-swarm/references/canonical_zenodo_republication_gate_prompt.md#required-evidence-channels",
        "status": "PASS",
        "detail": "Internal dossier/placeholder/forbidden envelope paths: []"
      },
      {
        "id": "I01",
        "channel": "I",
        "method": "static",
        "requirement": "Publication metadata has the required identity fields",
        "source": ".agents/skills/omega-paper-review-swarm/references/canonical_zenodo_republication_gate_prompt.md#required-evidence-channels",
        "status": "PASS",
        "detail": "Required identity fields and named creators exist; external record identity is not inferred."
      },
      {
        "id": "I02",
        "channel": "I",
        "method": "static",
        "requirement": "License artifacts exist for the declared distribution",
        "source": ".agents/skills/omega-paper-review-swarm/references/canonical_zenodo_republication_gate_prompt.md#required-evidence-channels",
        "status": "PASS",
        "detail": "License artifacts exist; no legal or external authorization judgment is inferred."
      },
      {
        "id": "I03",
        "channel": "I",
        "method": "review",
        "requirement": "Actual DOI and version/concept relationships are established",
        "source": ".agents/skills/omega-paper-review-swarm/references/canonical_zenodo_republication_gate_prompt.md#required-evidence-channels",
        "status": "NOT_VERIFIED",
        "detail": "Requires independent review evidence; file presence or a claimed PASS is insufficient."
      },
      {
        "id": "I04",
        "channel": "I",
        "method": "authorization",
        "requirement": "Explicit author publication authorization is present",
        "source": ".agents/skills/omega-paper-review-swarm/references/canonical_zenodo_republication_gate_prompt.md#required-evidence-channels",
        "status": "NOT_VERIFIED",
        "detail": "Requires independent authorization evidence; file presence or a claimed PASS is insufficient."
      }
    ],
    "counts": {
      "PASS": 18,
      "FAIL": 3,
      "NOT_APPLICABLE": 6,
      "NOT_VERIFIED": 25
    },
    "recorded_evidence": [],
    "errors": [],
    "status": "BLOCKED",
    "verdict": "NOT READY FOR ZENODO REPUBLICATION",
    "authority_effect": "None",
    "limitations": [
      "Static PASS establishes only its named predicate.",
      "Imported reports and PASS fields are provenance, never independently verified execution or proof.",
      "Semantic, execution and authorization obligations need separate independent assessment."
    ]
  },
  "semantic_review_limit": "Prose derivations reviewed by the preparing agent; no independent human referee or author sign-off is represented."
}

```

## `atlas/archive/070_pea/150_operator_proposal_layer_for_finite_l1_obstruction_systems/_support/doi_assignment_2026_10_23_23604900/datacite_record.json`

- original: `atlas/archive/070_pea/150_operator_proposal_layer_for_finite_l1_obstruction_systems/_support/doi_assignment_2026_10_23_23604900/datacite_record.json`
- sha256: `5ad9c51b06b2ad430e9da8070945fe2b376c8ae3b1680ac4a47b9ff460ed2d5b`
- words: 362

```json
{"data":{"id":"10.5281/zenodo.23604900","type":"dois","attributes":{"doi":"10.5281/zenodo.23604900","prefix":"10.5281","suffix":"zenodo.23604900","identifiers":[{"identifier":"oai:zenodo.org:23604900","identifierType":"oai"}],"alternateIdentifiers":[{"alternateIdentifierType":"oai","alternateIdentifier":"oai:zenodo.org:23604900"}],"creators":[{"name":"Carroll, Jeremy H.","nameType":"Personal","givenName":"Jeremy H.","familyName":"Carroll","nameIdentifiers":[],"affiliation":[]}],"titles":[{"title":"Proposal Selection and Continuation-Stable Diagnostics on Finite Graphs"}],"publisher":"Zenodo","container":{},"publicationYear":2026,"subjects":[{"subject":"Finite Obstruction Calculus"},{"subject":"Finite Descent Authority"},{"subject":"L1 Norm"},{"subject":"AI Verification"},{"subject":"Epistemic Firewall"},{"subject":"Guarded Descent"},{"subject":"Formal Methods"},{"subject":"Operator Dynamics"},{"subject":"Cohomological Audit"},{"subject":"Symbolic Systems"},{"subject":"Trace Validation"},{"subject":"Mathematical logic","subjectScheme":"EuroSciVoc"},{"subject":"AI Governance"},{"subject":"Computer Science"}],"contributors":[],"dates":[{"date":"2026-10-23","dateType":"Issued"}],"language":"en","types":{"ris":"GEN","bibtex":"misc","citeproc":"article","schemaOrg":"CreativeWork","resourceType":"","resourceTypeGeneral":"Preprint"},"relatedIdentifiers":[{"relationType":"IsVersionOf","relatedIdentifier":"10.5281/zenodo.20213063","relatedIdentifierType":"DOI"}],"relatedItems":[],"sizes":[],"formats":[],"version":"v2.0.5 Pre-Print","rightsList":[{"rights":"Creative Commons Attribution 4.0 International","rightsUri":"https://creativecommons.org/licenses/by/4.0/legalcode","schemeUri":"https://spdx.org/licenses/","rightsIdentifier":"cc-by-4.0","rightsIdentifierScheme":"SPDX"},{"rights":"Copyright (C) 2026 Jeremy H. Carroll, Author","rightsUri":"http://rightsstatements.org/vocab/InC/1.0/"}],"descriptions":[{"description":"Abstract\n\nWe separate the generation of candidate edge fields from a decision rule based on independently computed diagnostics. On a finite connected graph, distance to the image of the incidence map measures failure of exactness. A declared face map supplies a closure residual. A lexicographic comparison of diagnostics, subject to a ratio condition, defines one proposal-selection policy. Equal diagnostic traces have equal decisions by construction, but equal current diagnostics need not remain equal after further proposals. For a declared family of transformations, we characterize the largest equivalence relation inside diagnostic equality that is preserved by every finite continuation. We give explicit cycle examples distinguishing local exactness from globalexactness, and one-step decisions from continuation-stable state compression. Executable paths additionally require agreement of adjacent endpoint states. The accompanying exact rational checks and Lean results are scoped to their stated finite and abstract objects.\n\nWhy This Matters\n\nThe paper distinguishes what its diagnostic inequalities measure from stronger claims that do not follow. Explicit definitions and counterexamples make the selection policy and its limits inspectable.\n\nCore Theorems\n\nThe numbered propositions and proofs in the manuscript state their domains and hypotheses. The revision separates quotient residuals, input norms, discrete formal lemmas and numerical evaluations rather than treating them as equivalent.\n\nFormal Verification and Computational Artifacts\n\nThe package includes source code, tests, a pinned standalone Lean project, an explicit declaration census and source-bound rendered files. The quick start gives commands for replay. Each formal result retains the scope described in the manuscript; test outcomes do not supply a theorem beyond that scope.\n\nScope Boundaries and Non-Claims\n\nThe scalar graph solver uses exact rational witnesses. The vector-valued extension is mathematical, not a generic numerical implementation. Label erasure for one-step decisions does not imply stable state compression under arbitrary continuations.\n\nReproduction\n\nSee [quick_start.md](quick_start.md) for installation, tests, the Lean census, rendering and independent archive checks. The manuscript and documentation use CC-BY-4.0; software and tests use Apache-2.0.\n\nRelated Identifiers and Citations\n\nVerified scholarly sources are listed in [references.md](references.md).The new revision has no assigned DOI. The previous record is [10.5281/zenodo.20213064](https://doi.org/10.5281/zenodo.20213064); its verified parent is [10.5281/zenodo.20213063](https://doi.org/10.5281/zenodo.20213063). The metadata records these version relationships.","descriptionType":"Abstract"}],"geoLocations":[],"fundingReferences":[],"xml":"PD94bWwgdmVyc2lvbj0iMS4wIiBlbmNvZGluZz0iVVRGLTgiPz4KPHJlc291cmNlIHhtbG5zOnhzaT0iaHR0cDovL3d3dy53My5vcmcvMjAwMS9YTUxTY2hlbWEtaW5zdGFuY2UiIHhtbG5zPSJodHRwOi8vZGF0YWNpdGUub3JnL3NjaGVtYS9rZXJuZWwtNCIgeHNpOnNjaGVtYUxvY2F0aW9uPSJodHRwOi8vZGF0YWNpdGUub3JnL3NjaGVtYS9rZXJuZWwtNCBodHRwOi8vc2NoZW1hLmRhdGFjaXRlLm9yZy9tZXRhL2tlcm5lbC00L21ldGFkYXRhLnhzZCI+CiAgPGlkZW50aWZpZXIgaWRlbnRpZmllclR5cGU9IkRPSSI+MTAuNTI4MS9aRU5PRE8uMjM2MDQ5MDA8L2lkZW50aWZpZXI+CiAgPGNyZWF0b3JzPgogICAgPGNyZWF0b3I+CiAgICAgIDxjcmVhdG9yTmFtZSBuYW1lVHlwZT0iUGVyc29uYWwiPkNhcnJvbGwsIEplcmVteSBILjwvY3JlYXRvck5hbWU+CiAgICAgIDxnaXZlbk5hbWU+SmVyZW15IEguPC9naXZlbk5hbWU+CiAgICAgIDxmYW1pbHlOYW1lPkNhcnJvbGw8L2ZhbWlseU5hbWU+CiAgICA8L2NyZWF0b3I+CiAgPC9jcmVhdG9ycz4KICA8dGl0bGVzPgogICAgPHRpdGxlPlByb3Bvc2FsIFNlbGVjdGlvbiBhbmQgQ29udGludWF0aW9uLVN0YWJsZSBEaWFnbm9zdGljcyBvbiBGaW5pdGUgR3JhcGhzPC90aXRsZT4KICA8L3RpdGxlcz4KICA8cHVibGlzaGVyPlplbm9kbzwvcHVibGlzaGVyPgogIDxwdWJsaWNhdGlvblllYXI+MjAyNjwvcHVibGljYXRpb25ZZWFyPgogIDxyZXNvdXJjZVR5cGUgcmVzb3VyY2VUeXBlR2VuZXJhbD0iUHJlcHJpbnQiLz4KICA8c3ViamVjdHM+CiAgICA8c3ViamVjdD5GaW5pdGUgT2JzdHJ1Y3Rpb24gQ2FsY3VsdXM8L3N1YmplY3Q+CiAgICA8c3ViamVjdD5GaW5pdGUgRGVzY2VudCBBdXRob3JpdHk8L3N1YmplY3Q+CiAgICA8c3ViamVjdD5MMSBOb3JtPC9zdWJqZWN0PgogICAgPHN1YmplY3Q+QUkgVmVyaWZpY2F0aW9uPC9zdWJqZWN0PgogICAgPHN1YmplY3Q+RXBpc3RlbWljIEZpcmV3YWxsPC9zdWJqZWN0PgogICAgPHN1YmplY3Q+R3VhcmRlZCBEZXNjZW50PC9zdWJqZWN0PgogICAgPHN1YmplY3Q+Rm9ybWFsIE1ldGhvZHM8L3N1YmplY3Q+CiAgICA8c3ViamVjdD5PcGVyYXRvciBEeW5hbWljczwvc3ViamVjdD4KICAgIDxzdWJqZWN0PkNvaG9tb2xvZ2ljYWwgQXVkaXQ8L3N1YmplY3Q+CiAgICA8c3ViamVjdD5TeW1ib2xpYyBTeXN0ZW1zPC9zdWJqZWN0PgogICAgPHN1YmplY3Q+VHJhY2UgVmFsaWRhdGlvbjwvc3ViamVjdD4KICAgIDxzdWJqZWN0IHN1YmplY3RTY2hlbWU9IkV1cm9TY2lWb2MiPk1hdGhlbWF0aWNhbCBsb2dpYzwvc3ViamVjdD4KICAgIDxzdWJqZWN0PkFJIEdvdmVybmFuY2U8L3N1YmplY3Q+CiAgICA8c3ViamVjdD5Db21wdXRlciBTY2llbmNlPC9zdWJqZWN0PgogIDwvc3ViamVjdHM+CiAgPGRhdGVzPgogICAgPGRhdGUgZGF0ZVR5cGU9Iklzc3VlZCI+MjAyNi0xMC0yMzwvZGF0ZT4KICA8L2RhdGVzPgogIDxsYW5ndWFnZT5lbjwvbGFuZ3VhZ2U+CiAgPGFsdGVybmF0ZUlkZW50aWZpZXJzPgogICAgPGFsdGVybmF0ZUlkZW50aWZpZXIgYWx0ZXJuYXRlSWRlbnRpZmllclR5cGU9Im9haSI+b2FpOnplbm9kby5vcmc6MjM2MDQ5MDA8L2FsdGVybmF0ZUlkZW50aWZpZXI+CiAgPC9hbHRlcm5hdGVJZGVudGlmaWVycz4KICA8cmVsYXRlZElkZW50aWZpZXJzPgogICAgPHJlbGF0ZWRJZGVudGlmaWVyIHJlbGF0ZWRJZGVudGlmaWVyVHlwZT0iRE9JIiByZWxhdGlvblR5cGU9IklzVmVyc2lvbk9mIj4xMC41MjgxL3plbm9kby4yMDIxMzA2MzwvcmVsYXRlZElkZW50aWZpZXI+CiAgPC9yZWxhdGVkSWRlbnRpZmllcnM+CiAgPHNpemVzLz4KICA8Zm9ybWF0cy8+CiAgPHZlcnNpb24+djIuMC41IFByZS1QcmludDwvdmVyc2lvbj4KICA8cmlnaHRzTGlzdD4KICAgIDxyaWdodHMgcmlnaHRzVVJJPSJodHRwczovL2NyZWF0aXZlY29tbW9ucy5vcmcvbGljZW5zZXMvYnkvNC4wL2xlZ2FsY29kZSIgcmlnaHRzSWRlbnRpZmllcj0iY2MtYnktNC4wIiByaWdodHNJZGVudGlmaWVyU2NoZW1lPSJTUERYIiBzY2hlbWVVUkk9Imh0dHBzOi8vc3BkeC5vcmcvbGljZW5zZXMvIj5DcmVhdGl2ZSBDb21tb25zIEF0dHJpYnV0aW9uIDQuMCBJbnRlcm5hdGlvbmFsPC9yaWdodHM+CiAgICA8cmlnaHRzIHJpZ2h0c1VSST0iaHR0cDovL3JpZ2h0c3N0YXRlbWVudHMub3JnL3ZvY2FiL0luQy8xLjAvIj5Db3B5cmlnaHQgKEMpIDIwMjYgSmVyZW15IEguIENhcnJvbGwsIEF1dGhvcjwvcmlnaHRzPgogIDwvcmlnaHRzTGlzdD4KICA8ZGVzY3JpcHRpb25zPgogICAgPGRlc2NyaXB0aW9uIGRlc2NyaXB0aW9uVHlwZT0iQWJzdHJhY3QiPkFic3RyYWN0CgpXZSBzZXBhcmF0ZSB0aGUgZ2VuZXJhdGlvbiBvZiBjYW5kaWRhdGUgZWRnZSBmaWVsZHMgZnJvbSBhIGRlY2lzaW9uIHJ1bGUgYmFzZWTCoG9uIGluZGVwZW5kZW50bHkgY29tcHV0ZWQgZGlhZ25vc3RpY3MuIE9uIGEgZmluaXRlIGNvbm5lY3RlZCBncmFwaCwgZGlzdGFuY2XCoHRvIHRoZSBpbWFnZSBvZiB0aGUgaW5jaWRlbmNlIG1hcCBtZWFzdXJlcyBmYWlsdXJlIG9mIGV4YWN0bmVzcy4gQSBkZWNsYXJlZMKgZmFjZSBtYXAgc3VwcGxpZXMgYSBjbG9zdXJlIHJlc2lkdWFsLiBBIGxleGljb2dyYXBoaWMgY29tcGFyaXNvbiBvZiBkaWFnbm9zdGljcyzCoHN1YmplY3QgdG8gYSByYXRpbyBjb25kaXRpb24sIGRlZmluZXMgb25lIHByb3Bvc2FsLXNlbGVjdGlvbiBwb2xpY3kuIEVxdWFswqBkaWFnbm9zdGljIHRyYWNlcyBoYXZlIGVxdWFsIGRlY2lzaW9ucyBieSBjb25zdHJ1Y3Rpb24sIGJ1dCBlcXVhbCBjdXJyZW50IGRpYWdub3N0aWNzIG5lZWQgbm90IHJlbWFpbiBlcXVhbCBhZnRlciBmdXJ0aGVyIHByb3Bvc2Fscy4gRm9yIGEgZGVjbGFyZWQgZmFtaWx5IG9mIHRyYW5zZm9ybWF0aW9ucywgd2UgY2hhcmFjdGVyaXplIHRoZSBsYXJnZXN0IGVxdWl2YWxlbmNlIHJlbGF0aW9uIGluc2lkZSBkaWFnbm9zdGljIGVxdWFsaXR5IHRoYXQgaXMgcHJlc2VydmVkIGJ5IGV2ZXJ5IGZpbml0ZSBjb250aW51YXRpb24uIFdlIGdpdmUgZXhwbGljaXQgY3ljbGUgZXhhbXBsZXMgZGlzdGluZ3Vpc2hpbmcgbG9jYWwgZXhhY3RuZXNzIGZyb20gZ2xvYmFsZXhhY3RuZXNzLCBhbmQgb25lLXN0ZXAgZGVjaXNpb25zIGZyb20gY29udGludWF0aW9uLXN0YWJsZSBzdGF0ZSBjb21wcmVzc2lvbi4gRXhlY3V0YWJsZSBwYXRocyBhZGRpdGlvbmFsbHkgcmVxdWlyZSBhZ3JlZW1lbnQgb2YgYWRqYWNlbnQgZW5kcG9pbnQgc3RhdGVzLiBUaGUgYWNjb21wYW55aW5nIGV4YWN0IHJhdGlvbmFsIGNoZWNrcyBhbmQgTGVhbiByZXN1bHRzIGFyZSBzY29wZWQgdG8gdGhlaXIgc3RhdGVkIGZpbml0ZSBhbmQgYWJzdHJhY3Qgb2JqZWN0cy4KCldoeSBUaGlzIE1hdHRlcnMKClRoZSBwYXBlciBkaXN0aW5ndWlzaGVzIHdoYXQgaXRzIGRpYWdub3N0aWMgaW5lcXVhbGl0aWVzIG1lYXN1cmUgZnJvbSBzdHJvbmdlciBjbGFpbXMgdGhhdCBkbyBub3QgZm9sbG93LiBFeHBsaWNpdCBkZWZpbml0aW9ucyBhbmQgY291bnRlcmV4YW1wbGVzIG1ha2UgdGhlIHNlbGVjdGlvbiBwb2xpY3kgYW5kIGl0cyBsaW1pdHMgaW5zcGVjdGFibGUuCgpDb3JlIFRoZW9yZW1zCgpUaGUgbnVtYmVyZWQgcHJvcG9zaXRpb25zIGFuZCBwcm9vZnMgaW4gdGhlIG1hbnVzY3JpcHQgc3RhdGUgdGhlaXIgZG9tYWlucyBhbmTCoGh5cG90aGVzZXMuIFRoZSByZXZpc2lvbiBzZXBhcmF0ZXMgcXVvdGllbnQgcmVzaWR1YWxzLCBpbnB1dCBub3JtcywgZGlzY3JldGXCoGZvcm1hbCBsZW1tYXMgYW5kIG51bWVyaWNhbCBldmFsdWF0aW9ucyByYXRoZXIgdGhhbiB0cmVhdGluZyB0aGVtIGFzIGVxdWl2YWxlbnQuCgpGb3JtYWwgVmVyaWZpY2F0aW9uIGFuZCBDb21wdXRhdGlvbmFsIEFydGlmYWN0cwoKVGhlIHBhY2thZ2UgaW5jbHVkZXMgc291cmNlIGNvZGUsIHRlc3RzLCBhIHBpbm5lZCBzdGFuZGFsb25lIExlYW4gcHJvamVjdCwgYW7CoGV4cGxpY2l0IGRlY2xhcmF0aW9uIGNlbnN1cyBhbmQgc291cmNlLWJvdW5kIHJlbmRlcmVkIGZpbGVzLiBUaGUgcXVpY2sgc3RhcnTCoGdpdmVzIGNvbW1hbmRzIGZvciByZXBsYXkuIEVhY2ggZm9ybWFsIHJlc3VsdCByZXRhaW5zIHRoZSBzY29wZSBkZXNjcmliZWQgaW4gdGhlwqBtYW51c2NyaXB0OyB0ZXN0IG91dGNvbWVzIGRvIG5vdCBzdXBwbHkgYSB0aGVvcmVtIGJleW9uZCB0aGF0IHNjb3BlLgoKU2NvcGUgQm91bmRhcmllcyBhbmQgTm9uLUNsYWltcwoKVGhlIHNjYWxhciBncmFwaCBzb2x2ZXIgdXNlcyBleGFjdCByYXRpb25hbCB3aXRuZXNzZXMuIFRoZSB2ZWN0b3ItdmFsdWVkIGV4dGVuc2lvbiBpcyBtYXRoZW1hdGljYWwsIG5vdCBhIGdlbmVyaWMgbnVtZXJpY2FsIGltcGxlbWVudGF0aW9uLiBMYWJlbCBlcmFzdXJlIGZvciBvbmUtc3RlcCBkZWNpc2lvbnMgZG9lcyBub3QgaW1wbHkgc3RhYmxlIHN0YXRlIGNvbXByZXNzaW9uIHVuZGVyIGFyYml0cmFyeSBjb250aW51YXRpb25zLgoKUmVwcm9kdWN0aW9uCgpTZWUgW3F1aWNrX3N0YXJ0Lm1kXShxdWlja19zdGFydC5tZCkgZm9yIGluc3RhbGxhdGlvbiwgdGVzdHMsIHRoZSBMZWFuIGNlbnN1cyzCoHJlbmRlcmluZyBhbmQgaW5kZXBlbmRlbnQgYXJjaGl2ZSBjaGVja3MuIFRoZSBtYW51c2NyaXB0IGFuZCBkb2N1bWVudGF0aW9uIHVzZcKgQ0MtQlktNC4wOyBzb2Z0d2FyZSBhbmQgdGVzdHMgdXNlIEFwYWNoZS0yLjAuCgpSZWxhdGVkIElkZW50aWZpZXJzIGFuZCBDaXRhdGlvbnMKClZlcmlmaWVkIHNjaG9sYXJseSBzb3VyY2VzIGFyZSBsaXN0ZWQgaW4gW3JlZmVyZW5jZXMubWRdKHJlZmVyZW5jZXMubWQpLlRoZSBuZXcgcmV2aXNpb24gaGFzIG5vIGFzc2lnbmVkIERPSS4gVGhlIHByZXZpb3VzIHJlY29yZCBpcyBbMTAuNTI4MS96ZW5vZG8uMjAyMTMwNjRdKGh0dHBzOi8vZG9pLm9yZy8xMC41MjgxL3plbm9kby4yMDIxMzA2NCk7IGl0cyB2ZXJpZmllZCBwYXJlbnQgaXMgWzEwLjUyODEvemVub2RvLjIwMjEzMDYzXShodHRwczovL2RvaS5vcmcvMTAuNTI4MS96ZW5vZG8uMjAyMTMwNjMpLiBUaGUgbWV0YWRhdGEgcmVjb3JkcyB0aGVzZSB2ZXJzaW9uIHJlbGF0aW9uc2hpcHMuPC9kZXNjcmlwdGlvbj4KICA8L2Rlc2NyaXB0aW9ucz4KPC9yZXNvdXJjZT4K","url":"https://zenodo.org/doi/10.5281/zenodo.23604900","contentUrl":null,"metadataVersion":1,"schemaVersion":"http://datacite.org/schema/kernel-4","source":"api","isActive":true,"state":"findable","reason":null,"viewCount":0,"viewsOverTime":[],"downloadCount":0,"downloadsOverTime":[],"referenceCount":0,"citationCount":0,"citationsOverTime":[],"partCount":0,"partOfCount":0,"versionCount":0,"versionOfCount":1,"created":"2026-10-23T21:24:42.000Z","registered":"2026-10-23T21:24:42.000Z","published":"2026","updated":"2026-10-23T21:25:53.000Z"},"relationships":{"client":{"data":{"id":"cern.zenodo","type":"clients"}},"provider":{"data":{"id":"cern","type":"providers"}},"media":{"data":{"id":"10.5281/zenodo.23604900","type":"media"}},"references":{"data":[]},"citations":{"data":[]},"parts":{"data":[]},"partOf":{"data":[]},"versions":{"data":[]},"versionOf":{"data":[{"id":"10.5281/zenodo.20213063","type":"dois"}]}}}}
```

## `atlas/archive/070_pea/150_operator_proposal_layer_for_finite_l1_obstruction_systems/_support/doi_assignment_2026_10_23_23604900/staged_rebuild.txt`

- original: `atlas/archive/070_pea/150_operator_proposal_layer_for_finite_l1_obstruction_systems/_support/doi_assignment_2026_10_23_23604900/staged_rebuild.txt`
- sha256: `c54389880c1d4836ffcf714a96eef2fbc2f18c8e83674f9d38fcde2289713cb5`
- words: 7
- also_byte_identical:
  - `atlas/archive/070_pea/150_operator_proposal_layer_for_finite_l1_obstruction_systems/_support/doi_assignment_2026_10_23_23604900/staged_repeat_build.txt`

```text
OK 026_operator_proposal_layer_for_finite_l1_obstruction_systems: manifests and deterministic ZIP agree


```

## `atlas/archive/070_pea/150_operator_proposal_layer_for_finite_l1_obstruction_systems/_support/doi_assignment_2026_10_23_23604900/staged_tests.txt`

- original: `atlas/archive/070_pea/150_operator_proposal_layer_for_finite_l1_obstruction_systems/_support/doi_assignment_2026_10_23_23604900/staged_tests.txt`
- sha256: `bfa31f30374b5ab989446c111134aa5a301dc5fdbf5cb1c20bbdbefe8e6d0334`
- words: 70

```text
........................................                                 [100%]
40 passed in 3.21s

C:\Users\a343o\AppData\Local\Packages\PythonSoftwareFoundation.Python.3.12_qbz5n2kfra8p0\LocalCache\local-packages\Python312\site-packages\pytest_asyncio\plugin.py:247: PytestDeprecationWarning: The configuration option "asyncio_default_fixture_loop_scope" is unset.
The event loop scope for asynchronous fixtures will default to the fixture caching scope. Future versions of pytest-asyncio will default the loop scope for asynchronous fixtures to function scope. Set the default fixture loop scope explicitly in order to avoid unexpected behavior in the future. Valid fixture loop scopes are: "function", "class", "module", "package", "session"

  warnings.warn(PytestDeprecationWarning(_DEFAULT_FIXTURE_LOOP_SCOPE_UNSET))

```

## `atlas/archive/070_pea/150_operator_proposal_layer_for_finite_l1_obstruction_systems/_support/doi_assignment_2026_10_23_23604900/unchanged_lean_sources.json`

- original: `atlas/archive/070_pea/150_operator_proposal_layer_for_finite_l1_obstruction_systems/_support/doi_assignment_2026_10_23_23604900/unchanged_lean_sources.json`
- sha256: `2a846ef08f2eba891ae5456b13d6b10ef5b7de73c12d8abf1b2596430c612997`
- words: 16

```json
{
  "lean4/axiom_binding.json": "26ff6c05ea48cbae9a85e9879b0111380aca932e1a642ab92d3bf8db4688bda5",
  "lean4/axiom_report.txt": "4f785f5cff55caff44e1e73594fd3605bc6a3c3b577d842616da7d3a44e94d4e",
  "lean4/Census.lean": "0ec993ae5678fdd07a5c3cdecec055a1cef79ae553a59d8666130b4be22bfde0",
  "lean4/lake-manifest.json": "20ac583ce8770897d32ffa101872badf1861cda0046cf7238eb68268f053ddb4",
  "lean4/lakefile.lean": "9bb23b83602b34f1e696612e2f41e28a55ab75cdf4969e94361760e25f1a3879",
  "lean4/lean-toolchain": "ca5f1f601d34c49079e38d7e7041eb0f2a9c227fbc1df0f404820069a052330c",
  "lean4/Proposal.lean": "cc3cef35e1133abd161489354d3c4043111268abaa1bfbb4afac8c27719e620a"
}

```

## `atlas/archive/070_pea/150_operator_proposal_layer_for_finite_l1_obstruction_systems/_support/doi_assignment_2026_10_23_23604900/verification.json`

- original: `atlas/archive/070_pea/150_operator_proposal_layer_for_finite_l1_obstruction_systems/_support/doi_assignment_2026_10_23_23604900/verification.json`
- sha256: `07e8b74f76e653126f0f688afd7efa8460092c193015e59a4a606b11ca0a94d0`
- words: 102

```json
{
  "doi": "10.5281/zenodo.23604900",
  "concept_doi": "10.5281/zenodo.20213063",
  "version": "2.0.5",
  "date": "2026-10-23",
  "archive": "operator_proposals.zip",
  "archive_sha256": "59eb7c79a137fd2295be204bb9c9ba5049f96f5177620f34ee0f8e3df61844d7",
  "archive_bytes": 189333,
  "pdf_sha256": "f52766c27ec4f39a60a09e2224943b2b301119e2a5166f0dd402a73666e58ad9",
  "published_bytes_preserved": true,
  "local_refresh_uploaded": false,
  "staging_lean_cache_absent_initially": true,
  "lean_source_hashes_unchanged": true,
  "staged_rebuild_repeat_identical": true,
  "checks": {
    "staged_rebuild": {
      "return_code": 0,
      "command": [
        "tools/rebuild_release.py"
      ],
      "log_sha256": "c54389880c1d4836ffcf714a96eef2fbc2f18c8e83674f9d38fcde2289713cb5"
    },
    "staged_verification": {
      "return_code": 0,
      "command": [
        "verify_deposit.py",
        "--lean",
        "--require-archive"
      ],
      "log_sha256": "642d6cfa6b68c908fafe627f845524a0bab3452b28c2fa20cc2d5b652b4a4d4c"
    },
    "staged_tests": {
      "return_code": 0,
      "command": [
        "-m",
        "pytest",
        "code/tests",
        "-q",
        "-p",
        "no:cacheprovider",
        "--runxfail",
        "--basetemp",
        "C:\\Users\\a343o\\.codex\\visualizations\\2026\\10\\21\\01a15f49-0b77-7152-8513-136fd3bd1071\\operator_doi_23604900\\pytest_tmp"
      ],
      "log_sha256": "bfa31f30374b5ab989446c111134aa5a301dc5fdbf5cb1c20bbdbefe8e6d0334"
    },
    "final_verification": {
      "return_code": 0,
      "command": [
        "verify_deposit.py",
        "--require-archive"
      ],
      "log_sha256": "5764693b4b45df41f157c0391b8b6e105a899758ae1513aab6b9ebef6a51be73"
    },
    "staged_repeat_build": {
      "return_code": 0,
      "command": [
        "tools/rebuild_release.py"
      ],
      "log_sha256": "c54389880c1d4836ffcf714a96eef2fbc2f18c8e83674f9d38fcde2289713cb5"
    }
  },
  "pytest_summary": "40 passed in 3.21s"
}

```

## `atlas/archive/070_pea/150_operator_proposal_layer_for_finite_l1_obstruction_systems/_support/doi_assignment_2026_10_23_23604900/zenodo_record.json`

- original: `atlas/archive/070_pea/150_operator_proposal_layer_for_finite_l1_obstruction_systems/_support/doi_assignment_2026_10_23_23604900/zenodo_record.json`
- sha256: `ed2ca8b27eaf76355d0a97f11822584693c3563e5ce848166aaacc5de363b829`
- words: 570

```json
{"created": "2026-10-23T21:24:41.543601+00:00", "modified": "2026-10-23T21:25:52.267781+00:00", "id": 23604900, "conceptrecid": "20213063", "doi": "10.5281/zenodo.23604900", "conceptdoi": "10.5281/zenodo.20213063", "doi_url": "https://doi.org/10.5281/zenodo.23604900", "metadata": {"title": "Proposal Selection and Continuation-Stable Diagnostics on Finite Graphs", "doi": "10.5281/zenodo.23604900", "publication_date": "2026-10-23", "description": "<p><strong>Abstract</strong></p>\n<p>We separate the generation of candidate edge fields from a decision rule based&nbsp;on independently computed diagnostics. On a finite connected graph, distance&nbsp;to the image of the incidence map measures failure of exactness. A declared&nbsp;face map supplies a closure residual. A lexicographic comparison of diagnostics,&nbsp;subject to a ratio condition, defines one proposal-selection policy. Equal&nbsp;diagnostic traces have equal decisions by construction, but equal current diagnostics need not remain equal after further proposals. For a declared family of transformations, we characterize the largest equivalence relation inside diagnostic equality that is preserved by every finite continuation. We give explicit cycle examples distinguishing local exactness from global<br>exactness, and one-step decisions from continuation-stable state compression. Executable paths additionally require agreement of adjacent endpoint states. The accompanying exact rational checks and Lean results are scoped to their stated finite and abstract objects.</p>\n<p><strong>Why This Matters</strong></p>\n<p>The paper distinguishes what its diagnostic inequalities measure from stronger claims that do not follow. Explicit definitions and counterexamples make the selection policy and its limits inspectable.</p>\n<p><strong>Core Theorems</strong></p>\n<p>The numbered propositions and proofs in the manuscript state their domains and&nbsp;hypotheses. The revision separates quotient residuals, input norms, discrete&nbsp;formal lemmas and numerical evaluations rather than treating them as equivalent.</p>\n<p><strong>Formal Verification and Computational Artifacts</strong></p>\n<p>The package includes source code, tests, a pinned standalone Lean project, an&nbsp;explicit declaration census and source-bound rendered files. The quick start&nbsp;gives commands for replay. Each formal result retains the scope described in the&nbsp;manuscript; test outcomes do not supply a theorem beyond that scope.</p>\n<p><strong>Scope Boundaries and Non-Claims</strong></p>\n<p>The scalar graph solver uses exact rational witnesses. The vector-valued extension is mathematical, not a generic numerical implementation. Label erasure for one-step decisions does not imply stable state compression under arbitrary continuations.</p>\n<p><strong>Reproduction</strong></p>\n<p>See [quick_start.md](quick_start.md) for installation, tests, the Lean census,&nbsp;rendering and independent archive checks. The manuscript and documentation use&nbsp;CC-BY-4.0; software and tests use Apache-2.0.</p>\n<p><strong>Related Identifiers and Citations</strong></p>\n<p>Verified scholarly sources are listed in [references.md](references.md).<br>The new revision has no assigned DOI. The previous record is [10.5281/zenodo.20213064](https://doi.org/10.5281/zenodo.20213064); its verified parent is [10.5281/zenodo.20213063](https://doi.org/10.5281/zenodo.20213063). The metadata records these version relationships.</p>", "access_right": "open", "creators": [{"name": "Carroll, Jeremy H.", "affiliation": null}], "keywords": ["Finite Obstruction Calculus", "Finite Descent Authority", "L1 Norm", "AI Verification", "Epistemic Firewall", "Guarded Descent", "Formal Methods", "Operator Dynamics", "Cohomological Audit", "Symbolic Systems", "Trace Validation", "AI Governance", "Computer Science"], "version": "v2.0.5 Pre-Print", "language": "eng", "custom": {"code:programmingLanguage": [{"id": "python", "title": {"en": "Python"}}, {"id": "lean", "title": {"en": "Lean"}}]}, "resource_type": {"title": "Preprint", "type": "publication", "subtype": "preprint"}, "license": {"id": "cc-by-4.0"}, "relations": {"version": [{"index": 1, "is_last": true, "parent": {"pid_type": "recid", "pid_value": "20213063"}}]}}, "title": "Proposal Selection and Continuation-Stable Diagnostics on Finite Graphs", "links": {"self": "https://zenodo.org/api/records/23604900", "self_html": "https://zenodo.org/records/23604900", "preview_html": "https://zenodo.org/records/23604900?preview=1", "doi": "https://doi.org/10.5281/zenodo.23604900", "self_doi": "https://doi.org/10.5281/zenodo.23604900", "self_doi_html": "https://zenodo.org/doi/10.5281/zenodo.23604900", "reserve_doi": "https://zenodo.org/api/records/23604900/draft/pids/doi", "parent": "https://zenodo.org/api/records/20213063", "parent_html": "https://zenodo.org/records/20213063", "parent_doi": "https://doi.org/10.5281/zenodo.20213063", "parent_doi_html": "https://zenodo.org/doi/10.5281/zenodo.20213063", "self_iiif_manifest": "https://zenodo.org/api/iiif/record:23604900/manifest", "self_iiif_sequence": "https://zenodo.org/api/iiif/record:23604900/sequence/default", "files": "https://zenodo.org/api/records/23604900/files", "media_files": "https://zenodo.org/api/records/23604900/media-files", "thumbnails": {"10": "https://zenodo.org/api/iiif/record:23604900:operator_proposals.pdf/full/%5E10,/0/default.jpg", "50": "https://zenodo.org/api/iiif/record:23604900:operator_proposals.pdf/full/%5E50,/0/default.jpg", "100": "https://zenodo.org/api/iiif/record:23604900:operator_proposals.pdf/full/%5E100,/0/default.jpg", "250": "https://zenodo.org/api/iiif/record:23604900:operator_proposals.pdf/full/%5E250,/0/default.jpg", "750": "https://zenodo.org/api/iiif/record:23604900:operator_proposals.pdf/full/%5E750,/0/default.jpg", "1200": "https://zenodo.org/api/iiif/record:23604900:operator_proposals.pdf/full/%5E1200,/0/default.jpg"}, "latest": "https://zenodo.org/api/records/23604900/versions/latest", "latest_html": "https://zenodo.org/records/23604900/latest", "versions": "https://zenodo.org/api/records/23604900/versions", "draft": "https://zenodo.org/api/records/23604900/draft", "access_links": "https://zenodo.org/api/records/23604900/access/links", "access_grants": "https://zenodo.org/api/records/23604900/access/grants", "access_users": "https://zenodo.org/api/records/23604900/access/users", "access_request": "https://zenodo.org/api/records/23604900/access/request", "access": "https://zenodo.org/api/records/23604900/access", "communities": "https://zenodo.org/api/records/23604900/communities", "communities-suggestions": "https://zenodo.org/api/records/23604900/communities-suggestions", "request_deletion": "https://zenodo.org/api/records/23604900/request-deletion", "file_modification": "https://zenodo.org/api/records/23604900/file-modification", "quota_increase": "https://zenodo.org/api/records/23604900/quota-increase", "requests": "https://zenodo.org/api/records/23604900/requests"}, "updated": "2026-10-23T21:25:52.267781+00:00", "recid": "23604900", "revision": 4, "files": [{"id": "d17e56e2-541e-4152-8269-815c417f54f8", "key": "operator_proposals.pdf", "size": 108477, "checksum": "md5:eb5c4fed973b7c59a83881df32e03fa5", "links": {"self": "https://zenodo.org/api/records/23604900/files/operator_proposals.pdf/content"}}, {"id": "487673fa-1047-4968-8ded-13e6d263d9e2", "key": "operator_proposals.zip", "size": 184599, "checksum": "md5:70f2e8872001b1a10f444300e984cf21", "links": {"self": "https://zenodo.org/api/records/23604900/files/operator_proposals.zip/content"}}], "swh": {}, "owners": [{"id": "1567288"}], "status": "published", "stats": {"downloads": 13, "unique_downloads": 11, "views": 21, "unique_views": 21, "version_downloads": 0, "version_unique_downloads": 0, "version_unique_views": 0, "version_views": 0}, "state": "done", "submitted": true}
```

## `atlas/archive/070_pea/150_operator_proposal_layer_for_finite_l1_obstruction_systems/_support/doi_assignment_2026_10_23_23604900/before/MANIFEST.sha256`

- original: `atlas/archive/070_pea/150_operator_proposal_layer_for_finite_l1_obstruction_systems/_support/doi_assignment_2026_10_23_23604900/before/MANIFEST.sha256`
- sha256: `ab83188fa32fea048bad9d31d36ab61afc1174300401142b3ab789051c5265cf`
- words: 70

```text
9e5f1b3c610b9c2da5c313bf81d577a7d1acec686bdb0384edefa6df0f90cd94  LICENSE
dd34e7cd31897051ac37dc4f90708b1f120c778c6261c057122a47c9c050f338  LICENSE-CODE
1f6308d7e26518db0da6366e05d46cd6d5c8ed014502319774f5c39cfab4be58  README.md
c109aca88bc747b8578442a644adbdb6378a2bf8f42a95c14840535494898892  code/deposit_paths.py
a033347ef4c4a8c8c1c0d3a8f29c1e835a5a13881b9d0051bd0093dfbcd67b27  code/mod_operator_proposal_core.py
2955b67ebdd6a894482f8bf3b0c7583add42e31131ab3ca20794d6670074ad0e  code/tests/__init__.py
fc2844d7eea033f0ec345a8f54c59fde2c56b2fe0d0f157298d5ab7495e6a412  code/tests/test_operator_proposal.py
f5269d15270e9ddd44d9bd774d144e8dee62988b0e9308327c2e93facc410c05  code/tests/test_release_envelope.py
e70fc525d6e13f7194d18f2a48295c1232e40524384c979f232acd61c38c1c58  code/tests/test_self_loop_incidence.py
d787d252598520a6b991aee740d9d6b95143d82d977fd12dd5927b11d76d704e  docs/descriptions.md
ea3b60f98f9a6704b2631a67dc77b2dc778ae771cdcca3b1d1acf795ae06fbd7  docs/keywords.md
da1328d212897396e54c82ef3acb7304484555e3048bca170811b873ada6b2f6  docs/quick_start.md
b48b5ff2990c7d9f7521106d8e087f3f418a80504d3274bf2ff22209eda5d6e1  docs/references.md
0ec993ae5678fdd07a5c3cdecec055a1cef79ae553a59d8666130b4be22bfde0  lean4/Census.lean
cc3cef35e1133abd161489354d3c4043111268abaa1bfbb4afac8c27719e620a  lean4/Proposal.lean
26ff6c05ea48cbae9a85e9879b0111380aca932e1a642ab92d3bf8db4688bda5  lean4/axiom_binding.json
4f785f5cff55caff44e1e73594fd3605bc6a3c3b577d842616da7d3a44e94d4e  lean4/axiom_report.txt
20ac583ce8770897d32ffa101872badf1861cda0046cf7238eb68268f053ddb4  lean4/lake-manifest.json
9bb23b83602b34f1e696612e2f41e28a55ab75cdf4969e94361760e25f1a3879  lean4/lakefile.lean
ca5f1f601d34c49079e38d7e7041eb0f2a9c227fbc1df0f404820069a052330c  lean4/lean-toolchain
a3de675e09cff8d3b6a580db670dc4c564c0abe5e28d3a2d756392f9b8f8d1e2  operator_proposals.md
bcf7d3f098c1a2796a056039de059f98398f40e0c26db6916e83ad69b928651d  operator_proposals.pdf
285d52886de18eb1da16e502e278d5c0007970d0cc7aba032009a045354f7772  operator_proposals.tex
96fa1a3e83514693e61984ee9812bb1151f8f008b713ef1307e5d704c8d90fd3  operator_proposals_change_log.md
30758169d0e794dd3c9f655184f056d669cf7b52d092adc053831c9045292656  pyproject.toml
9c22f41991103d6096d14cd7f1d1122571fda1226de36842725d2cf29fa53d0a  release_identity.json
bd228d3a3010236694a423f184f0992141c9e591b1c703a81ee681da140ca071  render_binding.json
aa00afe11bd6b92e5b396b0212eca00ab1925d8fea456051c41dd9d673bac484  scripts/build_pdf.py
49aa40211133c471072887d6b4d86b20456af19c69af1e9c41e336041fd8d051  scripts/paper_code_wrap.lua
25de4c9ab9ec80a19ee7d3ab346b5b1db086647c9788d6518b36925edf35aab5  scripts/regen_sha256sums.py
850f89d29c8b4aab8bb1267487b3eef777bb7444197563bcd34e79e8269bfa8e  tools/rebuild_release.py
d28818649897af1e24e5e12325941e40a7373b772224b2eb492e3ab91e5bba7f  tools/replay_lean_axiom_census.py
a8d0c1f9be1a04f95e4efdb373ad3daa17d34c1547de1a942d5dc4edb6a01425  tools/validate_release.py
afc753f532e0a780c097944cbf5057680b78b4d2d199d1e51e4c05b0858644e5  verify_deposit.py
a0f2eb0972372cb8b826577d918b569927658312bfd18dd166f63b6521fb5495  zenodo_metadata.json

```

## `atlas/archive/070_pea/150_operator_proposal_layer_for_finite_l1_obstruction_systems/_support/doi_assignment_2026_10_23_23604900/before/operator_proposals.md`

- original: `atlas/archive/070_pea/150_operator_proposal_layer_for_finite_l1_obstruction_systems/_support/doi_assignment_2026_10_23_23604900/before/operator_proposals.md`
- sha256: `a3de675e09cff8d3b6a580db670dc4c564c0abe5e28d3a2d756392f9b8f8d1e2`
- words: 1724

```markdown
<div align="center"># Proposal selection and continuation-stable diagnostics on finite graphs</div>
<div align="center">Jeremy H. Carroll</div>
<div align="center">2026-10-23</div>
<div align="center">Version 2.0.5</div>

## Abstract

We separate the generation of candidate edge fields from a decision rule based
on independently computed diagnostics. On a finite connected graph, distance
to the image of the incidence map measures failure of exactness. A declared
face map supplies a closure residual. A lexicographic comparison of diagnostics,
subject to a ratio condition, defines one proposal-selection policy. Equal
diagnostic traces have equal decisions by construction, but equal current
diagnostics need not remain equal after further proposals. For a declared
family of transformations, we characterize the largest equivalence relation
inside diagnostic equality that is preserved by every finite continuation.
We give explicit cycle examples distinguishing local exactness from global
exactness, and one-step decisions from continuation-stable state compression.
Executable paths additionally require agreement of adjacent endpoint states.
The accompanying exact rational checks and Lean results are scoped to their
stated finite and abstract objects.

## 1. Setting and purpose

Let $P=(V,E)$ be a finite directed graph whose underlying undirected graph is
connected. A field $\omega\in\mathbb R^E$ assigns a real value to each directed
edge. Reversing the orientation of an edge reverses the sign used in a path sum.
The incidence map is

$$
(Bf)_{ij}=f(j)-f(i).
$$

A proposal is a specified map $T$ taking a field to a candidate field. The
selection rule studied here evaluates the candidate field rather than the
proposal's name or description. This separation is an interface definition;
it does not establish that an arbitrary software system follows that definition.
The graph and convex-optimization foundations are standard [1,2].

## 2. Quotient residuals and cycle consistency

Define

$$
\Phi(\omega)=\min_f\|\omega-Bf\|_1.
$$

The minimum is attained: the residual space is affine and closed, and its
intersection with a sufficiently large norm ball is compact. Potentials need
not be unique; fixing one vertex removes the additive constant but does not
in general remove all minimizer nonuniqueness.

For a signed graph cycle $C$, write
$\Delta_C(\omega)=\sum_{e\in C}\epsilon_e\omega_e$, where the sign records
agreement with the traversal orientation.

**Theorem 2.1.** The following are equivalent:

1. $\Phi(\omega)=0$.
2. $\omega=Bf$ for some potential $f$.
3. $\Delta_C(\omega)=0$ for every cycle $C$.

**Proof.** Attainment makes the first two equivalent. If $\omega=Bf$, summing
around a cycle telescopes to zero. Conversely choose a root and define $f(v)$
as the signed sum along a path from that root to $v$. Two such paths differ
by a cycle-space element; the zero-cycle condition makes the sum independent
of the path. Applying this to the endpoints of an edge gives $Bf=\omega$.
Checking a cycle basis suffices by linearity.

On a tree every field is exact. On a cyclically oriented triangle,

$$
\Phi(\omega)=|\omega_1+\omega_2+\omega_3|.
$$

Every residual has this same signed sum, giving the lower bound by the triangle
inequality. A potential can set two residual coordinates to zero, attaining it.

For rational data, an exact primal–dual witness consists of a potential $f$,
residual $h=\omega-Bf$ and vector $\varphi$ such that

$$
B^T\varphi=0,\qquad \|\varphi\|_\infty\le1,\qquad
\varphi^T\omega=\|h\|_1.
$$

For any other potential $a$, dual feasibility gives
$\varphi^T\omega=\varphi^T(\omega-Ba)\le\|\omega-Ba\|_1$.
Thus the equality certifies optimality without trusting the solver that supplied
the witness. Existence of a witness for every arbitrary numerical input is a
separate solver question.

## 3. Closure residuals and ratio conventions

When faces are specified, let $D$ be their signed edge-to-face map and require
$DB=0$. For any minimizing residual $h=\omega-Bf^*$,

$$
\Gamma(\omega)=\|Dh\|_1=\|D\omega\|_1
\le\|D\|_{1\to1}\Phi(\omega).
$$

The equality follows from $DB=0$; the inequality is the induced norm bound.
Closure is therefore independent of the chosen minimizer. Without faces one
may use a zero-dimensional target and $D=0$, giving $\Gamma=0$ by explicit
convention; no additional face information is thereby recovered.

For $\Phi>0$ the exact ratio is $\Gamma/\Phi$. A numerical policy can instead
define, for $\epsilon\ge0$,

$$
R_\epsilon=
\begin{cases}
\Gamma/\Phi,&\Phi>\epsilon,\\
0,&\Phi\le\epsilon\ \text{and}\ \Gamma\le\epsilon,\\
+\infty,&\Phi\le\epsilon<\Gamma.
\end{cases}
$$

The infinity value marks rejection under the policy; it is not an infinite
geometric curvature. With $\Phi=1/4000$, $\Gamma=1/2000$ and
$\epsilon=1/1000$, the policy ratio is zero while the exact ratio is two.
Passing a ceiling on $R_\epsilon$ consequently does not establish the same
ceiling on the exact ratio.

## 4. Decisions based on diagnostic traces

Let $d(\omega)=(\Phi(\omega),\Gamma(\omega),X(\omega))$, where $X$ is a
declared auxiliary function. If it depends on a selected minimizing residual,
the selection convention is part of the definition of $d$. If no such function
has been independently specified, setting $X=0$ supplies no extra information.

One exact policy accepts $\omega\to\omega'$ when $R_\epsilon(\omega')\le R_{\max}$
is finite and the triple $d(\omega')$ is strictly lexicographically smaller than
$d(\omega)$. This means a decrease of the first coordinate, or a tie there and
a decrease of the second, or ties in both and a decrease of the third.

**Proposition 4.1.** Two proposals with the same before/after diagnostics and
the same ratio-test value receive the same decision under this policy.

**Proof.** The decision is the stated function of those values. The proposal
label is not an argument of that function.

This is a property of the specified interface, not a claim that identical labels
have identical effects. An implementation must compute or verify the diagnostic
values from the candidate fields. Caller-supplied numbers alone do not certify
the connection to those fields. Strict real-valued descent also need not
terminate: the sequence $1,1/2,1/3,\ldots$ strictly decreases indefinitely.

## 5. Examples of information lost by a diagnostic

### Local exactness does not imply global exactness

On a directed triangle take $\omega=(1,0,0)$. Restrict it to each of the two-edge
path subgraphs. Each path is a tree, so each restriction has zero quotient
residual. The restrictions agree on shared edges and assemble into the given
global field, whose residual is one. Compatible local edge values can therefore
form a global field without making that field exact. This example distinguishes
gluing of data from the additional cycle condition for gluing potentials.

### A periodic proposal need not be selected

Cyclically shifting the three coordinates of $(1,0,0)$ produces a period-three
orbit. Every field in that orbit has cycle sum one and the same quotient
residual. With $D=0$ and $X=0$, none of those steps meets the strict selection
rule. Noncommuting transformations likewise need not be distinguished by a
diagnostic: their different outputs may be mapped to the same diagnostic value.

### Equal current diagnostics can separate after a continuation

Let $x=(1,0,0)$ and $y=(-1,0,0)$ on the triangle, again with $D=0$ and $X=0$.
Both have $d=(1,0,0)$. For the translation $T(w)=w+(1,0,0)$,

$$
\Phi(Tx)=2,\qquad \Phi(Ty)=0.
$$

Thus equality of current diagnostics does not permit identification of the two
states if subsequent translations must be represented correctly.

## 6. Continuation-stable equivalence

Let $X$ be any state set, $d:X\to Y$ an observation map and $\mathcal T$ a
declared family of total maps $X\to X$. Write $\mathcal T^*$ for finite
compositions, including the identity. Define

$$
x\sim y\quad\Longleftrightarrow\quad
d(Wx)=d(Wy)\text{ for every }W\in\mathcal T^*.
$$

**Theorem 6.1.** This is the largest equivalence relation contained in
$\ker d$ that is preserved by each map in $\mathcal T$.

**Proof.** Reflexivity, symmetry and transitivity hold pointwise after every
continuation. The identity continuation gives $\sim\,\subseteq\ker d$.
If $x\sim y$ and $T\in\mathcal T$, then every $W\circ T$ is another finite
continuation, so $d(WTx)=d(WTy)$; hence $Tx\sim Ty$.

Let $R\subseteq\ker d$ be an equivalence relation preserved by all admitted
maps. Induction on word length gives $Wx\,R\,Wy$ whenever $x\,R\,y$.
Containment in $\ker d$ gives $d(Wx)=d(Wy)$ for each word, so $R\subseteq\sim$.
This establishes maximality.

The quotient supports well-defined maps $[T]([x])=[Tx]$ and
$\bar d([x])=d(x)$. It is the coarsest state quotient preserving all the
specified finite observations and transformations. If $\ker d$ is already
preserved by every admitted map, it equals $\sim$. At the other extreme, if
$d$ is nonconstant and all total maps are admitted, $\sim$ is equality: any two
distinct states can be sent to two states distinguished by $d$.

These statements are relative to the specified family. They do not provide an
algorithm for computing this relation on an arbitrary infinite state space.

## 7. Finite vector-valued fields

The residual definition extends to a fixed norm $g$ on $\mathbb R^k$:

$$
\Phi_g(\omega)=\min_{f:V\to\mathbb R^k}
\sum_{e\in E}g\bigl(\omega_e-(Bf)_e\bigr).
$$

Finite-dimensionality again gives attainment. Coordinatewise application of
the path-sum argument shows that this residual is zero exactly when the
vector-valued field is exact. Choosing $g=\|\cdot\|_1$ separates the problem
into scalar channels; choosing $g=\|\cdot\|_2$ couples them within each edge.
Neither choice is selected by the scalar quotient construction alone.
The bundled reference solver is scalar; this formula is a mathematical extension,
not a claim that the solver implements every vector-valued norm problem.

Matrix-based proposals need no privileged role in selection. For example, if
$A^T=-A$ and $B^T=-B$, then $[A,B]^T=-[A,B]$. Commutators therefore stay in
the space of real skew-symmetric matrices. A particular generating family
need not generate that entire Lie algebra, and this closure observation imposes
no residual decrease on a proposed field.

## 8. Paths, implementation and formal scope

A list of individually accepted steps need not be an executable trajectory.
Adjacent steps must also satisfy equality of the preceding target state and
following source state. Diagnostic equality at the boundary does not imply
state equality, as the translation example demonstrates.

`code/mod_operator_proposal_core.py` implements exact rational witness checks,
the diagnostic comparison and endpoint checks. Its general graph solver uses
a two-phase simplex over rational numbers and independently checks the resulting
primal–dual equality. The existence of the mathematical optimum does not imply
that every possible input representation or solver implementation is correct;
the witness checker supplies a separate condition on each returned result.

`lean4/Proposal.lean` verifies integer triangle identities, preservation of a
finite path predicate under label erasure, and the continuation-equivalence
properties for arbitrary state and observation types. Its finite path example
uses natural-number before/after values; it is not a mechanization of every
real-valued graph diagnostic or numerical solver. No external formal theorem
names or absent source files are needed for the results cited here.

## 9. Discussion

Diagnostic equality has several distinct uses: defining equal one-step decisions,
assembling compatible edge data, and identifying states under future transformations.
The first does not imply the other two. A selected proposal satisfies the stated
comparison policy; further properties such as feasibility, constraint preservation
and convergence require their own evidence. The continuation relation gives an
exact criterion for state identification relative to a declared transformation
family, without turning that criterion into an unrestricted compression claim.

## References

1. A. Hatcher, *Algebraic Topology*, Cambridge University Press, 2002, Sections
   2.1 and 3.1. [Author-hosted book](https://pi.math.cornell.edu/~hatcher/AT/ATpage.html).
2. S. Boyd and L. Vandenberghe, *Convex Optimization*, Cambridge University Press,
   2004, Chapters 4–5. [Author-hosted book](https://web.stanford.edu/~boyd/cvxbook/).

```

## `atlas/archive/070_pea/150_operator_proposal_layer_for_finite_l1_obstruction_systems/_support/doi_assignment_2026_10_23_23604900/before/operator_proposals.tex`

- original: `atlas/archive/070_pea/150_operator_proposal_layer_for_finite_l1_obstruction_systems/_support/doi_assignment_2026_10_23_23604900/before/operator_proposals.tex`
- sha256: `285d52886de18eb1da16e502e278d5c0007970d0cc7aba032009a045354f7772`
- words: 1851

```tex
% manuscript-sha256: a3de675e09cff8d3b6a580db670dc4c564c0abe5e28d3a2d756392f9b8f8d1e2
% Options for packages loaded elsewhere
\PassOptionsToPackage{unicode}{hyperref}
\PassOptionsToPackage{hyphens}{url}
\documentclass[
]{article}
\usepackage{xcolor}
\usepackage[margin=1in]{geometry}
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
  \setmainfont[]{Times New Roman}
  \setmonofont[]{Consolas}
  \setmathfont[]{Latin Modern Math}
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
\setlength{\emergencystretch}{3em} % prevent overfull lines
\providecommand{\tightlist}{%
  \setlength{\itemsep}{0pt}\setlength{\parskip}{0pt}}
\usepackage{bookmark}
\IfFileExists{xurl.sty}{\usepackage{xurl}}{} % add URL line breaks if available
\urlstyle{same}
\hypersetup{
  hidelinks,
  pdfcreator={LaTeX via pandoc}}

\author{}
\date{}

\allowdisplaybreaks
\begin{document}

\begin{center}
{\LARGE\bfseries Proposal selection and continuation-stable diagnostics on finite graphs\par}
Jeremy H. Carroll\par
2026-10-23\par
Version 2.0.5\par
\end{center}

\subsection{Abstract}\label{abstract}

We separate the generation of candidate edge fields from a decision rule
based on independently computed diagnostics. On a finite connected
graph, distance to the image of the incidence map measures failure of
exactness. A declared face map supplies a closure residual. A
lexicographic comparison of diagnostics, subject to a ratio condition,
defines one proposal-selection policy. Equal diagnostic traces have
equal decisions by construction, but equal current diagnostics need not
remain equal after further proposals. For a declared family of
transformations, we characterize the largest equivalence relation inside
diagnostic equality that is preserved by every finite continuation. We
give explicit cycle examples distinguishing local exactness from global
exactness, and one-step decisions from continuation-stable state
compression. Executable paths additionally require agreement of adjacent
endpoint states. The accompanying exact rational checks and Lean results
are scoped to their stated finite and abstract objects.

\subsection{1. Setting and purpose}\label{setting-and-purpose}

Let \(P=(V,E)\) be a finite directed graph whose underlying undirected
graph is connected. A field \(\omega\in\mathbb R^E\) assigns a real
value to each directed edge. Reversing the orientation of an edge
reverses the sign used in a path sum. The incidence map is

\[
(Bf)_{ij}=f(j)-f(i).
\]

A proposal is a specified map \(T\) taking a field to a candidate field.
The selection rule studied here evaluates the candidate field rather
than the proposal's name or description. This separation is an interface
definition; it does not establish that an arbitrary software system
follows that definition. The graph and convex-optimization foundations
are standard {[}1,2{]}.

\subsection{2. Quotient residuals and cycle
consistency}\label{quotient-residuals-and-cycle-consistency}

Define

\[
\Phi(\omega)=\min_f\|\omega-Bf\|_1.
\]

The minimum is attained: the residual space is affine and closed, and
its intersection with a sufficiently large norm ball is compact.
Potentials need not be unique; fixing one vertex removes the additive
constant but does not in general remove all minimizer nonuniqueness.

For a signed graph cycle \(C\), write
\(\Delta_C(\omega)=\sum_{e\in C}\epsilon_e\omega_e\), where the sign
records agreement with the traversal orientation.

\textbf{Theorem 2.1.} The following are equivalent:

\begin{enumerate}
\def\labelenumi{\arabic{enumi}.}
\tightlist
\item
  \(\Phi(\omega)=0\).
\item
  \(\omega=Bf\) for some potential \(f\).
\item
  \(\Delta_C(\omega)=0\) for every cycle \(C\).
\end{enumerate}

\textbf{Proof.} Attainment makes the first two equivalent. If
\(\omega=Bf\), summing around a cycle telescopes to zero. Conversely
choose a root and define \(f(v)\) as the signed sum along a path from
that root to \(v\). Two such paths differ by a cycle-space element; the
zero-cycle condition makes the sum independent of the path. Applying
this to the endpoints of an edge gives \(Bf=\omega\). Checking a cycle
basis suffices by linearity.

On a tree every field is exact. On a cyclically oriented triangle,

\[
\Phi(\omega)=|\omega_1+\omega_2+\omega_3|.
\]

Every residual has this same signed sum, giving the lower bound by the
triangle inequality. A potential can set two residual coordinates to
zero, attaining it.

For rational data, an exact primal--dual witness consists of a potential
\(f\), residual \(h=\omega-Bf\) and vector \(\varphi\) such that

\[
B^T\varphi=0,\qquad \|\varphi\|_\infty\le1,\qquad
\varphi^T\omega=\|h\|_1.
\]

For any other potential \(a\), dual feasibility gives
\(\varphi^T\omega=\varphi^T(\omega-Ba)\le\|\omega-Ba\|_1\). Thus the
equality certifies optimality without trusting the solver that supplied
the witness. Existence of a witness for every arbitrary numerical input
is a separate solver question.

\subsection{3. Closure residuals and ratio
conventions}\label{closure-residuals-and-ratio-conventions}

When faces are specified, let \(D\) be their signed edge-to-face map and
require \(DB=0\). For any minimizing residual \(h=\omega-Bf^*\),

\[
\Gamma(\omega)=\|Dh\|_1=\|D\omega\|_1
\le\|D\|_{1\to1}\Phi(\omega).
\]

The equality follows from \(DB=0\); the inequality is the induced norm
bound. Closure is therefore independent of the chosen minimizer. Without
faces one may use a zero-dimensional target and \(D=0\), giving
\(\Gamma=0\) by explicit convention; no additional face information is
thereby recovered.

For \(\Phi>0\) the exact ratio is \(\Gamma/\Phi\). A numerical policy
can instead define, for \(\epsilon\ge0\),

\[
R_\epsilon=
\begin{cases}
\Gamma/\Phi,&\Phi>\epsilon,\\
0,&\Phi\le\epsilon\ \text{and}\ \Gamma\le\epsilon,\\
+\infty,&\Phi\le\epsilon<\Gamma.
\end{cases}
\]

The infinity value marks rejection under the policy; it is not an
infinite geometric curvature. With \(\Phi=1/4000\), \(\Gamma=1/2000\)
and \(\epsilon=1/1000\), the policy ratio is zero while the exact ratio
is two. Passing a ceiling on \(R_\epsilon\) consequently does not
establish the same ceiling on the exact ratio.

\subsection{4. Decisions based on diagnostic
traces}\label{decisions-based-on-diagnostic-traces}

Let \(d(\omega)=(\Phi(\omega),\Gamma(\omega),X(\omega))\), where \(X\)
is a declared auxiliary function. If it depends on a selected minimizing
residual, the selection convention is part of the definition of \(d\).
If no such function has been independently specified, setting \(X=0\)
supplies no extra information.

One exact policy accepts \(\omega\to\omega'\) when
\(R_\epsilon(\omega')\le R_{\max}\) is finite and the triple
\(d(\omega')\) is strictly lexicographically smaller than \(d(\omega)\).
This means a decrease of the first coordinate, or a tie there and a
decrease of the second, or ties in both and a decrease of the third.

\textbf{Proposition 4.1.} Two proposals with the same before/after
diagnostics and the same ratio-test value receive the same decision
under this policy.

\textbf{Proof.} The decision is the stated function of those values. The
proposal label is not an argument of that function.

This is a property of the specified interface, not a claim that
identical labels have identical effects. An implementation must compute
or verify the diagnostic values from the candidate fields.
Caller-supplied numbers alone do not certify the connection to those
fields. Strict real-valued descent also need not terminate: the sequence
\(1,1/2,1/3,\ldots\) strictly decreases indefinitely.

\subsection{5. Examples of information lost by a
diagnostic}\label{examples-of-information-lost-by-a-diagnostic}

\subsubsection{Local exactness does not imply global
exactness}\label{local-exactness-does-not-imply-global-exactness}

On a directed triangle take \(\omega=(1,0,0)\). Restrict it to each of
the two-edge path subgraphs. Each path is a tree, so each restriction
has zero quotient residual. The restrictions agree on shared edges and
assemble into the given global field, whose residual is one. Compatible
local edge values can therefore form a global field without making that
field exact. This example distinguishes gluing of data from the
additional cycle condition for gluing potentials.

\subsubsection{A periodic proposal need not be
selected}\label{a-periodic-proposal-need-not-be-selected}

Cyclically shifting the three coordinates of \((1,0,0)\) produces a
period-three orbit. Every field in that orbit has cycle sum one and the
same quotient residual. With \(D=0\) and \(X=0\), none of those steps
meets the strict selection rule. Noncommuting transformations likewise
need not be distinguished by a diagnostic: their different outputs may
be mapped to the same diagnostic value.

\subsubsection{Equal current diagnostics can separate after a
continuation}\label{equal-current-diagnostics-can-separate-after-a-continuation}

Let \(x=(1,0,0)\) and \(y=(-1,0,0)\) on the triangle, again with \(D=0\)
and \(X=0\). Both have \(d=(1,0,0)\). For the translation
\(T(w)=w+(1,0,0)\),

\[
\Phi(Tx)=2,\qquad \Phi(Ty)=0.
\]

Thus equality of current diagnostics does not permit identification of
the two states if subsequent translations must be represented correctly.

\subsection{6. Continuation-stable
equivalence}\label{continuation-stable-equivalence}

Let \(X\) be any state set, \(d:X\to Y\) an observation map and
\(\mathcal T\) a declared family of total maps \(X\to X\). Write
\(\mathcal T^*\) for finite compositions, including the identity. Define

\[
x\sim y\quad\Longleftrightarrow\quad
d(Wx)=d(Wy)\text{ for every }W\in\mathcal T^*.
\]

\textbf{Theorem 6.1.} This is the largest equivalence relation contained
in \(\ker d\) that is preserved by each map in \(\mathcal T\).

\textbf{Proof.} Reflexivity, symmetry and transitivity hold pointwise
after every continuation. The identity continuation gives
\(\sim\,\subseteq\ker d\). If \(x\sim y\) and \(T\in\mathcal T\), then
every \(W\circ T\) is another finite continuation, so \(d(WTx)=d(WTy)\);
hence \(Tx\sim Ty\).

Let \(R\subseteq\ker d\) be an equivalence relation preserved by all
admitted maps. Induction on word length gives \(Wx\,R\,Wy\) whenever
\(x\,R\,y\). Containment in \(\ker d\) gives \(d(Wx)=d(Wy)\) for each
word, so \(R\subseteq\sim\). This establishes maximality.

The quotient supports well-defined maps \([T]([x])=[Tx]\) and
\(\bar d([x])=d(x)\). It is the coarsest state quotient preserving all
the specified finite observations and transformations. If \(\ker d\) is
already preserved by every admitted map, it equals \(\sim\). At the
other extreme, if \(d\) is nonconstant and all total maps are admitted,
\(\sim\) is equality: any two distinct states can be sent to two states
distinguished by \(d\).

These statements are relative to the specified family. They do not
provide an algorithm for computing this relation on an arbitrary
infinite state space.

\subsection{7. Finite vector-valued
fields}\label{finite-vector-valued-fields}

The residual definition extends to a fixed norm \(g\) on
\(\mathbb R^k\):

\[
\Phi_g(\omega)=\min_{f:V\to\mathbb R^k}
\sum_{e\in E}g\bigl(\omega_e-(Bf)_e\bigr).
\]

Finite-dimensionality again gives attainment. Coordinatewise application
of the path-sum argument shows that this residual is zero exactly when
the vector-valued field is exact. Choosing \(g=\|\cdot\|_1\) separates
the problem into scalar channels; choosing \(g=\|\cdot\|_2\) couples
them within each edge. Neither choice is selected by the scalar quotient
construction alone. The bundled reference solver is scalar; this formula
is a mathematical extension, not a claim that the solver implements
every vector-valued norm problem.

Matrix-based proposals need no privileged role in selection. For
example, if \(A^T=-A\) and \(B^T=-B\), then \([A,B]^T=-[A,B]\).
Commutators therefore stay in the space of real skew-symmetric matrices.
A particular generating family need not generate that entire Lie
algebra, and this closure observation imposes no residual decrease on a
proposed field.

\subsection{8. Paths, implementation and formal
scope}\label{paths-implementation-and-formal-scope}

A list of individually accepted steps need not be an executable
trajectory. Adjacent steps must also satisfy equality of the preceding
target state and following source state. Diagnostic equality at the
boundary does not imply state equality, as the translation example
demonstrates.

\nolinkurl{code/mod_operator_proposal_core.py} implements exact rational
witness checks, the diagnostic comparison and endpoint checks. Its
general graph solver uses a two-phase simplex over rational numbers and
independently checks the resulting primal--dual equality. The existence
of the mathematical optimum does not imply that every possible input
representation or solver implementation is correct; the witness checker
supplies a separate condition on each returned result.

\nolinkurl{lean4/Proposal.lean} verifies integer triangle identities,
preservation of a finite path predicate under label erasure, and the
continuation-equivalence properties for arbitrary state and observation
types. Its finite path example uses natural-number before/after values;
it is not a mechanization of every real-valued graph diagnostic or
numerical solver. No external formal theorem names or absent source
files are needed for the results cited here.

\subsection{9. Discussion}\label{discussion}

Diagnostic equality has several distinct uses: defining equal one-step
decisions, assembling compatible edge data, and identifying states under
future transformations. The first does not imply the other two. A
selected proposal satisfies the stated comparison policy; further
properties such as feasibility, constraint preservation and convergence
require their own evidence. The continuation relation gives an exact
criterion for state identification relative to a declared transformation
family, without turning that criterion into an unrestricted compression
claim.

\subsection{References}\label{references}

\begin{enumerate}
\def\labelenumi{\arabic{enumi}.}
\tightlist
\item
  A. Hatcher, \emph{Algebraic Topology}, Cambridge University Press,
  2002, Sections 2.1 and 3.1.
  \href{https://pi.math.cornell.edu/~hatcher/AT/ATpage.html}{Author-hosted
  book}.
\item
  S. Boyd and L. Vandenberghe, \emph{Convex Optimization}, Cambridge
  University Press, 2004, Chapters 4--5.
  \href{https://web.stanford.edu/~boyd/cvxbook/}{Author-hosted book}.
\end{enumerate}

\end{document}

```

## `atlas/archive/070_pea/150_operator_proposal_layer_for_finite_l1_obstruction_systems/_support/doi_assignment_2026_10_23_23604900/before/operator_proposals.zip.sha256`

- original: `atlas/archive/070_pea/150_operator_proposal_layer_for_finite_l1_obstruction_systems/_support/doi_assignment_2026_10_23_23604900/before/operator_proposals.zip.sha256`
- sha256: `1d8d79791835bd901665e2294fa5b4da5327c4c5e8140401456dce6123ec2b64`
- words: 2

```text
d621423af5560be99320c0a02d311882c8209141b624f2dc976688dd135ea04b  operator_proposals.zip

```

## `atlas/archive/070_pea/150_operator_proposal_layer_for_finite_l1_obstruction_systems/_support/doi_assignment_2026_10_23_23604900/before/README.md`

- original: `atlas/archive/070_pea/150_operator_proposal_layer_for_finite_l1_obstruction_systems/_support/doi_assignment_2026_10_23_23604900/before/README.md`
- sha256: `1f6308d7e26518db0da6366e05d46cd6d5c8ed014502319774f5c39cfab4be58`
- words: 231

```markdown
# Proposal selection and continuation-stable diagnostics on finite graphs

Jeremy H. Carroll. Version 2.0.5, 2026-10-23.

Read [operator_proposals.md](operator_proposals.md) or `operator_proposals.pdf`. The archive is `operator_proposals.zip` and its
checksum sidecar is `operator_proposals.zip.sha256`. This is a prepared revision; no new
publication or DOI is claimed.

The scalar graph solver uses exact rational witnesses. The vector-valued extension is mathematical, not a generic numerical implementation. Label erasure for one-step decisions does not imply stable state compression under arbitrary continuations.

## Reproduction

``​`text
python -m pip install ".[dev]"
python -m pytest code/tests -p no:cacheprovider --runxfail
python verify_deposit.py --lean --require-archive
``​`

See [the quick start](docs/quick_start.md), [description](docs/descriptions.md)
and [references](docs/references.md). The two checksum manifests cover the
complete payload. Archive verification checks the complete deterministic ZIP,
its member bytes and its external SHA-256 sidecar.

## Licenses

| Material | License |
| --- | --- |
| Manuscript, renders and documentation | CC-BY-4.0, see LICENSE |
| Software, tests and Lean sources | Apache-2.0, see LICENSE-CODE |

Previous sources and identifiers are retained under `_support/history/` in the
research checkout. That directory is excluded from the new public archive.
It is not a dependency of the extracted package.

## Version lineage

The previous record is [10.5281/zenodo.20213064](https://doi.org/10.5281/zenodo.20213064), under concept
DOI [10.5281/zenodo.20213063](https://doi.org/10.5281/zenodo.20213063). These identifiers were checked
against DataCite on 2026-10-23. The prepared revision has no assigned version DOI.

For an extracted download whose ZIP remains in its parent directory, use
`python verify_deposit.py --lean --archive ../operator_proposals.zip`.

```

## `atlas/archive/070_pea/150_operator_proposal_layer_for_finite_l1_obstruction_systems/_support/doi_assignment_2026_10_23_23604900/before/release_identity.json`

- original: `atlas/archive/070_pea/150_operator_proposal_layer_for_finite_l1_obstruction_systems/_support/doi_assignment_2026_10_23_23604900/before/release_identity.json`
- sha256: `9c22f41991103d6096d14cd7f1d1122571fda1226de36842725d2cf29fa53d0a`
- words: 60

```json
{
  "title": "Proposal selection and continuation-stable diagnostics on finite graphs",
  "version": "2.0.5",
  "publication_date": "2026-10-23",
  "manuscript": "operator_proposals.md",
  "archive": "operator_proposals.zip",
  "creators": [
    {
      "name": "Carroll, Jeremy H."
    }
  ],
  "upload_type": "publication",
  "publication_type": "preprint",
  "component_licenses": {
    "text": "CC-BY-4.0",
    "software": "Apache-2.0"
  },
  "doi": null,
  "concept_doi": "10.5281/zenodo.20213063",
  "status": "prepared_revision",
  "external_deposit_performed": false,
  "prior_record_verification": {
    "record_doi": "10.5281/zenodo.20213064",
    "concept_doi": "10.5281/zenodo.20213063",
    "source": "https://api.datacite.org/dois/10.5281/zenodo.20213064",
    "verified_on": "2026-10-16"
  },
  "source_baseline_commit": "a93efbd5f432bc91f88e27d85c1ad99436147b52"
}

```

## `atlas/archive/070_pea/150_operator_proposal_layer_for_finite_l1_obstruction_systems/_support/doi_assignment_2026_10_23_23604900/before/render_binding.json`

- original: `atlas/archive/070_pea/150_operator_proposal_layer_for_finite_l1_obstruction_systems/_support/doi_assignment_2026_10_23_23604900/before/render_binding.json`
- sha256: `bd228d3a3010236694a423f184f0992141c9e591b1c703a81ee681da140ca071`
- words: 39

```json
{
  "source": "operator_proposals.md",
  "tex": "operator_proposals.tex",
  "pdf": "operator_proposals.pdf",
  "sha256": {
    "operator_proposals.md": "a3de675e09cff8d3b6a580db670dc4c564c0abe5e28d3a2d756392f9b8f8d1e2",
    "operator_proposals.tex": "285d52886de18eb1da16e502e278d5c0007970d0cc7aba032009a045354f7772",
    "operator_proposals.pdf": "bcf7d3f098c1a2796a056039de059f98398f40e0c26db6916e83ad69b928651d",
    "scripts/build_pdf.py": "aa00afe11bd6b92e5b396b0212eca00ab1925d8fea456051c41dd9d673bac484",
    "scripts/paper_code_wrap.lua": "49aa40211133c471072887d6b4d86b20456af19c69af1e9c41e336041fd8d051"
  },
  "pages": 4,
  "missing_glyphs": 0,
  "overfull_hbox_gt_10pt": 0,
  "pandoc": "pandoc 3.7.0.2",
  "xelatex": "MiKTeX-XeTeX 4.16 (MiKTeX 25.12)",
  "passes": 3,
  "formal_replay": "NOT_PERFORMED"
}

```

## `atlas/archive/070_pea/150_operator_proposal_layer_for_finite_l1_obstruction_systems/_support/doi_assignment_2026_10_23_23604900/before/SHA256SUMS`

- original: `atlas/archive/070_pea/150_operator_proposal_layer_for_finite_l1_obstruction_systems/_support/doi_assignment_2026_10_23_23604900/before/SHA256SUMS`
- sha256: `eef1ba4d63c7376f962a0aab37403ff26f9b5fdd6d4bb375d13423c205044460`
- words: 72

```text
9e5f1b3c610b9c2da5c313bf81d577a7d1acec686bdb0384edefa6df0f90cd94  LICENSE
dd34e7cd31897051ac37dc4f90708b1f120c778c6261c057122a47c9c050f338  LICENSE-CODE
ab83188fa32fea048bad9d31d36ab61afc1174300401142b3ab789051c5265cf  MANIFEST.sha256
1f6308d7e26518db0da6366e05d46cd6d5c8ed014502319774f5c39cfab4be58  README.md
c109aca88bc747b8578442a644adbdb6378a2bf8f42a95c14840535494898892  code/deposit_paths.py
a033347ef4c4a8c8c1c0d3a8f29c1e835a5a13881b9d0051bd0093dfbcd67b27  code/mod_operator_proposal_core.py
2955b67ebdd6a894482f8bf3b0c7583add42e31131ab3ca20794d6670074ad0e  code/tests/__init__.py
fc2844d7eea033f0ec345a8f54c59fde2c56b2fe0d0f157298d5ab7495e6a412  code/tests/test_operator_proposal.py
f5269d15270e9ddd44d9bd774d144e8dee62988b0e9308327c2e93facc410c05  code/tests/test_release_envelope.py
e70fc525d6e13f7194d18f2a48295c1232e40524384c979f232acd61c38c1c58  code/tests/test_self_loop_incidence.py
d787d252598520a6b991aee740d9d6b95143d82d977fd12dd5927b11d76d704e  docs/descriptions.md
ea3b60f98f9a6704b2631a67dc77b2dc778ae771cdcca3b1d1acf795ae06fbd7  docs/keywords.md
da1328d212897396e54c82ef3acb7304484555e3048bca170811b873ada6b2f6  docs/quick_start.md
b48b5ff2990c7d9f7521106d8e087f3f418a80504d3274bf2ff22209eda5d6e1  docs/references.md
0ec993ae5678fdd07a5c3cdecec055a1cef79ae553a59d8666130b4be22bfde0  lean4/Census.lean
cc3cef35e1133abd161489354d3c4043111268abaa1bfbb4afac8c27719e620a  lean4/Proposal.lean
26ff6c05ea48cbae9a85e9879b0111380aca932e1a642ab92d3bf8db4688bda5  lean4/axiom_binding.json
4f785f5cff55caff44e1e73594fd3605bc6a3c3b577d842616da7d3a44e94d4e  lean4/axiom_report.txt
20ac583ce8770897d32ffa101872badf1861cda0046cf7238eb68268f053ddb4  lean4/lake-manifest.json
9bb23b83602b34f1e696612e2f41e28a55ab75cdf4969e94361760e25f1a3879  lean4/lakefile.lean
ca5f1f601d34c49079e38d7e7041eb0f2a9c227fbc1df0f404820069a052330c  lean4/lean-toolchain
a3de675e09cff8d3b6a580db670dc4c564c0abe5e28d3a2d756392f9b8f8d1e2  operator_proposals.md
bcf7d3f098c1a2796a056039de059f98398f40e0c26db6916e83ad69b928651d  operator_proposals.pdf
285d52886de18eb1da16e502e278d5c0007970d0cc7aba032009a045354f7772  operator_proposals.tex
96fa1a3e83514693e61984ee9812bb1151f8f008b713ef1307e5d704c8d90fd3  operator_proposals_change_log.md
30758169d0e794dd3c9f655184f056d669cf7b52d092adc053831c9045292656  pyproject.toml
9c22f41991103d6096d14cd7f1d1122571fda1226de36842725d2cf29fa53d0a  release_identity.json
bd228d3a3010236694a423f184f0992141c9e591b1c703a81ee681da140ca071  render_binding.json
aa00afe11bd6b92e5b396b0212eca00ab1925d8fea456051c41dd9d673bac484  scripts/build_pdf.py
49aa40211133c471072887d6b4d86b20456af19c69af1e9c41e336041fd8d051  scripts/paper_code_wrap.lua
25de4c9ab9ec80a19ee7d3ab346b5b1db086647c9788d6518b36925edf35aab5  scripts/regen_sha256sums.py
850f89d29c8b4aab8bb1267487b3eef777bb7444197563bcd34e79e8269bfa8e  tools/rebuild_release.py
d28818649897af1e24e5e12325941e40a7373b772224b2eb492e3ab91e5bba7f  tools/replay_lean_axiom_census.py
a8d0c1f9be1a04f95e4efdb373ad3daa17d34c1547de1a942d5dc4edb6a01425  tools/validate_release.py
afc753f532e0a780c097944cbf5057680b78b4d2d199d1e51e4c05b0858644e5  verify_deposit.py
a0f2eb0972372cb8b826577d918b569927658312bfd18dd166f63b6521fb5495  zenodo_metadata.json

```

## `atlas/archive/070_pea/150_operator_proposal_layer_for_finite_l1_obstruction_systems/_support/doi_assignment_2026_10_23_23604900/before/zenodo_metadata.json`

- original: `atlas/archive/070_pea/150_operator_proposal_layer_for_finite_l1_obstruction_systems/_support/doi_assignment_2026_10_23_23604900/before/zenodo_metadata.json`
- sha256: `a0f2eb0972372cb8b826577d918b569927658312bfd18dd166f63b6521fb5495`
- words: 268

```json
{
  "title": "Proposal selection and continuation-stable diagnostics on finite graphs",
  "upload_type": "publication",
  "publication_type": "preprint",
  "creators": [
    {
      "name": "Carroll, Jeremy H."
    }
  ],
  "publication_date": "2026-10-23",
  "version": "2.0.5",
  "language": "eng",
  "access_right": "open",
  "license": "cc-by-4.0",
  "description": "We separate the generation of candidate edge fields from a decision rule based\non independently computed diagnostics. On a finite connected graph, distance\nto the image of the incidence map measures failure of exactness. A declared\nface map supplies a closure residual. A lexicographic comparison of diagnostics,\nsubject to a ratio condition, defines one proposal-selection policy. Equal\ndiagnostic traces have equal decisions by construction, but equal current\ndiagnostics need not remain equal after further proposals. For a declared\nfamily of transformations, we characterize the largest equivalence relation\ninside diagnostic equality that is preserved by every finite continuation.\nWe give explicit cycle examples distinguishing local exactness from global\nexactness, and one-step decisions from continuation-stable state compression.\nExecutable paths additionally require agreement of adjacent endpoint states.\nThe accompanying exact rational checks and Lean results are scoped to their\nstated finite and abstract objects.\n\nThe scalar graph solver uses exact rational witnesses. The vector-valued extension is mathematical, not a generic numerical implementation. Label erasure for one-step decisions does not imply stable state compression under arbitrary continuations.",
  "keywords": [
    "finite graphs",
    "primal-dual witness",
    "diagnostic equivalence",
    "continuation-stable quotient"
  ],
  "notes": "Manuscript and documentation: CC-BY-4.0. Software and tests: Apache-2.0. Prepared revision; not an assertion of a new deposit or DOI.",
  "related_identifiers": [
    {
      "identifier": "https://pi.math.cornell.edu/~hatcher/AT/ATpage.html",
      "relation": "cites",
      "resource_type": "publication-book",
      "scheme": "url"
    },
    {
      "identifier": "https://web.stanford.edu/~boyd/cvxbook/",
      "relation": "cites",
      "resource_type": "publication-book",
      "scheme": "url"
    },
    {
      "identifier": "10.5281/zenodo.20213063",
      "relation": "isVersionOf",
      "resource_type": "publication-preprint",
      "scheme": "doi"
    },
    {
      "identifier": "10.5281/zenodo.20213064",
      "relation": "isNewVersionOf",
      "resource_type": "publication-preprint",
      "scheme": "doi"
    }
  ]
}

```

## `atlas/archive/070_pea/150_operator_proposal_layer_for_finite_l1_obstruction_systems/_support/doi_assignment_2026_10_23_23604900/before/docs/descriptions.md`

- original: `atlas/archive/070_pea/150_operator_proposal_layer_for_finite_l1_obstruction_systems/_support/doi_assignment_2026_10_23_23604900/before/docs/descriptions.md`
- sha256: `d787d252598520a6b991aee740d9d6b95143d82d977fd12dd5927b11d76d704e`
- words: 377

```markdown
# Proposal selection and continuation-stable diagnostics on finite graphs

Subtitle: A finite mathematical construction with explicit evidence boundaries

## Abstract

We separate the generation of candidate edge fields from a decision rule based
on independently computed diagnostics. On a finite connected graph, distance
to the image of the incidence map measures failure of exactness. A declared
face map supplies a closure residual. A lexicographic comparison of diagnostics,
subject to a ratio condition, defines one proposal-selection policy. Equal
diagnostic traces have equal decisions by construction, but equal current
diagnostics need not remain equal after further proposals. For a declared
family of transformations, we characterize the largest equivalence relation
inside diagnostic equality that is preserved by every finite continuation.
We give explicit cycle examples distinguishing local exactness from global
exactness, and one-step decisions from continuation-stable state compression.
Executable paths additionally require agreement of adjacent endpoint states.
The accompanying exact rational checks and Lean results are scoped to their
stated finite and abstract objects.

## Why This Matters

The paper distinguishes what its diagnostic inequalities measure from stronger
claims that do not follow. Explicit definitions and counterexamples make the
selection policy and its limits inspectable.

## Core Theorems

The numbered propositions and proofs in the manuscript state their domains and
hypotheses. The revision separates quotient residuals, input norms, discrete
formal lemmas and numerical evaluations rather than treating them as equivalent.

## Formal Verification and Computational Artifacts

The package includes source code, tests, a pinned standalone Lean project, an
explicit declaration census and source-bound rendered files. The quick start
gives commands for replay. Each formal result retains the scope described in the
manuscript; test outcomes do not supply a theorem beyond that scope.

## Scope Boundaries and Non-Claims

The scalar graph solver uses exact rational witnesses. The vector-valued extension is mathematical, not a generic numerical implementation. Label erasure for one-step decisions does not imply stable state compression under arbitrary continuations.

## Reproduction

See [quick_start.md](quick_start.md) for installation, tests, the Lean census,
rendering and independent archive checks. The manuscript and documentation use
CC-BY-4.0; software and tests use Apache-2.0.

## Related Identifiers and Citations

Verified scholarly sources are listed in [references.md](references.md).
The new revision has no assigned DOI. The previous record is [10.5281/zenodo.20213064](https://doi.org/10.5281/zenodo.20213064); its verified parent is [10.5281/zenodo.20213063](https://doi.org/10.5281/zenodo.20213063). The metadata records these version relationships.

```

## `atlas/archive/070_pea/150_operator_proposal_layer_for_finite_l1_obstruction_systems/_support/doi_assignment_2026_10_23_23604900/before/docs/quick_start.md`

- original: `atlas/archive/070_pea/150_operator_proposal_layer_for_finite_l1_obstruction_systems/_support/doi_assignment_2026_10_23_23604900/before/docs/quick_start.md`
- sha256: `da1328d212897396e54c82ef3acb7304484555e3048bca170811b873ada6b2f6`
- words: 168

```markdown
# Reproduction

This is a prepared revision, version 2.0.5, dated 2026-10-23. No new deposit or
DOI assignment is implied. Keep `operator_proposals.zip` and its `.sha256` sidecar in the same download
directory, extract the ZIP there, and enter the extracted package folder.

Use Python 3.12 or later with the dependencies in `pyproject.toml`:

``​`text
python -m pip install ".[dev]"
python -m pytest code/tests -p no:cacheprovider --runxfail
python verify_deposit.py --lean --archive ../operator_proposals.zip
``​`

Lean is pinned in `lean4/lean-toolchain` and has no external package dependency.
Run `python tools/replay_lean_axiom_census.py --check` to replay the declaration
census. The checker compares the requested names, allowed axioms and source
hashes; it does not turn discrete lemmas into unproved real-valued statements.

Rendering requires Pandoc, XeLaTeX, Times New Roman, Consolas and Latin Modern
Math. Run `python scripts/build_pdf.py` from the package root. A source edit
invalidates its render binding and checksum manifests. After all validation,
`python tools/rebuild_release.py` refreshes the archive; use `--check` for
read-only envelope verification. Tests and builds write only excluded caches
and scratch outputs. Checksum agreement establishes byte identity.

```
