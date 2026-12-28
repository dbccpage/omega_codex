# Linear projection core — proposer / adversary / decider notes (Slice A)

## Proposer claims (as staged)

1. Fixed-$P$ linear core: invariance $\iff$ commutation $\iff$ vanishing
   leakage; Gram $PHQHP=BB^*\succeq0$, $\|BB^*\|=\ell^2$ (op, largest
   squared singular value), $\operatorname{tr}(BB^*)=\ell_{\mathrm{HS}}^2$
   (sum); $D(t)$ second order with sharp constant $\ell^2/2$ (op),
   $\ell_{\mathrm{HS}}^2/2$ (trace), HS upper $\ell\ell_{\mathrm{HS}}/2$
   not leading term; repeated projection $\ell^2t^2/(2n)$ sharp
   ($n\ge1$); tensor operator leakage adds in quadrature (nonzero
   factors), HS leakage rank-weighted.
2. Descent is always a kernel condition, with the condition depending on
   structure (observable / dynamics / partial / graded / algebra).
3. Joint-report descent = intersection of kernels; shortest separating
   family is set-cover, greedy fails.

## Adversary attacks and outcomes

- **"$\|[P,H]\|=0$ from $PHQ=QHP$ is circular / blocks live in different
  spaces."** Attack correct as a proof obligation, resolved: $PHQ=P(PHQ)Q$,
  $QHP=Q(QHP)P$, equality forces both zero; Lean proves commutation
  equivalence directly without that route. *Decider: claim stands, proof
  obligation discharged.*
- **"Second-order $D(t)$ contradicts the paper's first-order defect."**
  No: different defects (projected propagator vs correlation defect),
  fixed vs moving projector. Staged text fences constant transfer
  explicitly (LPC-8). *Decider: clarification required and present; any
  coordinator merge that drops the fence reintroduces the error.*
- **"Upper bound $\ell^2t^2/2$ must be lossy; Taylor remainder is
  $O(t^3h^3)$."** Adversary wrong on the upper bound: double-integral
  representation gives $\ell^2t^2/2$ exactly, saturated by $H=X$.
  Adversary right that the $t^3$ remainder bound $\ell^2h/2$ is not
  attained on $H=[[1,1],[1,0]]$ (exact $1/3$ vs bound $>4/5$; sharper
  form $\ell^2(\|A\|+\|C\|+h)/6$). *Decider: leading constant sharp;
  remainder bound not attained in that example, but global optimal
  remainder constant OPEN — do not restate as "constant not sharp" in
  the optimality sense.*
- **"Lower bounds should hold for all $t$."** Refuted: $D(2\pi)=0$,
  $\ell=1$; repeated projection defect $0$ at $t=n\pi$, $n$ even.
  *Decider: lower bounds short-time only, as staged.*
- **"HS bound $\ell\ell_{\mathrm{HS}}t^2/2$ is the leading term."**
  Refuted when $B$ has distinct nonzero singular values
  ($\|BB^*\|_{\mathrm{HS}}<\ell\ell_{\mathrm{HS}}$). *Decider: staged as
  upper bound only.*
- **"Descent needs choice / section is cheating."** Lean statements take
  the section as explicit data; quotient form is choice-free; finite cases
  constructive. Uniqueness only on $\operatorname{im}q$; $Z=\varnothing$
  edge case stated. *Decider: fence stands; do not restate as
  choice-free descent to $Y$.*
- **"Partial dynamics: value condition alone suffices."** Refuted by
  domain-unsaturated counterexample; conditions independent, both in Lean
  iff. *Decider: both conditions required.*
- **"Greedy shortest separating family."** Refuted by exact $A,B,C$
  counterexample (greedy 3, optimum 2). *Decider: exact search only; no
  approximation guarantee claimed.*
- **"Tensor formula for interacting $H$."** Refuted in scope: factor
  formulas only for sum/product $H$; interacting case is main-text regime.
  *Decider: fence stands.*
- **"Tensor quadrature $\ell^2=\ell_1^2+\ell_2^2$ unconditionally."**
  Refuted at the edge: $P_1=0 \Rightarrow P=0, \ell=0$ even if
  $\ell_2>0$ (exact Python witness). *Decider: operator formula requires
  $P_1,P_2$ nonzero; $BB^*$/HS rank-weighted formulae survive the edge.
  Product-state additivity needs unit $\psi_i\in\operatorname{ran}P_i$.*
- **"Operator and HS leakage are the same number / $\min(2,\cdot)$ cap
  transfers."** Refuted: singular values $1,\tfrac12$ give
  $\ell^2=1$, $\ell_{\mathrm{HS}}^2=5/4$, $\|BB^*\|_{\mathrm{HS}}^2=17/16$
  (exact); $\min(2,\cdot)$ is operator-only. *Decider: norm named at
  every bound; no HS lower bound in $\ell\ell_{\mathrm{HS}}$.*
- **Evidence inflation check.** Analytic bounds (exponential, norms) are
  written proofs + exact coefficient/sharpness checks, NOT Lean theorems.
  Lean proves algebra + descent + concrete Gram/HS-sum witness only;
  Gram positivity, $\|BB^*\|=\ell^2$, $\operatorname{tr}=\ell_{\mathrm{HS}}^2$,
  sharpness limits, repeated/tensor norm formulae are written analytic
  facts with exact Python coefficient/example checks (710 checks, no
  vacuous/slack checks). ANA-666 joint law cited from local
  mirror, not recompiled. External `fm/lean/External` libraries not
  fetched in this slice; no attribution/license inference from names.
  *Decider: ledger evidence classes as staged; coordinator must not
  upgrade LPC-2/4/5 to "mechanized".*

## Open / residual

- Optimal $t^3$ remainder constant for $D(t)$ (in terms of $\ell,h$, or
  sharper invariants $\|A\|,\|C\|$).
- Lean mechanization of analytic bounds (needs exponential/norm library;
  would import Mathlib — owner decision, existing lean4/ mixes Mathlib and
  Std modules).
- Infinite-dimensional / unbounded $H$; moving projector $P_e(t)$ version
  with $D\Pi$ terms (main-text territory).
- External-library harvest and attribution (other slices / coordinator).
