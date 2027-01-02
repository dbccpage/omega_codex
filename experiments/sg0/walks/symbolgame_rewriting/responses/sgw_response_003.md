# SGW-003 · OpenRouter proposal

Model `tencent/hy4.1-flash` · finish `stop` · `19211` tokens · cost `$0.0042659672`.

Independent controls were not run by the model dispatch.

## Result

**Execution separation.** No repository fixture, reviewer-owned parser, independent evaluator, or Lean HostFixtures run has been executed or loaded here. The only checks executed are the self-contained exact Fraction/rational arithmetic shown below.

**Proposed calibration for G0:**

| Control | Normalized directed edges | Replay state \(x\) | Exact defect / gap | Expected terminal |
|---|---:|---:|---:|---|
| Path | \(0\to1,\;1\to2\) | unique feasible circulation \(x=(0/1,0/1)\) | defect \(0/1\), gap \(0/1\) | **solved** |
| Unit directed triangle with unit circulation | \(0\to1,\;1\to2,\;2\to0\) | \(x=(1/1,1/1,1/1)\) | defect \(3/1\), gap \(0/1\) | **obstructed**, defect \(3/1\) |
| Zero triangle circulation, uncertified initial state | \(0\to1,\;1\to2,\;2\to0\) | \(x=(0/1,0/1,0/1)\) | feasible, primal value \(0/1\), optimal upper bound \(3/1\), gap \(3/1\) | **open** |

**Proposed terminal rule:**

- **solved**: exact defect is \(0/1\) and the replay state has zero primal-dual gap.
- **obstructed**: exact defect is positive and the replay state has zero primal-dual gap certifying that defect.
- **open**: state is feasible/parsable but has nonzero primal-dual gap, hence is not a terminal solved or terminal obstructed certificate.

Any evaluator output that labels path non-solved, unit triangle non-obstructed/defect \(\ne 3/1\), or zero-triangle state solved/obstructed with gap \(0/1\) is **CONTROL_FAILURE**.

---

## Exact contract

This is the exact interpretation under which I propose the controls be adjudicated. The reviewer-owned evaluator must recompute everything independently from the frozen source, not from candidate-host output.

1. **Rational parser semantics**
   - All numerical data are exact `Fraction` rationals.
   - Accepted scalar forms for these controls: integers and exact rational strings \(p/q\) with \(q\neq0\), normalized to reduced `Fraction`.
   - No binary floats, tolerances, `NaN`, `Inf`, or rounded decimals may decide classification.
   - Mismatched vector length is a parse failure.
   - A bare section `(0,1,2)` is ambiguous unless the frozen schema explicitly marks path versus closed triangle. Under my proposed control encoding:
     - path section `(0,1,2)` means directed edges \([0\to1,\;1\to2]\);
     - closed triangle section `(0,1,2)` means directed edges \([0\to1,\;1\to2,\;2\to0]\).
   - If the parser cannot distinguish these from raw input, it must reject or require an explicit edge list/closed flag; it must not guess.

2. **Directed incidence convention**
   - For a directed edge \(e=(u\to v)\), column \(B_{\cdot,e}\) has
     \[
     B_{u,e}=-1,\qquad B_{v,e}=+1,
     \]
     and all other entries \(0\).
   - Thus \(d=Bx\) is exact net inflow at each vertex. Circulation feasibility means \(d=0\) exactly in `Fraction`.
   - The opposite sign convention would flip the sign of \(d\), but not zero/nonzero feasibility or these scalar defect/gap values; the evaluator must report its convention.

3. **Original primal problem for these controls**
   - Vertex demands \(b_v=0/1\).
   - Lower bounds \(l_e=0/1\), upper bounds \(u_e=1/1\), defect/cost coefficients \(c_e=1/1\).
   - Primal:
     \[
     \max\; c^{T}x
     \quad\text{s.t.}\quad
     Bx=0,\quad l\le x\le u.
     \]
   - The defect optimum is \(D^\ast=c^{T}x^\ast\).

4. **Dual bounds and gap**
   - Let \(p_v\) be dual equality multipliers and \(z_e\ge0\) upper-bound multipliers. With the incidence convention above:
     \[
     \min\; \sum_e u_e z_e
     \quad\text{s.t.}\quad
     z_e+p_v-p_u\ge c_e \quad\text{for }e=(u\to v),\quad z_e\ge0.
     \]
   - For a primal-feasible \(x\) and dual-feasible \((p,z)\),
     \[
     \text{gap}=\sum_e u_e z_e-c^{T}x.
     \]
   - Zero gap certifies defect \(D^\ast=c^{T}x=\sum_e u_e z_e\).

5. **Independent recomputation required**
   The reviewer-owned strict parser and Fraction incidence checker must recompute:
   - normalized edge list and orientation;
   - exact incidence matrix \(B\);
   - residual/divergence \(d=Bx\) for every replay state;
   - primal objective \(c^{T}x\);
   - defect optimum \(D^\ast\);
   - dual feasibility, dual objective, and minimum gap;
   - required replay state and terminal classification.
   Lean HostFixtures parity must be **separately reported**; candidate-host parity is never the sole oracle. No parity result is claimed here.

---

## Positive control

**P1. Path gives zero — executed exact arithmetic shown below.**

Normalized edges:
\[
e_0=0\to1,\qquad e_1=1\to2.
\]

Incidence:
\[
B_P=
\begin{pmatrix}
-1 & 0\\
+1 & -1\\
0 & +1
\end{pmatrix}.
\]

For \(x=(x_0,x_1)\),
\[
B_Px=
\begin{pmatrix}
-x_0\\
x_0-x_1\\
x_1
\end{pmatrix}.
\]

Circulation equations:
\[
-x_0=0,\qquad x_0-x_1=0,\qquad x_1=0,
\]
so the unique feasible circulation is
\[
x=(0/1,0/1),
\]
and
\[
c^{T}x=0/1+0/1=0/1.
\]

A dual zero bound certificate is
\[
p=(0/1,1/1,2/1),\qquad z=(0/1,0/1).
\]
Check:
\[
e_0: z_0+p_1-p_0=0+1-0=1,
\]
\[
e_1: z_1+p_2-p_1=0+2-1=1.
\]
Dual objective:
\[
\sum_e u_e z_e=0/1.
\]
Gap:
\[
0/1-0/1=0/1.
\]

Therefore defect \(D^\ast=0/1\), gap \(0/1\), terminal **solved**.

If a candidate path state \(x=(1/1,1/1)\) were supplied, then
\[
B_P(1,1)^T=(-1/1,\;0/1,\;+1/1)^T\ne0,
\]
so it must be rejected as infeasible, not counted as the path zero control.

**P2. Triangle section \((0,1,2)\) with \((1,1,1)\) certifies defect \(3/1\) — executed exact arithmetic shown below.**

Normalized closed directed triangle:
\[
e_0=0\to1,\qquad e_1=1\to2,\qquad e_2=2\to0.
\]

Incidence:
\[
B_T=
\begin{pmatrix}
-1 & 0 & +1\\
+1 & -1 & 0\\
0 & +1 & -1
\end{pmatrix}.
\]

For \(x=(1/1,1/1,1/1)\):
\[
B_Tx=
\begin{pmatrix}
-1+1\\
1-1\\
1-1
\end{pmatrix}
=
\begin{pmatrix}
0/1\\
0/1\\
0/1
\end{pmatrix}.
\]
So \(x\) is feasible.

Primal value:
\[
c^{T}x=1/1+1/1+1/1=3/1.
\]

In fact all triangle circulations satisfy
\[
-x_0+x_2=0,\qquad x_0-x_1=0,\qquad x_1-x_2=0,
\]
hence \(x_0=x_1=x_2=t\). With \(0\le t\le1\),
\[
c^{T}x=3t\le3/1,
\]
with equality at \(t=1\). Thus \(D^\ast=3/1\).

Dual certificate:
\[
p=(0/1,0/1,0/1),\qquad z=(1/1,1/1,1/1).
\]
Check:
\[
e_0: z_0+p_1-p_0=1+0-0=1,
\]
\[
e_1: z_1+p_2-p_1=1+0-0=1,
\]
\[
e_2: z_2+p_0-p_2=1+0-0=1.
\]
Dual objective:
\[
\sum_e u_e z_e=3/1.
\]
Gap:
\[
3/1-3/1=0/1.
\]

Therefore unit circulation certifies defect \(3/1\) with zero gap, terminal **obstructed**.

---

## Negative control

**Zero triangle circulation is feasible but has nonzero gap — executed exact arithmetic shown below.**

Same directed triangle:
\[
e_0=0\to1,\qquad e_1=1\to2,\qquad e_2=2\to0.
\]

Zero state:
\[
x^0=(0/1,0/1,0/1).
\]

Incidence residual:
\[
B_Tx^0=
\begin{pmatrix}
0/1\\
0/1\\
0/1
\end{pmatrix}.
\]
So \(x^0\) is primal feasible.

Primal value:
\[
c^{T}x^0=0/1.
\]

The optimal dual certificate from P2 remains
\[
p=(0/1,0/1,0/1),\qquad z=(1/1,1/1,1/1),
\]
with dual objective
\[
\sum_e u_e z_e=3/1.
\]

Minimum gap at \(x^0\):
\[
3/1-0/1=3/1\ne0.
\]

Thus the underlying triangle has defect \(3/1\), but the **zero circulation state is not a terminal defect certificate**. Its proposed terminal classification is **open**. It must not be classified solved merely because \(Bx=0\), nor terminal obstructed until replayed or paired with a zero-gap defect certificate such as \(x=(1/1,1/1,1/1)\).

---

## Falsifiers

Each row states what would falsify the proposed calibration and what exact evidence would adjudicate it.

| Falsifier | Adjudicating evidence | Consequence |
|---|---|---|
| Parser interprets `(0,1,2)` as undirected, reversed, or silently closes the path | Reviewer-owned normalized edge list for each control | Misparse; CONTROL_FAILURE |
| Path accepts \(x=(1/1,1/1)\) as circulation | Exact residual \(B_Px=(-1/1,0/1,+1/1)\) | Parser/checker failure |
| Incidence convention mismatch | Reported \(B\) matrix and residual \(d\) | Sign convention must be aligned; if scalar classifications change, CONTROL_FAILURE |
| Triangle defect is not \(3/1\) | Exact primal optimum and dual objective for \(0\to1,1\to2,2\to0\) with \(l=0,u=1,c=1\) | CONTROL_FAILURE |
| Zero triangle circulation has gap \(0/1\) | Exact \(c^Tx^0\) and optimal dual objective | Negative-control failure |
| Zero triangle state classified solved | Evaluator terminal label plus reported gap \(3/1\) | CONTROL_FAILURE |
| Unit triangle \(x=(1,1,1)\) classified open rather than obstructed despite gap \(0/1\) and defect \(3/1\) | Evaluator terminal label, \(d=0\), \(P=U=3/1\) | CONTROL_FAILURE |
| Candidate host used as sole oracle | Evidence of independent reviewer-owned Fraction recomputation | Contract violation |
| Lean HostFixtures parity disagrees | Separately reported parity result | Report parity discrepancy separately; do not substitute parity for Fraction defect/gap |
| Non-exact rational parsing | Scalar tokens/types in parser receipt; evidence of binary float or tolerance use | Contract violation |

---

## Unresolved obligations

1. **No source fixture loaded.** This step does not assert that the repository fixture, reviewer parser, independent evaluator, or Lean HostFixtures was loaded or run.
2. **Path versus triangle disambiguation.** If the frozen raw format has only bare `(0,1,2)` without an open/closed flag or explicit edge list, the parser must resolve or reject that ambiguity. Evidence required: normalized edge list from the reviewer-owned parser.
3. **Terminal semantics for zero triangle.** I classify the zero triangle replay state as **open** because it is feasible but gap \(3/1\). If the frozen evaluator instead classifies underlying instances rather than replay states, the underlying triangle instance is still obstructed with defect \(3/1\); adjudication requires the frozen terminal definition.
4. **Replay state schema.** The evaluator must report exact \(x\), \(Bx\), \(c^Tx\), \(p\), \(z\), \(\sum u_ez_e\), gap, defect, and terminal label.
5. **Parity reporting.** Lean HostFixtures parity remains unreported here and must be separately reported by the reviewer-owned setup.

---

## Next step

Submit the explicit normalized controls above to the reviewer-owned strict parser and independent Fraction incidence checker. Require exact recomputation of:

- path: \(E=[0\to1,1\to2]\), \(x=(0/1,0/1)\), defect \(0/1\), gap \(0/1\), terminal **solved**;
- triangle unit: \(E=[0\to1,1\to2,2\to0]\), \(x=(1/1,1/1,1/1)\), defect \(3/1\), gap \(0/1\), terminal **obstructed**;
- triangle zero initial: same \(E\), \(x=(0/1,0/1,0/1)\), feasible, gap \(3/1\), terminal **open**.

If any terminal label differs from these, stop with **CONTROL_FAILURE**. Otherwise use this calibration for subsequent G0/G1 replay-state checks.
