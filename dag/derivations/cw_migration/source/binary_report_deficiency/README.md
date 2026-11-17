# Exact binary report recovery deficiency

Let \(p,q\) be two fine observation laws with common mass \(M>0\), and let \(P,Q\) be their images under a deterministic report. Write \(V_+(z)=\sum_i\max(z_i,0)\) and

\[
g(s)=\frac{V_+(sp-(1-s)q)-V_+(sP-(1-s)Q)}{M},\qquad
B=\max_{s\in[0,1]}g(s).
\]

Then the directional uniform deficiency from the report to the fine experiment equals \(B\) in half-\(L^1\) units. By the [two-row breakpoint argument](../strongest_pair_recovery_bound/README.md), it suffices to check the report-coordinate roots \(s=Q(y)/(P(y)+Q(y))\) where \(P(y)Q(y)>0\), together with zero as a candidate value. The same argument gives \(B\) as a lower bound on every recovery kernel.

## Test mixtures bound every decision problem

Fix a prior \((\pi_0,\pi_1)\) and a nonempty finite set of actions with payoffs in \([0,1]\). Write \((u_j,v_j)\) for action \(j\)'s payoffs multiplied by their respective prior weights, so \(0\le u_j\le\pi_0\) and \(0\le v_j\le\pi_1\). At an observation with row masses \(x,y\ge0\), the optimal unnormalized payoff is \(\max_j(u_j x+v_j y)\).

To decompose that envelope, first use \(x=t,y=1-t\) on \([0,1]\). It is a continuous piecewise affine function. Remove duplicate lines and choose the active lines on the successive open intervals of positive length. A line with the same slope as another and lower intercept is never active. Consecutive retained lines meet at an interior switch \(\tau_i\), and the slopes strictly increase along this list. Indeed, the later line lies below the former immediately to the left of their intersection and above it immediately to the right. Lines that tie only at a switch or endpoint do not affect the envelope there by continuity.

Put \(a_i=u_{i+1}-u_i\), \(b_i=v_i-v_{i+1}\). The difference of consecutive lines on \([0,1]\) is \((a_i+b_i)(t-\tau_i)\). Thus \(a_i+b_i>0\) and \(\tau_i=b_i/(a_i+b_i)\in(0,1)\), which give \(a_i,b_i>0\). For \(x+y>0\), take \(t=x/(x+y)\). The positive consecutive increments \(a_i x-b_i y\) form a prefix because the switches increase. Summing them telescopes to the active payoff. At \(x=y=0\) both sides below vanish. Hence

\[
\max_j(u_j x+v_j y)=u_0x+v_0y+\sum_i(a_i x-b_i y)_+.
\]

The base linear term has the same sum in the fine and reported experiments because each row keeps its mass. By homogeneity, the fine-minus-reported normalized gain from term \(i\) equals \((a_i+b_i)g(a_i/(a_i+b_i))\), at most \((a_i+b_i)B\). The increments telescope again:

\[
\sum_i(a_i+b_i)=(u_{\mathrm{last}}-u_0)+(v_0-v_{\mathrm{last}})\le\pi_0+\pi_1=1.
\]

This includes a constant choice of action, where the sum is empty. The optimal Bayes payoff gap of every bounded decision problem is consequently at most \(B\). Conversely, two actions that predict the two parameter labels with payoffs one for a correct prediction and zero otherwise give optimal payoff \((1-s)+V_+(sp-(1-s)q)/M\) in the fine experiment at prior \((s,1-s)\). The report has the corresponding expression with \(P,Q\). Their difference is \(g(s)\).

The finite deficiency LP is feasible by a constant recovery kernel and an allowance of one. Its objective is bounded below by zero. Finite LP strong duality supplies matching optima. The [decision comparison argument](../deficiency_decision/README.md) then identifies the uniform deficiency with the maximal Bayes gap. Its dual payoff extraction applies to real optima by the same inequalities and shifts used for integer numerator units. This proves the equality for real finite laws, including boundaries with zero mass in some coordinates. A related binary testing characterization appears in [Gushchin and Borzykh, Proposition 4](https://www.vmsta.org/journal/VMSTA/article/99/text).

## Evidence and replay

[Lean](../../../lean4/BoundedLoss.lean) verifies the prefix identity, the telescoping budget, the sum of weighted gap bounds, and cancellation and summation for a supplied envelope decomposition in integer units. The existence of the envelope decomposition and the finite LP argument are given above.

[Rust](../../../code/rust/src/deficiency_lp/compression.rs) computes the value for common positive integer row mass by reusing the exact report-breakpoint search. A positive result includes the report and signed-mass certificate. The maximizing test prior is recovered from the two report masses at the selected root. An empty result represents exact zero. The general LP can supply a minimizing kernel.

The [Rust tests](../../../code/rust/tests/task_compression.rs) compare exact values for 100 ordered experiment pairs against the separately solved and certified recovery LP. An asymmetric example checks the test score directly at prior \((3/4,1/4)\), obtains gap \(3/20\), and repeats the calculation with the row order reversed. The tests also check rejection of input with a different number of parameter rows.

Replay with `lean +leanprover/lean4:v4.35.0 lean4/BoundedLoss.lean` and `cargo test --locked --manifest-path code/rust/Cargo.toml --test task_compression`.
