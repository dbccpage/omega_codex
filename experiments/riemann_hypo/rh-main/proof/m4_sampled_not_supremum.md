# Sampled M4 is not a supremum certificate

**AuthorityEffect:** None  
**Status:** PROOF_CANDIDATE (kill test) / programme hygiene  
**OMC:** PR #1975 OldManChatGptRedTeam

## Claim

Let \(f\in C^4([0,T_0])\). Define the **sampled finite-difference recipe**

1. sample \(f\) on a uniform grid of \(n\) points;
2. apply `np.gradient` four times;
3. drop a boundary collar;
4. set \(M_4^{\mathrm{samp}}=\max|\widehat{f^{(4)}}|\) on the collar-free grid;
5. set \(M_4^{\mathrm{decl}}=1.25\,M_4^{\mathrm{samp}}\).

Then \(M_4^{\mathrm{decl}}\) is **not** a mathematical upper bound on

\[
\|f^{(4)}\|_{\infty,[0,T_0]}=\sup_{t\in[0,T_0]}|f^{(4)}(t)|.
\]

In particular, inserting \(M_4^{\mathrm{decl}}\) into the classical Simpson remainder formula does **not** yield a rigorous Simpson error certificate.

## Conditional statement that survives

\[
\boxed{
\begin{aligned}
&\textbf{If } M_4^{\mathrm{decl}}\ge \|f^{(4)}\|_{\infty,[0,T_0]},\\
&\textbf{then } \lambda_{\min}(G_{\mathrm{exact}})\ge \lambda_{\min}(G_{\mathrm{float}})-\varepsilon_{\mathrm{Weyl}}(M_4^{\mathrm{decl}},\ldots).
\end{aligned}
}
\]

All Simpson ladder “positivity” receipts in this playpen are instances of this **conditional** implication (Path B: numerical replay), not of an unconditional finite PSD certificate.

## Kill test

`tests/test_m4_sampled_is_not_supremum.py` constructs a smooth bump whose fourth-derivative mass sits between coarse sample nodes and shows

\[
1.25\,M_4^{\mathrm{samp}} < M_4^{\mathrm{dense\ proxy}}.
\]

Any future path that mints the word **certificate** for a quadrature remainder must pass an adversary of this form (Path A: analytic / interval enclosure of \(\|f^{(4)}\|_\infty\)).

## Path A (OPEN)

Supply a real enclosure of \(\|f^{(4)}\|_\infty\) (analytic derivatives, interval covering, AD with interval remainder, or Lipschitz of \(f^{(4)}\) from a sampled max). Receipts must expose the enclosure method and error budget.
