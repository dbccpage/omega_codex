# RH Counterexample / Dead-Route Ledger

**AuthorityEffect:** None  
**Fence:** Finite negative Gram ≠ continuum RH false.

| ID | Type | Object | Status | Cycle | Notes |
|----|------|--------|--------|-------|-------|
| FIN-NEG-001 | finite_obstruction | Hat \(G_5\) \(\lambda_{\min}<0\) | **INVALID** | 2→4 | Incomplete arith |
| FIN-NEG-002 | finite_obstruction | B-spline \(G_5\) \(\lambda_{\min}<0\) | **INVALID** | 3→4 | Same + FFT-\(F\) |
| FIN-NEG-003 | finite_obstruction | Recipe A \(G_{32}^{M=5}\) float \(\lambda_{\min}<0\) | **INVALID / residual-floor** | 12→13 | Ultra flips sign to \(+\) |
| FIN-NEG-004 | finite_obstruction | Recipe A \(G_{64}^{M=3}\) float \(\lambda_{\min}<0\) | **INVALID / residual-floor** | 14→15 | Sign-stable neg but residual ratio \(\ge 1\); \(|\lambda_{\min}|\) shrinks under refinement; not admitted |
| DEAD-001 | dead_route | FFT-\(F\) + arith to \(e^{L}\) as \(W_N\) | DEAD_ROUTE | 4 | Replaced by Recipe A/B |
| DEAD-002 | dead_route | Mesh Gram gap / M-ladder as B1 proof | DEAD_ROUTE | 36–39 | KR-B1a + KR-A3 |
| CX_ORIGIN_JET_C2 | claim_refutation / **permanent kill test** | Origin Recipe A & EvenCardinal \(C^2\)-density in full \(\mathcal{G}_N\) (`SL-02a-origin`, `EC-DENSITY-C2`) | **REFUTED_AS_STATED** | 40 / 40b / 48 | **Fixture \(g_\star\):** even \(g_\star\in\mathcal{G}_N\) with \(g_\star(0)=1\), \(g_\star''(0)=0\). Jet lock \(\lvert s''(0)\rvert=3\lvert s(0)\rvert/h_M^2\) and \(h_M\le L_g/4\Rightarrow \lvert s''(0)\rvert\ge (48/L_g^2)\lvert s(0)\rvert\). Any \(C^2\) sequence to \(g_\star\) needs \(s''(0)\to 0\) but stays \(\ge 24/L_g^2\) once \(\lvert s(0)\rvert\ge 1/2\). Also locks ratio \(s''(0)/s(0) = -3/h^2\) in \(C^2\) for EvenCardinal splines (`EC-DENSITY-C2`). Obstruction is strictly specific to \(C^2\) and dissolves in \(H^s\) (\(1/2 < s < 5/2\), `EC-DENSITY-HS`). ID `CX_ORIGIN_JET_C2`. See `proof/sl02_origin_density.md` §2.2, §8. |
| CONT-FALS | continuum_falsification | — | none | — | |
