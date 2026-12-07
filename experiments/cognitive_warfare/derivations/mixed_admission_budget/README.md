# Admission with interleaved charged and uncharged steps

The archived budget invariant counts purification events under a nonincreasing natural budget. The composite horizon for extraction from that budget separately assumes that every admitted improvement is a purification. The mixed case counts both kinds of steps explicitly. [Archived budget invariant](../../../atlas/archive/000_relational_reasoning_and_rsi_impossibility/lean4/evidence/quantum_relational_rsi/OmegaQuantumRelationalRsi/Core.lean#L55), [fully charged horizon](../combined_admission_horizon/README.md)

Write \(B_k\) for the remaining natural budget at tick \(k\) and \(u_n\) for the number of uncharged transitions among source ticks \(0,\ldots,n-1\). On an admitted step require \(B_{k+1}\le B_k\). On a charged admitted step require \(B_{k+1}<B_k\). In an entirely admitted prefix of length \(n\) the two equivalent inequalities are

\[
(n-u_n)+B_n\le B_0
\qquad\Longleftrightarrow\qquad
n+B_n\le B_0+u_n.
\]

At a charged step \(n-u_n\) increases by one and the budget drops by at least one. At an uncharged step \(n-u_n\) stays constant and the budget cannot rise. The invariant bounds the charged count by \(B_0\). Charging only some improving steps leaves the total count unbounded by \(B_0\) alone. For any \(n\), a chain of \(n+1\) ordered reports gives \(n\) successive improvements with zero budget if all steps are uncharged.

If every admitted prefix satisfies \(u_n\le U\), its length is at most \(B_0+U\). If all admitted steps also improve under a fixed strict grounded order with \(N\) covering reports, the first non-admission occurs at a source tick at most

\[
\min(N-1,B_0+U).
\]

The bound is sharp for every \(N>0\) and all natural \(B_0,U\). For \(m=\min(N-1,B_0+U)\) take \(s_k=\min(k,m)\), \(B_k=B_0-s_k\) with natural subtraction, and charge precisely the steps at source ticks below \(B_0\). The admitted steps are the strict advances, precisely those with \(k<m\). Their uncharged count is at most \(U\).

[Lean](../../../lean4/ReportGroundedRanking.lean) verifies the invariant, both failure bounds, the zero-budget chain, and attainment. [Rust](../../../code/rust/src/report_grounded_ranking.rs) checks each transition against the report table and the two resource constraints. It tracks budget and uncharged allowance separately, so their sum never has to fit in a machine integer. The existing charged-only scan uses the same implementation with every transition marked as charged. The [tests](../../../code/rust/tests/report_grounded_ranking.rs) check 216 capacity-and-resource combinations, interleaving, uncharged allowance exhaustion, budget increases, and machine-sized inputs.

~~~text
cargo run --locked --quiet --manifest-path code/rust/Cargo.toml --bin verify_repository
~~~
