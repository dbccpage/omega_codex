# Uniform-lag synchronous promotion horizon

The [archived Q.4(b) argument](../../../atlas/archive/research/source_repo_support/quantum_relational_rsi/outputs/20261017_005325_round_3_round_3_contextuality_simplicial_coboundary_defect_claude-fable-5-1.md) (lines 127–138, 144 and 207) combines finite report capacity with a uniform-lag agreement check. The deadline and the reason for stopping depend on when comparisons are required and whether the required views are defined.

Start at joint report \(R_0\). Transition \(t\) has destination report \(R_t\), for \(t\ge1\). Each admitted transition strictly improves under a fixed transitive irreflexive order grounded in joint reports. A carrier of size \(N\) covers all reports, including \(R_0\). Let \(\tau\ge1\) be the uniform lag. At destination tick \(\tau\), require an agreeing, defined comparison against tick \(0\) for each stream. Each stream may have a different observer.

If the transitions through tick \(\tau\) all pass, transitivity makes \(R_\tau\) strictly dominate \(R_0\) in the induced report order. Coverage and endpoint agreement instead give \(R_\tau=R_0\). Independently, \(N\) admitted transitions would give \(N+1\) pairwise distinct reports. The first non-admission therefore comes by destination tick \(\min(\tau,N)\), after at most \(\min(\tau,N)-1\) admissions. The Lean proof indexes the transition from \(k\) to \(k+1\) by its source \(k\), so its inequality is \(k<\min(\tau,N)\).

When incomplete windows are skipped, use \(R_t=\min(t,N-1)\) with the usual strict order. The first order failure is at tick \(N\). The first full comparison is at tick \(\tau\), where a still-improving report differs from the initial one. Thus the first non-admission occurs at exactly \(\min(\tau,N)\) for every \(N,\tau\ge1\). With clipping, the comparison at tick \(1\) uses tick \(0\), so any strict improvement already conflicts with agreement there. If the gate instead requires a delivered prehistory packet and the packet is unavailable, the check remains unresolved.

For an improving step with all required views defined, non-admission under the conjunctive gate means a mismatch. The inequality \(\tau\le N\) alone leaves the terminal reason open. At lag two, the trace \(0,0,1\) over two reports fails the order check at tick \(1\) under skipped warm-up. Both order and agreement checks can fail at the same tick. Rust keeps their outcomes separate and identifies a differing stream when a covered comparison fails.

The Rust replay assumes every stream is covered and every full-window view is delivered. It returns the first observed non-admission on a finite prefix. A missing prehistory view in the required-delivery mode is distinct from comparison failure. The tests cover all pairs \(1\le N,\tau\le8\) in the skipped and clipped models, an unresolved comparison, an early order failure, and invalid input.

[Lean proof](../../../lean4/ReportGroundedRanking.lean) · [Report-capacity bound](../report_order_descent/README.md) · [Endpoint criterion](../latency_endpoints/README.md) · [Heterogeneous staleness](../latency_detection_deadline/README.md) · [Rust replay](../../../code/rust/src/latency_endpoints.rs) · [Rust fixtures](../../../code/rust/tests/latency_endpoints.rs)

~~~text
cargo run --locked --quiet --manifest-path code/rust/Cargo.toml --bin verify_repository
~~~
