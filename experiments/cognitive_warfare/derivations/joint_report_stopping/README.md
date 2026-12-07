# First stopping tick for joint reports

The RSI monograph's §4.4 uses product carriers to bound report repetitions, and §4.6 discusses the same bound under delayed delivery and rewiring. The archived joint-horizon theorem proves that a prefix of length \(N_A N_B+1\) cannot be duplicate-free. Interpreting this as a stopping guarantee requires a rule acting on the observations. [RSI monograph](../../../atlas/archive/000_relational_reasoning_and_rsi_impossibility/docs/pre_integration_monograph.md), [archived joint-horizon theorem](../../../atlas/archive/000_relational_reasoning_and_rsi_impossibility/lean4/RelationalRsiNoGo.lean#L722), [rewiring derivation](../cochain_rewiring/README.md)

Let \(a_t\in C_A\) and \(b_t\in C_B\) be the authoritative reports at tick \(t\), with finite fixed covering lists of lengths \(N_A,N_B\). Their Cartesian list has length \(N_A N_B\). It can cover fewer distinct values if the lists have duplicates or the run occupies only part of the product. The reports at ticks \(0,\ldots,N_A N_B\) must include a pair \(i<j\) with \((a_i,b_i)=(a_j,b_j)\). Otherwise their duplicate-free prefix would have length \(N_A N_B+1\) and be included in a shorter list.

Let \(\mathrm{refused}(t)\) be a supplied predicate that can include the outcome of a [cochain defect test](../cochain_rewiring/README.md). The stopping rule uses the first tick \(T\) satisfying

\[
\mathrm{refused}(T)\;\lor\;\exists i<T,\ (a_i,b_i)=(a_T,b_T).
\]

The repeat supplies a trigger by \(N_A N_B\), so a first trigger exists by that tick. If continuing into a tick requires every previous tick to be trigger-free, no continuation beyond \(N_A N_B\) is possible. The bound counts from tick zero. There can be \(N_A N_B+1\) observations including the initial and stopping observations. Assumptions about channel or topology enter through the coverage and refusal premises.

For positive \(N_A,N_B\), the reports \((t\bmod N_A,\lfloor t/N_A\rfloor\bmod N_B)\) visit each joint value once before the product tick and then repeat the initial pair. With refusal always false, the bound is attained. When both sizes exceed one, this tick exceeds each standalone carrier-size bound.

[Lean](../../../lean4/JointReportStopping.lean) proves the list bound, product repeat, earliest trigger, continuation bound and attainment. [Rust](../../../code/rust/src/joint_report_stopping.rs) scans a supplied finite prefix and checks carrier membership through the stop. At a simultaneous refusal and repeat it reports refusal. Its verifier replays the timestamp and reason, including an earlier equal pair for repetition, and checks that every preceding observation was valid and trigger-free. After the stopping tick the checker uses no further observations. An incomplete prefix can end before any trigger.

The [Rust tests](../../../code/rust/tests/joint_report_stopping.rs) compare against a quadratic scan on all 32,768 five-observation streams over two binary report carriers with arbitrary refusal flags. They replay the sharp case for 36 pairs of positive sizes and check invalid reports, simultaneous triggers, and forged certificates.

~~~text
cargo run --locked --quiet --manifest-path code/rust/Cargo.toml --bin verify_repository
~~~
