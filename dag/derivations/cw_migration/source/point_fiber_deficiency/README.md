# Point-mass recovery for finite report partitions

Let \(c:X\to Y\) be a surjection of finite nonempty alphabets. The fine experiment has parameter \(x\in X\) and observation \(\delta_x\). The reported experiment has the same parameters and observation \(\delta_{c(x)}\). A stochastic recovery chooses one probability row \(k_y\) on \(X\) for each report. Write \(m_y=|c^{-1}(y)|\) and \(m=\max_y m_y\).

The total variation to a fine point is \(1-k_y(x)\) when \(y=c(x)\). The only possibly negative coordinate of \(k_y-\delta_x\) is at \(x\), and mass balance identifies the positive mass with its magnitude. Since \(\sum_{x:c(x)=y}k_y(x)\le1\), a uniform error allowance \(e\) implies \(m_y(1-e)\le1\) for every report. The largest fiber gives \(e\ge 1-1/m\).

Recover by sampling uniformly from the reported fiber. This gives \(k_y(x)=1/m_y\) for \(c(x)=y\), so each point error is \(1-1/m_y\). The maximum occurs in a largest fiber, giving

\[
\delta(\text{reported experiment},\text{fine experiment})=1-\frac1m.
\]

The written bound applies to real recovery rows. [Lean](../../../lean4/BoundedLoss.lean) checks the point-variation identity in integer numerator units, the summed inequality on a supplied fiber, the error at a uniform share, its ordering across fiber sizes, and the optimality comparison with an arbitrary candidate denominator. A fiber is enumerated once and its share of any probability row is at most the whole row mass. When \(m=1\) the report is injective and recovery is exact. The forward deficiency is always zero in this experiment. Restricted families can have smaller reverse deficiency under the same report map. [Task compression example](../task_compression_deficiency/README.md).

[Rust](../../../code/rust/src/deficiency_lp/compression.rs) computes the least common multiple of all fiber sizes and uses integer numerators for the uniform rows. It returns the attaining kernel, a largest fiber label, and the worst-case error numerator. The [fixtures](../../../code/rust/tests/task_compression.rs) replay every point in six partitions and compare the result with the exact recovery LP. They include injective reports, a single report, permuted labels, and mixed fiber sizes with different divisors.

Replay with `lean +leanprover/lean4:v4.35.0 lean4/BoundedLoss.lean` and `cargo test --locked --manifest-path code/rust/Cargo.toml --test task_compression`.
