# The minimum recursive improvement trace

For every tap count \(n\) and every finite target \(x\), running \(T^nD\) returns \(d(x)\) at cost \(n+1\), where \(d\) removes the first tap. Running \(T^{n+1}D\) on its own card returns \(T^nD\), and adopting the successor decreases the next run's count by one with the same output on every target. Running D on its own card leaves it fixed. These claims use snapshot input and the stated abstract instruction count.

[Paper](../../../atlas/archive/research/rsi_minimum_example_v0_1.md) · [Lean](../../../lean4/MinimumRSI.lean) · [Rust](../../../code/rust/src/minimum_rsi.rs) · [511-card replay](../../../code/rust/tests/minimum_rsi.rs)
