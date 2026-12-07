# Closure under simplicial rewiring

The RSI monograph discusses closure under compensation and a positive defect under uncompensated rewiring in §4.6. The archived Lean theorem takes a nonzero defect as a hypothesis. The simulation adds a positive term on a selected oriented face when the rewiring flag fires. [RSI monograph](../../../atlas/archive/000_relational_reasoning_and_rsi_impossibility/docs/pre_integration_monograph.md), [rewiring obstruction theorem](../../../atlas/archive/000_relational_reasoning_and_rsi_impossibility/lean4/RelationalRsiNoGo.lean#L705), [simulation](../../../atlas/archive/000_relational_reasoning_and_rsi_impossibility/code/higher_cell_async_hypergraph.py#L808)

Let \(K_0,K_1\) be the before and after sets of closing oriented simplices, and let \(c_0,c_1\) give rational face values at the two snapshots. Assume \(dc_0=0\) on \(K_0\). For a retained simplex the same alternating deletion law gives \(dc_1=d(c_1-c_0)+dc_0=d(c_1-c_0)\). For a newly admitted simplex use the current alternating sum. Therefore

\[
dc_1|_{K_1}=0
\;\Longleftrightarrow\;
d(c_1-c_0)|_{K_0\cap K_1}=0
\quad\text{and}\quad
dc_1|_{K_1\setminus K_0}=0.
\]

The retained condition is automatic for a fixed cochain. Removing cells preserves its closure. A single exact cochain \(c_1=db\) also satisfies every new test by \(d^2=0\), provided the potential supplies consistent face values over the new complex.

For example, give edge \(13\) value one and all other edges value zero. The initial triangle \(012\) has zero defect. Adding triangle \(023\) preserves closure, while adding triangle \(013\) exposes defect one with those same edge values. This comparison needs neither a change in the cochain nor a delivery event.

[Lean](../../../lean4/CochainExactness.lean) checks the criterion in every degree and verifies both attachments. [Rust](../../../code/rust/src/cochain_exactness.rs) evaluates a rational sum for each supplied oriented simplex in the after list and also the previous sum for each retained simplex. Orientation is supplied as an ordered vertex list. Missing values on required faces produce an error, and removed simplices need no values. The [fixtures](../../../code/rust/tests/cochain_exactness.rs) exercise additions, changes on retained cells, deletion, exact compensation, and missing data.

The archived joint horizon theorem establishes a repeated authoritative report in a prefix of length \(N_A N_B+1\), with fixed component report carriers. The first-trigger derivation supplies the stopping rule and its sharp bound. The model's termination rates depend on how its refusal predicate is generated. [Archived theorem](../../../atlas/archive/000_relational_reasoning_and_rsi_impossibility/lean4/RelationalRsiNoGo.lean#L722), [first-trigger derivation](../joint_report_stopping/README.md)

~~~text
cargo run --locked --quiet --manifest-path code/rust/Cargo.toml --bin verify_repository
~~~
