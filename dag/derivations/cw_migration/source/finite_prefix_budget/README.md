# Finite-prefix budget

Let $b_k$ and $c_k$ be natural-valued remaining budgets and charges on a prefix of length $L$. Assume $b_{k+1}+c_k\le b_k$ for each $k<L$. With $S_k=\sum_{i<k}c_i$, the bound $S_k+b_k\le b_0$ holds at $k=0$ by equality. If it holds at $k$, then $S_{k+1}+b_{k+1}=S_k+(c_k+b_{k+1})\le S_k+b_k\le b_0$. The conclusion holds for each $k\le L$.

To bound interleaved lift events, assume the budget is nonincreasing on the prefix and strictly decreases at every marked lift. Charge one at each lift and zero at other steps. The strict decrease of natural numbers gives the unit-charge inequality at lift steps. The prefix bound then gives the number of lifts plus the final budget as at most the initial budget. Applying the calculation to a trace requires evidence for its initial budget, its transitions and its lift labels.

[Active Lean proof](../../../lean4/FinitePrefixBudget.lean) and [archived formulation](../../../atlas/archive/000_relational_reasoning_and_rsi_impossibility/lean4/PrefixBounds.lean). Lean reports `propext` and `Quot.sound` for both theorems.

The [Rust checker](../../../code/rust/src/prefix_budget.rs) returns the first invalid transition or the verified cumulative charge for a supplied finite trace. It checks the local inequality using subtraction after confirming the remaining budget fits, so the comparison works at `usize::MAX`. The [tests](../../../code/rust/tests/prefix_budget.rs) compare small traces exhaustively against direct inequalities and exercise empty traces, interleaved lifts, and maximum machine budgets.

Replay from the repository root with `lean +leanprover/lean4:v4.35.0 lean4/FinitePrefixBudget.lean` and `cargo test --locked --manifest-path code/rust/Cargo.toml`.
