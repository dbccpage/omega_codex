# Weighted cycle repair minima as rational blocks

This derivation composes the per-cycle constructive minimum in DER-114
with the rational normalization in DER-9136. It adapts the shared-root
arrangement preserved in the Atlas archive
`noncollapse_hilbert_boundary/research/noncollapse/ConnectedRepairSectors.lean`
at Omega source checkout `be7d021716511de1785194d44d0d23e7f1fc7c21`,
SHA-256 `38b01d35019e05cd3a5e9dd181ee7709ce14f251dfa9bd40c570e712538cb022`.
The archived case uses four-edge unit-price cycles. This derivation uses
the registered DER-114 potential for arbitrary nonempty cycles with
supplied natural edge prices and a supplied lightest edge in each
cycle. The TFQM comparison is TFQ-0295 at
`e45ed2e133920aa3790af8c5e072ee9829898490`.

The task is to minimize the joint cost of repairing the supplied
integer claims. The comparison class consists of all integer vertex
potentials on the cycles with their vertex zero identified. The cost
is the sum of edge prices times the absolute residual after subtracting
the coboundary. Cycle `i` has circulation `h_i` and optimal cost
`m_i = w_min,i |h_i|`. The constructive potential from DER-114
takes value zero at the root on each cycle, which lets one shared
potential attain the local optima simultaneously. Every shared
potential obeys the sum of the local lower bounds. Restricting a
common gauge shift leaves the list of minima invariant.

If `N = sum_i m_i` is positive, DER-9136 realizes block squares
`m_i/N`, total square mass one, and exactly `N²` rational coordinates.
The supplied cycles, relative edge prices, and list order remain inputs.
OWE-09 and the phase and inner-product requirements of IMG-03 remain open.

The two-vertex control has two directed two-edge cycles with the
same two vertices, edge prices (2,1), and claims (0,0) and (1,0).
The sum of the separate minima is 1. Among all integer potentials
on the two shared vertices the minimum joint cost is 2, attained at
equal vertex values.

## Checks

```powershell
lake build WitnessedDifference.CycleRepairWeightBlocks
cargo test --offline --manifest-path code/rust/Cargo.toml -p checks_g09 --test test_cycle_repair_weight_blocks
```

The Rust test covers all 2,187 ternary claim lists on a triangle and a
square with shared root and fixed weighted prices. It checks the
attaining potential, a common gauge shift, and exact squared
normalization in the 2,054 positive cases. The 133 zero-total cases
skip normalization. The second test checks the two-shared-vertex
fixture. The five Lean statements use `propext` and `Quot.sound`.
