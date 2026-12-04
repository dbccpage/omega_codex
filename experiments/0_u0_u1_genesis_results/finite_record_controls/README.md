# What can a party recover from a finite record?

Liv and Tom’s two filing sheets give the same answer when asked whether both people still endorse take 7. After Liv files a new keep, the answers diverge. What information should a reader have kept? Three finite experiments ask that question about a history, a tensor and a reusable memory cell. Their terms and costs differ. [U0 filing exercise](../../../education/000_u0_eschaton/levels/10_does_tom_still_stand.md) · [Genesis read-and-update prompt](../04_read-and-update/prompt.md)

## 1. How many readings predict the next one?

**Statement.** Of the 64 two-bit linear systems below, 40 can predict the next bit from one reading. All 64 can do so from two. Counting the *least* sufficient width gives the following census.

| Least readings | Systems | What the party can do |
| ---: | ---: | --- |
| 0 | 16 | Output zero. The reader is constant. |
| 1 | 24 | Use the current bit and the supplied update. |
| 2 | 24 | Retain the preceding bit as well. Each row has a pair of states showing why one reading fails. |

**Holds on.** The hidden state is two bits. Its fixed update is any of the 16 linear maps over the field with two elements. The reader is any of the four scalar linear maps. Both maps are supplied to the party. The task is exact next-bit prediction on every initial state. Cost counts consecutive readings available to a deterministic decoder, including the most recent. The initial state is unavailable.

**Discharges or extends.** Omega already checks whether a transition gives the same outgoing block sums for every state in a block. Here the blocks contain states that agree on the last one or two readings. We compared that checker with direct search for two states that have the same history and different next bits. For two readings there is also an explicit decoder. If the update matrix is T and the readings are r₀ and r₁, then r₂ = det(T)·r₀ + tr(T)·r₁, with arithmetic modulo two. [Omega transition checker](../../../code/rust/math/linear_algebra/semiring_lumpability.rs) · [Nine-fourths history criterion](https://github.com/todd866/nine-fourths/blob/c07c30a7ba9aebda9eb9687feff7046f0fa6a1dc/lean/mathlib/Unification/ShadowClosure.lean#L36-L100)

**Counterexample and obstructed inference.** Swap the two bits and read the low bit. The states 00 and 10 both read 0, then read 0 and 1 respectively. The third reading repeats the first. In the census file, each mask is printed high bit first. The low and high row masks compute the corresponding output bits by parity. For every one-reading failure the file gives the two starting states, their shared reading and both next readings. [All 64 rows](history.csv)

**Proof and receipt.** The Rust replay partitions the four initial states and checks every row. The Lean theorem `two_readings_predict` checks the decoder for all four update coefficients, both reader coefficients and both state bits. It has no axiom dependencies. [Rust census and witnesses](history.rs) · [Lean declarations](FiniteRecords.lean)

### Where this meets U0

On sheet A, Tom still stands. On sheet B he has withdrawn. Liv has withdrawn on both. A reader carrying only the joint “no” cannot apply “Liv keeps” and give the right joint answer on both sheets. Carrying Tom’s standing suffices for this particular update. The replay checks those two sheets and all four pairs of endorsement bits. This four-state control uses AND for joint endorsement, which places it outside the linear census. Filing identifiers and withdrawal authorization are additional terms of the full exercise. [Two filing sheets](../../../education/000_u0_eschaton/levels/10_does_tom_still_stand.md)

The U0 question is which distinction the next permitted act can expose. Two more readings need not reveal everything about the carrier. In Omega’s whole-pair example a disconnected second pair leaves the first pair’s entire local walk unchanged, including adaptive queries. Establishing coverage would require an operation or evidence binding the parties to that larger carrier. [OWE-05 operations and counterexample](../../../dag/derivations/owe_05_occurrence_license/whole_pair.md)

## 2. Which measurement distinguishes tensors with the same three cut ranks?

**Statement.** Over the rationals, the 2×2 matrix-multiplication tensor and the four-entry diagonal tensor both have cut ranks (4, 4, 4). Fixing the first index at coordinate zero leaves matrices of ranks 2 and 1 respectively.

**Holds on.** All three indices range over four named coordinates. For the multiplication tensor the entries are the coefficients of tr(ABC), with matrix coordinates numbered in row-major order. The diagonal tensor has a 1 exactly when all three indices agree. Each cut flattens one index against the other two into a 4×16 matrix. Fixing a coordinate instead yields a 4×4 matrix. The parties need access to that coordinate to perform the second operation.

**Discharges or extends.** The example gives Omega’s exact rank routine two inputs on which its three cut measurements agree and a further measurement separates them. [Omega rank implementation](../../../code/rust/math/linear_algebra/exact_field/elimination.rs) · [Source constructions](https://github.com/todd866/nine-fourths/blob/c07c30a7ba9aebda9eb9687feff7046f0fa6a1dc/lean/core/WholeAndCuts.lean#L525-L549)

**Counterexample and obstructed inference.** Equality of all three cut ranks leaves the result of the coordinate measurement undetermined. A control tensor supported on the plane where the first index is 2 has cut ranks (1, 4, 4). Selecting first coordinate 0 gives an empty slice, while selecting 2 gives rank 4. Rotating the plane checks that the code actually changes axes.

**Proof and receipt.** Rust constructs the matrices and runs rational elimination for all three axes. The upstream source also treats arbitrary nonzero contractions of the multiplication tensor. The replay here covers named coordinate slices. [Rust tensor checks](tensor.rs) · [Upstream arbitrary-contraction theorem](https://github.com/todd866/nine-fourths/blob/c07c30a7ba9aebda9eb9687feff7046f0fa6a1dc/lean/core/WholeAndCuts.lean#L940-L947)

## 3. What does a recorder have to reset?

**Statement.** With C cells initially blank, w fresh writes require at least max(0, w − C) resets. Returning to empty requires exactly w resets. For example, five writes on two cells can end with both cells occupied after three resets. Ending empty takes five.

**Holds on.** A fresh write fills one blank cell. A reset frees one occupied cell. The comparison includes every legal choice of cell and ordering of those operations. Cost counts resets. Capacity zero permits only zero writes. A physical heat bound adds a bath, the second-law inequality and an independent uniformly random bit erased to a blank with no retained side information. On those terms the lower bound is k_B T ln 2 per such bit. [Upstream reset terms and bounds](https://github.com/todd866/nine-fourths/blob/c07c30a7ba9aebda9eb9687feff7046f0fa6a1dc/lean/mathlib/Unification/RecordPrice.lean#L269-L307)

**Discharges or extends.** Omega’s DER-62 supplies a two-to-one erasure example. The added distinction is when capacity forces a reset. At every reachable point, writes = occupied cells + resets. For positive capacity, filling blank cells first and resetting one cell before each subsequent write attains the lower bound. [Omega DER-62](../../../dag/derivations/06_wdp/der_62_wdp_gaussian_int_quantum_readout_and_finite_model_discharges.md)

**Counterexample and obstructed inference.** A controlled XOR copies a bit into a blank target and is reversible on the two-bit register. Resetting a uniform bit with no retained copy merges two equally likely inputs. A known-zero bit already has only one possible value. If the source bit is retained, resetting the copy preserves the two distinguishable joint records. Billing every write or reset as one bit of lost information would give the wrong bill on these controls. No heat was measured. [Upstream reversible-copy model](https://github.com/todd866/nine-fourths/blob/c07c30a7ba9aebda9eb9687feff7046f0fa6a1dc/lean/mathlib/Unification/RecordPrice.lean#L617-L630)

**Proof and receipt.** Rust enumerates reachable occupied-cell masks and both counters for capacities 0 through 4 and up to six writes, including empty-ending runs and unreachable requests. Lean proves the balance and both reset bounds for arbitrary finite legal runs. `cell_balance` and `empty_end_resets` have no axiom dependencies. `reset_floor` uses `propext`. These declarations concern occupancy and counts. [Rust recorder checks](recorder.rs) · [Lean proofs](FiniteRecords.lean)

## Reproduce

Run both commands at the repository root using its pinned Lean 4.33.0 and the Rust workspace.

```sh
cargo test --offline --locked --manifest-path code/rust/Cargo.toml -p linear_algebra --test finite_record_controls
lean experiments/0_u0_u1_genesis_results/finite_record_controls/FiniteRecords.lean
```

The Rust target checks the complete CSV against the replay. Its inputs were prepared independently using the linear criterion that the next reader row cT is in the span of c. The Lean file prints the dependencies of all four declarations. The reconstruction uses Ian Todd’s nine-fourths revision `c07c30a7ba9aebda9eb9687feff7046f0fa6a1dc` and Omega revision `ae8943ca4f8e6353ee5e288a7ce89172ff002ebf`. The starting local atlas packets for DER-11, TFQ-0687, DER-62 and OWE-05 used the offline edition `598d1f45f59029ad08efb8d73cc6e4a94b034ce1`. The connection to Genesis is a comparison of named operations on supplied records. Deriving those operations or the two-bit carrier from U0 remains open.
