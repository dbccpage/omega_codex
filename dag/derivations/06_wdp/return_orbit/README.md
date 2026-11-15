# Exact four-step return from two even arrivals

DER-9146 gives the split and cyclic products on a supplied central
binary lift. This derivation starts instead with one reversible
action on a shared carrier. It compares with the unary cancellation
in `research/noncollapse/Cancellation.lean` (SHA-256
`9a86764e80cd45c01f92cec482616a11d031304866c38d25a0ff378b25730c71`,
uncommitted in the archived source worktree) and the distinct-undo
word model in `noncollapse_hilbert_boundary/research/noncollapse/FreeReceiptChecker.lean`
(SHA-256 `b17a56978f3c57864ad1bb1b6b4027d3957d92b6c4fb6371809a32943b2f07d9`,
Atlas worktree at checkout `be7d021716511de1785194d44d0d23e7f1fc7c21`).

The local undo laws delete either adjacent inverse pair in any
continuation. If the step is its own undo, two forward steps act as
identity in every state. For a distinct inverse, cancellation
alone need not identify a double step with identity.

Assume the double step at the starting state survives and that each
even arrival is either the start or the double-step arrival. The
fourth arrival cannot equal the double-step arrival, because
injectivity would cancel two steps and identify the double-step
arrival with the start. Thus four steps close, and the first four
arrivals are all distinct. Conversely, four-step closure bounds the
even arrivals by those two states. This recovers the cyclic product
on the orbit, with no product table or visible parity readout as an
input. It determines exact arrival equality for forward histories
by residues modulo four. With the undo map, the lifted labels also
decide equality of all mixed forward and backward arrivals.

The six-position example has inverse cancellation and alternating
parity, and still admits three even arrivals. It distinguishes two
and four steps from identity. The surviving double step and the
two-even-arrival bound remain explicit premises. The primitive
one-place reciprocity model leaves both the selection of those
premises and the coherent comparison of repair sectors open.

## Checks

```powershell
lake build WitnessedDifference.ReturnOrbit
cargo test --offline --manifest-path code/rust/Cargo.toml -p checks_g09 --test test_return_orbit
```

Lean checks thirteen statements, with seven axiom-free, two using
`propext`, and four also using `Quot.sound`. Lean rejects closing the
six-position fixture at four steps. Rust exhausts 5,039 permutation
and starting-state pairs on carriers of size one through six and
checks the six-position counterexample directly.