# Review 02 — Finite completion

AuthorityEffect: None.

Phases. Review, development, opposition, and arbitration below were carried out in this session on `02_finite-completion` (`prompt.md`, `astra.md`, `fugu.md`, `nemotron.md`, and the three receipts). No separate lane transcript is attached.

## Review

Packet DER-08 is a derived quotient-refinement bound on a fixed carrier of size `n`: when each step raises the class count, `m ≤ n - 1` once the start has at least one class, and that count sits strictly under the pair-demand bound `n(n-1)/2` for `n ≥ 3`. The prompt’s question is narrower than that bound. One reader searches for a fresh collapsed pair. The other checks every stored requirement. With the sole pair already stored, the fresh-target search can have no move while that requirement is still unsatisfied.

Fugu’s first counterexample is the initial state itself: no fresh collapsed pair, and the stored pair `(0,1)` is not separated. For `n = 2`, `|Q0| = 1`, and `m = 0`, the pair-count identity `2(|Q0|+m) = n(n-1)` holds while the pair is unresolved. A zero-budget return on an empty requirement store is a second stop that establishes neither an exhaustive scan nor a policy terminal. Nemotron adds the rule-erasure case: a later response can undo a separation the search had counted as progress. Astra separates two round counts and refuses to transfer “the search stopped” to another finite search.

## Development

The chain’s capacity and pigeonhole steps are the finite bound this folder can hand to the lift fence, and they are a different bound. `pigeonhole_obstruction` finds a collision of a map `Fin(n+1) → Fin n` and searches the decoder tables. `capacity_lower_bound` returns `m` as the least code-count that can separate `m` demands. That is the development of “a finite run has a size” into the executable chain. It does not decide that a stopped search is a completed Genesis run.

## Opposition

The inference “the search stopped, therefore the run is complete” is blocked by Fugu’s stored pair.

Task: decide whether every stored requirement is satisfied. Comparison class: fresh-target searches on a carrier whose one requirement is already stored, against budget stops with an empty store. Cost measure: extra certificates beyond the stop itself (a policy-terminal judgement, or an exhaustive scan of nonstored pairs). The stop supplies none of those certificates. Class-count growth is a further term: supplying a new instance of an existing form need not raise the class count, and DER-08’s `m ≤ n - 1` does not apply to that step. The pair-count identity at `n = 2` can hold while `separable(R0, 0, 1)` fails, so the identity is not a completion theorem.

## Arbitration

- Kept, outside this chain: DER-08’s class-count bound on steps that do raise the class count, as the packet states it. This folder’s chain does not re-derive that Lean development.
- Kept, and matched here only as a size fence: separating `m` demands needs at least `m` codes (`fin_pigeonhole`, `bounded_capacity_forces_obstruction`, `capacity_lower_bound_of_resolves`).
- Rejected: “no fresh move” or “the search stopped” as a completion rule for a finite search elsewhere.
- Still open: the additional terms under which a stopped finite search is a completion, including well-formedness, satisfaction of the stored requirements, and preservation across later responses.
