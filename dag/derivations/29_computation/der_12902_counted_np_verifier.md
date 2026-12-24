# DER-12902. A counted certificate check as an NP verifier

Milestone 9 of [the ten milestones](../08_spine/milestones/top_ten_milestones.md) (P versus
NP: search against checking), sub-derivation 2. P versus NP stays open (OWE-51). This slice
puts the counted reach checker of DER-12900 into one declared cost model and reads NP, as
DER-191 defines it, for languages cut by that checker's cubic witness bound.

## §1. Encoding and the one program

A rule list, a start, a target and a certificate are written as one self-delimiting bit
string (`encInput`): a unary length, then the bodies, then the two words, then the
certificate. `decInput` inverts it (`decInput_enc`). On every such string `verifyCounted`
returns `checkC`, answer and count (`verify_encoded`). The bit string `[true]` is accepted
at cost 1 and is not an encoding (`token_is_not_a_certificate`): a cost model with one
program needs a fixed point of its own output, and every encoding has length at least 4.

`certModel` has that one program. Its step count is the `checkC` count, hence at most
`5(|bits| + 1)^3` (`verify_cost_le`). The language it accepts is in P of this model
(`accepts_inP`).

## §2. NP for a supplied witness bound

DER-191 defines NP, relative to a cost model, as a language with a polynomial witness
bound and a polynomial verifier on pairs. `HasShortWitness` is the language of instances
that have an accepted continuation inside the same cubic bound. It is in NP of `certModel`
(`short_witness_np`). The bound is the checking budget of DER-12900, reused, not a new
measure.

An accepted encoding gives `Reach` (`verify_sound`).

## §3. Fixture (decided)

Swap rule `1 2 -> 2 1`, certificate `(0,0),(0,1),(0,2)`:

| Task | Result |
| --- | --- |
| `1 2 2 2 -> 2 2 2 1` | accepted at cost 29 (`swap3_verifier_cost`) |
| `1 2 2 2 -> 2 1 2 2` | refused (`swap_wrong_refused`) |
| the same certificate as a witness of the instance | inside the cubic bit bound (`swap3_has_short_witness`) |

## §4. Checks

- Lean: 45 theorems, core only, dependencies within `propext` and `Quot.sound`; receipt
  `lean_receipts/computation_certificate_verifier_verification.json`.
- Mutations: `code/rust/checks/checks_g09/tests/test_certificate_verifier_mutations.rs`, 6
  statement mutants (the token refused, an encoded check that adds one, the constant 4 for
  5, cost 30 for 29, a witness bound that is the instance length, an accepted certificate
  that does not reach); all fail to compile.
- Rust: kernel `code/rust/math/information_theory/certificate_verifier.rs` repeats the fixture. The
  independent check `code/rust/checks/checks_g08/tests/test_certificate_verifier.rs` does
  not call the kernel. It restates the encoding and runs every natural below 20, every
  word of length at most 2 over marks below 4, and every one-rule input with sides of
  length at most 1, words of length at most 2 and a certificate of length at most 2:
  round-trip, and every counted check inside `5(|bits| + 1)^3`.

## §5. What stays open

- OWE-10900: a polynomial bound, in the length of the instance, on the bit length of some
  certificate for every reachable target. Without it, unbounded reach is not placed in NP
  of this model.
- OWE-51 (whether P and NP agree) is not answered. Cook–Levin (OWE-52) is not imported.
  Agreement with the standard classes (OWE-62) is not shown. The model is not a
  Turing-machine model (OWE-54).
- No lower bound is stated. A lower bound needs a task, a comparison class and a cost
  measure; none is fixed here.
