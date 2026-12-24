# DER-12901. Sign cancellation as a cheap presentation

Milestone 9 of [the ten milestones](../08_spine/milestones/top_ten_milestones.md),
sub-derivation 7: finite cases where a signed sum has a sign-free presentation. It does not
address the sign problem, and P versus NP (OWE-51) stays open. The statements are new. They
are written from the idea of TFQM `FSP-INVOLUTION-PAIR-CANCELLATION`; its source was not read
or copied.

## §1. Statement

`l` is a duplicate-free list, `ι` an involution mapping `l` into itself, and `f : α → Int` a
weight with `f (ι x) = - f x` whenever `ι x ≠ x`. Checked in
`../../../fm/lean/Math/Computation/SignCancellation.lean` (18 theorems, core only, axioms within `propext` and
`Quot.sound`, no imports):

| Theorem | Content |
| --- | --- |
| `involution_cancel` | `Σ_l f = Σ_l fixedPart ι f`: only fixed points keep their weight |
| `involution_cancel_filter` | `Σ_l f = Σ_{x ∈ l, ι x = x} f x` |
| `involution_cancel_count` | if `f = 1` at fixed points, `Σ_l f` is the number of fixed points |
| `length_erase_mem`, `mem_erase_nodup` | core-only erase lemmas; core's `List.length_erase_of_mem` and `List.Nodup.mem_erase_iff` use `Classical.choice` |

The proof pairs off `x` with `ι x`: their weights cancel, and both are erased from the list.
Induction runs on a length bound (`involution_cancel_le`).

## §2. Fixtures (decided)

| Carrier | Weight | Involution | Signed sum | Fixed points |
| --- | --- | --- | ---: | ---: |
| 8 Bool triples | `(-1)^(x0 x1 x2)` | flip `x2` when `x0 x1` | 6 | 6, each `+1` |
| 8 Bool triples | same | flip `x0` everywhere (not reversing) | 6 | 0, so the identity fails |

The 6 is DER-193's `S = 6` for the same cubic. Here it is read as a count with no signs.

## §3. Checks

- Lean receipt: `lean_receipts/computation_sign_cancellation_verification.json`.
- `checks_g09/tests/test_sign_cancellation_mutations.rs` has 6 statement mutants, and all fail
  to compile:
  - weight kept off fixed points;
  - weight preserved instead of reversed;
  - count off by one;
  - signed sum 7;
  - flip of `x0` called reversing;
  - erase keeps the length.
- Rust kernel: `code/rust/math/information_theory/sign_cancellation.rs`.
- The independent check `checks_g08/tests/test_sign_cancellation.rs` runs:
  - the cubic on Bool vectors of length 3 to 12, where the signed sum is `2^n - 2^(n-2)` and
    equals the fixed count;
  - every involution of up to 7 points with every weight in `{-1, 0, 1}^n`, where the identity
    holds whenever the weight is reversed and fails on some unreversed case at every `n ≥ 2`.

## §4. What stays open

The involution is supplied. Finding a sign-reversing involution, or one with few fixed points,
is a search problem. It is not addressed here. For degree-3 signed sums in general it would
bear on the #P-hard counting cited in DER-193.
