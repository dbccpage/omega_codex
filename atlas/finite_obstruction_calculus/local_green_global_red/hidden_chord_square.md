# A hidden chord can conceal the repair even when the cost is known

Take the [binary chord-square with editable edges](editable_chord_square.md).
Reveal the four outer labels and the editable-edge mask. The shared chord has
two possible labels, `0` and `1`. A deterministic repair policy must choose one
set of permitted flips from its report, before receiving any feedback. Its task
is to make both face parities zero, with cost one per flipped edge.

Let the visible side parities be the XORs of the two outer labels on each face.
The two chord completions have the same finite minimum exactly when these side
parities differ and each face has at least one editable outer edge. The common
minimum is one. The chord’s permission has no effect on this criterion.

For example, set the label of `e01` to one and the other three visible labels
to zero. Permit exactly `e01` and `e32` to be flipped. With chord label zero,
the face parities are `(1, 0)` and the unique minimum edit flips `e01`. With
chord label one, they are `(0, 1)` and the unique minimum edit flips `e32`.
If more than one outer edge is editable on a face, its minimum may have several
single-edge realizations. The successful edit sets for the two completions are
disjoint for every mask. The reason is that the same edit adds the same pair of
parity changes to both completions, which already differ in both parities.

## Which observation resolves the repair?

When both completions are feasible, a report permits a correct minimum edit
for each completion exactly when it has different values on them. If the report
is identical, the policy returns the same edit, which cannot repair both. If the
report separates them, it can select a minimum edit from the corresponding set.
This argument also applies to choosing any successful edit.

Reading the chord or either full face parity supplies one sufficient bit. A
full face parity is the visible side parity XOR the hidden chord, so the chord
can be recovered by XORing with the known side parity. The outer parity, which
is the XOR of the two full face parities, has the same value for both
completions. In the equal-cost cases, reporting the minimum cost also gives
the same value for both. The minimum of one bit here concerns the number of
report values required on a fixed, feasible pair. The report is supplied and
its acquisition cost is open.

## Finite check

Of the 512 visible-label and permission-mask pairs, both completions were
feasible in 392, exactly one was feasible in 104, and neither was feasible in
16. Among the 392, 144 had equal minima of one and 248 had unequal minima.
The live Lean minimum-edit sets agreed with direct Rust vertex-label search on
all 1,024 completions. The
[DER-338 derivation](../../../dag/derivations/03_finite_obstruction/der_338_hidden_chord_square.md)
gives the proof outline, evidence, and reproduction commands.
