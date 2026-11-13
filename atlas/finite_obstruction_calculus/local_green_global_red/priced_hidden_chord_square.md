# The cost of observing the hidden chord

Fix the four visible outer labels and the editable-edge mask of the
[hidden chord-square](hidden_chord_square.md). Assume each of the two possible
chord completions has a repair. Supply three read prices in a common unit, one
for reading the chord label and one for reading each full face parity. Each
read has a fixed positive price and leaves the assignment unchanged.

A deterministic policy may choose its next read from previous answers. It
must finish by choosing a minimum edit for the actual completion. A policy's
observation cost is the greater of the two sums of read prices, one sum for
each completion. The least observation cost is the minimum of the three read
prices. Every instrument at that price is an optimal first choice.

To see the lower bound, the two completions start with the same visible
record. A policy that stops immediately would have to return one edit for
both. DER-338 proves that their successful edits are disjoint. The first read
therefore occurs on both paths and costs at least the least instrument price.
For attainment, buy any read at that price. The chord label distinguishes the
completions directly. Either full face parity also distinguishes them, since
it is the XOR of a known side parity and the chord. Each outcome then admits
a minimum edit, so the policy can stop after the read.

For instance, take prices 3 for the chord, 2 for the first face, and 1 for the
second face. Reading the second face gives an optimal observation cost of 1.
In the equal-cost example from DER-338 each completion needs one flip. If the
flip costs one in the same unit as the reads, the least worst-case total is
then 2. In general on the equal-cost pairs, it is the cheapest read price
plus one. The observation optimum itself charges only reads.

The Rust search evaluated 392 pairs with two feasible completions at each of
27 price triples. It matched the optimal price and the set of optimal first
reads in all 10,584 comparisons. The other 120 pairs contain a completion
with no repair, which excludes a policy that must repair both. The
[DER-339 derivation](../../../dag/derivations/03_finite_obstruction/der_339_priced_hidden_chord_square.md)
gives the proof, bounds, and reproduction commands.
