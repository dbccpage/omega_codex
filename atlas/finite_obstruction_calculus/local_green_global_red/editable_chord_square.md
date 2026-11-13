# Editable edges on the binary chord-square

The chord-square consists of the two triangular faces `v0–v1–v3` and
`v0–v3–v2`. They share the chord `v0–v3`. Supply a binary label on each of
the five edges and a mask indicating which labels may be flipped. A vertex
labeling fits the edge labels when the XOR of the labels at each edge’s ends
equals its edge label. A fitting labeling exists exactly when both face
parities vanish, by the binary specialization of DER-133.

The repair task is to obtain such a labeling by flipping permitted edges. The
comparison class consists of all subsets of the editable edges, with cost equal
to the size of the subset. Write the initial face parities as `(s₁, s₂)`. Each
outer edge changes only the parity of its own face. The chord changes both.
Consequently the minimum is zero if both parities vanish. For a nonzero pair,
the minimum is one if an editable edge contributes that pair, and two if that
contribution is unavailable but both other contribution types are available.
The remaining cases are infeasible. Two flips of the same type cancel in the
parity calculation, so replacing them with no flips preserves the effect and
lowers the cost. Each available type can be realized by one permitted edge.

## Local repair and shared choices

If each face can choose its own edit, both faces are separately repairable while
the whole graph is infeasible exactly when the chord alone is editable and the
face parities differ. At `(1, 0)`, the first face requires flipping the chord and
the second requires leaving it alone. The odd outer parity certifies the failure
because a chord flip changes both face parities and leaves their XOR fixed.

Now also permit one outer edge of the second face to change. The two-edge edit
repairs the graph at minimum cost two, but either permitted first flip breaks
the initially flat second face. Flipping the chord first leaves the number of
nonflat faces at one. A check on the count and a check on which constraints stay
satisfied therefore give different answers about that intermediate step.

## Verification and provenance

Lean proves the minimum and its attainment, the local conflict characterization,
and the two-flip example. The live Lean classifier, the Rust parity classifier,
exhaustive vertex-label search, and locked-edge propagation agreed on all 1,024
assignment–mask pairs. Minimum costs zero, one, and two occurred in 256, 512,
and 120 cases respectively. The remaining 136 were infeasible, including 16
where the two faces were separately repairable.

The source is DER-133 in Omega Codex at `9297a5b31b0753e3445125f261b3ecadcf39946c`.
Its source record pins 19L57G1 at `217130a61a1c591d42f746f7508ffa27b6f7b03b`.
The new results concern binary labels and a supplied permission mask on that
fixed graph. The [DER-342 derivation](../../../dag/derivations/03_finite_obstruction/der_342_editable_chord_square.md)
gives the theorem dependencies, direct baseline, and commands.
