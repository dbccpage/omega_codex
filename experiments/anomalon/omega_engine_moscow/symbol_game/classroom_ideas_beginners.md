# Classroom ideas for Track 000

**AuthorityEffect:** None.

One teaching sequence from the beginners folder. The concept notes, notebooks, storyboards, and system notebooks stay where they are. Each class uses one idea, one board move, and one check. A passing check is a classroom observation on the stated example. It is not a theorem and it does not authorize a later claim.

## Class 1. Marks, then packets

Lessons 01–10. Notebooks of the same numbers. System notebook `01_marks_and_packets.ipynb`. Storyboards for a short recording of the same move.

1. Start from a blank sheet. The only legal mark at the first stage is `<>`. Ask what is absent: no letter, no inside, no name.
2. Close a boundary. Three chalk lines trap a pebble. One line does not. Write `<>` as the closed empty mark, then `<0>` as a named atom.
3. Cross twice and return. `not (not x)` is the same classroom picture as two jumps over a rope. Do not call this a physical law.
4. Drop commas. `op<<a><b>>` separates children by shells. `op<>` is an empty box. Nested boxes are a tree: leaves are `<>` and atoms, branches are `op<...>`.
5. Read with one look ahead: `op<` opens a box, `<` then an empty word is `<>`, `<` then a word is an atom.
6. Pass three gates in order. The string parses. The stage allows it. Level 0 allows only `<>`. `<2>` can parse and still be inactive.
7. Lift only what the stage already holds. `u_0` keeps `<>`. Calling it on `<0>` is refused. New structure does not silently come back down. System notebook `02_lifts_and_non_descent.ipynb` belongs here.

Check: each student writes one accepted string and one refused string for level 0, and says which gate failed.

## Class 2. Dots, bridges, and a loop

Lessons 11–14. System notebook `03_edges_and_parallel_cells.ipynb`.

1. Draw vertices 0, 1, 2 and directed bridges `e0 = (0,1)`, `e1 = (1,2)`, `e2 = (2,0)`.
2. A 1-chain is a whole-number tally of those bridges. The loop `z = e0 + e1 + e2` has boundary zero: each vertex is left once and entered once.
3. A 1-cochain assigns a rational step to each bridge. Use `c = (2, -1, 0)`.
4. Circulation is the sum of the steps around `z`. Here `2 + (-1) + 0 = 1`. Call that mismatch `Phi_1` on this example only.

Check: change one arrow's direction and recompute the boundary. If a vertex is entered twice, it is not this cycle.

## Class 3. You cannot erase the mismatch by moving the floor

Lessons 15–19. System notebook `04_costs_and_ties.ipynb`.

1. Give each vertex a height `phi`. An edge then gains `phi(head) - phi(tail)`. Adding those gains to `c` is a gauge move.
2. Around the closed loop the gains cancel. The circulation stays `1`. That is the telescoping check on this triangle.
3. The elevator move changes one vertex only. Show which two edges move, and that the loop sum does not.
4. Separate two numbers. The section defect is how badly the current heights fit the steps. `Phi_1` is the best fit under vertex-height moves. Lowering the defect by a local move is not the same as removing the obstruction.
5. A nonzero circulation means these edge steps are not a pure height difference. A witness that the remaining cost cannot fall further applies only to the declared carrier, weights, and allowed moves.

Check: students add any three vertex heights, recompute the three edge gains, and show the loop sum is unchanged.

## Class 4. A referee, then a filled triangle

Lessons 20–22.

1. One student proposes a new step tuple. The host recomputes the boundary and the circulation. The proposer's own verdict has no force.
2. Accept a move only when the recomputed cost does not rise. Reject a move that reports a lower cost than the host gets.
3. Fill the triangle. A 2-simplex has the three edges as its boundary. The boundary of a boundary is zero on this face: filling does not invent a new loop.
4. Glue two triangles along one edge with opposite orientations. That edge cancels in the outer boundary. Face fluxes add. This is the classroom picture of Stokes on these two faces, not a continuum theorem.

Check: the host rejects one forged "admitted" slip whose recomputed circulation still equals 1.

## Class 5. Curvature, a receipt, and what the ladder does not say

Lessons 23–25.

1. Flat triangles can still leave a corner gap when glued. The deficit sits at the hinge, not inside a face. Keep this as a discrete angle count. Do not import 4-dimensional holonomy from the picture.
2. Pack the state in four fields and a SHA-256 digest so a changed verdict no longer matches the bytes. This envelope is a local teaching record. It is not a general packet standard.
3. Walk the ladder once: empty mark, atom and box, stage gate, loop, obstruction that gauge moves do not kill, referee, filled faces, deficit, digest.
4. State the limit in the room. The arithmetic is exact and rational on the examples above. These examples are combinatorial models. They do not establish a physical continuum, a unique repair, or a claim outside the stated carrier.

Check: each student names one thing the ladder shows on the triangle and one thing it does not show.
