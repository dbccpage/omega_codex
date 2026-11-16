# Repair minima with multiple overlap charts

A finite weighted cycle chart splits at an overlap vertex into two nonempty directed arcs with a supplied root and integer potentials. For each cycle the existing DER-9152 theorem defines its complete set of independently minimizing relative overlap values as either all integers or a closed integer interval. It proves two cycles sharing exactly a root and one other vertex attain both independent minima exactly when these two sets intersect.

A mechanical search generated all 4096 subsets of the 12 directed inequalities l_i <= h_j for i != j on four independently supplied nonempty closed integer intervals. It checked all 50625 configurations with endpoints in [-2,2]. Exactly one proposed sufficient subset survived, containing all 12 inequalities. This is finite evidence only. A separate census of 11,390,625 three-cycle fixtures found that pairwise overlap and common overlap agree.

Prove or refute these survivor claims, formulate the strongest justified exact conditional theorem and give checked Lean 4 core proof sketches without Classical.choice:
1. Any finite family of sets that are either all Int or nonempty closed integer intervals has a common point exactly when every pair intersects. Explain the empty family and invalid intervals.
2. For any finite family of supplied directed split-cycle charts sharing precisely the root and the one overlap vertex, and no other vertices across different charts, independent minima are simultaneously attainable exactly when every pair is jointly attainable. Identify the finite indexing, ordered charts, potential gluing, zero prices and witness construction needed.
3. In the fixed four nonempty interval condition grammar above, show each of the twelve cross-inequalities is independently necessary. Supply a compact counterexample for deleting any one, and distinguish the grammar minimum from any unrestricted logical lower bound.
4. Give an exact bounded Rust oracle distinct from the theorem proof, and identify the smallest cycle-claim instance or assumption that breaks the generalization when chart intersections exceed the declared root and overlap.

Separate definitions, assumptions, proof obligations, constructive witness extraction and anything you cannot justify. Do not infer receipt authority, phase choice, or any physics.
