import combinatorics.tree_edit.FiniteLowerBound
import combinatorics.tree_edit.TorusLowerBound
import combinatorics.tree_edit.RandomCode

/-!
# Binary edit-distance distortion

The nested finite-period and circle-tree constructions independently give the same
lower bound for every sufficiently large length cap, in the unrestricted real ℓ₁
space. The fixed-length conversion theorem applies to all words over any finite
alphabet within the cardinality bound, with width `M ^ 2` and length `M ^ 3`.
-/
