# Holonomy

The source rows are rational. The theorems are integer statements. No common denominator is cleared, and no `Rat` term is constructed.

`positive_tolerances_admit_nonzero_field` needs every tolerance strictly positive and returns a nonzero integer list inside those tolerances. It does not build a rational local-green field or a nonzero holonomy on an edge-simple cycle. `tolerance_bound_sharp` is `abs(sum t) = sum t` for a nonnegative integer list, including zeros. It is not sharpness on an edge-simple cycle.

`LGGR-P003-C2`, `C3`, `C9`, `C11`, and `C12` were not given a typed fixture in this batch and stay open.
