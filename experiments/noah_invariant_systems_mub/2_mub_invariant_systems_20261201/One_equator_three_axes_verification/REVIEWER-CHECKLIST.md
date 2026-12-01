# Referee checks for the agreement bounds

Run these commands in the extracted verification package. Append `--receipt filename.json` to save a machine-readable record. The [README](README.md) gives the requirements, the public v1.3 input and the complete command.

| Result | Check | What to inspect |
| --- | --- | --- |
| Fixed isolated complex triple | `python -B verify.py published isolated --v13 PATH/TO/mub6-wall-artifacts-v1.3.zip` | The attaining state, the 370-row margin and the complete orbit of 72 equality rays. |
| Family boundary and minimum | `python -B verify.py boundary minimum` | The boundary certificate, family cover, local comparison and all 12 equality rays. |
| Central product triple, Theorem 3.2 | `python -B verify.py center` | The exact value (861 − 38√3)/4554, the SOS lower bound for every pure state at the center, and all 36 equality rays. |
| Family maximum | `python -B verify.py maximum` | The cover, local comparisons and 24 equality rays. |
| Exhibited quaternionic pair | `python -B verify.py fixed-pair` | The four unbiased bases, an orthogonal pair and nonextension of that pair. |
| Known quaternionic circles and isolated rays | `python -B verify.py regular pairs circles` | Eight distinct ray circles, all 816 isolated candidate pairs, and the stated circle exclusions. The remaining exceptional phases and unclassified rays remain open. |

## Reading the center receipt

The center block in the outer JSON contains the complete standalone result under `proof`. Inspect `checks.center` for α=0, `checks.orbit` for the algebraic attainment and the 36 distinct rays, and `checks.jets` for 132 independent constraints on 1,048 coefficients. The resulting kernel dimension is 916. The conditioning and bridge checks establish that the coefficient map reaches this kernel and bound the change required to produce the exact target. The rigorous correction is below 2.82 × 10⁻⁸. Before correction every reduced Gram block has smallest eigenvalue greater than 1/512, so positivity survives that change.

The equality check verifies that cubic evaluation has rank 36, leaving 20 vanishing cubics. Their linear multiples have rank 90 in degree four. The proof note explains why this excludes additional minimizing rays. The standalone program checks the ranks with explicit nonzero minors modulo 1009 and 1033.

The center proof covers the fixed central complex triple. The endpoint and family-extremum checks establish their own bounds separately.
