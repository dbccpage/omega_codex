# Checking the two-copy agreement results in dimension six

Mathematical verification supplement to Noah Erlwein’s manuscript. Extract this archive into a writable directory. Use Python 3.11 or newer and NumPy, with assertions enabled. The reference environment was CPython 3.12.14 and NumPy 2.3.5 on a 64-bit CPU. The launcher verifies the files in its manifest and extracts each calculation into a fresh temporary directory. All computations run locally. No GPU or network connection is required once you have the inputs.

## Theorem 3.2. The central product triple

For the center of the continuous family, the smallest probability that two copies agree is exactly (861 − 38√3)/4554, about 17.46118%. Exactly 36 pure states attain this value when states differing only by a global phase count once. Run this check after extracting the main ZIP. It needs no separate download.

    python -B verify.py center --receipt center.json

The center receipt identifies the family parameter, reproduces the 36 rays and their stationarity, and checks the positive Gram proof and the equality argument. For a closer inspection, unpack [the standalone center proof](proofs/T1-center-proof.zip) and read T1-RESULT.md and analytic/EQUALITY.md. In that directory, `python -B replay.py --integer-only --receipt center.json` selects integer-only products for the conditioning check. See [the reviewer checklist](REVIEWER-CHECKLIST.md) for the values to look for.

## Other checks

A short check runs the four published fixed-pair programs and both new circle-pair exclusions, including all 96 exceptional phase cases.

    python -B verify.py smoke --receipt smoke.json

To check the complete manuscript, obtain the original verification file named [mub6-wall-artifacts-v1.3.zip](https://zenodo.org/records/24637309/files/mub6-wall-artifacts-v1.3.zip?download=1) from the [v1.3 deposit](https://doi.org/10.5281/zenodo.24637309). Its SHA-256 is 57fe9a425ce49ac5519b7f460a0dbfd533e40d50541ec15561bfc3e38d177e63. Leave it zipped. Point the launcher to it, or put it next to verify.py.

    python -B verify.py full --v13 PATH/TO/mub6-wall-artifacts-v1.3.zip --receipt full.json

The full command runs the entries below in the order listed. Set --work to a short writable scratch path if the default system temporary directory is unsuitable. Allow several GB for extraction and temporary files, and tens of minutes for a complete CPU run. Individual timings vary. The family-minimum calculation used up to four workers and took about five minutes on the reference machine. The v1.3 exact complex certificate is another several-minute calculation. The other long jobs are the tip and the isolated quaternionic pairs.

| Job | What it checks |
| --- | --- |
| published | The 18 probabilities and global certificate for the isolated complex triple, the exact relative margin of all 370 rows, and the four quaternionic bases. Reads the exact v1.3 ZIP. |
| boundary | The independent all-state proof at the family boundary α=1, including its 12 equality rays. |
| center | Theorem 3.2. The exact all-state floor at α=0 and its 36 attaining rays. |
| minimum | The entire continuous-family lower bound. It replays 190 disk Gram certificates, ten levels of the outer cover, the local exclusion and the join to the 12 equality rays. |
| maximum | The location and height of the continuous-family maximum. It replays the cover and local comparisons, and the 24-ray equality orbit. |
| isolated | The 72-ray equality orbit at the isolated complex triple. Two exact-arithmetic implementations use the published matrix and witness from the v1.3 ZIP. |
| fixed-pair | The orthogonal quaternionic pair and its nonextension, with the original [v1.4 verification programs](https://doi.org/10.5281/zenodo.24640236). |
| regular | The eight singular circles, their transverse isolation, the zero-coordinate case, and the orthogonality screen on the known circle and isolated rays. |
| pairs | All 816 candidate pairs among the 384 isolated quaternionic rays. It checks the original graph and both methods excluding an arbitrary third ray. |
| circles | The two-parameter circle-pair exclusions, using exact modular ranks for the generic obstruction and outward bounds for 96 specific phase pairs. |

For example, to run only the upper extreme of the continuous family and the isolated equality proof:

    python -B verify.py maximum isolated --v13 PATH/TO/mub6-wall-artifacts-v1.3.zip

To compare every supplied file with its SHA-256 manifest without running the mathematics:

    python -B verify.py integrity

## How to inspect the evidence

The kits directory holds the component archives. The provenance directory records their SHA-256 digests and the public deposits for the two earlier results. The boundary archive writes its cap and exterior JSON with explicit UTF-8 and LF. Its nested hashes bind these writer sources and the canonical receipts. The circle-pairs directory adds the latest two programs and enclosures. The independent boundary audit deliberately overlaps part of the full family proof. The published v1.3 kit records an earlier numerical 72-ray result. The new isolated-equality proof supersedes that status.

The unconstrained optimizers used to locate promising states are unnecessary for the certified inequalities. Some checkers use NumPy to propose rational witnesses and then bound those witnesses with integer arithmetic. The proposals can differ between BLAS builds. For isolated pairs, the launcher requires both original graph-input hashes, independently reconstructs the same 816 edges among 73,536 pairs, and checks both the 624 quadratic inequalities and the 192 strict cubic upper bounds against 1/8. Its receipt records the hashes and measured bounds for the regenerated witnesses. The maximum cubic upper bound printed by the checker describes the proposals on that run. For the exceptional circle phases the launcher checks the exact set of 96 cases, input digests and strict physical inequalities, and reports separately whether a machine reproduces every coefficient.

The published job explicitly runs the v1.3 program `proofs/check_margin_exact.py`. It compares all 370 row ratios by exact cross-multiplication, returning zero-based row 23 and the open bracket (0.9999985, 0.9999987). An older diagnostic in the June checker prints a ratio of lower estimates. The exact comparison supplies the bracket used here.

The family parametrization and the classification of complex MUB triples are cited mathematical inputs. This package verifies the stated agreement results on the imported families. It does not replay the external classification or formalize the new computer-assisted proofs in Lean. The old Lean replay, which requires Lean 4.20.0 and Lake, is documented in the v1.3 ZIP and is separate from the Python commands here. The quaternionic programs exclude specified pairs and generic circle pairs. On the equal-sign curve v=iu the two known circle rays have the form (x, ix). The trace check excludes 24 phase choices on each of the four equal-sign components, 96 label/phase cases altogether. Other phases on that curve and the full exceptional set remain open, as do triples involving previously unclassified rays.

The earlier verification kits retain their authorship and license notices. The [licensing notice](LICENSE.md) identifies the terms for this release.

The [circle-pair proof](circle-pairs/CIRCLE-PAIRS.md) links to the two earlier circle and mixed-pair arguments. The [cubic trace proof](cross-checks/QUATERNIONIC-TRACE.md) links to the mathematical acceptance condition and the archived reference witness receipt. Run the verifier through the commands above so its input folders are available.
