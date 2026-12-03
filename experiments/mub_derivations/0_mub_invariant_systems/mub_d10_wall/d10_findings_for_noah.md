d = 10 MUB wall — corrected status after full Clifford census
=============================================================

This note supersedes the earlier draft titled "a structural no-go for the easy
closed form." The high-precision wall value survived independent reproduction;
the claimed trivial stabilizer did not.

Current typed claim
-------------------

For the canonical d = 10 triple `{Z2 x Z5, X2 x Q0, Y2 x Q1}`, the current
result is:

* a high-precision fourth-vector feasibility critical value/lower-bound witness;
* a corrected full single-qudit Clifford stabilizer census;
* an open closed-form problem with a concrete Z/2 real-structure reduction;
* not a certified global wall maximum;
* not a MUB(10) existence or nonexistence theorem.

Provenance / extension relationship
-----------------------------------

Baseline source: Noah/Invariant Systems, Zenodo record `20682233`
(`10.5281/zenodo.20682233`), specifically
`public-export/evidence/d10-wall-closed-form-hunt-2026-06-11.json`.

This note is an extension of that baseline, not an independent discovery claim.
It improves the baseline by raising the precision/PSLQ attack beyond the
published 60-dps receipt, adding the Schmidt-discriminant recognition target,
and completing the full `Cl(2) x Cl(5)` stabilizer census. The extension changes
the closed-form search route but does not change the authority ceiling.

Reproduced value
----------------

The dps=460 rerun of `d10_phase_a.py` gives:

Committed receipt:
`mub_d10_wall/evidence/d10_phase_a_460_20260620.json`

Replay command:

```sh
D10_PHASE_A_DPS=460 D10_PHASE_A_OUT=evidence/d10_phase_a_460_20260620.json python d10_phase_a.py
```

```text
W10 = 0.977554318518754902764547046932516478532498129172001960635014...
stationarity residual = 4.6721e-462
|W10 - Noah_50_digit_anchor| = 1.9606e-51
```

The value claim is therefore stronger than the original email's 430-digit
claim. It remains a critical value/lower-bound witness unless an exact d = 10
upper-bound certificate is supplied.

Additional reproduced quantities:

| quantity | value prefix |
|---|---|
| `mu` | `0.020201113333120587511907657760735169320751683745198235...` |
| `lambda_plus` | `0.6046788317556670356001775277372551057295599245226...` |
| `lambda_minus` | `0.3953211682443329643998224722627448942704400754774...` |
| `schmidt_disc` | `0.0438306312709249815790264107390874012440007378332...` |

PSLQ still finds no low-degree relation in the tested pentagon-radical menu up
to degree 16. This is evidence only; PSLQ failure is not a proof of no closed
form.

Corrected stabilizer statement
------------------------------

The earlier statement

```text
the maximizer has trivial stabilizer
```

is false under the full single-qudit Clifford census.

The corrected census result is:

```text
|Cl(2)| = 24
|Cl(5)| = 3000
full single-qudit census = 72,000 elements
nontrivial unitary fixers = 0
antiunitary fixers = 1
```

The surviving antiunitary is a genuine nonscalar Clifford real structure:

```text
K = conjugation after (HXZ tensor V)
K^2 = I
real fixed-locus dimension = 10 of 20
```

So the stabilizer is `Z/2 = {I, K}` in the unitary-plus-antiunitary
single-qudit Clifford search: no nontrivial unitary fixer, one antiunitary
involution.

What this changes
-----------------

The old mechanism

```text
trivial stabilizer -> spontaneous symmetry breaking -> structural no-go for the easy closed form
```

must be replaced by:

```text
Z/2 antiunitary real structure -> v* can be taken real in a K-basis -> closed-form route remains open inside a 9-real-DOF gauge-fixed locus
```

This does not prove an easy closed form exists. It also does not prove no easy
closed form exists. It gives the next bounded problem: solve or eliminate the
stationarity equations inside the real fixed locus of `K`, then rerun exact
recognition/elimination there.

Authority boundary
------------------

Accepted evidence:

* `d10_phase_a.py` reproduces the critical value at dps=460.
* `d10_full_clifford_census.py` closes `Cl(2) x Cl(5)` at 72,000 elements.
* `d10_census_verify.py` verifies the antiunitary hit against a polished
  high-precision maximizer before float64 Clifford comparison.

* `d10_symmetry_characterize.py` identifies the antiunitary involution and its
  real fixed-locus dimension.

Still missing:

* exact upper-bound certificate proving this critical value is the global d = 10
  wall;

* exact closed-form derivation or elimination in the Z/2 real locus;
* complete eleven-basis MUB(10) witness or proof-carrying no-go certificate.

The corrected status is therefore:

```text
status: corrected critical-value evidence
wall value: reproduced to dps=460
stabilizer: Z/2 antiunitary involution, not trivial
closed form: open after real-structure reduction
MUB(10): no complete theorem authority
```
