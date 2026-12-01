d=10 MUB Wall Extension Pack
============================

Standalone Python extension notes and scripts for the canonical dimension-10 MUB
wall experiment.

Baseline reference:

* Zenodo record: 20682233
* DOI: 10.5281/zenodo.20682233
* Baseline receipt:
  `public-export/evidence/d10-wall-closed-form-hunt-2026-06-11.json`

This package is an extension of that public baseline. It is not a PR and does
not require any private repository context.

Included Files
--------------

* `d10_phase_a.py` - high-precision Phase A rerun with configurable precision
  and output path.

* `evidence/d10_phase_a_460_20260620.json` - committed 460-dps receipt.
* `d10_full_clifford_census.py` - full projective `Cl(2) x Cl(5)` census.
* `d10_census_verify.py` - high-precision verification of the antiunitary hit.
* `d10_symmetry_characterize.py` - characterization of the antiunitary fixer.
* `d10_real_locus_resolve.py` - optional follow-up for the real fixed-locus
  route.

* `FINDINGS.md` - corrected status note and claim boundary.
* `CLAIM_PACKET.md` - compact claim-boundary and replay packet.
* `sha256sums.txt` - hashes for files in this package.

Superseded exploratory probes are intentionally omitted to keep the package
clean.

Setup
-----

```sh
python -m venv .venv
.venv\Scripts\python -m pip install -r requirements.txt
```

On Unix-like shells:

```sh
python3 -m venv .venv
. .venv/bin/activate
python -m pip install -r requirements.txt
```

Replay
------

The committed receipt was generated with:

```sh
D10_PHASE_A_DPS=460 D10_PHASE_A_OUT=evidence/d10_phase_a_460_20260620.json python d10_phase_a.py
```

On PowerShell:

```powershell
$env:D10_PHASE_A_DPS = "460"
$env:D10_PHASE_A_OUT = "evidence/d10_phase_a_460_20260620.json"
python d10_phase_a.py
```

Expected headline values:

```text
W10 = 0.977554318518754902764547046932516478532498129172001960635014...
stationarity residual = 4.6721e-462
|W10 - 50-digit baseline anchor| = 1.9606e-51
```

Then run the stabilizer checks:

```sh
python d10_full_clifford_census.py
python d10_census_verify.py
python d10_symmetry_characterize.py
```

The optional next-route script is:

```sh
python d10_real_locus_resolve.py
```

Corrected Status
----------------

The high-precision wall value is reproduced, but the earlier trivial-stabilizer
story does not survive the full single-qudit Clifford census. The current
status is:

```text
wall value: reproduced to dps=460
stabilizer: Z/2 antiunitary involution, not trivial
closed form: still open after real-structure reduction
MUB(10): no complete theorem authority
```

Nonclaims
---------

This package does not prove:

* that the d=10 critical value is the global wall maximum;
* that no closed form exists;
* that a complete MUB(10) exists or does not exist;
* any general MUB(n) theorem.

It is a reproducibility and route-correction package only.
