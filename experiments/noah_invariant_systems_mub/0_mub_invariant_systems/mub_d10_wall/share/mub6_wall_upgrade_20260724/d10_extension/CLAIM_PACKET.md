d=10 Wall Claim Packet
======================

Status: shareable obstruction-discipline packet

Scope: canonical dimension-10 product triple
`{Z2 x Z5, X2 x Q0, Y2 x Q1}`.

This packet is a claim-boundary and replay guide. It is not a proof system and
does not assert a complete MUB(10) theorem.

Carrier
-------

Declared carrier:

```text
dimension: 10
fixed object: canonical product triple in C^10
candidate object: one candidate fourth vector v in C^10, ||v|| = 1
observer: fourth-vector feasibility wall functional
```

This carrier is local to the declared canonical triple. It does not range over
all MUB(10) configurations.

Zero Relation
-------------

The zero relation for a fourth vector is exact mutual unbiasedness to every
vector in the fixed triple:

```text
for all fixed vectors e_i:
  |<e_i, v>|^2 = 1/10
```

Numerical stationarity, PSLQ failure, and a Clifford stabilizer census are not
ZeroRel.

Evidence In This Package
------------------------

The package supplies:

```text
high-precision critical value:
  dps = 460
  W10 = 0.977554318518754902764547046932516478532498129172001960635014...
  stationarity residual = 4.6721e-462
  |W10 - baseline 50-digit anchor| = 1.9606e-51

PSLQ search:
  no low-degree relation found in the tested menu up to degree 16
  status: evidence only

Clifford stabilizer census:
  |Cl(2)| = 24
  |Cl(5)| = 3000
  full single-qudit census = 72,000 elements
  nontrivial unitary fixers = 0
  antiunitary fixers = 1
  stabilizer status = Z/2 antiunitary involution
```

Corrected Mechanism
-------------------

The old interpretation:

```text
trivial stabilizer -> easy closed-form route probably blocked
```

is replaced by:

```text
Z/2 antiunitary real structure
-> v* can be taken in a real fixed locus
-> closed-form route remains open inside the reduced real system
```

This correction is useful, but it is not a closed-form derivation.

Replay Commands
---------------

High-precision receipt:

```powershell
$env:D10_PHASE_A_DPS = "460"
$env:D10_PHASE_A_OUT = "evidence/d10_phase_a_460_20260620.json"
python d10_phase_a.py
```

Stabilizer route:

```powershell
python d10_full_clifford_census.py
python d10_census_verify.py
python d10_symmetry_characterize.py
```

Optional next route:

```powershell
python d10_real_locus_resolve.py
```

Nonclaims
---------

This packet does not prove:

* the critical value is the global dimension-10 wall maximum;
* no closed form exists;
* a complete MUB(10) exists;
* a complete MUB(10) does not exist;
* any general MUB(n) theorem.

Terminal Boundary
-----------------

Current terminal status:

```text
corrected critical-value evidence
local canonical-triple carrier only
no global wall certificate
no complete MUB(10) authority
closed-form route open after real-structure reduction
```

The next theorem-grade artifact would be either an exact upper-bound certificate
for the d=10 wall value or an exact symbolic solution/elimination inside the
antiunitary real fixed locus.
