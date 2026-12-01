Mechanism inventory template (public-safe)
==========================================

Use this table on any experimental claim packet so precision work cannot silently  
upgrade into a theorem.

| Slot | Fill for your claim |
|---|---|
| **Primitive Difference** | What non-sameness is measured? |
| **Structure / carrier** | Exact object (triple, vector, field, …) |
| **ZeroRel** | What counts as exact success? |
| **Observer / profile** | Gauge / chart / norm used |
| **Witness** | Replay command + hash |
| **Residual** | What remains if ZeroRel fails? |
| **Quotient** | If used, how is it formed? |
| **CompletionLaw** | Named completion or N/A / OracleNeeded |
| **AuthorityEffect** | Must be None unless a separate authority contract exists |

Instantiation for this pack’s d=10 critical value
-------------------------------------------------

| Slot | Value |
|---|---|
| Primitive Difference | Stationarity residual of the wall functional vs exact MU ZeroRel |
| Structure / carrier | Canonical product triple in \(\mathbb{C}^{10}\); candidate fourth unit vector |
| ZeroRel | Exact \(|\langle e_i,v\rangle|^2=1/10\) for all fixed vectors (not float) |
| Observer | Fourth-vector feasibility wall functional on the declared triple |
| Witness | `d10_phase_a.py` at 460 dps + JSON receipt + SHA256 |
| Residual | Critical-value / lower-bound witness only; not global max certificate |
| Quotient | N/A for this numerical residual |
| CompletionLaw | N/A (no continuum completion claim) |
| AuthorityEffect | **None** |
