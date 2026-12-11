# Woland

Woland-only Lean lives in this directory.  These modules are deliberately
small, core-Lean repair kernels:

- `AdditiveRepair.lean` proves exact integer aggregate replacement and delta
  telescoping.  It does not certify rounded floating-point arithmetic.
- `ProjectionCertificate.lean` records consequences of explicitly supplied
  projection laws.  It makes no existence, basis, norm, or canonicality claim.

The modules have no Mathlib dependency.  Analytic, physical, and runtime
claims remain outside this directory until their assumptions are stated and
proved explicitly.
