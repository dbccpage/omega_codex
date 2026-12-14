# Woland

Woland-only Lean lives in this directory.  The repair modules below are
deliberately small, core-Lean kernels:

- `AdditiveRepair.lean` proves exact integer aggregate replacement and delta
  telescoping.  It does not certify rounded floating-point arithmetic.
- `ProjectionCertificate.lean` records consequences of explicitly supplied
  projection laws.  It makes no existence, basis, norm, or canonicality claim.
- `DirectedSystem.lean` records finite directed carriers, compatible report and
  demand maps, and coherent obstruction sections.
- `GradedFactorization.lean` records a depth-indexed report and a concrete
  obstruction certificate; it intentionally does not pretend to define an
  iterated `Joint` without fixing its changing codomain.
- `Operads.lean` and `Operads/` are the operad kernel moved from
  `OmegaEngine/Moscow/Operads`. The module path is `Aleph.Woland.Operads`.

The modules have no Mathlib dependency.  Analytic, physical, and runtime
claims remain outside this directory until their assumptions are stated and
proved explicitly.
