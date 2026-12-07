# Majorana Non-Claims

This project does **not** claim:

1. physical generation of Majorana zero modes,
2. construction of Majorana hardware,
3. replacement of topological quantum hardware,
4. room-temperature Majorana operation,
5. universal quantum speedup,
6. efficient classical simulation of arbitrary quantum systems,
7. solution of the generic fermion sign problem,
8. experimental verification of any vendor's device,
9. certification from floating-point numerical checks.

Added 2026-08-05, with the homology-correct tetron carrier:

10. **no $\ell^1$ versus $\ell^2$ separation.** Over GF(2) with $\{0,1\}$ entries,
    $\|v\|_p^p = \operatorname{wt}(v)$ for every $p$, so $\ell^1$ and $\ell^2$
    minimisation coincide *identically*, at every Betti number. What
    $\dim H^1 \ge 2$ buys is **class typing**, not a norm gap. The real-valued
    $\ell^1$-vs-$\ell^2$ Hodge comparison is a different object and lives
    elsewhere;
11. **no syndrome decoding.** $\Phi_1$ on an `OpenObstruction` is the
    gauge-minimal residual weight, not the minimum-weight error consistent with
    the observed syndrome;
12. **no claim that the cohomological timing beats a dense eigensolve at the
    same task.** The two answer different questions — a parity class versus a
    spectrum. The comparison bounds cost at matched MZM count, not capability;
13. **no physical tetron.** A "tetron" here is a 2-cell of a declared finite
    carrier, under an explicit corner-shared-MZM idealization. It is an
    interpretation of the algebra, not evidence about a device.

It claims only:

> Given a declared finite GF(2) parity/coherence carrier, the terminalizer
> classifies a residual as `Exact`, `ClosedResidual`, or `OpenObstruction` and
> emits replayable algebraic evidence. When the carrier has $\dim H^1 > 0$ and
> the $\ell^1$ coset search completes within its budget, the classifier
> additionally names the cohomology class and certifies its minimum-weight
> representative, and reports that terminal as `TypedHarmonic`. When the search
> is capped it reports `ClosedResidual` instead — it never asserts a minimum it
> did not compute.
