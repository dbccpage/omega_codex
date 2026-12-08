FAMILY: quantum
# Stage 6 Problem 4 (DER-14603): Contextuality as nonzero H1Z2 class and the classical sector as idempotent Z/2-linear zero-class retraction

Freeze this text as `claim_v1` for Stage 6 Problem 4 (`DER-14603` on `R4`). No file in `dag/` or `lean4/` is modified by a `swarm3` run.

## Setting and structures

Stage 5 `DER-14501` (`WitnessedDifference.CechContextCohomology`) placed finite `Z/2` context-cover parity equations (`DER-116`, `DER-52`) into `H1Z2 sys := Quotient (z2CohomSetoid sys)` with `glues_iff_class_zero : (exists x, sys.d0Mod2 x = t) <-> classZ2 sys t = zeroClassZ2 sys`. Stage 6 characterizes the classical (globally gluable) cochain sector inside `Fin sys.numCtxs -> Bool` as the fixed-point locus of a constructive `Z/2`-linear idempotent zero-class retraction, mirroring `DER-12400` (`cexp`) on the context-cochain side:

1. **Constructive `ClassicalRetraction sys`:**
   - Given `sys : Z2CochainSystem`, a `ClassicalRetraction sys` supplies a section map `sectionOf : (Fin sys.numCtxs -> Bool) -> (Fin sys.numVars -> Bool)` such that `retractTarget (t : Fin sys.numCtxs -> Bool) : Fin sys.numCtxs -> Bool := sys.d0Mod2 (sectionOf t)` fixes every coboundary (`forall x, sys.d0Mod2 (sectionOf (sys.d0Mod2 x)) = sys.d0Mod2 x`) and preserves bitwise `xor` (`forall t1 t2 j, retractTarget (fun k => t1 k ^^ t2 k) j = (retractTarget t1 j ^^ retractTarget t2 j)`).
   - Define the residual contextual defect 1-cochain `contextualDefect R t : Fin sys.numCtxs -> Bool := fun j => R.retractTarget t j ^^ t j`.

## Claim QM4

Establish each part in Lean 4.33.0 core (`#print axioms` within `{propext, Quot.sound}`):
1. **Idempotence, zero-class image, fixed-point classical characterization, and defect preservation:** For any `R : ClassicalRetraction sys` and `t : Fin sys.numCtxs -> Bool`, establish:
   - `retractTarget_zero : R.retractTarget (fun _ => false) = (fun _ => false)`,
   - `retractTarget_idem : R.retractTarget (R.retractTarget t) = R.retractTarget t`,
   - `retractTarget_glues : exists x, sys.d0Mod2 x = R.retractTarget t`,
   - `classZ2_retractTarget_zero : classZ2 sys (R.retractTarget t) = zeroClassZ2 sys`,
   - `retractTarget_eq_self_iff_class_zero : R.retractTarget t = t <-> classZ2 sys t = zeroClassZ2 sys`,
   - `classZ2_contextualDefect_eq : classZ2 sys (contextualDefect R t) = classZ2 sys t`, and
   - `contextualDefect_nonzero_iff_contextual : (exists j, contextualDefect R t j = true) <-> classZ2 sys t != zeroClassZ2 sys`.
2. **Explicit `ClassicalRetraction` instances on all three `DER-116` benchmarks:** Construct explicit `Z/2`-linear retractions without choice on:
   - **Mermin-Peres (`mpRetraction` on `mpSys`, `9` vars / `6` ctxs, `rank = 5`):** verify single-context defect support on `mpTarget` (weight `1` defect concentrated on the frustrated context) and zero defect (`mpRetraction.retractTarget mpEvenTarget = mpEvenTarget`) on `mpEvenTarget`;
   - **GHZ (`ghzRetraction` on `ghzSys`, `6` vars / `4` ctxs, `rank = 3`):** verify single-context defect support on `ghzTarget` and zero defect on `ghzFlippedTarget`;
   - **3-window Specker parity cover (`speckerRetraction` on `speckerSys`, `3` vars / `3` ctxs, `rank = 2`):** verify single-context defect support on `speckerTarget` and `speckerAllOddTarget`, and bridge the classical fixed-point locus to `CompleteLocalGlobalSystem` (`DER-14502`).

## Finite census (`checked_*` Rust test)

In the standalone integer-only Rust test file (`checked_*` and `try_from` only, zero floats), exhaustively evaluate `retractTarget` and `contextualDefect` across all `2^6 = 64` Mermin-Peres targets (`32` classical fixed points with defect `0` vs `32` contextual targets with nonzero defect in the single nontrivial `H^1` coset), all `2^4 = 16` GHZ targets (`8` classical vs `8` contextual), and all `2^3 = 8` Specker targets (`4` classical vs `4` contextual), checking `Z/2`-linearity, idempotence, and minimum Hamming weight `1` of the contextual defect on `mpTarget`, `ghzTarget`, and `speckerTarget`.

## Deliverable

One exact finite/core statement and its terms; standalone integer-only `checked_*` Rust test file; standalone core-only Lean 4.33.0 file naming all selected declarations in `lean_theorems`; a `statement500` summary; and one required JSON record block.
