Deep MUB Run Terminalization Ledger
===================================

This ledger records the current autonomous run boundary.

Executable report:

```text
cargo run -p mub --bin mub_deep_run -- --crate-root <omega_engine/crates/mub>
```

The report currently emits terminal state `TypedRefusal` for the all-N request.

d=6 Pinned T0
-------------

Lower bound: replayed locally by `cargo test -p mub attainment_lower_bound_holds`.
The executable deep-run report also replays it through `verify_attainment` and
records `overlaps_checked = 18` with democratic counts `[2,2,2]` for each fixed
basis.

Clean-room lower-control: `omega_native::composite_controls` verifies three
tensor-product MUBs in d=6 exactly. This is a lower-control only, not a complete
seven-basis construction or a no-go proof.
`omega_native::composite_tensor_family_gate` verifies the paired product-basis
count formula for this composite target: factor controls with counts 3 and 4
yield `min(3, 4) = 3` product bases, leaving the complete-target gap `3 < 7`.
`omega_native::composite_completion_gate` records the complete-target basis gap
`3 < 7` and rejects promotion unless an exact seven-basis witness or no-go
certificate is replayed.

Upper bound: target is wired through `verify_global_certificate`, but local replay
cannot run because the loaded Q and PSD witness artifacts are absent:

* `public-export/evidence/global-wall-certificate-Q-exact.json.gz`
* `public-export/evidence/global-wall-certificate-psd-witness.json`

Terminal status: missing proof obligation, not mathematical refutation.

Full MUB(6)
-----------

The pinned T0 wall does not range over all triples. Missing obligations:

* local replay of the pinned upper-bound artifacts;
* exhaustive cover or classification of admissible MUB(6) triples;
* certified transport from T0 to every covered triple class;
* basis-gluing theorem from fourth-vector obstruction to complete-set nonexistence.

`omega_native::basis_gluing_gate` records this bridge as a separate gate. It
rejects pinned-wall or H-lane evidence unless cover, transport, overlap
compatibility, ZeroRel/terminalizer preservation, classwise obstruction, and the
gluing theorem are all present.

Terminal status: missing proof obligation. No full MUB(6) solution is claimed.

MUB(10)
-------

Current d=10 material includes an exact lower-control but not a complete theorem.
Missing obligations:

* complete d=10 carrier and equivalence policy;
* declared repair group and observer for the complete eleven-basis target;
* exact complete witness or no-go certificate with independent replay;
* separation of numerical discovery from proof path.

Discharged sub-obligation:

* exact Q(zeta_120) lower-control field verifies three tensor-product MUBs in
  d=10.

* the composite tensor-family gate records the paired product-basis count
  `min(3, 6) = 3`, leaving the complete-target gap `3 < 11`.

The composite completion gate records the complete-target basis gap `3 < 11`
and rejects promotion unless an exact eleven-basis witness or no-go certificate
is replayed.

Terminal status: missing proof obligation. No complete MUB(10) theorem is
claimed.

MUB(n)
------

No dimension-parametric carrier, ZeroRel, repair class, or certificate family is
present.

Discharged finite sub-obligation:

* `omega_native::composite_tensor_family_gate` verifies the current composite
  min-factor lower-control theorem for d=6, d=10, and d=26, while rejecting
  promotion from those lower-controls to complete composite authority.

* `omega_native::prime_controls` verifies a complete d=7 quadratic Weyl MUB in
  Q(zeta_28), using the exact quadratic Gauss normalization for `sqrt(7)`.

* `omega_native::prime_controls` verifies a complete d=11 quadratic Weyl MUB
  in Q(zeta_44), using the exact quadratic Gauss normalization for `sqrt(11)`.

* `omega_native::prime_controls` verifies a complete d=13 quadratic Weyl MUB
  in Q(zeta_52), using the exact quadratic Gauss normalization for `sqrt(13)`.

* `omega_native::odd_prime_gauss_certificate_gate` aligns the declared d=7,
  d=11, and d=13 exact Hilbert controls with the odd-prime Weyl schema,
  requiring exact `sqrt(p)` normalizers, nontrivial linear character-sum
  cancellation, quadratic Gauss-norm checks, and `p + 1` basis counts.

* `omega_native::odd_prime_power_controls` verifies a complete d=9
  trace-character MUB over GF(9) in Q(zeta_24), with 10 bases, 450 exact
  orthonormality checks, and 3645 exact cross-basis unbiasedness checks.

* `omega_native::odd_prime_power_controls` verifies a complete d=25
  trace-character MUB control over GF(25) in Q(zeta_120), with 26 bases, 8450
  exact orthonormality checks, and 203125 exact cross-basis unbiasedness checks
  discharged by trace-linear and quadratic Gauss-norm certificates.

* `omega_native::odd_prime_power_controls` verifies a complete d=27
  trace-character MUB control over GF(27) in Q(zeta_24), with 28 bases, 10584
  exact orthonormality checks, and 275562 exact cross-basis unbiasedness checks
  discharged by trace-linear and quadratic Gauss-norm certificates.

* `omega_native::odd_prime_power_controls` verifies a complete d=49
  trace-character MUB control over GF(49) in Q(zeta_28), with 50 bases, 61250
  exact orthonormality checks, and 2941225 exact cross-basis unbiasedness
  checks discharged by trace-linear and quadratic Gauss-norm certificates.

* `omega_native::finite_projector_control` verifies sampled
  characteristic-two projector controls for d=4, d=8, d=16, and d=32 from exact
  Hilbert transport plus a closed finite CODA-MUR projector ledger.

Open odd-prime and odd-prime-power family obligations:

* the odd-prime Gauss-certificate gate is finite-only for declared primes and
  still needs parametric coefficient fields, dimension-parametric Hilbert
  transport, and CODA-MUR loss ledger obligations before it can become a family
  component.

* d=9, d=25, d=27, and d=49 are now declared complete controls, and the
  odd-prime-power finite-field theorem gate now accepts the Lean-backed field,
  AddChar, and quadratic Gauss layer. The parametric gate also records a Lean
  unnormalised trace-character phase-overlap kernel plus Complex `1/sqrt(q)`
  normalization algebra, finite-function Hilbert phase-vector transport, and a
  Complex coefficient scalar package with an algebraic coefficient-field
  contract surface. The primitive Complex additive-character existence theorem
  is packaged into an existential Complex finite-function `q+1` MUB family
  theorem. It also records
  coordinate-equivalence transport for finite-function MUB identities and a
  structured finite Complex MUB family object plus a finite-function CODA-MUR
  coordinate ledger preserving cardinality, inner products, ZeroRel, and
  squared overlaps, and a finite-function terminalizer coordinate ledger
  preserving the complete basis/label profile and ZeroRel boundary. It also
  packages those coordinate-equivalence data as a finite-function Hilbert-basis
  transport object and a finite-function CODA-MUR zero-loss ledger, and records an
  algebraic Hilbert-basis transport contract surface for lifted vectors and
  inner products plus an algebraic CODA-MUR loss-ledger contract surface and an
  algebraic terminalizer-preservation contract surface for complete basis,
  ZeroRel, and squared-overlap profiles.
  The route still needs
  `omega_native::odd_prime_power_parametric_gate` to accept algebraic
  coefficient-field, algebraic Hilbert-transport, dimension-parametric
  CODA-MUR-ledger, and terminalizer theorem families before it can become an
  all-odd-`p^k`
  certificate component.

* `MUB/AdditiveCharacter.lean` now records the finite
  translation-cancellation sublemma for nontrivial character sums.

* `MUB/FiniteFieldCharacters.lean` records finite-field AddChar linear
  orthogonality and primitive Complex additive-character existence.

* `MUB/FiniteFieldFamily.lean` records odd-prime-power finite-field family
  witnesses with cardinality `p^k` and characteristic `p`.

* `MUB/QuadraticGaussReduction.lean` records the quadratic Gauss
  autocorrelation and complex squared-norm theorem over finite
  odd-characteristic fields.

* `MUB/HilbertPhaseTransport.lean` records the same-slope orthogonality and
  cross-slope squared-norm overlap kernel for unnormalised trace-character
  phase vectors.

* `MUB/HilbertPhaseNormalization.lean` records the Complex `1/sqrt(q)`
  normalization algebra for those phase vectors.

* `MUB/ComplexCoefficientScalars.lean` records the primitive Complex additive
  character, sqrt-card normalizer, and exact normalizer norm identity as a
  Complex coefficient scalar precursor.

* `MUB/AlgebraicCoefficientFieldContract.lean` records the contract surface a
  future algebraic coefficient field must satisfy, without proving existence of
  such a field family.

* `MUB/HilbertPhaseVectors.lean` records the finite-function Hilbert
  phase-vector transport for computational and trace-character bases.

* `MUB/HilbertMubFamily.lean` records the existential Complex finite-function
  `q+1` MUB family theorem for those bases.

* `MUB/HilbertTransportEquiv.lean` records coordinate-equivalence transport of
  finite-function Hilbert inner products, ZeroRel equations, squared overlaps,
  and the existential `q+1` family.

* `MUB/HilbertMubStructure.lean` records a reusable finite Complex MUB family
  object and transports that object along coordinate equivalences.

* `MUB/AlgebraicHilbertBasisTransportContract.lean` records the object-level
  algebraic Hilbert-basis transport contract without proving the uniform
  transport theorem.

* `MUB/AlgebraicGtmurLossLedgerContract.lean` records the algebraic CODA-MUR
  loss-ledger contract surface without proving the dimension-parametric ledger.

* `MUB/AlgebraicTerminalizerPreservationContract.lean` records the algebraic
  terminalizer-preservation contract surface without proving the
  dimension-parametric terminalizer theorem.

* `MUB/FiniteFunctionGtmurLedger.lean` records a finite-function CODA-MUR
  coordinate ledger for coordinate-cardinality, Hilbert inner-product,
  ZeroRel, and squared-overlap preservation.

* `MUB/FiniteFunctionTerminalizer.lean` records a finite-function terminalizer
  coordinate ledger for complete basis/label profile, Hilbert inner-product,
  ZeroRel, and squared-overlap preservation.

* `MUB/FiniteFunctionHilbertBasisTransport.lean` records a finite-function
  Hilbert-basis transport object for coordinate equivalence, transported
  complete MUB families, basis identities, ZeroRel, and squared-overlap
  preservation.

* `MUB/FiniteFunctionGtmurLossLedger.lean` records a finite-function CODA-MUR
  zero-loss ledger for coordinate-cardinality, vector, inner-product,
  ZeroRel, same-basis, and cross-basis profiles.

Open characteristic-two family obligation:

* `MUB/CharacteristicTwoWeylBoardContract.lean` records the characteristic-two
  Weyl-board spread contract surface for isotropic lines, zero intersections,
  and nonzero cover without proving the all-`2^k` construction theorem.

* `omega_native::char_two_parametric_gate` rejects promotion from those samples
  to all `2^k` dimensions until the uniform binary-field family, spread,
  spectral/projector/Hilbert transport, positivity, CODA-MUR loss ledger, and
  terminalizer-preservation theorems are supplied.

The CODA-OR/CODA-CS abstraction route is executed through
`omega_native::gtor_gttc_gate`. It is discarded because current finite evidence
lacks terminalized descent for every component, representation edge
certificates, directed gluing, query-relative authority, and a uniform
certificate family.

Terminal status: typed refusal for a general theorem.
