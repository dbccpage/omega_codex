MUB Deep-Run Report Contract
============================

Executable target:

```text
cargo run -p mub --bin mub_deep_run -- --crate-root <omega_engine/crates/mub>
```

The command emits JSON from `mub::deep_run::run_deep_mub`. The report is the
current terminalization surface for the prompt in `unified_mub_prompt.md`.
It includes the Omega-native operator ladder from
`mub::omega_native::operator_ladder`, the exact finite controls from
`mub::omega_native::prime_controls`, `mub::omega_native::d10_controls`, and
`mub::omega_native::odd_prime_power_controls`, the composite tensor-family
lower-control gate from
`mub::omega_native::composite_tensor_family_gate`, the finite odd-prime
Gauss-certificate gate from
`mub::omega_native::odd_prime_gauss_certificate_gate`, the odd-prime-power
field-theorem and parametric gates from
`mub::omega_native::odd_prime_power_field_theorem_gate` and
`mub::omega_native::odd_prime_power_parametric_gate`, and the finite
characteristic-two projector controls from
`mub::omega_native::finite_projector_control`.

Corpus Pull
-----------

Local encyclopedia search did not find a canonical MUB entry. The current MUB
claim ledger therefore records candidate JUDG/ENC proposals only:

* MUB pinned-triple feasibility carrier;
* MUB projector-polytope residual map;
* MUB certificate-boundary firebreak.

The published corpus contains only incidental MUB mentions in the inspected
local tree, including scope-fence comparisons in the Meron sign paper and prompt
boilerplate references to MUB search. Those references do not authorize a MUB
theorem.

Report Stages
-------------

1. Manifest receipt hashes for present artifacts must match.
2. The d=6 pinned T0 lower-bound witness is replayed by exact Rust arithmetic.
3. Exact complete MUB controls for d=2, d=3, d=4, d=5, d=7, d=9, d=11,
   d=13, d=25, d=27, and d=49 are checked as declared-dimension verifier
   controls; d=7, d=11, and d=13 use Q(zeta_28), Q(zeta_44), and
   Q(zeta_52), while d=9, d=25, d=27, and d=49 use Q(zeta_24),
   Q(zeta_120), Q(zeta_24), and Q(zeta_28).

4. Composite tensor lanes check d=6 and d=10 three-basis lower-controls.
5. The composite tensor-family gate verifies the paired product-basis formula
   `min_i(q_i + 1)` for current composite lower-controls and computes the d=6,
   d=10, and d=26 complete-target count gaps.

6. The composite completion gate checks whether d=6 or d=10 has a replayed
   complete witness/no-go certificate and rejects lower-control promotion.

7. The dimension-stratification gate factors finite dimensions and separates
   exact complete controls from tensor lower-controls.

8. The odd-prime Weyl schema records a reusable finite-field proof reduction
   for prime dimensions.

9. The odd-prime Gauss-certificate gate verifies that the declared d=7, d=11,
   and d=13 exact Hilbert controls expose the matching finite character-sum,
   Gauss-norm, normalizer, and odd-prime Weyl-schema obligations.

10. The odd prime-power Weyl schema constructs selected `GF(p^k)` carriers and
   checks trace-linear/Gauss-norm reductions for prime-power dimensions.

11. The exact odd-prime-power controls realize GF(9), GF(25), GF(27), and
   GF(49) trace-character certificates in Q(zeta_24), Q(zeta_120),
   Q(zeta_24), and Q(zeta_28), verifying complete declared d=9, d=25, d=27,
   and d=49 MUB controls.

12. The odd-prime-power finite-field theorem gate now accepts the field layer
   by combining sampled `GF(p^k)` reductions with Lean finite-field,
   additive-character, and quadratic Gauss artifacts, including
   `MUB.odd_prime_power_finite_field_family_exists`,
   `MUB.finite_field_nontrivial_additive_character_linear_orthogonality`, and
   `MUB.quadraticGauss_complex_normSq`.

13. The odd-prime-power parametric-family gate audits the bridge from finite
   `GF(p^k)` schemas and d=9/d=25/d=27/d=49 controls to an all-odd-`p^k`
   Hilbert/CODA-MUR theorem. It now records a Lean trace-character phase-overlap
   kernel, Lean Complex `1/sqrt(q)` normalization algebra, Lean
   Complex coefficient scalar package, a Lean algebraic coefficient-field
   contract surface, and Lean finite-function Hilbert phase-vector transport,
   including an existential
   Complex finite-function `q+1` MUB family theorem and coordinate-equivalence
   transport for finite-function MUB identities. It also records a structured
   finite Complex MUB family object, a finite-function CODA-MUR coordinate
   ledger, a finite-function terminalizer coordinate ledger, and a
   finite-function Hilbert-basis transport object, plus a finite-function
   CODA-MUR zero-loss ledger, an algebraic Hilbert-basis transport contract
   surface, an algebraic CODA-MUR loss-ledger contract surface, and an algebraic
   terminalizer-preservation contract surface, then rejects
   promotion because the algebraic coefficient-field carrier, algebraic Hilbert
   transport theorem, dimension-parametric CODA-MUR, and terminalizer families are
   still missing.

14. The characteristic-two Weyl-board schema constructs selected `GF(2^k)^2`
   symplectic spreads and checks isotropic-line incidence/cover obligations.

15. The spectral-projector lift schema reduces finite board sectors to
   rank-one projector, basis-resolution, and unbiasedness obligations.

16. The symbolic projector algebra schema verifies characteristic-two Pauli
   generator, character-projector, rank-one trace, and unbiased trace
   reductions for the sampled spreads.

17. The finite Hilbert transport schema realizes sampled characteristic-two
   projectors as exact Gaussian-integer matrices and checks factorization,
   scaled idempotence, rank-one trace, and basis resolution.

18. The finite CODA-MUR projector ledger audits board, spectral, algebra, and
   Hilbert representation changes for sampled ZeroRel and terminalizer
   preservation.

19. The finite projector-control gate accepts sampled characteristic-two
   declared dimensions only after exact Hilbert transport and finite CODA-MUR
   ledger closure agree.

20. The characteristic-two parametric-family gate audits the bridge from finite
   samples to an all-`2^k` prime-power family and rejects sample extrapolation.

21. The prime-power CODA-MUR boundary ledger separates finite-field schema
   authority from composite tensor-lower-control basis-count gaps.

22. The Q(zeta_120) lane checks d=5 complete MUBs and a d=10 three-basis
   tensor-product lower-control.

23. The d=6 pinned T0 upper-bound target is gated on the loaded Q and PSD witness
   artifacts.

24. The pinned H-symmetry transport-closure receipt is checked as a local
   subcertificate.

25. The basis-gluing gate audits the bridge from pinned/classwise
   fourth-vector obstruction to full complete-set nonexistence.

26. Full MUB(6) is attempted only after the pinned target and fails unless the
   exhaustive cover, transport, and basis-gluing obligations are supplied.

27. MUB(10) remains blocked until a complete carrier, repair group, observer,
   and replayable eleven-basis construction or no-go certificate exist.

28. General MUB(n) is a typed refusal until a dimension-parametric carrier,
   ZeroRel protocol, formal dimension-parametric positivity/Hilbert-transport
   theorem, dimension-parametric CODA-MUR loss ledger, composite witness/no-go
   certificates, and certificate family exist.

29. CODA-OR and CODA-CS non-creation gates audit comparison envelopes and continuum
   shadows, then discard them without terminalized descent, edge certificates,
   directed gluing, query-relative authority, and a uniform certificate family.

30. Representation-level attempts are routed through coordinate, projector,
   Weyl-board, CODA-MUR, CODA-OR, and CODA-CS gates. Failed gates are discarded or kept
   as blocked live attempts; none creates authority.

Lean check:

```text
lake build MUB
```

The Lean file `MUB/ScopeFirebreak.lean` proves the corresponding non-promotion
gates without axioms, including the theorems that local H-transport does not
authorize full MUB(6) without global cover, that odd-prime-power finite-field
theorem acceptance requires the field family, character theorem, and Gauss
family, and that odd-prime-power parametric acceptance requires that field
theorem plus Hilbert, CODA-MUR, and terminalizer families.
`MUB/FiniteFieldFamily.lean` packages mathlib's `GaloisField p k`
construction into a finite-field family witness. `MUB/AdditiveCharacter.lean`
adds a mathlib proof of the finite translation-scaling cancellation step used
by nontrivial additive-character sums. `MUB/FiniteFieldCharacters.lean`
records mathlib-backed finite-field AddChar linear orthogonality and existence
of primitive Complex additive characters.
`MUB/QuadraticGaussReduction.lean` proves the completion-of-square,
odd-characteristic two-variable change of variables, autocorrelation, and
complex squared-norm theorem for nondegenerate quadratic additive-character
sums. `MUB/HilbertPhaseTransport.lean` proves the unnormalised
trace-character phase-vector overlap identities. `MUB/HilbertPhaseNormalization.lean`
proves the Complex `1/sqrt(q)` normalization identities for those overlaps.
`MUB/ComplexCoefficientScalars.lean` packages the primitive Complex additive
character and `sqrt(card F)` normalizer with the exact normalizer norm identity.
`MUB/AlgebraicCoefficientFieldContract.lean` records the contract a future
algebraic carrier must satisfy: an embedding into `ℂ`, a lifted primitive
additive character, and a lifted normalizer matching the Complex scalar package.
`MUB/HilbertPhaseVectors.lean` transports those identities to finite functions
`F -> ℂ`, including computational-basis orthogonality, phase-basis
orthogonality, and cross-basis squared overlap. `MUB/HilbertMubFamily.lean`
packages those vectors into an existential Complex finite-function `q+1` MUB
family theorem. `MUB/HilbertTransportEquiv.lean` proves that finite-function
inner products, ZeroRel equations, squared overlaps, and the existential family
survive coordinate reindexing by an equivalence. `MUB/HilbertMubStructure.lean`
packages these proofs as a reusable finite Complex MUB family object.
`MUB/AlgebraicHilbertBasisTransportContract.lean` records the object-level
contract for lifting finite Complex MUB vectors and inner products to an
algebraic coefficient field under Complex evaluation.
`MUB/AlgebraicGtmurLossLedgerContract.lean` packages that algebraic Hilbert
contract as a CODA-MUR loss-ledger contract for lifted ZeroRel and squared-overlap
profiles.
`MUB/AlgebraicTerminalizerPreservationContract.lean` packages that algebraic
CODA-MUR loss ledger as a terminalizer-preservation contract for complete basis,
ZeroRel, and squared-overlap profiles under Complex evaluation.
`MUB/FiniteFunctionGtmurLedger.lean` packages coordinate-cardinality,
inner-product, ZeroRel, and squared-overlap preservation as a finite-function
CODA-MUR ledger.
`MUB/FiniteFunctionTerminalizer.lean` packages the finite-function complete
basis/label profile, exact inner-product profile, ZeroRel boundary, and
squared-overlap preservation as a coordinate terminalizer ledger.
`MUB/FiniteFunctionHilbertBasisTransport.lean` packages the coordinate
equivalence, transported complete MUB family, basis identities, ZeroRel
boundary, and squared-overlap preservation as a finite-function Hilbert-basis
transport object.
`MUB/FiniteFunctionGtmurLossLedger.lean` packages that coordinate transport as
a finite-function CODA-MUR zero-loss ledger for coordinate cardinality, vectors,
inner products, ZeroRel, same-basis orthogonality, and cross-basis squared
overlaps.
These still do not construct a uniform algebraic coefficient field such as
`Q(ζ_p, sqrt(p^k))` or full Hilbert/CODA-MUR transport, and they do not prove the
dimension-parametric terminalizer theorem.

Current Terminal State
----------------------

The current local run terminalizes as `TypedRefusal` for the all-N request. This
is not a mathematical nonexistence theorem; it is an authority-boundary verdict:
the local corpus and artifacts do not supply the structure required to assert
the requested theorem.
