MUB Deep-Run Ledgers
====================

These ledgers bind the current run to `unified_mub_prompt.md`. They summarize
what is executable in Rust and what remains only a candidate obligation.

1. Encyclopedia Pull Report
---------------------------

Local search of `omega_engine/research/encyclopedia` found no canonical MUB,
mutually-unbiased-bases, projector-polytope MUB, or MUB(6) entry. Therefore no
ENC ID is asserted for this target.

Candidate JUDG/ENC proposals only:

* MUB pinned-triple feasibility carrier;
* MUB projector-polytope residual map;
* MUB certificate-boundary firebreak.

2. Primitive Map
----------------

Authoritative local surface: `mub::primitive_map::first_run_primitive_map`.

Primary formulation: pinned triple wall / projector-polytope residual. The
carrier is the canonical d=6 product triple T0. The exact ZeroRel relation is
algebraic equality in the declared fields; numerical tolerance and PSLQ are
forbidden as proof.

3. Claim Ledger
---------------

| Claim | Status | Evidence | Boundary |
|---|---|---|---|
| d=2 complete MUB control | exact complete set | `omega_native::prime_controls` | benchmark only |
| d=3 complete MUB control | exact complete set | `omega_native::prime_controls` | benchmark only |
| d=4 complete MUB control | exact complete set | `omega_native::prime_controls` | prime-power benchmark only |
| d=5 complete MUB control | exact complete set | `omega_native::d10_controls` | Q(zeta_120) benchmark only |
| d=7 complete MUB control | exact complete set | `omega_native::prime_controls` | Q(zeta_28) declared prime only |
| d=9 complete MUB control | exact complete set | `omega_native::odd_prime_power_controls` | declared prime-power only |
| d=11 complete MUB control | exact complete set | `omega_native::prime_controls` | Q(zeta_44) declared prime only |
| d=13 complete MUB control | exact complete set | `omega_native::prime_controls` | Q(zeta_52) declared prime only |
| d=25 complete MUB control | exact complete set | `omega_native::odd_prime_power_controls` | declared prime-power only |
| d=27 complete MUB control | exact complete set | `omega_native::odd_prime_power_controls` | declared prime-power only |
| d=49 complete MUB control | exact complete set | `omega_native::odd_prime_power_controls` | declared prime-power only |
| d=6 three-MUB control | exact partial set | `omega_native::composite_controls` | lower-control only |
| d=10 three-MUB control | exact partial set | `omega_native::d10_controls` | lower-control only |
| composite completion gate | witness/no-go acceptance gate | `omega_native::composite_completion_gate` | rejects lower-control promotion |
| composite tensor-family gate | min-factor paired tensor lower-control | `omega_native::composite_tensor_family_gate` | lower-control gap only |
| finite dimension stratification | exact local factor ledger | `omega_native::dimension_stratification` | not all-N authority |
| odd-prime Weyl schema | finite-field proof reduction | `omega_native::odd_prime_weyl` | prime-family schema only |
| odd-prime Gauss-certificate gate | finite exact Hilbert/schema alignment | `omega_native::odd_prime_gauss_certificate_gate` | declared primes only |
| odd prime-power Weyl schema | finite-field trace/Gauss reduction | `omega_native::odd_prime_power_weyl` | odd-prime-power schema only |
| odd prime-power finite-field theorem gate | all-odd-p^k field/AddChar/Gauss bridge with Lean witnesses | `omega_native::odd_prime_power_field_theorem_gate` | field layer accepted |
| odd prime-power parametric-family gate | all-odd-p^k Hilbert/CODA-MUR bridge with Lean phase-vector transport | `omega_native::odd_prime_power_parametric_gate` | remaining coefficient/transport/CODA-MUR theorem |
| characteristic-two Weyl-board schema | finite-field spread/incidence reduction | `omega_native::char_two_weyl_board` | board schema only |
| spectral-projector lift schema | finite board-to-projector reduction | `omega_native::spectral_lift` | lift schema only |
| symbolic projector algebra schema | finite Pauli/projector trace reduction | `omega_native::projector_algebra` | algebra schema only |
| finite Hilbert transport schema | exact matrix projector reduction | `omega_native::hilbert_transport` | finite transport schema only |
| finite CODA-MUR projector ledger | finite representation-loss audit | `omega_native::gtmur_projector_ledger` | finite ledger only |
| finite characteristic-two projector controls | exact finite projector MUB controls | `omega_native::finite_projector_control` | declared dimensions only |
| characteristic-two parametric-family gate | all-2^k family bridge | `omega_native::char_two_parametric_gate` | missing parametric theorem |
| prime-power CODA-MUR boundary ledger | prime-power/composite non-promotion audit | `omega_native::prime_power_gtmur_boundary` | boundary ledger only |
| CODA-OR/CODA-CS non-creation gate | comparison/continuum discard audit | `omega_native::gtor_gttc_gate` | non-creating without descent |
| d=6 pinned T0 lower bound | replayed | `verify_attainment` | pinned carrier only |
| d=6 pinned T0 upper bound | missing proof obligation | loaded Q and PSD witness absent | no local upper replay yet |
| d=6 pinned H-transport closure | receipt checked | `transport-closure-exact-2026-06-12.json` | pinned H-symmetry certificate lane only |
| full MUB(6) atlas cover | missing proof obligation | current orbit/projector receipts audited | requires proof-carrying atlas certificate |
| MUB(6) basis-gluing gate | complete-set no-go bridge | `omega_native::basis_gluing_gate` | missing cover/gluing theorem |
| d=6 pinned wall theorem | candidate survivor locally | lower replay plus historical receipts | not complete MUB(6) |
| full MUB(6) | missing proof obligation | extension verdict | needs cover, transport, gluing |
| MUB(10) | missing proof obligation | extension verdict | needs exact carrier/certificate |
| general MUB(n) | typed refusal | extension verdict | no dimension-parametric carrier/certificate family |

4. Provenance Ledger
--------------------

Apache-derived verifier lane:

* `wall::attainment`;
* `wall::certificate`;
* `apache_verifier`;
* `verify_global_certificate`.

Omega-native clean-room lane:

* `primitive_map`;
* `omega_native::basis_gluing_gate`;
* `omega_native::carrier`;
* `omega_native::char_two_parametric_gate`;
* `omega_native::char_two_weyl_board`;
* `omega_native::composite_completion_gate`;
* `omega_native::composite_controls`;
* `omega_native::composite_tensor_family_gate`;
* `omega_native::cyclotomic28`;
* `omega_native::cyclotomic44`;
* `omega_native::cyclotomic52`;
* `omega_native::cyclotomic120`;
* `omega_native::d10_controls`;
* `omega_native::dimension_stratification`;
* `omega_native::extension`;
* `omega_native::finite_projector_control`;
* `omega_native::gtor_gttc_gate`;
* `omega_native::gtmur_projector_ledger`;
* `omega_native::hilbert_transport`;
* `omega_native::odd_prime_power_controls`;
* `omega_native::odd_prime_power_field_theorem_gate`;
* `omega_native::odd_prime_power_parametric_gate`;
* `omega_native::odd_prime_power_weyl`;
* `omega_native::odd_prime_gauss_certificate_gate`;
* `omega_native::odd_prime_weyl`;
* `omega_native::operator_ladder`;
* `omega_native::prime_power_gtmur_boundary`;
* `omega_native::projector_algebra`;
* `omega_native::spectral_lift`;
* `deep_run`.

The clean-room lane records carrier, claim, and proof-obligation structure. It
does not copy serialized Q data, PSD witness data, or implementation internals
from `public-export`.

5. Obstruction Ledger
---------------------

Pinned d=6 upper replay obstruction:

* missing `public-export/evidence/global-wall-certificate-Q-exact.json.gz`;
* missing `public-export/evidence/global-wall-certificate-psd-witness.json`.

Pinned H-transport sub-obligation:

* receipt-checked for schema `invariant_systems.mub6_transport_closure_exact.v1`;
* H-size 432 and generators `[5, 18, 402]`;
* ztilde transport rank 441;
* invariant dimension and determining rank 56;
* deterministic transport closure recorded by the receipt.

This discharges only the pinned H-symmetry transport receipt check. It does not
classify all MUB(6) triples, replay the loaded Q/PSD artifacts, or prove
basis-gluing.

Full MUB(6) obstruction:

* the exact Q(zeta_24) lane now verifies three tensor-product MUBs in d=6;
* the composite tensor-family gate verifies that paired product bases provide
  `min_i(q_i + 1)` bases, giving the d=6 count gap `3 < 7`;

* the pinned T0 fourth-vector wall does not range over all MUB(6) triples.

Basis-gluing obstruction:

* the basis-gluing gate separates a pinned fourth-vector obstruction from a
  full complete-set no-go theorem;

* it requires pinned upper replay, exhaustive triple cover, wall-certified
  transport for every class, overlap compatibility, ZeroRel preservation,
  terminalizer preservation, classwise fourth-vector obstruction, and the final
  gluing theorem;

* current evidence fails the gate because the loaded upper artifacts and
  global atlas/gluing theorem are absent;

* pinned H-symmetry transport is rejected as a substitute for global cover.

Current candidate cover sources have been audited:

* `d6-stabilizer-orbit-census-2026-06-11.json` is a pinned stabilizer/orbit
  census and explicitly does not prove orbit completeness as a theorem;

* `projector-polytope-invariants-2026-06-11.json` states sampled walls are
  numerical evidence, not theorems;

* `projector-polytope-symmetry-orbit-2026-06-11.json` records stationary and
  numerical evidence, not global optimality or a triple-cover proof;

* `transport-closure-exact-2026-06-12.json` is useful local evidence inside the
  pinned H-symmetry lane, not a global triple cover.

The Rust gate `omega_native::global_atlas` defines the certificate shape that
would close this obstruction:

* exhaustive triple cover;
* one wall-certified transport patch for every class;
* overlap compatibility;
* basis-gluing;
* ZeroRel and terminalizer preservation across all transports.

MUB(10) obstruction:

* the exact Q(zeta_120) lane now verifies three tensor-product MUBs in d=10;
* the composite tensor-family gate records the paired-basis lower-control
  theorem for d=10 and computes the count gap `3 < 11`;

* that lower-control is not a complete eleven-basis MUB(10) construction or a
  no-go certificate.

Composite completion gate:

* the composite tensor-family gate verifies the paired product construction:
  factor complete controls give `min_i(q_i + 1)` product bases in
  `N = prod_i q_i`;

* the composite completion gate accepts only an exact complete witness replay
  or an exact no-go certificate replay;

* current d=6 evidence is lower-control only, with basis-count gap `3 < 7`;
* current d=10 evidence is lower-control only, with basis-count gap `3 < 11`;
* lower-control basis-count gaps are rejected as nonexistence proofs;
* tensor lower-controls are rejected as sources of the missing complete bases.

General MUB(n) obstruction:

* the finite stratification gate separates supported prime-power controls from
  composite tensor lower-controls;

* the composite tensor-family gate verifies the current composite lower-control
  formula but keeps the d=6, d=10, and d=26 basis gaps outside complete
  authority;

* the odd-prime Weyl schema reduces prime dimensions to finite-field character
  and Gauss-sum obligations;

* the odd-prime Gauss-certificate gate aligns declared exact Hilbert controls
  for d=7, d=11, and d=13 with the finite character-sum, Gauss-norm, and
  Weyl-schema obligations, but does not create authority for undeclared primes;

* the exact d=7 odd-prime control realizes the F_7 quadratic Weyl bases in
  Q(zeta_28) using the quadratic Gauss normalization `sqrt(7)`;

* the exact d=11 odd-prime control realizes the F_11 quadratic Weyl bases in
  Q(zeta_44) using the quadratic Gauss normalization `sqrt(11)`;

* the exact d=13 odd-prime control realizes the F_13 quadratic Weyl bases in
  Q(zeta_52) using the quadratic Gauss normalization `sqrt(13)`;

* the odd prime-power Weyl schema constructs selected `GF(p^k)` carriers and
  reduces orthogonality/unbiasedness to trace-linear and Gauss-norm
  obligations;

* the exact d=9 odd-prime-power control realizes the GF(9) trace-character
  bases in Q(zeta_24) and verifies ten complete MUB bases exactly;

* the exact d=25 odd-prime-power control realizes the GF(25) trace-character
  bases in Q(zeta_120) by exact linear character-sum and quadratic Gauss-norm
  certificates;

* the exact d=27 odd-prime-power control realizes the GF(27) trace-character
  bases in Q(zeta_24) by exact linear character-sum and quadratic Gauss-norm
  certificates;

* the exact d=49 odd-prime-power control realizes the GF(49) trace-character
  bases in Q(zeta_28) by exact linear character-sum and quadratic Gauss-norm
  certificates;

* the characteristic-two Weyl-board schema constructs selected `GF(2^k)`
  symplectic spreads and checks isotropic incidence/cover obligations;

* the spectral-projector lift schema reduces finite board sectors to rank-one
  projector, basis-resolution, and cross-basis unbiasedness obligations;

* the symbolic projector algebra schema verifies the characteristic-two Pauli
  phase convention, character-projector idempotence, basis resolution,
  rank-one trace, and cross-basis unbiased trace reductions for the sampled
  spreads;

* the finite Hilbert transport schema realizes the sampled characteristic-two
  Pauli operators as exact Gaussian-integer matrices and checks projector
  factorization, scaled idempotence, rank-one trace, basis resolution, and
  same-basis orthogonality at the matrix level;

* the finite CODA-MUR projector ledger checks that the sampled board, spectral,
  algebra, and Hilbert representations preserve declared dimensions,
  basis/projector counts, same-basis ZeroRel reductions, rank-one trace
  reductions, cross-basis trace reductions, and the finite-only terminalizer
  boundary;

* the finite projector-control gate promotes sampled characteristic-two
  projector stacks to declared-dimension controls for d=4, d=8, d=16, and d=32
  only after exact Hilbert transport and a closed finite CODA-MUR ledger agree;

* the odd-prime-power finite-field theorem gate records Lean-backed
  finite-field family witnesses, additive-character orthogonality, and the
  quadratic Gauss complex squared-norm theorem for odd-characteristic fields;

* `MUB/AdditiveCharacter.lean` now proves the finite translation-scaling
  cancellation sublemma
  `MUB.finite_character_sum_vanishes_from_nontrivial_translation`; this records
  the local cancellation step used by the field theorem layer;

* `MUB/FiniteFieldCharacters.lean` now records finite-field AddChar linear
  orthogonality, including
  `MUB.finite_field_nontrivial_additive_character_linear_orthogonality`; this
  discharges the abstract additive-character cancellation theorem;

* `MUB/FiniteFieldFamily.lean` now records
  `MUB.odd_prime_power_finite_field_family_exists`, a Lean witness for
  odd-prime-power finite fields with cardinality `p^k` and characteristic `p`;

* `MUB/QuadraticGaussReduction.lean` now records
  `MUB.quadraticGauss_complex_normSq`, the Lean-backed complex squared-norm
  theorem for nondegenerate quadratic additive-character sums over finite
  odd-characteristic fields;

* `MUB/HilbertPhaseTransport.lean` now records
  `MUB.quadraticPhaseOverlap_same_slope_orthogonal` and
  `MUB.quadraticPhaseOverlap_cross_slope_normSq`, the Lean-backed
  unnormalised trace-character phase-overlap kernel;

* `MUB/HilbertPhaseNormalization.lean` now records
  `MUB.normalizedQuadraticPhaseOverlap_self` and
  `MUB.normalizedQuadraticPhaseOverlap_cross_slope_normSq`, the Lean-backed
  Complex `1/sqrt(q)` normalization algebra for those overlaps;

* `MUB/ComplexCoefficientScalars.lean` now records
  `MUB.exists_complexCoefficientScalarPackage`, packaging a primitive Complex
  additive character, the sqrt-card normalizer, and the exact normalizer norm
  identity as a Complex coefficient scalar precursor;

* `MUB/AlgebraicCoefficientFieldContract.lean` now records the Lean contract
  surface for a future algebraic coefficient field embedding into `ℂ`, with a
  lifted primitive additive character and lifted normalizer matching the
  Complex scalar package;

* `MUB/HilbertPhaseVectors.lean` now records
  `MUB.quadraticPhaseVector_same_slope_inner`,
  `MUB.quadraticPhaseVector_cross_slope_inner_normSq`, and
  `MUB.coordinateVector_phaseVector_inner_normSq`, the Lean-backed
  finite-function Hilbert phase-vector transport for computational and
  trace-character bases;

* `MUB/HilbertMubFamily.lean` now records
  `MUB.exists_finiteField_complex_mub_family`, packaging primitive Complex
  additive-character existence, the computational basis, and all
  trace-character phase bases into an existential Complex finite-function
  `q+1` MUB family;

* `MUB/HilbertTransportEquiv.lean` now records
  `MUB.exists_transportedFiniteField_complex_mub_family`, proving that
  coordinate-equivalence transport preserves finite-function Hilbert inner
  products, ZeroRel equations, squared overlaps, and the existential `q+1`
  family;

* `MUB/HilbertMubStructure.lean` now records
  `MUB.exists_transportedFiniteFieldComplexMubFamily`, packaging those proofs
  as a reusable finite Complex MUB family object with coordinate-equivalence
  transport;

* `MUB/AlgebraicHilbertBasisTransportContract.lean` now records the
  object-level contract for lifting finite Complex MUB vectors and
  inner-product profiles into an algebraic coefficient field under Complex
  evaluation;

* `MUB/AlgebraicGtmurLossLedgerContract.lean` now records the algebraic CODA-MUR
  loss-ledger contract surface preserving lifted ZeroRel and squared-overlap
  profiles under Complex evaluation;

* `MUB/AlgebraicTerminalizerPreservationContract.lean` now records the
  algebraic terminalizer-preservation contract surface preserving complete
  basis, ZeroRel, and squared-overlap profiles under Complex evaluation;

* `MUB/FiniteFunctionGtmurLedger.lean` now records
  `MUB.exists_finiteFieldCoordinateGtmurLedger`, packaging
  coordinate-cardinality, Hilbert inner-product, ZeroRel, and squared-overlap
  preservation into a finite-function CODA-MUR coordinate ledger;

* `MUB/FiniteFunctionTerminalizer.lean` now records
  `MUB.exists_finiteFieldCoordinateTerminalizerLedger`, packaging complete
  basis/label profile, Hilbert inner-product, ZeroRel, and squared-overlap
  preservation into a finite-function terminalizer coordinate ledger;

* `MUB/FiniteFunctionHilbertBasisTransport.lean` now records
  `MUB.exists_finiteFieldCoordinateHilbertBasisTransport`, packaging the
  coordinate equivalence, transported complete MUB family, basis identities,
  ZeroRel, and squared-overlap preservation into a finite-function
  Hilbert-basis transport object;

* `MUB/FiniteFunctionGtmurLossLedger.lean` now records
  `MUB.exists_finiteFieldCoordinateGtmurLossLedger`, packaging the
  coordinate-equivalence Hilbert-basis transport as a finite-function CODA-MUR
  zero-loss ledger for coordinate cardinality, vectors, inner products,
  ZeroRel, and squared-overlap profiles;

* the odd-prime-power parametric-family gate then rejects Hilbert/CODA-MUR
  promotion until algebraic coefficient fields, algebraic Hilbert-transport,
  CODA-MUR-ledger, and terminalizer-preservation families are present;

* the characteristic-two parametric-family gate rejects extrapolation from
  those samples until a uniform `GF(2^k)` field family, spread theorem,
  spectral/projector/Hilbert transport theorem, positivity theorem, CODA-MUR loss
  ledger, and terminalizer-preservation theorem are present;

* the prime-power CODA-MUR boundary ledger separates odd-prime, odd prime-power,
  and characteristic-two schema work from the d=6, d=10, and d=26 composite
  tensor-lower-control basis-count gaps;

* no composite/all-N dimension-parametric carrier, ZeroRel, repair class, or
  certificate family is present.

Operator-ladder obstruction:

* coordinate exact work remains pinned;
* projector-polytope work lacks a full triple atlas;
* Weyl-board work lacks an exact lift/equivalence theorem;
* CODA-MUR representation transport lacks a closed loss ledger;
* CODA-OR and CODA-CS layers are now executed as non-creation gates and discarded
  without terminalized component descent, certified representation edges,
  directed gluing, query-relative authority, and a uniform certificate family.

Prime-control construction:

* d=2 complete MUB set is exactly constructed and checked as three bases;
* d=3 complete MUB set is exactly constructed and checked as four bases using
  Weyl quadratic bases over F_3;

* d=4 complete MUB set is exactly constructed and checked as five two-qubit
  Pauli stabilizer bases;

* d=5 complete MUB set is exactly constructed and checked in Q(zeta_120);
* d=7 complete MUB set is exactly constructed and checked in Q(zeta_28) by
  exact basis identities plus character-sum/Gauss-norm certificate checks;

* d=9 complete MUB set is exactly constructed from GF(9) trace-character bases
  and checked in Q(zeta_24);

* d=25 complete MUB set is exactly certified from GF(25) trace-character
  bases in Q(zeta_120);

* d=27 complete MUB set is exactly certified from GF(27) trace-character
  bases in Q(zeta_24);

* d=49 complete MUB set is exactly certified from GF(49) trace-character
  bases in Q(zeta_28);

* d=11 complete MUB set is exactly constructed and checked in Q(zeta_44) by
  exact basis identities plus character-sum/Gauss-norm certificate checks;

* d=13 complete MUB control is exactly checked in Q(zeta_52) by the
  character-sum/Gauss-norm certificate for the F_13 quadratic Weyl bases;

* d=4, d=8, d=16, and d=32 also have finite characteristic-two projector
  controls through the Weyl-board/spectral/projector/Hilbert/CODA-MUR stack;

* d=6 has an exact tensor-product lower-control of three mutually unbiased
  bases built from the d=2 and d=3 controls;

* d=10 has an exact tensor-product lower-control of three mutually unbiased
  bases built from the d=2 and d=5 controls;

* d=26 now has an exact tensor-product lower-control of three mutually
  unbiased bases recorded by the tensor-family gate, built from the d=2 and
  d=13 controls;

* each control checks exact orthonormality and exact cross-basis overlap
  squared `1/d`;

* these controls authorize only their declared dimensions and do not transport
  to d=6, d=10, or all-N without a dimension-parametric certificate family.

Finite projector-control gate:

* consumes exact characteristic-two Hilbert transport reports and finite CODA-MUR
  projector ledgers;

* checks the complete-control contract `q+1` bases and `q(q+1)` projectors;
* requires positive-factor decompositions, Hermitian scaled idempotence,
  rank-one trace, basis resolution, same-basis orthogonality, cross-basis
  unbiased trace, and CODA-MUR ZeroRel/terminalizer preservation;

* accepts only declared-dimension finite projector controls for d=4, d=8,
  d=16, and d=32;

* rejects promotion to d=6, d=10, composite dimensions, or all-N authority.

Dimension-stratification gate:

* supported local prime-power complete controls: d=2, d=3, d=4, d=5, d=7,
  d=8, d=9, d=11, d=13, d=16, d=25, d=27, d=32, and d=49;

* composite tensor lower-controls: d=6, d=10, and d=26 guarantee three bases,
  not the complete `d+1` target;

* unsupported local prime powers, such as d=81, remain missing exact local
  complete-control replay;

* finite classification does not provide a dimension-parametric MUB(n)
  certificate family.

Odd-prime Weyl family schema:

* verifies the finite-field proof shape for odd prime dimensions p=3,5,7,11,13;
* same-basis orthogonality reduces to nonzero linear additive-character sums;
* cross-basis unbiasedness reduces to nonzero quadratic Gauss sums;
* determinant 2 is checked invertible for each odd prime sample;
* remaining authority obligations are trace-character instantiation into the
  Hilbert family, declared coefficient fields, and Hilbert-basis transport;

* this is a prime-family schema, not a prime-power/composite/all-N certificate.

Odd-prime exact controls:

* d=3 is verified in Q(zeta_24);
* d=5 is verified in Q(zeta_120);
* d=7 is now verified in Q(zeta_28), using
  `sqrt(7) = -i * sum_x zeta_7^(x^2)` for normalization;

* d=11 is now verified in Q(zeta_44), using
  `sqrt(11) = -i * sum_x zeta_11^(x^2)` for normalization;

* d=13 is now verified in Q(zeta_52), using
  `sqrt(13) = sum_x zeta_13^(x^2)` for normalization;

* each exact control checks all basis orthonormality and cross-basis
  unbiasedness identities;

* these controls authorize only their declared prime dimensions.

Odd-prime Gauss-certificate gate:

* consumes the exact d=7, d=11, and d=13 controls and the odd-prime Weyl schema;
* requires declared coefficient fields, exact `sqrt(p)` normalizers, exact
  nontrivial linear character-sum cancellation, exact quadratic Gauss-norm
  checks, and `p + 1` Hilbert bases;

* emits a finite-only report when the exact control and schema dimensions agree;
* leaves dimension-parametric trace-character instantiation, formal quadratic
  Gauss norm, dimension-parametric coefficient fields, Hilbert transport, and
  CODA-MUR loss ledger obligations open;

* rejects promotion to MUB(6), MUB(10), composite dimensions, undeclared odd
  primes, odd prime powers, or general MUB(n).

Odd prime-power Weyl family schema:

* constructs finite-field carriers for selected odd prime powers, currently
  `3^2`, `3^3`, `5^2`, and `7^2`;

* finds a monic irreducible modulus and enumerates `GF(p^k)` exactly;
* verifies that every nonzero trace multiplier gives a uniform `F_p`-linear
  functional;

* verifies the same-basis, cross-basis, and Gauss-norm nonzero-coefficient
  reductions used by the Weyl proof;

* the Lean field-theorem gate discharges the formal finite-field family,
  AddChar orthogonality, and quadratic Gauss norm layer; remaining authority
  obligations are declared coefficient fields containing roots and square
  roots plus Hilbert-basis transport;

* this is an odd-prime-power schema, not a composite complete-target or all-N
  certificate.

Odd prime-power exact control:

* `omega_native::odd_prime_power_controls` constructs GF(9) as
  `F_3[t]/(t^2 + 1)`;

* it builds the computational basis plus nine trace-character Weyl bases;
* coefficients live in Q(zeta_24), using zeta_3 and rational `1/3`
  normalization;

* it verifies 450 exact orthonormality checks and 3645 exact cross-basis
  unbiasedness checks;

* it also constructs GF(25) as `F_5[t]/(t^2 + 2)` and verifies the
  trace-character control in Q(zeta_120), using zeta_5 and rational `1/5`
  normalization;

* the d=25 certificate checks the `1/5` normalizer, all nontrivial GF(25)
  trace-linear character sums, and all nonzero quadratic Gauss-norm identities;

* it also constructs GF(27) as `F_3[t]/(t^3 + 2t + 1)` and verifies the
  trace-character control in Q(zeta_24), using zeta_3 and `sqrt(27)^-1`
  normalization;

* the d=27 certificate checks the `sqrt(27)^-1` normalizer, all nontrivial
  GF(27) trace-linear character sums, and all nonzero quadratic Gauss-norm
  identities;

* it also constructs GF(49) as `F_7[t]/(t^2 + 1)` and verifies the
  trace-character control in Q(zeta_28), using zeta_7 and rational `1/7`
  normalization;

* the d=49 certificate checks the `1/7` normalizer, all nontrivial GF(49)
  trace-linear character sums, and all nonzero quadratic Gauss-norm identities;

* these authorize only the declared d=9, d=25, d=27, and d=49 complete MUB
  controls and do not provide a dimension-parametric odd-prime-power theorem.

Odd prime-power finite-field theorem gate:

* `omega_native::odd_prime_power_field_theorem_gate` consumes the sampled
  odd-prime-power Weyl schemas and accepts the all-odd-`p^k`
  field-theorem layer;

* it records replayed finite reductions for the sampled `GF(p^k)` carriers,
  including trace uniformity and Gauss-norm linear reductions;

* it records the Lean proof artifacts
  `MUB.prime_power_finite_field_family_exists`,
  `MUB.prime_power_finite_field_family_ringChar_eq`, and
  `MUB.odd_prime_power_finite_field_family_exists` for the finite-field family
  layer;

* it records the Lean proof artifacts
  `MUB.finite_sum_eq_scaled_sum_from_translation` and
  `MUB.finite_character_sum_vanishes_from_nontrivial_translation` for the
  generic finite translation-cancellation step;

* it records the Lean proof artifact
  `MUB.finite_field_nontrivial_additive_character_linear_orthogonality` for
  finite-field AddChar linear orthogonality;

* it records the Lean proof artifacts
  `MUB.quadraticGauss_autocorrelation_sum` and
  `MUB.quadraticGauss_complex_normSq` for the odd-characteristic quadratic
  Gauss autocorrelation and complex squared-norm theorem;

* this gate is the prerequisite for the odd-prime-power Hilbert/CODA-MUR family
  gate, but it does not by itself build Hilbert bases or settle composite
  dimensions.

Odd prime-power parametric gate:

* `omega_native::odd_prime_power_parametric_gate` records the missing bridge
  from an accepted odd-prime-power finite-field theorem plus
  d=9/d=25/d=27/d=49 Hilbert controls to an all-odd-`p^k` family;

* it currently verifies that finite schemas, exact controls, and the Lean
  trace-character phase-overlap kernel, Complex normalization algebra,
  Complex coefficient scalar package, algebraic coefficient-field contract
  surface, finite-function Hilbert phase-vector transport, existential Complex
  `q+1` MUB family, coordinate-equivalence transport, structured finite Complex
  MUB family object, finite-function
  CODA-MUR coordinate ledger,
  finite-function terminalizer coordinate ledger, finite-function
  Hilbert-basis transport object, finite-function CODA-MUR zero-loss ledger,
  algebraic Hilbert-basis transport contract surface, algebraic CODA-MUR
  loss-ledger contract surface, and algebraic terminalizer-preservation
  contract surface are present,
  but rejects promotion because the algebraic coefficient-field family,
  algebraic Hilbert transport theorem, dimension-parametric CODA-MUR loss ledger,
  and terminalizer-preservation family are not supplied;

* a synthetic acceptance path exists only when all of those obligations are
  explicitly present, and even then its scope is all odd prime powers, not
  composite MUB(6), MUB(10), or all-N authority.

Characteristic-two Weyl-board schema:

* constructs finite-field board carriers for selected characteristic-two prime
  powers, currently `2^2`, `2^3`, `2^4`, and `2^5`;

* finds a binary irreducible modulus and enumerates `GF(2^k)` exactly;
* builds the `q` affine slope lines plus the vertical line in `GF(q)^2`;
* verifies that each line is isotropic for the trace symplectic form;
* verifies that distinct lines intersect only at the zero vector;
* verifies that every nonzero vector of `GF(q)^2` is covered exactly once;
* remaining authority obligations are formal binary field laws, the
  characteristic-two Weyl/Pauli phase convention, and the spectral-projector
  lift from board sectors to Hilbert-space MUB bases;

* this is a board-level schema, not a complete Hilbert-space MUB authority or
  all-N certificate.

Spectral-projector lift schema:

* consumes verified finite-field Weyl-board spread reports;
* checks that `q+1` board lines produce `q+1` basis labels and `q(q+1)`
  projector labels;

* reduces rank-one trace to the identity coefficient in each projector sum;
* reduces same-basis orthogonality to nontrivial finite-character sums;
* reduces cross-basis unbiasedness to zero-only line intersections plus Weyl
  trace orthogonality;

* remaining authority obligations are formal finite-character orthogonality,
  formal Weyl trace/multiplication laws, self-adjoint phase convention, exact
  positivity/idempotence of projector sums, and Lean/Omega Hilbert transport;

* this is a lift schema, not a dimension-parametric certificate family or a
  composite-dimension theorem.

Symbolic projector algebra schema:

* consumes verified characteristic-two Weyl-board spread reports;
* uses the clean-room Pauli convention `i^Tr(ab) X_a Z_b`;
* checks that sampled line generators are Hermitian involutions and commute;
* checks the exact `F_2^k` line group law for ordered generator products;
* checks character-projector idempotence and same-basis orthogonality by exact
  finite character convolution;

* checks coefficientwise basis resolution, rank-one trace, and cross-basis
  unbiased trace reductions;

* remaining authority obligations are formal Lean/Omega proofs of the binary
  Weyl multiplication/adjoint laws, positivity for the commuting-involution
  projector construction, Hilbert-space transport, and a dimension-parametric
  certificate family;

* this is a finite symbolic algebra schema, not a composite-dimension theorem
  or all-N authority.

Finite Hilbert transport schema:

* consumes verified characteristic-two Weyl-board spread reports;
* realizes `i^Tr(ab) X_a Z_b` as exact Gaussian-integer monomial matrices on
  the computational basis of `GF(2^k)`;

* verifies the Pauli trace formula at the matrix level;
* verifies that line-group products agree with exact matrix multiplication;
* factors every character-projector numerator as a product of `I +/- G_j`;
* checks Hermitian scaled idempotence, rank-one trace, basis resolution, and
  same-basis trace orthogonality for the transported projector matrices;

* transports cross-basis trace through the exact Pauli trace formula and the
  symbolic character-sum reduction;

* remaining authority obligations are a formal dimension-parametric
  positivity/Hilbert-transport theorem, a dimension-parametric CODA-MUR loss
  ledger preserving ZeroRel and terminalizer across board/algebra/Hilbert
  representations, and a certificate family for composite and all-N targets;

* this is a finite sampled transport schema, not a composite-dimension theorem
  or all-N authority.

Finite CODA-MUR projector ledger:

* consumes the verified characteristic-two board, spectral-lift, symbolic
  algebra, and Hilbert-transport reports;

* checks that all stages agree on the declared `q`, `q+1` bases, and
  `q(q+1)` projector labels;

* checks preservation of same-basis orthogonality reductions, rank-one trace
  reductions, basis-resolution counts, and cross-basis trace reductions;

* checks that each stage preserves a finite-only terminalizer boundary and
  keeps parametric/certificate obligations explicit;

* explicitly rejects promotion to composite targets or all-N authority;
* remaining authority obligations are a dimension-parametric CODA-MUR loss ledger,
  a formal Lean/Omega preservation theorem for every finite-field Pauli schema,
  and a certificate family or certified stratification for composite and all-N
  targets;

* this is a finite sampled representation-loss ledger, not a
  dimension-parametric certificate family.

Finite characteristic-two projector controls:

* consume the finite Hilbert transport schema and finite CODA-MUR projector ledger;
* verify declared-dimension complete projector controls for d=4, d=8, d=16,
  and d=32;

* keep the authority in projector/ray form and in the declared dimension;
* leave odd-characteristic Hilbert/projector transport, composite targets, and
  all-N certificate-family obligations open.

Characteristic-two parametric-family gate:

* consumes the finite characteristic-two projector controls as samples;
* records `MUB/CharacteristicTwoWeylBoardContract.lean` as the Lean-backed
  Weyl-board spread contract surface for isotropic lines, zero-only
  intersections, and nonzero cover;

* requires a dimension-parametric binary field family, irreducible-modulus or
  field-existence theorem, symplectic spread construction, incidence/cover
  proof, spectral-projector lift, Pauli phase convention, positive rank-one
  projector theorem, Hilbert-space transport, CODA-MUR loss ledger, and
  terminalizer preservation;

* currently rejects the route as finite-samples-only;
* this gate is the exact missing bridge from sampled characteristic-two
  controls to an all-`2^k` prime-power family.

Prime-power CODA-MUR boundary ledger:

* consumes odd-prime Weyl schemas, odd prime-power Weyl schemas, the
  odd-prime-power finite-field theorem gate, the odd-prime-power parametric
  gate, the characteristic-two finite CODA-MUR projector ledger, and dimension
  stratification reports;

* records that prime-power schema work targets `q+1` bases while composite
  tensor products preserve only the minimum factor basis count;

* records the concrete d=6 gap `3 < 7`, d=10 gap `3 < 11`, and d=26 gap
  `3 < 27`;

* keeps the odd-prime-power field theorem, odd-prime-power Hilbert/CODA-MUR
  family, dimension-parametric Hilbert positivity beyond sampled finite
  controls, and dimension-parametric CODA-MUR loss-ledger obligations explicit;

* explicitly rejects promotion from prime-power schemas or tensor
  lower-controls to composite/all-N theorem authority;

* this is a boundary ledger, not a complete composite witness or no-go
  certificate.

CODA-OR/CODA-CS non-creation gate:

* consumes the current finite component count from exact controls and composite
  completion gates;

* counts terminalized components separately from lower-control-only components;
* records that no representation edge certificates, directed gluing theorem,
  query-relative authority proof, or uniform certificate family are present;

* discards the CODA-OR comparison envelope and CODA-CS continuum shadow as
  non-creating abstraction layers;

* this gate preserves useful finite evidence while preventing completion or
  continuum bookkeeping from becoming MUB authority.

6. Operator / Operad / Lift Ledger
----------------------------------

Allowed:

* global phase;
* basis/vector relabeling;
* projector lift for the declared pinned carrier.

Conditional:

* Galois transport, only with exact identity and positivity preservation;
* PSD/SOS lift, only with exact coefficient identity and exact PSD replay;
* CRT/Good-Thomas relabeling, only with certified pinned-carrier equivalence.

Forbidden for authority:

* floating Newton polish;
* numerical optimizer convergence;
* PSLQ reconstruction without exact replay.

7. Reproducibility Contract
---------------------------

Run the crate:

```text
cargo test -p mub
```

Run the Lean firebreak:

```text
lake build MUB
```

Emit the deep-run terminalization report:

```text
cargo run -p mub --bin mub_deep_run -- --crate-root <omega_engine/crates/mub>
```

Attempt the exact upper replay:

```text
cargo run -p mub --bin verify_global_certificate -- --evidence-dir <omega_engine/crates/mub/public-export/evidence>
```

Current expected upper-replay result is exit code 3 with the two missing exact
artifacts listed above.

8. Literature Comparison
------------------------

The local source paper `mub6-wall-paper-v1.pdf` is treated as a literature
source for the pinned canonical d=6 wall, not as an Omega-native proof of full
MUB(6) or general MUB(n). The local published corpus search found only
incidental MUB references and scope-fence comparisons; those do not authorize a
MUB theorem.

9. Final Verdict
----------------

Current executable verdict: typed refusal for the general MUB(n) theorem and
missing-proof-obligation verdicts for full MUB(6) and MUB(10). This run does not
solve MUB(6), MUB(10), or MUB(n).

The current continuation adds a checked representation/operator ladder and a
Lean-verified scope firebreak. These sharpen the obstruction; they do not close
the missing proof obligations.

The later local-transport continuation checks the pinned H-transport receipt and
records it as a discharged sub-obligation. The remaining full MUB(6) blockers
are now more specific: loaded Q/PSD replay, exhaustive triple cover, transport
from every covered class into a wall-certified lane, and basis-gluing.

The latest atlas continuation adds an acceptance gate: a certified atlas plus
upper replay would switch the full MUB(6) extension verdict to exact obstruction.
Current receipts fail the atlas gate for explicit reasons above.

The latest finite-control continuation adds exact positive controls for d=2,
d=3, the prime-power composite d=4, d=5 in Q(zeta_120), d=9 over GF(9) in
Q(zeta_24), d=25 over GF(25) in Q(zeta_120), d=27 over GF(27) in
Q(zeta_24), d=49 over GF(49) in Q(zeta_28), finite characteristic-two
projector controls for d=4, d=8, d=16, and d=32, a d=6 three-basis tensor
lower-control, and a d=10 three-basis tensor lower-control. This strengthens
the benchmark ladder but does not close any complete MUB(6) obstruction,
complete MUB(10) obstruction, or the all-N typed-refusal gate.
