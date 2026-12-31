# Finite to continuum: derivations of the eight carried slices

Start with the **[Finite to Continuum monograph](https://github.com/dbccpage/omega_codex/blob/21e4f052e18252b452be3a99b63316d013d5f8e5/experiments/007_one_aleph_to_continuum/paper.md)** for the connected derivation and the [claim ledger](https://github.com/dbccpage/omega_codex/blob/21e4f052e18252b452be3a99b63316d013d5f8e5/experiments/007_one_aleph_to_continuum/paper_claim_ledger.md#graph-records) for the current status on stated terms. The November integration account below records the original eight slices. Its then-open G3 and G4 now have scoped discharges through DER-16216 (primitive dyadic roots) and DER-16203 (the axis square readout). OWE-10 and OWE-48 remain open. [Realization test](https://github.com/dbccpage/omega_codex/blob/21e4f052e18252b452be3a99b63316d013d5f8e5/experiments/007_one_aleph_to_continuum/paper.md#owe-10)

Source folder: `atlas/archive/030_finite_to_continuum` (code/, lean4/). This note states, for each carried
slice, what is derived, from what, and where the finite statement stops. Node ids are listed in
`dag/derivations/08_finite_to_continuum/integration_2026-11-11/ids.json`; slice labels F1 to F8 and G1 to
G4 are used below so that the text survives a renumbering.

All Lean is core-only Lean 4.33 (no Mathlib, no `Classical.choice`, no `sorry`; axioms
`propext` and `Quot.sound` only), checked by `code/rust/checks/checks_g02/bin/check_primitive_difference.rs` with
receipts `docs/ftc_*_verification.json` (6 modules, 103 theorems). The 49 statement mutants in
`code/rust/checks/checks_g08/tests/test_ftc_lean_mutations.rs` must fail to compile, and a mutant that fails only by name
resolution (an unknown identifier or field) counts as a test failure.

## Where the continuum enters

The legacy programme `pontryagin_duality.py` runs seven stages (0 to 6): finite exact
calculation on Z/N, the observed finite character group, an unbounded period (a modelling
declaration), the dual of Z as U(1) (imported from the literature), Haar normalization, host
amplitudes such as `sinc(pi/6) = 3/pi`, and an experimental float host for alpha (refused by the
file itself). Stages 0 and 1 are finite and are carried here (F1, F2). F4 locates what the stage-2
declaration is: no finite level separates the integer threads of the dyadic tower from the
others, since the inverse-of-three thread is the thread of no integer while each finite prefix
of it is a natural number's. That the threads form the 2-adic integers is the written argument
of the source note, not a constructed object here. Reading the dual as Z, and its dual as U(1),
is a priced input (G1), on either of two routes that must not be conflated. Discrete: the dual
of the discrete Pruefer group `A = Z[1/2]/Z` is `Z_2`, whose dual is `A` again; the integers
are a proper subgroup of `Z_2`. On this route two admissions are needed, and they are owed
separately. Selecting the subgroup `Z` of `Z_2` (G1 a1) leaves `Z` with the 2-adic topology it
inherits, and its continuous characters are those trivial on some `2^n Z`, so its dual is `A`
again: selection alone changes no dual. Giving the selected `Z` the discrete topology (G1 a2)
makes every character continuous, and only then is the dual `U(1)`. Topological: with the circle topology on `A`, continuous
characters extend to the completion `U(1)` and are indexed by Z, but `A` is not locally compact,
so reflexivity does not apply to `A`; the dual of Z is the completion `U(1)`. Stages 3 and 4 (the circle and its Haar integral) are owed (G2); F3
carries their finite shadow, normalized character sums equal to `[k = 0]` at every level above
the frequency, under a hypothesis of primitive roots (owed as G3). Stage 5 numbers are enclosed
as host values (F6), not derived. Stage 6 is not carried.

## F1 Finite cyclic duality (`FiniteToContinuum.FiniteCyclicDuality`, 27 theorems)

Pairing `pair N k x = k x mod N`. From `(k x) mod N` arithmetic alone: bilinear, symmetric,
nondegenerate (`pair N k 1 = k mod N`). A character is an additive map `chi : Nat -> Z/N`
(bounded values, `chi (x + y) = chi x + chi y mod N`). By induction on `x`,
`chi x = x chi 1 mod N = pair N (chi 1) x`, so every character is a pairing, kills the period,
and the index map is an additive bijection Z/N -> Hom(Z/N, Z/N). Points are separated because
`pair N 1 x = x` (the bidual evaluation is injective; surjectivity is not stated). Two factors:
the circle pairing `k1 x1/N1 + k2 x2/N2` is the residue `(k1 x1 N2 + k2 x2 N1) mod N1 N2`; an
additive map on `Nat x Nat` that kills `(N1, 0)` and `(0, N2)` is determined by its two axis
values, and the period law forces each axis value to be a multiple of the other factor
(`period_forces_multiple`), which gives an index pair, reducible below the periods (`pair2_mod`). Conversely every index pair gives such a
character (`ofIndex2`), and index pairs below the periods give distinct characters
(`index2_injective`, from point separation and the symmetry of `pair2` in index and point), so
the correspondence is one to one.

## F2 Exact character orthogonality (`FiniteToContinuum.CharacterOrthogonality`, 17 theorems)

For `chi` a character with values in commutative scalars, translation by `y` permutes Z/N, so
`chi y * S = S` where `S` is the character sum (`translate`, via `periodic_shift`). If
`chi y != 1` then `(chi y - 1) S = 0` and no zero divisors give `S = 0`. The negative control
is the point of the slice: in Z[C2], `(1 - g)(1 + g) = 0`, the character `x -> g^x` has
`chi 1 = g != 1`, and its sum `1 + g` is not zero. The premise is needed, not decorative. The
Gaussian Z/4 sums are computed directly on pairs, not through the `Scalars` structure. The
legacy lemmas range over any finite abelian group; the port covers Z/N.

## F3 Dyadic character sums (`FiniteToContinuum.DyadicCharacterStabilization`, 27 theorems)

With a primitive N-th root `zeta`, the frequency-`k` character is `x -> zeta^((k mod N) x)`; it is
trivial exactly when N divides k. By F2, its sum is 0 unless N divides k, and N ones if it does.
If `N > |k|`, then `N | k` only for `k = 0`; normalized by an inverse of N ones, the sum is
`[k = 0]`, which does not depend on N. Along levels `N = 2^n`, the normalized sum is therefore
`[k = 0]` at every level with `2^n > |k|`: constant from the first such level on. Unnormalized,
the `k = 0` sum is `2^n` ones and grows with n. Laurent polynomials follow by additivity; normalized, a polynomial sums to its constant
coefficient. The
legacy `discrete_sum_at_level` returned the indicator `[k = 0]` by definition; here the sum is
computed. A primitive `2^(m+2)`-th root gives a primitive fourth root, and the integers have
none, so over Int no level `n >= 2` has a primitive `2^n`-th root; the family of roots is a
hypothesis (G3), and no scalar ring in the repository supplies it yet.

## F4 Dyadic dual threads (`FiniteToContinuum.DyadicDualThreads`, 12 theorems)

DER-67 supplies the tower `Z/2^n -> Z/2^(n+1), m -> 2m` and its pairing restriction; from it,
the restriction of the level-(n+1) character of index k is the level-n character of index
`k mod 2^n`. A thread is a compatible choice of indices. Integers give threads (`intThread`).
The thread `third` is defined level by level: at level n+1 take `third n` or `third n + 2^n`,
whichever satisfies `3 t = 1 mod 2^(n+1)` (`third_spec`). If an integer m had
`m mod 2^n = third n` for all n, then `3 m - 1` would be divisible by every `2^n`, hence zero
(`eq_zero_of_all_pow_dvd`), and 3 does not divide 1 (`third_not_integer`,
`third_thread_not_integer`). Yet every finite prefix of a thread is the prefix of a natural
number's thread. Consequence: no finite level distinguishes integer threads from the rest;
integer selection is owed (G1 a1, discrete route), and the discrete topology on the selected
integers is a second admission (G1 a2). The written argument, including the topology on Z[1/2]/Z of its
section 3 and the `-1/3` family of its section 4, is in
`atlas/finite_obstruction_calculus/witnessed_difference_programme/docs/01_substantiated/cs_q_presentation_completion.md`;
the Lean carries the first point of section 4 with the `+1/3` thread.

## F5 Cochain symmetry (`FiniteToContinuum.CochainSymmetry`, 7 theorems)

Three levels, a point `z0` at the bottom and a zero `z2` at the top, `d0`, `d1` with
`d1 (d0 x) = z2`, and maps commuting with both. The top zero is fixed without assuming it:
`p2 z2 = p2 (d1 (d0 z0)) = d1 (p1 (d0 z0)) = d1 (d0 (p0 z0)) = z2`. Then
`d1 (p1 c) = p2 (d1 c) = p2 z2 = z2`, and `p1 (d0 x) = d0 (p0 x)`. Linearity over Q and the
invertibility of the legacy linear equivalences play no part and are dropped. Fixtures: the
vertex reflection of the triangle is a symmetry; a map that zeroes the third edge does not
commute with `d1` and breaks a cocycle.

## F6 Certified interval enclosures (`code/rust/checks/checks_g08/bin/check_ftc_interval_calculus.rs`; Lean anchor `FiniteToContinuum.EnclosureAlgebra`)

The interval library is exact (Fractions, floats refused). Lean carries the algebra the library
relies on, over Int with cleared denominators: sum, negation, difference, product of nonnegative
enclosures, and outward rounding (floor for the lower end, ceiling for the upper). Each
transcendental enclosure carries its own written certificate in the docstring (Taylor tail with
a geometric bound; the atanh series tail of sign z; Leibniz bracketing; Machin with alternating
bounds). The check tests those certificates against independent exact facts, not floating
point: the Archimedes bracket and the published digits of pi (a reference bracket of width
`10^-30`), and round trips. Two legacy defects are fixed: the order-1 alternating enclosure
`[0, 0]` of `ln(3/2)`, now refused; and for `-1 < u < 0` the lower end was an upper bound,
which raised on points and gave a false enclosure on intervals such as `[-1/2, 1/2]`, now
checked.

## F7 Discretization defect carriers (`code/rust/checks/checks_g03/bin/check_ftc_discretization_defect.rs`; Lean anchor)

A carrier is a discrete interval, a spacing `a`, an order `p`, and a declared constant `C`; its
enclosure widens by `C a^p`. Soundness is conditional: if `|E(a)| <= C a^p` the enclosure
contains the exact value (`carrier_encloses`), and refinement keeps it (`refinement_encloses`).
The trapezoid sum is defined in Lean (scaled by `2 N^3`, `trapScaled`); on `x^2` it is
`N^2 + 2 sumSq N`, and `3 (N^2 + 2 sumSq N) = 2 N^3 + N` (induction), i.e.
`T_N - 1/3 = 1/(6 N^2) = (M2/12) h^2` with `M2 = 2`. The bound is attained, so the enclosure is
tight, and with `M2 = 1` it misses `1/3` at every N (`understated_constant_misses`). The
constant itself is not derived for any observable (G4).

`refinement_encloses` assumes one value `x` in both enclosures. The check carries that premise
as a declared observable on each carrier and refuses to refine carriers of different
observables: a carrier about 0 with enclosure `[-1, 1]` and one about 2 with `[1, 3]` are both
valid, and their intersection `{1}` contains neither value. Equal names declare the common
referent; they do not establish it.

A trapezoid carrier carries no name. Its observable is a `PolynomialIntegral`, an immutable
specification of the integrand by exact coefficients (trailing zeros dropped), and the rule
evaluates that polynomial, so two trapezoid carriers have one observable exactly when they
integrate the same polynomial. The counterexample this closes: `x^2` at `N = 1` gives
`[1/3, 2/3]` and `x^3` at `N = 2` gives `[3/16, 7/16]`; each is valid, they meet in
`[1/3, 7/16]`, which misses `1/4`, and refinement now refuses them. The observable is
mandatory (an anonymous function is refused), `n` must be an int at least 1 and `M2` exact and
non-negative, so `M2 = 0.1`, `n = True` and `n = 4.0` are refused before any arithmetic.

## F8 Neville extrapolation (`code/rust/checks/checks_g08/bin/check_ftc_neville_extrapolation.rs`; Lean anchor)

With `x = L^-p`, Neville's tableau at `x = 0` is exact on data that are polynomials of degree
less than the number of nodes. The two-node case, `(A2 g2 - A1 g1)/(A2 - A1) = f` when
`A_i g_i = f A_i + c`, is the Lean anchor, together with the general wrong-power statement; the
check covers 2 to 5 nodes. On interval data the check confirms, for 8 cases, that the apex
contains every corner extrapolant; since the extrapolant is affine in the data, the corners
bound every choice inside the boxes. Soundness for other data rests on the inclusion property of
interval arithmetic. The input contract is exact: `p` must be an int at least 1 (a fractional
`p` would make `L ** p` a float, whose binary value a Fraction keeps), and there must be one
exact value per length. The output is labelled `UNCERTIFIED_EXTRACTION_PROXY`, and the label
travels with the value: `neville_at_zero` returns an immutable `Extraction` holding the value,
the status, the assumptions under which it would be the limit, and its provenance (method,
script, `p`, lengths, values). A direct caller cannot receive the number without its status;
an `Extraction` does no arithmetic, equals only another `Extraction`, and one with another
status or no assumptions is refused. That the data have such an expansion is the regularity
input owed as G4.

## Evidence class of F6 to F8

F1 to F5 are `FORMALLY_CORRESPONDENT`: the claim is the Lean statement. F6 to F8 are
`LEAN_ANCHORED_COMPUTATIONAL_CHECK`: the Lean anchor holds the exact algebra the checks rely on,
the Rust implementations are not shown correct in Lean, and the transcendental enclosures rest
on their written certificates and the sampled checks. The audit records the class beside the
PERFECTED classification, which only says that each facet passes.

The class is not taken on trust. `code/rust/checks/checks_g08/src/dag_evidence_class.rs` (and its copy in `checks_g03`) constrains it to these two
values, and checks the witnesses: a DERIVED node; a Lean file, module and verified receipt for
that file, with every listed theorem in the receipt's census; for `FORMALLY_CORRESPONDENT`, no
standalone computational check (a claim resting on a Rust computation is not the Lean
statement); for `LEAN_ANCHORED_COMPUTATIONAL_CHECK`, at least one such check on disk. The DAG
validator refuses a node that fails them, and the audit generator stops instead of copying the
class. What the check cannot see: whether the Lean statement says what the node's prose says.

## Not carried from the source

- `code/meron_source_response.py`, `code/meron_wilsonian_bridge.py`: import a model module that
  is not in the source folder (`meron_wilsonian_bridge.py` fails to import); their numbers
  `Z(4) = 912`, `Z(6) = 33012`, `Z(8) = 973824` are not reproduced.
- `discretization_defect.py`, `Discrete1DHamiltonianSolver`: its remainder
  `(omega/2)(omega a)^4/100` has no derivation in the file.
- `wilsonian_extrapolator.py`: extensive data (`Z(L) = L f + Delta(L)`), the residuals
  `Delta(L)` and `select_lengths`.
- `pontryagin_duality.py` stage 6 (experimental alpha host) and the prose line that R is
  self-dual.
- `circle_haar.lean`: the Mathlib Haar statements; owed as G2.
- `continuous_haar_limit.py` (does not import as shipped; its level sum is the indicator by
  definition).

Thematic neighbours with no import (no DAG edge): F1 and the tower of F4; DER-55 (computed
simplicial cocycles) and F5.
