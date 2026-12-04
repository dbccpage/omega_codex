# Schrödinger from our terms: how far the finite chain gets

Written 2026-11-17 for Jeremy, from a student's whiteboard attempt (Euler's formula,
series for sin, cos and e^x, plane waves, trig identities) and a chatbot reply that
said the action gives the phase exp(iS/ħ), composing short-time kernels gives
Schrödinger, and four things are not forced by L1 weights plus an L2 form. This note
checks those claims against main at 768f9b64. It registers no node and changes no
count. Nothing here is a statement about a physical system: every result is a finite
identity or a finite census, and the physics names (ħ, m, energy, momentum) are used
only to say which standard reading we are **not** deriving.

Revised the same day after a review of PR #293: the plane-wave law had its spatial
factor twice, mass keeping is now stated as scaled (with the normalised step
U = K/G(a)), the census carrier is named (Z[ζ_p], characteristic zero), the N = 2
composition case is split off, the root-order census carries its bounds, and §6 now
records a p = 5 counterexample from the review.

Further review of the same PR distinguishes the reduced phase denominator from
its numerator, supplies a self-composing p = 5 counterexample in the fixed shift
coordinate, and records an exhaustive p = 5 reduction under diagonal gauge and
global phase. All Lean and Rust files, including these regressions, were then
replayed natively in the cloud box (2026-11-17, Lean 4.33.0, rustc 1.97.0): every Lean
file checks with axioms within propext and Quot.sound, after one fix
(`coefficient_phase_not_forced` needed `unfold WD` before `decide`), and every Rust
test passes. The PowerShell suite of the swarm runner still has to run on the laptop.
See `experiments/swarm3/review_293.md` for the verification record.

## 1. What the whiteboard path needs

The textbook route has five inputs. Only the first two are mathematics; the rest are
physics put in by hand.

| # | Input | Kind |
|---|---|---|
| W1 | e^{iθ} turns adding exponents into multiplying amplitudes | mathematics |
| W2 | plane waves e^{i(kx−ωt)} are the states a shift only multiplies by a phase | mathematics |
| W3 | E = ħω and p = ħk | physics, supplied |
| W4 | E = p²/2m (energy quadratic in momentum) | physics, supplied |
| W5 | superposition: solutions add | physics, supplied |

The sin and cos series are not needed: in the finite setting the phase is a residue
mod N and e^{iθ} is `iph` of DER-347, a power of a root z with z^N = 1.

## 2. The chain, step by step

Status: **L+R** = Lean and Rust on main; **L** = Lean on main; **cond.** = proved
only on stated terms; **scratch** = checked in this note (Rust, integers only, see the
appendix), not on main; **imagined** / **owed** = no Lean; **none** = no node.

| Step | What it says | Where | Status |
|---|---|---|---|
| 0 Floor | one occurrence, a host two-ness | DER-333, DER-401 | L+R |
| 1 Paths | finite paths, concatenation, duration | TFQ-0550 | L+R |
| 2 Action | a value on a whole path = sum of step costs (a functional, §4) | DER-343, DER-125 | L+R, per-step cost supplied (OWE-03, S5) |
| 3 L1 weights | extensivity over disjoint replicas gives the weighted L1 gauges | TFQ-0357 (DER-11040) | L |
| 4 Normalization | weights sum to one, the l1 defect | DER-9701 | L+R |
| 5 L2 form | finite l2 form, Cauchy–Schwarz, l2 ≠ l1 | DER-9700 | L+R |
| 6 L1 → L2 pairing | the polarised pairing is the readout | DER-82 on OWE-14, 15, 16; DER-9145, DER-9154 | cond.; the bridge IMG-03 is imagined (being built in another thread) |
| 7 Phase | phase of a path = z^(action); costs add, phases multiply | DER-343, DER-176, DER-262 | L+R; a root of exact order N is a term (DER-176); every dyadic order owed (OWE-49); the circle owed (OWE-48) |
| 8 Amplitudes add | sum over middle configurations; composition of path sums | DER-344 `amp_compose` | L+R on the term OWE-118 (amplitudes add) |
| 9 Quadratic kernel composes | two steps of cost a(Δx)² = one step of cost a·2⁻¹(Δx)² times an end-free factor at odd N = 2h + 1 (2⁻¹ = h + 1 mod N); at N = 2 the endpoint coefficient is a itself; DER-345 gives an explicit N = 4 counterexample (z = i) to the composition rule | DER-347 `quadratic_middle_sum` (odd N), `two_units_middle_sum` (N = 2), DER-345 `fourth_period_obstruction` | L+R; the factor (a Gauss sum) is not evaluated |
| 10 Mass keeping | which step costs give a kernel K with K K† = N·I (scaled; read in Z[ζ_p] with ζ* = ζ⁻¹) | DER-11500, DER-11501 | L+R for the quadratic cost; the converse is a census at p = 3, 5, 7 (OWE-9500); the prime Gauss-sum norm is DER-11501, the rest of OWE-3123 owed |
| 11 Plane waves | characters of Z/N | DER-174 | L |
| 12 Quadratic in momentum | K e_k = G(a) z^(−k²/(4a)) e_k on Z/p, i.e. (K e_k)(x) = G(a) z^(kx − k²/(4a)) | this note | scratch (p = 3, 5, 7, 11) |
| 13 Potential | a site phase z^(−V(x)) inside the sum | DER-11506: at one step V drops out of every row pair, so mass keeping does not select it; a site-dependent quadratic coefficient breaks mass keeping, the drift may vary only by a permutation; DER-345 covers end factors | L+R for one step; a potential between steps not claimed |
| 14 Limit | finite path sum → integral, difference → derivative, i ħ ∂ψ/∂t = … | OWE-120 (items 1–4), OWE-46 | owed |
| 15 ħ, m | units per turn and the cost coefficient as physical constants | none | none |
| 16 Born rule | weights = squared amplitudes in general | IMG-04 | imagined |

Related recovered claims, all owed: skew-Hermitian generators keep L2 mass while a
stochastic Laplacian loses it (OWE-3352, OWE-3355); the Euler step I − iτH is not
mass keeping (OWE-4705); Cayley steps are (OWE-4699, OWE-4809); the Schrödinger
residual of a classical branch (OWE-3012 to OWE-3018).

## 3. The four obstructions, checked against main

### (1) Why phases compose through e^{iS/ħ}

On main: DER-343 makes the phase of a path z^(sum of step costs), so concatenating
paths multiplies phases; DER-344 composes path sums. That is W1 in finite form.

Terms it holds on: additive step cost (S5, OWE-03); a phase carrier with a product
(DER-343); amplitudes add (OWE-118); a root z of exact order N whose powers sum to
zero (the hypothesis of DER-176). Owed: a root for every dyadic order (OWE-49), the
circle and a real action (OWE-48, OWE-120 item 1). ħ appears only as "N cost units per
turn"; no node fixes N. The chatbot's claim is right as a description of the textbook
route; we do not derive the exponential, we hold it on the terms above.

### (2) Why kinetic energy is quadratic in momentum

On main: DER-347 shows the quadratic step cost is special: its two-step sum is again
a quadratic phase (Step 9), and DER-345 gives an explicit N = 4 counterexample.

New here (scratch, appendix): take a translation-invariant kernel
K(x, y) = z^(c(y − x)) on Z/p, p prime, with c any function Z/p → Z/p. Ask for mass
keeping, K K† = p·I, read in Z[ζ_p] with ζ* = ζ⁻¹. This is scaled mass keeping; the
step that keeps mass exactly is U = K/G(a), see (3). Over all p^p functions c:

| p | all step costs | mass keeping | quadratic (a x² + b x + e, a ≠ 0) | mass keeping, not quadratic |
|---|---|---|---|---|
| 3 | 27 | 18 | 18 | 0 |
| 5 | 3,125 | 100 | 100 | 0 |
| 7 | 823,543 | 294 | 294 | 0 |

So at p = 3, 5, 7, translation invariance plus mass keeping **forces** the step cost
to be quadratic in the step. The linear part b is a momentum offset and e a global
phase. For every odd prime p this matches a known theorem on planar functions over prime
fields (Gluck 1990, Discrete Math. 80, 97–100; Rónyai and Szőnyi 1989; Hiramine 1989).
We cite it as an imported theorem and do not check it beyond p = 7. A precise
reference is Theorem 2.2 of Minami and Nakagawa, [On planar functions of elementary
abelian p-group type](https://www.math.sci.hokudai.ac.jp/hmj/page/37-3/pdf/730.pdf)
(2008), which states the result for odd prime degree and credits those authors.

Then completing the square gives the plane-wave law. For c(d) = a d² + b d + e and
G(a) = Σ_d z^(a d²): K e_k = G(a) · z^(e − (k + b)²/(4a)) · e_k, or in components
(K e_k)(x) = G(a) · z^(kx + e − (k + b)²/(4a)). With b = e = 0 the eigenvalue is
G(a) · z^(−k²/(4a)), and the eigenphase is quadratic in the momentum index k. Checked
exactly as count vectors for every a ≠ 0, b, e, k and site x at p = 3, 5, 7
(`plane_wave_law_general_cost_p3_p5_p7` in `checks_g07/tests/test_quadratic_mass_keeping.rs`;
b = e = 0 also at p = 11); `doubled_spatial_factor_is_wrong` guards the formula an
earlier draft printed. Completing the square is the finite trace of the Legendre
transform: over the reals with a > 0 the maximum of kv − av² is k²/(4a); over Z/p there
is no order, only the completed-square identity. This gives the shape of W4. The
constants (a ↔ m/(2ħε)) are standard physics we do not claim.

Terms: translation invariance (the shift, as in the DER-348 fixture); mass keeping
itself; the carrier Z[ζ_p], characteristic zero, ζ of exact order p, where
Φ_p = 1 + X + … + X^(p−1) is the minimal polynomial, so Σ n_j ζ^j = 0 iff all n_j are
equal. Exact order alone does not give that: in F₁₁, z = 3 has order 5 and
2z³ + 3z⁴ = 0 with the uneven counts (0, 0, 0, 2, 3)
(`finite_field_breaks_the_histogram_converse`). The forward direction (quadratic ⇒
orthogonal rows) needs only a ring without zero divisors (`row_orth`, §7).

### (3) Why evolution is linear and keeps the norm

Linear: the amplitude is a sum (DER-344, `mul_sum`), so linearity is the term OWE-118
(amplitudes add), not a result. Choosing mass keeping as a requirement is a term.
On the stated algebraic terms, a nondegenerate quadratic cost does imply scaled
mass keeping (`row_orth` and `row_diag`, §7). Conversely, in the shift-invariant
characteristic-zero census, mass keeping selects the quadratic costs. Neither
direction establishes that a physical evolution must satisfy those terms.

K K† = p·I is scaled: the raw K multiplies the squared norm by p, and its eigenvalues
carry the Gauss factor G(a). The step that keeps the norm exactly is U = G(a)⁻¹ K over
Q(ζ_p), where G(a) G(a)* = p makes G(a) invertible: then U U† = I and, for b = e = 0,
U e_k = z^(−k²/(4a)) e_k, so U^p = I. The raw K returns only up to a scalar,
K^p = G(a)^p·I; at p = 3, a = 1, G = 1 + 2ζ and K³ = (−3 − 6ζ)·I ≠ I
(`raw_kernel_returns_up_to_the_gauss_scalar`, p ≤ 11). Dividing by √p instead leaves a
common Gauss phase and need not give period p. The L2 form
(DER-9700) is on main; the conjugate pairing that makes K† meaningful is IMG-03
(imagined). The chatbot is right that this is not forced by L1 plus L2 alone.

A time step from a generator, not a kernel: for self-adjoint `H` the Euler step
`I − iτH` has `U* U = I + τ² H²`, so it keeps the norm only when `H² = 0`; the Cayley
(implicit midpoint) step `(I + iτH/2)⁻¹ (I − iτH/2)` is unitary and keeps `⟨H⟩` exactly,
given the stated inverse (DER-11507; the inverse over `Q(i)` is OWE-9504). For
`H = (3/2) Z + 2 X` at `τ = 4/5` it is `−i(3Z + 4X)/5`. Signed closed-path sums of an Euler
transfer are bounded by the absolute ones, and on the two-fermion triangle the gap comes from
six negative paths of 27 (DER-11508).

### (4) Why this particular action

Free part: within the census, given translation invariance and mass keeping on Z/p,
the step cost is forced up to a, b, e (p ≤ 7 checked). The potential V is not forced:
at one step it drops out of every row pair (DER-11506, Step 13), while a quadratic
coefficient that changes from site to site breaks mass keeping. The chatbot's claim holds
for V, and is sharper than it said for the kinetic part.

## 4. What a functional is

A function maps inputs to outputs; its inputs need not be numbers. Here a
**functional** is a function whose input is a whole path and whose output is one
number. Finite form: a path is a list of integers, one per tick, and the action adds
a cost for each step.

Example (cost a = 1 per squared step, no potential), paths from 0 to 4 in three steps:

| path | steps | S = Σ (step)² |
|---|---|---|
| (0, 1, 3, 4) | 1, 2, 1 | 6 |
| (0, 1, 2, 4) | 1, 1, 2 | 6 |
| (0, 2, 2, 4) | 2, 0, 2 | 8 |
| (0, 4, 4, 4) | 4, 0, 0 | 16 |

The "derivative of a functional" is how S changes when one entry moves. Moving the
middle entry c between neighbours p and q by e changes S by
e·2(2c − p − q) + 2e² (DER-336 `amp_step`, Lean). The coefficient of e, 2(2c − p − q),
is minus twice the second difference p − 2c + q; setting it to zero is the finite
Euler–Lagrange equation, and DER-348
turns it into a kept charge for the shift. The quantum version weights each path by
z^S and adds the weights (DER-344).

## 5. Verdict

**As far as the student: yes, in finite form.** W1 and W2 are on main in Lean (DER-343,
DER-174), and composition of the quadratic kernel is on main (DER-347).

**One step further (scratch, not yet on main):** on Z/p, mass keeping plus translation
invariance forces the quadratic step cost (p = 3, 5, 7), and under the normalised
step U = K/G(a) (b = e = 0) the plane waves then evolve by z^(−k²/(4a)) per tick. That is
the exact discrete-time, discrete-space free
evolution with a dispersion quadratic in momentum: the finite shape of W4, which the
whiteboard had to put in by hand.

**Not yet:** the differential equation (OWE-120), ħ and m (none), the potential
between steps (DER-11506 covers one step), the conjugate pairing (IMG-03), the Born rule (IMG-04). Superposition (W5) and
mass keeping are terms we hold, not results.

**Shortest next obligation.** Register one node, "Mass-keeping shift-invariant phase
kernels on Z/p are the quadratic ones": (a) Lean core-only for every odd prime p, the
easy direction (quadratic ⇒ c(x+a) − c(x) is a bijection ⇒ K K† = p·I, using the
character sum of DER-176) and the plane-wave law by the shift reindexing already in
DER-347; this also gives |G(a)|² = p for prime p (now DER-11501; OWE-3123 stays open for
prime powers and the sign law); (b) the Rust
census of the appendix for p = 3, 5, 7 as the check of the hard direction, with the
general prime case recorded as a cited theorem. Before OWE-120 item 2 (the limit),
specify a family of finite kernels, maps between their state spaces, compatible
observables, a normalization and clock scaling, and a quantitative defect under
those maps. A single exact finite identity supplies none of those choices. The
concrete proposed operations are in `experiments/swarm3/review_293.md`.

## 6. Can the step cost change from place to place?

Question: let c(x, d) be the cost of the step from site x to site x + d on Z/p, so
the kernel is K(x, x + d) = z^(c(x, d)) and any site may use its own rule. Which such
costs keep mass (K K† = p·I)? If a coefficient a(x) of d² could vary from site to site
and still keep mass, the bookkeeping alone would carry a place-dependent "ruler".

**p = 3 (census).** All 3^9 = 19,683 tables, Rust, integers: **486 keep mass, and all
486 are a·d² + b·d + f(x + d) − f(x) + g(x) with a ≠ 0 constant.** Here f is a change of
basis (K → D_f⁻¹ K D_f) but g is not: it is an onsite phase after the step, keeps
K K† = 3·I and changes the dynamics (at a = 1, f = 0, g = (0, 0, 1) the trace goes from
3 to 2 + ζ, `onsite_phase_g_changes_the_spectrum`). So the family is one quadratic rule,
a basis change and an onsite phase, not one dynamics seen in different bases.

**p = 5 (counterexample, from the review).** σ = (0, 2, 1, 3, 4) on Z/5,
K(x, y) = ζ^(x σ(y)), c(x, d) = x σ(x + d) mod 5. K is a column-permuted Fourier matrix,
so K K† = 5·I. Every member of the family above has W(x, y) = c(x, y − x) of the form
P(x) + Q(y) − 2axy, whose mixed difference is the constant −2a; this W has mixed
differences (2, 4, 2, 1, 1) along y, and second differences in d at d = 0 of
(0, 3, 3, 0, 4), varying with the site. Lean `fm/lean/Math/PhaseKernels/PlaceCostP5.lean`
(`rows_flat`, `rep_mixed`, `not_rep`; core-only, axioms within propext and Quot.sound)
and Rust `checks_g07/tests/test_place_cost_p5.rs` (original suite: 8 tests; review regressions below; DER-11505).

Why p = 3 closed: every K = ζ^(x σ(y)) keeps mass, and its mixed differences are
σ(y + 1) − σ(y), constant iff σ is affine. All 6 permutations of Z/3 are affine; of the
120 permutations of Z/5 only 20 are, so 100 such kernels lie outside the family
(`p5_has_100_outside_p3_has_none`). The p = 3 result is a small-number accident.

Reading: mass keeping alone does not force one quadratic rule at every site; at p = 5
it allows a place-dependent cost. Next question: which further term excludes these
kernels? One candidate is self-composition (Step 9: K·K is a scalar times a phase
kernel). None of the 120 kernels ζ^(x σ(y)) at p = 5 self-composes, while the
translation-invariant quadratic does (`none_of_the_sigma_kernels_self_composes`); at
p = 3, 324 of the 486 keepers self-compose, 18 of them translation invariant
(`p3_keepers_that_self_compose`). That excludes one structured family; it does not
establish the converse for every table.

**Mass keeping plus self-composition still does not force the fixed-coordinate
family.** Use the same σ on both site indices:

```text
W(x,y) = (σ(y) − σ(x))² mod 5,
W = [[0,4,1,4,1], [4,0,1,1,4], [1,1,0,4,4],
     [4,1,4,0,1], [1,4,4,1,0]].
```

It is a simultaneous permutation conjugate of the usual quadratic kernel, so it
keeps mass. Completing the square after the bijective substitution m ↦ σ(m) gives

`K²(x,y) = G(2) ζ^(3 W(x,y))`, with `G(2) = 1 + 2ζ² + 2ζ³ ≠ 0`.

The mixed differences at (0,0) and (0,1) are 2 and 4. Every fixed-coordinate
`a(y−x)²+b(y−x)+f(y)−f(x)+g(x)` has constant mixed difference −2a, so this table is
outside that family. The new `conjugated_*` Lean statements check finite count
vectors and the obstruction; the two named Rust regressions replay mass keeping,
all 25 square identities and the mixed differences. Both pass natively.

The witness is inside the broader family when an arbitrary simultaneous site
bijection is allowed. The translation operator must be transported with that
bijection if it is to describe the same coordinates. Also, diagonal conjugation
is a change of basis, whereas an arbitrary onsite factor g changes the dynamics;
these operations must not be conflated.

**Exhaustive p = 5 reduction (independent exact arithmetic; Rust replay passes).**
Dephase a table by `Axy = Wxy − Wx0 − W0y + W00`. Its first row and column are zero,
and each other row must permute 1,2,3,4. Checking pairwise row differences gives
144 dephased mass-keeping tables. Write `W=A+r(x)+c(y)`. Diagonal conjugation and
a global phase reduce it uniquely to `A+s(y)`, with `s(0)=0`; both operations
preserve mass keeping and self-composition. Thus 144·5⁴ = 90,000 representatives
cover every mass-keeping p = 5 table for this question.

Exactly 480 representatives self-compose. They are precisely
`Wxy = k u(x)u(y) + c u(y)² + d u(y)`, where u permutes Z/5 and fixes 0 and 1,
`k,c ≠ 0`, and d is arbitrary. There are 6·4·4·5 = 480 such tables. Restoring the
diagonal gauge and global phase gives 1,500,000 self-composing tables out of
281,250,000 mass keepers. This supports the broader family with simultaneous site
relabeling and arbitrary onsite phases at p = 5; it is a finite census, not an
all-prime Lean classification. Only 24 canonical tables have constant diagonal
(`c = −k`, `d = 0`) and belong to the ordinary translation-invariant quadratic
orbit under diagonal gauge, simultaneous site relabeling and global phase.

The revised swarm problem asks for the exact larger-prime obstruction or
classification with the coordinate and equivalence terms fixed. Nothing here
establishes a gravitational field or a physical metric.

**Composition scope.** A self-composing kernel's phase-kernel output need not itself
self-compose. At p = 7, `Wxy=xy+2y²` gives `K²=G(2)K'`, with
`W'xy=6x²+5xy+y²`, but `(K')²=7J`, where Jxy is 1 for y=−x and 0 otherwise.
The added Rust regression `p7_self_composition_is_not_closed_under_repeated_squaring`
checks both stages as exact histograms. This is an obstruction to repeated closure
of the all-entry-phase class, not a counterexample to the broader family-membership
question. It passes natively.

## 7. Swarm: forcing ħ, the phases and the cycle (2026-11-17)

Four proposers, one adversary each, one refine round (12 agents). All four survived
the attack in a narrowed form. Each has a core-only Lean file (imports only `Init`,
axioms within propext and Quot.sound, no sorry, no native_decide) and a Rust test file
(integers only); both were re-run by the adversary and again by the thread on
2026-11-17. On 2026-11-18 the files were registered as DER-11500 to DER-11505, with
the Lean in `lean4/PhaseKernels/` and the Rust in the kernels crate (see "Next" and
[`phase_kernels/`](phase_kernels/README.md)). All five Lean files and five Rust files, with the review regressions, were
rerun on 2026-11-17 (Lean 4.33.0, axioms within propext and Quot.sound; rustc 1.97.0):
Rust tests 5 (ħ), 12 (place cost), 5 (cycle), 8 (mass keeping), 6 (root order) pass.
The test counts named below are the original suites. Each paragraph gives its bounds
and terms.

**ħ (`HbarTurnQuantum.lean`, theorems `forced_denominator`, `least_units`, `attained`,
`units_not_forced`, general in N, M, A; original Rust suite: 4 tests).** On Z/N take the phase
z^(A d²), z of order M. Being a function of d mod N (M | 2AN, M | AN²) and the
mass-keeping test (M ∤ 2Au for 0 < u < N) force M / gcd(A, M) = D(N), with D(N) = N for
odd N and 2N for even N. This fixes the order of the coefficient phase z^A and its
reduced denominator; it does not fix its reduced numerator. At N=M=5, A=1 and A=2
both pass WD and Orth, but the phase at displacement 1 is respectively 1/5 and 2/5
of a turn. For A=2 the phases appearing at individual displacements are 0, 2/5
and 3/5; the increment 1/5 belongs to the generated phase group and need not occur
as a single-step phase. `coefficient_phase_not_forced` and
`denominator_does_not_fix_the_coefficient_phase` record this regression.

The representative A=1, M=D(N) attains the least denominator. The relabelling
(M, A) → (kM, kA) keeps both tests and every readout, so M itself depends on the
cost-unit convention. **The denominator is forced on these arithmetic terms;
neither a unique coefficient fraction nor a physical value of ħ is forced.**
At N = 4 the test needs eight units
per turn, so the z = i kernel of DER-345 already fails mass keeping. Orthogonality and
composition are separate tests, though: with an eighth root w the quadratic kernel's
first row (1, w, −1, w) keeps mass, but its square has first row
(2 + 2w², 0, −2 + 2w², 0), so it still does not compose into a phase kernel
(`four_sites_no_self_composition`). Terms: shift-invariant quadratic cost; the step from
the arithmetic test to K K† = N·I is a term (the forward direction is DER-176's
character sum; both directions are checked exactly in Z[ζ_M], modulo Φ_M, by Rust for
N ≤ 8, M ≤ 24, not in Lean).

**Mass keeping (`QuadraticMassKeeping.lean`, theorems `row_orth`, `row_diag`,
`plane_wave`, general for every odd prime; Rust census 8 tests).** For every odd prime
p (Euclid property, p ∤ 2), z of exact order p in a ring without zero divisors, and
c(d) = αd² + βd + γ with p ∤ α: Σ_x z^(c(x−y) − c(x−y')) is 0 for y ≢ y' and p ones for
y = y'. If 4aw ≡ 1: Σ_x z^(a(x−y)² + kx) = G(a)·z^(ky − wk²), G(a) = Σ_x z^(ax²) (the
component form of K e_k = G(a) z^(−wk²) e_k). The converse (mass keeping ⇒ quadratic)
is the census of §3, in Z[ζ_p], at p = 3, 5, 7 only. A fixture
(Z/7, z = 2, p = 3) shows the terms can be met. The K K† reading still needs IMG-03.

**Cycle (`QuadraticCycle.lean`, theorems `mode_period`, `all_modes_period`,
`least_period`, `eigen_is_wave`, `eigen_root`; Rust 5 tests).** Given the plane-wave
law with b = 0, mode k ≢ 0 comes back in step with mode 0 exactly when p | t, so K^t is
a scalar exactly when p | t, and the coefficient a sets the phases, never the period.
That makes p the **projective** period of K: K^p = G(a)^p·I, not I. It is the true
period of U = K/G(a): U^p = I (`raw_kernel_returns_up_to_the_gauss_scalar`, p ≤ 11).
With a linear term b ≠ 0 the mode k = −2b stays in step with mode 0, so "every nonzero
mode" needs b = 0 or momentum counted from −b (`linear_term_keeps_mode_minus_2b_in_step`).
K^t is checked scalar at t = p and at no 0 < t < p directly on the kernel for p = 3, 5
(all a) and p = 7 (a = 1, 3, 6) in Lean, and for p ≤ 13 in Rust. Shift eigenvectors are
exactly the multiples f(0)·λ^x of the waves λ^x with λ^p = 1, when f(0) cancels ("a wave
is z^x", up to a factor).

**Root order (`RootOrderForced.lean`, finite census by `decide`; Rust 6 tests).**
Shift-invariant kernels on Z/N with c(0) = 0 and K K† = N·I in Z[ζ_M], **for the tested
M only**. N = 2 (M ≤ 16 Lean, M ≤ 24 Rust): they exist exactly when 4 | M (phase ±i).
N = 3 (M ≤ 12 Lean, ≤ 30 Rust), N = 5 (M ≤ 6 Lean, ≤ 20 Rust), N = 7 (M ≤ 14, Rust
only): they exist exactly when N | M, always N(N − 1) of them, all self-composing, every
phase an N-th root of unity (the phases generate the group of order N), so within these
bounds a larger M adds no kernel. No reduction from arbitrary M to these bounds is
proved. Rival: N = 4 (M ≤ 8 Lean, ≤ 16 Rust), 6 (M ≤ 12), 8 (M ≤ 8) keep mass but none
composes, and their phases are not confined (N = 8, M = 8: 32 of 64 use order 8).

**Answer to "force ħ, the phases, the cycle":** the phase order is forced within the
tested bounds (N-th roots at N = 3, 5, 7; i at N = 2); for every odd prime p, at M = p,
the forward direction (quadratic ⇒ mass keeping) is in Lean and the converse is the
cited planar-function theorem; arbitrary M is open. The cycle is forced (projective
period p for K, period p for U = K/G(a)). The reduced denominator of the quadratic
coefficient is D(N), while its reduced numerator remains free. A cost-unit change
does not determine a physical ħ. The number of sites N is still not fixed here.

**Next.** Registered on 2026-11-18 (milestone 5.1 and 5.2): DER-11500 mass keeping,
DER-11501 the Gauss-sum norm `G · G⁻ = p` at every odd prime (new, Lean), DER-11502 the
cycle, DER-11503 the root order, DER-11504 the turn units, DER-11505 the place cost at
p = 5, with OWE-9500 (the converse for every odd prime), OWE-9501 (every modulus M) and
OWE-9502 (place cost beyond p = 5) owed; see [`phase_kernels/`](phase_kernels/README.md).
`PlaceCostP5.lean` (§6) came from the review, not the swarm. Section 6 now
answers the fixed-coordinate question negatively and records the full p = 5
canonical census. `experiments/swarm3/problems/phase_kernels_place_cost.md` fixes the broader
family and asks what survives beyond that checked finite scope.

## Appendix: the scratch check

Rust, integers only, about 0.5 s. In Z[ζ_p] (characteristic zero, Φ_p the minimal
polynomial; not in a finite field, see §3) a sum Σ_j n_j ζ^j is zero exactly when all
n_j are equal, so K K† = p·I exactly when, for every shift a ≠ 0, each residue occurs
equally often among c(x + a) − c(x).

```rust
fn keeps_mass(c: &[usize], p: usize) -> bool {
    for a in 1..p {
        let mut h = vec![0usize; p];
        for x in 0..p { h[(c[(x + a) % p] + p - c[x]) % p] += 1; }
        if h.iter().any(|&n| n != h[0]) { return false; }
    }
    true
}
fn is_quadratic(c: &[usize], p: usize) -> bool {
    for a in 1..p { for b in 0..p { for e in 0..p {
        if (0..p).all(|x| c[x] == (a * x * x + b * x + e) % p) { return true; }
    }}}
    false
}
fn main() {
    for &p in &[3usize, 5, 7] {
        let (mut keep, mut quad, mut bad) = (0, 0, 0);
        let mut c = vec![0usize; p];
        for n in 0..p.pow(p as u32) {
            let mut m = n; for i in 0..p { c[i] = m % p; m /= p; }
            let (k, q) = (keeps_mass(&c, p), is_quadratic(&c, p));
            keep += k as u32; quad += q as u32; bad += (k != q) as u32;
        }
        println!("p={p}: mass keeping {keep}, quadratic {quad}, disagreements {bad}");
    }
}
```

Output: `p=3: 18, 18, 0`; `p=5: 100, 100, 0`; `p=7: 294, 294, 0`. This program does not
check the plane-wave law; the executable check is in
`checks_g07/tests/test_quadratic_mass_keeping.rs` (`plane_wave_law_p3_p5_p7_p11`,
`plane_wave_law_general_cost_p3_p5_p7`, `doubled_spatial_factor_is_wrong`), run with
`cargo test --offline -p checks_g07 --test test_quadratic_mass_keeping`: 9 passed.

### Place-dependent census (p = 3)

```rust
use std::collections::HashSet;
fn main() {
    let p = 3usize; let n = p * p;
    let mut keep = HashSet::new();
    for m in 0..p.pow(n as u32) {
        let mut c = vec![0usize; n]; let mut t = m;
        for i in 0..n { c[i] = t % p; t /= p; }          // c[x * p + d]
        let ok = (0..p).all(|y| (0..p).all(|y2| y == y2 || {
            let mut h = vec![0; p];
            for x in 0..p {
                let (d1, d2) = ((x + p - y) % p, (x + p - y2) % p);
                h[(c[y * p + d1] + p - c[y2 * p + d2]) % p] += 1;
            }
            h.iter().all(|&v| v == h[0])
        }));
        if ok { keep.insert(c); }
    }
    let mut gauge = HashSet::new();                        // a d^2 + b d + f(x+d) - f(x) + g(x)
    for a in 1..p { for b in 0..p { for f in 0..p.pow(p as u32) { for g in 0..p.pow(p as u32) {
        let fv: Vec<usize> = (0..p).map(|i| f / p.pow(i as u32) % p).collect();
        let gv: Vec<usize> = (0..p).map(|i| g / p.pow(i as u32) % p).collect();
        let mut c = vec![0; n];
        for x in 0..p { for d in 0..p {
            c[x * p + d] = (a * d * d + b * d + fv[(x + d) % p] + p - fv[x] + gv[x]) % p;
        }}
        gauge.insert(c);
    }}}}
    println!("keep {}, relabelled quadratic {}, keep outside {}",
        keep.len(), gauge.len(), keep.difference(&gauge).count());
}
```

Output: `keep 486, relabelled quadratic 486, keep outside 0`.
