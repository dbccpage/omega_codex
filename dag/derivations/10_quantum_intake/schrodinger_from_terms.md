# Schrödinger from our terms: how far the finite chain gets

Written 2026-11-17 for Jeremy, from a student's whiteboard attempt (Euler's formula,
series for sin, cos and e^x, plane waves, trig identities) and a chatbot reply that
said the action gives the phase exp(iS/ħ), composing short-time kernels gives
Schrödinger, and four things are not forced by L1 weights plus an L2 form. This note
checks those claims against main at 768f9b64. It registers no node and changes no
count. Nothing here is a statement about a physical system: every result is a finite
identity or a finite census, and the physics names (ħ, m, energy, momentum) are used
only to say which standard reading we are **not** deriving.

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
| 9 Quadratic kernel composes | two steps of cost a(Δx)² = one step of cost (a/2)(Δx)² times an end-free factor, every odd N and N = 2; fails at N = 4 | DER-347 `quadratic_middle_sum`, DER-345 | L+R; the factor (a Gauss sum) is not evaluated |
| 10 Mass keeping | which step costs give a kernel K with K K† = N·I | this note | scratch (p = 3, 5, 7); Gauss-sum modulus owed (OWE-3123) |
| 11 Plane waves | characters of Z/N | DER-174 | L |
| 12 Quadratic in momentum | K e_k = G(a) z^(kx − k²/(4a)) on Z/p | this note | scratch (p = 3, 5, 7) |
| 13 Potential | a site phase z^(−V(x)) inside the sum | DER-345 gauge covariance covers end factors only | none |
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
a quadratic phase (Step 9), and DER-345 shows this breaks at N = 4.

New here (scratch, appendix): take a translation-invariant kernel
K(x, y) = z^(c(y − x)) on Z/p, p prime, with c any function Z/p → Z/p. Ask for mass
keeping, K K† = p·I. Over all p^p functions c:

| p | all step costs | mass keeping | quadratic (a x² + b x + e, a ≠ 0) | mass keeping, not quadratic |
|---|---|---|---|---|
| 3 | 27 | 18 | 18 | 0 |
| 5 | 3,125 | 100 | 100 | 0 |
| 7 | 823,543 | 294 | 294 | 0 |

So at p = 3, 5, 7, translation invariance plus mass keeping **forces** the step cost
to be quadratic in the step. The linear part b is a momentum offset and e a global
phase. For every prime p this matches a known theorem on planar functions over prime
fields (Gluck 1990; Rónyai and Szőnyi 1989; Hiramine 1989). We cite it and do not check
it beyond p = 7.

Then completing the square gives the plane-wave law (scratch, all a ≠ 0, all k, x):
K e_k = G(a) · z^(kx − k²/(4a)) · e_k. The eigenphase is quadratic in the momentum
index k. Completing the square is the finite trace of the Legendre transform
(max over v of pv − av² is p²/(4a)). This gives the shape of W4. The constants (a ↔
m/(2ħε)) are standard physics we do not claim.

Terms: translation invariance (the shift, as in the DER-348 fixture); a root of exact
order p, used as "Σ n_j z^j = 0 iff all n_j are equal"; mass keeping itself.

### (3) Why evolution is linear and keeps the norm

Linear: the amplitude is a sum (DER-344, `mul_sum`), so linearity is the term OWE-118
(amplitudes add), not a result. Norm keeping: no node derives it. The census above
shows it **selects** the quadratic cost rather than following from it. The L2 form
(DER-9700) is on main; the conjugate pairing that makes K† meaningful is IMG-03
(imagined). The chatbot is right that this is not forced by L1 plus L2 alone.

### (4) Why this particular action

Free part: within the census, given translation invariance and mass keeping on Z/p,
the step cost is forced up to a, b, e (p ≤ 7 checked). The potential V is not forced:
nothing on main puts a site-dependent phase inside the sum (Step 13). The chatbot's
claim holds for V, and is sharper than it said for the kinetic part.

## 4. What a functional is

A function takes a number and returns a number. A **functional** takes a whole path
and returns one number. Finite form: a path is a list of integers, one per tick,
and the action adds a cost for each step.

Example (cost a = 1 per squared step, no potential), paths from 0 to 4 in three steps:

| path | steps | S = Σ (step)² |
|---|---|---|
| (0, 1, 3, 4) | 1, 2, 1 | 6 |
| (0, 1, 2, 4) | 1, 1, 2 | 6 |
| (0, 2, 2, 4) | 2, 0, 2 | 8 |
| (0, 4, 4, 4) | 4, 0, 0 | 16 |

The "derivative of a functional" is how S changes when one entry moves. Moving the
middle entry c between neighbours p and q by e changes S by
e·2(2c − p − q) + 2e² (DER-336 `amp_step`, Lean). The coefficient of e is the second
difference; setting it to zero is the finite Euler–Lagrange equation, and DER-348
turns it into a kept charge for the shift. The quantum version weights each path by
z^S and adds the weights (DER-344).

## 5. Verdict

**As far as the student: yes, in finite form.** W1 and W2 are on main in Lean (DER-343,
DER-174), and composition of the quadratic kernel is on main (DER-347).

**One step further (scratch, not yet on main):** on Z/p, mass keeping plus translation
invariance forces the quadratic step cost (p = 3, 5, 7), and the plane waves then
evolve by z^(−k²/(4a)) per tick. That is the exact discrete-time, discrete-space free
evolution with a dispersion quadratic in momentum: the finite shape of W4, which the
whiteboard had to put in by hand.

**Not yet:** the differential equation (OWE-120), ħ and m (none), the potential
(none), the conjugate pairing (IMG-03), the Born rule (IMG-04). Superposition (W5) and
mass keeping are terms we hold, not results.

**Shortest next obligation.** Register one node, "Mass-keeping shift-invariant phase
kernels on Z/p are the quadratic ones": (a) Lean core-only for every odd prime p, the
easy direction (quadratic ⇒ c(x+a) − c(x) is a bijection ⇒ K K† = p·I, using the
character sum of DER-176) and the plane-wave law by the shift reindexing already in
DER-347; this also gives |G(a)|² = p and discharges OWE-3123 for prime p; (b) the Rust
census of the appendix for p = 3, 5, 7 as the check of the hard direction, with the
general prime case recorded as a cited known theorem. After that, the next step is
OWE-120 item 2 (the limit) for the quadratic kernel only.

## 6. Can the step cost change from place to place? (p = 3)

Question: let c(x, d) be the cost of the step from site x to site x + d on Z/p, so
the kernel is K(x, x + d) = z^(c(x, d)) and any site may use its own rule. Which such
costs keep mass (K K† = p·I)? If a coefficient a(x) of d² could vary from site to site
and still keep mass, the bookkeeping alone would carry a place-dependent "ruler".

Scratch census at p = 3 (all 3^9 = 19,683 tables, Rust, integers): **486 keep mass, and
all 486 are a·d² + b·d + f(x + d) − f(x) + g(x) with a ≠ 0 constant**: one rule seen
through a relabelling of phases at the sites (f) and a phase per row (g). No keeper
has a second difference in d that varies with x.

Reading: at p = 3, mass keeping forces the quadratic rule to be the same at every
site. A place-dependent coefficient needs an extra term beyond mass keeping. Open: the
same statement for every odd prime (p = 5 has 5^25 tables, so it needs a proof or a
structured search). Not claimed: anything about gravity or a physical metric.

## 7. Swarm: forcing ħ, the phases and the cycle (2026-11-17)

Four proposers, one adversary each, one refine round (12 agents). All four survived
the attack in a narrowed form. Each has a core-only Lean file (imports only `Init`,
axioms within propext and Quot.sound, no sorry, no native_decide) and a Rust test file
(integers only); both were re-run by the adversary and again by the thread on
2026-11-17. The files sit in [`phase_kernels_swarm/`](phase_kernels_swarm/) next to
this write-up, **unregistered**: no DAG node, no lake target, no cargo target yet (see
"Next"). Statements below are the checked ones, 500 characters or less.

**ħ (`HbarTurnQuantum.lean`, theorems `forced_denominator`, `least_units`, `attained`,
`units_not_forced`, general in N, M, A; Rust 4 tests).** On Z/N take the phase
z^(A d²), z of order M. Being a function of d mod N (M | 2AN, M | AN²) and the
mass-keeping test (M ∤ 2Au for 0 < u < N) force M / gcd(A, M) = D(N), with D(N) = N for
odd N and 2N for even N. So the smallest step of action is 1/D(N) of a turn, reached at
A = 1. The relabelling (M, A) → (kM, kA) keeps both tests and every readout, so the
number of cost units per turn, the size of ħ, is a unit choice. **ħ itself is not
forced; its fraction of a turn per site count is.** This also explains the N = 4
failure of DER-345: four sites need eight units per turn. Terms: shift-invariant
quadratic cost; the step from the arithmetic test to K K† = N·I is the root-sum term of
DER-176, checked exactly in Z[ζ_M] by Rust for N ≤ 8, M ≤ 24, not in Lean.

**Mass keeping (`QuadraticMassKeeping.lean`, theorems `row_orth`, `row_diag`,
`plane_wave`, general for every odd prime; Rust census 6 tests).** For every odd prime
p (Euclid property, p ∤ 2), z of exact order p in a ring without zero divisors, and
c(d) = αd² + βd + γ with p ∤ α: Σ_x z^(c(x−y) − c(x−y')) is 0 for y ≢ y' and p ones for
y = y'. If 4aw ≡ 1: Σ_x z^(a(x−y)² + kx) = G(a)·z^(ky − wk²), G(a) = Σ_x z^(ax²). The
converse (mass keeping ⇒ quadratic) is the census of §3 at p = 3, 5, 7 only. A fixture
(Z/7, z = 2, p = 3) shows the terms can be met. The K K† reading still needs IMG-03.

**Cycle (`QuadraticCycle.lean`, theorems `mode_period`, `all_modes_period`,
`least_period`, `eigen_is_wave`, `eigen_root`; Rust 3 tests).** Given the plane-wave
law, mode k ≢ 0 comes back in step with mode 0 exactly when p | t, so the kernel's
period is p and the coefficient a sets the phases, never the period. K^t is checked
scalar at t = p and at no 0 < t < p directly on the kernel for p = 3, 5 (all a) and
p = 7 (a = 1, 3, 6) in Lean, and for p ≤ 13 in Rust. Shift eigenvectors are exactly the
waves λ^x with λ^p = 1 ("a wave is z^x").

**Root order (`RootOrderForced.lean`, finite census by `decide`; Rust 6 tests).**
Shift-invariant kernels on Z/N with c(0) = 0 and K K† = N·I: at N = 2 they exist exactly
when 4 | M (phase ±i); at N = p ∈ {3, 5, 7} exactly when p | M, always p(p − 1) of them,
every phase of order p, all self-composing, and a larger M adds nothing. Rival: N = 4,
6, 8 keep mass but none composes, and their phases are not confined (N = 8, M = 8: 32
of 64 use order 8). Lean covers N = 2, 3, 5, 4; N = 7 is Rust only.

**Answer to "force ħ, the phases, the cycle":** the phase order is forced (p at an odd
prime number of sites, i at two); the cycle is forced (period p); the fraction of a
turn per step of action is forced (1/D(N)); the size of ħ in cost units is not, it is
a unit choice. The number of sites N is still not fixed by anything here.

**Next.** Register these as DAG nodes, moving their Lean from `phase_kernels_swarm/`
into `lean4/` and their Rust into `code/rust`, as its own change. That waited on the
terms rename of the DAG schema (#288), which landed on main as a76e3013, so it is now
unblocked. The next open question
(can the step cost change from place to place, for every odd prime, not only p = 3) is
set up as a swarm problem in `experiments/swarm3/problem_place_cost.md`.

## Appendix: the scratch check

Rust, integers only, about 0.5 s. A sum Σ_j n_j z^j with z of exact order p (p prime)
is zero exactly when all n_j are equal, so K K† = p·I exactly when, for every shift
a ≠ 0, each residue occurs equally often among c(x + a) − c(x).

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
// Plane-wave law, as multisets of exponents (exact without reduction):
// { a(y-x)^2 + k y : y } = { a u^2 + k x - k^2/(4a) : u }  for all a != 0, k, x.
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

Output: `p=3: 18, 18, 0`; `p=5: 100, 100, 0`; `p=7: 294, 294, 0`. The plane-wave
multiset check passed for every a ≠ 0, k and x at p = 3, 5, 7.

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
