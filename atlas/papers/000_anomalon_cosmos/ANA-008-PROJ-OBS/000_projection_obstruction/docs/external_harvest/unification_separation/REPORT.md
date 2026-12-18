# Slice E — Unification/separation of descent mechanisms + Hodge/DDA

AuthorityEffect: None. Evidence classes: [kernel] Lean 4.33 core-only fixtures
(`DescentSeparation.lean`, compiles, no sorry/axiom/admit); [exact] Python
Int/Fraction/Bool asserts (`models.py`, all pass); [owner] canonical internal
theorems cited, not reproved; [sampled] external decls in INVENTORY.md.
holds_on: finite carriers, exact coefficients as stated per row. Does not
establish: any continuum/analytic descent, external package correctness, or
that the mechanism count below is minimal under a different individuation.

## Verdict

There is one tautological schema and four genuinely distinct obstruction types.
Schema: a demand `A` descends along a forgetting map `F` iff `A` factors
through `F` [owner: ANA-051 `fiberConstant_iff_factors`]. That schema unifies
everything and explains nothing: all content is in (i) what structure `F`
must preserve, (ii) what a witness of failure looks like, (iii) coefficients/
positivity, (iv) effectivity. Counting distinct *obstruction mechanisms* by
witness type gives **4**, plus one coefficient/metric axis that modifies
mechanism 2 without being a new obstruction:

1. **Pair/fiber** — two points, same report, different demand. Witness: a pair.
2. **Cocycle/cohomology** — local data pairwise compatible, global gluing fails.
   Witness: a cycle / H¹ class; no pair witnesses it.
3. **Cone/positivity** — signed/linear solution exists, positive solution does
   not. Witness: a separating inequality (Farkas/CHSH certificate).
4. **Algorithmic section** — quotient factorization holds, but no terminating
   confluent normalizer / canonical representative. Witness: diverging or
   non-terminating rewrite paths.
Axis: **coefficients/metric** — Q vs Z vs F2 changes exactness, torsion, and
whether a Hodge direct sum exists, at fixed cocycle combinatorics.

Projected dynamics, Majorana parity, Haag/additivity, and IR-quotient are not
new mechanisms: they are 1/2/4 with enriched demand or preserved structure
(dynamics = 1 with demand = full future profile, plus a greatest-fixed-point
existence question [owner: ANA-666 `Stable/Mergeable`]; parity = 1 with
demand = odd observable against the even/graded restriction; additivity =
generation-vs-restriction choice of `F`, see model 8). Anyone claiming a
single "descent theorem" covering all rows below is either stating the
tautology or smuggling in one row's preserved structure.

## Limitations table

| topic | objects | forgetting map F | preserved structure | failure witness | vanishing criterion | reconstruction | limitations / separation |
|---|---|---|---|---|---|---|---|
| Projected dynamics | states X, step/label/cost [owner FutureKernel] | quotient q:X→Z | label, step congruence, cost | pair merged by q, futures separate [exact 1][kernel] | q stable ⇔ future profile fiber-constant | decoder on image; greatest stable quotient | Present-label factorization ⇏ stability. Leakage (I−P)HP≠0 is a different demand than quotient stability. |
| Algebraic descent | algebras/modules over a cover, descent datum | restriction to cover + overlaps | algebra/module structure, cocycle identity | nontrivial torsor/automorphism cocycle | cocycle is a coboundary; descent effective | glued object, unique up to iso | Pairwise overlap agreement is not enough (mech. 2, not 1); effectiveness is extra beyond cocycle vanishing in general. |
| Fermion sign | signed edges / transition signs ±1 | vertex gauge φ | cycle products | odd cycle [exact 2][kernel] | every cycle even ⇔ s=d⁰φ ∈ H¹(G;F2)=0 | potentials φ (spanning-tree cert.) | Sign removable ⇏ leakage zero, and conversely [exact 3]. Pure mech. 2 on a graph. |
| Majorana parity | graded algebra, parity P, odd γ [sampled FermionicLean `trace_mul_list_prod_eq_zero_of_odd`] | restriction to even subalgebra / parity-even reports | Z2 grading, trace | odd monomial: PγP=−γ, tr γ=0 [exact 4][kernel] | demand even / parity-invariant | even part only; odd part unrecoverable from even reports | Independent of sign cocycle: all 4 combos occur [exact 4]. Mech. 1 with graded demand, not mech. 2. |
| Local–global (sheaf/Haag) | regions, local algebras [sampled LocalAlgebras `IsHaagDual/IsAdditive`] | restriction to subregions / commutant of complement | inclusion, commutation, generation | local sections no global (torsor); A(R)⊊A(R′)′; generated ⊊ assigned [exact 8,9] | sheaf equalizer / Haag duality / additivity | glue sections; or generate from parts | Generation-descent can fail while restriction-descent succeeds on identical data [exact 8]: the mechanism is determined by F, not by the nouns. |
| Bell/contextuality | contexts, marginals, assignments | marginalization to contexts | positivity of measure | CHSH=4>2; signed global measure exists, min −1/16 [exact 5][kernel arith.] | global positive measure exists (LP feasible) | joint distribution | Linear/cohomological descent succeeds (signed solution), positivity fails: mech. 3, irreducible to 1/2. |
| IR normalization | terms, rewrite rules, quotient by equations | quotient map / normalizer | equations; termination, confluence | a→b, a→c (non-confluent); a→a (non-terminating) [exact 7][kernel] | terminating + confluent (Newman, finite case checkable) | normal form as canonical section | Quotient factorization (mech. 1) always holds set-theoretically for finite quotients; canonical/algorithmic section is mech. 4. Cf. ANA-666 RREF countermodels. |

Pairwise separations actually constructed [exact]: fiber✓/dynamics✗ (1);
sign-removable/leakage≠0 and sign-odd/leakage=0 (3); parity×sign 2×2 (4);
signed-global✓/positive-global✗ (5); Q-exact/Z-torsion/F2-overlap (6);
quotient✓/normal-form✗ both ways (7); restriction✓/generation✗ (8);
local✓/global✗ with pairwise compatibility (9). Not constructed: a separation
of algebraic descent from mech. 2 in full generality (effectiveness) — fenced
as theory, not finite witness.

## Hodge / DDA

Finite cochain segment C⁰ —d⁰→ C¹ —d¹→ C², δ = transpose w.r.t. a chosen
inner product (a Term: metric choice is data, not canonical).

- **Over Q**: C¹ = im d⁰ ⊕ im δ¹ ⊕ H, H = ker d¹ ∩ ker δ⁰ ≅ H¹, orthogonal
  direct sum. Triangle+face: exact=cut space (dim 2, coordinate sum 0),
  coexact=span(1,1,1), harmonic=0 [exact 6c].
- **Over Z**: decomposition as stated in the DDA paper
  (Δ=ΔE+ΔC+ΔH in C¹(K;Z)) is **false in general**. Counterexample
  d⁰=[2]: class of 1∈C¹=Z is 2-torsion, exact over Q (preimage 1/2), not
  exact over Z, and harmonic ker δ=0 over both — torsion is invisible to
  harmonic representatives [exact 6a][kernel]. Exact⊥coexact still forces
  im d⁰∩im δ¹=0 over Z, but the sum need not be all of C¹ and no integral
  harmonic complement need exist. DDA must either work over Q (paying
  denominators in the loss ledger), or carry the torsion class separately.
- **Over F2**: no Hodge direct sum at all. d⁰=[1;1], d¹=[1,1] (d¹d⁰=2=0 mod 2,
  ≠0 over Z, so not even an integral complex): exact=coexact=harmonic=
  {(0,0),(1,1)} [exact 6b][kernel]. This is the coefficient regime of the
  actual DDA code (`cochain.py` F2 segment, φ/γ diagnostics, no Hodge
  decomposition implemented) — paper claim and code are in different
  coefficient worlds, and neither currently owns a Hodge theorem.
- **Sign-removal = exactness**: edge signs s∈C¹(G;F2) are gauge-removable iff
  s=d⁰φ, iff s evaluates to 0 on every cycle, iff its H¹ class vanishes.
  Algorithm: BFS/DFS potentials on a spanning forest, O(V+E); certificate:
  potentials φ (check s=d⁰φ edgewise, O(E)) or an odd fundamental cycle as
  obstruction witness [exact 2][kernel triangle]. Hodge connection: over Q,
  C¹(G)=cut space (exact) ⊕ cycle space (harmonic, no faces); the sign class
  is the harmonic/cycle component, and cycle evaluation is the pairing with it.
  With faces, coexact im δ¹ is the part removable by face-local corrections —
  DDA's ΔC — which is *not* gauge freedom and must not be conflated with ΔE.

## Files

- `INVENTORY.md` — 13 external packages + internal owners, licences, fences.
- `models.py` — exact finite separation models 1–9 (asserts, JSON out).
- `DescentSeparation.lean` — core-only kernel fixtures; compiles on Lean
  4.33.0 (`~/.elan/toolchains/leanprover--lean4---v4.33.0/bin/lean`), no
  sorry/axiom/admit. Deliberately does not duplicate ANA-051/ANA-666 owners.
- `../raw/` — fetched GitHub JSON (sequential, throttled; no 429 encountered).
