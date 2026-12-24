# Slice E — Unification/separation of descent mechanisms + Hodge/DDA

AuthorityEffect: None. Evidence classes: [kernel] Lean 4.33 core-only fixtures
(`DescentSeparation.lean`, compiles, no sorry/axiom/admit); [exact] Python
Int/Fraction/Bool checks (`models.py`: property/fixture/control counts
reported separately, external=0); [owner] canonical internal theorems
cited, not reproved; [sampled] external decls in INVENTORY.md.
holds_on: finite carriers, exact coefficients as stated per row. Does not
establish: any continuum/analytic descent, external package correctness,
or any classification of descent mechanisms (see Verdict).

## Verdict — observed witnesses, not a classification

The models below are **observed finite witnesses**: each refutes one named
implication on one named carrier (stated per model). They do not prove a
classification of descent mechanisms: exhaustiveness, minimality, and
mutual distinctness of the labels below are **not** established, the count
depends on the individuation chosen, and one concrete failure can carry
several labels at once. Where no separation model was constructed, no
non-implication is claimed.

There is one tautological schema: a demand `A` descends along a forgetting
map `F` iff `A` factors through `F` [owner: ANA-051
`fiberConstant_iff_factors`]. That schema unifies everything and explains
nothing: all content is in (i) what structure `F` must preserve, (ii) what
a witness of failure looks like, (iii) coefficients/positivity, (iv)
effectivity. Grouping the observed witnesses by witness type gives four
labels, plus one coefficient/metric axis that modifies label 2:

1. **Pair/fiber** — two points, same report, different demand. Witness: a pair.
2. **Cocycle/cohomology** — local data pairwise compatible, global gluing fails.
   Witness: a cycle / H¹ class; no pair witnesses it in the triangle model.
3. **Cone/positivity** — signed/linear solution exists, positive solution does
   not. Witness: a separating inequality (Farkas/CHSH certificate).
4. **Algorithmic section** — quotient factorization holds, but a given
   rewriting/normalizer does not produce a canonical representative.
   Witness: non-confluent or non-terminating rewrite behaviour. Four
   statements must not be conflated (models.py 7, Lean rewrite fixtures):
   (a) no normal form reachable *in this system* (`a→a`); (b) rewriting
   does not select among reachable normal forms (`a→b, a→c` — sections
   still exist, choose `b` or `c`); (c) a strategy/normalizer fails to
   terminate although a normal form is reachable (`a→a|b`, first-rule
   strategy loops, `b` reachable); (d) no section/representative exists —
   shown by **none** of (a)–(c). A normalizer failing is not a
   nonexistence proof; nonexistence needs a complete argument (e.g. the
   exhaustive BFS in model 2, or finite enumeration of all candidates).
Axis: **coefficients/metric** — Q vs Z vs F2 changes exactness, torsion, and
whether a Hodge direct sum exists, at fixed cocycle combinatorics.

Projected dynamics, Majorana parity, Haag/additivity, and IR-quotient are
grouped under 1/2/4 with enriched demand or preserved structure in this
individuation (dynamics = 1 with demand = full future profile, plus a
greatest-fixed-point existence question [owner: ANA-666
`Stable/Mergeable`]; parity = 1 with demand = odd observable against the
even/graded restriction; additivity = generation-vs-restriction choice of
`F`, model 8). That grouping is a presentation choice, not a theorem that
no finer/coarser individuation is correct. Anyone claiming a single
"descent theorem" covering all rows below is either stating the tautology
or smuggling in one row's preserved structure.

## Limitations table

| topic | objects | forgetting map F | preserved structure | failure witness | vanishing criterion | reconstruction | limitations / separation |
|---|---|---|---|---|---|---|---|
| Projected dynamics | states X, step/label/cost [owner FutureKernel] | quotient q:X→Z | label, step congruence, cost | pair merged by q, futures separate [exact 1][kernel] | q stable ⇔ future profile fiber-constant | decoder on image; greatest stable quotient | Present-label factorization ⇏ stability. Leakage (I−P)HP≠0 is a different demand than quotient stability. |
| Algebraic descent | algebras/modules over a cover, descent datum | restriction to cover + overlaps | algebra/module structure, cocycle identity | nontrivial torsor/automorphism cocycle | cocycle is a coboundary; descent effective | glued object, unique up to iso | Pairwise overlap agreement is not enough (mech. 2, not 1); effectiveness is extra beyond cocycle vanishing in general. |
| Fermion sign | signed edges / transition signs ±1 | vertex gauge φ | cycle products | odd cycle [exact 2][kernel] | every cycle even ⇔ s=d⁰φ ∈ H¹(G;F2)=0 | potentials φ (spanning-tree cert.) | Sign removable ⇏ leakage zero, and conversely [exact 3]. Pure mech. 2 on a graph. |
| Majorana parity | graded algebra, parity P, odd γ [sampled FermionicLean `trace_mul_list_prod_eq_zero_of_odd`] | restriction to even subalgebra / parity-even reports | Z2 grading, trace | odd monomial: PγP=−γ, tr γ=0 [exact 4][kernel] | demand even / parity-invariant | even part only; odd part unrecoverable from even reports | All 4 combinations of (sign removable?, trace zero?) occur under independent choices [exact 4]; that product-of-choices does not prove mechanism independence in a coupled system. Label 1 with graded demand in this individuation. |
| Local–global (sheaf/Haag) | regions, local algebras [sampled LocalAlgebras `IsHaagDual/IsAdditive`] | restriction to subregions / commutant of complement | inclusion, commutation, generation | local sections no global (torsor); A(R)⊊A(R′)′; generated ⊊ assigned [exact 8,9] | sheaf equalizer / Haag duality / additivity | glue sections; or generate from parts | Generation-descent can fail while restriction-descent succeeds on identical data [exact 8]: the mechanism is determined by F, not by the nouns. |
| Bell/contextuality | contexts, marginals, assignments | marginalization to contexts | positivity of measure | CHSH=4>2; signed global measure exists, min −1/16 [exact 5][kernel arith.] | global positive measure exists (LP feasible) | joint distribution | Linear/cohomological descent succeeds (signed solution), positivity fails: mech. 3, irreducible to 1/2. |
| IR normalization | terms, rewrite rules, quotient by equations | quotient map / normalizer | equations; termination, confluence | a→b, a→c (non-confluent); a→a (non-terminating); a→a\|b (strategy loops, normal form exists) [exact 7][kernel] | terminating + confluent for *this* system to select a normal form | normal form as canonical section when it exists and is selected | Normalizer failure ≠ nonexistence: non-confluence shows non-selection (sections exist), non-termination shows no reachable normal form (representative exists), strategy failure shows neither. Quotient factorization holds set-theoretically for finite quotients. Cf. ANA-666 RREF countermodels. |

Separations actually constructed [exact], each refuting only the named
implication on its carrier: present-label factorization ⇏ stable quotient
(1); sign-removable ⇏ leakage-zero and leakage-zero ⇏ sign-removable (3);
signed-global ⇏ positive-global (5); Q-exactness ⇏ Z-exactness, and the
two distinct Z failures below (6); quotient factorization ⇏ rewriting
selects a normal form, ⇏ reachable normal form, and strategy termination
⇏ normal-form existence conversely (7); restriction-descent ⇏
generation-descent (8, dims computed by rank, not hardcoded). Model 9 is
model 2's triangle witness restated (locally realizable edges, no global
potentials, exhausted over 8 assignments), not an independent separation.
Model 4 shows predicate combinations under independent choices only.
Not constructed: a separation of algebraic descent from label 2 in full
generality (effectiveness), any exhaustiveness/minimality/classification
claim, and coupled-system independence of parity vs sign — all fenced.

## Hodge / DDA — Z, Q, F2 kept separate

Finite cochain segment C⁰ —d⁰→ C¹ —d¹→ C², δ = transpose w.r.t. a chosen
inner product (a Term: metric choice is data, not canonical). The three
coefficient regimes are different statements; no result below transfers
between them without a priced coefficient-change map.

- **Over Q** [exact 6c, dims by exact rank/ker]: C¹ = im d⁰ ⊕ im δ¹ ⊕ H,
  H = ker d¹ ∩ ker δ⁰ ≅ H¹, orthogonal direct sum. Triangle+face:
  exact = cut space (dim 2, coordinate sum 0), coexact = span(1,1,1)
  (dim 1), harmonic = 0; 2+1+0 = 3 = dim C¹, verified by rank.
- **Over Z, two distinct failures.** (i) *Torsion* [exact 6a][kernel]:
  segment d⁰=[2] (a general segment, not a graph incidence): class of
  1∈C¹=Z is 2-torsion, exact over Q (preimage 1/2), not exact over Z
  (mod-2 exhaustion), harmonic ker δ=0 over both — torsion is invisible
  to harmonic representatives. (ii) *Lattice index without torsion*
  [exact 6a2][kernel `z_triangle_not_representable`]: triangle+face over
  Z has H¹=0, yet exact⊕coexact has index 3 in C¹(Z) (every
  exact+coexact vector has coordinate sum divisible by 3; (1,0,0) is not
  representable over Z, and is over Q with k=1/3). So the DDA decomposition
  Δ=ΔE+ΔC+ΔH in C¹(K;Z) is false in general for two separate reasons;
  DDA must work over Q (paying denominators), or carry torsion and index
  separately. Exact∩coexact=0 over Z does not rescue covering.
- **Over F2, scope matters** [exact 6b][kernel]: the artificial segment
  d⁰=[1;1], d¹=[1,1] (a complex only mod 2: d¹d⁰=2 over Z) has
  exact=coexact=harmonic={(0,0),(1,1)}, triple overlap, no direct sum.
  But the simplicial triangle+face over F2 *does* decompose (exact dim 2,
  coexact span(1,1,1), harmonic 0, computed as sets). Correct statement:
  no Hodge direct sum for arbitrary F2 segments with transpose
  codifferential — not "F2 Hodge always fails".
- **Binary class ≠ rational harmonic component** [exact 6b2][kernel
  `binary_exact_rational_harmonic_nonzero`]: s=(1,1,0) is F2-exact
  (gauge-removable) on the triangle, but its integer lift has rational
  cycle/harmonic coefficient 2/3 ≠ 0 along span(1,1,1) (no face);
  conversely the integral harmonic vector (2,2,2) reduces mod 2 to the
  zero class. H¹(−;F2) classes must not be identified with rational
  harmonic representatives, and F2-removability must not be read as
  vanishing rational harmonic part (or conversely).
- **Sign-removal = F2-exactness** [exact 2][kernel triangle]: edge signs
  s∈C¹(G;F2) are gauge-removable iff s=d⁰φ, iff s evaluates to 0 on every
  cycle, iff its H¹(G;F2) class vanishes. Algorithm: BFS potentials on a
  spanning forest, O(V+E); certificate φ (check s=d⁰φ edgewise) or an odd
  fundamental cycle. BFS returning failure *is* a nonexistence proof here
  because the finite search is complete — unlike normalizer failure
  (label 4). With faces, coexact im δ¹ is the part removable by face-local
  corrections — DDA's ΔC — which is not gauge freedom and must not be
  conflated with ΔE, in any coefficient regime.

### Hodge ledger provenance

| claim | coefficient | provenance | evidence | boundary |
|---|---|---|---|---|
| Triangle+face direct sum, dims 2/1/0 | Q | this slice, recomputed | models.py 6c rank/ker | Q only; metric/δ choice is a Term |
| d⁰=[2] torsion invisible to harmonic | Z vs Q | this slice, recomputed | models.py 6a; Lean `torsion_*` | general segment, not graph incidence |
| Triangle+face index 3, H¹=0 | Z vs Q | this slice, recomputed | models.py 6a2; Lean `z_triangle_not_representable`, `q_triangle_representable` | covering failure, not torsion |
| Segment triple overlap | F2 | this slice, recomputed | models.py 6b; Lean `f2_*` (map-defined) | arbitrary segment; triangle+face F2 decomposes |
| Binary ≠ rational harmonic | F2 vs Q | this slice, recomputed | models.py 6b2; Lean `binary_exact_rational_harmonic_nonzero` | no coefficient-change identification |
| DDA paper ΔE/ΔC/ΔH over C¹(K;Z), `[INTERPRETIVE]` | Z (as stated) | INVENTORY.md, local stage read directly; not re-fetched here | supplied/sampled, not recomputed | refuted as stated by the two Z rows above |
| DDA code `BinaryCochainSegment` φ/γ diagnostics | F2 | INVENTORY.md, local stage read directly | supplied/sampled | no Hodge decomposition implemented; φ/γ are not ΔE/ΔC/ΔH components |
| External Hodge/cohomology packages | various | INVENTORY.md listings/sampled decls | [sampled] | compilation/census unverified; relationship ≠ verification |

## Files

- `INVENTORY.md` — 13 external packages + internal owners, licences, fences.
- `models.py` — exact finite separation models 1–9 (checks counted
  property/fixture/control separately, external=0, JSON out, fail-closed).
- `DescentSeparation.lean` — core-only kernel fixtures; compiles on Lean
  4.33.0 (`~/.elan/toolchains/leanprover--lean4---v4.33.0/bin/lean`), no
  sorry/axiom/admit. Deliberately does not duplicate ANA-051/ANA-666 owners.
- `../raw/` — fetched GitHub JSON (sequential, throttled; no 429 encountered).
