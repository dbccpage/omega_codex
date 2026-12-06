# J011 mini spine — proposed minimal explicit assumption chain

**AuthorityEffect:** None.
**This is not the estate paper.** It does not edit
`coda_research/002_projection_obstruction/000_projection_obstruction/projection_obstruction.md`.
That paper is the Banach / observer / quantum write-up (Theorems 3.1,
4.2, 5.1). The author has declined to rewrite it (J008 `SUPERSEDED`).
This page is a support unit, not a replacement paper.
`PAPER_OVERCLAIMS_CANDIDATE` is withdrawn as a charge against that
paper: it is a later-host paper and is accepted as such. See
`J011_vs_estate_paper.md`.

This page is the unit J011 asked for: the mandatory trunk for the
projection theorem, what it does not contain, and which files replay it.

`p`, `i`, `T`, graphs, cohomology, norms, observers, and quantum
hosts are supplied structures. They do not follow from a raw
distinction.

The derived projection is the class map `q` of `ZeroRel`, not a
supplied report `p`. J011 Lean now starts there. Leftover analysis
still uses a later imported `p`.

## Row kinds

Each row is one of: `derived`, `completion`, `declared import`,
`optional host`, `nonimplication`. These labels are working names.

| Row | Kind | What it is |
| --- | --- | --- |
| two unequal marks (B001) | derived (witness) | Bool has them; Unit does not |
| look / presentation map (B002) | declared import | a map is extra data |
| raw zero relation (B003) | declared import | a relation is extra data |
| ZeroRel from a PrimitiveDifference (Core) | derived | Zero of δ |
| equivalence laws (B005) | nonimplication | omit refl, or omit symm, or omit trans |
| least equivalence (B006) | completion | EqvClosure, only if the raw relation lacks a law |
| Setoid of ZeroRel (B008) | derived | after the three laws are present |
| canonical `q : X → Q` (E024, J011 `pdProj`) | derived | class map; surjective; recovers ZeroRel |
| unique section `i` | nonimplication | two collapse sections; constFalse has none (E004, E024) |
| supplied report `p` (E003) | declared import | leftover analysis; not `q` |
| split `(p, i)` (E004) | declared import | `P = i ∘ p` exists only after this import |
| ambient `T` (E007) | declared import | dynamics are extra data |
| fiber preservation (E011) | test | `p x = p y` implies `p(T x) = p(T y)` |
| unique `T̄` / `S` equals `T̄` (E012, E014) | derived | exactly when the test passes |
| leftover words (E021) | named + finite models | six predicates stay six predicates |
| graphs, cochains, Banach, Hilbert, observers, physics | optional host | later letter, not this unit |

`Core.PrimitiveDifference` is not `OmegaCore.PrimitiveDifference` (D003).
That is a leftover adapter, not closed here. D003 is an optional host.

## What you start with

A carrier `X` and two unequal marks (B001). A look is a declared map
(B002). A supplied relation says when two marks count as the same
(B003). That relation is not automatically reflexive, symmetric, or
transitive (B005). Closing it to an equivalence is a move you pay for
(B006). Collapsing the classes is another move (B008). A positive
“these two are apart” relation is a different polarity; it does not
give the classes (B013–B016).

None of that chose a graph, a complex, a norm, a continuum, or a
Hilbert space.

## The derived report, then a supplied one

From a `PrimitiveDifference`, form the Setoid of `ZeroRel` and the
class map `q` (B008, E024, J011 `pdProj`). `q` is surjective and
`q x = q y` recovers `ZeroRel`. This does not select a section.

Separately, supply a map `p : X → M` (E003) if you want leftover
analysis. Two points are the same for this report exactly when
`p x = p y`. That fiber relation is already an equivalence. It is
not `q` unless `p` happens to be `q`.

If you also supply a section `i : M → X` with `p(i m) = m` (E004),
then:

1. The quotient of `X` by “same report” is equivalent to `M`
   (E005). One direction is `p`. The other is `m ↦ [i m]`.
2. `P = i ∘ p` is idempotent and fixes the image of `i` (E006).
3. For an ambient map `T : X → X` (E007), there is a unique
   `T̄ : M → M` with `T̄ ∘ p = p ∘ T` **exactly when** `T` sends
   fibers to fibers: `p x = p y` implies `p(T x) = p(T y)`
   (E011, E012).
4. The selected map `S = p ∘ T ∘ i` always exists (E013). It equals
   that unique `T̄` exactly when the fiber law holds (E014).
   Existence of `S` is not descent.

Without a section, uniqueness of `T̄` holds only on the image of `p`.

## Six leftover words that stay six words (E021)

These are different predicates. The four finite models on
`X = Bool × Bool`, `M = Bool`, `p(a,b) = a`, `i(a) = (a, false)`
separate them.

| Word | What it asks | Model that has it without the others |
| --- | --- | --- |
| escape | `T(i m)` is not equal to `P(T(i m))` | E017: toggle the hidden bit; fibers still descend |
| descent failure | no `T̄` with `T̄ ∘ p = p ∘ T` | E018: section is fixed; off-section points leak |
| motion | `S` is not the identity | E019: flip the reported bit; no escape |
| compose leftover | `S_{uv} ≠ S_u ∘ S_v` | E020: hidden bit is next report; selected maps fail to compose |
| literal invariance | `T` stays on the image of `i` | fails in E017; holds in E018 |
| observational Zero | the escape residual is Zero for the declared test | can hold while literal escape fails, or the reverse |

A report cannot recover a validity test that splits a fiber
(authorization boundary in the paper’s own Lean). That is the same
factorization fact: if `valid x ≠ valid y` while `p x = p y`, no
function of the report equals `valid`.

## What this unit does not contain

- no cells, boundary, or cohomology (C, D)
- no covering-edge tally (F)
- no observer family, all-green, or weighted ranking (G)
- no Banach chart or semigroup (H)
- no Hilbert space, Born rule, or CPTP (I)

Those are later hosts. Import one when a leftover names it. Do not
say the raw mark selected it.

## Files

| Role | Path |
| --- | --- |
| this unit | `J011_mini_spine.md` (this file) |
| step notes | `B001`–`B016`, `E001`–`E021`, `E024`, `D014`, `J001`, `J011` in this folder |
| candidate Lean | `C:\Users\a343o\source\repos\CODA\lean4\genx\_work_review_queue\grok_pd_night_20260814\` — `J001_set_theoretic_spine.lean`, `J011_minimal_publication.lean`, and the `B*` / `E*` modules they import |
| paper Lean that already has the report-cannot-authorize fact | `coda_research/002_projection_obstruction/000_projection_obstruction/lean4/po000_authorization_boundary.lean` |
| estate paper (larger, not this unit) | `coda_research/002_projection_obstruction/000_projection_obstruction/projection_obstruction.md` |

Candidate Lean is not estate close. A003 admitted Lean is the
J011 import closure (27 modules), including B001, B005, B006,
B008, and E024.

## Engine contract

After this unit, the only licensed jobs are:

1. name a leftover from the six-word list, or
2. add a structure and write the import down.

Anything else is a later letter, not an output of the raw mark.
