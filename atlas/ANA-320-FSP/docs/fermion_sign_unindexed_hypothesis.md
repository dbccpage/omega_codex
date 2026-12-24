# The fermion sign is indexed: presentation, gauge class, and cycle holonomy

AuthorityEffect: None. Manuscript snippet, not merged into `paper.md`.
Companions: `lean4/SignedGraphGauge.lean` (core-only Lean 4.33.0),
`code/sign_exact/fermion_sign_checks.py` (exact `int`/`Fraction`/
Gaussian-rational checks, no floats).

## 1. The hypothesis and the verdict

**Unindexed-sign hypothesis (as tested).** *The sign in a fermionic
computation is a property of the system itself, not of the presentation
(basis, mode ordering, gauge, slicing, coarse-graining) used to compute
it.*

**Verdict: refuted as stated, with a precise residue.** Individual term
signs, hop signs, and the average sign all move under changes of
presentation (§3, §6, §7). What does not move, once the transformation
class is fixed, is a cohomology class: for diagonal sign gauges the
cycle holonomies of the sign cochain (§4), and for the algebra itself
the exchange antisymmetry and parity grading (§2). The sign problem is
therefore not "the system has negative terms" but "no presentation in
the allowed, efficiently describable class makes the terms positive
while keeping the observables computable." Existence of *some* positive
presentation is never the issue: the eigenbasis of a Hermitian
Hamiltonian diagonalizes `exp(-βH)` to positive entries (§7). The
content is in the words *allowed* and *efficiently describable*, which
is why complexity claims need a stated model family and encoding
(ledger `FSP-EFFICIENT-SAMPLING-OBLIGATIONS`, still Open) and are not
imported here from any external library (§8).

This agrees with, and sharpens, the paper's own statement that "the
sign belongs to that presentation, not to the partition function"
(`paper.md` Part I) and ledger rows `ORIGIN-001`,
`FSP-SWITCHING-NORMAL-FORM` (Open), `NF-002`. The new content is the
general mechanized criterion (§4), the separation of the two gauge
targets, and the exact finite witnesses discriminating the seven
candidate homes for the sign (§3).

## 2. Where fermionic signs come from: CAR, exterior algebra, parity

Modes are an exterior algebra: creation is wedge, annihilation is
interior product, `{c_i, c_j†} = δ_ij`, `{c_i, c_j} = 0`. Choosing the
exterior over the symmetric algebra is the fermionic postulate
(Supplied, as in Part I); spin-statistics is outside the finite
setting. In the occupation basis indexed by subsets `S` of modes with a
fixed mode ordering, `c_j†|S⟩ = (-1)^{#{i∈S : i before j}} |S∪{j}⟩`.
The exponent is an ordering artifact; the anticommutation is not.

Checked exactly for `n = 2, 3, 4` modes (all CAR relations, as integer
matrices): parity `P = (-1)^N` satisfies `P² = 1`, `P c_j P = -c_j`,
`{P, c_j} = 0`, `tr c_j = 0`. Parity is a grading of the algebra, not a
gauge choice: diagonal sign gauges commute with `P`, and no reordering
changes the eigenvalue `(-1)^{|S|}` of a configuration. Odd operators
have vanishing trace against any parity-even state — a superselection
fact, not a sampling obstruction.

Graded tensor product is where the sign is *paid for* in a tensor
presentation: `(A⊗B)(C⊗D) = (-1)^{|B||C|} AC⊗BD`. Two Majoranas split
as `γ₀ = X⊗I`, `γ₁ = Z⊗X` anticommute and square to `1`; the ungraded
pair `X⊗I`, `I⊗X` commutes. The `Z` string (Jordan–Wigner) is exactly
the grading price. Jordan–Wigner `a_j = (∏_{k<j} Z_k) σ⁻_j` was checked
to satisfy CAR for `n = 3, 4`, with hop sign
`(-1)^{# occupied strictly between}` witnessed at `n = 4`
(`1100 → 0101` carries `-1`; `1000 → 0001` carries `+1`).

External corroboration, statement level where fetched:
FermionicLean (Apache-2.0, NOTICE: Erickson Tjoa) defines
`FockIndex n = Fin n → Fin 2`, Jordan–Wigner string `S_j`, Majoranas
`c_{x_j} = S_j X_j`, `c_{y_j} = i S_j X_j Z_j` (Bravyi–Kitaev
convention, per `Fock/Defs.lean`), proves the CAR in `Fock/Majorana.lean`
(head fetched), and proves `P c_a P = -c_a` in `Fock/Parity.lean`
(fetched). It is Mathlib-dependent (`Mathlib.Data.Matrix.PEquiv` etc. in
`Fock/Defs.lean`), so it is bridge-external evidence for the paper, not
importable into a core-only module; nothing was copied from it.
BosonicLean (Apache-2.0 header fetched; NOTICE not fetched, author not
named here) is the symmetric-algebra contrast: ladder operators with
`[a_i, a_j†] = δ_ij` on formal Fock space (`Fock/Ladder.lean` head
fetched). Occupation there is unbounded, so any finite truncation
breaks CCR at the boundary — checked exactly for the truncated shift
(`SᵀS = I - |N⟩⟨N|`). The fermionic occupation space is already finite;
there is no truncation defect. That finiteness is Pauli exclusion, and
it is intrinsic, not presentational.

## 3. Seven candidate homes for the sign, discriminated

| Candidate | Verdict | Witness |
|---|---|---|
| Basis/ordering convention | **Moves signs** | Reordering 3 modes `(0,1,2)→(2,0,1)` flips 4 hop matrix elements of the ring hopping + interaction Hamiltonian; the change is a diagonal sign gauge on configurations, and every configuration-cycle holonomy is unchanged. |
| Diagonal gauge | **Moves signs, within a class** | `H_xy ↦ g_x g_y H_xy`; removable iff cycle holonomies `+1` (§4). |
| Parity invariant | **Intrinsic** | `P c P = -c`, `(-1)^{|S|}` unchanged by ordering/gauge. Not a term-sign obstruction. |
| Cycle obstruction | **Intrinsic relative to diagonal gauges** | Closed-walk holonomy is gauge-invariant (Lean, no axioms); triangle all-`+` is not stoquastic-gaugeable. |
| Antisymmetry | **Intrinsic** | `c₀†c₁†|0⟩ = -c₁†c₀†|0⟩`; renaming basis vectors flips both sides. This is the exterior algebra, not a convention. |
| Amplitude cancellation | **Independent of cycles** | Weights `[2,-1,-1]` sum to `0` with `Z_abs = 4`; no graph, no cycle. Conversely an obstructed triangle at `β=1/16` has average sign `2095/2097`. |
| Monte Carlo obstruction | **Independent of both** | Average sign near `1` can coexist with cycle obstruction (above); positive weights can still sample badly (multimodality is not a sign). Variance is governed by `⟨s⟩` in the *chosen* presentation (§6). |

So "the sign" is not one thing. Antisymmetry and parity belong to the
algebra; cycle holonomy belongs to the pair (Hamiltonian, diagonal
gauge class); term signs and average sign belong to the presentation;
cancellation belongs to the weight list; sampling difficulty belongs to
the estimator. Conflating any two is refutable by a finite witness
above.

## 4. The signed-graph criterion

Let `H` be real symmetric, support graph `G` (edges where `H_xy ≠ 0`,
`x≠y`), sign cochain `σ_xy ∈ {±1}` the sign of `H_xy`, written
additively `σ ∈ Z₂` (`false=+1`, `true=-1`). A diagonal sign gauge
`g : V → Z₂` (conjugation by `diag((-1)^{g_x})`) acts as
`σ'_xy = σ_xy + g_x + g_y`. The holonomy of a closed walk is the sum of
`σ` around it, i.e. the product of edge signs.

**Theorem (balance / switching).** *A gauge making every edge sign `+1`
exists iff every closed-walk holonomy is `+1`. A gauge making every
edge sign `-1` (stoquastic form, off-diagonal `≤ 0`) exists iff every
closed-walk holonomy equals `(-1)^{length}`.*

Proof. Necessity: holonomy is gauge-invariant, since interior vertex
signs appear twice and cancel; the target cochains have the stated
holonomies. Sufficiency: root each connected component, set `g(v)` to
the holonomy of any root-to-`v` path (for the stoquastic target, add
the path-length parity). Two paths differ by a closed walk, so the
cycle condition makes `g` well-defined; for an edge `uv`, the closed
walk root→u→v→root then gives `σ_uv = g_u + g_v` (resp. with the
length correction). Gauge freedom is exactly one flip per connected
component. ∎

This is Harary's balance theorem (Supplied attribution, as in Part I);
the proof above is self-contained. Mechanization status, honestly
split:

- **Lean, general, complete-graph form** (`SignedGraphGauge.lean`,
  core-only, compiles on Lean 4.33.0, no `sorryAx`):
  `closed_holonomy_gauge_invariant` and `holFrom_gauge` (no axioms at
  all), `gaugeable_iff_triangle` and
  `stoquastic_gaugeable_iff_triangle` (root construction `g v = σ r v`;
  symmetry and loop conditions are forced by the triangle condition,
  not assumed; `propext` only), `loop_sign_invariant`,
  `triangle_targets_differ`. Triangles suffice in the complete graph
  because every closed walk decomposes; the sparse form is the prose
  proof above plus exhaustive finite checks (next bullet), **not** a
  Lean theorem about sparse graphs. That gap is stated, not hidden.
- **Exact finite checks**: for 8 graphs (path, triangle, square,
  square+diagonal, `K₄`, star-with-cycle, two triangles sharing a
  vertex, disconnected), *every* signing and both targets:
  gaugeable ⟺ all simple-cycle holonomies correct. This extends the
  existing triangle/`4`-cycle instances in `FiniteSignCore.lean` and
  the triangle normal form in `NormalFormLaws.lean` (NF-002) without
  duplicating them; those files remain the owners of their instances.

**The two targets differ, and the difference is bipartiteness.** The
constant cochain `1` is a coboundary iff `G` is bipartite. Triangle
all-`+`: all-`+1` gauge exists, stoquastic gauge does not. Triangle
`++-`: stoquastic gauge exists, all-`+1` does not. Square all-`+`:
both exist. Any statement of the form "gauge removes the sign iff
cycles are even" is meaningless until the target and the parity being
counted are named: removing *negative* entries needs an even number of
negative edges per cycle (product `+1`); reaching stoquastic form
needs an even number of *positive* edges per cycle (product
`(-1)^{length}`), which is the form stated in Part I. Both are correct;
they are different theorems.

**Diagonal entries are not gauged.** `σ_xx` is invariant
(`loop_sign_invariant`): a negative diagonal entry is a term in the
partition sum that no diagonal gauge touches, and it is also not part
of the stoquastic condition. Zero entries are absent edges, not `+1`
edges; adding them as constraints would manufacture obstructions.

**Complex phases.** For Hermitian `H` with off-diagonal phases
`θ_xy = -θ_yx`, a diagonal unitary gauge acts as
`θ'_xy = θ_xy + φ_y - φ_x`, and removability is equivalent to every
cycle phase sum vanishing mod `2π`. The additive form is mechanized
over `Int` (`phase_gaugeable_iff_triangle`,
`closed_phase_holonomy_gauge_invariant`; standard axioms
`propext`/`Quot.sound` from `omega`, no `sorryAx`); the same proof
works in any abelian group, `U(1)` included — that last step is prose,
since `U(1)` is not in Lean core. Witness: triangle phases `(i,i,i)`
have holonomy `-i ≠ 1`, not removable; phases from vertex phases
`(1,i,-1)` have holonomy `1`. Amplitude cancellation with phases is
separate again: `w=(3+4i)/5`, `w + conj(w) = 6/5`, `Z_abs = 2`,
`|Z|/Z_abs = 3/5`, all exact.

## 5. Applicability limits: Hamiltonians and path integrals

- The criterion is about a **fixed basis and the diagonal gauge class**.
  It says nothing about other bases (§7), other slicings, or
  auxiliary-field presentations, where weights are determinants whose
  sign is not a graph cycle holonomy in general. Meron/involution
  cancellation (Part VI) and protected determinant sectors (Part VII)
  are different mechanisms; neither is implied by, nor implies, balance
  of the configuration graph.
- For a Trotter/path expansion of `tr exp(-βH)` in a fixed basis, a
  closed path's sign is the holonomy of its configuration walk only
  when the off-diagonal entries are written as `-a_xy(-1)^{ε_xy}` with
  `a_xy ≥ 0` (Part I convention) and diagonal terms are separated.
  Trotter error is a separate step; the criterion does not bound it.
- The relevant graph is the **configuration** graph, not the site
  graph: exchange can make a configuration cycle odd on a tree
  (Part I star example; ledger `CLAIM-HUBBARD-003`). Site bipartiteness
  is neither necessary nor sufficient once many-fermion configurations
  are the vertices.
- Balance is decidable by spanning-forest propagation in time linear
  in the configuration graph — but the configuration graph is
  exponential in system size, so this is not an efficiency claim about
  the physical problem. No complexity claim is made here (§8).

## 6. Average sign, coarse-graining, variance — exact forms

In a declared presentation with real weights `w_i`:
`Z = Σ w_i`, `Z_abs = Σ |w_i|`, `⟨s⟩ = Z/Z_abs` (undefined if
`Z_abs = 0`). Exact facts, all checked: `|⟨s⟩| ≤ 1` with equality iff
all nonzero weights share a sign (exhaustive on small weight lists);
`Z_abs/Z` is the exact ratio whose logarithm would be `βΔF` — the log
is a definition (Supplied), the ratio is the checkable object, and
`Z_abs` is an operational ensemble, not in general a physical bosonic
system (Part I). For independent samples from `|w|/Z_abs`, the sign
mean has variance `(1-⟨s⟩²)/M`; relative error `ε` at the level of
one standard deviation needs `M ≥ (1-⟨s⟩²)/(ε²⟨s⟩²)`. Adversarial
note: this is a variance criterion, not a confidence guarantee; a
Chebyshev guarantee costs an extra `1/δ` factor, and a CLT statement
costs a limit. Witness: `⟨s⟩=1/4`, `ε=1/10` gives `M ≥ 1500` exactly.
Under `k` independent copies `⟨s⟩ ↦ ⟨s⟩^k` exactly (`1/4, 1/16, 1/64,
…`, `M` bound `1500, 25500, 409500, …`): degradation is exponential in
`k` *for product systems in a fixed presentation*. Exponential decay
of `⟨s⟩` in `βN` for interacting families remains a hypothesis, not a
theorem (Part I), and nothing here promotes it.

**Coarse-graining hides sign; it does not remove it.** A fiber
pushforward `q_*w` preserves `Z` exactly and can only decrease
`Z_abs` (triangle inequality per fiber), so `|⟨s⟩|` can only grow.
Witness: weights `{(0,0):3,(0,1):-2,(1,0):1,(1,1):-1}`, forgetting the
second mode: `Z=1` preserved, `Z_abs` drops `7 → 1`, apparent average
sign `1/7 → 1`. Reconstruction is impossible: a second weight
assignment with the same pushforward has `Z_abs = 1` at the fine level.
So an improved average sign after coarse-graining is evidence about
the coarse presentation only; the cancelled mass is exactly the
information destroyed. Projection is different from pushforward:
restricting to the parity-even sector deletes terms and changes `Z`
(witness: `Z=1 → 2`), so sector projection must be justified as a
physical restriction (superselection, fixed particle number), not as
sign removal. Observable numerators are separate throughout: a pair
can cancel in `Z` while its observable numerator is `2`
(`pairing_need_not_preserve_observable`, already in `FiniteSignCore`).

## 7. Fixed transformation class vs arbitrary basis

Triangle `H` with all off-diagonal `+1`, `T = I - βH`, `β = 1/4`:
no diagonal sign gauge makes `H` stoquastic (§4), occupation-basis
`tr T³ = 129/32`, `tr |T|³ = 135/32`, average sign `43/45`. In the
eigenbasis `T = diag(1-2β, 1+β, 1+β)`, the same trace is a sum of
positive terms, average sign `1`. Both computations are exact and
both are correct; they answer different questions. Signed permutations
(mode reordering) sit between the two: they permute configurations and
flip signs, preserve cycle holonomies, and preserve locality of the
mode structure. Arbitrary unitary changes preserve the spectrum and
destroy locality/sparsity of observables. Therefore:

- "Sign is removable" is incomplete without the class: diagonal sign
  ⊂ diagonal unitary ⊂ signed permutation ⊂ unitary. Obstruction at
  one level (cycle holonomy) is not obstruction at the next.
- "Sign is always removable (eigenbasis)" is true and empty as an
  algorithm: computing the eigenbasis is the original problem. The
  sign problem lives in the gap between the class where positivity is
  achievable and the class where the presentation is efficiently
  describable and observables are computable. That gap is a complexity
  statement and needs its own sourcing (§8).

## 8. Complexity: what is and is not sourced

No complexity theorem is claimed in this snippet. Specifically:
Troyer–Wiese hardness is `IMPORTED_ASSUMPTION` in the ledger
(`FSP-DERIV-026`) and stays so; the master dichotomy is `REFUTED`
(`FSP-DERIV-056`, erratum in ledger). Complexitylib
(`fm/lean/External/complexitylib-v1-dev`, Apache-2.0, Samuel
Schlesinger) was checked at its root module only: its headline results
(Cook–Levin, universal simulation, time hierarchy, containments,
circuit lower bounds, Barrington) contain no fermion-sign, stoquastic,
or average-sign theorem on that surface, so nothing is imported from
it; deeper modules were not fetched and are fenced. The continuum
Coulomb QMA-hardness in the README is an external Supplied ceiling for
a different problem and is not used here. Any future hardness or
efficiency claim must name the model family, input encoding, and
presentation class, per `FSP-EFFICIENT-SAMPLING-OBLIGATIONS`.

## 9. Adversarial pass

Claims tested and **refuted** by finite witnesses above: sign is
intrinsic/unindexed; cycle obstruction equals Monte Carlo difficulty;
all-`+1` and stoquastic gaugeability coincide; cancellation requires a
cycle; coarse-graining preserves sign information; ordering signs are
physical; parity/exchange signs are gauge conventions; exponential
average-sign decay is a theorem; `Z_abs` is a physical bosonic
partition function. Claims that **survive**, with scope: holonomy
invariance and the balance criterion for diagonal gauges (Lean +
prose + exhaustive small graphs); antisymmetry/parity as algebra
invariants; `Z` preservation and `Z_abs` monotonicity under
pushforward; exact variance/degradation formulas for the stated
estimator. Known fences: sparse-graph criterion not mechanized in
Lean; `U(1)` form prose-only beyond `Int`; FermionicLean/BosonicLean
statement-level reading limited to fetched heads (`Defs`, `Majorana`
head, `Parity`, `Occupation` head, `Ladder` head) plus prior local
inventories — module-name relevance beyond that is unverified;
complexitylib beyond root module unfetched; destination paper read at
Parts I/III and ledger, not all 4038 lines.

## 10. Attribution

FermionicLean: Erickson Tjoa (NOTICE fetched verbatim), Apache-2.0;
conventions after Bravyi–Kitaev as stated in its `Fock/Defs.lean`.
BosonicLean: Apache-2.0 header fetched, NOTICE not fetched — author
not named. Complexitylib: Samuel Schlesinger, Apache-2.0 (root module
header). Balance theorem: Harary 1953 (Supplied, via Part I). Existing
destination owners preserved: `FiniteSignCore.lean`,
`NormalFormLaws.lean`, `ContainerlessSignPushforward.lean`; this
snippet adds a general module beside them and copies nothing from the
external libraries.
