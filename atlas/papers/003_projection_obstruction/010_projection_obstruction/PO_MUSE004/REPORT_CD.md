# MUSE-004 Campaigns C/D + secondary — REPORT_CD

AuthorityEffect: None. Zero hype. Catalog source: `overview.tex` @
`231fff3d84657fd4e36282e32c099d048bbe6b68` (fetched; entries below at
**catalog-claim level only** — PDFs not fetched/extracted, fenced).
Local: `Aleph.Obstruction` text in `~/workspace/lggr_aleph/muse002/texts/`
(`Factors`/`O`/`RelWitness` shapes copied with provenance in Lean header);
`Muse003Criterion.lean` criterion/nonattainment vocabulary consulted.
Artifacts: `CampaignCD.lean` (Init-only, Lean 4.35.0, exit 0),
`controls_cd.py` (exact `Fraction`, exit 0). No floats anywhere.

## Classification summary

| Entry | Claim (catalog, SUPPLIED) | Correspondence | Evidence here |
|---|---|---|---|
| 293 hyperinvariant counterexample | norm-quasinilpotent, no nonzero proper closed subspace invariant under all commuting ops; also II₁ projection version | **exact** at definition level (kernel-preservation = hyperinvariance); factorization form **conditional-bridge** (linearity Terms priced) | finite model + Lean equivalence-under-Terms, verified |
| 265 2D gapped area law / PEPS | entropy area law; poly bond dim, vector error ≤ L⁻¹ on L×L | **conditional-bridge** (capacity D_min/e_D, Schmidt tail); PEPS bound itself supplied | Schmidt finite control verified; Eckart–Young supplied |
| 289 strong Kadison–Kastler | close unital vN algebras unitarily conjugate near identity; one-sided near-inclusion and separable C* counterexamples | **shared-mechanism** (directed vs symmetric criterion) | finite directed model verified; transport Terms listed |
| 365 boundary patch recovery | metric+unitary connection determined up to diffeo/gauge fixed on patch; measurable conductivity nonuniqueness | **conditional-bridge** (RelWitness modulo gauge) | finite gauge model + Lean decoder-block, verified |
| 278 Kohn–Sham failure | ground density, no noninteracting ensemble representation in stated potential class | **shared-mechanism, distinct** (restricted-class representability ≠ factorization) | finite both-directions counterexample, verified |
| 119 Courtade–Kumar/Hellinger | coordinate retains most MI after noise; Hellinger contraction | **analogy** (report contraction vs refinement; no decoder/obstruction identity) | catalog only |
| 089 L₁ embeddings | planar/bounded-treewidth metrics embed in L₁, bounded distortion; flow–cut gaps bounded | **analogy** (distortion = priced report deformation; no Factors equivalence) | catalog only |
| 281 QAOA/SK | QAOA optimal, size→∞ before depth; MaxCut corollary | **shared-mechanism** (order-of-limits / criterion nonattainment shape, cf. Muse003) | catalog only |
| 094 Lp dimension reduction | n points in Lp embed in ℓp^{n^{o(1)}} at distortion D>1; exact needs Θ(n²) | **shared-mechanism** (approximate capacity vs exact capacity, cf. Campaign D) | catalog only |
| 325 Crouzeix | ‖P[A]‖ ≤ 2 sup_{W(A)}‖P‖, sharp, matrix-valued | **analogy** (control of operator by scalar report W(A); constant 2 is a priced Term, no factorization) | catalog only |

## Campaign C — hyperinvariance (293)

Finite model (verified, exact rationals): T = diag(1,1,2) on Q³,
M = span(e₁), quotient report p_M(x) = (x₂,x₃), M = ker p_M.
M is T-invariant (T e₁ = e₁) but not hyperinvariant: swap A of e₁,e₂
commutes with T exactly, yet p_M(e₁) = p_M(0) while p_M(Ae₁) = (1,0) ≠
p_M(A0) — obstruction pair (e₁, 0) for report p_M, demand p_M∘A.
Exhaustive grid check ({−1,0,1}⁹, 19 683 matrices): commutant ∩ grid =
block-diag(2×2, scalar) exactly (243 elements); span(e₃) (report
p′(x)=(x₁,x₂)) is hyperinvariant on the grid. Evidence class: finite
exhaustive on grid + explicit witness (witness alone is a complete
finite counterexample to hyperinvariance of M; grid does not prove the
full commutant description over Q, though it matches the standard one —
labelled grid evidence, not a Q-proof).

Lean (`CampaignCD.lean`, kernel-checked): abstract X, Q, pM, zero,
comm ⊆ (X→X) supplied. `InvariantUnder`, `Hyperinvariant` as kernel
preservation. Proved: hyper ⇒ ordinary invariance (A:=T instance, given
comm T); (∀A∈C, Factors pM (pM∘A)) ⇒ hyper; ¬hyper ⇒ ∃A∈C, ∃x,
O pM (pM∘A) x zero ∧ ¬Factors (classical, axioms
propext/Classical.choice/Quot.sound); hyper ⇒ Factors **only under
priced Terms** (section s of pM, subtraction respected by pM and each
A∈C, kernel normalisation subQ q q = pM zero, cancellation, A zero ∈ M),
decoder d q = pM(A(s q)); hence `hyper_iff_factors_of_terms`.
Bare ⇒ is false: Python C3 finite nonlinear counterexample
(X={0,1,2,3}, p=[0,1,1,2], A=[0,1,3,3]: ker preserved, p₁=p₂ but
p(A1)≠p(A2)). So "hyperinvariant ⟺ Factors" is exact **in the linear
category with a chosen section** (over Q, sections exist for subspaces —
that existence is a Term not proved here); unqualified, it is a
conditional-bridge. Ordinary vs hyper: ordinary = one operator (T,
which lies in its own commutant); hyper = all of C(T); the model shows
the gap is already finite-dimensional and elementary — 293's content
(infinite-dimensional, quasinilpotent, *no* nontrivial hyperinvariant
subspace at all) is supplied and not touched by the finite model, where
trivial subspaces {0}, Q³ and span(e₃) are hyperinvariant.

## Campaign D — capacity (265)

Setup: nested classes M_D ⊆ M_{D+1} (D = bond/Schmidt capacity),
e_D = inf_{ψ∈M_D} ‖ψ − target‖ (or squared), D_min(ε) = min{D : e_D ≤ ε}.
Two attainments are different questions:
(i) **Least index for the infimum criterion**. If {D∈Nat : e_D ≤ ε}
is nonempty, it has a least element (Lean `dmin_attained`). If it is
empty, D_min is undefined unless an ∞ convention is supplied.
(ii) **Least index for a feasible approximant**. If e_D < ε, the infimum
property gives an element of M_D with error below ε. If e_D = ε,
an element has error at most ε exactly when e_D is attained. For
example, take M_D = {1/n : n≥1} for every D, target 0 and ε=0.
Then e_D=0 and D_min=0, while the feasible-index set is empty. The
same Lean least-Nat theorem applies to the feasible-index predicate
when that predicate has a witness. Closedness of the PEPS class and
compactness of minimizing sequences are analytic conditions to check.
Monotonicity e_{D+1} ≤ e_D from nesting: Lean `e_antitone_of_step`
takes the step inequality as hypothesis (deriving it from infima needs
order-completeness Terms for the error type — priced).

Schmidt control (verified exact): diagonal bipartite states
c = (3/5,4/5) and c = (2/7,3/7,6/7), Σc²=1 exactly; Gram diag(c²),
eigenvalues c² rational exact. Sorted s: (4/5,3/5), (6/7,3/7,2/7).
Truncation error² = tail Σ_{j>D} s_j² exactly: D=1: 9/25 and 13/49;
D=2: 0 and 4/49. Lower bound (no rank≤D approximant beats tail):
general statement is Eckart–Young — **SUPPLIED** (standard theorem, not
reproved); grid check rank≤1 B=uvᵀ, u,v∈(½Z)³∩[−1,1]³, all errors² ≥
13/49 (best grid 2/7) is finite-exhaustive grid evidence only.
**Normalized-state distinction**: unnormalized truncation error² = tail
(13/49); renormalized truncated state error² = 2 − 2√(1−tail) = 2/7
here (√(36/49)=6/7 exact; generally irrational — exact-rational control
only on constructed family). Catalog's "global vector error ≤ L⁻¹" is
read as unnormalized vector approximation (supplied reading; if a
normalized state is demanded, convert via the formula — a priced step).
PEPS relevance: bond dimension D across a cut bounds Schmidt rank
across that cut (≤ D^{#cut bonds} shape), so Schmidt tail lower-bounds
PEPS error across cuts and area-law entropy bounds motivate poly D;
this is a conditional-bridge — the implication entropy⇒poly-D PEPS with
L⁻¹ error is catalog-supplied. **No dynamical inference**: static
ground-state approximation implies nothing about dynamics,
Hamilton–Jacobi, or time evolution; none is claimed.

## Secondary

**289 directed criteria.** Finite model (verified): A={0}, B={0,10}⊂Q,
P(A,B)=sup_{a∈A}dist(a,B)=0, P(B,A)=10; Lean `directed_not_symmetric`
(subset shape). One-sided near-inclusion is a directed criterion
P_ε(A,B) ≠ P_ε(B,A); symmetric closeness needs both. Exact unitary
transport needs, beyond directed closeness (all supplied Terms from
catalog statement): two-sided operator-norm closeness of unit balls,
unitality, von Neumann (weakly closed, self-adjoint) vs merely C*
(catalog: separable C* counterexample), same ambient Hilbert space,
universal tolerance, and conjugating unitary **near identity** (not
mere existence). Classification: shared-mechanism with directed
report/demand asymmetry; not a Factors statement.

**365 gauge adequacy.** Finite model (verified): configs a,b with equal
boundary report, different representatives g₁≠g₂, same gauge class [g].
Decoder to representative: obstructed (O pair). Decoder to gauge class:
exists. Lean `relWitness_blocks_decoder`: RelWitness with rr = report
relation, rq = gauge relation blocks any gauge-respecting decoder.
Observer adequacy is therefore modulo-gauge factorization:
Factors p (class∘need), not Factors p need. Catalog uniqueness "up to
diffeomorphism and gauge fixed on patch" is exactly this quotient
demand; measurable-conductivity nonuniqueness is a genuine O pair in a
weaker regularity class (supplied). Conditional-bridge.

**278 representability ≠ factorization.** Finite both-directions
(verified): (i) target d₃ ∉ restricted class S={d₁,d₂}
(nonrepresentable) yet report→demand factors (constant decoder);
(ii) demands d₁,d₂ ∈ S (representable) yet factorization fails
(same report, different demand). Hence Kohn–Sham nonrepresentability
is failure of target ∈ image(restricted model class), a different
predicate from ¬Factors; neither implies the other without bridge
Terms identifying report, demand, and model class. Shared-mechanism,
distinct.

**119** (analogy): noise contraction of information resembles report
coarsening losing demand-relevant distinctions, but the theorem is an
extremal inequality over Boolean functions, not a decoder existence/
obstruction statement; no exact correspondence claimed.
**089** (analogy): bounded-distortion L₁ embedding is a report with
priced distortion and flow–cut duality as certificate shape; distortion
>1 means demand is recovered only approximately — approximate-Factors
analogy, not exact.
**281** (shared-mechanism): thermodynamic-limit-before-depth is an
order-of-limits / criterion-strength phenomenon of the Muse003 shape
(∀ε ∃depth vs ∃depth ∀ε, size first); no finite model built, catalog
only.
**094** (shared-mechanism): approximate dimension n^{o(1)} at distortion
D>1 vs exact Θ(n²) mirrors Campaign D's e_D>0 at small D vs D_min for
ε=0; capacity depends on tolerance — same mechanism, different objects.
**325** (analogy): numerical range W(A) as scalar report controlling
‖P[A]‖ with sharp constant 2; a priced-constant control inequality,
not factorization (W(A) does not determine A or P[A]).

## RGB notes
- **Green (verified here)**: C witness + grid commutant; Lean hyper/
  Factors directions and equivalence-under-Terms; D_min least-Nat;
  Schmidt tails/truncation/normalization arithmetic; directed, gauge,
  278 finite models. Lean exit 0, Python exit 0.
- **Red (fences / do not claim)**: catalog theorems 293/265/289/365/278/
  119/089/281/094/325 themselves (PDFs not read); full commutant over Q
  from grid; Eckart–Young lower bound in general; e_D attainment in
  PEPS classes; any dynamics from 265; bare hyper⇒Factors.
- **Blue (supplied / conditional)**: catalog statements; Eckart–Young;
  section existence over Q; infimum monotonicity derivation;
  entropy⇒PEPS bridge; unitary-transport Term list from catalog text.

## KWIK / KWIO
KWIK: hyperinvariance is kernel preservation for all of C(T), strictly
stronger than T-invariance already in Q³; its Factors form is exact
only with linearity+section Terms. D_min attainment (Nat) and e_D
attainment (class) are independent. Schmidt tail = unnormalized
truncation error² on the constructed rational family; normalized error
differs by 2−2√(1−tail). Directed, gauge-quotient, and restricted-class
predicates are three distinct weakenings, each with a finite separator.
KWIO: whether catalog proofs match their statements (PDFs unread);
sharp PEPS bond-dimension exponent; e_D attainment/closedness in the
actual PEPS class; whether 119/089/325 admit a genuine approximate-
Factors formalization (analogy only here); 281 finite-depth rates.

## Verification receipts
- `lean CampaignCD.lean` (4.33.0, Init-only): exit 0. Axioms:
  O_blocks_factors, hyper_imp_invariant, factors_imp_hyper,
  hyper_imp_factors_of_terms, hyper_iff_factors_of_terms,
  relWitness_blocks_decoder — none. not_hyper_witnessed, dmin_attained —
  propext, Classical.choice, Quot.sound. e_antitone_of_step,
  directed_not_symmetric — propext.
- `python3 controls_cd.py`: exit 0, ALL CONTROLS PASS (exact Fraction).
