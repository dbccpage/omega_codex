# MUSE-004 Campaign A — three-marginal Coulomb nonattainment vs Projection Obstruction

AuthorityEffect: None. Zero hype. Labels: **verified** = checked here (kernel/exact
controls), **supplied** = read from manuscript/local text, not recomputed,
**conditional** = proved only under named hypotheses.

Source: OpenAI, *A counterexample to the Monge ansatz for the three-marginal
Coulomb cost*, September 25, 2026, 14 pp. Fetched `paper.pdf`
(sha256 `46caabb4…ae70`), `pdftotext -layout` → `paper.txt` (749 lines).
No fence needed: PDF recovered directly; overview.tex not used.
Local: `Muse003Criterion.lean` (CriterionLE/InfCriterion, axiom-free GLB +
dyadic nonattainment), Aleph `0.0.0.0.3.Obstruction` text in
`~/workspace/lggr_aleph/muse002/texts/`.
The standalone fragment was checked with Lean 4.35.0 during the campaign
and with the repository's pinned Lean 4.33.0 during review.

## 1. Recovered theorem (supplied: read from manuscript, not reproved)

Admissible classes. µ Borel probability on ℝ³. Kantorovich (relaxed):
Π(µ,µ,µ) = probabilities on (ℝ³)³ with all three coordinate marginals µ.
Coulomb cost c(x₁,x₂,x₃)=Σ_{i<j}|xᵢ−xⱼ|⁻¹, c=+∞ if two coordinates
coincide. E*(µ)=inf_{π∈Π}∫c dπ. Monge (deterministic):
(Id,T₂,T₃)#µ, T₂,T₃ Borel, (Tᵢ)#µ=µ (measure-preserving).

Theorem 1.1 (exact content). ∃ρ≥0 on ℝ³, ∫ρ=1, ρ∈C_c^∞(ℝ³),
√ρ∈C_c^∞(ℝ³), µ=ρdx, such that E*(µ) is finite and attained by a coupling
in Π(µ,µ,µ), but every Borel pair T₂,T₃ with (T₂)#µ=(T₃)#µ=µ satisfies
∫c(x,T₂x,T₃x)dµ(x) > E*(µ) (LHS may be +∞). No cyclic/regularity
restriction on maps; symmetrizations also excluded.

Proposition 6.1. For the same µ, inf over preserving Borel pairs of the
Monge cost equals E*(µ); every pair is strictly above, finite-cost pairs
approach it. So infima agree, attainment differs.

Theorem 7.1. Same for every d≥2, s>0, cost Σ|xᵢ−xⱼ|^{-s} on ℝ^d, smooth
identical marginal, equality of infima included. No s-vs-d restriction.

Existence of optimal relaxed coupling: explicit, not compactness.
Five disjoint components: central ball B (mass 1/3), outer
Y₁(B),W₁(B),Y₂(B),W₂(B) near ±e₁,±e₂ (mass 1/6 each), diffeomorphisms
Yₖ,Wₖ. µ=ν/3+Σ_H H#ν/6, ν=g²dx smooth on B. π₀: x∼ν, k uniform in
{1,2}, uniform permutation of (x,Yₖx,Wₖx); marginals exactly µ.
Supporting potential u on the five components:
c≥u(x₁)+u(x₂)+u(x₃), equality exactly on permutations of the two branch
families (x,Yₖx,Wₖx). Hence ∫c dπ₀=3∫u dµ<∞ and every coupling costs
≥3∫u dµ: π₀ attains E*(µ). Every optimizer is concentrated on equality
triples (slack integral zero).

Approximation by deterministic maps (Prop 6.1): partition the five compact
components into diameter-δ cells, match π₀'s cell masses q_ijk exactly,
split source cells into pieces of mass q_ijk (first-coordinate slabs;
absolute continuity), redistribute each piece onto target cells by Borel
maps (Lemma 6.2: between absolutely continuous probabilities on ℝ^d, d≥2,
a Borel pushforward map exists — Rosenblatt + quantile). Components stay
η-separated, cost oscillation ≤6δ/η², so Monge costs →E*(µ). No weak
convergence through the singular cost is used.

Nonattainment mechanism (Lemma 2.1, the load-bearing step). An optimal
Monge pair would force, ν-a.e. on B (central coordinate is unique in an
equality triple, Xₖ injective), T₂(x)∈{Y₁,W₁,Y₂,W₂}(x). But for
Sⱼ={x∈B:T₂x=Hⱼx}, µ(Sⱼ)=ν(Sⱼ)/3 while µ(Hⱼ(Sⱼ))=ν(Sⱼ)/6, and
Sⱼ⊆T₂⁻¹(Hⱼ(Sⱼ)) with preservation gives ν(Sⱼ)/3≤ν(Sⱼ)/6, so
ν(Sⱼ)=0 for all j — contradiction. Mass ratio 1/3 vs 1/6 on *every*
selection set, not just component totals; irregular branch choice cannot
help. Lemma 2.1 needs no absolute continuity of ν (weaker-assumptions).

Dependency DAG with per-segment classification:
[`dag_campaignA.json`](dag_campaignA.json) (21 nodes, 25 edges; classes: already-in-Aleph ×2,
specialization ×1, composition ×5, weaker-assumptions ×1, new-finite ×1,
new-analytic ×9, unresolved-external-premise ×2). History references
(Colombo–Di Marino etc.) are context, not premises: Prop 6.1 is reproved
for the constructed µ.

## 2. Correspondence with Projection Obstruction

Fix a coupling P on triples, report π(x₁,x₂,x₃)=x₁, demand N=(x₂,x₃).
Deterministic Monge form *of that coupling* = a.s. factorization
N=f∘π P-a.s. for Borel f=(T₂,T₃). Two extra priced conditions separate
this from Aleph `Factors π N` (pointwise, every source element):
(i) a.s./measure-theoretic instead of pointwise; (ii) marginal
preservation (Tᵢ)#µ=µ, which `Factors` does not carry at all.

Conditional Dirac criterion (conditional on disintegration, Polish
spaces): P=(Id,f)#µ iff the conditional law of (X₂,X₃) given X₁=x is
δ_{f(x)} for µ-a.e. x; equivalently E[φ(X₂,X₃)|X₁]=φ(f(X₁)) a.s. for all
bounded Borel φ. Finite version verified exactly (§4): Dirac conditional
⟺ zero residual ⟺ a.s. factorization.

RED 1 — pointwise collision, a.s. factorization holds (verified,
finite). Atoms: a (p=1, π=0, N=(0,0)), b (p=0, π=1, N=(1,0)),
c (p=0, π=1, N=(0,1)). Pair (b,c) is a pointwise O-witness
(πb=πc, Nb≠Nc); no pointwise decoder exists (exhaustive); but
f(0)=(0,0), f(1) arbitrary gives N=f∘π a.s. Pointwise O is therefore
*not sufficient* for measure-theoretic obstruction. Aleph `O_blocks_factors`
is about the pointwise notion only.

RED 2 — vice versa. Two readings, kept separate:
(a) *Marginal-preservation obstruction with no collision.* On the central
component the report is essentially the identity; a branch selector
(e.g. always Y₁) exists pointwise and factorizes perfectly
(`factors_id_report`, verified). What fails is preservation: it sends
mass 1/3 into a component of marginal mass 1/6. So the Coulomb
obstruction is not an O-pair for the identity report; it is
Factors + priced marginal Term failing jointly. Finite shadow verified
exhaustively (§4). Pointwise collision is *not necessary* for the
measure/marginal obstruction.
(b) *Measurability.* Set-theoretic factorization N=g∘π with non-Borel g
but no Borel f with N=f∘π a.s.: impossible under standard hypotheses
(N measurable w.r.t. σ(X₁), standard Borel codomain ⇒ Borel f exists,
Doob–Dynkin; external premise, not verified here). Dropping measurability
of N (e.g. Vitali indicator of X₁) exits the random-variable framework:
conditional law undefined. So no counterexample inside the priced Terms;
the gap is exactly the measurability Term.

Verdict: correspondence is **composition, not identity**. Coulomb
nonattainment = criterion-nonattainment packaging (already in Aleph,
MUSE-003) ∘ analytic premises (supporting inequality, contact forcing,
Lemma 2.1 mass ratio, Prop 6.1 approximation). Projection Obstruction
alone (pointwise O) neither implies nor is implied by it (RED 1, RED 2a).

## 3. Lean fragment (verified, conditional schema)

`CampaignA.lean`, Init-only, no imports, no sorry/admit/axiom declarations.
Standalone `lean CampaignA.lean` exited 0 under Lean 4.35.0 and 4.33.0.

- Copied with provenance: `CriterionLE`, `InfCriterion` (Muse003),
  `Factors`/`O` shapes (Aleph Obstruction). GLB lemmas reproved.
- `Attainable P := ∃ f, P f`; `InfPred P f := ∀ n, P n f`;
  `no_least_attainable`: (∀n Attainable (P n)) ∧ ¬Attainable (InfPred P)
  ⇒ no least attainable member of {P n}∪{InfPred P}. Axiom-free.
- Archimedean step over Rat, core only:
  `rat_le_of_forall_le_add_inv_succ`: (∀n, a≤b+1/(n+1))→a≤b, via
  num/den (0<d ⇒ 1/(d.den+1)<d since d·d.den=d.num≥1).
- Conditional Coulomb schema `coulomb_nonattainment_schema(_strict)`:
  Pₙ(f):=Admissible f ∧ C f≤C*+1/(n+1) over Rat;
  hypotheses hApprox (Prop 6.1 analogue), hLower (graph plan is a
  coupling ⇒ C*≤C f), hNonattain/hStrict (Thm 1.1 analogue) as named
  parameters ⇒ (∀n Attainable Pₙ) ∧ ¬Attainable (∀n,Pₙ) ∧ no least
  attainable. Proof: f meeting all Pₙ has C f≤C* (Archimedean), hence
  C f=C* (antisymmetry with hLower), contradicting hNonattain.
- Axiom footprints (`#print axioms`, in file): criterion/attainability/
  factorization theorems depend on **no axioms**; Rat and schema theorems
  depend on `[propext, Classical.choice, Quot.sound]` (standard core
  axioms via core Rat lemmas; no `sorryAx`).
- Fences: Rat-valued C, rational C* are a *schema* — manuscript cost is
  real/extended-real, possibly +∞; real analogue needs Archimedean ℝ.
  Admissible/C abstracted: no Borel, pushforward, or integral content.

Instantiation verdict: the *criterion shape* of Coulomb nonattainment
instantiates MUSE-003 nonattainment exactly (finite-stage attainable,
infimum unattainable, no least attainable), conditional on the three
analytic hypotheses. The analytic theorem itself is not in Aleph and is
not claimed here.

## 4. Finite discrete analogue (verified, exact rationals)

`finite_controls.py`, `fractions.Fraction` only, no floats.
**104/104 controls pass, exit 0.** By evidence class: arithmetic 54,
construction 33, exhaustive 17.

Model: atoms (p,X,Y), Y∈ℚ² demand, m(x)=E[Y|X=x], R=E‖Y−m(X)‖².
- [construction] Pythagoras E‖Y−f(X)‖²=R+E‖m(X)−f(X)‖² for sampled exact
  f on 6 spaces; cost at m equals R. Hence inf_f=R attained at m
  (identity covers arbitrary f; sampling checks the identity).
- [exhaustive] min over all f:Xsupp→grid (grid = Y-values ∪ means)
  equals R on small supports. Fence: grid-exhaustive only.
- [exhaustive] Dirac conditional ⟺ R=0 ⟺ a.s. factorization (searched
  over all f:Xsupp→Yvals) on all 6 spaces.
- [construction/exhaustive] RED null collision (§2): O-pair exists, no
  pointwise decoder, a.s. factorization holds.
- [construction] Conditional-mean predictor violating prescribed output
  marginal: Y=(1,−1)/(−1,1) equiprobable, X const, m=(0,0), R=2;
  predictor coordinate law δ₀ ≠ prescribed {±1:1/2}. No constant
  predictor meets both coordinate marginals [exhaustive over candidates].
  This is the finite shadow of "relaxed optimum's conditional mean is
  not an admissible Monge map".
- [exhaustive] Mass-ratio shadow of Lemma 2.1: µ=(1/3,1/6,1/6,1/6,1/6)
  on {0,±1,±2}; all 5⁵ maps checked: preserving ⇒ T(0)=0; pointwise
  selector T(0)=1 exists, does not preserve. Fence: atoms vs nonatomic
  splitting — mechanism shadow, not Lemma 2.1's proof. Coupling shadow:
  conditional demand given central X₁ split between (1,−1),(2,−2),
  residual 1/2>0, non-Dirac.
- [arithmetic] No uniform bound: family Y=±(1/(k+1),−1/(k+1)),
  residual 2/(k+1)²>0 each k, →0; witnesses residual<1/(m+1) exact.
  Positive residual at every stage, infimum 0: finite echo of
  attainable-approximation/unattainable-limit, with roles reversed
  (here residual infimum 0 is unattainable within the family).

What this does not establish: any analytic statement. Finite spaces have
atoms, exact conditional means, no measurability/regularity content.

## 5. Smallest analytic bridge spec (priced Terms)

Aleph stays Mathlib-free. A Mathlib-side bridge discharging hApprox /
hLower / hNonattain for the manuscript's µ must supply, minimally:

| Term | Content needed | Used for |
|---|---|---|
| Measure spaces | Borel probability µ on ℝ³, product (ℝ³)³, pushforward (T)#µ, marginals, couplings Π(µ,µ,µ) | definitions, hLower |
| Integration | ∫c dπ for c≥0 extended-real, ∫u dµ bounded u, slack integral zero ⇒ a.e. zero on contact set | optimal coupling, contact forcing |
| Disintegration / conditional expectation | regular conditional law of (X₂,X₃) given X₁ on Polish space; Dirac criterion; conditional CDFs (Rosenblatt) | Monge = a.s. factorization; Lemma 6.2 |
| Measurable selection / Borel maps | Borel T₂,T₃, selection sets Sⱼ Borel, Hⱼ(Sⱼ) Borel (homeomorphism onto open image), quantile maps Borel, cell splitting by slabs | Lemma 2.1, Prop 6.1 |
| Weak convergence / tightness | **not needed** for this manuscript's route (explicit π₀ + separated-cell approximation); needed only for a general Kantorovich-attainment route | — (priced as avoided) |
| Cost lower semicontinuity | c l.s.c. (singular on diagonal); manuscript uses supporting inequality + separation instead of passing c through weak limits | priced as avoided/substituted |
| Smooth analysis | IFT/inverse function theorem, Hessian of \|b\|^{-s}, change of variables/Jacobian, C_c^∞ density and sqrt | Lemma 3.1, smooth marginal |
| Real Archimedean | ∀ε>0 ∃n, 1/(n+1)<ε in ℝ; extended-real cost arithmetic | real analogue of Lean schema |

Bridge interface back to Aleph: exactly the three named hypotheses of
`coulomb_nonattainment_schema` (with ℝ/ℝ≥0∞ costs replacing Rat), plus
the Dirac-criterion identification of Monge form with a.s. factorization.
Nothing else in the manuscript needs to cross.

## 6. Classification + KWIK/KWIO

Classification of correspondence: **composition** (criterion packaging
already-in-Aleph ∘ new-analytic premises), with finite shadow new-finite,
Riesz extension specialization of proof scheme, Lemma 2.1
weaker-assumptions in ν. Not already-in-Aleph as a theorem; not a
specialization of Projection Obstruction (RED 1/2a separate them).

KWIK (know what I know, verified this campaign):
- Manuscript statements recovered from PDF directly (Thm 1.1, Prop 6.1,
  Thm 7.1, Lemma 2.1 mechanism, explicit π₀, approximation route).
- Lean: general attainable/nonattainable/no-least packaging axiom-free;
  conditional Coulomb schema kernel-checked, exit 0, footprints above.
- Finite: 104/104 exact controls (54 arithmetic / 33 construction /
  17 exhaustive), exit 0; Dirac⟺R=0⟺a.s. factorization; RED examples;
  marginal-violating conditional mean; mass-ratio shadow; no uniform bound.

KWIO (know what I owe):
- Analytic premises hApprox/hLower/hNonattain for the actual µ: supplied
  by manuscript, not verified in Aleph/Lean; bridge Terms in §5 owed by
  any Mathlib-side formalization.
- Real/extended-real version of schema (Rat schema only here).
- Repository Lake build integration of the standalone fragment.
- Doob–Dynkin measurability boundary (RED 2b) cited as external premise,
  not proved.
- History/external results (Colombo–Di Marino etc.) not verified; not
  premises of the manuscript's route.
- No claim: Coulomb theorem in Aleph, pointwise O ⇒ nonattainment,
  finite shadow ⇒ Lemma 2.1.

The campaign kept `paper.pdf` and `paper.txt` in its working directory.
This directory includes [the dependency DAG](dag_campaignA.json),
[`CampaignA.lean`](CampaignA.lean), and [`finite_controls.py`](finite_controls.py).
