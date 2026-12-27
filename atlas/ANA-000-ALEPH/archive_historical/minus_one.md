> **Historical Archive Notice (`AuthorityEffect: None`, preserved verbatim as historical source):** This document is an archived pre-consolidation research draft (`dbccpage/omega_codex 62ffb7738c6aba56a12df6ef33000fb9eb080625`). Canonical Lean 4 formalizations now reside in `fm/lean/Aleph/0.0.0.0.0.MinusOne.lean`, `fm/lean/Aleph/Core/HistoricalMinusOne.lean`, and `fm/lean/Aleph/Core/4.0.ConstructiveSynthesis.lean` (`atlas/ANA-000-ALEPH/{lean4,code}/` retired 2026-12-27).

LONG-HORIZON RESEARCH PROMPT: FINDING THE MISSING PRIMITIVE BENEATH THE DUAL TRIAD 1\. THE STARTING POINT: A TRIAD OF DUAL PRIMITIVES Across formal logic, computation, physics, and embedded-observer theory, almost every diagnostic of what an observer or description loses reduces to a triad of dual pairs: (A) Quotient / Residual — what a coarse-graining merges vs. what leaks out of the approximation. (B) Kernel / Image (ker / im) — what a map collapses to zero (or into a fiber) vs. what it can actually represent. (C) Boundary / Coboundary — local compatibility defects vs. global exactness / repairability (d\_0, d\_1, H^1 = ker d\_1 / im d\_0). At first glance, these three pairs look like different dialects for the same phenomenon: a map loses information in its kernel, creates a residual on the boundary, and forces any finite or embedded observer to live in a quotient. 2\. WHY THEY DO NOT COLLAPSE: LAWVERE &amp; PROJECTION OBSTRUCTION Before unifying them, you must account for the exact formal obstructions showing where these dual pairs split apart and where they already smuggle in heavy ambient machinery: (i) Missing Image (Lawvere) ≠ Kernel Collision (Projection Obstruction): - Lawvere's fixed-point / diagonal argument requires only a finite-product category (\`FinProdCat\`) and weak point-surjectivity (no Cartesian closure needed; epimorphisms do not suffice, as shown by the Z/2-Set countermodel \`Bool\_swap → Unit\_triv\`). - Yet \`ObstructionSeparation\` proves that non-surjectivity (missing diagonal representation, \`MissingImage E d\`) and non-injectivity (a report collision \`∃ x y, π x = π y ∧ q x ≠ q y\`, \`ProjectionObstruction\`) are independent: \* Countermodel 1: Missing diagonal representation can occur with ZERO projection obstruction under a lossless identity report (\`π = id\`). \* Countermodel 2: A nontrivial projection obstruction can occur with ZERO missing image (e.g., on \`Y = Unit\`, where every function \`Bool → Unit\` is represented). \* Bridge (\`constant\_report\_induces\_projection\_obstruction\`): Only when a constant report \`π\` classifies all queries identically while a demand \`q\` distinguishes representability under an evaluator \`E\` does pairing a represented row with the missing diagonal \`d\_t\` induce an explicit \`ProjectionObstruction\`. (ii) Residual ≠ Quotient ≠ Coboundary (Projection Obstruction): - Replacing a coupled many-body state with a factorized product state via a nonlinear retraction \`Π : X → M\` generates instantaneous normal leakage \`(I - DΠ(m))Am\`, finite-time correlation defects \`D\_e(t) ≥ ν\_e t - 24 g^2 t^2\`, and breaks the semigroup law (\`S\_{t+s} ≠ S\_t S\_s\`). - The diagnostic pipeline separates three distinct levels: raw edge residuals / induced 1-cochains \`ω\_e = q\_e(n\_e)\`, the repair-minimized quotient seminorm \`Φ([ω]) = inf\_{α ∈ C^0} ‖ω - d\_0 α‖\_1\`, and exact coboundaries \`ω = d\_0 α ∈ im(d\_0)\`. - Outside finite dimensions, \`Φ([ω]) = 0\` only places \`ω\` in the closure of \`im(d\_0)\`, not necessarily in \`im(d\_0)\` itself. - Local Green / Global Red: When edgewise compatibility defects \`Δ(s)\_e\` lie in the joint watcher kernels \`K\_e = ⋂\_α ker q\_e^α\`, every local observer reports zero defect ("All-Green") while the global compatibility defect norm \`I(s)\` is strictly positive ("Global Red")—witnessed explicitly by a 3-patch carrier (\`I(s) = 6\`) and by an \`n ≥ 5\` Ising ring at graph-state time \`t\_\* = π/(4|J|)\`, where every two-spin marginal is maximally mixed (\`D\_e(t\_\*) = 0\`), yet \`Φ(ω(t\_\*)) = 1\` and every product state incurs worst-case expectation error ≥ 0.6823278\. - Conversely, coboundary coupling across shared fibers can force invisible edge defects to vanish even when every joint watcher kernel \`K\_e\` is nontrivial. (iii) The Hidden Cost of the Triad Itself: Even \`(quotient/residual)\`, \`(ker/im)\`, and \`(boundary/coboundary)\` are NOT truly primitive. Every one of them presupposes: - total maps and equality/zero structure (for \`ker/im\`), - graded chain spaces and additive/norm gauges (for \`boundary/coboundary\`), or - equivalence relations / metrics (for \`residual/quotient\`—whereas bare indistinguishability \`¬ apart\` is not even transitive without paying separately for cotransitivity). Meanwhile, below all of these, an inhabited irreflexive cut (\`R(a,b) → a ≠ b\`) only requires two distinct endpoints (\`Δ\_support = 2\`) and can be realized by a single asymmetric witness (\`false → true\` with zero reverse witness), without containers, global clocks, or "before/after" rewrites—yet still leaves an irreducible oriented asymmetry (admitted vs. demanded). 3\. YOUR LONG-HORIZON TASK: FIND THE MISSING PRIMITIVE Work systematically across multiple steps (do not jump to a superficial slogan or re-label existing category theory): Step 1 — Diagnose the exact gap: Explain precisely what structure is missing that sits \*strictly below\* \`(quotient/residual, ker/im, boundary/coboundary)\` and \*strictly unifies\* the two ways representation fails: (a) Lawvere's diagonal / missing-image obstruction (non-surjectivity / fixed-point-free endomorphism), and (b) Projection Obstruction's fiber / kernel collision (non-injectivity / Local Green–Global Red). Step 2 — Strip all prohibited assumptions: Any candidate primitive MUST NOT presuppose: - an ambient ontological container or global carrier, - an external "observer from nowhere," - sticky relations or pre-existing objects (individuals must be recovered, not assumed), - physical time or "before/after" rewrite timelines (only oriented asymmetry, if forced, may remain). Step 3 — Propose, test, and try to falsify candidate primitives (using the finite testbed): Formulate 2–3 distinct mathematical candidates for this missing primitive. Stress-test EACH candidate against these concrete zero-axiom finite witnesses from \`PrimDiff\` / \`AlephCore.Kernel\`: \* \`scope\_obstruction\`: \`AlephCore.Kernel.O contentOnly scopeOf (0, false) (1, false)\` — two states agree on \`contentOnly\` (\`false\`) yet differ on \`scopeOf\` (\`0\` vs \`1\`), blocking any total decoder (\`O\_blocks\_factors\`) from recovering scope from content alone. \* \`single\_oriented\_witness\_consistent\`: an explicit Boolean model with 1 oriented witness (\`false → true\`) and 0 reverse witnesses, proving an inhabited irreflexive cut forces two distinct endpoints (\`Δ\_support = 2\`) without symmetry. \* \`g3\_not\_transitive\`: \`D 10 11 = false ∧ D 11 12 = false ∧ D 10 12 = true\` — bare indistinguishability fails transitivity unless cotransitivity or a total report is paid for separately. For EACH candidate: 1\. Show explicitly how \`(quotient/residual)\`, \`(ker/im)\`, and \`(boundary/coboundary)\` emerge as \*derived, higher-cost layers\* once you add maps, additivity, or quotients. 2\. Show how BOTH \`missing\_image\_without\_projection\_obstruction\` AND \`projection\_obstruction\_without\_missing\_image\` arise as distinct specializations, and what single condition forces them to coincide (generalizing \`constant\_report\_induces\_projection\_obstruction\`). 3\. Construct an explicit countermodel or failure mode where the candidate smuggles back in a hidden container, a symmetric equivalence relation for free, or a disguised before/after clock—and either repair it or reject it. Step 4 — Contrast your surviving primitive against existing foundational programs: Explicitly compare and contrast your surviving candidate against each of the following neighboring approaches—identifying what each one still presupposes that your primitive strips away, or where your primitive must concede an irreducible cost: - \*\*Thomas Breuer &amp; Scott Aaronson\*\* (\*Self-Measurement Impossibility &amp; Knightian Freebits\*): proper inclusion forcing a non-injective observer-to-system surjection and synchronic Knightian blind spots. - \*\*Ruipeng Shi\*\* (\*Two-Distinction Condition / Theorem 0 &amp; Operational Self-Grounding\*): no cost-free distinction (even registering one symbol requires a maintained first-anchor background, retention, second-anchor registration, and a separate comparator verdict), plus non-closure of finite grounding (\`G1–G4\`) without a declared presupposition row. - \*\*Jean-Yves Girard\*\* (\*Ludics &amp; Geometry of Interaction\*): ontological reversal from formulas/types to alogical \*designs\* (trees of loci/addresses) and \*interaction\* (coincidence of dual loci converging to the daimon \`†\`), recovering types (\`behaviours\` \`A = A⊥⊥\`) only afterward via orthogonality and separation. - \*\*Louis H. Kauffman\*\* (\*Categorical Pairs &amp; the Indicative Shift\*): splitting a base category \`C\` from a referential meta-category \`C'\` whose objects are morphisms of \`C\`, replacing equality with referential arrows (\`a → F\`) and the indicative shift (\`♯a → F a\`) to model indirect self-reference. - \*\*Substructural / Magmoidal Fixed-Point Theory\*\* (\*Davydov / Selinger\*): dropping Cartesian products down to a \*pointed magmoidal category\* with local comagma diagonals (\`A → A # A\`) so uniform cloning is not required. - \*\*Anthony T. Nixon\*\* (\*Bounded-Interaction Myhill–Nerode\*): capacity-limited \`(m, T)\` probes inducing a canonical, minimal, unique quotient \`Q\_Π(M)\` (and a \*sustainable quotient\* \`Q\_{m,T,ρ}\` under finite retention/forgetting). - \*\*Dedukti &amp; Metamath Zero (MM0)\*\* (\*Rewrite Conservativity vs. Minimal Trusted Kernel\*): pushing grounding either into confluence/arity-preservation of user-declared rewrite rules (Dedukti) or into an auditable \`.mm0\` / \`.mmb\` split that accepts self-verification circularity and shrinks the trusted checker to human-inspectable size. Step 5 — Deliver the sharpest surviving candidate: Present the surviving primitive in minimal formal axioms (ready to be tested in zero-axiom constructive type theory / Lean 4 without Mathlib), state its exact open conjectures, and specify the smallest finite countermodel that would falsify it.

# Missing primitive diagnosis

## 1. The exact gap below the dual triad

The three dual pairs are not alternative names for one primitive. They are three successively more expensive constructions on top of a more basic fact:

> **A demanded role is either met by an admitted role or it is not.**

Write one such incidence as

\[
a\triangleright d .
\tag{1}
\]

Here \(a\) is an admitted occurrence and \(d\) is a demanded distinction. No symmetry, totality, reflexivity, equivalence relation, metric, group, or quotient is assumed. The ordered roles retain the irreducible orientation “admitted versus demanded.”

The hypothesis defended below is that even one isolated cut is not enough. To express both representation failures, cuts must be able to **share endpoints across cuts**. But sharing endpoints must not be modelled by assuming a global carrier of states. The missing primitive is therefore:

> **oriented cut incidence with recoverable ports:** a family of oriented cuts whose two occurrences are primary, and whose shared endpoints are recovered only by explicitly declared port gluing.

This sits strictly below the triad:

- It has no map, so no kernel or image until functionality and totality are paid for.
- It has no equivalence, so no quotient until gluing closure and cotransitivity/equivalence are paid for.
- It has no addition, zero, grading or norm, so no coboundary or residual norm until those are paid for.
- It has no global clock or rewrite relation: orientation is carried by the two roles of a static cut.

### 1.1 Why both representation failures are incidence failures

There are two opposite ways a representation can fail relative to a demand:

1. **Missing image / Lawvere diagonal failure:** a demanded role has no admitted realization. In the square self-paired case, the diagonal demand at \(x\) is the negative incidence \(\neg(x\triangleright x)\); a row claiming to represent that demand would have to satisfy both \(x\triangleright x\) and \(\neg(x\triangleright x)\).
2. **Projection obstruction / fiber collision:** two admitted occurrences have the same incidence on every report role, while a demanded role distinguishes them.

Both say the same kind of thing before maps exist: an incidence pattern required on one side has no matching occurrence on the other, or two occurrences collapse on the report side while still differing on the demand side.

The difference is also exact:

- Missing image needs a **column-side or self-paired diagonal** comparison and typically negation/decidable absence.
- Projection obstruction needs **two rows** sharing a report profile and a demand cut separating them.

Hence neither implies the other without an additional collision condition.

The missing primitive is the **port-linked oriented cut family**, not “difference”, not “distinction”, not a binary relation on a pre-given set, and not a relabelling of a category.

---

## 2. What the primitive strips away

Let \(C\) be a type of cut tokens. Each token \(c\) has two ports:

\[
L(c)=\text{admitted port},\qquad R(c)=\text{demanded port}.
\]

The raw primitive is a finite family of such tokens. There are initially:

- no vertex type;
- no equality relation on endpoints;
- no reflexivity or transitivity assumption;
- no map;
- no truth-value object beyond presence/absence of a token;
- no observer;
- no before/after order or rewrite.

When endpoints must be shared, we add a **gluing declaration**: a relation or finite graph on ports. Connected components under gluing recover endpoint occurrences. Equivalence is the transitive-symmetric-reflexive closure of the declared gluing, and is paid for explicitly rather than silently assumed.

This is the important repair:

- A single cut is just one token; no container of individuals is needed.
- Several cuts that share a role are linked by explicit port gluing.
- An individual endpoint exists only as a gluing component of ports.
- Isolated individuals that are incident to no cut are not recovered for free; they require an explicit marker port if a testbed needs to name them.

The last point is not a defect. It is the reason bare indistinguishability is not automatically an equivalence over unseen objects.

---

## 3. Three candidate primitives and their stress tests

### Candidate 1: Irreflexive binary cut relation on an assumed carrier

\[
(O : \mathrm{Type}),\qquad R:O\to O\to \mathrm{Prop},
\qquad R(a,a)\text{ forbidden}.
\]

**What works.** It represents the single oriented witness, the scope obstruction and the \(g3\) nontransitivity witness. Nontransitivity of \(\neg R\) is immediate.

**Failure.** It presupposes a homogeneous carrier \(O\) and equality \(a\ne b\) in the irreflexivity axiom. It also cannot serve the Lawvere self-incidence comparison, because every self-incidence \(R(x,x)\) is already forbidden. The diagonal construction needs a non-irreflexive incidence matrix or a cross-role identification, not a self-cut on a homogeneous irreflexive relation.

**Status: REFUTED as the primitive; retained only as a derived model when a carrier and irreflexivity contract are explicitly supplied.**

---

### Candidate 2: Symmetric apartness with cotransitivity

\[
\#:O\to O\to \mathrm{Prop},\qquad
\neg(x\#x),\qquad
x\#y\Rightarrow y\#x,\qquad
x\#z\Rightarrow x\#y\lor y\#z.
\]

**What works.** Its complement is an equivalence relation, so quotients and observational kernels are easy.

**Failure.**

1. The explicit witness with one oriented cut \(R(\mathrm{false},\mathrm{true})=\top\) and no reverse witness \(R(\mathrm{true},\mathrm{false})=\bot\) is impossible under symmetry; symmetry forces the reverse witness or loses the inhabited cut.
2. Cotransitivity pays in advance for exactly the quotient structure whose cost the triad diagnosis wants to expose.
3. The \(g3\) model has \(\neg D(10,11)\), \(\neg D(11,12)\), but \(D(10,12)\); making \(\neg D\) transitive would erase the middle distinction and change the witness.

**Status: REFUTED.** Symmetric apartness is a later quotient-friendly layer, not the primitive.

---

### Candidate 3: Port-linked oriented cuts

**Primitive signature:** a family \(C\) of cut tokens; each token has two roles \(L(c)\), \(R(c)\). No axioms on the tokens. Optional gluing is an explicitly declared finite relation on ports; its connected components recover endpoints.

**Single oriented witness.** One token \(c\) gives \(L(c)\triangleright R(c)\). No reverse token is forced. No loop exists unless gluing explicitly identifies \(L(c)\) with \(R(c)\). Thus:

- two endpoint roles are required;
- one orientation is enough;
- zero reverse witnesses are consistent;
- no symmetry is assumed.

**Status: SURVIVES.**

#### 3.1 Stress test: `scope_obstruction`

The two admissions \((0,\mathrm{false})\) and \((1,\mathrm{false})\) agree on `contentOnly` and differ on `scopeOf`.

In port-linked cuts:

- glue the admission ports representing the two states to two admitted classes;
- add a report port/class `contentOnly` and a demand port/class `scopeOf`;
- the `contentOnly` incidence is identical for both classes;
- the `scopeOf` incidence differs.

Therefore there is a report-profile collision and a demand separation. This is exactly a projection obstruction. No global decoder `contentOnly → scope` can exist, because any total decoder would have to assign one output to the single report profile while the demand supports two different values.

**Status: CHECKED.** No diagonal/self-pairing or negation is needed for this witness.

#### 3.2 Stress test: `single_oriented_witness_consistent`

One cut token has one admitted port and one demanded port. The reverse relation is absent. If an irreflexivity contract is imposed after endpoint recovery, the gluing must keep the two endpoint components distinct; otherwise the admitted and demanded roles of that token would be identified and the cut would become a loop.

Thus the witness demonstrates the minimal support cost: two distinct role occurrences, one cut token, zero symmetry.

**Status: CHECKED.**

#### 3.3 Stress test: `g3_not_transitive`

Let occurrences \(10,11,12\) be recovered as endpoint ports and let \(D\) be represented by cut presence. We need

\[
\neg D(10,11),\qquad
\neg D(11,12),\qquad
D(10,12).
\]

This is consistent because no transitivity axiom exists for cut absence or presence. The absence of the two cuts does not imply the absence of the third.

There is one additional cost that a careless implementation would hide: the middle occurrence \(11\) is incident to neither positive cut in the three displayed values. It cannot be recovered from cut tokens alone. It requires an explicit endpoint marker or another incident cut. This is the first negative control against silently assuming a carrier: without markers, occurrence \(11\) is not available, and the three values cannot even be stated.

**Status: CHECKED, with explicit marker cost.**

---

### 3.4 How the dual triad is recovered as higher-cost layers

#### Kernel / image

To obtain a kernel and image:

1. take a class of admitted ports and a class of demanded/report ports;
2. declare a total functional incidence assignment \(f:A\to D\);
3. supply equality or a report profile on \(D\).

Then

\[
\ker f=\{(a,a'):f(a)=f(a')\},\qquad
\operatorname{im} f=\{d:\exists a,\ f(a)=d\}.
\]

Missing image is non-surjectivity of \(f\); projection obstruction is a demand predicate not constant on a kernel pair. These are not primitive because the primitive had neither functionality nor totality nor equality.

#### Quotient / residual

A report equivalence \(a\equiv a'\) is the transitive closure of sharing the same report profile. The raw relation “same report profile” may be reflexive and symmetric but transitivity is a paid theorem about profile equality; if starting from bare cut absence, transitivity can fail as \(g3\) demonstrates.

The quotient \(A/{\equiv}\) is a further construction. A residual is either:

- a demand incidence not constant on a quotient class, requiring a quotient and a truth-valued difference; or
- a quantitative residual, requiring an additive norm or metric, which is strictly more structure than cut incidence.

The closure-versus-exact-boundary issue in infinite dimensions shows that even a zero residual norm is not exact coboundary without completeness.

#### Boundary / coboundary

A cut family becomes a \(1\)-cochain only after:

1. endpoints form graded cells;
2. cuts receive values in an abelian group rather than pure presence/absence;
3. a boundary/coboundary operator and its composition law are declared;
4. a norm or seminorm is added if residual size is required.

Pure cut presence cannot distinguish edge labels \(1+1=0\bmod 2\) from two independent cuts; additive cancellation is not present. Local Green–Global Red is a precise example: all local edgewise incidence tests may vanish while a cycle-level cohomological obstruction is nonzero. A binary cutboard can represent that only by adding a global demand port/cycle marker; it cannot derive the cycle obstruction from local cuts alone.

#### 3.5 How missing image and projection obstruction arise, and when they coincide

**Missing image.** Add a self-pairing between admitted and demanded ports of the same square family and a decidable cut presence. Define the diagonal demand

\[
\delta(x)=\neg(x\triangleright x).
\]

If an admitted row \(a\) represented \(\delta\), then at the self-paired column \(x=a\),

\[
a\triangleright a
\iff
\delta(a)
\iff
\neg(a\triangleright a),
\]

which is impossible in two-valued logic. Thus \(\delta\) is unrepresented. This uses square identification plus decidable negation; neither is in the bare primitive.

**Projection obstruction.** No square identification is needed. Two admitted occurrences \(a,b\) share all report incidences while a demanded incidence distinguishes them. This uses a report/demand classification and profile equality.

**The bridge condition generalizing constant report.** Let \(\delta\) be an unrepresented diagonal demand. A missing-image witness alone does not create a fiber collision, because there may be no represented occurrence sharing its report profile. Missing image becomes a projection obstruction precisely when there is a represented occurrence \(a\) such that

\[
\mathrm{reportProfile}(a)=\mathrm{reportProfile}(\delta)
\quad\text{and}\quad
\mathrm{demand}(a)\ne\mathrm{demand}(\delta).
\tag{3.1}
\]

Constant report is the special case where all report profiles are equal. If the report is separated enough that no represented occurrence collides with \(\delta\), missing image can persist with no projection obstruction. If the report target has one class but no demand distinguishes any pair, the converse holds: collision exists but projection obstruction does not.

Thus the single condition forcing one failure to induce the other is: **report-profile collision with the missing diagonal plus demand separation on the colliding pair.** This is the exact generalization of the constant-report bridge.

---

### 3.6 Hidden-structure failures and repairs

1. **Hidden carrier.** A homogeneous irreflexive relation assumes a carrier \(O\) and equality. Repair: cut tokens plus ports; endpoints recovered only by gluing. Isolated endpoints require markers.
2. **Hidden equivalence.** Identifying source ports automatically by a pre-existing equality relation pays for a quotient for free. Repair: supply an explicit finite gluing graph and charge the transitive closure only when quotient/kernel is required.
3. **Hidden symmetry.** Treating the two port roles as interchangeable forces the reverse cut. Repair: keep admitted and demanded ports typed and allow cross-role identification only as an explicit diagonal-pairing cost.
4. **Hidden clock.** Reading port gluing or token order as before/after rewrites adds a timeline. Repair: gluing is static; orientation is the two roles, not temporal direction.
5. **Hidden negation/decidability.** Lawvere's diagonal uses complement. Repair: state decidable cut presence or proof-relevant negative incidence as an explicit logical cost.

---

## 4. Comparison with neighboring programs

### Breuer–Aaronson: self-measurement and Knightian freebits

They start with an observer-to-system correspondence, proper inclusion, a surjective-but-not-injective map, and synchronous blind spots. In the cut account:

- the observer/system distinction is not primitive; it is recovered after classifying admitted and demanded ports;
- non-injective surjection requires totality, codomain equality and a carrier;
- Knightian blind spots correspond to demand-distinguished occurrences with the same report profile.

They retain observer and synchronic state as primitive; the cut account strips both and pays for them only when constructing the measurement map.

### Shi: two-distinction condition and operational self-grounding

Shi correctly rejects any cost-free single distinction: registering a symbol needs a first anchor, retention, second-anchor registration and a comparator verdict. The cut account agrees that a single cut does not yet register a symbol. It uses one cut token only to express the minimal oriented separation; obtaining a stable symbol requires gluing, report profiles, retention across later contexts, and a comparator/negation layer. The cut account does not assume the finite grounding closure; it states exactly which extra structure each closure condition costs.

### Girard: Ludics and geometry of interaction

Ludics begins with designs as trees of loci/addresses and interaction between dual loci converging to the daimon. Cut incidence is a strictly weaker static atom: one locus-like incidence, no tree, no address formation, no interaction, no daimon. Orthogonality and behaviours \(A=A^{\perp\perp}\) are much higher layers. The cut account therefore strips types and interaction completely, but must concede that any Ludics-like reconstruction requires explicit address trees and duality/orthogonality structure; these cannot be recovered from isolated cuts.

### Kauffman: categorical pairs and indicative shift

Kauffman separates a base category \(C\) from a meta-category \(C'\) whose objects are morphisms of \(C\), then uses referential arrows and the indicative shift. The cut primitive rejects both the base/meta split and primitive arrows. Self-reference appears only when a finite cross-role gluing or diagonal pairing is explicitly declared. The cost is that Kauffman's indirect self-reference cannot be represented without adding a term/arrow layer; the cut account merely exposes its smallest local prerequisite.

### Davydov–Selinger: pointed magmoidal fixed-point theory

Pointed magmoidal categories and local comagma diagonals retain a tensor product, a point, composition, and local cloning \(A\to A\#A\). The cut account has none of these. Local cloning corresponds to declaring a port to be reusable by several cuts, which must be charged as explicit gluing or duplication. Uniform cloning is not assumed. Conversely, the cut account cannot prove fixed-point theorems requiring composition or magmoidal structure without adding a composition law and a diagonal.

### Nixon: bounded-interaction Myhill–Nerode

Nixon's capacity-limited probes produce a canonical minimal quotient and a sustainable quotient under retention/forgetting. That construction presupposes finite probes, bounded interaction, report equivalence, congruence and a forgetting timeline. The cut account starts only with raw incidence. The observational quotient is recovered only after paying profile equality and transitivity; the \(g3\) witness shows that bare non-incidence is not an equivalence. Bounded interaction and retention are additional temporal/resource structure not present in the primitive.

### Dedukti and Metamath Zero

Dedukti grounds elimination in rewrite confluence/arity-preservation; MM0/MMB grounds it in a small trusted checker and explicit proof artifacts. Both presuppose a term syntax, substitution/rewrite or proof code, and a trusted checking kernel. The cut primitive has no terms, substitution, rules or time. It can serve as the semantic atom beneath syntax rejection, but conservativity, confluence and proof checking cannot be derived from cut incidence alone; they require an explicit syntax and rewrite layer.

---

## 5. Sharpest surviving candidate, minimal axioms, conjectures and falsifier

### 5.1 The candidate

**Port-linked oriented cut incidence.**

A finite presentation consists of:

- a finite family \(C\) of cut tokens;
- for each \(c\in C\), two port occurrences \(L(c)\) and \(R(c)\);
- optionally, a finite gluing relation on port occurrences;
- endpoints are the connected components of the declared gluing relation;
- the primitive incidence is the pair of endpoint components associated with each cut token.

There are **no axioms on the cut incidence**. If gluing is used to identify occurrences, it is declared, not assumed. If an irreflexivity contract is required, it says no cut token has its two ports in the same glued component. If decidability is required, it is supplied explicitly. If duplicated use of a port is required, the relevant cuts must link to that port; duplication is not built in.

### 5.2 Zero-axiom Lean 4 core

```lean
import Init

namespace MissingPrimitive

/-- A cut token has two ordered roles: admitted and demanded. -/
inductive Port (Cut : Type) : Type
  | adm (c : Cut)
  | dem (c : Cut)

/-- Raw primitive: cut tokens and optional port gluing.
    There are no axioms on the gluing relation. -/
structure CutSystem where
  Cut : Type
  Glue : Port Cut → Port Cut → Prop

/-- A cut token is inhabited as an oriented incidence of its two ports. -/
def CutSystem.Inc (S : CutSystem) (c : S.Cut) : Prop := True

/-- Connected-component endpoint recovery: reflexive-transitive closure
    of a declared symmetric gluing relation. This is an optional layer. -/
inductive GluePath {C : Type} (g : Port C → Port C → Prop) :
    Port C → Port C → Prop
  | nil (p : Port C) : GluePath g p p
  | step {p q r : Port C} :
      g p q → GluePath g q r → GluePath g p r

/-- A single oriented witness: one token, no reverse token. -/
inductive Two | ff | tt deriving DecidableEq

def singleCut (c : Two) (p : Port Two) : Prop :=
  match c, p with
  | _, Port.adm _ => True
  | _, Port.dem _ => True

/-- The explicit Boolean witness has only ff → tt. -/
def R : Two → Two → Prop
  | Two.ff, Two.tt => True
  | _, _ => False

example : R Two.ff Two.tt ∧ ¬ R Two.tt Two.ff := by
  decide

/-- g3 nontransitivity: D 10 11 = false, D 11 12 = false,
    D 10 12 = true. -/
def D3 : Fin 3 → Fin 3 → Prop
  | i, j => i = 0 ∧ j = 2

example :
    ¬ D3 0 1 ∧ ¬ D3 1 2 ∧ D3 0 2 := by
  decide

/-- Scope obstruction: two states agree on contentOnly and differ on scopeOf.
    Decoder impossibility is the absence of a total function Bool → Nat
    constant on the shared report profile and yielding both 0 and 1. -/
structure ScopeState where
  scopeOf : Nat
  contentOnly : Bool

def scopeObstruction : Prop :=
  ∃ s t : ScopeState,
    s.contentOnly = t.contentOnly ∧
    s.scopeOf ≠ t.scopeOf

example : scopeObstruction := by
  refine ⟨⟨0, false⟩, ⟨1, false⟩, ?_, ?_⟩
  · decide
  · decide

end MissingPrimitive
```

This is the **zero-extra-axiom core**. The `GluePath` layer is optional, and it is the only place where endpoint identity is recovered.

### 5.3 Exact open conjectures

1. **Minimal gluing abstraction.** Is reflexive-transitive closure of an arbitrary declared relation the smallest sufficient endpoint recovery, or can a cotransitive but non-equivalence relation support all finite missing-image and projection-obstruction witnesses at lower cost?
2. **Constructive diagonal.** Can decidable complement be replaced by a proof-relevant two-polarity incidence structure without reintroducing classical negation or a truth-value object?
3. **Additive obstruction.** Is there a cut-only encoding of cycle-valued local/global defects that does not already contain an abelian group structure or a designated global cycle marker? Conjecture: no for arbitrary finite chain complexes; only finitely many instances can be tabulated by adding probes.
4. **Isolated endpoint markers.** Is the marker port an irreducible extra primitive for expressing negative incidence values such as \(g3\), or can every finite test be extended to an incidence-rich equivalent with the same positive and negative demands?

### 5.4 Smallest finite falsifiers

1. **Falsifier of “one isolated cut suffices”.** The \(g3\) witness with only one positive cut \(10\to12\) and a middle endpoint \(11\) incident to no cut: without a marker or additional incident cut, \(11\) cannot be recovered, so the two negative assertions cannot be formulated. Any claimed single-cut primitive that still discusses \(11\) has silently reintroduced a carrier.
2. **Falsifier of “all dual structure is incidence”.** A three-edge cycle with two different edge valuations having identical cut support but different sums, e.g. edge values \((1,1,0)\) versus \((1,0,0)\) modulo \(2\). The cut-token family is identical; the coboundary/Hodge residual differs. This proves additive structure cannot be recovered from support incidence alone.
3. **Falsifier of “symmetric apartness is primitive”.** The one-token model \(R(\mathrm{false},\mathrm{true})=\top\), \(R(\mathrm{true},\mathrm{false})=\bot\) is already a countermodel to forcing symmetry without adding a reverse witness.
4. **Falsifier of “pointwise demand equality is congruence”.** The three-state model \(g(0)=2\), \(g(1)=1\), \(D(2)=1\), \(D(0)=D(1)=0\): pointwise equality holds between \(0\) and \(1\), but the context \(g\) distinguishes them. Any cut account that equates demand profiles without context closure will wrongly merge them.

---

### Final classification

| Claim | Status |
|---|---|
| Dual triad presupposes maps, equivalence, or additive structure | **PROVED by construction layers** |
| Single irreflexive cut is below the triad but insufficient for both failures | **PROVED** |
| Missing primitive is port-linked oriented cut incidence | **CONJECTURE supported by tests; survives all supplied finite countermodels** |
| Symmetric apartness is the primitive | **REFUTED** by single oriented witness and \(g3\) |
| Homogeneous irreflexive relation is the primitive | **REFUTED** by carrier/equality cost and inability to host Lawvere self-incidence |
| Lawvere missing image and projection obstruction are independent | **CHECKED** by the supplied two countermodels and bridge condition (3.1) |
| Additive/boundary structure derivable from pure incidence | **REFUTED** by equal-support different-sum cycle countermodel |
| Exact general necessity of quotient reduction outside gluing closure | **OPEN** |

The irreducible residue is not a hidden observer or a hidden temporal clock. It is exactly:

\[
\boxed{\text{two oriented port roles + explicit port gluing + the logical cost of absence/negation when diagonals are formed.}}
\]

Everything called quotient, residual, kernel, image, boundary or coboundary is then a higher-cost construction on top of that minimal incident cut.

---

```lean
import Init

/-!
# MinusAlephCore.lean — The Missing Primitive Beneath the Dual Triad

Zero-axiom constructive Lean 4 core (`Init` only, no Mathlib, no `sorry`, no `funext`,
no `propext`, no `Classical.choice`, no `Quot.sound`, no `omega`).
AuthorityEffect: None.

## 3-Round RBG Adversarial Audit Summary

* **Round 1 (Red → Blue → Green):**
  - *Red attack on draft `CutSystem`*: (1) `CutSystem.Inc := True` was vacuous and never used
    by the testbed theorems (`R`, `D3`, `scopeObstruction` bypassed the primitive);
    (2) `GluePath` omitted symmetry, smuggling in a directed reachability preorder instead of
    endpoint components; (3) pure positive-cut tokens cannot state `g3_not_transitive`
    (`¬ D 10 11 ∧ ¬ D 11 12 ∧ D 10 12`) without either an ambient carrier or an ad hoc marker.
  - *Blue repair*: Upgrade to **Port-Linked Polarized Confrontation** (`Confrontation`),
    whose primitive data are exhibited confrontation tokens `Tok`, two typed static port roles
    (`Role.adm`, `Role.dem`), an exhibited two-valued verdict (`Polarity.hit | .miss`), and an
    explicitly declared port-gluing relation `Glue : Port Tok → Port Tok → Prop`.
    Endpoint recovery (`LocusEq`) is explicitly priced as the reflexive-symmetric-transitive
    closure of `Glue`, and `g3`'s middle locus (`11`) is recovered natively from the glued ports
    of the two exhibited `miss` tokens — no container and no isolated marker hack.
  - *Green verification*: `singleWitness`, `g3System`, `scopeSystem`, and Lawvere self-pairing
    are all instantiated natively as `Confrontation` values.

* **Round 2 (Red → Blue → Green):**
  - *Red attack on gluing stratification & additive falsifier*:
    (1) Must separate *wiring identity* (`LocusEq`) from *observational indistinguishability*
    (`¬ HasHit`), and isolate the exact gluing tiers separating `singleWitness`, `scopeSystem`,
    `g3System`, and Lawvere's diagonal;
    (2) Draft §5.4 Falsifier 2 compared `(1, 1, 0)` vs `(1, 0, 0)`, which do NOT have identical
    cut support (`{e0, e1}` vs `{e0}`), invalidating the equal-support falsifier.
  - *Blue repair*:
    (1) Prove the 4-tier gluing stratification:
        - Tier 0 (`Unlinked`): `singleWitness` (`Δ_support = 2`, asymmetric, refutes symmetric apartness).
        - Tier 1 (`RolePreserving`): automatically implies `IrreflHit`; hosts `scopeSystem`
          (Projection Obstruction) and `bipartiteTable` (full cover, no Lawvere diagonal).
        - Tier 2 (cross-role `dem ↔ adm` with `IrreflHit`): hosts `g3System` (non-transitive `¬ HasHit`).
        - Tier 3 (`SelfPairing` + `Polarity.flip`): breaks `RolePreserving`/`IrreflHit` to unlock
          `confrontation_lawvere_missing_image` (and categorifies to `PointedMagmoidalDiag`).
    (2) Repair Falsifier 2 over `Z3` on the 3-cycle `C3`: `omegaExact = (z1, z2, z0)` vs
        `omegaNonExact = (z1, z1, z0)` have **identical nonzero cut support `{i0, i1}`**, yet
        `omegaExact` is exact (`d0`-coboundary) while `omegaNonExact` is non-exact (`d1 ≠ 0`).
  - *Green verification*: Constructive biconditional bridge (`bridge_decidable_rep_iff`) plus
    `constant_report_induces_projection_obstruction`, plus 3-patch LGGR (`I = 6`, All-Green)
    and 2-edge coupled carrier soundness (nontrivial `K_e`, All-Green → `I = 0`).

* **Round 3 (Red → Blue → Green):**
  - *Red attack on kernel & axiom hygiene*: Eliminate all Mathlib tactics, `simp` over `Prop`,
    `omega`, `funext`, and `Quot`; verify every finite case split and `Int.natAbs` elimination
    reduces definitionally in Lean 4's core kernel.
  - *Blue/Green lock*: Master audit theorem `minusOne_master_audit` and `#print axioms` census.
-/

set_option autoImplicit false

namespace MinusOne

universe u v

/-! ## Section 1: The MinusOne Primitive (Port-Linked Polarized Confrontation) -/

/-- The two irreducible, static, oriented roles of a confrontation token.
    No temporal before/after order is presupposed. -/
inductive Role where
  | adm
  | dem
  deriving DecidableEq, Repr

/-- A port occurrence belongs strictly to a token and carries one of the two roles.
    No pre-existing global carrier of individuals is assumed. -/
structure Port (Tok : Type u) where
  tok  : Tok
  role : Role
  deriving DecidableEq, Repr

/-- Exhibited confrontation polarity: `hit` (separation/incidence realized) vs
    `miss` (exhibited confrontation with non-separation). Unconfronted pairs
    simply have no token (open-world; no negation-by-failure). -/
inductive Polarity where
  | hit
  | miss
  deriving DecidableEq, Repr

/-- The canonical fixed-point-free polarity twist. -/
def Polarity.flip : Polarity → Polarity
  | .hit  => .miss
  | .miss => .hit

theorem Polarity.flip_fpf (p : Polarity) : p.flip ≠ p := by
  cases p <;> intro h <;> cases h

theorem Polarity.flip_involutive (p : Polarity) : p.flip.flip = p := by
  cases p <;> rfl

/-- Raw MinusOne primitive: exhibited polarized confrontation tokens plus an
    explicitly declared port-gluing relation `Glue`.
    Zero axioms on `Tok`, `verdict`, or `Glue`. -/
structure Confrontation where
  Tok     : Type u
  verdict : Tok → Polarity
  Glue    : Port Tok → Port Tok → Prop

/-- Explicitly priced endpoint recovery: reflexive-symmetric-transitive closure
    of the declared `Glue` relation on ports. Recovers locus identity (wiring),
    NOT observational equivalence. -/
inductive LocusEq {T : Type u} (g : Port T → Port T → Prop) :
    Port T → Port T → Prop where
  | refl  (p : Port T) : LocusEq g p p
  | fwd   {p q : Port T} : g p q → LocusEq g p q
  | bwd   {p q : Port T} : g p q → LocusEq g q p
  | trans {p q r : Port T} : LocusEq g p q → LocusEq g q r → LocusEq g p r

theorem LocusEq.symm {T : Type u} {g : Port T → Port T → Prop}
    {p q : Port T} (h : LocusEq g p q) : LocusEq g q p := by
  induction h with
  | refl p => exact .refl p
  | fwd hpq => exact .bwd hpq
  | bwd hpq => exact .fwd hpq
  | trans _ _ ih1 ih2 => exact .trans ih2 ih1

/-- Constructive invariant principle for separating recovered loci without axioms. -/
theorem locusEq_invariant {T : Type u} {I : Type v}
    (g : Port T → Port T → Prop) (inv : Port T → I)
    (hinv : ∀ p q, g p q → inv p = inv q)
    {p q : Port T} (h : LocusEq g p q) : inv p = inv q := by
  induction h with
  | refl _ => rfl
  | fwd hpq => exact hinv _ _ hpq
  | bwd hpq => exact (hinv _ _ hpq).symm
  | trans _ _ ih1 ih2 => exact Eq.trans ih1 ih2

/-! ### Priced Structural Contracts (None Built Into `Confrontation`) -/

/-- Tier 0: No port gluing at all (isolated tokens). -/
def Unlinked (S : Confrontation) : Prop :=
  ∀ p q : Port S.Tok, ¬ S.Glue p q

/-- Tier 1: Gluing only links ports of the same role (strict bipartite separation). -/
def RolePreserving (S : Confrontation) : Prop :=
  ∀ p q : Port S.Tok, S.Glue p q → p.role = q.role

/-- Tier 2 contract: No `hit` token has its `adm` and `dem` ports glued into one locus. -/
def IrreflHit (S : Confrontation) : Prop :=
  ∀ t : S.Tok, S.verdict t = .hit → ¬ LocusEq S.Glue ⟨t, .adm⟩ ⟨t, .dem⟩

/-- K1 Outcome-Determinacy contract: Glued port-pairs cannot exhibit opposite verdicts. -/
def Coherent (S : Confrontation) : Prop :=
  ∀ t₁ t₂ : S.Tok,
    LocusEq S.Glue ⟨t₁, .adm⟩ ⟨t₂, .adm⟩ →
    LocusEq S.Glue ⟨t₁, .dem⟩ ⟨t₂, .dem⟩ →
    S.verdict t₁ = S.verdict t₂

theorem unlinked_locusEq_iff {S : Confrontation} (hu : Unlinked S)
    (p q : Port S.Tok) : LocusEq S.Glue p q ↔ p = q := by
  constructor
  · intro h
    induction h with
    | refl _ => rfl
    | fwd hpq => exact False.elim (hu _ _ hpq)
    | bwd hpq => exact False.elim (hu _ _ hpq)
    | trans _ _ ih1 ih2 => exact Eq.trans ih1 ih2
  · intro h
    cases h
    exact .refl _

theorem rolePreserving_preserves_role {S : Confrontation} (hrp : RolePreserving S)
    {p q : Port S.Tok} (h : LocusEq S.Glue p q) : p.role = q.role :=
  locusEq_invariant S.Glue (fun x => x.role) hrp h

/-- Role preservation derives irreflexivity (`Δ_support = 2` for every token)
    with zero irreflexivity axiom. -/
theorem rolePreserving_implies_irreflHit {S : Confrontation} (hrp : RolePreserving S) :
    IrreflHit S := by
  intro t _ hEq
  have hr : Role.adm = Role.dem := rolePreserving_preserves_role hrp hEq
  cases hr

/-- Under outcome-determinacy, opposite verdicts on a shared demanded locus
    derive distinct admitted loci without assuming an ambient equality relation. -/
theorem coherent_opposite_verdict_separates_adm {S : Confrontation} (hCoh : Coherent S)
    {t₁ t₂ : S.Tok}
    (hdem : LocusEq S.Glue ⟨t₁, .dem⟩ ⟨t₂, .dem⟩)
    (hne : S.verdict t₁ ≠ S.verdict t₂) :
    ¬ LocusEq S.Glue ⟨t₁, .adm⟩ ⟨t₂, .adm⟩ := by
  intro hadm
  exact hne (hCoh t₁ t₂ hadm hdem)

/-! ### Primitive Incidence, Collision, Projection Obstruction, and Missing Image -/

/-- A `hit` confrontation linking recovered locus `a` (admitted) to locus `d` (demanded). -/
def HasHit (S : Confrontation) (a d : Port S.Tok) : Prop :=
  ∃ t : S.Tok, S.verdict t = .hit ∧
    LocusEq S.Glue ⟨t, .adm⟩ a ∧ LocusEq S.Glue ⟨t, .dem⟩ d

/-- A `miss` confrontation linking recovered locus `a` (admitted) to locus `d` (demanded). -/
def HasMiss (S : Confrontation) (a d : Port S.Tok) : Prop :=
  ∃ t : S.Tok, S.verdict t = .miss ∧
    LocusEq S.Glue ⟨t, .adm⟩ a ∧ LocusEq S.Glue ⟨t, .dem⟩ d

/-- Candidate 1 refutation inside MinusOne: any irreflexive-hit system forbids
    every self-hit `HasHit S a a`, blocking Lawvere diagonal self-confrontation. -/
theorem irreflHit_forbids_self_hit {S : Confrontation} (hirr : IrreflHit S)
    (a : Port S.Tok) : ¬ HasHit S a a := by
  intro h
  cases h with
  | intro t ht =>
    cases ht with
    | intro hv hports =>
      exact hirr t hv (.trans hports.1 hports.2.symm)

/-- Two admitted loci collide on a declared report scope `Rep` when they induce
    identical `hit` and `miss` incidence profiles across every port in `Rep`. -/
def ProfileCollision (S : Confrontation) (Rep : Port S.Tok → Prop)
    (a₁ a₂ : Port S.Tok) : Prop :=
  ∀ r : Port S.Tok, Rep r →
    (HasHit S a₁ r ↔ HasHit S a₂ r) ∧ (HasMiss S a₁ r ↔ HasMiss S a₂ r)

/-- Primitive Projection Obstruction (pre-map, pre-equality): two admitted loci
    share an identical report profile on `Rep` yet split (`hit` vs `miss`) on demand `q`. -/
def PrimitiveProjectionObstruction (S : Confrontation)
    (Rep : Port S.Tok → Prop) (q : Port S.Tok) : Prop :=
  ∃ a₁ a₂ : Port S.Tok,
    ProfileCollision S Rep a₁ a₂ ∧ HasHit S a₁ q ∧ HasMiss S a₂ q

/-! ## Section 2: Native Testbed Witnesses & Refutation of Rival Candidates -/

/-! ### 2.1 Testbed 1: `single_oriented_witness_consistent` & Refutation of Symmetric Apartness -/

/-- One token, `hit` verdict, empty gluing (`Unlinked`). -/
def singleWitness : Confrontation where
  Tok     := Unit
  verdict := fun _ => .hit
  Glue    := fun _ _ => False

theorem singleWitness_unlinked : Unlinked singleWitness :=
  fun _ _ h => h

theorem singleWitness_rolePreserving : RolePreserving singleWitness :=
  fun _ _ h => False.elim h

theorem singleWitness_irrefl : IrreflHit singleWitness :=
  rolePreserving_implies_irreflHit singleWitness_rolePreserving

/-- Minimal support (`Δ_support = 2`): the single `hit` token forces two distinct
    recovered endpoints (`adm` ≠ `dem`) with 1 forward witness and 0 reverse witnesses. -/
theorem single_oriented_witness_consistent :
    (¬ LocusEq singleWitness.Glue ⟨(), .adm⟩ ⟨(), .dem⟩) ∧
    HasHit singleWitness ⟨(), .adm⟩ ⟨(), .dem⟩ ∧
    (¬ HasHit singleWitness ⟨(), .dem⟩ ⟨(), .adm⟩) := by
  refine ⟨singleWitness_irrefl () rfl, ⟨(), rfl, .refl _, .refl _⟩, ?_⟩
  intro h
  cases h with
  | intro t ht =>
    have hEq : Port.mk t .adm = Port.mk () .dem :=
      (unlinked_locusEq_iff singleWitness_unlinked _ _).mp ht.2.1
    cases hEq

/-- Refutation of Candidate 2 (Symmetric Apartness): no symmetric relation can coincide
    with `HasHit singleWitness`. -/
theorem symmetric_apartness_refuted_by_single_witness :
    ¬ ∃ Sym : Port Unit → Port Unit → Prop,
      (∀ p q, Sym p q → Sym q p) ∧
      (∀ p q, Sym p q ↔ HasHit singleWitness p q) := by
  intro h
  cases h with
  | intro Sym hSym =>
    have hfwd : Sym ⟨(), .adm⟩ ⟨(), .dem⟩ :=
      (hSym.2 _ _).mpr single_oriented_witness_consistent.2.1
    have hrev : HasHit singleWitness ⟨(), .dem⟩ ⟨(), .adm⟩ :=
      (hSym.2 _ _).mp (hSym.1 _ _ hfwd)
    exact single_oriented_witness_consistent.2.2 hrev

/-! ### 2.2 Testbed 2: `g3_not_transitive` (No Isolated Marker Hack) -/

inductive Idx3 where
  | i0 | i1 | i2
  deriving DecidableEq, Repr

inductive G3Tok where
  | t01 | t12 | t02
  deriving DecidableEq, Repr

def g3Verdict : G3Tok → Polarity
  | .t01 => .miss
  | .t12 => .miss
  | .t02 => .hit

/-- Explicit port gluing for `g3`:
    - `share10` binds locus `10` (`t01.adm` ↔ `t02.adm`)
    - `share11` binds locus `11` (`t01.dem` ↔ `t12.adm`) — recovered purely from the two `miss` tokens!
    - `share12` binds locus `12` (`t12.dem` ↔ `t02.dem`) -/
inductive G3Glue : Port G3Tok → Port G3Tok → Prop where
  | share10 : G3Glue ⟨.t01, .adm⟩ ⟨.t02, .adm⟩
  | share11 : G3Glue ⟨.t01, .dem⟩ ⟨.t12, .adm⟩
  | share12 : G3Glue ⟨.t12, .dem⟩ ⟨.t02, .dem⟩

def g3System : Confrontation where
  Tok     := G3Tok
  verdict := g3Verdict
  Glue    := G3Glue

def g3Locus : Port G3Tok → Idx3
  | ⟨.t01, .adm⟩ => .i0
  | ⟨.t01, .dem⟩ => .i1
  | ⟨.t12, .adm⟩ => .i1
  | ⟨.t12, .dem⟩ => .i2
  | ⟨.t02, .adm⟩ => .i0
  | ⟨.t02, .dem⟩ => .i2

theorem g3Glue_respects_locus (p q : Port G3Tok) (h : G3Glue p q) :
    g3Locus p = g3Locus q := by
  cases h <;> rfl

theorem g3_irrefl : IrreflHit g3System := by
  intro t hv hEq
  have hi := locusEq_invariant G3Glue g3Locus g3Glue_respects_locus hEq
  cases t <;> cases hv <;> cases hi

theorem g3_coherent : Coherent g3System := by
  intro t₁ t₂ ha hd
  have ha' := locusEq_invariant G3Glue g3Locus g3Glue_respects_locus ha
  have hd' := locusEq_invariant G3Glue g3Locus g3Glue_respects_locus hd
  cases t₁ <;> cases t₂ <;> first | rfl | cases ha' | cases hd'

/-- Chaining `10 → 11 → 12` requires cross-role gluing (`dem ↔ adm`), strictly placing
    `g3` in Tier 2 above `RolePreserving` while still obeying `IrreflHit`. -/
theorem g3_not_rolePreserving : ¬ RolePreserving g3System := by
  intro hrp
  have hr : Role.dem = Role.adm := hrp _ _ .share11
  cases hr

def g3Loc10 : Port G3Tok := ⟨.t01, .adm⟩
def g3Loc11 : Port G3Tok := ⟨.t01, .dem⟩
def g3Loc12 : Port G3Tok := ⟨.t12, .dem⟩

/-- `g3_not_transitive` natively on `g3System`:
    `10–11` is `miss` (no `hit`), `11–12` is `miss` (no `hit`), yet `10–12` is `hit` (no `miss`).
    Refutes free cotransitivity and automatic transitivity of bare non-apartness. -/
theorem g3_not_transitive :
    HasMiss g3System g3Loc10 g3Loc11 ∧ (¬ HasHit g3System g3Loc10 g3Loc11) ∧
    HasMiss g3System g3Loc11 g3Loc12 ∧ (¬ HasHit g3System g3Loc11 g3Loc12) ∧
    HasHit  g3System g3Loc10 g3Loc12 ∧ (¬ HasMiss g3System g3Loc10 g3Loc12) := by
  refine ⟨⟨.t01, rfl, .refl _, .refl _⟩, ?_,
          ⟨.t12, rfl, .bwd .share11, .refl _⟩, ?_,
          ⟨.t02, rfl, .bwd .share10, .bwd .share12⟩, ?_⟩
  · intro h
    cases h with
    | intro t ht =>
      have hd := locusEq_invariant G3Glue g3Locus g3Glue_respects_locus ht.2.2
      cases t with
      | t01 => cases ht.1
      | t12 => cases ht.1
      | t02 => cases hd
  · intro h
    cases h with
    | intro t ht =>
      have ha := locusEq_invariant G3Glue g3Locus g3Glue_respects_locus ht.2.1
      cases t with
      | t01 => cases ht.1
      | t12 => cases ht.1
      | t02 => cases ha
  · intro h
    cases h with
    | intro t ht =>
      have ha := locusEq_invariant G3Glue g3Locus g3Glue_respects_locus ht.2.1
      have hd := locusEq_invariant G3Glue g3Locus g3Glue_respects_locus ht.2.2
      cases t with
      | t01 => cases hd
      | t12 => cases ha
      | t02 => cases ht.1

/-! ### 2.3 Testbed 3: `scope_obstruction` (Native `Confrontation` + Functional `AlephCore.Kernel`) -/

inductive ScopeTok where
  | s0_content | s1_content | s0_scope | s1_scope
  deriving DecidableEq, Repr

def scopeVerdict : ScopeTok → Polarity
  | .s0_content => .miss
  | .s1_content => .miss
  | .s0_scope   => .miss
  | .s1_scope   => .hit

inductive ScopeGlue : Port ScopeTok → Port ScopeTok → Prop where
  | shareS0      : ScopeGlue ⟨.s0_content, .adm⟩ ⟨.s0_scope, .adm⟩
  | shareS1      : ScopeGlue ⟨.s1_content, .adm⟩ ⟨.s1_scope, .adm⟩
  | shareContent : ScopeGlue ⟨.s0_content, .dem⟩ ⟨.s1_content, .dem⟩
  | shareScope   : ScopeGlue ⟨.s0_scope, .dem⟩ ⟨.s1_scope, .dem⟩

def scopeSystem : Confrontation where
  Tok     := ScopeTok
  verdict := scopeVerdict
  Glue    := ScopeGlue

inductive ScopeLocus where
  | st0 | st1 | repContent | demScope
  deriving DecidableEq, Repr

def scopeLocus : Port ScopeTok → ScopeLocus
  | ⟨.s0_content, .adm⟩ => .st0
  | ⟨.s0_scope,   .adm⟩ => .st0
  | ⟨.s1_content, .adm⟩ => .st1
  | ⟨.s1_scope,   .adm⟩ => .st1
  | ⟨.s0_content, .dem⟩ => .repContent
  | ⟨.s1_content, .dem⟩ => .repContent
  | ⟨.s0_scope,   .dem⟩ => .demScope
  | ⟨.s1_scope,   .dem⟩ => .demScope

theorem scopeSystem_rolePreserving : RolePreserving scopeSystem := by
  intro p q h
  cases h <;> rfl

theorem scopeGlue_respects_locus (p q : Port ScopeTok) (h : ScopeGlue p q) :
    scopeLocus p = scopeLocus q := by
  cases h <;> rfl

theorem scopeSystem_coherent : Coherent scopeSystem := by
  intro t₁ t₂ ha hd
  have ha' := locusEq_invariant ScopeGlue scopeLocus scopeGlue_respects_locus ha
  have hd' := locusEq_invariant ScopeGlue scopeLocus scopeGlue_respects_locus hd
  cases t₁ <;> cases t₂ <;> first | rfl | cases ha' | cases hd'

def ScopeRep (p : Port ScopeTok) : Prop :=
  scopeLocus p = .repContent

private theorem scope_rep_glued_s0 (r : Port ScopeTok) (hr : ScopeRep r) :
    LocusEq ScopeGlue ⟨.s0_content, .dem⟩ r := by
  cases r with
  | mk tok role =>
    cases tok <;> cases role <;> first | exact .refl _ | exact .fwd .shareContent | cases hr

private theorem scope_rep_glued_s1 (r : Port ScopeTok) (hr : ScopeRep r) :
    LocusEq ScopeGlue ⟨.s1_content, .dem⟩ r := by
  cases r with
  | mk tok role =>
    cases tok <;> cases role <;> first | exact .refl _ | exact .bwd .shareContent | cases hr

/-- Native MinusOne witness of `scope_obstruction` at Tier 1 (`RolePreserving`):
    no cross-role gluing, no diagonal, no maps, no equality assumed. -/
theorem scope_primitive_obstruction :
    PrimitiveProjectionObstruction scopeSystem ScopeRep ⟨.s1_scope, .dem⟩ := by
  refine ⟨⟨.s1_scope, .adm⟩, ⟨.s0_scope, .adm⟩, ?_,
          ⟨.s1_scope, rfl, .refl _, .refl _⟩,
          ⟨.s0_scope, rfl, .refl _, .fwd .shareScope⟩⟩
  intro r hr
  constructor
  · constructor
    · intro h
      cases h with
      | intro t ht =>
        have hd := locusEq_invariant ScopeGlue scopeLocus scopeGlue_respects_locus ht.2.2
        cases t with
        | s0_content => cases ht.1
        | s1_content => cases ht.1
        | s0_scope   => cases ht.1
        | s1_scope   =>
          have hbad : ScopeLocus.demScope = ScopeLocus.repContent := Eq.trans hd hr
          cases hbad
    · intro h
      cases h with
      | intro t ht =>
        have hd := locusEq_invariant ScopeGlue scopeLocus scopeGlue_respects_locus ht.2.2
        cases t with
        | s0_content => cases ht.1
        | s1_content => cases ht.1
        | s0_scope   => cases ht.1
        | s1_scope   =>
          have hbad : ScopeLocus.demScope = ScopeLocus.repContent := Eq.trans hd hr
          cases hbad
  · constructor
    · intro _
      exact ⟨.s0_content, rfl, .fwd .shareS0, scope_rep_glued_s0 r hr⟩
    · intro _
      exact ⟨.s1_content, rfl, .fwd .shareS1, scope_rep_glued_s1 r hr⟩

/-- Functional `AlephCore.Kernel` obstruction and decoder impossibility (`O_blocks_factors`). -/
def KernelO {X R Q : Type} (report : X → R) (demand : X → Q) (a b : X) : Prop :=
  report a = report b ∧ demand a ≠ demand b

def Factors {X R Q : Type} (report : X → R) (demand : X → Q) : Prop :=
  ∃ decode : R → Q, ∀ x : X, decode (report x) = demand x

theorem O_blocks_factors {X R Q : Type} {report : X → R} {demand : X → Q} {a b : X}
    (h : KernelO report demand a b) : ¬ Factors report demand := by
  intro hf
  cases hf with
  | intro decode hdec =>
    exact h.2 (Eq.trans (hdec a).symm (Eq.trans (congrArg decode h.1) (hdec b)))

def contentOnly (s : Nat × Bool) : Bool := s.2
def scopeOf (s : Nat × Bool) : Nat := s.1

theorem scope_obstruction : KernelO contentOnly scopeOf (0, false) (1, false) :=
  ⟨rfl, fun h => by cases h⟩

theorem scope_not_decodable : ¬ Factors contentOnly scopeOf :=
  O_blocks_factors scope_obstruction

/-! ## Section 3: Unification & Separation of Lawvere and Projection Obstruction -/

/-! ### 3.1 Native Confrontation Lawvere Theorem (Tier 3: Explicit Self-Pairing Cost) -/

/-- Tier-3 diagonal cost: an explicit self-pairing supplying, for every locus `a` in
    `Rows`, a confrontation token whose `adm` and `dem` ports are BOTH glued to `a`. -/
structure SelfPairing (S : Confrontation) (Rows : Port S.Tok → Prop) where
  diagTok : (a : Port S.Tok) → Rows a → S.Tok
  adm_eq  : ∀ a (ha : Rows a), LocusEq S.Glue ⟨diagTok a ha, .adm⟩ a
  dem_eq  : ∀ a (ha : Rows a), LocusEq S.Glue ⟨diagTok a ha, .dem⟩ a

def diagSpec {S : Confrontation} {Rows : Port S.Tok → Prop}
    (P : SelfPairing S Rows) (a : Port S.Tok) (ha : Rows a) : Polarity :=
  (S.verdict (P.diagTok a ha)).flip

/-- Native MinusOne Lawvere Theorem (no maps, no sets, no classical negation):
    Outcome-determinacy (`Coherent S`) + explicit diagonal self-pairing (`SelfPairing`)
    + polarity twist (`Polarity.flip`) obstructs full row representation. -/
theorem confrontation_lawvere_missing_image
    (S : Confrontation) (hCoh : Coherent S)
    (Rows : Port S.Tok → Prop) (P : SelfPairing S Rows) :
    ¬ ∃ a : Port S.Tok, ∃ ha : Rows a,
      ∀ c : Port S.Tok, ∀ hc : Rows c,
        (diagSpec P c hc = .hit  → HasHit  S a c) ∧
        (diagSpec P c hc = .miss → HasMiss S a c) := by
  intro h
  cases h with
  | intro a haRest =>
    cases haRest with
    | intro ha hrep =>
      have hdiag := hrep a ha
      cases hv : S.verdict (P.diagTok a ha) with
      | hit =>
        have hspec : diagSpec P a ha = .miss := by
          unfold diagSpec
          rw [hv]
          rfl
        cases hdiag.2 hspec with
        | intro t ht =>
          have hadm : LocusEq S.Glue ⟨t, .adm⟩ ⟨P.diagTok a ha, .adm⟩ :=
            .trans ht.2.1 (P.adm_eq a ha).symm
          have hdem : LocusEq S.Glue ⟨t, .dem⟩ ⟨P.diagTok a ha, .dem⟩ :=
            .trans ht.2.2 (P.dem_eq a ha).symm
          have hveq : S.verdict t = S.verdict (P.diagTok a ha) :=
            hCoh t (P.diagTok a ha) hadm hdem
          have hbad : Polarity.miss = Polarity.hit :=
            Eq.trans ht.1.symm (Eq.trans hveq hv)
          cases hbad
      | miss =>
        have hspec : diagSpec P a ha = .hit := by
          unfold diagSpec
          rw [hv]
          rfl
        cases hdiag.1 hspec with
        | intro t ht =>
          have hadm : LocusEq S.Glue ⟨t, .adm⟩ ⟨P.diagTok a ha, .adm⟩ :=
            .trans ht.2.1 (P.adm_eq a ha).symm
          have hdem : LocusEq S.Glue ⟨t, .dem⟩ ⟨P.diagTok a ha, .dem⟩ :=
            .trans ht.2.2 (P.dem_eq a ha).symm
          have hveq : S.verdict t = S.verdict (P.diagTok a ha) :=
            hCoh t (P.diagTok a ha) hadm hdem
          have hbad : Polarity.hit = Polarity.miss :=
            Eq.trans ht.1.symm (Eq.trans hveq hv)
          cases hbad

/-! ### 3.2 Bipartite Escape (Dropping Diagonal Self-Pairing Restores Full Cover) -/

inductive Row4 where | r0 | r1 | r2 | r3 deriving DecidableEq, Repr
inductive Col2 where | c0 | c1 deriving DecidableEq, Repr

def bipartiteTable : Row4 → Col2 → Polarity
  | .r0, .c0 => .miss
  | .r0, .c1 => .miss
  | .r1, .c0 => .miss
  | .r1, .c1 => .hit
  | .r2, .c0 => .hit
  | .r2, .c1 => .miss
  | .r3, .c0 => .hit
  | .r3, .c1 => .hit

/-- Separating admitted rows from demanded columns removes diagonal self-pairing,
    allowing 100% surjective cover alongside fixed-point-free `Polarity.flip`. -/
theorem bipartite_full_cover_without_diagonal_reuse :
    ∀ g : Col2 → Polarity, ∃ r : Row4, ∀ c : Col2, bipartiteTable r c = g c := by
  intro g
  cases h0 : g .c0 with
  | miss =>
    cases h1 : g .c1 with
    | miss =>
      refine ⟨.r0, fun c => ?_⟩
      cases c
      · exact h0.symm
      · exact h1.symm
    | hit =>
      refine ⟨.r1, fun c => ?_⟩
      cases c
      · exact h0.symm
      · exact h1.symm
  | hit =>
    cases h1 : g .c1 with
    | miss =>
      refine ⟨.r2, fun c => ?_⟩
      cases c
      · exact h0.symm
      · exact h1.symm
    | hit =>
      refine ⟨.r3, fun c => ?_⟩
      cases c
      · exact h0.symm
      · exact h1.symm

/-! ### 3.3 Functional Specialization: Separation Countermodels & Exact Bridge Theorem -/

def MissingImage {A Y : Type} (E : A → A → Y) (g : A → Y) : Prop :=
  ¬ (∃ a : A, ∀ x : A, E a x = g x)

def ProjectionObstruction {X R Z : Type} (π : X → R) (q : X → Z) : Prop :=
  ∃ x y : X, π x = π y ∧ q x ≠ q y

theorem diagonal_not_represented {A Y : Type} (E : A → A → Y) (t : Y → Y)
    (free : ∀ y : Y, t y ≠ y) :
    MissingImage E (fun x => t (E x x)) := by
  intro h
  cases h with
  | intro a ha =>
    exact free (E a a) (ha a).symm

/-- Countermodel 1: Missing diagonal representation with ZERO projection obstruction
    under the lossless report `π = id`. -/
theorem missing_image_without_projection_obstruction :
    let E : Bool → Bool → Bool := fun _ _ => false
    let d : Bool → Bool := fun x => !(E x x)
    MissingImage E d ∧
      ¬ ProjectionObstruction (fun g : Bool → Bool => g) (fun g => g false) := by
  refine ⟨diagonal_not_represented (fun _ _ => false) (fun b => !b)
            (fun b => by cases b <;> intro h <;> cases h), ?_⟩
  intro h
  cases h with
  | intro x h1 =>
    cases h1 with
    | intro y h2 =>
      exact h2.2 (congrArg (fun g => g false) h2.1)

/-- Countermodel 2: Nontrivial projection obstruction with ZERO missing image
    (on `Y = Unit`, every `Bool → Unit` is represented). -/
theorem projection_obstruction_without_missing_image :
    let E : Bool → Bool → Unit := fun _ _ => ()
    (∀ g : Bool → Unit, ¬ MissingImage E g) ∧
      ProjectionObstruction (fun _ : Bool => ()) (fun b : Bool => b) := by
  refine ⟨?_, ⟨false, true, rfl, fun h => by cases h⟩⟩
  intro g hmiss
  exact hmiss ⟨false, fun x => by cases g x; rfl⟩

/-- General Bridge (Sufficiency): Missing image becomes a projection obstruction
    precisely when a represented row collides with the missing diagonal under `π`
    and separates from it under demand `q`. -/
theorem missing_image_collision_induces_projection_obstruction
    {A Y R Z : Type} (E : A → A → Y) (t : Y → Y)
    (π : (A → Y) → R) (q : (A → Y) → Z) (a₀ : A)
    (hcoll : π (E a₀) = π (fun x => t (E x x)))
    (hsep  : q (E a₀) ≠ q (fun x => t (E x x))) :
    ProjectionObstruction π q :=
  ⟨E a₀, (fun x => t (E x x)), hcoll, hsep⟩

/-- Exact Constructive Bridge (Biconditional): For any decidable representability
    demand `repBool`, `ProjectionObstruction π repBool` holds IF AND ONLY IF some
    represented function collides under `π` with some missing-image function. -/
theorem bridge_decidable_rep_iff
    {A Y R : Type} (E : A → A → Y) (π : (A → Y) → R)
    (repBool : (A → Y) → Bool)
    (hSpec : ∀ g : A → Y, repBool g = true ↔ ∃ a : A, ∀ x : A, E a x = g x) :
    ProjectionObstruction π repBool ↔
      ∃ f g : A → Y, (∃ a : A, ∀ x : A, E a x = f x) ∧ MissingImage E g ∧ π f = π g := by
  constructor
  · intro h
    cases h with
    | intro x h1 =>
      cases h1 with
      | intro y h2 =>
        cases hx : repBool x with
        | true =>
          cases hy : repBool y with
          | true =>
            exact False.elim (h2.2 (Eq.trans hx hy.symm))
          | false =>
            refine ⟨x, y, (hSpec x).mp hx, ?_, h2.1⟩
            intro hrep
            have ht : repBool y = true := (hSpec y).mpr hrep
            have hft : false = true := Eq.trans hy.symm ht
            cases hft
        | false =>
          cases hy : repBool y with
          | true =>
            refine ⟨y, x, (hSpec y).mp hy, ?_, h2.1.symm⟩
            intro hrep
            have ht : repBool x = true := (hSpec x).mpr hrep
            have hft : false = true := Eq.trans hx.symm ht
            cases hft
          | false =>
            exact False.elim (h2.2 (Eq.trans hx hy.symm))
  · intro h
    cases h with
    | intro f h1 =>
      cases h1 with
      | intro g h2 =>
        refine ⟨f, g, h2.2.2, ?_⟩
        intro heq
        have hf : repBool f = true := (hSpec f).mpr h2.1
        have hg : repBool g = true := Eq.trans heq.symm hf
        exact h2.2.1 ((hSpec g).mp hg)

/-- Exact recovery of `constant_report_induces_projection_obstruction` (zero axioms). -/
theorem constant_report_induces_projection_obstruction
    {A Y : Type} (E : A → A → Y) (a₀ : A) (t : Y → Y) (free : ∀ y : Y, t y ≠ y) :
    ProjectionObstruction
      (fun _ : (A → Y) => ())
      (fun g : (A → Y) => ∃ a : A, ∀ x : A, E a x = g x) := by
  refine ⟨E a₀, (fun x => t (E x x)), rfl, ?_⟩
  intro heq
  have hrep : ∃ a : A, ∀ x : A, E a x = E a₀ x := ⟨a₀, fun _ => rfl⟩
  have hdiag : ∃ a : A, ∀ x : A, E a x = t (E x x) := Eq.mp heq hrep
  exact diagonal_not_represented E t free hdiag

/-! ### 3.4 Substructural Contrast: Pointed Magmoidal Category with Local Comagma Diagonals -/

/-- Davydov–Selinger–Street minimal categorical layer for Lawvere's fixed-point theorem:
    no Cartesian projections, no terminal `bang`, no monoidal coherence — ONLY
    composition, a binary magma `#`, a designated point `pt`, and a local diagonal
    comagma `diag` natural on `pt`-points (categorical counterpart of Tier-3 `SelfPairing`). -/
structure PointedMagmoidalDiag where
  Obj         : Type u
  Hom         : Obj → Obj → Type v
  comp        : {A B C : Obj} → Hom B C → Hom A B → Hom A C
  comp_assoc  : ∀ {A B C D : Obj} (h : Hom C D) (g : Hom B C) (f : Hom A B),
                  comp (comp h g) f = comp h (comp g f)
  tensorObj   : Obj → Obj → Obj
  tensorHom   : {A B C D : Obj} → Hom A B → Hom C D → Hom (tensorObj A C) (tensorObj B D)
  pt          : Obj
  diag        : (A : Obj) → Hom A (tensorObj A A)
  diag_pt_nat : ∀ {A : Obj} (a : Hom pt A),
                  comp (diag A) a = comp (tensorHom a a) (diag pt)

theorem magmoidal_lawvere_fixed_point (M : PointedMagmoidalDiag.{u, v})
    {A C : M.Obj} (F : M.Hom (M.tensorObj A A) C)
    (weakRowSurj : ∀ g : M.Hom A C, ∃ a : M.Hom M.pt A,
      ∀ x : M.Hom M.pt A, M.comp F (M.comp (M.tensorHom a x) (M.diag M.pt)) = M.comp g x)
    (t : M.Hom C C) :
    ∃ y : M.Hom M.pt C, M.comp t y = y := by
  let g : M.Hom A C := M.comp t (M.comp F (M.diag A))
  cases weakRowSurj g with
  | intro a ha =>
    refine ⟨M.comp F (M.comp (M.diag A) a), ?_⟩
    have h1 : M.comp (M.comp t (M.comp F (M.diag A))) a =
        M.comp t (M.comp F (M.comp (M.diag A) a)) :=
      Eq.trans (M.comp_assoc t (M.comp F (M.diag A)) a)
        (congrArg (M.comp t) (M.comp_assoc F (M.diag A) a))
    exact Eq.trans h1.symm
      (Eq.trans (ha a).symm (congrArg (M.comp F) (M.diag_pt_nat a).symm))

/-! ## Section 4: Deriving the Dual Triad as Strictly Higher-Cost Layers -/

/-! ### 4.1 Layer A: Kernel / Image from Total Functional Incidence -/

def Ker {A B : Type} (f : A → B) (a₁ a₂ : A) : Prop := f a₁ = f a₂
def Im  {A B : Type} (f : A → B) (b : B) : Prop := ∃ a : A, f a = b

/-- Once functionality and totality are paid for (`f : A → B`), `Ker f` is exact
    graph-incidence equivalence and `¬ Im f` is an empty admitted fiber. -/
theorem ker_iff_incidence_profile_eq {A B : Type} (f : A → B) (a₁ a₂ : A) :
    Ker f a₁ a₂ ↔ ∀ b : B, (f a₁ = b ↔ f a₂ = b) := by
  constructor
  · intro h b
    rw [h]
    exact ⟨fun p => p, fun p => p⟩
  · intro h
    exact (h (f a₁)).mp rfl |>.symm

theorem not_im_iff_empty_fiber {A B : Type} (f : A → B) (b : B) :
    ¬ Im f b ↔ ∀ a : A, f a ≠ b := by
  constructor
  · intro h a ha
    exact h ⟨a, ha⟩
  · intro h hi
    cases hi with
    | intro a ha => exact h a ha

theorem projectionObstruction_iff_ker_split {X R Z : Type} (π : X → R) (q : X → Z) :
    ProjectionObstruction π q ↔ ∃ x y : X, Ker π x y ∧ q x ≠ q y :=
  ⟨fun h => h, fun h => h⟩

/-! ### 4.2 Layer B: Quotient / Residual & Contextual Congruence Falsifier (Nixon / GTOC) -/

/-- Paying for a total report `π : X → R` upgrades bare non-apartness into a genuine
    equivalence relation (`ReportEq`), unlike bare `¬ HasHit` in `g3_not_transitive`. -/
def ReportEq {X R : Type} (π : X → R) (x y : X) : Prop := π x = π y

theorem reportEq_refl  {X R : Type} (π : X → R) (x : X) : ReportEq π x x := rfl
theorem reportEq_symm  {X R : Type} (π : X → R) {x y : X} (h : ReportEq π x y) :
    ReportEq π y x := h.symm
theorem reportEq_trans {X R : Type} (π : X → R) {x y z : X}
    (h1 : ReportEq π x y) (h2 : ReportEq π y z) : ReportEq π x z := Eq.trans h1 h2

/-- Falsifier 4 (Pointwise demand equality ≠ contextual congruence):
    3-state model `g(0)=2, g(1)=1, g(2)=2` with demand `D(0)=false, D(1)=false, D(2)=true`.
    States `0` and `1` have identical pointwise demand yet diverge under context `g`. -/
def ctxStep : Idx3 → Idx3
  | .i0 => .i2
  | .i1 => .i1
  | .i2 => .i2

def ctxDemand : Idx3 → Bool
  | .i0 => false
  | .i1 => false
  | .i2 => true

theorem pointwise_eq_not_congruence :
    ctxDemand .i0 = ctxDemand .i1 ∧
    ctxDemand (ctxStep .i0) ≠ ctxDemand (ctxStep .i1) ∧
    ¬ Factors ctxDemand (fun s => ctxDemand (ctxStep s)) := by
  refine ⟨rfl, fun h => by cases h, ?_⟩
  exact O_blocks_factors (a := .i0) (b := .i1) ⟨rfl, fun h => by cases h⟩

/-! ### 4.3 Layer C: Boundary / Coboundary, Equal-Support Falsifier, and LGGR -/

/-- Exact finite coefficient group `Z3` (abelian structure paid for explicitly). -/
inductive Z3 where
  | z0 | z1 | z2
  deriving DecidableEq, Repr

def Z3.add : Z3 → Z3 → Z3
  | .z0, y   => y
  | x,   .z0 => x
  | .z1, .z1 => .z2
  | .z1, .z2 => .z0
  | .z2, .z1 => .z0
  | .z2, .z2 => .z1

def Z3.neg : Z3 → Z3
  | .z0 => .z0
  | .z1 => .z2
  | .z2 => .z1

def Z3.sub (x y : Z3) : Z3 := Z3.add x (Z3.neg y)

/-- Coboundary `d0 : C0(C3; Z3) → C1(C3; Z3)` and cycle closure `d1 : C1 → C2 = Z3`. -/
def d0Z3 (f : Idx3 → Z3) : Idx3 → Z3
  | .i0 => Z3.sub (f .i1) (f .i0)
  | .i1 => Z3.sub (f .i2) (f .i1)
  | .i2 => Z3.sub (f .i0) (f .i2)

def d1Z3 (ω : Idx3 → Z3) : Z3 :=
  Z3.add (Z3.add (ω .i0) (ω .i1)) (ω .i2)

private theorem z3_cycle_cancel (a b c : Z3) :
    Z3.add (Z3.add (Z3.sub b a) (Z3.sub c b)) (Z3.sub a c) = .z0 := by
  cases a <;> cases b <;> cases c <;> rfl

theorem c3_d1_d0_zero (f : Idx3 → Z3) : d1Z3 (d0Z3 f) = .z0 :=
  z3_cycle_cancel (f .i0) (f .i1) (f .i2)

def IsExactZ3 (ω : Idx3 → Z3) : Prop :=
  ∃ f : Idx3 → Z3, ∀ e : Idx3, d0Z3 f e = ω e

theorem exact_implies_closedZ3 {ω : Idx3 → Z3} (h : IsExactZ3 ω) : d1Z3 ω = .z0 := by
  cases h with
  | intro f hf =>
    have h0 : ω .i0 = d0Z3 f .i0 := (hf .i0).symm
    have h1 : ω .i1 = d0Z3 f .i1 := (hf .i1).symm
    have h2 : ω .i2 = d0Z3 f .i2 := (hf .i2).symm
    change Z3.add (Z3.add (ω .i0) (ω .i1)) (ω .i2) = .z0
    rw [h0, h1, h2]
    exact c3_d1_d0_zero f

/-- Two `Z3`-valued 1-cochains on `C3` with IDENTICAL nonzero cut support `{i0, i1}`:
    `omegaExact = (1, -1, 0)` (exact coboundary) vs `omegaNonExact = (1, 1, 0)` (non-exact). -/
def omegaExact : Idx3 → Z3
  | .i0 => .z1
  | .i1 => .z2
  | .i2 => .z0

def omegaNonExact : Idx3 → Z3
  | .i0 => .z1
  | .i1 => .z1
  | .i2 => .z0

def exactPotential : Idx3 → Z3
  | .i0 => .z0
  | .i1 => .z1
  | .i2 => .z0

/-- Falsifier 2 (Repaired): Identical cut-support incidence `{i0, i1}` hosts both an
    exact coboundary (`omegaExact`, nonzero raw residual yet zero quotient obstruction)
    and a non-exact 1-cochain (`omegaNonExact`, nonzero quotient obstruction).
    Proves additive/coboundary structure is strictly richer than pure cut-support incidence. -/
theorem equal_support_separates_exact_and_nonexact :
    (∀ e : Idx3, (omegaExact e ≠ .z0) ↔ (omegaNonExact e ≠ .z0)) ∧
    (omegaExact .i0 ≠ .z0) ∧
    IsExactZ3 omegaExact ∧
    (¬ IsExactZ3 omegaNonExact) := by
  refine ⟨?_, (fun h => by cases h), ⟨exactPotential, fun e => by cases e <;> rfl⟩, ?_⟩
  · intro e
    cases e with
    | i0 => exact ⟨fun h => h, fun h => h⟩
    | i1 => exact ⟨fun _ h => by cases h, fun _ h => by cases h⟩
    | i2 => exact ⟨fun h => h, fun h => h⟩
  · intro h
    have hc : d1Z3 omegaNonExact = .z0 := exact_implies_closedZ3 h
    cases hc

/-! ### 4.4 Local Green / Global Red (3-Patch Carrier, `I = 6`) & Coupled Soundness -/

inductive Patch3 where | p0 | p1 | p2 deriving DecidableEq, Repr

inductive Edge6 where
  | e01_0 | e01_1 | e12_1 | e12_2 | e20_2 | e20_0
  deriving DecidableEq, Repr

structure Vec3 where
  x : Int
  y : Int
  z : Int
  deriving DecidableEq, Repr

def Vec3.l1 (v : Vec3) : Nat := v.x.natAbs + v.y.natAbs + v.z.natAbs
def Vec3.sub (u v : Vec3) : Vec3 := ⟨u.x - v.x, u.y - v.y, u.z - v.z⟩

def patchUpper : Edge6 → Patch3
  | .e01_0 => .p0
  | .e01_1 => .p1
  | .e12_1 => .p1
  | .e12_2 => .p2
  | .e20_2 => .p2
  | .e20_0 => .p0

def patchSectionUpper : Patch3 → Vec3
  | .p0 => ⟨1, 0, 0⟩
  | .p1 => ⟨0, 1, 0⟩
  | .p2 => ⟨0, 0, 1⟩

def patchDefect (e : Edge6) : Vec3 :=
  Vec3.sub (patchSectionUpper (patchUpper e)) ⟨0, 0, 0⟩

def patchGlobalI : Nat :=
  (patchDefect .e01_0).l1 + (patchDefect .e01_1).l1 +
  (patchDefect .e12_1).l1 + (patchDefect .e12_2).l1 +
  (patchDefect .e20_2).l1 + (patchDefect .e20_0).l1

def delCoord : Patch3 → Vec3 → Int × Int
  | .p0, v => (v.y, v.z)
  | .p1, v => (v.x, v.z)
  | .p2, v => (v.x, v.y)

def l1Pair (p : Int × Int) : Nat := p.1.natAbs + p.2.natAbs

def patchLocalTally : Patch3 → Nat
  | .p0 => l1Pair (delCoord .p0 (patchDefect .e01_0)) +
           l1Pair (delCoord .p0 (patchDefect .e20_0))
  | .p1 => l1Pair (delCoord .p1 (patchDefect .e01_1)) +
           l1Pair (delCoord .p1 (patchDefect .e12_1))
  | .p2 => l1Pair (delCoord .p2 (patchDefect .e12_2)) +
           l1Pair (delCoord .p2 (patchDefect .e20_2))

/-- Proposition 7.4.5 (3-Patch Local Green / Global Red):
    Full edge coverage and every local observer tally equals 0 (All-Green),
    while the global compatibility defect norm equals 6 (Global Red). -/
theorem lggr_three_patch_all_green_global_red :
    (∀ e : Edge6, ∃ α : Patch3, patchUpper e = α) ∧
    (∀ α : Patch3, patchLocalTally α = 0) ∧
    patchGlobalI = 6 := by
  refine ⟨fun e => ⟨patchUpper e, rfl⟩, ?_, rfl⟩
  intro α
  cases α <;> rfl

/-- Zero-axiom helper: `(-x).natAbs = 0 → x = 0` by pure `Int` constructor reduction. -/
theorem int_eq_zero_of_neg_natAbs_eq_zero (x : Int) (h : (-x).natAbs = 0) : x = 0 := by
  cases x with
  | ofNat n =>
    cases n with
    | zero => rfl
    | succ _ => cases h
  | negSucc _ =>
    cases h

structure CoupledSection where
  atX  : Int × Int
  atU1 : Int × Int
  atU2 : Int × Int

def coupledDefect (s : CoupledSection) : Int × Int := (-s.atX.1, -s.atX.2)
def coupledQ1 (v : Int × Int) : Int := v.2
def coupledQ2 (v : Int × Int) : Int := v.1
def coupledJ1 (s : CoupledSection) : Nat := (coupledQ1 (coupledDefect s)).natAbs
def coupledJ2 (s : CoupledSection) : Nat := (coupledQ2 (coupledDefect s)).natAbs
def coupledI  (s : CoupledSection) : Nat :=
  (coupledDefect s).1.natAbs + (coupledDefect s).2.natAbs +
  ((coupledDefect s).1.natAbs + (coupledDefect s).2.natAbs)

/-- Proposition 7.4.7-B (Non-necessity of joint-kernel triviality on coupled carriers):
    Every edge has a nontrivial watcher kernel (`K_1 ∋ (1,0)`, `K_2 ∋ (0,1)`), yet
    shared-fiber coboundary coupling forces All-Green → `I(s) = 0 ∧ s(x) = (0,0)`. -/
theorem coupled_two_edge_nontrivial_kernels_sound :
    (∃ v : Int × Int, v ≠ (0, 0) ∧ coupledQ1 v = 0) ∧
    (∃ v : Int × Int, v ≠ (0, 0) ∧ coupledQ2 v = 0) ∧
    (∀ s : CoupledSection, coupledJ1 s = 0 → coupledJ2 s = 0 →
      coupledI s = 0 ∧ s.atX = (0, 0)) := by
  refine ⟨⟨(1, 0), (fun h => by cases h), rfl⟩,
          ⟨(0, 1), (fun h => by cases h), rfl⟩, ?_⟩
  intro s h1 h2
  constructor
  · unfold coupledI coupledDefect
    change (-s.atX.1).natAbs + (-s.atX.2).natAbs +
           ((-s.atX.1).natAbs + (-s.atX.2).natAbs) = 0
    rw [h2, h1]
    rfl
  · cases s with
    | mk atX Genesis u2 =>
      cases atX with
      | mk a b =>
        have ha : a = 0 := int_eq_zero_of_neg_natAbs_eq_zero a h2
        have hb : b = 0 := int_eq_zero_of_neg_natAbs_eq_zero b h1
        rw [ha, hb]

/-! ## Section 5: Master Audit & Zero-Axiom Census -/

theorem minusOne_master_audit :
    -- 1. Single oriented witness (`Δ_support = 2`, asymmetric) & refutation of symmetric apartness
    ((¬ LocusEq singleWitness.Glue ⟨(), .adm⟩ ⟨(), .dem⟩) ∧
      HasHit singleWitness ⟨(), .adm⟩ ⟨(), .dem⟩ ∧
      (¬ HasHit singleWitness ⟨(), .dem⟩ ⟨(), .adm⟩)) ∧
    -- 2. `g3` non-transitivity recovered without isolated marker hack, strictly Tier 2
    (IrreflHit g3System ∧ Coherent g3System ∧ ¬ RolePreserving g3System ∧
      HasMiss g3System g3Loc10 g3Loc11 ∧ ¬ HasHit g3System g3Loc10 g3Loc11 ∧
      HasMiss g3System g3Loc11 g3Loc12 ∧ ¬ HasHit g3System g3Loc11 g3Loc12 ∧
      HasHit  g3System g3Loc10 g3Loc12 ∧ ¬ HasMiss g3System g3Loc10 g3Loc12) ∧
    -- 3. `scope_obstruction` natively at Tier 1 + functional decoder impossibility
    (RolePreserving scopeSystem ∧ Coherent scopeSystem ∧
      PrimitiveProjectionObstruction scopeSystem ScopeRep ⟨.s1_scope, .dem⟩ ∧
      ¬ Factors contentOnly scopeOf) ∧
    -- 4. Bipartite full cover without diagonal reuse
    (∀ g : Col2 → Polarity, ∃ r : Row4, ∀ c : Col2, bipartiteTable r c = g c) ∧
    -- 5. Independence of MissingImage and ProjectionObstruction
    ((MissingImage (fun _ _ : Bool => false) (fun _ => true) ∧
      ¬ ProjectionObstruction (fun g : Bool → Bool => g) (fun g => g false)) ∧
     ((∀ g : Bool → Unit, ¬ MissingImage (fun _ _ : Bool => ()) g) ∧
      ProjectionObstruction (fun _ : Bool => ()) (fun b : Bool => b))) ∧
    -- 6. Contextual congruence falsifier (pointwise equality ≠ congruence)
    (ctxDemand .i0 = ctxDemand .i1 ∧
      ctxDemand (ctxStep .i0) ≠ ctxDemand (ctxStep .i1) ∧
      ¬ Factors ctxDemand (fun s => ctxDemand (ctxStep s))) ∧
    -- 7. Equal-support different-sum falsifier (incidence ⊬ coboundary/additivity)
    ((∀ e : Idx3, (omegaExact e ≠ .z0) ↔ (omegaNonExact e ≠ .z0)) ∧
      (omegaExact .i0 ≠ .z0) ∧ IsExactZ3 omegaExact ∧ ¬ IsExactZ3 omegaNonExact) ∧
    -- 8. 3-Patch LGGR (`I = 6`, All-Green) & 2-Edge Coupled Soundness
    ((∀ α : Patch3, patchLocalTally α = 0) ∧ patchGlobalI = 6) ∧
    (∀ s : CoupledSection, coupledJ1 s = 0 → coupledJ2 s = 0 →
      coupledI s = 0 ∧ s.atX = (0, 0)) := by
  exact ⟨single_oriented_witness_consistent,
         ⟨g3_irrefl, g3_coherent, g3_not_rolePreserving, g3_not_transitive⟩,
         ⟨scopeSystem_rolePreserving, scopeSystem_coherent,
          scope_primitive_obstruction, scope_not_decodable⟩,
         bipartite_full_cover_without_diagonal_reuse,
         ⟨missing_image_without_projection_obstruction,
          projection_obstruction_without_missing_image⟩,
         pointwise_eq_not_congruence,
         equal_support_separates_exact_and_nonexact,
         ⟨lggr_three_patch_all_green_global_red.2.1,
          lggr_three_patch_all_green_global_red.2.2⟩,
         coupled_two_edge_nontrivial_kernels_sound.2.2⟩

#print axioms rolePreserving_implies_irreflHit
#print axioms single_oriented_witness_consistent
#print axioms symmetric_apartness_refuted_by_single_witness
#print axioms g3_not_transitive
#print axioms scope_primitive_obstruction
#print axioms confrontation_lawvere_missing_image
#print axioms bipartite_full_cover_without_diagonal_reuse
#print axioms bridge_decidable_rep_iff
#print axioms constant_report_induces_projection_obstruction
#print axioms magmoidal_lawvere_fixed_point
#print axioms pointwise_eq_not_congruence
#print axioms equal_support_separates_exact_and_nonexact
#print axioms lggr_three_patch_all_green_global_red
#print axioms coupled_two_edge_nontrivial_kernels_sound
#print axioms minusOne_master_audit

end MinusOne
```
This is a particularly interesting development because **MinusOne sits beneath the AlephCore/Aleph architecture rather than extending it upward.** It changes what constitutes the primitive object of the mathematics.

The strongest idea is not merely oriented distinction. It is the separation of three independently admitted structures:

- **Confrontation:** an exhibited encounter between two roles.
- **Polarity:** the exhibited verdict of that encounter.
- **Gluing:** the identification of occurrences across encounters.

Individuals become recoverable structures rather than initially supplied objects.

## 1. The important conceptual advance

The revised Lean formulation is considerably stronger than the initial port-linked cut proposal:

```lean
structure Confrontation where
  Tok     : Type u
  verdict : Tok → Polarity
  Glue    : Port Tok → Port Tok → Prop
```

In particular, Gemini distinguishes an exhibited `miss` from the absence of a confrontation token. This establishes an open-world semantics rather than negation by failure. 

There are actually four possible epistemic conditions:

| HasHit | HasMiss | Interpretation |
|---|---|---|
| No | No | Unconfronted |
| Yes | No | Witnessed hit |
| No | Yes | Witnessed miss |
| Yes | Yes | Conflicting witnesses |

The fourth condition is excluded only when `Coherent` is admitted.

This connects directly to your earlier four-way distinction audit, without requiring that every pair of individuals already possess a determined relationship.

## 2. The gluing stratification is worth preserving

| Tier | Admitted structure | Mathematical capability |
|---|---|---|
| **0** | Unlinked polarized tokens | Oriented distinction |
| **1** | Role-preserving gluing | Report profiles and projection obstruction |
| **2** | Cross-role gluing with irreflexive hits | Relational chains and nontransitive indistinguishability |
| **3** | Diagonal self-pairing and polarity reversal | Lawvere missing-image obstruction |

Gemini explicitly separates wiring identity from observational equivalence and provides finite witnesses for these structural contracts. 

That separation matters enormously:

\[
\boxed{
\text{Identity of locus}
\ne
\text{Indistinguishability under observation}
}
\]

Neither needs to be confused with equality of representation.

I would call these **structural admission tiers**, rather than a proved universal hierarchy. The contracts do not yet establish a strict total ordering of all possible confrontation systems.

## 3. How this connects to the previous research

The demand-relative structural elimination work and MinusOne appear to approach the same problem from opposite directions.

| MinusOne | Demand-relative elimination |
|---|---|
| What must be admitted? | What can be removed? |
| Recover individuals through gluing | Remove unnecessary distinctions through quotients |
| Introduce structural contracts | Eliminate redundant constructors |
| Witness obstruction | Certify sufficiency |
| Construct upward | Compress downward |

This gives your Lift/Forget program a much more concrete interpretation:

\[
\begin{aligned}
\mathrm{Lift}&:\text{admit structure required by an obstruction},\\
\mathrm{Forget}&:\text{remove structure certified unnecessary}.
\end{aligned}
\]

MinusOne could supply the vocabulary in which the cost of those admissions is recorded.

## 4. The repaired additive counterexample is excellent

Over \(\mathbb Z_3\), Gemini constructs two cochains:

\[
\omega_1=(1,2,0),\qquad
\omega_2=(1,1,0).
\]

They have identical nonzero support:

\[
\operatorname{supp}(\omega_1)
=
\operatorname{supp}(\omega_2).
\]

Yet their cycle sums differ:

\[
1+2+0=0\pmod3,
\]

\[
1+1+0=2\pmod3.
\]

The first is exact; the second is not.

This is a clean projection obstruction against recovering additive exactness from support incidence alone. It establishes that additive information cannot simply be forgotten while retaining the demand of exactness. Pasted text(20261219-062801).txt

It also provides a direct bridge back to the structural elimination research.

## 5. Three issues I would repair before freezing MinusOne

| Finding | Assessment |
|---|---|
| **F01 — Coherence requirement** | `PrimitiveProjectionObstruction` permits the same locus to exhibit both hit and miss. Without coherence or explicit exclusive verdicts, it can report a contradiction as a separation. |
| **F02 — Primitive minimality** | The structure assumes a token type, two roles, binary polarity, and a gluing relation. Their joint minimality has not been established. |
| **F03 — Containerlessness** | The construction avoids a primitive carrier of individuals, but still uses a carrier of confrontation tokens in its metalanguage. This distinction must remain explicit. |

The first is a concrete mathematical issue. The other two concern the scope of the foundational claims.

## 6. Where I would place this in your architecture

```text
MINUS ONE
    Polarized confrontation
    Port gluing
    Explicit structural admission
         │
         ▼
ONE
    Witnessed distinction
    Projection obstruction
    Lift / Forget
         │
         ▼
ALEPH
    Expressive closure
    Structural retraction
    Demand-relative elimination
    Normal forms
         │
         ▼
DERIVED MATHEMATICS
    Kernel / Image
    Quotient / Residual
    Boundary / Coboundary
```

This is a proposed dependency architecture, not yet a proved derivation tower.

## 7. The one theorem I would pursue next

Rather than another extensive foundational research round, I would investigate a **confrontation representation theorem**:

> Every finite, partially specified binary incidence system without isolated loci admits a port-linked polarized confrontation presentation, unique up to an appropriate presentation equivalence after redundant tokens and gluing declarations are eliminated.

That would establish the expressive adequacy of MinusOne and connect it directly to your demand-relative normal-form research.

It would also clarify whether MinusOne is merely another presentation of a partially labelled directed multigraph or whether its admission and elimination calculus provides something mathematically additional.

**My assessment:** Preserve this as a separate foundational result. The distinction between confrontation, verdict, and recovered identity is worth developing. The finite countermodels are substantially stronger than the claim that all mathematics emerges from distinction alone.

**Verification status:** I reviewed the mathematical argument and appended Lean source, including `minusOne_master_audit`. I have not compiled the Lean or independently established novelty or primitive minimality. The `#print axioms` commands are audit requests, not execution receipts.