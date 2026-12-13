# Mirror transport, basis erasure, and extended MSS prompts

**Status:** Condensed combined file. Prompts 1–6 are condensed with their checked conclusions. Prompts 7–14 are extensions and remain open tasks, not results. Lean and Python receipts below are summarized from the supplied logs; the rebasing lemma for the GRH interfaces still requires compilation against the pinned source types.

**Pinned GRH source:** `lsernau/grh-lean@72fead102f663d5c7a407964a13dc0cf9d977207`

## 1. Six mirror prompts, condensed

### Prompt 1 — What was actually witnessed?

Let $a,b$ be presentations from $X$, let $D:X\to X\to R$, and let $Z:R\to\mathrm{Prop}$.

- A positive receipt $w:\neg Z(D(a,b))$ alone does not prove $a\ne b$. In a singleton model where $D$ is constantly a nonzero value and $Z$ tests equality to zero, the negative receipt holds although the two names denote the only presentation.
- Lack of a receipt of $Z(D(a,b))$ proves neither equality nor inequality.
- Given also $z:Z(D(a,a))$, equality $p:a=b$ would transport $z$ to $Z(D(a,b))$, contradicting $w$. Hence $p\mapsto w(p_*z)$ proves $a\ne b$ for the presentations.
- “That is me” still needs a separate comparison identifying the presentation with its bearer.

Checked form: `MirrorWitnessTransport.presentation_ne_of_receipts`.

### Prompt 2 — Which question survives report erasure?

Take presentations $(u,L)$, $(u,R)$, $(v,L)$, and $(v,R)$. Reflection swaps $L$ and $R$. The participant receives only the report that a mark is visible.

- Visibility is readable by the constant reader.
- Side is not readable: $(u,L)$ and $(u,R)$ have the same report but different answers.
- Identity is not readable: $(u,L)$ and $(v,L)$ have the same report but different answers.
- A side observation in image coordinates settles side but not identity.
- A person label settles identity only if a justified channel supplies the first coordinate. The model’s internal assignment of that coordinate is not automatically a participant observation.

Checked forms include `MirrorWitnessTransport.equal_report_cases` and the visibility reader recorded in the supplied module summary.

### Prompt 3 — Arithmetic descent modulo $12$

Let $X=(\mathbb Z/12\mathbb Z)^\times=\{1,5,7,11\}$ in that order, with report $q(x)=x\bmod 4$. The fibres are $\{1,5\}$ and $\{7,11\}$. For a sign character $\chi$,

$$D_\chi(a,b)=\chi(a)\chi(b)^{-1},\qquad Z(t)\iff t=1.$$

- For $(+,+,-,-)$, the comparison at $(1,5)$ is positive and the reader is $+1$ on report $1$ and $-1$ on report $3$. Descent holds.
- For $(+,-,+,-)$, the same report fibre contains opposite signs. Descent fails.
- One bad pair proves failure of descent.
- Bare success requires every fibre to be checked or an explicit reader on the quotient.
- Multiplication adds the quantified character law: the fibres are cosets of $K=\ker q=\{1,5\}$, and translation by $7$ sends $(1,5)$ to $(7,11)$ while preserving $D_\chi$. Hence, given multiplicativity for all relevant pairs, the single comparison at $(1,5)$ settles all fibres.

Checked forms: `MirrorWitnessTransport.character_single_comparison_iff_descent`, `MirrorWitnessTransport.first_character_descends`, and `MirrorWitnessTransport.second_character_fails`.

### Prompt 4 — What must an MSS lift add beyond reflection?

Let $J(t)=1-t$.

- $\{1/2\}$ is preserved by $J$ and is entirely at the fixed point.
- $\{1/4,3/4\}$ is preserved by $J$ and is entirely away from the fixed point.
- Support distance from $1/2$, or population variance with the uniform convention, separates them: the first has variance $0$, the second has variance $1/16$.
- Reflection averaging is idempotent and can collapse the second set to the fixed point, destroying the variance distinction.

The supplied $S(6)$ contract gives an injection $u$ and typed partial recovery

$$\widehat r(u(x))=\operatorname{inl}(x),$$

with refusal outside the image. Transport of a protected answer requires $F'\circ u=F$. Preservation of future operations requires commuting transition equations. Neither the $S(6)$ contract nor MSS-6, as supplied, provides a quantitative metric, independence, cancellation, or covariance bound. Therefore no inequality automatically becomes stronger merely because $m$ lifts are iterated. Identical copies of one witness are the controlling counterexample unless the tower supplies an explicit no-duplication, independence, orthogonality, or cancellation hypothesis.

### Prompt 5 — When does a witness travel between fibres?

Let $T$ swap the two members of each report fibre. Checking $f(a)=f(a')$ settles only the first fibre. The same $q$ and $T$ are compatible with descent on the second fibre and with failure there, for example the hybrid sign table $(+,+,+,-)$.

If a uniform law

$$f(Tx)=c\,f(x)$$

holds for the same sign $c$ at every $x$, then first-fibre agreement gives $c=1$, and the same law gives agreement on the second fibre. The exact carrying step is application of the law at the second-fibre presentations, not merely the fact that the same operation $T$ is used.

For $T(x)=5x\bmod 12$, multiplicativity gives $c=\chi(5)$. The hybrid table preserves the first receipt and the same $T$, but violates the uniform law on the second fibre. A participant can test the law across both cases only by obtaining a sign receipt in the second fibre or from an apparatus independently warranted to cover both fibres.

Checked forms: `MirrorWitnessTransport.uniform_sign_agreement_iff` and `MirrorWitnessTransport.same_operation_can_fail_uniformity`.

### Prompt 6 — Direction of implication

Let $P_a=Z(D(a,Ta))$ and $P_b=Z(D(b,Tb))$.

- Under $P_a\Rightarrow P_b$, Alice’s receipt $P_a$ yields $P_b$. Bob’s receipt $\neg P_a$ yields nothing: both $P_b$ and $\neg P_b$ are compatible with the implication.
- Under the reverse rule $P_b\Rightarrow P_a$, Bob’s $\neg P_a$ yields $\neg P_b$ by contraposition. Alice’s $P_a$ does not yield $P_b$.
- In the character example, multiplication gives the equivalence of the two fibre agreements, so both directions travel.
- A deterministic quantizer gives only one direction: raw equality $P$ implies quantized equality $Q$, while $\neg P$ leaves $Q$ open. Raw-equal inputs with unequal processed outputs would refute the apparatus rule.

Checked forms include `MirrorWitnessTransport.forward_receipt`, `MirrorWitnessTransport.reverse_negative_receipt`, `MirrorWitnessTransport.forward_negative_open_true`, and `MirrorWitnessTransport.forward_negative_open_false`.

## 2. Primitive-character reduction

The critical-strip form of Dirichlet GRH is equivalent to absence of a primitive-character zero satisfying

$$\frac12<\Re(s)<1.$$

- If an imprimitive character has a zero in the open strip, its primitive character has the same zero. The additional Euler factors are nonzero for $\Re(s)>0$ because each nonconstant term has modulus less than $1$.
- If a primitive character has a zero in the left half of the strip, the functional equation reflects it to a zero of the inverse primitive character in the right half. Gamma factors are nonzero in the open strip, and inversion preserves primitivity.
- The converse is inclusion of primitive characters among all Dirichlet characters.

This family reduction is not the stronger half-plane theorem proved as `New.grh`. That proof obtains quantitative prime-error bounds and applies an analytic nonvanishing criterion for $\Re(s)>1/2$, with the principal pole at $s=1$ excepted and with modulus lifting inside the arithmetic construction. The abstract transport theorem `no_counterexample_of_transport` checks the forward-map inference pattern; the complex $L$-function identities remain upstream inputs.

## 3. Pre-bound basis erasure

Fix the ambient row space, lift maps, all conjugate metrics, local integral structures, and common normalization. Consider identifying frames related by $A\in GL_n(\mathbb Z)$, so the embedded integer lattice is retained while the chosen ordered basis is forgotten.

For a shear with bases $(e_1,e_2)$ and $(e_1,e_2+Ne_1)$, the Gram matrix is

$$\begin{pmatrix}1&N\\N&N^2+1\end{pmatrix},$$

whose determinant is $1$, while the second vector has squared length $N^2+1$. Thus covolume and lattice can agree while individual shortness fails arbitrarily badly.

The proposed `Data.IndexLe` transport is exact at the level of the argument: if $y'=Ay$ and $u$ is a witness for $y$, then $uA^{-1}$ applied to $y'$ gives the same combined rows as $u$ applied to $y$. The same finite-prime error function and bound can therefore serve, provided the pinned source’s integer casts, scalar actions, matrix types, and membership predicates commute as required. That compilation step remains open.

| Interface | What can descend | Remaining obligation |
|---|---|---|
| `Data.short_forms` | Span and the resulting index predicate are basis-independent | Pointwise shortness and membership in specified translated images require a suitable-basis witness; a universal bound for every basis fails under shearing |
| `Data.enough_forms` | Joint range and dimension are basis-free | One common finite set of translates must supply both dimension and cardinality-cost bounds |
| `Data.IndexLe` | Local determinant predicate has the rebasing argument | Compile the $uA^{-1}$ transport and prove the witness matrices and finite-prime bounds |
| `Data.exists_family_covolumeSq_le` | Rank, independence, bounded index, and the all-conjugates covolume envelope form an invariant package | One family must realize all clauses jointly |
| `Data.integral_forms_long` | Its hypotheses are stated through invariant quantities | Lower height comparison, fitted twists, and the same common family remain; a lower bound at one embedding is a different statement |

A sufficient producer would select an independent basis from the short image set, attach its index witness, apply Hadamard, and export a lattice certificate. The consumer would select a representative and apply `Data.integral_forms_long`. Much of that boundary already exists through `Data.exists_family_covolumeSq_le`. The narrow candidate change is specializing the universal index clause of `Data.short_forms` to the translates and family actually selected. No declaration-count or source-size saving has been measured.

## 4. Extended prompts

### Prompt 7 — Partial descent through a section

Given an injection $u:A\to B$ with decidable image and a typed partial inverse $\widehat r$, classify which receipts travel from $A$ to $B$, which travel back from $\operatorname{im}(u)$, and which must be refused outside the image. Include the model $\varnothing\to\{b\}$, where typed partial recovery exists but no total map back to $\varnothing$ exists. State exactly which commuting squares are required before future operations, not merely protected answers, are preserved. Falsifier: a new relation or operation identifies old points or fails to commute while old-image recovery still holds.

### Prompt 8 — Compile the rebasing lemma or locate the obstruction

State the exact `Data.IndexLe` rebasing lemma in the pinned source types for $A\in GL_n(\mathbb Z)$, including the transported witness $uA^{-1}$, the same error function $e$, and the same bound $\delta$. Prove it in Lean or exhibit the first type, cast, scalar-action, or membership step that fails. Then complete the invariant/existential/fails table for `Data.short_forms`, `Data.enough_forms`, `Data.IndexLe`, `Data.exists_family_covolumeSq_le`, and `Data.integral_forms_long`, using the shear as the controlling counterexample for pointwise shortness. No analytic estimate may be introduced under a renamed hypothesis.

### Prompt 9 — Simultaneous witnesses after erasure

Suppose an upper-bound family and a lower-bound family are each obtained only existentially after forgetting a basis. When can one common independent family, one finite set of translates, and one normalization serve both bounds? Formulate a sufficient package theorem, identify the first upstream proof obligation it eliminates, and either measure the resulting Lean change by build and declaration diff or state that no compression has been established. Falsifier: two separately valid families with no common representative satisfying shortness, index, and all-conjugates covolume control.

### Prompt 10 — Duplication and quantitative lift laws

Define one quantity before and after an actual $S(6)$ or MSS-6 lift, such as normalized residual, variance, index bound, or covolume per independent row. Derive the strongest inequality that follows from the supplied contract alone, then test it against $m$ identical copies of one witness. If the inequality survives only by excluding duplication, state the minimal extra hypothesis—independence, orthogonality, cancellation, distinctness of readouts, or common normalization—and point to the exact tower clause supplying it, or mark it missing. Distinguish this from the analytic $1/m$ remainder in the pinned GRH proof, where $m$ is a proved number of lifts in that arithmetic construction.

### Prompt 11 — Output bounds for an additional observation

Return to Prompt 2 with explicit output-alphabet and access constraints. Determine which questions are settleable by a constant, binary, reflection-invariant, side-only, identity-only, and four-valued observation. State who owns the person coordinate, who owns the side coordinate, and what apparatus justification is required for each channel. Falsifier for an identity claim: two presentations with the same permitted observation and different identities.

### Prompt 12 — One-way apparatus laws versus two-way character laws

Classify transport of $P$, $\neg P$, $Q$, and $\neg Q$ under $P\Rightarrow Q$, under $Q\Rightarrow P$, and under $P\iff Q$. Instantiate the one-way case by deterministic quantization and the two-way case by character agreement across the two modulo-$4$ fibres, using translation by $7$ between fibres. Give the observation that refutes the quantizer rule and the observation that refutes character descent. Identify, for every inference, the local receipt, the rule direction, and the resulting receipt at the second fibre.

### Prompt 13 — Off-image refusal completeness and choice-free retraction laws

In the pinned `SnCarrier` model (`BasePresentation`, `sectionLift`, `retractionDownMap`, `RetractOutcome`), an abstract left-inverse law (`retractionDownMap n (sectionLift n b) = .accepted b.toPresentation`) does not by itself imply that off-image presentations are refused (`off_image_not_implied`). Prove for the concrete five-shape carrier: (1) `accepted_only_from_section`—every `.accepted q` arises from a witness `b : BasePresentation` with `p = sectionLift n b` and `q = b.toPresentation`, rejecting non-`lift` constructors, mismatched stages `m ≠ n`, and glyph lists of length $\ge 3$; (2) `nonDescent_iff_off_image`—`retractionDownMap n p = .nonDescent ↔ ∀ b, p ≠ sectionLift n b`; (3) `sectionLift_injective` (noting where `GroundToken` having a single `Unit` value enters) and `retraction_stage_strict`; and (4) a syntax-decidable `inImage n p : Bool` with `inImage_iff`. Avoid incidental `Classical.choice` leakage (such as through `Nat.instLawfulBEq` / `beq_self_eq_true`), keeping all proofs inside `{propext, Quot.sound}` via `decide_eq_true rfl` and explicit `Decidable` case splits. Keep scope strictly bounded: exclude carrier cardinalities (`carrierCard`), OB-1, stages beyond the five base shapes, wire-grammar or Python-codec claims, and sealed deposit edits. Falsifier: a retraction that satisfies the left-inverse law on `sectionLift n` while returning `.accepted` on an off-image presentation (wrong stage, non-`lift`, or glyph list of length $\ge 3$), or a proof whose `#print axioms` reports `Classical.choice`.

### Prompt 14 — Origin of the generator: minimal terms forcing an unavoidable new demand

*Under what minimal terms does an admission generate an unavoidable new demand?* Take the canonical $S^n := g(P_n)$ baseline with primitive commitments—admission, anti-admission distinguishing prohibition vs. withdrawal, comparison $C$, sameness $S$, witnessed non-sameness $\neg S(C(a, b))$, demand, and report obstruction $O(a, b) := S_R(C_R(r_a, r_b)) \land \neg S_Q(C_Q(q_a, q_b))$—together with Rule I (remove obstruction through already admitted structure) before Rule II (minimally extend structure with independent witnesses of sufficiency and necessity), the additive stock law under retention $S^{n+1} = S^n + k_n$, and history-indexed $S(h) = g(\operatorname{end}(h))$. On the two-case identity presentation $X = \{A, B\}$ with $r = \operatorname{id}_X$, witnessed difference holds while every need $q : X \to Q$ satisfies $\nexists a, b : O_{r,q}(a, b)$ (`separated_no_obstruction`), and removing one obstruction does not automatically produce another. (1) State the minimal extra terms forcing a new demand or obstruction, separating consequences of the primitive commitments from any explicitly supplied renewal term. (2) Test the retained-repertoire reporting candidate ($\langle\rangle \rightsquigarrow \langle A\rangle \rightsquigarrow \langle A, B\rangle \rightsquigarrow \cdots$, where the act of reporting alters what must subsequently be reported, extending the conditional four-term `FirstAdmission` bundle in `lean4/SnArithmetic.lean` without importing arithmetic, multiplication, or a completed totality), while keeping glyph-stock growth ($k_n > 0$) separate from zero-glyph structural growth ($k_n = 0$, $P_{n+1} \neq P_n$) and separating retention-preserving steps from anti-admission erasure ($g_{\mathrm{surviving}}' = g_{\mathrm{surviving}} + g_{\mathrm{new}} - g_{\mathrm{erased}}$, where erasing a demand cannot count as satisfying it). (3) Compile and axiom-audit the `(C, S)` certified-step kernel (`Same C S`, `distinct_of_receipts`, `Step` with `Pol : Policy P` and Rule-I `priority`, `History`, `S_additive`, and `separated_no_obstruction`) in pinned Lean (`Init`-only, zero `sorryAx`, zero `Classical.choice`), or exhibit the first blocking obstruction. Falsifier: a finite model satisfying the proposed terms that halts at a separated stage ($X = \{A, B\}$, $r = \operatorname{id}_X$) or a self-containing repertoire (such as $\{0, 1, 3\}$) with $\forall q, \nexists a, b : O_{r,q}(a, b)$; a step adding fresh glyphs when an internal Rule-I repair suffices; or a continuation that imports `Nat`, an external renewal oracle, or demand erasure as satisfaction.

<details>
<summary>Receipt inventory and provenance notes</summary>

Supplied Lean log reports a successful build of `SnPresentation`, including `SnOffImage` and `MirrorWitnessTransport`. The receipt-logic theorems are reported with no axioms. Sign-transport, character-descent, and section-image theorems are reported with at most `propext` and `Quot.sound`. The supplied finite Python check reports $16$ sign tables, $4$ characters, implication-direction checks, reflection checks, and unimodular shear checks passing.

Relevant files:

- `atlas/papers/000_anomalon_cosmos/ANA-001-SN/lean4/MirrorWitnessTransport.lean`
- `atlas/papers/000_anomalon_cosmos/ANA-001-SN/education/code/check_mirror_witnesses.py`
- `atlas/papers/000_anomalon_cosmos/ANA-001-SN/education/002_sn/levels/level_06_tower_extension_retraction.md`
- `atlas/papers/000_anomalon_cosmos/ANA-003-GEN/education/003_mssn/levels/level_06_tower_extension_retraction.md`

```sh
(cd atlas/papers/000_anomalon_cosmos/ANA-001-SN/lean4 && lake build SnPresentation)
python -B atlas/papers/000_anomalon_cosmos/ANA-001-SN/education/code/check_mirror_witnesses.py
```

Model replies are review inputs, not evidence. In particular, the first Prompt 4 replies interpreted MSS as an external graph-signing topic; the contextual reruns supplied the repository $S(6)$ and MSS-6 pages. A shared operation does not by itself supply a shared sign coefficient, a shared family, a covariance bound, or the analytic estimates in the pinned GRH proof.

</details>

## Closing obligations

- Compile the exact `Data.IndexLe` rebasing lemma in the pinned GRH types, or replace it with a proved obstruction.
- Prove simultaneous-family packaging before claiming that basis erasure compresses the GRH proof.
- Supply a quantitative MSS lift law with its no-duplication hypothesis, or state that the present $S(6)$ and MSS-6 contracts imply no stronger inequality.
- Keep four claims separate throughout: syntactic acceptance, participant receipt, semantic admission, and Lean-checked transport.
- Determine the minimal terms under which an admission forces an unavoidable new demand (`ANA-001` `Q-08`), compile and axiom-audit the `(C, S)` certified-step kernel (`Q-10`), and specify the anti-admission erasure calculus (`Q-09`) without counting demand erasure as satisfaction.

