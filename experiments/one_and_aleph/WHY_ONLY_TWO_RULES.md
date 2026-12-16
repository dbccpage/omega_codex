# Why Only Two Rules?

**Research note — 2026-12-15**  
**Status:** Conditional mathematics; open foundational question.  
**AuthorityEffect:** None.

## 1. The question

The original Omega Engine operates by two rules:

1. Remove obstruction.
2. Build structure when obstruction cannot be removed using the available mathematics.

Why these two rules, and only these two? Are they necessary consequences of an admitted witnessed distinction, or merely a useful choice of reasoning calculus?

The historical argument begins with a supplied finite carrier $X$, an irreflexive relation $r$, witnesses $a,b$ with $r(a,b)$, and maps between presentations. None of these terms has been derived from One. The investigation therefore concerns mathematics after admission, not a derivation of mathematics from One.

The original note refers to P4 (observation equivalence), P5 (four-gate obstruction), P7 (`two_rule`) and the S9 horn-axiom classification. These are historical references whose precise hypotheses and current owners require reconciliation.

## 2. Collision precedes obstruction

For a supplied map $p:X\to P$, a relational collision is

$$
\operatorname{CollapseCollision}(r,p)
\iff \exists a,b,\ r(a,b)\land p(a)=p(b).
$$

A collision need not violate any required property. For a supplied required readout $q:X\to Q$, an obstruction to reconstruction is

$$
O_{p,q}(a,b)\iff p(a)=p(b)\land q(a)\ne q(b).
$$

If this obstruction is witnessed, no decoder $d:P\to Q$ can satisfy $q=d\circ p$. The same identification can be lawful forgetting under one demand and obstruction under another.

The equality kernel

$$
K_p=\{(x,y):p(x)=p(y)\}
$$

is an equivalence relation before any quotient is constructed. This establishes the relevant form of the P4 principle for total reports, not for arbitrary binary relations. P5's gate independence, where established, does not prove that its gate vocabulary is unique or minimal.

## 3. Refutation of the cardinality argument

The historical argument identified R1 with endomorphisms, R2 with larger-carrier extensions, and excluded smaller-carrier maps on the grounds that collapse creates obstruction.

The exclusion is false. Consider:

| Case | Existing report $p$ | Required readout $q$ |
|---|---:|---:|
| $a$ | 0 | 0 |
| $b$ | 0 | 1 |
| $c$ | 0 | 1 |
| $d$ | 1 | 0 |

The pair $(a,b)$ witnesses obstruction. The replacement report

$$
s(x)=(p(x),q(x))
$$

has three realized values on four cases. It preserves every distinction made by $p$, recovers $q$, and lawfully identifies $b$ with $c$ relative to these two demands. If the historical relation is required to remain irreflexive after pushforward, take $r=\{(a,b)\}$; this protected pair is still separated by $s$.

Thus a map from a four-element carrier to a three-element carrier can remove the obstruction. Its image is larger than the old report image, but smaller than the original case carrier. These are different comparisons.

Conversely, a map to a larger carrier need not be injective, and an endomorphism need not preserve distinctions. No classification by carrier cardinality alone establishes the two rules. Nor does a carrier with a relation uniquely prescribe which morphisms or constructions are admitted.

## 4. The coarsest faithful refinement

**Proposition.** For supplied reports $p:X\to P$ and $q:X\to Q$, the greatest equivalence relation preserving both readouts is

$$
K_* = K_p\cap K_q.
$$

**Proof.** The intersection of equivalence relations is an equivalence relation. The joint report $s=(p,q)$ has kernel $K_*$. If another report $t:X\to T$ preserves both readouts in the sense that they are constant on its fibers, then

$$
t(x)=t(y)\Longrightarrow p(x)=p(y)\land q(x)=q(y),
$$

so $K_t\subseteq K_*$. Hence $X/K_*$ is the coarsest common faithful refinement, and both reports factor through it. $\square$

This is a construction in the supplied metatheory. It does not establish that the currently admitted language contains pairing, quotients, a suitable encoding, or an executable constructor. Factorization on a realized image or quotient must also be distinguished from total decoding on an ambient report carrier.

If future operations must preserve distinctions, ordinary fiber constancy is not sufficient: use the existing transition-compatible refinement and behavioral quotient mathematics. Do not create another refinement calculus.

## 5. Repair versus structural admission

Let $\mathcal L$ denote a supplied repertoire of mathematical constructions, and let $\mathcal R_{\mathcal L}(O)$ denote the valid repairs expressible under its declared terms.

- **R1:** Exhibit an element of $\mathcal R_{\mathcal L}(O)$.
- **R2:** When $\mathcal R_{\mathcal L}(O)$ is certified empty, admit a lawful extension $\mathcal L'$ and exhibit a repair in $\mathcal R_{\mathcal L'}(O)$.

This is a proposed reformulation of the original rules, not a proof of their foundational necessity. The distinction is mathematical availability, not geometric size. A previously admitted construction can enlarge a carrier; a newly admitted operation can act on an unchanged carrier. Lawful forgetting can itself be an R1 repair if it satisfies the declared preservation and resolution conditions.

Write $A$ for the proposition that an old repair exists and $B$ for the proposition that a lawful extension with a repair exists. The historical forcing claim has the shape

$$
A\lor(\neg A\land B).
$$

Even where $A$ is decidable, $A\lor\neg A$ does not supply $B$. With decidability of $A$, the forcing claim is equivalent to $\neg A\Rightarrow B$; constructively, the latter implication alone does not generally supply the disjunction without a decision on $A$.

The substantive obligation is therefore extension existence, not the logical partition into repair and nonrepair. The original P7 result must be read under its actual hypotheses, including any supplied extension-proposal evidence. Existence of an extension proposal is weaker than existence of a successful extension, and existence is weaker than executable selection.

An exhaustive classification relative to $\mathcal L$ is not a proof that no finer or alternative classification exists. Budget exhaustion is not proof that $\mathcal R_{\mathcal L}(O)$ is empty.

## 6. The anomalon and passive refusal

The old note's useful intuition is that an unresolved residual is not itself another productive rule. Preserve the distinction between certified nonexistence of a repair, incomplete investigation, budget exhaustion, absence of a licensed extension, and a mathematical residual.

For an admitted additive cochain complex $C^0\xrightarrow{d_0}C^1\xrightarrow{d_1}C^2$ with $d_1d_0=0$, set

$$
Q^1=C^1/\operatorname{im}d_0,\qquad \bar d_1([u])=d_1u.
$$

A nonzero class $[u]\in\ker\bar d_1$ is a closed, non-exact residual. This is a precise cohomological instance of the anomalon intuition. An unsuccessful investigation does not imply that such a class exists, and a general refusal is not a cofiber.

For the special repair problem $A\phi=\sigma$ over $\mathbb F_2$, the absence of a solution is equivalent to the existence of a dual witness

$$
y^\top A=0,\qquad y^\top\sigma=1.
$$

This is the finite-field image-membership obstruction, not the ordinary real-inequality Farkas lemma. It illustrates certified exhaustion within a specific response language, without supplying an extension beyond it.

## 7. Ascent, compression and ordering

Strict report refinement induces an order on equality kernels without requiring physical time. It need not induce a unique linear order.

For example, on the supplied four cases $\{0,1\}^2$, start with the constant report. Admitting the first coordinate or the second coordinate gives two incomparable refinements. Their joint report admits both distinctions. Either refinement can precede the other on a path to the joint presentation, provided the relevant constructions are licensed.

This supports a limited mathematical version of the Barbour question: narratives can be paths through a partially ordered family of presentations rather than a supplied global linear ordering. It neither derives physical time nor establishes the necessity of the historical thirteen-station passage sequence.

The UROS hypothesis can now be expressed more sharply: ascent makes previously inexpressible repairs available; retrospective compression uses newly available mathematics to identify redundant earlier constructions while preserving their required distinctions. Neither property follows merely from an increase in carrier size or from repeated successful repairs.

## 8. Remaining obligations

1. **Extension existence.** Find the weakest explicit hypotheses under which certified exhaustion of an admitted response language forces a lawful extension with a successful repair. Preserve countermodels when these hypotheses fail.
2. **Necessity and minimality.** Determine whether R1/R2 form an essential decomposition or a classification relative to a chosen language. Recover and reconcile `pdnf.horn_axiom_lattice_classification` (S9), including the historical A1–A5 primitive-difference alternatives, before asserting uniqueness at higher categorical levels.
3. **Ordering.** Determine which passage dependencies are forced, which are incomparable, and which were imposed by the historical construction. Do not assume that reachability implies a unique narrative.

The proposed connection to $P$ versus $NP$ remains speculative. It would require a defined computational problem, encoding, resource measure and complexity proof; proposal, verification, authorization and refusal are not themselves complexity classes. Repeated execution of a 100-step loop cannot establish the necessity of its governing rules.

**Integration:** Reuse the existing ANA-001 certified-step and renewal calculus, ANA-002/003 passage and horizon mathematics, Aleph report factorization and ANA-110 primitive axiomatics. The note is deliberately independent of its eventual paper or experiment location. It does not propose a new subsystem.

**Evidence and provenance:** Consolidated from the historical *Why Only Two Rules?* note and its two subsequent reviews supplied together on 2026-12-15. The finite counterexamples and kernel argument are mathematical deductions in this note. The P4/P5/P7, S9 and A1–A5 references are historical, not fresh verification receipts. No Lean compilation or current repository-wide ownership audit was performed.
