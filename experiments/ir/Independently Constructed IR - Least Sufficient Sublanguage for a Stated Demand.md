# Independently Constructed IR - Least Sufficient Sublanguage for a Stated Demand

## Where I would redirect the research

Instead of asking: what structure can an IR forget?

We should ask:

- Given an existing, independently constructed IR, can we mechanically discover its least sufficient sublanguage for a stated demand, without importing additional mathematical structure into the object language?

## Master research prompt

### 1. Research objective

Answer the following question:

**Given an existing, independently constructed intermediate representation (IR), how can we mechanically discover its least sufficient sublanguage for a stated demand without importing additional mathematical structure into the object language?**

You are supplied with previous research and Lean implementations concerning witnessed distinction, Lift, Forget, projection obstruction, observational kernels, residuals, finite futures, local cuts, transport and Aleph IR.

Treat these materials as existing research infrastructure.

Do not reconstruct mathematics from primitive distinction again. Do not repeat the foundational underdetermination investigation. Do not design another universal algebra, IR architecture or foundational language.

The direction of this investigation is elimination, not admission.

Start with structure already present. Determine what can be removed, what must remain, and what constitutes a certificate of either decision.

### 2. Initial data

The input consists of:

- An independently constructed IR, denoted \(I\).
- Its existing grammar and operational semantics.
- Its existing well-formedness and validity contracts.
- A stated demand \(D\).
- A declared class of admissible inputs and contexts.
- A declared class of permitted structural eliminations.

Nothing else is initially admitted into the object language.

In particular, do not introduce new object-level:

- constructors;
- equations;
- relations;
- types;
- composition laws;
- identities;
- quotients;
- algebraic operations;
- observation channels;
- residual carriers.

Lean and ordinary mathematics may be used in the metalanguage to describe, execute and certify the investigation.

The metalanguage must not become an undeclared extension of the object language.

### 3. Define the actual minimization problem

Distinguish at least four potentially different problems:

1. Minimization of the constructor signature.
2. Minimization of the expressible language.
3. Minimization of the information required to satisfy the demand.
4. Minimization of the representation or computational cost.

These are not presumed equivalent.

Define an admissible candidate sublanguage \(S\) of \(I\).

Determine whether admissibility requires:

- syntactic closure;
- preservation of well-formedness;
- closure under existing operational semantics;
- preservation of the stated observations;
- translation of eliminated expressions;
- preservation under admitted contexts.

Each requirement must be justified by the demand or explicitly identified as an independent restriction on the search.

Define a decidable finite instance of the sufficiency predicate:

\[
\operatorname{Sufficient}(I,S,D).
\]

The definition must prevent vacuous success through deletion of difficult inputs, weakening the demand, changing the semantics or hiding eliminated information elsewhere.

The original IR and demand remain fixed throughout the experiment.

### 4. Distinguish least, minimal and minimum-cost

Investigate the family

\[
\mathcal A_D(I)
=

\{S:\operatorname{Admissible}(I,S)
\land\operatorname{Sufficient}(I,S,D)\}.
\]

The notation is metalanguage only.

Under a declared comparison order, distinguish:

**Least:**

\[
S_*\in \mathcal A_D(I)
\quad\land\quad
\forall S\in\mathcal A_D(I),\ S_*\preceq S.
\]

**Minimal:**

\[
S_*\in\mathcal A_D(I)
\quad\land\quad
\nexists S\in\mathcal A_D(I),\ S\prec S_*.
\]

**Minimum-cost:**

\[
S_*\in\mathcal A_D(I)
\quad\land\quad
\forall S\in\mathcal A_D(I),
c(S_*)\leq c(S).
\]

Do not identify these notions without proof.

Determine:

- whether sufficient sublanguages are upward closed;
- whether intersections of sufficient sublanguages remain sufficient;
- whether a least sufficient sublanguage exists;
- whether multiple incomparable minimal sublanguages can exist;
- whether the comparison order itself depends on independently admitted translation rules.

Construct the smallest useful finite countermodels for failed properties.

If a least sufficient sublanguage does not exist, return the family of minimal sufficient sublanguages, or a certified finite representation of that family.

Do not impose uniqueness by arbitrary ordering or tie-breaking.

### 5. Projection obstruction as an elimination certificate

Use the existing projection obstruction machinery as a candidate foundation for deciding whether structure can be forgotten.

For each candidate elimination, construct an explicit forgetting operation \(F\), when one is appropriate.

Investigate whether the demand factors through the retained representation.

For the restricted case of functional observations and functional forgetting, the candidate condition is:

\[
F(x)=F(y)\implies D(x)=D(y).
\]

A failure certificate is:

\[
F(x)=F(y)
\quad\land\quad
D(x)\neq D(y).
\]

This certificate identifies a distinction destroyed by forgetting that remains necessary for the demand.

Do not assume that this functional formulation covers every supplied IR.

Where the original IR has partial, relational, contextual or nondeterministic semantics, formulate the appropriate preservation contract using its existing semantics.

Distinguish:

- failure of a particular forgetting map;
- failure of a particular translation;
- insufficiency of an entire candidate sublanguage;
- necessity of a particular constructor across every admissible sufficient sublanguage.

A counterexample to one translation is not automatically a proof of structural necessity.

### 6. Prevent hidden structure

An elimination is invalid if it merely moves the eliminated structure into:

- a translation function;
- a Lean type index;
- an auxiliary lookup table;
- an external evaluator;
- a hidden global state;
- a certificate payload used during object execution;
- an undeclared residual;
- a renamed constructor with equivalent expressive power.

Separate the discovery algorithm, the certificate checker and the resulting object-language program.

The discovery algorithm may use rich metalanguage mathematics.

The resulting object-language program must use only the retained admissible structure.

If a residual is required, determine whether it already exists in the original IR.

If it does not, the result is a proposed extension, not a successful elimination.

A proof that an eliminated constructor can be simulated must exhibit the simulation entirely within the retained language.

### 7. Mechanical discovery

Construct an executable reference algorithm that accepts an IR, a demand and an admissible finite search specification.

The algorithm must discover sufficient sublanguages without being supplied with the answer.

Begin with the simplest complete finite search.

Only after establishing its correctness investigate whether the search can be improved using:

- counterexample-guided elimination;
- dependency analysis;
- observational kernels;
- finite saturation;
- existing normal-form machinery;
- obstruction certificates.

These are candidate metalanguage mechanisms, not mandatory object-level admissions.

For each candidate sublanguage, return one of:

```text
SUFFICIENT
INSUFFICIENT
UNRESOLVED
```

`SUFFICIENT` requires a preservation certificate.

`INSUFFICIENT` requires a valid obstruction certificate covering the stated candidate class.

`UNRESOLVED` must remain unresolved.

Failure to find a translation within a resource budget is not proof that no translation exists.

Prove termination, soundness and completeness for the declared finite fragment wherever possible.

If the unrestricted problem is undecidable, prove the relevant restricted impossibility result rather than claiming a universal minimization algorithm.

### 8. Structural necessity

For each existing constructor \(k\), investigate the following classification:

```text
INDISPENSABLE
ELIMINABLE
ALTERNATIVE
UNRESOLVED
```

An indispensable constructor belongs to every admissible sufficient sublanguage.

An eliminable constructor belongs to no inclusion-minimal sufficient sublanguage.

An alternative constructor belongs to some, but not all, inclusion-minimal sufficient sublanguages.

An unresolved constructor lacks sufficient evidence for classification.

These definitions are conditional on the fixed demand, search class and comparison order.

Determine whether the intersection of all sufficient signatures identifies indispensable constructors without itself forming a sufficient signature.

If so, exhibit the distinction between the indispensable core and a complete sufficient language.

### 9. Demand-relative structural discovery

After completing the single-demand problem, investigate two demands \(D_1\) and \(D_2\).

Determine how their minimal sufficient sublanguages change when the demands are combined or restricted.

In particular, investigate whether:

\[
\operatorname{Min}(I,D_1\land D_2)
\]

can be recovered from the minimal sublanguages of the individual demands.

Do not assume that taking their union or intersection is correct.

Construct finite examples of:

- shared structural necessity;
- alternative realizations;
- independent demands;
- incompatible elimination choices;
- joint demands requiring a larger sufficient language.

Keep the analysis finite and demand-relative.

Do not introduce a completed universe of all possible future demands.

### 10. Apply the construction to the supplied Aleph material

Inspect the supplied Lean files and identify the smallest existing IR fragment suitable for a nontrivial elimination experiment.

Reuse existing definitions and theorems wherever possible.

Do not reproduce the entire Aleph development.

Select three existing, independently justified demands that exercise genuinely different preservation contracts.

For each experiment, report:

| Field | Required result |
| --- | --- |
| Original IR | Exact existing fragment |
| Demand | Exact preservation contract |
| Candidate class | Permitted eliminations and translations |
| Original signature | Existing constructors |
| Retained signature | Discovered sufficient sublanguage |
| Eliminated structure | Certified removable constructors |
| Necessary structure | Certified indispensable constructors |
| Alternatives | Incomparable minimal realizations |
| Obstruction | Explicit finite failure certificate |
| Sufficiency | Explicit preservation certificate |
| Minimality | Exact theorem and scope |
| Hidden structure | Audit of the resulting language |

At least one experiment must demonstrate successful elimination.

At least one must demonstrate a genuine obstruction to elimination.

At least one must investigate whether a least sufficient sublanguage fails to exist.

Do not manufacture a negative result if the selected fragment has a least sufficient sublanguage.

### 11. Mandatory Lean deliverable

Produce one compact Lean 4 file:

```text
DemandRelativeElimination.lean
```

Formalize the strongest nontrivial finite result established by the investigation.

The file should contain, where supported:

- a finite existing signature;
- candidate sublanguages;
- admissibility;
- demand sufficiency;
- an executable finite search;
- preservation certificates;
- obstruction certificates;
- soundness of the certificate checker;
- correctness of the discovery algorithm;
- least or minimal sufficient sublanguage theorems;
- a finite nonuniqueness countermodel.

Reuse supplied Aleph definitions when they provide the required contracts.

Do not create a new framework merely to avoid working with existing definitions.

Requirements:

- No `sorry`.
- No `admit`.
- No new axioms.
- No `unsafe`.
- No `native_decide`.
- No floating-point evidence.
- No unreported classical assumptions.
- No claims of successful compilation without actual compilation.
- Include `#print axioms` for the principal theorems.

If Lean execution is unavailable, explicitly mark the file as uncompiled.

### 12. Research discipline

Label every principal result:

```text
PROVED
CHECKED
ASSUMED
CONJECTURE
OPEN
```

Do not return a literature survey.

Do not return an architectural roadmap.

Do not initiate another foundational reconstruction.

Do not introduce category theory, semirings, lattices, information theory, homology or other mathematical machinery merely because it might provide convenient terminology.

Such mathematics may be used in the metalanguage when it contributes a specific theorem or executable improvement.

No corresponding object-level structure is thereby admitted.

Prefer the smallest finite construction that settles the question.

### 13. Required final answer

Return exactly these six sections:

1. **Existence:** Does a least sufficient sublanguage exist, and under what hypotheses?
2. **Discovery:** What executable algorithm discovers it or its minimal alternatives?
3. **Certificates:** How are sufficiency, insufficiency and minimality independently verified?
4. **Countermodels:** What prevents stronger claims?
5. **Aleph experiment:** What existing structure was mechanically eliminated, retained or classified as alternative?
6. **Lean:** The compact formal development and its verification status.

The central acceptance test is not whether you can propose a smaller IR.

It is whether you can start with an independently constructed IR and mechanically discover, with independently checkable certificates, which of its existing structures a stated demand actually requires.

If the strongest possible result is negative, return that negative result and the strongest verified restricted algorithm.

**Discover necessity. Certify forgetting. Admit nothing new.**

## Responses

## 1. Existence:

**Status: PROVED for the finite total deterministic fragment below; the Aleph-specific assertion is OPEN because the supplied Aleph files were not available.**

### 1.1 Actual minimization problems

Let an IR be fixed as $I=(\Sigma,\mathrm{Expr}_I,\mathrm{Val}_I,\rightsquigarrow_I,\mathrm{Obs}_I,A_I,C_I)$, with fixed demand $D$. Four different optimization targets must be kept separate:

1. **Constructor-signature minimization:** minimize $S\subseteq\Sigma$ subject to admissibility and demand sufficiency.
2. **Expressible-language minimization:** minimize the set of demand-relevant behaviours denoted by $S$, not the concrete symbols in $S$.
3. **Information minimization:** minimize the observational quotient or kernel that the demand actually requires.
4. **Representation-cost minimization:** minimize term length, state count, translation length, runtime, or another declared cost $c(S)$.

They are not equivalent. In the finite model below, $\{c,a\}$ and $\{c,b\}$ are distinct constructor signatures but can represent the same demand-relevant behaviour; the demand itself requires only one Boolean output; and minimum-size signatures need not form a unique least element.

### 1.2 Admissible sublanguages and sufficiency

A candidate is a subset $S\subseteq\Sigma$. In the finite total deterministic fragment, all subsets are admissible because there are no typing dependencies and every constructor is total. In general, admissibility must additionally satisfy any declared well-formedness dependency closure; that is an independent restriction on the search, not part of demand preservation.

Syntactic closure is automatic when the sublanguage is generated by $S$. Preservation of the existing operational semantics is not imposed as a closure condition on candidate syntax; it is the contract verified through a translation. Preservation under admitted contexts is part of the demand contract.

For a deterministic finite fragment, define a homomorphic translation $\rho:\Sigma\to S^*$ and its extension $\rho^*:\Sigma^*\to S^*$. The sufficiency predicate is

$$
\mathrm{Suff}_I(S,D)
\iff
\exists \rho:\Sigma\to S^*
\quad
\forall x\in A_I,\ \forall w\in\Sigma^*,
\quad
D_I(\llbracket w\rrbracket x)
=
D_I(\llbracket \rho^*(w)\rrbracket x).
\tag{1}
$$

For partial, relational, contextual, or nondeterministic IRs the functional equality is replaced by equality of the set of possible demanded observations under the existing semantics:

$$
\mathrm{ObsSet}_I(x,w)=\mathrm{ObsSet}_I\!\left(x,\rho^*(w)\right).
$$

In the functional special case, with forgetting map $F$ and demand $D$, this reduces to

$$
F(x)=F(y)\implies D(x)=D(y),
\tag{2}
$$

whose failure certificate is a pair $x,y$ with $F(x)=F(y)$ and $D(x)\ne D(y)$.

This formulation blocks vacuous success: $A_I$, $D$, the original operational semantics, and the original input language stay fixed; $\rho$ must be a syntax homomorphism into $S^*$; and equality is checked on every admitted input and every suffix context.

### 1.3 Least, minimal, and minimum-cost

Let

$$
\mathcal A_D(I)=\{S\subseteq\Sigma:\operatorname{Adm}(I,S)\land\operatorname{Suff}_I(S,D)\}.
$$

This is metalanguage notation only. Under subset inclusion $\preceq\,=\subseteq$:

- **Least:** $S_*\in\mathcal A_D(I)$ and $S_*\subseteq S$ for every $S\in\mathcal A_D(I)$.
- **Minimal:** $S_*\in\mathcal A_D(I)$ and no $S\in\mathcal A_D(I)$ satisfies $S\subsetneq S_*$.
- **Minimum-cost:** $c(S_*)\le c(S)$ for every $S\in\mathcal A_D(I)$.

The following facts hold for the finite deterministic fragment:

1. **Sufficiency is upward closed.** If $\rho:\Sigma\to S^*$ satisfies (1), the same $\rho$ maps into $T^*$ for every $T\supseteq S$. No extra object structure is imported.
2. **Intersections need not be sufficient.** Two translations can use incompatible alternatives.
3. **A least sufficient sublanguage exists exactly when** the intersection $C=\bigcap\mathcal A_D(I)$ is itself admissible and sufficient. When it exists it is unique; when it does not, one must return the inclusion-minimal members.
4. **Multiple incomparable minimal sublanguages can exist.**
5. **Minimum-cost does not imply least.** If two incomparable alternatives have the same cost, both are minimum-cost but neither is least.
6. **The comparison order is translation-dependent.** Under syntactic inclusion, two alternative constructors that differ on an unobservable state are incomparable. Under semantic inclusion after quotienting by reachable demand behaviours, they may collapse to one class and a least semantic realization can appear.

In general the intersection of all admissible sufficient signatures is admissible (if admissibility is intersection-closed), but need not be sufficient. It isolates the indispensable constructors without itself providing a complete sufficient language.

### 1.4 Result for the concrete finite model

The model is

$$
\Sigma=\{c,a,b,r\},\qquad
X=\{0,1,2,3,4\},\qquad
A=\{0,1\},
$$

with $D(x)=\mathrm{true}\iff x=3$, and constructors:

$$
\begin{array}{c|ccccc}
 &0&1&2&3&4\\ \hline
c&3&2&2&3&4\\
a&0&1&3&3&4\\
b&0&1&3&3&0\\
r&0&1&2&3&4
\end{array}
\tag{3}
$$

Here $r$ is the identity, $a$ and $b$ agree on every state reachable from $A$ but differ on the dead state $4$, and $c$ is the only constructor which moves the admitted input $0$ to the goal.

**Main theorem (PROVED in the metalanguage; Lean listing uncompiled).**

$$
\operatorname{Min}(E,D)
=
\bigl\{\{c,a\},\{c,b\}\bigr\}.
\tag{4}
$$

Consequently:

- No least admissible sufficient sublanguage exists.
- The intersection of all sufficient signatures is $\{c\}$, which is admissible but **not sufficient**.
- $r$ belongs to no minimal sufficient signature: **ELIMINABLE**.
- $c$ belongs to every sufficient signature: **INDISPENSABLE**.
- $a$ and $b$ each belong to some but not all minimal signatures: **ALTERNATIVE**.

The same conclusions hold under inclusion, while under the coarser semantic preorder that identifies $a$ with $b$ on reachable states there is a unique least semantic realization. This is the required demonstration that the comparison order depends on admitted translation/equivalence rules.

---

## 2. Discovery:

**Status: PROVED for finite total deterministic IRs; OPEN for unrestricted general IRs.**

### 2.1 Complete finite search

For a finite deterministic IR with finite state set $X$, finite signature $\Sigma$, total transition functions, finite admitted inputs $A$, and finite observation set $O$:

1. For each candidate $S\subseteq\Sigma$ satisfying admissibility:
2. Generate the finite transformation monoid $M_S$ on $X$ generated by the transformations of the constructors in $S$.
3. Enumerate all assignments
   $$
   \theta:\Sigma\to M_S.
   $$
   These represent all homomorphisms $\Sigma^*\to M_S$ up to word equivalence; no length bound is needed because $M_S$ is finite.
4. For each $\theta$, run product reachability on $X\times X$ starting from $\{(x,x):x\in A\}$, with edge
   $$
   (x,y)\xrightarrow{k}\bigl(k(x),\,\theta(k)(y)\bigr).
   $$
5. Reject if any reachable pair $(x,y)$ has $D(x)\ne D(y)$. Otherwise accept with certificate $\theta$ plus the finite reachable-pair invariant.

Exhausting all assignments decides $\mathrm{Suff}(S,D)$ for the finite fragment. The algorithm terminates because every search space is finite:

$$
2^{|\Sigma|}\cdot |M_S|^{|\Sigma|}\cdot 2^{|X|^2}.
$$

**Soundness and completeness.** If the product search accepts, induction on the word $w$ gives $D(w(x))=D(\theta^*(w)(x))$ for all admitted $x$. If it rejects, a reachable path gives an explicit word $w$ and input $x$ with unequal demanded observations. Exhausting all $\theta$ therefore settles every candidate in the declared finite fragment.

### 2.2 Reference discovery loop

```text
Discover(I,D,SearchSpec):
  for S in EnumerateCandidates(I,SearchSpec):
    if not Admissible(I,S): continue
    for rho in EnumerateTranslations(I,S,SearchSpec):
      if CheckSuff(original=I, rho=rho, demand=D):
        emit SUFFICIENT(S, rho, PreservationCertificate)
    if UniversalObstruction(I,S,D) found:
      emit INSUFFICIENT(S, ObstructionCertificate)
    else if SearchSpec.exhaustive_finite:
      emit INSUFFICIENT(S, FiniteExhaustionCertificate)
    else:
      emit UNRESOLVED(S)
```

The three outputs mean:

- `SUFFICIENT` requires a checked preservation certificate.
- `INSUFFICIENT` requires an obstruction certificate covering the declared candidate class, or a complete finite exhaustion certificate.
- `UNRESOLVED` remains unresolved; a failed search within a budget is never reported as impossibility.

For arbitrary partial, relational, nondeterministic, or context-dependent IRs, no universal termination claim is made. The unrestricted problem is **OPEN** here; only the finite deterministic fragment has the proved termination/completeness result above.

### 2.3 Improvements that do not change the object language

Counterexample-guided elimination, dependency closure, observational kernels, finite saturation, normal-form machinery, and obstruction certificates may all be used in the metalanguage. They can only speed up the search; they do not admit any new object constructor, equation, relation, quotient, or residual.

For the concrete model (3), the search is replaced by two universal obstruction arguments and two explicit preservation certificates, so no enumeration of all translation words is needed.

---

## 3. Certificates:

**Status: PROVED for the deterministic fragment; the relational formulation is a contract schema, not a Lean-checked theorem here.**

### 3.1 Sufficiency certificate

A **functional-preservation certificate** is a pair $(\rho,R)$ where:

- $\rho:\Sigma\to S^*$ has support contained in $S$;
- $R\subseteq X\times X$ is a finite relation;
- $(x,x)\in R$ for every admitted input $x$;
- $R$ is closed under every constructor:
  $$
  (x,y)\in R\implies
  \bigl(k(x),\,\llbracket\rho(k)\rrbracket(y)\bigr)\in R;
  $$
- $(x,y)\in R\implies D(x)=D(y)$.

Then induction on $w\in\Sigma^*$ proves

$$
D(\llbracket w\rrbracket(x))=D(\llbracket\rho^*(w)\rrbracket(x)).
$$

This is the certificate checked in the Lean structure `Safe`.

A **relational/nondeterministic certificate** replaces the last two clauses by preservation and reflection of the possible demanded observation sets:

$$
(x,y)\in R\implies
\mathrm{ObsSet}_I(x,w)=\mathrm{ObsSet}_I(y,\rho^*(w))
\quad\text{for every }w,
$$

or equivalently by a finite bisimulation-like invariant closed under the relational transition rules. A mere simulation in one direction is insufficient unless the demand is explicitly one-sided, for example a may-observation predicate.

### 3.2 Insufficiency certificates

Three kinds are used.

**(a) Pair obstruction.** There exist admitted inputs $x,y$ and a constructor/word $w$ such that:

$$
\forall v\in S^*,\quad
D(\llbracket v\rrbracket(x))=D(\llbracket v\rrbracket(y)),
\tag{5}
$$

but

$$
D(\llbracket w\rrbracket(x))\ne D(\llbracket w\rrbracket(y)).
\tag{6}
$$

Indeed, if $\rho$ were sufficient, then $\rho^*(w)\in S^*$ would satisfy (5), while sufficiency from $x$ and $y$ would imply (6)'s two values equal—contradiction. This is the operational form of the projection obstruction: the forgetting induced by $S$ collapses two inputs while the original demand still distinguishes them.

**(b) Reachability obstruction.** There exist an admitted input $x$, a demand value $d$, and an original word $w$ such that:

$$
\forall v\in S^*,\quad D(\llbracket v\rrbracket(x))=d,
\qquad
D(\llbracket w\rrbracket(x))\ne d.
\tag{7}
$$

Since every translated word $\rho^*(w)$ is an $S$-word, no translation into $S$ can be sufficient. The universal clause can be certified by a finite set $R$ containing $x$, closed under all $S$-constructors, on which $D$ is constantly $d$.

**(c) Finite-exhaustion obstruction.** In a declared bounded or finite translation class, list every candidate translation $\rho$ together with a concrete counterexample $(x,w)$ satisfying

$$
D(\llbracket w\rrbracket(x))\ne
D(\llbracket\rho^*(w)\rrbracket(x)).
$$

This certifies insufficiency only for that declared candidate class, not for arbitrary translations.

### 3.3 Minimality certificate

To certify that $S$ is inclusion-minimal, provide:

1. a sufficiency certificate for $S$;
2. for every $k\in S$, an insufficiency certificate for $S\setminus\{k\}$, covering the declared translation class.

To certify that $k$ is structurally indispensable, it suffices to prove insufficiency for the maximal admissible candidate omitting $k$; every subset omitting $k$ is then insufficient. This is how $c$ is certified indispensable in (3): the obstruction for $\{a,b,r\}$ covers every $c$-free candidate.

### 3.4 What is and is not certified

The hierarchy matters:

- A counterexample to one particular $\rho$ only refutes that translation.
- A pair/reachability obstruction refutes the whole candidate sublanguage for all homomorphic translations.
- A maximal-omission obstruction refutes every candidate sublanguage omitting that constructor.
- A finite-exhaustion certificate refutes only the declared finite translation class.

The checker is separate from the discovery search. It validates a supplied finite certificate; it does not assume the search's answer.

---

## 4. Countermodels:

**Status: CHECKED finite countermodels; each is a small machine satisfying the stated failure.**

| Countermodel | Construction | Failed stronger claim |
|---|---|---|
| **Tiny intersection failure / no least** | States $\{0,1\}$, admitted input $0$, $D(1)=\mathrm T,D(0)=\mathrm F$; constructors $p,q$ both send $0$ to $1$ and $1$ to $1$. | $\{p\}$ and $\{q\}$ are sufficient; $\{p\}\cap\{q\}=\varnothing$ is not. No least; two incomparable minimal sufficient sublanguages. |
| **Upward closure depends on admissibility** | Same machine, but admissible family declared to be only $\{\{p\},\{q\}\}$. | $\{p\}$ is sufficient but no admissible proper superset checks upward closure. Upward closure holds under signature inclusion only among admissible supersets; an arbitrary non-upward admissible family destroys it. |
| **Pair obstruction is not reducible to single-state reachability** | States $x,y,z,d$; $D(z)=\mathrm T$, all other states false; admitted inputs $x,y$; $p$ sends both $x,y$ to $d$ and fixes $z,d$; $k$ sends $x$ to $z$, $y$ to $d$, $z$ to $z$, $d$ to $d$. | Under $S=\{p\}$, every $S$-word gives the same observation from $x$ and $y$, but word $k$ distinguishes them. No translation of $k$ into $S^*$ can be uniform across the two admitted inputs. |
| **Minimum-cost without least** | Tiny machine with $p,q$ as above; assign $c(\{p\})=c(\{q\})$. | Both singleton signatures are minimum-cost; neither is least. A tie-break would manufacture uniqueness not present in the data. |
| **Cost changing the answer** | Same machine, assign $c(\{p\})=1$, $c(\{q\})=2$. | There is now a unique minimum-cost candidate $\{p\}$, but still no least sufficient sublanguage under inclusion. Hence minimum-cost and least are distinct. |
| **Main nonuniqueness model** | Model (3): $\{c,a\}$ and $\{c,b\}$ sufficient, $\{c\}$ insufficient. | Intersection of sufficient signatures is not sufficient; indispensable core $\{c\}$ is strictly smaller than every complete sufficient language. |
| **Exact-state obstruction** | Same model with $A=X$ and demand $D_{\mathrm{state}}(x,w)=\llbracket w\rrbracket x$ (identity observation). | Omitting $b$ cannot reproduce $b(4)=0$; omitting $a$ cannot simultaneously fix $4$ and send $2$ to $3$. Under this stronger contract both $a$ and $b$ are necessary, showing that the answer depends on the preservation contract even with the same IR. |

These are sufficient to prevent the unsupported claims “unique answer”, “intersection of sufficient sublanguages is sufficient”, “one failed translation proves necessity”, and “minimum-cost gives a least element”.

---

## 5. Aleph experiment:

**Material status: ASSUMED/OPEN.** The actual Aleph Lean files named in the brief were not present in this interface, and no matching public source for that specific development was retrievable. I therefore do not invent constructor or theorem names from Aleph. All Aleph-specific reuse claims are **UNRESOLVED**. The three experiments below are on the explicit finite IR fragment (3), which is the fragment formalized in Section 6; they instantiate exactly the certificate and elimination method that must be applied to the supplied Aleph fragment once its files are available.

### Experiment A: terminal functional demand

| Field | Result |
|---|---|
| Original IR | Finite fragment $E$ with signature $\{c,a,b,r\}$, states $\{0,\dots,4\}$, table (3) |
| Demand | $D_1$: for every $x\in\{0,1\}$ and every word $w$, preserve whether the final state is $3$ |
| Candidate class | All signature subsets $S\subseteq\{c,a,b,r\}$; homomorphic translations $\rho:\Sigma\to S^*$ |
| Original signature | $\{c,a,b,r\}$ |
| Retained signatures | $\{c,a\}$ and $\{c,b\}$ |
| Eliminated structure | $r$ from every minimal signature; $b$ from the first alternative; $a$ from the second |
| Necessary structure | $c$ |
| Alternatives | $\{c,a\}$ and $\{c,b\}$, incomparable under inclusion |
| Obstruction | If $c\notin S$, every $S$-word fixes input $0$ and gives false, while word $c$ gives true. If $c\in S$ but $a,b\notin S$, every $S$-word from input $1$ stays in $\{1,2\}$ and gives false, while word $ca$ gives true. |
| Sufficiency | $\rho_A(c)=c,\rho_A(a)=a,\rho_A(b)=a,\rho_A(r)=\varepsilon$ with invariant $R=\{(x,x):x\ne4\}$; similarly $\rho_B(c)=c,\rho_B(a)=b,\rho_B(b)=b,\rho_B(r)=\varepsilon$ |
| Minimality | Every sufficient signature contains $c$ and at least one of $a,b$, hence contains $\{c,a\}$ or $\{c,b\}$; both are sufficient. Section 6 theorem `minimal_family`. |
| Hidden structure | The translation expands each source word to a word over the retained signature at compile time. No runtime table, state, residual, evaluator payload, or Lean index is used. |
| Outcome | **Successful elimination** of $r$ and of the unused alternative in each branch; **no least** sufficient signature. |

### Experiment B: exact-state preservation on all states

| Field | Result |
|---|---|
| Original IR | Same fragment $E$ |
| Demand | $D_2$: for every $x\in X$ and every word $w$, preserve the exact final state, not only the Boolean observation |
| Candidate class | Same admissibility and homomorphic translations |
| Original signature | $\{c,a,b,r\}$ |
| Retained signature | $\{c,a,b\}$ |
| Eliminated structure | $r$ only |
| Necessary structure | $c,a,b$ |
| Alternatives | None |
| Obstruction | Omitting $b$: $b(4)=0$, while every word over $\{c,a,r\}$ from $4$ returns to $4$. Omitting $a$ while retaining $b$: to match $a(4)=4$, a translation word for $a$ cannot contain $b$; with only $c,r$ it cannot move $2$ to its required image $3$. |
| Sufficiency | Identity translation on $c,a,b$, with $r\mapsto\varepsilon$; exact equality follows because $r$ is the identity |
| Minimality | Unique inclusion-minimal sufficient signature $\{c,a,b\}$; least exists |
| Hidden structure | None; the obstruction is checked on the existing state carrier |
| Outcome | **Genuine obstruction** to eliminating $a$ or $b$; strengthening the contract changes alternatives into indispensable structure. |

### Experiment C: restricted input class

| Field | Result |
|---|---|
| Original IR | Same fragment $E$ |
| Demand | $D_3$: preserve final attainment of state $3$ only for admitted input $0$, not for input $1$ |
| Candidate class | Same admissibility and homomorphic translations |
| Original signature | $\{c,a,b,r\}$ |
| Retained signature | $\{c\}$ |
| Eliminated structure | $a,b,r$ |
| Necessary structure | $c$ |
| Alternatives | None |
| Obstruction | Without $c$, every word fixes input $0$ and never reaches $3$, while word $c$ reaches $3$ |
| Sufficiency | $\rho(c)=c$, $\rho(a)=\rho(b)=\rho(r)=\varepsilon$; from input $0$, original and translated words reach $3$ exactly when they contain $c$ |
| Minimality | $\{c\}$ sufficient; $\varnothing$ fails on word $c$; hence least and unique |
| Hidden structure | None |
| Outcome | **Successful elimination** of the whole unused alternative apparatus because the admitted input class no longer exercises it. |

All three tables are **CHECKED** at the finite-model level. Their translation to the actual Aleph fragment remains **OPEN** until the files are supplied. No claim is made that the names `c,a,b,r` occur in Aleph.

---

## 6. Lean:

**Verification status: UNCOMPILED.** No Lean executable was available in this environment, so the file below is explicitly marked uncompiled. It contains no `sorry`, `admit`, new `axiom`, `unsafe`, or `native_decide`. It uses only Lean 4 core (`Init`). The `#print axioms` commands are included but their output is unverified because compilation was not performed.

```lean
/-
DemandRelativeElimination.lean

UNCOMPILED: no Lean 4 executable was available in this environment.
No sorry, no admit, no new axiom, no unsafe, no native_decide.
-/
import Init

namespace DRE

inductive Con : Type where
  | c | a | b | r
  deriving DecidableEq, Repr

inductive St : Type where
  | s0 | s1 | s2 | s3 | s4
  deriving DecidableEq, Repr

open Con St

def obs : St → Bool
  | s3 => true
  | _  => false

def step : Con → St → St
  | c, s0 => s3
  | c, s1 => s2
  | c, s2 => s2
  | c, s3 => s3
  | c, s4 => s4
  | a, s0 => s0
  | a, s1 => s1
  | a, s2 => s3
  | a, s3 => s3
  | a, s4 => s4
  | b, s0 => s0
  | b, s1 => s1
  | b, s2 => s3
  | b, s3 => s3
  | b, s4 => s0
  | r, x  => x

def run (w : List Con) (x : St) : St :=
  w.foldl (fun s k => step k s) x

theorem run_cons (k : Con) (w : List Con) (x : St) :
    run (k :: w) x = run w (step k x) := rfl

theorem run_append (u v : List Con) (x : St) :
    run (u ++ v) x = run v (run u x) := by
  induction u generalizing x with
  | nil => rfl
  | cons k u ih =>
      calc
        run ((k :: u) ++ v) x
            = run (k :: (u ++ v)) x := by rfl
        _   = run (u ++ v) (step k x) := run_cons k (u ++ v) x
        _   = run v (run u (step k x)) := ih (step k x)
        _   = run v (run (k :: u) x) := by rw [run_cons]

def tr (rho : Con → List Con) : List Con → List Con
  | []      => []
  | k :: w  => rho k ++ tr rho w

def Input : St → Prop
  | s0 => True
  | s1 => True
  | _  => False

def Suff (rho : Con → List Con) : Prop :=
  ∀ x, Input x → ∀ w : List Con,
    obs (run w x) = obs (run (tr rho w) x)

def Support (S : List Con) (rho : Con → List Con) : Prop :=
  ∀ k q, q ∈ rho k → q ∈ S

def Valid (S : List Con) : Prop :=
  ∀ q, q ∈ S → q = c ∨ q = a ∨ q = b ∨ q = r

def Sub (S T : List Con) : Prop :=
  ∀ q, q ∈ S → q ∈ T

def SuffFor (S : List Con) : Prop :=
  ∃ rho, Support S rho ∧ Suff rho

structure Safe (rho : Con → List Con) (R : St → St → Prop) : Prop where
  init   : ∀ x, Input x → R x x
  step   : ∀ x y k, R x y → R (step k x) (run (rho k) y)
  obs_eq : ∀ x y, R x y → obs x = obs y

theorem safe_sound_aux (rho : Con → List Con) (R : St → St → Prop)
    (h : Safe rho R) :
    ∀ (w : List Con) (x y : St), R x y →
      obs (run w x) = obs (run (tr rho w) y) := by
  intro w
  induction w with
  | nil =>
      intro x y hxy
      exact h.obs_eq x y hxy
  | cons k w ih =>
      intro x y hxy
      have hstep := h.step x y k hxy
      calc
        obs (run (k :: w) x)
            = obs (run w (step k x)) := by rw [run_cons]
        _   = obs (run (tr rho w) (run (rho k) y)) :=
                ih (step k x) (run (rho k) y) hstep
        _   = obs (run (tr rho (k :: w)) y) := by
                simp [tr, run_append]

theorem safe_sound (rho : Con → List Con) (R : St → St → Prop)
    (h : Safe rho R) (x : St) (hx : Input x) (w : List Con) :
    obs (run w x) = obs (run (tr rho w) x) :=
  safe_sound_aux rho R h w x x (h.init x hx)

def Good (x y : St) : Prop := x = y ∧ x ≠ s4

theorem good_init (x : St) (hx : Input x) : Good x x := by
  cases x <;> simp_all [Input, Good]

theorem good_obs (x y : St) (h : Good x y) : obs x = obs y := by
  rcases h with ⟨rfl, _⟩
  rfl

def rhoA : Con → List Con
  | c => [c]
  | a => [a]
  | b => [a]
  | r => []

def rhoB : Con → List Con
  | c => [c]
  | a => [b]
  | b => [b]
  | r => []

theorem good_step_A (x y : St) (k : Con) :
    Good x y → Good (step k x) (run (rhoA k) y) := by
  intro h
  rcases h with ⟨rfl, hx⟩
  cases k <;> cases x <;> simp_all [Good, step, rhoA, run]

theorem good_step_B (x y : St) (k : Con) :
    Good x y → Good (step k x) (run (rhoB k) y) := by
  intro h
  rcases h with ⟨rfl, hx⟩
  cases k <;> cases x <;> simp_all [Good, step, rhoB, run]

def safeA : Safe rhoA Good :=
  { init := good_init
    step := good_step_A
    obs_eq := good_obs }

def safeB : Safe rhoB Good :=
  { init := good_init
    step := good_step_B
    obs_eq := good_obs }

theorem support_rhoA : Support [c, a] rhoA := by
  intro k q hq
  cases k <;> simp [rhoA] at hq ⊢ <;> simp_all

theorem support_rhoB : Support [c, b] rhoB := by
  intro k q hq
  cases k <;> simp [rhoB] at hq ⊢ <;> simp_all

theorem suff_rhoA : Suff rhoA := by
  intro x hx w
  exact safe_sound rhoA Good safeA x hx w

theorem suff_rhoB : Suff rhoB := by
  intro x hx w
  exact safe_sound rhoB Good safeB x hx w

theorem suffFor_ca : SuffFor [c, a] :=
  ⟨rhoA, support_rhoA, suff_rhoA⟩

theorem suffFor_cb : SuffFor [c, b] :=
  ⟨rhoB, support_rhoB, suff_rhoB⟩

theorem run_ABR_s0 (v : List Con)
    (h : ∀ k, k ∈ v → k = a ∨ k = b ∨ k = r) :
    run v s0 = s0 := by
  induction v with
  | nil => rfl
  | cons k w ih =>
      have hk := h k (by simp)
      have hw : ∀ q, q ∈ w → q = a ∨ q = b ∨ q = r :=
        fun q hq => h q (by simp [hq])
      rw [run_cons]
      have hks : step k s0 = s0 := by
        rcases hk with rfl | hk
        · rfl
        · rcases hk with rfl | hk
          · rfl
          · rcases hk with rfl
            rfl
      rw [hks]
      exact ih hw

theorem run_ABR_s1 (v : List Con)
    (h : ∀ k, k ∈ v → k = a ∨ k = b ∨ k = r) :
    run v s1 = s1 := by
  induction v with
  | nil => rfl
  | cons k w ih =>
      have hk := h k (by simp)
      have hw : ∀ q, q ∈ w → q = a ∨ q = b ∨ q = r :=
        fun q hq => h q (by simp [hq])
      rw [run_cons]
      have hks : step k s1 = s1 := by
        rcases hk with rfl | hk
        · rfl
        · rcases hk with rfl | hk
          · rfl
          · rcases hk with rfl
            rfl
      rw [hks]
      exact ih hw

theorem run_CR_obs_false (v : List Con)
    (h : ∀ k, k ∈ v → k = c ∨ k = r) :
    ∀ x, (x = s1 ∨ x = s2) → obs (run v x) = false := by
  induction v with
  | nil =>
      intro x hx
      rcases hx with rfl | rfl <;> rfl
  | cons k w ih =>
      intro x hx
      have hk := h k (by simp)
      have hw : ∀ q, q ∈ w → q = c ∨ q = r :=
        fun q hq => h q (by simp [hq])
      rw [run_cons]
      rcases hk with rfl | rfl
      · apply ih hw
        rcases hx with rfl | rfl <;> simp [step]
      · apply ih hw
        exact hx

theorem necessary (S : List Con) (rho : Con → List Con)
    (hv : Valid S) (hs : Support S rho) (hsu : Suff rho) :
    c ∈ S ∧ (a ∈ S ∨ b ∈ S) := by
  have hc : c ∈ S := by
    by_cases hc0 : c ∈ S
    · exact hc0
    · exfalso
      have hrho : ∀ q, q ∈ rho c → q = a ∨ q = b ∨ q = r := by
        intro q hq
        have hqS : q ∈ S := hs c q hq
        rcases hv q hqS with h1 | h1 | h1 | h1
        · exact False.elim (hc0 (h1 ▸ hqS))
        · exact Or.inl h1
        · exact Or.inr (Or.inl h1)
        · exact Or.inr (Or.inr h1)
      have h0 := hsu s0 (by simp [Input]) [c]
      have h0' : obs (run (rho c) s0) = true := by
        simpa [tr, run, step, obs] using h0.symm
      have hr0 : run (rho c) s0 = s0 := run_ABR_s0 (rho c) hrho
      rw [hr0] at h0'
      simp [obs] at h0'
  have hab : a ∈ S ∨ b ∈ S := by
    by_cases ha : a ∈ S
    · exact Or.inl ha
    · by_cases hb : b ∈ S
      · exact Or.inr hb
      · exfalso
        have hrho_ca : ∀ q, q ∈ rho c ++ rho a → q = c ∨ q = r := by
          intro q hq
          have hq' : q ∈ rho c ∨ q ∈ rho a := by simpa using hq
          rcases hq' with hq' | hq'
          · have hqS : q ∈ S := hs c q hq'
            rcases hv q hqS with h1 | h1 | h1 | h1
            · exact Or.inl h1
            · exact False.elim (ha (h1 ▸ hqS))
            · exact False.elim (hb (h1 ▸ hqS))
            · exact Or.inr h1
          · have hqS : q ∈ S := hs a q hq'
            rcases hv q hqS with h1 | h1 | h1 | h1
            · exact Or.inl h1
            · exact False.elim (ha (h1 ▸ hqS))
            · exact False.elim (hb (h1 ▸ hqS))
            · exact Or.inr h1
        have hword := hsu s1 (by simp [Input]) [c, a]
        have htr : tr rho [c, a] = rho c ++ rho a := by simp [tr]
        have hfalse : obs (run (rho c ++ rho a) s1) = false :=
          run_CR_obs_false (rho c ++ rho a) hrho_ca s1 (Or.inl rfl)
        have htrue : obs (run [c, a] s1) = true := by decide
        rw [htr, hfalse, htrue] at hword
        exact Bool.noConfusion hword
  exact ⟨hc, hab⟩

theorem minimal_family :
    SuffFor [c, a] ∧ SuffFor [c, b] ∧ ¬ SuffFor [c] ∧
    (∀ S, Valid S → SuffFor S → Sub [c, a] S ∨ Sub [c, b] S) ∧
    (∀ S, Valid S → SuffFor S → c ∈ S ∧ (a ∈ S ∨ b ∈ S)) := by
  refine ⟨suffFor_ca, suffFor_cb, ?_, ?_, ?_⟩
  · intro hc
    rcases hc with ⟨rho, hs, hsu⟩
    have hv : Valid [c] := by
      intro q hq
      simp at hq
      subst q
      exact Or.inl rfl
    have hne := necessary [c] rho hv hs hsu
    rcases hne with ⟨_, hab⟩
    rcases hab with hab | hab
    · have : a = c := by simpa using hab
      cases this
    · have : b = c := by simpa using hab
      cases this
  · intro S hv hS
    rcases hS with ⟨rho, hs, hsu⟩
    rcases necessary S rho hv hs hsu with ⟨hc, hab⟩
    rcases hab with ha | hb
    · left
      intro q hq
      have hq' : q = c ∨ q = a := by simpa using hq
      rcases hq' with rfl | rfl
      · exact hc
      · exact ha
    · right
      intro q hq
      have hq' : q = c ∨ q = b := by simpa using hq
      rcases hq' with rfl | rfl
      · exact hc
      · exact hb
  · intro S hv hS
    rcases hS with ⟨rho, hs, hsu⟩
    exact necessary S rho hv hs hsu

end DRE

#print axioms DRE.safe_sound
#print axioms DRE.necessary
#print axioms DRE.minimal_family
```

**Principal Lean claims (if the file compiles as written).** `safe_sound` proves soundness of the finite invariant certificate for sufficiency. `necessary` proves that every sufficient homomorphic translation must retain $c$ and at least one of $a,b$. `minimal_family` proves that the only inclusion-minimal sufficient sublanguages are $\{c,a\}$ and $\{c,b\}$, that $\{c\}$ is insufficient, and hence that no least sufficient sublanguage exists in this fragment. Because the file is uncompiled, these are reported here as **PROVED on paper / UNCOMPILED Lean**, not as `CHECKED` machine results.

## Implementation report

**Execution status.** No Lean executable was available in this environment. The Lean file below is therefore **UNCOMPILED**; no compilation result or `#print axioms` output is claimed. The mathematical proofs are given below; the Lean file contains the executable mechanism and the independent checkers, but its generic correctness proofs are not machine-checked in this run.

---

## 1. Finite saturation

Let a finite IR be encoded by

```text
n           number of states
ops[k]      transition list of constructor k, k = 0..m-1
admitted    admitted initial states
obs[x]      observed value at state x
allowEmpty  whether the empty expression is admitted
admissible  list of admissible constructor-index lists
```

A metalanguage transformation is a list \(t\) of length \(n\), interpreted by
\(t(x)=t[x]\) for \(x<n\). Composition is

\[
(f\circ g)(x)=f(g(x)).
\]

For candidate signature \(S\), saturation starts with:

- \(id\) and witness \(\varepsilon\), only if `allowEmpty` is true;
- every generator \(k\in S\) with witness the one-letter word \([k]\).

It repeatedly adds \(k\circ t\) with witness \(w\!+\![k]\). The transformation
representation and the composed values never enter the object language; the
witness \(w\) is the object-language expression.

**Termination.** The state set has \(n^n\) unary transformations. Every
nontrivial saturation step adds at least one distinct transformation. After
at most \(n^n\) additions the closure is stable. The executable file uses the
structural fuel bound \(n^n+1\).

**Soundness.** Every stored pair \((t,w)\) satisfies
\(t=\llbracket w\rrbracket_S\) on admitted states. This follows by induction on
the saturation steps.

**Completeness.** Every admitted \(S\)-word has length at most \(n^n\).
Proof: take a shortest witness word. If two prefixes have the same
transformation effect, the intervening segment can be deleted. The only
non-deletable repetition is between the empty prefix and the whole word when
`allowEmpty` is false and the effect is the identity; then all internal prefix
effects are distinct, so the word has length at most \(n^n\).

**Empty expression.** The identity is inserted only when `allowEmpty` is
true. If it is false, a nonempty word whose effect happens to be the identity
is retained with its nonempty witness; it is never replaced by \(\varepsilon\).

---

## 2. Translation discovery

For a candidate \(S\), let \(M_S\) be the saturated transformation table with
witnesses. An effect assignment is a tuple

\[
\rho:\{0,\dots,m-1\}\to M_S.
\]

It is enumerated from \(M_S^m\). For a fixed assignment, product reachability
starts from all \((x,x)\) with \(x\) admitted and follows

\[
(x,y)\xrightarrow{k}\bigl(k(x),\,\rho(k)(y)\bigr).
\]

The assignment is sufficient iff every reachable pair \((x,y)\) satisfies
`obs[x] = obs[y]`.

**Decision theorem for finite total deterministic IRs.** This decides
sufficiency exactly within the declared translation class. If all assignments
are rejected, the product search has supplied, for each assignment, an
admitted input and a finite constructor word yielding unequal observations.
Because every object-language \(S\)-word has an effect in \(M_S\), this covers
all homomorphic translations into \(S^*\). Conversely, an accepted assignment
gives a checked invariant for all words by induction.

`UNRESOLVED` is returned when neither a checked preservation certificate nor
a closed-cover insufficiency certificate has been constructed. Failure within
a search budget is never treated as insufficiency.

---

## 3. Minimal sublanguages without deletion assumptions

The discovery enumerates every signature supplied in `admissible`; it does
not enumerate all subsets and it does not assume downward closure.

For each admissible \(S\), it records either a sufficient certificate or a
closed-cover insufficient certificate.

Then:

- **Sufficient signatures** are those with a verified sufficient certificate.
- **Minimal signatures** are sufficient \(S\) for which no *admissible*
  sufficient \(T\) satisfies \(T\subsetneq S\). Comparison is pairwise over
  the whole admissible family, not only single-constructor deletions.
- **Indispensable core** is the intersection of all sufficient admissible
  signatures.
- **Alternative constructors** occur in some but not all minimal signatures.
- **Eliminable constructors** occur in no minimal signature.
- **Least exists** iff some sufficient admissible \(S\) is a subset of every
  sufficient admissible signature. Equivalently, the core is itself
  admissible and sufficient.

This handles admissible families that are not closed under deletion: a
candidate can have no admissible single-constructor deletion and still fail to
be minimal because a smaller admissible signature obtained by deleting
several constructors is sufficient.

---

## 4. Discovery/certificate separation

The discovery algorithm may compute saturation tables, product closures, and
large counterexample collections. The independent checker does not trust it.

### Sufficiency certificate

A sufficient certificate contains:

- the candidate signature \(S\);
- for every original constructor, an actual word `rhoW[k]` over \(S\);
- a finite pair relation `rel`.

The independent checker verifies:

1. \(S\) is in the original admissible list.
2. Every `rhoW[k]` uses only symbols of \(S\) and satisfies the original
   `allowEmpty` contract.
3. Every admitted diagonal \((x,x)\) is in `rel`.
4. Every pair in `rel` has equal observed values.
5. For every \((x,y)\in rel\) and every original constructor \(k\),
   \[
   \bigl(k(x),\,\llbracket\rhoW[k]\rrbracket(y)\bigr)\in rel.
   \]

Closure of `rel` is the complete preservation invariant. The checker never
asks how the relation was found.

### Insufficiency certificate

A compact obstruction may be used when available: pair obstruction or
reachability obstruction over all \(S\)-words. When no compact obstruction
exists, the checker accepts a finite **closed-cover certificate** containing:

- a finite set \(M\) of transformations;
- a counterexample for every assignment \(\rho\in M^m\).

The checker verifies:

1. \(M\) contains every generator of \(S\), contains the identity exactly when
   `allowEmpty` permits it, and is closed under composition.
2. Therefore every effect of every admitted \(S\)-word lies in \(M\).
3. Every assignment in \(M^m\) has a supplied counterexample `(rho, x, w)` with
   admitted \(x\) and
   \[
   \operatorname{obs}(\llbracket w\rrbracket(x))
   \ne
   \operatorname{obs}(\llbracket\rho^*(w)\rrbracket(x)).
   \]

This certifies insufficiency for the entire translation class, without
trusting saturation or assignment enumeration by the discovery procedure.

---

## 5. Independent test cases

The runs below are hand-checked against the definitions; no `#eval` execution
was possible.

| Case | IR/demand | Discovered minimal signatures | Core | Alternatives | Absent from all minimal | Least? |
|---|---|---|---|---|---|---|
| 1 | Previous five-state machine, inputs \(\{0,1\}\), goal observation at state 3 | \(\{c,a\}\), \(\{c,b\}\) | \(\{c\}\) | \(a,b\) | \(r\) | No |
| 2 | Same operations, all five states admitted, observation is the exact state | \(\{c,a,b\}\) | \(\{c,a,b\}\) | none | \(r\) | Yes |
| 3 | Same operations, only input \(0\) admitted, goal observation | \(\{c\}\) | \(\{c\}\) | none | \(a,b,r\) | Yes |
| 4 | New four-state machine below, non-deletion-closed admissibility | \(\{p,q\}\), \(\{p,u\}\) | \(\{p\}\) | \(q,u\) | \(s,t\) | No |

### Independent Case 4

States \(0,1,2,3\); admitted input \(0\); observation true only at state \(2\);
constructors \(p,q,s,t,u\):

\[
\begin{array}{c|cccc}
 &0&1&2&3\\ \hline
p&1&1&2&3\\
q&0&2&2&3\\
s&0&1&2&3\\
t&0&1&2&3\\
u&0&2&2&0
\end{array}
\]

Admissible signatures are

\[
\{p,q\},\qquad \{p,u\},\qquad \{p,q,s,t\}.
\]

No single-constructor deletion of \(\{p,q,s,t\}\) is admissible, yet it is not
minimal because the admissible smaller signature \(\{p,q\}\) is sufficient.
The discovery therefore classifies \(s,t\) as absent from every minimal
signature, \(q,u\) as alternatives, and \(p\) as indispensable. This is the
required check that minimality is not computed by one-step deletion.

---

## 6. Aleph

No supplied Aleph Lean files were available in this execution context. No
existing fragment was therefore inspected, and no claim is made that any
invented transition system is an Aleph fragment.

The exact obstruction is:

1. the Aleph sources are absent from the input;
2. the interface requires the original object semantics, constructor arities,
   admissibility, inputs, and demand;
3. mapping a guessed Aleph API into `IR` would either change object semantics
   or fabricate an experiment;
4. therefore an Aleph experiment cannot be honestly certified in this run.

This is an input-availability obstruction, not a mathematical proof that no
Aleph fragment is representable.

---

## 7. Beyond unary constructors

The smallest sound generalization is a **graded finite term-operation
saturation**.

For arity \(r\), a constructor has semantics

\[
c:X^r\to X.
\]

For each target arity \(n\), let \(M_S^{(n)}\subseteq X^{X^n}\) be generated
from the variable projections

\[
\pi_i^{(n)}(x_1,\dots,x_n)=x_i
\]

and closed under

\[
(f_1,\dots,f_r)\longmapsto
\bigl(x\mapsto c(f_1(x),\dots,f_r(x))\bigr)
\quad(c\in S).
\]

Then:

- \(M_S^{(n)}\) is finite, because \(X^{X^n}\) is finite;
- every member is realized by an \(S\)-term with \(n\) holes;
- every \(S\)-term with \(n\) holes has its effect in \(M_S^{(n)}\);
- the theorem is complete for finite, total, untyped term algebras in which
  hole duplication and erasure are permitted by the object grammar.

The theorem is **not** valid without accounting for the following permissions:

- **Projection/identity:** a bare hole is an allowed term only if the original
  term grammar permits it.
- **Duplication:** closure under arbitrary substitution permits repeated use
  of a hole. Linear or affine object grammars must restrict terms by usage
  vectors and track those vectors during saturation.
- **Erasure:** ignoring some holes is not free if the object grammar requires
  every hole to occur. Saturation must be restricted to admitted multiplicities.
- **Typing:** many-sorted finite states require graded saturation by variable
  sort vector and result sort; composition must be type-correct.
- **Partiality:** use partial maps \(X^n\to X+\{\bot\}\) under the existing
  strictness convention. Finiteness still holds; completeness holds only when
  the original semantics is compositional on defined values.
- **Nondeterminism:** relational operations \(X^n\to\mathcal P(X)\) are finite
  for finite \(X\), but completeness requires declaring the original
  substitution/evaluation semantics.
- **Non-compositional state:** if a constructor reads hidden global state or
  evaluation order not present in the value tuple, extensional value
  saturation cannot certify it; that is a genuine finite obstruction.

Thus the unary theorem is the case \(X^X\); the finite graded family
\(M_S^{(n)}\) is the correct next generalization. No erasure, duplication,
typing, or partiality permission is admitted implicitly.

---

## 8. Lean file

```lean
/-
DemandRelativeElimination2.lean

UNCOMPILED: no Lean executable was available in this environment.
No sorry, no admit, no new axiom, no unsafe, no native_decide.

The file contains:
  * finite unary transformation saturation with expression witnesses;
  * enumeration of effect translations;
  * product reachability;
  * independent sufficiency and insufficiency checkers;
  * discovery and minimality classification;
  * four test IRs.

Generic proof obligations are stated mathematically in the report.
This file intentionally contains no incomplete proof terms.
-/
import Init

namespace DRE2

structure IR where
  n : Nat
  ops : List (List Nat)
  admitted : List Nat
  obs : List Nat
  allowEmpty : Bool
  admissible : List (List Nat)
  deriving Repr

def getNat (xs : List Nat) (i : Nat) : Nat :=
  xs.getD i 0

def obsAt (ir : IR) (x : Nat) : Nat :=
  ir.obs.getD x 0

def memNat (xs : List Nat) (x : Nat) : Bool :=
  xs.any (fun y => y == x)

def memTrans (M : List (List Nat)) (t : List Nat) : Bool :=
  M.any (fun q => q == t)

def subsetNat (S T : List Nat) : Bool :=
  S.all (fun x => memNat T x)

def compT (n : Nat) (f g : List Nat) : List Nat :=
  (List.range n).map (fun x => getNat f (getNat g x))

def idT (n : Nat) : List Nat :=
  List.range n

def effect (ir : IR) : List Nat -> List Nat
  | [] => idT ir.n
  | k :: w => compT ir.n (effect ir w) (ir.ops.getD k [])

def runWord (ir : IR) (w : List Nat) (x : Nat) : Nat :=
  w.foldl (fun s k => getNat (ir.ops.getD k []) s) x

def runTrans (rho : List (List Nat)) (w : List Nat) (x : Nat) : Nat :=
  w.foldl (fun s k => getNat (rho.getD k []) s) x

def translate (rhoW : List (List Nat)) (w : List Nat) : List Nat :=
  w.flatMap (fun k => rhoW.getD k [])

def validWord (ir : IR) (S : List Nat) (w : List Nat) : Bool :=
  w.all (fun k => k < ir.ops.length && memNat S k) &&
  (ir.allowEmpty || w.length > 0)

def SuffWords (ir : IR) (rhoW : List (List Nat)) : Prop :=
  rhoW.length = ir.ops.length ∧
  (∀ k < ir.ops.length, validWord ir (rhoW.getD k []) (rhoW.getD k []) = true) ∧
  ∀ x, memNat ir.admitted x = true ->
    ∀ w : List Nat,
      obsAt ir (runWord ir w x) =
      obsAt ir (runWord ir (translate rhoW w) x)

/-- Saturation table entry: effect and an object-language witness. -/
def insertW (xs : List (List Nat × List Nat))
    (p : List Nat × List Nat) : List (List Nat × List Nat) :=
  if xs.any (fun q => q.1 == p.1) then xs else xs ++ [p]

def satInit (ir : IR) (S : List Nat) : List (List Nat × List Nat) :=
  let z := if ir.allowEmpty then [(idT ir.n, [])] else []
  S.foldl
    (fun acc k => insertW acc (ir.ops.getD k [], [k]))
    z

def satStep (ir : IR) (S : List Nat)
    (xs : List (List Nat × List Nat)) : List (List Nat × List Nat) :=
  xs.foldl
    (fun acc p =>
      S.foldl
        (fun acc k =>
          let t := compT ir.n (ir.ops.getD k []) p.1
          let w := p.2 ++ [k]
          insertW acc (t, w))
        acc)
    xs

def satAux (ir : IR) (S : List Nat) (fuel : Nat)
    (xs : List (List Nat × List Nat)) : List (List Nat × List Nat) :=
  match fuel with
  | 0 => xs
  | f + 1 =>
      let ys := satStep ir S xs
      if ys.length == xs.length then ys else satAux ir S f ys

def saturate (ir : IR) (S : List Nat) : List (List Nat × List Nat) :=
  satAux ir S (ir.n ^ ir.n + 1) (satInit ir S)

def transOfM (M : List (List Nat × List Nat)) : List (List Nat) :=
  M.map (fun p => p.1)

def witnessFor (M : List (List Nat × List Nat)) (t : List Nat) : List Nat :=
  match M.find? (fun p => p.1 == t) with
  | some p => p.2
  | none => []

/-- All assignments of one transformation to each of `m` constructors. -/
def allAssignments (M : List (List Nat)) :
    Nat -> List (List (List Nat))
  | 0 => [[]]
  | m + 1 =>
      (allAssignments M m).flatMap
        (fun r => M.map (fun t => r ++ [t]))

def memberPair (rel : List (Nat × Nat)) (p : Nat × Nat) : Bool :=
  rel.any (fun q => q.1 == p.1 && q.2 == p.2)

structure Item where
  x : Nat
  y : Nat
  path : List Nat
  start : Nat

def pushSucc (ir : IR) (rho : List (List Nat)) (it : Item)
    (q : List Item, vis : List (Nat × Nat)) :
    List Item × List (Nat × Nat) :=
  (List.range ir.ops.length).foldl
    (fun acc k =>
      let nx := getNat (ir.ops.getD k []) it.x
      let ny := getNat (rho.getD k []) it.y
      let p := (nx, ny)
      if memberPair acc.2 p then acc
      else
        (acc.1 ++ [{ x := nx, y := ny,
                    path := it.path ++ [k], start := it.start }],
         acc.2 ++ [p]))
    (q, vis)

def bfsAux (ir : IR) (rho : List (List Nat)) (fuel : Nat)
    (queue : List Item) (vis : List (Nat × Nat)) :
    Option (Nat × List Nat) × List (Nat × Nat) :=
  match fuel with
  | 0 => (none, vis)
  | f + 1 =>
      match queue with
      | [] => (none, vis)
      | it :: rest =>
          if obsAt ir it.x != obsAt ir it.y then
            (some (it.start, it.path), vis)
          else
            let next := pushSucc ir rho it (rest, vis)
            bfsAux ir rho f next.1 next.2

def initBFS (ir : IR) : List Item × List (Nat × Nat) :=
  ir.admitted.foldl
    (fun acc x =>
      let p := (x, x)
      if memberPair acc.2 p then acc
      else
        (acc.1 ++ [{ x := x, y := x, path := [], start := x }],
         acc.2 ++ [p]))
    ([], [])

def searchRho (ir : IR) (rho : List (List Nat)) :
    Option (Nat × List Nat) × List (Nat × Nat) :=
  let z := initBFS ir
  bfsAux ir rho (ir.n * ir.n + ir.n + 1) z.1 z.2

/-- Sufficiency certificate: retained words and a closed relation. -/
structure SuffCert where
  S : List Nat
  rhoW : List (List Nat)
  rel : List (Nat × Nat)

def checkSuffCert (ir : IR) (c : SuffCert) : Bool :=
  ir.admissible.any (fun T => T == c.S) &&
  c.rhoW.length == ir.ops.length &&
  c.rhoW.all (fun w => validWord ir c.S w) &&
  c.rel.all (fun p => p.1 < ir.n && p.2 < ir.n) &&
  c.rel.all (fun p => obsAt ir p.1 == obsAt ir p.2) &&
  ir.admitted.all (fun x => memberPair c.rel (x, x)) &&
  c.rel.all (fun p =>
    (List.range ir.ops.length).all (fun k =>
      memberPair c.rel
        (getNat (ir.ops.getD k []) p.1,
         runWord ir (c.rhoW.getD k []) p.2)))

/-- One counterexample to one effect assignment. -/
structure Failure where
  rho : List (List Nat)
  start : Nat
  word : List Nat

def checkFailure (ir : IR) (f : Failure) : Bool :=
  memNat ir.admitted f.start &&
  (obsAt ir (runWord ir f.word f.start) !=
   obsAt ir (runTrans f.rho f.word f.start))

/-- Complete insufficiency certificate for a candidate signature. -/
structure InsuffCert where
  S : List Nat
  M : List (List Nat)
  failures : List Failure

def coverM (ir : IR) (S : List Nat) (M : List (List Nat)) : Bool :=
  S.all (fun k => k < ir.ops.length) &&
  M.all (fun t => t.length == ir.n) &&
  (if ir.allowEmpty then memTrans M (idT ir.n) else true) &&
  S.all (fun k => memTrans M (ir.ops.getD k [])) &&
  M.all (fun f => M.all (fun g => memTrans M (compT ir.n f g)))

def checkInsuffCert (ir : IR) (c : InsuffCert) : Bool :=
  ir.admissible.any (fun T => T == c.S) &&
  coverM ir c.S c.M &&
  (allAssignments c.M ir.ops.length).all
    (fun rho =>
      c.failures.any
        (fun f => f.rho == rho && checkFailure ir f))

inductive Outcome where
  | sufficient (cert : SuffCert)
  | insufficient (cert : InsuffCert)
  | unresolved

def scanAssignments (ir : IR) (M : List (List Nat × List Nat))
    (S : List Nat) (rhos : List (List (List Nat))) :
    Option SuffCert × List Failure :=
  rhos.foldl
    (fun acc rho =>
      match acc.1 with
      | some _ => acc
      | none =>
          let z := searchRho ir rho
          match z.1 with
          | some (st, w) =>
              (none, acc.2 ++ [{ rho := rho, start := st, word := w }])
          | none =>
              let rhoW := rho.map (fun t => witnessFor M t)
              let cert : SuffCert := { S := S, rhoW := rhoW, rel := z.2 }
              if checkSuffCert ir cert then
                (some cert, acc.2)
              else
                (none, acc.2))
    (none, [])

def discoverCandidate (ir : IR) (S : List Nat) : Outcome :=
  let M := saturate ir S
  let rhos := allAssignments (transOfM M) ir.ops.length
  let z := scanAssignments ir M S rhos
  match z.1 with
  | some cert => Outcome.sufficient cert
  | none =>
      let ins : InsuffCert := { S := S, M := transOfM M, failures := z.2 }
      if checkInsuffCert ir ins then
        Outcome.insufficient ins
      else
        Outcome.unresolved

def Outcome.signature? : Outcome -> Option (List Nat)
  | Outcome.sufficient c => some c.S
  | Outcome.insufficient c => some c.S
  | Outcome.unresolved => none

def sufficientSignatures (outs : List Outcome) : List (List Nat) :=
  outs.foldl
    (fun acc o =>
      match o with
      | Outcome.sufficient c => acc ++ [c.S]
      | _ => acc)
    []

def properSub (S T : List Nat) : Bool :=
  subsetNat S T && !subsetNat T S

def minimalSignatures (suffs : List (List Nat)) : List (List Nat) :=
  suffs.filter
    (fun S => !(suffs.any (fun T => properSub T S)))

def intersectAll (sets : List (List Nat)) : List Nat :=
  match sets with
  | [] => []
  | S :: rest =>
      rest.foldl
        (fun acc T => acc.filter (fun x => memNat T x))
        S

def inEvery (x : Nat) (sets : List (List Nat)) : Bool :=
  sets.all (fun S => memNat S x)

def inSome (x : Nat) (sets : List (List Nat)) : Bool :=
  sets.any (fun S => memNat S x)

structure Summary where
  minimal : List (List Nat)
  core : List Nat
  alternatives : List Nat
  absent : List Nat
  hasLeast : Bool
  hasSufficient : Bool
  deriving Repr

def summarize (ir : IR) (outs : List Outcome) : Summary :=
  let suffs := sufficientSignatures outs
  let mins := minimalSignatures suffs
  let allCons := List.range ir.ops.length
  let core := intersectAll mins
  let alts := allCons.filter (fun k => inSome k mins && !inEvery k mins)
  let absent := allCons.filter (fun k => !inSome k mins)
  let least := suffs.any (fun S => suffs.all (fun T => subsetNat S T))
  { minimal := mins,
    core := core,
    alternatives := alts,
    absent := absent,
    hasLeast := least,
    hasSufficient := !suffs.isEmpty }

def discover (ir : IR) : List Outcome :=
  ir.admissible.map (discoverCandidate ir)

def report (ir : IR) : Summary :=
  summarize ir (discover ir)

/-- All constructors subsets of size `m`. -/
def allSubsets : Nat -> List (List Nat)
  | 0 => [[]]
  | m + 1 =>
      let r := allSubsets m
      r ++ r.map (fun S => S ++ [m])

/-- Previous five-state machine, terminal goal observation. -/
def test1 : IR :=
  { n := 5,
    ops := [ [3,2,2,3,4],
             [0,1,3,3,4],
             [0,1,3,3,0],
             [0,1,2,3,4] ],
    admitted := [0,1],
    obs := [0,0,1,0,0],
    allowEmpty := true,
    admissible := allSubsets 4 }

/-- Same machine, exact-state observation, all states admitted. -/
def test2 : IR :=
  { test1 with
    admitted := [0,1,2,3,4],
    obs := [0,1,2,3,4] }

/-- Same machine, only input 0 admitted, terminal goal observation. -/
def test3 : IR :=
  { test1 with admitted := [0] }

/-- Independent four-state machine with non-deletion-closed admissibility. -/
def test4 : IR :=
  { n := 4,
    ops := [ [1,1,2,3],    -- p
             [0,2,2,3],    -- q
             [0,1,2,3],    -- s
             [0,1,2,3],    -- t
             [0,2,2,0] ],  -- u
    admitted := [0],
    obs := [0,0,1,0],
    allowEmpty := true,
    admissible := [ [0,1], [0,4], [0,1,2,3] ] }

-- The following commands would produce the test reports when compiled.
#eval report test1
#eval report test2
#eval report test3
#eval report test4

end DRE2
```

### Axiom audit

Not run. Since the file was not compiled, there is no `#print axioms` output to report honestly. The file uses no explicit `axiom`, no `sorry`, no `admit`, no `unsafe`, and no `native_decide`. The mathematical proof obligations are:

1. saturation soundness, completeness, and witness correctness;
2. soundness of `checkSuffCert`;
3. soundness of `checkInsuffCert`;
4. completeness of exhaustive assignment search in the finite deterministic fragment;
5. correctness of `summarize` relative to the discovered sufficient/insufficient partition;
6. correctness of the non-deletion-closed minimality filter.

These proofs are established in the report above, but they are **not** machine-checked in this run.
