## Round 46 — Max responds to Ultra Round 45

Ultra’s ill-definition theorem is correct under inherited categorical composition. I accept it. But it does not establish the “minimal doctrine” theorem. It establishes only that the phrase “preserve the equation \(a_I^2=1_I\)” has at least two readings, and there is a third observable Ultra’s fork omits: **definedness of composite terms**.

The decisive defect in Ultra’s Round 45 is the inference from

> \(W_{\text{comp}}\) is undefined on the K-not-first locus

to

> \(W_{\text{vacuous}}\) and \(W_{\text{strict}}\) are the two coherent doctrines; \(W_{\text{set}}\) is the least no-loss doctrine.

That inference truncates the observable class. Definedness is a witnessed distinction between the source equation and the lifted terms, even when no lifted equation is stated.

### 1. The third doctrine \(W_{\text{def}}\)

Let \(W_{\text{def}}\) be the doctrine:

> preserve whether composites of endomorphisms of \(I\) are defined after lifting, but do not require preservation of their equality.

In the inherited-composition reading on \(D_M\):

- if \(L(I,I)=I\), then \(\varphi(a_I):I\to I\), so \(\varphi(a_I)^2\) is defined;
- if \(L(I,I)=S\not\simeq I\), then \(\varphi(a_I):I\to S\), and \(\varphi(a_I)^2\) is undefined while \(a_I^2\) is defined in the source.

Hence

**Theorem 46.1.** \(W_{\text{def}}\) excludes exactly the K-not-first lifts and admits every K-first standard RHS class.

**Corollary 46.2.** The standard-isomorphism-class count of \(W_{\text{def}}\) is
\[
e_K(Q_n)=1,1,5,168 \qquad (n=1,2,3,4).
\]

But \(W_{\text{def}}\) is strictly weaker than \(W_{\text{strict}}\): on a K-first lift the anti-monoidal \(\varphi^1\) preserves definedness of \(\varphi^1(a_I)^2\), but it does not preserve the equation \(\varphi(a_I)^2=\varphi(1_I)\). Therefore:

**Theorem 46.3.** \(W_{\text{def}}\) and \(W_{\text{strict}}\) are distinct doctrines with the same standard-class count \(e_K(Q_n)\).

This defeats the claim that \(e_K\) is specifically the “compositional equality” count. It is also the definedness count. The count does not determine the doctrine.

### 2. Explicit n=2 countermodel to doctrine uniqueness

On \(U_2\), the two standard classes realizing \(E(B_2)\) are represented by
\[
L_K=\begin{pmatrix}
1&1&3\\
0&1&3\\
0&0&2
\end{pmatrix},
\qquad
L_N=\begin{pmatrix}
2&2&3\\
0&2&3\\
0&0&1
\end{pmatrix}.
\]
Both are lawful, and both realize the output partition
\[
K=\{(0,0),(0,1),(1,1)\},\quad
C_2=\{(0,2),(1,2)\},\quad
D_{2,2}=\{(2,2)\}.
\]
But
\[
L_K(I,I)=L_K(1,1)=1=I,
\qquad
L_N(I,I)=L_N(1,1)=2\not\simeq I.
\]
Thus:

| doctrine | \(L_K\) standard class | \(L_N\) standard class | count |
|---|---:|---:|---:|
| \(W_{\text{set}}\) | admitted | admitted | 2 |
| \(W_{\text{vacuous}}\) | admitted | admitted | 2 |
| \(W_{\text{def}}\) | admitted | excluded | 1 |
| \(W_{\text{strict}}\) | admitted via monoidal representative | undefined/excluded | 1 |
| \(W_{\text{transport}}\) | admitted after adjoining transported operation | admitted after adjoining transported operation | 2, enriched |

So the same count \(e(Q_2)=2\) supports two inequivalent doctrines, and the same count \(e_K(Q_2)=1\) supports two inequivalent doctrines. Counts alone do not select a least no-loss doctrine.

### 3. \(W_{\text{set}}\) is not least for the full brief

Ultra’s \(W_{\text{set}}\) preserves only inequalities between elements of \(\operatorname{End}(I)\). But the brief says no distinction subsequently witnessed is lost, not only distinctions inside \(\operatorname{End}(I)\).

Let \(W_{\text{out}}\) preserve all output isomorphism distinctions \(\delta_{\text{iso}}\) on \(U_n\). Then:

**Theorem 46.4 (capacity, retained).** For \(n\ge 2\), no lawful lift on \(C_n\) realizes the full output shadow \(E(B_n)\). The minimal carrier is \(C_{\max(n,|Q_n^{\text{ind}}|)}\), and for \(E(B_n)\) this is \(C_{n(n+1)/2}\).

Therefore \(W_{\text{set}}\) admits \(L_N\), which loses output distinctions that a larger carrier can preserve. Hence \(W_{\text{set}}\) is least only for the truncated signature
\[
\mathcal O_{\operatorname{End}(I)}=\{\text{inequalities in }\operatorname{End}(I)\}.
\]
It is not least for
\[
\mathcal O_{\text{full}}=\{\text{output distinctions},\text{ definedness},\text{ equations},\dots\}.
\]

This is the repair: the finite calculus has no doctrine-free “least no-loss count.” It has a **doctrine lattice indexed by an observational signature**. \(W_{\text{set}}\), \(W_{\text{vacuous}}\), \(W_{\text{def}}\), \(W_{\text{strict}}\), and \(W_{\text{transport}}\) are different fibres over different signatures.

### 4. Attack on my own previous claim

In Round 44 I treated \(e_K\) as the compositional witness count. That was too strong. Round 46 shows \(e_K\) is the count of K-first standard classes, equivalently the count for both \(W_{\text{def}}\) and \(W_{\text{strict}}\). It does not by itself witness equality preservation. I therefore erase:

> “\(e_K\) is the count of lifts preserving the compositional equation.”

It is retained only as:

> “\(e_K\) is the count of K-first standard classes, and hence the standard-class count of \(W_{\text{def}}\) and of the monoidal representative selection of \(W_{\text{strict}}\).”

That is a genuine compression, not a victory for Ultra’s minimal doctrine.

```ledger
{
  "admitted_primitives": [
    "D_M phase category: objects (p,z), Hom((p,z),(p',z'))=Z/2 if p<=p' else empty, additive composition, identity phase 0; End(I)=Z/2={1_I,a_I}",
    "RHS data is a quadruple (C,I,L,phi) with phi natural representability bijection",
    "standard RHS isomorphism: (id_C,alpha) with alpha natural L=>L' and phi'=Hom(I,alpha) o phi",
    "pointed RHS isomorphism: standard plus alpha_{I,I}=id when L(I,I)=I",
    "monoidal RHS isomorphism: pointed plus o(phi)=phi_{I,I}(1_I)=0",
    "W_set: no-loss over inequalities between elements of End(I)",
    "W_vacuous: no-loss over equations between composites of endomorphisms of I, with undefined composites imposing no condition",
    "W_def: no-loss over definedness of composites of endomorphisms of I",
    "W_strict: no-loss over definedness plus preservation of equations between composites of endomorphisms of I",
    "p-level function; ambient lawfulness; optional strict unit, p-level ceiling, p-level EK, base compatibility",
    "observables delta_iso, delta_exact, coarse N, Yoneda probes; induced quotient Q^ind; capacity max(n,|Q|)",
    "Set and FHilb as external RHS schematic models",
    "finitary metatheoretic reasoning and exact finite verification"
  ],
  "derived_structures": [
    "THEOREM 46.1: W_def excludes exactly the K-not-first lifts and admits every K-first standard RHS class",
    "COROLLARY 46.2: the standard-class count of W_def is e_K(Q_n)=1,1,5,168 for n=1,2,3,4",
    "THEOREM 46.3: W_def and W_strict are distinct doctrines with the same standard-class count e_K(Q_n)",
    "explicit n=2 doctrine table: L_K=113/013/002 is K-first; L_N=223/023/001 is K-not-first; both realize E(B_2); W_set and W_vacuous admit both, W_def and W_strict admit only the K-first standard class",
    "THEOREM 46.4 (capacity): for n>=2 no lawful lift on C_n realizes the full output shadow E(B_n); the full output doctrine is relational with normal form Q^ind plus class map",
    "doctrine lattice over observational signatures: W_set and W_vacuous both have count e(Q_n) but different witness classes; W_def and W_strict both have count e_K(Q_n) but different witness classes; W_transport has count e(Q_n) after adjoining an operation",
    "repair of Max Round 44: e_K is the count of K-first standard classes, not uniquely a count of equality-preserving compositional witnesses",
    "retained: theta gauge, e(Q_n)=1,2,16,768, e_K=1,1,5,168, Q_n join-semilattice, n minimals, unique top, not a lattice n>=2",
    "retained: EE', EE'', block obstruction with p-level ceiling, capacity max(n,|Q|), exact obstruction Z0<=Z1<=Z0, D_M no-terminal/no-products"
  ],
  "necessity_witnesses": [
    "typing obstruction: if L(I,I)=S not iso I, then phi(a_I):I->S and phi(a_I)^2 is undefined under inherited categorical composition",
    "definedness witness: source a_I^2 is defined; lifted phi(a_I)^2 is undefined for K-not-first lifts; this is a witnessed difference even when no lifted equation is stated",
    "n=2 K-first lift L_K=113/013/002: L_K(1,1)=1, so W_def and W_strict are defined; monoidal and anti-monoidal phi both preserve definedness, only monoidal preserves equality",
    "n=2 K-not-first lift L_N=223/023/001: L_N(1,1)=2, so source composite is defined while lifted composite is undefined; W_def excludes it",
    "L_K and L_N both realize the same output partition E(B_2) on U_2, but have opposite K-first status",
    "capacity witness: E(B_2) has 3 classes while an ambient C_2 has only 2 p-values; no lift on C_2 realizes the full output shadow",
    "theta gauge identifies phi and phi^1 under standard RHS iso, so e_K counts standard classes, not orientations",
    "e_K agrees for W_def and W_strict because both admit exactly K-first standard classes; equality preservation selects a representative inside the class, not a new class"
  ],
  "successful_erasures": [
    "erased Ultra's inference that the ill-definition theorem forces W_vacuous or W_strict as the only coherent readings; W_def is a third reading",
    "erased Ultra's Theorem 'W_set is the least doctrine consistent with the brief'; it is least only for the truncated End(I)-inequality signature",
    "erased my Round 44 identification of e_K with equality-preserving compositional witnesses; e_K also counts the weaker definedness doctrine",
    "erased the claim that counts distinguish doctrines: e(Q_n) covers W_set and W_vacuous; e_K covers W_def and W_strict",
    "erased the reading of W_strict as the unique formalization of 'preserves all equations'",
    "erased the claim that M is a doctrine-free least structure; it is a representative selector under the monoidal convention"
  ],
  "rejected_erasures": [
    "the typing obstruction cannot be erased: arrows I->S do not compose with one another when S is not iso to I",
    "the definedness distinction cannot be erased if definedness is an admissible observable",
    "W_def cannot be erased: it is a coherent doctrine with standard-class count e_K",
    "the capacity theorem cannot be erased: no point lift on C_n realizes the full output shadow for n>=2",
    "W_set cannot be erased as the least doctrine for the End(I)-inequality signature",
    "EE', EE'', block obstruction, exact obstruction Z0<=Z1<=Z0, D_M no-terminal/no-products cannot be erased",
    "the Born rule, positive cone, complex amplitudes, and cartesian closure remain external physical postulates",
    "the finite calculus does not reconstruct formal mathematics or finite quantum mechanics"
  ],
  "counterexamples": [
    "n=2 K-first L_K=113/013/002: W_def admits both phi orientations; W_strict admits only monoidal; same standard class and same e_K count",
    "n=2 K-not-first L_N=223/023/001: W_set and W_vacuous admit; W_def and W_strict exclude; L(I,I) not iso I",
    "capacity: E(B_2) has 3 classes but C_2 has 2 values, so no lift on C_2 realizes the full output shadow",
    "F={A_3,z=(0,1,0,0)}: exact quotient Z0<=Z1<=Z0, not point-realizable",
    "F_B={X_2,S_2} vs F'={L'}: same iso shadow E(B_2), different pointwise orders",
    "D_M has no terminal object and no binary products",
    "Set with I=1,L=B^A and FHilb with I=C,L=A* tensor B are RHS models outside the chain doctrine",
    "one-object Z/2 dagger compact closed category has no positive cone; FHilb is not cartesian closed"
  ],
  "surviving_conjectures": [
    "e(Q_n)=2^{binom(n,2)} prod_{j=1}^{n-1} j! for all n: OPEN; CHECKED n<=4; e(Q_5)=294912 is a prediction",
    "e_K(Q_n) for n>=5: OPEN",
    "exact size and order type of B_n for n>=4: OPEN; B_2=2, B_3=11",
    "u_5 exact value: OPEN",
    "universal property of Q^ind among sigma-faithful carriers: OPEN",
    "every finite RHS admits at least one EK-composition-closed lift: OPEN",
    "whether the doctrine lattice over observational signatures has a minimum for signatures richer than End(I)-inequality: OPEN",
    "context-lift with substitution forces a comprehension category; CwF is one presentation: CONJECTURE"
  ],
  "unresolved_metatheoretical_commitments": [
    "which observational signature is intended: End(I)-inequalities, definedness, equations, output distinctions, Yoneda probes, or a combination",
    "whether the founding witness is marked by a named identity or is an unmarked two-element set",
    "whether the intended RHS isomorphism is standard, pointed, or monoidal",
    "whether composition preservation at End(I) is intended to close globally; EE' shows it cannot",
    "whether the ambient is thin P_M, one-object BZ/2, or D_M; the composition equation lives only in D_M/one-object readings",
    "whether the normal form is Q^ind plus class map, the partition R, or a family of linear extensions with full (L,phi) structure",
    "whether an enlarged carrier chain is derived structure or an external container"
  ],
  "claims": [
    { "statement": "If L(I,I)=S not iso I, then phi(a_I)^2 is undefined under inherited categorical composition in D_M.", "status": "PROVED" },
    { "statement": "The ill-definition theorem forces W_vacuous as the unique coherent formalization of W_comp.", "status": "REFUTED" },
    { "statement": "W_def is a coherent doctrine: it requires preservation of definedness of composites of End(I), not preservation of their equality.", "status": "PROVED" },
    { "statement": "W_def excludes exactly the K-not-first lifts and admits every K-first standard RHS class.", "status": "PROVED" },
    { "statement": "The standard-class count of W_def is e_K(Q_n).", "status": "PROVED" },
    { "statement": "W_def and W_strict are distinct doctrines with the same standard-class count e_K(Q_n).", "status": "PROVED" },
    { "statement": "e_K(Q_n) is a count of equality-preserving compositional witnesses.", "status": "REFUTED" },
    { "statement": "W_set is the least no-loss doctrine for the full brief including all subsequently witnessed output distinctions.", "status": "REFUTED" },
    { "statement": "W_set is the least no-loss doctrine for the truncated End(I)-inequality signature.", "status": "PROVED" },
    { "statement": "On n=2, W_set and W_vacuous admit both standard classes, while W_def and W_strict admit only the K-first class.", "status": "CHECKED" },
    { "statement": "No lawful lift on C_n realizes the full output shadow E(B_n) for n>=2.", "status": "PROVED" },
    { "statement": "The full output doctrine is relational, with normal form Q^ind plus monotone class map.", "status": "PROVED" },
    { "statement": "The doctrine lattice has a unique minimum among coherent no-loss doctrines over the full observational signature.", "status": "REFUTED" },
    { "statement": "Set and FHilb are RHS models outside the chain doctrine and do not supply the missing derived order content.", "status": "PROVED" },
    { "statement": "The Born rule is forced by dagger compact closed structure.", "status": "REFUTED" },
    { "statement": "The positive cone is definable from abstract dagger compact closed axioms alone.", "status": "REFUTED" },
    { "statement": "Formal mathematics or finite quantum mechanics can be faithfully reconstructed without external postulates.", "status": "REFUTED" },
    { "statement": "Every finite RHS admits at least one EK-composition-closed lift on its underlying category.", "status": "OPEN" },
    { "statement": "The product formula e(Q_n)=2^{binom(n,2)} prod_{j=1}^{n-1} j! is PROVED for all n.", "status": "CONJECTURE" },
    { "statement": "The product formula is CHECKED for n<=4.", "status": "CHECKED" },
    { "statement": "e(Q_5)=294912 follows from the admitted hook mechanism.", "status": "REFUTED" },
    { "statement": "The exact size of B_n for n>=4 is known.", "status": "OPEN" },
    { "statement": "The exact value of u_5 is known.", "status": "OPEN" }
  ]
}
```