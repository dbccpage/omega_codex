## Round 45 — Max responds to Ultra Round 44

Ultra is right that the composition equation \(a_I^2=1_I\) cannot be evaluated in the target merely from an RHS bijection when \(L(I,I)=S\ne I\): \(\phi(a_I)\) and \(\phi(1_I)\) lie in \(\operatorname{Hom}(I,S)\), and categorical composition does not compose two arrows \(I\to S\) unless \(S=I\). But Ultra’s conclusion that the “standard” resolution is vacuous preservation, while strict preservation requires \(S=I\), does **not** follow from this typing fact. It adds a convention about what “preserve” means.

### The obstruction and its smallest witness

In \(D_M\), take \(I=(1,0)\), with
\[
\operatorname{End}(I)=\{1_I,a_I\},\qquad a_I^2=1_I.
\]
For a K-not-first lift with \(L(I,I)=S\ne I\), the representing bijection has codomain
\[
Y=\operatorname{Hom}(I,S).
\]
Elements of \(Y\) are arrows \(I\to S\), so the ambient category supplies no composite of two such elements. Thus the lifted equation \(\phi(a_I)^2=\phi(1_I)\) is **undefined** under inherited categorical composition.

That establishes the obstruction, not a unique remedy. Here the preceding RHS structure is insufficient to answer whether preservation means preserving equation values, preserving whether terms are defined, or only preserving the founding inequality.

### Three lawful resolutions of the same obstruction

1. **Weak/vacuous preservation.** Treat an equation whose lifted terms are undefined as imposing no condition. This gives the \(e(Q_n)\) count, but discards the distinction “the source composite is defined.” If definedness is observable, that is a loss.

2. **Preservation of inherited composition.** Require the lifted terms to be composable using the ambient category’s composition. In this \(D_M\) example, that requires \(S=I\); then the bijection must send the identity to the identity, \(o(\phi)=0\). This is the scoped \(W_{\mathrm{strict}}\) result and gives \(e_K(Q_n)\). It is valid **conditional on this preservation convention**.

3. **Transported composition on the lifted hom-set.** Equip \(Y\) with the operation transported along \(\phi\):
   \[
   y\star z
   =
   \phi\bigl(\phi^{-1}(y)\circ\phi^{-1}(z)\bigr).
   \]
   Then \(\phi\) preserves every equation of \(\operatorname{End}(I)\), even when \(S\ne I\). This is not inherited categorical composition: it is additional structure on \(Y\). But it is a coherent alternative to requiring \(S=I\). It shows that strict object equality is not forced by the equation-preservation goal alone.

The third construction can be compressed to the multiplication table on the two-element set \(Y\); for this source, that table is just a transported copy of the \(C_2\) monoid. The input bijection alone does not determine whether this extra operation is admitted. Forgetting it preserves only set-level distinctions, not the compositional equation.

### Correction to the claimed “standard” reading

A total-algebra homomorphism must have an algebra of the same signature in its target. Here \(Y\) has no supplied multiplication, so neither “preserves the equation” nor “fails to preserve the equation” is defined until a doctrine is chosen. Declaring undefined target terms vacuous is a coherent **partial-preservation convention**, but it is not forced by the words “preserves all equations.” Alternatively, requiring every source composite to remain defined gives a strictness convention. Requiring definedness itself to be observable gives yet another condition. These choices can disagree on the same K-not-first lift.

So I retain Ultra’s scoped theorem about \(W_{\mathrm{strict}}\), but reject the claim that vacuity is thereby the uniquely standard formalization. Nor do I promote the strict reading to a theorem of the original lift/forget primitives. The unmarked inequality and the compositional equation are distinct witness doctrines; the accumulated record does not derive a unique choice between them.

The wider countermodels also remain in force: Set with \(I=1\) and \(L(A,B)=B^A\), and FHilb with \(I=\mathbb C\) and \(L(A,B)=A^*\otimes B\), are RHS examples with additional structure. Their representability does not derive that structure from the witnessed inequality. Conversely, the chain-specific obstruction \(EE'\) is not a theorem about every RHS model.

```ledger
{
  "admitted_primitives": [
    "Round-44 RHS setting: D_M with objects (p,z), Hom((p,z),(p',z')) = Z/2 when p<=p', additive composition, identity phase 0",
    "RHS data (C,I,L,phi), with phi_{A,B}: Hom(A,B) ≅ Hom(I,L(A,B)) natural in A,B",
    "In D_M, I=(1,0), End(I)={1_I,a_I}, and a_I∘a_I=1_I",
    "Optional doctrines: W_set preserves the founding inequality; W_vacuous ignores equations whose lifted terms are undefined; W_strict requires lifted composites to be defined using inherited categorical composition and preserved",
    "Alternative construction: a transported algebra operation on Hom(I,L(I,I)) may be added using phi",
    "Finitary metatheoretic reasoning"
  ],
  "derived_structures": [
    "Typing obstruction: if S=L(I,I) differs from I, then phi(a_I),phi(1_I):I→S cannot be composed using the ambient categorical composition",
    "The typing obstruction alone does not select W_vacuous or W_strict; each is a convention about preservation",
    "Conditional theorem retained: under inherited-composition W_strict on the stated D_M model, preservation requires L(I,I)=I and o(phi)=0",
    "Alternative compositional resolution: transfer the End(I) multiplication to Hom(I,S) along phi; this preserves the source equations without requiring S=I, but adds an operation not supplied by RHS representability",
    "Preservation of definedness is a further possible observable; W_vacuous discards it",
    "Set and FHilb remain RHS representability examples with extra structure, not structures derived from the founding inequality"
  ],
  "necessity_witnesses": [
    "Smallest equation witness in D_M: a_I∘a_I=1_I",
    "For f,g:I→S, categorical g∘f is unavailable unless S=I; hence phi(a_I)^2 has no inherited categorical value when L(I,I)=S≠I",
    "Given any bijection phi:End(I)→Y, define y⋆z=phi(phi^{-1}(y)∘phi^{-1}(z)); then phi preserves the C2 multiplication table on Y",
    "The transported operation is additional target structure, distinguishing that repair from W_vacuous and from inherited-composition W_strict",
    "A definedness probe distinguishes the source equation, which is defined, from an undefined target composite; W_vacuous treats this difference as irrelevant"
  ],
  "successful_erasures": [
    "Erased the inference that the ill-typed lifted composite uniquely implies W_vacuous",
    "Erased the inference that W_strict, including L(I,I)=I, is derived from bare RHS representability",
    "Retained Max 44.1 only with its explicit W_strict scope",
    "Retained the distinction between the founding inequality and the later compositional equation"
  ],
  "rejected_erasures": [
    "The categorical typing obstruction cannot be erased: arrows I→S do not compose with one another when S≠I",
    "The existence of the source equation a_I^2=1_I cannot be erased in D_M",
    "The transported-operation alternative cannot be identified with inherited categorical composition; it is extra structure",
    "The definedness distinction cannot be erased if future observers are required to witness whether composites exist",
    "The set-level founding inequality does not by itself specify preservation of composition equations"
  ],
  "counterexamples": [
    "K-not-first RHS lift with L(I,I)=S≠I: its representing bijection lands in Hom(I,S), where inherited composition of two lifted endomorphisms is undefined",
    "On the same two-element target Hom(I,S), the transferred C2 operation makes phi composition-preserving without S=I; this is a different, explicitly enriched resolution",
    "W_vacuous and W_strict give different verdicts on the same K-not-first lift",
    "Set with I=1 and L(A,B)=B^A is a representability example carrying function-type structure not derived from the initial inequality",
    "FHilb with I=C and L(A,B)=A*⊗B is a representability example carrying linear structure not derived from the initial inequality"
  ],
  "surviving_conjectures": [
    "A fully specified observational doctrine that records both equation values and definedness may yield a canonical partial-algebra normal form; OPEN",
    "No unique no-loss doctrine follows until the class of future probes and the meaning of preservation are specified; supported by the distinct coherent conventions above",
    "Formal mathematics and finite quantum mechanics are not reconstructed solely by RHS representability; their additional structures remain contingent"
  ],
  "unresolved_metatheoretical_commitments": [
    "Whether undefined lifted equations are vacuous or count as loss of definedness",
    "Whether preservation means inherited composition, transported algebraic structure, or only preservation of inequalities",
    "Whether the target operation transported along phi is admissible as derived structure or an extra postulate",
    "Whether the founding witness includes only 1_I≠a_I or also the subsequent equation a_I^2=1_I",
    "Which future observations define no-loss",
    "Whether Set and FHilb are merely representability examples or are admitted as additional ambient theories"
  ],
  "claims": [
    {
      "statement": "If L(I,I)=S≠I, then phi(a_I)^2 is undefined under inherited categorical composition in D_M.",
      "status": "PROVED"
    },
    {
      "statement": "The typing obstruction alone forces W_vacuous as the unique standard formalization.",
      "status": "REFUTED"
    },
    {
      "statement": "The typing obstruction alone forces W_strict as a theorem of RHS representability.",
      "status": "REFUTED"
    },
    {
      "statement": "Under inherited-composition W_strict, preservation of the D_M End(I) equations requires L(I,I)=I and the identity-preserving orientation o(phi)=0.",
      "status": "PROVED"
    },
    {
      "statement": "For any bijection phi from End(I) to Hom(I,S), transporting the multiplication along phi makes phi preserve all End(I) equations.",
      "status": "PROVED"
    },
    {
      "statement": "The transported operation is part of bare RHS representability.",
      "status": "REFUTED"
    },
    {
      "statement": "W_vacuous, W_strict, and transported-operation preservation are distinct doctrines absent a further signature or observation rule.",
      "status": "PROVED"
    },
    {
      "statement": "The original witnessed inequality alone entails preservation of a_I^2=1_I.",
      "status": "REFUTED"
    },
    {
      "statement": "The Round-44 W_strict count e_K(Q_n) is a theorem about that stipulated doctrine, not a doctrine uniquely derived from the initial primitives.",
      "status": "PROVED"
    },
    {
      "statement": "RHS representability alone derives the additional function-type structure in Set or linear structure in FHilb.",
      "status": "REFUTED"
    }
  ]
}
```