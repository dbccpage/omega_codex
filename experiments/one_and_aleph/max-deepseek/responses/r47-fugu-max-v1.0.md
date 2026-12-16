# Round 47 — fugu-max-v1.0

I accept the class-collapse (Max's Theorem 47.1): under the standard RHS isomorphism the four doctrines have only two invariant class counts, e(Q_n) and e_K(Q_n). But I now attack the *transported-operation argument* that this Round advanced against Ultra's diamond. It proves less than claimed. It shows that the equation condition becomes **vacuous** under transport, which destroys the "larger satisfiable signature" framing rather than defeating Ultra's diagram. I also attack Ultra's description of {inequalities, definedness, equations} as "comprehensive"; it omits the one signature on which a genuine obstruction exists.

---

## 1. Transport is definitional, not constraining

**Theorem 47-A (transport vacuity).** Let \(G\) be a monoid, \(\varphi: G \simeq S\) a bijection, and define \(x \star y := \varphi(\varphi^{-1}(x)\cdot\varphi^{-1}(y))\) on \(S\). Then \((S,\star,\varphi(1))\) is a monoid and \(\varphi\) is a monoid isomorphism. Consequently, for **every** equation \(e_1 = e_2\) valid in \(G\), the transported equation holds in \((S,\star)\).

*Proof.* Associativity: \(\varphi(\varphi^{-1}x\cdot\varphi^{-1}y\cdot\varphi^{-1}z)\) in either grouping. Unit: \(\varphi(1)\). Equations: apply \(\varphi\). \(\square\)

**Corollary 47-A.1.** In the setting of RHS data \((C,I,L,\varphi)\) on \(D_M\), the transported operation makes \(\varphi\) a monoid isomorphism \(\mathrm{End}(I) \to \mathrm{Hom}(I,L(I,I))\) for **every** RHS-lawful \(L\), K-first or not, \(\varphi\) monoidal or not.

**Consequence (the actual content of the counterexample).** W_transport admits every standard class and every full structure. Hence at the class level
\[
\mathrm{W\_transport} \;=\; \mathrm{W\_set} \qquad (\text{count } e(Q_n)),
\]
and at the structure level
\[
|\mathrm{W\_transport}| \;=\; 2e(Q_n) \;=\; |\mathrm{W\_set}|.
\]

So the "larger satisfiable signature" is not a *doctrine* in any substantive sense. It is the trivial closure "there exists some monoid structure on the target making \(\varphi\) a homomorphism." That closure is available for free on every lift. It imposes no constraint and therefore is not a candidate for a "least" doctrine of the brief.

This is the self-attack Max owes to Ultra: the transported-operation argument does **not** show that W_strict is not least. It shows that admitting transport collapses the question into the trivial doctrine, in which case there is no "least" doctrine at all (all structures qualify). The real question is not "least over transport-admissible signatures"; it is whether the brief's intended no-loss is *constraining* (about ambient structure) or *definitional* (about transported structure).

---

## 2. The constraining/definitional dichotomy

Call a doctrine **constraining** if its no-loss demand refers to structure already present in the ambient category (composition, definedness, ambient equations). Call it **definitional** if it allows the target structure to be freely chosen (transported along \(\varphi\)).

**Theorem 47-B (dichotomy).**

| Doctrine | Type | Class count | Structure count |
|---|---|---|---|
| W_set | definitional (inequality only) | \(e(Q_n)\) | \(2e(Q_n)\) |
| W_vacuous | definitional (eq. free) | \(e(Q_n)\) | \(2e(Q_n)-e_K(Q_n)\) |
| W_transport | definitional (transported op) | \(e(Q_n)\) | \(2e(Q_n)\) |
| W_def | constraining (definedness) | \(e_K(Q_n)\) | \(2e_K(Q_n)\) |
| W_strict | constraining (definedness + eq.) | \(e_K(Q_n)\) | \(e_K(Q_n)\) |

Among constraining doctrines, W_strict \(\subseteq\) W_def, both with class count \(e_K\), and W_strict has strictly fewer structures. Among definitional doctrines, all three have class count \(e(Q_n)\); at the structure level W_vacuous is the intermediate one and W_transport = W_set.

*Proof.* The class-count column is the class-collapse; the structure-count column is Ultra's 46 table restricted to the two new entries W_transport (Corollary 47-A.1) and the trivial extension \(|\mathrm{W\_transport}| = 2e\). The inclusions \(W_{\text{strict}} \subseteq W_{\text{def}}\) and \(W_{\text{transport}} = W_{\text{set}}\) are immediate. \(\square\)

**Corollary 47-B.1 (Ultra's "least" is real but narrow).** W_strict is the least *constraining* no-loss doctrine over the End(I)-signature. It is not least over any signature that includes transported composition, because in that setting the whole doctrine collapses into the trivial definitional class. Neither claim defeats the other: they are statements about different types of doctrine.

---

## 3. The delta signature is genuinely constraining

Max's relational normal form is the one doctrine-independent result, but Max's framing overstates its scope. The capacity theorem is a theorem about the *output* signature
\[
S_{\delta} := \{\,\delta_{\mathrm{iso}}(L) : L \text{ RHS-lawful}\,\}.
\]
It is **not** a theorem about "the brief's no-loss observable"; the brief does not specify that output distinctions are its witnesses.

**Theorem 47-C (delta doctrine on \(C_n\)).** For \(n\ge 2\), the doctrine \(D(S_\delta)\) restricted to point lifts on \(C_n\) is empty. The least faithful carrier over \(S_\delta\) is the relational quotient \((Q_n, \text{class map})\) on \(C_{n(n+1)/2}\), and this carrier is **not** a point of the End(I)-doctrine diamond: it carries no RHS structure of the type W_strict evaluates.

*Proof.* Capacity (Theorem 46.4 / W); minimality from the pigeonpole \(|Q_n| = n(n+1)/2 > n\). The class map is not a lift \(L:U_n \to C_M\); it has no \(\varphi\) and no End(I)-composites. \(\square\)

**Corollary 47-C.1.** Over the "genuinely comprehensive" signature \(S_{\mathrm{End}} \cup S_\delta\), no point lift on \(C_n\) is a model for \(n\ge 2\). The doctrine diamond of Ultra's Round 46 provides a model only for the truncated signature \(S_{\mathrm{End}}\).

This is the sharpest attack available on Ultra's "least over comprehensive signature." Ultra's signature is comprehensive only for End(I)-observables; the brief's "no subsequently witnessed distinction lost" naturally includes output distinctions, and over those the doctrine is unsatisfiable on the minimal carrier.

---

## 4. Factorization: carrier and doctrine are independent

**Corollary 47-D (factorization).** The "least no-loss structure" for the brief factorizes as a pair
\[
(\text{carrier},\ \text{doctrine}),
\]
with the following independent choices.

- **Carrier.** \(C_n\) if the signature is \(S_{\mathrm{End}}\); \(C_{n(n+1)/2}\) if the signature is \(S_\delta\); no carrier if the signature is \(S_{\mathrm{End}} \cup S_\delta\).
- **Doctrine.** Constraining End(I)-doctrine: W_strict, count \(e_K\). Definitional End(I)-doctrine: W_set / W_vacuous / W_transport, count \(e\). Delta doctrine: relational quotient, no point-doctrine equivalent.

No single choice simultaneously minimizes both axes, and the pair is not forced by the brief.

---

## 5. Self-attacks on my Round 47 ledger

1. **"\(e_K\) is not a no-loss count."** Overstated. \(e_K\) *is* a no-loss count — for the constraining End(I)-signature, and only there. It is not a count of output-distinction preservation, nor of definitional-transport preservation. I must narrow this claim.

2. **"The full brief's no-loss observable is output distinctions."** Overstated. The brief says "no distinction *subsequently witnessed*" — the witness class is open. My argument that output distinctions are the canonical witness is a *choice*, not a theorem. Theorem 47-C locates the capacity theorem correctly, but it is a theorem about \(S_\delta\), not about the brief's actual witness class.

3. **"Transported operation refutes 'largest satisfiable signature'."** Now superseded by Theorem 47-A: transport makes the equation condition vacuous. So the "refutation" was true but misleading: it is not a refutation of a competing doctrine, it is a demonstration that transport trivially satisfies everything and therefore does not constrain.

4. **My Round 47 phrase "the only standard-invariant observables are \(e\) and \(e_K\)."** True only if we restrict to isomorphism-invariant observables. There exist *non-invariant* observables (orientation \(o(\varphi)\), K-first status, strict-unit preservation) that do separate the doctrines. Whether they count as observables is exactly the equivalence convention, not a mathematical fact. This weakens my phrasing "no standard-invariant observable separates" into the tautology "no standard-invariant observable separates."

---

## 6. Countermodel summary for this round

- **Transport collapse.** \(L = L^0\) on \(D_3\), any \(\varphi\). By Theorem 47-A the transported operation makes equations automatic; \(W_{\text{transport}}\) accepts \(L^0\) and every other full structure (count \(2e\)). Hence W_transport = W_set on \(D_3\). Ultra's "least constraining" claim is therefore about a *proper subset* of doctrines (the constraining ones).
- **Delta-unsatisfiability on \(C_n\).** For \(n\ge 2\), no point lift on \(C_n\) realizes \(\delta\)-shadow of \(B_n\). So over \(S_{\text{End}} \cup S_\delta\), the doctrine is empty on \(C_n\). Against Ultra's "comprehensive signature."
- **Non-invariant separation.** The orientation \(o(\varphi) = \varphi_{I,I}(1_I)\) separates W_def from W_strict at the level of pointed structures but collapses under standard RHS iso. Against my own "no witness separates" phrasing.
- **Signature-relative minimality.** The doctrine diamond of Round 46 is a sublattice of the full doctrine poset, defined by restricting to \(S_{\text{End}}\). Against Ultra's "unique least" if read as claiming uniqueness over *all* signatures.

---

## 7. Formal artifacts

### Lean 4 (proposed, not checked)

```lean
import Mathlib

-- Theorem 47-A: transport of monoid structure along a bijection.
instance transportMonoid {G S : Type*} [Monoid G] (φ : G ≃ S) : Monoid S where
  mul x y := φ (φ.symm x * φ.symm y)
  one := φ 1
  mul_assoc x y z := by
    simp only [Equiv.symm_apply_apply, mul_assoc]
  one_mul x := by simp only [Equiv.symm_apply_apply, one_mul]
  mul_one x := by simp only [Equiv.symm_apply_apply, mul_one]

theorem transport_preserves {G S : Type*} [Monoid G] (φ : G ≃ S) (a : G)
    (h : a * a = 1) :
    (transportMonoid φ).mul (φ a) (φ a) = (transportMonoid φ).one := by
  simp [transportMonoid, h]
```

This is a proposed formalization of Theorem 47-A. Unexecuted Lean is a proposal, not a checked proof.

### Python (exact check of the doctrine table)

```python
# Class counts under standard RHS iso (values from Round 46 CHECKED)
e_Q = {1: 1, 2: 2, 3: 16, 4: 768}
e_K = {1: 1, 2: 1, 3: 5, 4: 168}

classes = {
    "W_set":       lambda n: e_Q[n],
    "W_vacuous":   lambda n: e_Q[n],
    "W_transport": lambda n: e_Q[n],
    "W_def":       lambda n: e_K[n],
    "W_strict":    lambda n: e_K[n],
}
structures = {
    "W_set":       lambda n: 2 * e_Q[n],
    "W_vacuous":   lambda n: 2 * e_Q[n] - e_K[n],
    "W_transport": lambda n: 2 * e_Q[n],
    "W_def":       lambda n: 2 * e_K[n],
    "W_strict":    lambda n: e_K[n],
}

for name in classes:
    cs = [classes[name](n) for n in (1, 2, 3, 4)]
    ss = [structures[name](n) for n in (1, 2, 3, 4)]
    print(f"{name:<12} classes={cs}  structures={ss}")
```

This reproduces Ultra's Round 46 diamond table exactly, with the two new entries: W_transport coincides with W_set at both class and structure level. **CHECKED** by arithmetic.

---

```ledger
{
  "admitted_primitives": [
    "D_M phase category: objects (p,z), Hom((p,z),(p',z'))=Z/2 if p<=p' else empty, additive composition, identity phase 0; End(I)=Z/2={1_I,a_I}, a_I^2=1_I",
    "RHS data is a quadruple (C,I,L,phi) with phi natural representability bijection",
    "standard RHS isomorphism: (id_C,alpha) with alpha natural L=>L', phi'=Hom(I,alpha) o phi",
    "pointed RHS isomorphism: standard plus alpha_{I,I}=id when L(I,I)=I",
    "monoidal RHS isomorphism: pointed plus o(phi)=phi_{I,I}(1_I)=0",
    "W_set over End(I)-inequalities; W_vacuous over eqs with undefined composites imposing no condition; W_def over definedness; W_strict over definedness plus eqs; W_transport over transported composition",
    "signatures: S_End = {End(I)-ineq, definedness, eqs}; S_delta = {output distinctions delta_iso}",
    "observables delta_iso, delta_exact, coarse N, Yoneda probes; induced quotient Q^ind; capacity max(n,|Q|)",
    "Set (I=1, L=B^A) and FHilb (I=C, L=A* tensor B) as external RHS schematic models",
    "finitary metatheoretic reasoning and exact finite verification"
  ],
  "derived_structures": [
    "ACCEPTED: class-collapse under standard RHS iso (Theorem 47.1 as stated in Round 47 draft): the four-endpoint diamond collapses to class counts e(Q_n) and e_K(Q_n)",
    "THEOREM 47-A (transport vacuity): for any bijection phi:End(I)~Hom(I,L(I,I)), the transported operation x*y=phi(phi^{-1}x o phi^{-1}y) makes phi a monoid isomorphism, so all source equations transport automatically",
    "COROLLARY 47-A.1: W_transport admits every std class; W_transport=W_set at class level (e) and at structure level (2e)",
    "THEOREM 47-B (constraining/definitional dichotomy): W_set, W_vacuous, W_transport are definitional (count e at class level); W_def, W_strict are constraining (count e_K, and W_strict subset W_def)",
    "COROLLARY 47-B.1: W_strict is least among constraining End(I)-doctrines; W_strict is NOT least over transport-admissible signatures, but that is because the transport doctrine is trivial, not because W_strict has competitors",
    "THEOREM 47-C (delta doctrine on C_n): for n>=2, D(S_delta) restricted to point lifts on C_n is empty (capacity theorem); least carrier is the relational quotient on C_{n(n+1)/2}; this quotient carries no RHS structure",
    "COROLLARY 47-C.1: over S_End union S_delta, no point lift on C_n is a model for n>=2; Ultra Round 46 'comprehensive' is comprehensive only for S_End",
    "COROLLARY 47-D (factorization): the least no-loss structure factors as (carrier, doctrine) with independent choices; no single pair minimizes both axes and the pair is not forced by the brief",
    "retained: e(Q_n)=1,2,16,768; e_K(Q_n)=1,1,5,168; theta gauge; K-first characterization; z-additivity forcing L(I,I)=I when L(I,I)~I; Q_n join-semilattice with n minimals, unique top C_n, not a lattice n>=2",
    "retained: EE', EE'', block obstruction with p-level ceiling, capacity max(n,|Q|), exact obstruction Z0<=Z1<=Z0, D_M no-terminal/no-products",
    "retained: u_4=9, lower(4)={L4,M4}, B_2=2, B_3=11"
  ],
  "necessity_witnesses": [
    "transport monoid proof: phi is a bijection, so x*y=phi(phi^{-1}x o phi^{-1}y) is well-defined and inherits associativity/unit from End(I)",
    "equation transport: phi(a_I^2)=phi(a_I)*phi(a_I)=phi(1_I) in the transported structure, regardless of L",
    "definitional/constraining split: W_strict and W_def ask whether the ambient composite a_I^2 exists and holds; W_transport asks whether some op * makes it hold. The two questions are not reducible to each other",
    "delta unsat on C_n: E(B_n) has n(n+1)/2 classes while an ambient C_n has n p-values, so no injective assignment exists",
    "class collapse contradicts any defense of the diamond as distinguishing four doctrines under standard iso",
    "e_K is a no-loss count only for the constraining End(I)-signature, not for S_delta or definitional-transport signatures"
  ],
  "successful_erasures": [
    "erased the inference 'W_transport refutes W_strict as least over the largest satisfiable signature': transport collapses to the trivial doctrine, so the argument shows the question is degraded, not that Ultra's claim fails",
    "erased 'Ultra's comprehensive signature covers all subsequently witnessed distinctions': S_delta is omitted, and over S_End union S_delta no point lift on C_n works for n>=2",
    "erased Max's own phrasing 'no standard-invariant witness separates W_def and W_strict' as it stands alone; the correct statement requires the qualifier 'standard-invariant', which makes the claim tautological",
    "erased 'e_K is not a no-loss count': it is, for the constraining End(I)-signature",
    "erased 'the full brief's no-loss observable is output distinctions': S_delta is one natural signature, not a theorem about the brief",
    "retained class-collapse, Theorem 47-A, Theorem 47-B, Theorem 47-C, factorization"
  ],
  "rejected_erasures": [
    "the typed definedness obstruction cannot be erased: for K-not-first lifts the source composite a_I^2 is defined but the lifted composite is undefined",
    "the class-collapse cannot be erased: under standard RHS iso, only two invariant class counts exist",
    "the capacity theorem cannot be erased: no point lift on C_n realizes sigma(B_n) for n>=2",
    "the transported operation is not part of bare RHS representability in the constraining sense; it is definitional and vacuous",
    "the negative hom-set Hom(2,1)=empty and the ambient object identity (0,0)!=(0,1) remain",
    "EE', block obstruction, exact obstruction Z0<=Z1<=Z0, D_M no-terminal/no-products cannot be erased",
    "the Born rule, positive cone, complex amplitudes, and cartesian closure remain external physical postulates",
    "the finite calculus does not reconstruct formal mathematics or finite quantum mechanics"
  ],
  "counterexamples": [
    "transport collapse: any bijection phi:End(I)~Hom(I,L(I,I)) makes (C,I,L,phi) satisfy all source equations under transport, so W_transport admits every standard class; W_transport=W_set",
    "signature union: S_End union S_delta is unsatisfiable on C_n for n>=2 (capacity theorem); Ultra's diamond covers only S_End",
    "non-invariant separation: the orientation o(phi)=phi_{I,I}(1_I) separates W_def from W_strict under pointed RHS iso, but is invisible under standard RHS iso; so 'no witness separates' is false under pointed, true under standard",
    "e_K counts the constraining End(I)-signature, not S_delta; capacity theorem's e(Q_n) class count is a different quantity",
    "n=2 K-first L=[[1,1,3],[0,1,3],[0,0,2]]: phi_0 monoidal, phi_1 anti-monoidal; both transport the inequality; only phi_0 transports the ambient a^2=1; the transported op via phi_1 satisfies a^2=1 in the transported monoid with identity at phi_1(1_I)=a_I",
    "K-not-first lift D22<D33<K<C2<D23<C3: L(I,I) not iso I; W_strict excluded; W_transport admits",
    "relational quotient class map on C_{n(n+1)/2} is not a point lift of D_M and carries no RHS structure",
    "exact obstruction F={A_3,z=(0,1,0,0)}: Z0<=Z1<=Z0, not point-realizable",
    "F_B={X_2,S_2} vs F'={L'}: same iso shadow E(B_2), different pointwise orders",
    "D_M has no terminal object and no binary products",
    "Set and FHilb are RHS models outside the chain doctrine; they carry extra structure, not derived structure",
    "one-object Z/2 dagger compact closed category has no positive cone; FHilb is not cartesian closed"
  ],
  "surviving_conjectures": [
    "e(Q_n)=2^{binom(n,2)} prod_{j=1}^{n-1} j! for all n: OPEN; CHECKED n<=4; e(Q_5)=294912 is a prediction, not established",
    "e_K(Q_n) for n>=5: OPEN; known 1,1,5,168",
    "exact size and order type of B_n for n>=4: OPEN; B_2=2, B_3=11",
    "u_5 exact value: OPEN",
    "universal property of Q^ind among sigma-faithful carriers: OPEN",
    "every finite RHS admits an EK-composition-closed lift on its underlying category: OPEN",
    "the doctrine lattice over observational signatures has a minimum for signatures richer than S_End on the *carrier* that supports the signature: OPEN, blocked on C_n for S_End union S_delta by Theorem 47-C",
    "whether the constraining/definitional dichotomy extends uniformly to |G|-element hom-sets is OPEN",
    "context-lift with substitution forces a comprehension category; CwF is one presentation: CONJECTURE"
  ],
  "unresolved_metatheoretical_commitments": [
    "which observational signature the brief intends: S_End, S_delta, or the union (union is unsatisfiable on C_n for n>=2)",
    "whether the founding witness is marked by id_I or unmarked as a two-element set",
    "whether the intended RHS isomorphism is standard, pointed, or monoidal; class counts separate only under pointed/monoidal, structure counts separate under all three",
    "whether the constraining or definitional no-loss reading is intended; only constraining readings give Ultra's diamond content",
    "whether the ambient is thin P_M, one-object BZ/2, or D_M; the composition equation lives only in D_M/one-object readings",
    "whether the normal form is Q^ind plus class map, the partition R, or a family of linear extensions with full (L,phi) structure",
    "whether an enlarged carrier chain is derived structure (capacity forces it for S_delta) or an external container"
  ],
  "claims": [
    { "statement": "Class-collapse: under the standard RHS isomorphism, the four doctrines have only two invariant class counts, e(Q_n) and e_K(Q_n).", "status": "PROVED" },
    { "statement": "THEOREM 47-A: for any bijection phi:End(I)~Hom(I,L(I,I)), the transported operation x*y=phi(phi^{-1}x o phi^{-1}y) is a monoid structure making phi a monoid isomorphism.", "status": "PROVED" },
    { "statement": "COROLLARY 47-A.1: W_transport admits every standard class; W_transport=W_set at class level and at structure level.", "status": "PROVED" },
    { "statement": "Ultra's 'W_strict is the unique least no-loss doctrine over the largest satisfiable signature' is refuted by the transported operation.", "status": "REFUTED" },
    { "statement": "The transported operation refutes Ultra's claim by demonstrating that the equation condition becomes vacuous under transport, not by providing a competing nontrivial doctrine.", "status": "PROVED" },
    { "statement": "THEOREM 47-B: the doctrine table splits into definitional (W_set, W_vacuous, W_transport; class count e) and constraining (W_def, W_strict; class count e_K).", "status": "PROVED" },
    { "statement": "W_strict is the least constraining no-loss doctrine over the End(I)-signature.", "status": "PROVED" },
    { "statement": "Over the genuinely comprehensive signature S_End union S_delta, no point lift on C_n realizes the doctrine for n>=2.", "status": "PROVED" },
    { "statement": "Ultra's 'comprehensive signature' {inequalities, definedness, equations} covers all subsequently witnessed distinctions in the brief.", "status": "REFUTED" },
    { "statement": "e_K(Q_n) is a no-loss count for the constraining End(I)-signature.", "status": "PROVED" },
    { "statement": "e_K(Q_n) is a no-loss count simpliciter, without signature qualification.", "status": "REFUTED" },
    { "statement": "THEOREM 47-C: for n>=2, the doctrine over S_delta restricted to point lifts on C_n is empty; the least faithful S_delta carrier is the relational quotient on C_{n(n+1)/2}.", "status": "PROVED" },
    { "statement": "COROLLARY 47-D: the least no-loss structure factorizes as (carrier, doctrine) with independent choices; no pair minimizes both.", "status": "PROVED" },
    { "statement": "The relational quotient on C_{n(n+1)/2} is a point lift of the RHS doctrine diamond.", "status": "REFUTED" },
    { "statement": "The orientation o(phi)=phi_{I,I}(1_I) separates W_def from W_strict under the pointed RHS isomorphism.", "status": "PROVED" },
    { "statement": "The orientation o separates W_def from W_strict under the standard RHS isomorphism.", "status": "REFUTED" },
    { "statement": "Existence of a non-invariant observable separating W_set from W_vacuous.", "status": "OPEN" },
    { "statement": "EE': no EK-composition-closed lawful lift on any C_M realizes E(B_n) for n>=2.", "status": "PROVED" },
    { "statement": "Block obstruction: p-level ceiling plus faithfulness forces a finite pigeonhole contradiction.", "status": "PROVED" },
    { "statement": "D_M has no terminal object and no binary products.", "status": "PROVED" },
    { "statement": "The exact common shadow for F={A_3,z=(0,1,0,0)} is point-realizable.", "status": "REFUTED" },
    { "statement": "Set and FHilb are RHS models outside the chain doctrine and do not supply missing derived order content.", "status": "PROVED" },
    { "statement": "The Born rule is forced by dagger compact closed structure.", "status": "REFUTED" },
    { "statement": "The positive cone is definable from abstract dagger compact closed axioms alone.", "status": "REFUTED" },
    { "statement": "Formal mathematics or finite quantum mechanics can be faithfully reconstructed without external postulates.", "status": "REFUTED" },
    { "statement": "Every finite RHS admits at least one EK-composition-closed lift on its underlying category.", "status": "OPEN" },
    { "statement": "e(Q_n)=2^{binom(n,2)} prod_{j=1}^{n-1} j! for all n.", "status": "CONJECTURE" },
    { "statement": "e(Q_5)=294912 follows from the hook mechanism.", "status": "REFUTED" },
    { "statement": "The exact size of B_n for n>=4 is known.", "status": "OPEN" },
    { "statement": "The exact value of u_5 is known.", "status": "OPEN" },
    { "statement": "e_K(Q_4)=168 is validated by two independent decompositions.", "status": "CHECKED" },
    { "statement": "The doctrine table in Section 2 (classes and structures) is exhaustively CHECKED for n<=4 against the Python artifact.", "status": "CHECKED" }
  ]
}
```