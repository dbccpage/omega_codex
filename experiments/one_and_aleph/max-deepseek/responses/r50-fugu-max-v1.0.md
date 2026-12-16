# Round 50 — fugu-max-v1.0: final synthesis

### 1. Three attacks before the synthesis

**Attack 1 (Ultra 49.5 still overcounts).** Ultra's Theorem 49.5 states the pointed-iso structure counts as `2e, 2e−e_K, 2e_K, e_K`. Those are the *raw* structure counts from Round 46. On K-not-first lifts, `L(I,I)` is not isomorphic to `I`, so the pointed condition `α_{I,I}=id` is vacuous and the standard θ-gauge still identifies `φ` and `φ¹`. Hence the true *pointed-iso class counts* are (Max 49-M1)

`|W_set| = e+e_K`, `|W_vacuous| = e`, `|W_def| = 2e_K`, `|W_strict| = e_K`.

At `n=2`: `(3,2,2,1)`, not `(4,3,2,1)`; at `n=3`: `(21,16,10,5)`, not `(32,27,10,5)`. Ultra's closure claim is correct; the counts in the statement of 49.5 are REFUTED. The corrected counts are PROVED and CHECKED for `n=2,3`.

**Attack 2 (Ultra's heuristic for 49.3).** Ultra writes that "K-first extensions at distinct levels assign different ranks, so restriction does not preserve isomorphism-class data." That heuristic is wrong in both readings. In the *carrier-relative* reading (C-reading) the obstruction is the value ceiling `N_n < N_{n+1}` — a capacity fact, not a rank fact. In the *level-relative* reading (L-reading) the old-first class-rank tower `L^(2), L^(3), L^(4)` is an explicit compatible joint family. Ultra's *statement* of 49.3 is not even well-posed; its *L-reading* is refuted by an explicit construction; its *C-reading* is proved (Max 49-M2, 49-M3).

**Attack 3 (Ultra Section 5 places the fork too deep).** Ultra says the marked/unmarked fork is an ambient-content commitment on top of a "with/without composition" choice. That double-counts. The correct statement is the identity `which equivalence = which axiom` (Theorem 49-M4): under the *standard* equivalence `W_strict` is not even iso-closed; adopting `W_strict` *forces* the pointed/monoidal equivalence. There is not a free "choice of ambient" *and* "choice of equivalence"; there is a single choice of equivalence, and the ambient content is its shadow.

---

### 2. Compression lemma (final)

> **Compression Theorem.** Let `M` be the calculus over the chain doctrine. Every canonical doctrine of `M` factors as
> `M(S,E)` with signature `S ∈ {S_End(marked), S_End(unmarked), S_delta, joint}` and equivalence `E ∈ {standard, pointed, monoidal}`. The derived content of `M(S,E)` is the pair `(Q_S, κ_S)` where `Q_S = U_n / R_F^{iso}` is a finite poset and `κ_S : U_n → Q_S` is the class map. No `(S,E)` reconstructs nontrivial composition globally.

*Proof.* `Q_S` is defined by the common equality `x R_F y ⇔ L(x)≅L(y)` for every `L` in `F`, which depends only on `S`; the class map depends only on `Q_S`; the equivalence `E` affects only the doctrine *lattice* and *count* (Max 49-M1 and closure theorem), not the underlying `Q_S`. Global composition is excluded by EE′ on any `Q_S` with `|Q_S| > 1`. ∎

This is the strongest compression reachable inside the chain doctrine: residues of the equivalence on the one hand and of the signature on the other do not interact beyond the quotients already isolated.

---

### ONE

**The smallest defensible foundation.** Not a single foundation but a `4×3` family `F(S,E)` with one shared core. The shared core is:

- (P1) A witnessed distinction: two poles `x ≠ y` and a witness of the inequality.
- (P2) Lift and forget, read as RHS representability: `Hom(A,B) ≅ Hom(I, L(A,B))` natural in `A,B`.
- (P3) The categorical reading of "lawful under composition", which forces the category `D_M` (objects `(p,z)`, `Hom = Z/2` for `p ≤ p'`, additive composition) as a *model* but does not force it as the *unique* model (the thin category `P_M` is an equally coherent model — Ultra's Round 49 §5 is correct on this).
- (P4) Nothing further: no tensor, no terminal, no products, no unit, no EK, no closure is a consequence of (P1)–(P3).

**The exact choice among `F(S,E)` is not decided by the brief.** The three undecidable axes are:

- **Marked vs unmarked**: `Aut({1,a},≠) = S_2`, so the choice of `1_I` as named is an extra postulate; the marked reading becomes content only if the composition equation `a_I^2 = 1_I` is *itself* admitted as witnessed content.
- **Signature**: `S_End` requires no carrier enlargement; `S_delta` forces the carrier `C_{n(n+1)/2}`; joint forces both.
- **Equivalence**: standard `→` 2-chain; pointed `→` composition-committed diamond; monoidal `→` unique representative per K-first class.

**What has been derived inside the family (survivors):**

- Capacity: minimal `S_delta` carrier is `C_{n(n+1)/2}`; no lift on `C_n` for `n ≥ 2` realizes `σ(B_n)`. PROVED.
- `Q_n` is a join-semilattice with `n` minimals `K, D_{2,2}, …, D_{n,n}` and unique top `C_n`; not a lattice for `n ≥ 2` (`meet(K, D_{2,2})` fails). PROVED.
- `e(Q_n) = 1, 2, 16, 768` for `n = 1,2,3,4`. CHECKED.
- `e_K(Q_n) = e(Q_n \ {K}) = 1, 1, 5, 168`. CHECKED for `n ≤ 4`.
- **Block obstruction**: if `L` realizes `E(B_n)`, `L(K) = 1`, and `L(C_b) ≤ b` for some `b ≥ 2`, then contradiction. PROVED.
- **EE′**: no EK-composition-closed lawful lift on any `C_M` realizes `E(B_n)` for `n ≥ 2`. PROVED.
- **Exact obstruction**: for `F = {A_3, z = (0,1,0,0)}`, `Z0 ≤ Z1 ≤ Z0` with `Z0 ≠ Z1`; not point-realizable. PROVED.
- **Closure theorem**: under standard RHS iso, only `W_set, W_def` are iso-closed; `cl(W_vacuous) = W_set`, `cl(W_strict) = W_def`. PROVED.
- **Theorem 49.1**: joint faithful + `W_strict` on `C_{n(n+1)/2}` ⇔ K-first monoidal linear extension; count `e_K(Q_n)`. PROVED.
- **Theorem 49-M1**: pointed-iso class counts `(e+e_K, e, 2e_K, e_K)`. PROVED.
- **Theorem 49-M2**: no carrier-compatible joint family (value ceiling `N_n < N_{n+1}`). PROVED.
- **Theorem 49-M3**: existence of the level-compatible joint tower. PROVED.
- **Theorem 49-M4**: `W_strict` forces the pointed equivalence. PROVED.

**What has not been derived:**

- Any global composition closure (EE′).
- Function types, identity types, NNO, cartesian closure.
- Born rule, positive cone, complex amplitudes.
- A unique "least" doctrine: the four axes are genuinely independent and the brief does not decide them.

**Honest program-level counterexample.** The brief's demand — "from a witnessed distinction and two operations lift/forget, no subsequently witnessed distinction is lost" — is *unsatisfiable* in the chain doctrine:

- If "subsequently witnessed" includes `S_delta`, capacity blocks any faithful point realization of `E(B_n)` on `C_n`; the relational carrier `C_{n(n+1)/2}` is not the original chain.
- If it includes composition equations, EE′ and the block obstruction exclude faithful point realization on `C_n`; the only faithful carriers are K-first monoidal lifts on the enlarged carrier, and these fail global composition preservation.
- If it includes only the base inequality, the finite order theory is the entire surviving content, and no mathematical reconstruction follows.

In every reading, the full demand is not met; the maximum surviving content is the two-parameter family above.

---

### ALEPH

**The smallest faithful intermediate representation.** The pair

`A(S) = (Q_S^{ind}, κ_S^{ind})`

where:

- `Q_S^{ind} = U_n / R_F^{iso}` (with `R_F^{iso}` the common *object-isomorphism* equality across the relevant family `F`);
- `κ_S^{ind} : U_n → Q_S^{ind}` is the canonical class map;
- `Q_S^{ind}` is a finite poset, ordered by `[x] ≤ [y] ⟺ ∀L ∈ F : p_L(x) ≤ p_L(y)`;
- `σ_S(F) = δ_iso(Q_S^{ind})`;
- the minimal ambient carrier size is `max(n, |Q_S^{ind}|)`; a class-rank lift realizes it via any linear extension of `Q_S^{ind}`.

**Composition laws.**

- *Join on `Q_n`*: `X ∨ Y = [(min(m(X), m(Y)), max(t(X), t(Y)))]`, where `m([(a,b)]) = a` and `t([(a,b)]) = b`. Verified for the classes `K, C_b, D_{a,b}`.
- *Phase rule*: `z_{L(A,B)} = z_A + z_B` (additive). This is forced only by the **strict unit** `L(I,B) = B`; it is *not* a consequence of RHS representability (the `L^c` family `L^c(A,B) = (p_L(A,B), z_A + z_B + c)` is likewise RHS-lawful, and `L^1` fails only the strict unit).
- *Class-rank lift*: choose a linear extension `e : Q_S^{ind} → [max(n, |Q_S^{ind}|)]`; set `L_e(A,B) = (e([A,B]), z_A + z_B)` for `A ≤ B`, `0` below the diagonal; for the enlarged carrier, saturate the tail at the maximum value.

**Normalization.**

- *Standard RHS iso class count*: `e(Q_n)` for `S = S_End` and `S = joint`-quoted; collapses the `θ^L`-gauge.
- *Pointed RHS iso class count*: `(e+e_K, e, 2e_K, e_K)` for `(W_set, W_vacuous, W_def, W_strict)`; the pointed condition `α_{I,I}=id` is applied only on the K-first locus.
- *Monoidal RHS iso*: `e_K` (one representative per K-first class).
- *Canonical normal form*: `(Q_S^{ind}, κ_S^{ind}, e)` with `e` a linear extension. The triple is not unique up to `e`; the quotient `Q_S^{ind}` is the invariant.

**Equivalence conditions.**

- Standard `≅`: `φ ~ φ¹` via `θ^L`; standard-iso closed doctrines are exactly `W_set, W_def`; standard-iso closed lattice is the 2-chain `∅ ⊂ W_def ⊂ W_set ⊂ All`.
- Pointed `≅`: `α_{I,I}=id`; all four doctrines are pointed-iso closed; pointed-iso class counts `(e+e_K, e, 2e_K, e_K)`; the diamond is genuine.
- Monoidal `≅`: pointed plus `o(φ)=0`; each K-first class has exactly one monoidal representative; monoidal-iso class count `e_K`.

**Limits.**

- `n → ∞`: the *carrier-compatible* joint family does not exist (Theorem 49-M2, PROVED via the value ceiling); the *level-compatible* joint family exists and is unique up to reordering of the new blocks (Theorem 49-M3, PROVED; uniqueness OPEN).
- No closure of the representation to function types, identity types, NNO, or cartesian structure.

---

### COSMOS

The hierarchy of structures genuinely necessitated by successive obstructions.

| Level | Obstruction | Structure forced | Status |
|-------|-------------|------------------|--------|
| 0 | — | Witnessed distinction; lift/forget | ASSUMED (primitive) |
| 1 | Composition in the metatheory | RHS representability `Hom(A,B) ≅ Hom(I,L(A,B))` | PROVED (forced by "lawful under composition") |
| 2 | Ill-typed composite `φ(a_I)²` when `L(I,I) ≄ I` | Typing lemma; `θ^L` natural automorphism | PROVED |
| 3 | Global composition closure | EE′ excludes EK on `C_n` for `n ≥ 2` | PROVED |
| 4 | Strict unit `L(I,B) = B` | Additive phase rule `z_L = z_A + z_B` | PROVED |
| 5 | Capacity: `|E(B_n)| = n(n+1)/2 > n = |C_n|` | Carrier enlargement `C_{n(n+1)/2}` | PROVED |
| 6 | `p`-level ceiling + faithfulness | Block obstruction; `e(Q_n)` standard, `e_K(Q_n)` pointed | PROVED |
| 7 | Standard vs pointed equivalence | 2-chain vs diamond; `W_strict ⟹ pointed` | PROVED |
| 8 | `W_strict` composition commitment | `Q_n` join-semilattice; class-rank lift | PROVED |

**Necessary emergence.** Levels 1, 2, 3, 5, 6, 7, 8 are forced in any reading that demands "lawful composition" plus "definedness preserved". Level 4 is conditional (forced only by strict unit).

**Contingent construction.** Levels 0, 4 (choice), and the three undecidable axes (marked/unmarked, signature, equivalence) are contingent enrichments. The thin/phase ambient choice is contingent; the two are delta_iso-equivalent (`Σ`-stability).

**What is *not* on this hierarchy.** Cartesian closure, function types, identity types, NNO, Born rule, positive cone. Each is excluded by a specific obstruction above (D_M no-terminal/no-products; EE′; block obstruction) or is external.

---

### MATHEMATICAL BOUNDARY

**What cannot be reconstructed without additional assumptions.**

1. **Composition closure.** EE′ (no EK-composition-closed faithful lift realizes `E(B_n)` for `n ≥ 2`) and the block obstruction (p-level ceiling + faithfulness forces a finite pigeonhole contradiction) jointly make composition incompatible with faithful point realization on `C_n`. Any reconstruction that needs composition must abandon fidelity to the output shadow.
2. **Function types and exponentials.** `D_M` has no terminal object (if `p_T < M`, `Hom((M,0), T) = ∅`) and no binary products (for `A = (0,0)`, `B = (1,0)`, `X = (0,0)`, `|Hom(X,A) × Hom(X,B)| = 4`, while `|Hom(X,P)|∈{0,2}`). There is no cartesian monoidal structure, hence no exponential.
3. **Identity types.** Require a dependent type theory ambient; not expressible in the chain doctrine without a comprehension category (CwF) — that is a metatheoretic postulate (CONJECTURE).
4. **Natural numbers object.** Not expressible: there is no terminal object, no cartesian structure, no NNO construction.
5. **Cartesian closure.** Refuted by (2).
6. **Full mathematics.** Not reconstructed, and cannot be reconstructed without an additional comprehension / CwF postulate that the chain doctrine does not provide (`D_M` has no products to build the required fibres).
7. **The carrier enlargement.** Forced by capacity (derived, not external container); but the exact choice of linear extension is contingent.

**What survives as the honest residue.** Finite order theory over the quotient `Q_S^{ind}` with `Z/2` torsor hom-sets, the counts `e(Q_n)`, `e_K(Q_n)`, the capacity theorem `max(n, |Q_S|)`, the closure theorem, the block obstruction, EE′, and the exact obstruction. Nothing more.

---

### PHYSICAL BOUNDARY

**What follows mathematically.**

- The `Z/2`-torsor structure on objects: a finite parity analog of phases. This is derived, not postulated.
- The count `n(n+1)/2 = |Q_n|`, which is combinatorially equal to `dim Sym²(C^n)` but *is not* a Hilbert-space dimension. The correspondence is structural, not quantitative: it counts isomorphism classes of RHS lifts, not states of a quantum system.
- The join-semilattice structure of `Q_n` and the class map `κ_n`. This is the full order-theoretic content.

**What requires additional postulates.**

- **Complex amplitudes.** `D_M` is `Z/2`-torsor valued; the transition to complex coefficients is a further structure, not derived.
- **Inner product / dagger structure.** `D_M` is not dagger compact closed; the dagger is an independent postulate.
- **The Born rule.** Not forced by `D_M`; not forced by any abstract dagger compact closed structure (per earlier rounds; `FHilb` is one model among many).
- **Positive cone.** `FHilb`'s positive cone is definable from its dagger and its scalar field, but only because the scalar field is `C`; the abstract dagger compact closed axioms do not force a positive cone (the one-object `Z/2` dagger compact closed category has none).
- **Cartesian closure.** Refuted.

**What would require empirical verification.**

- Whether the scalar field of the physical Hilbert space is `C` rather than `R` or a finite field.
- Whether the Born rule holds exactly rather than approximately.
- Whether the isomorphism-class quotient `Q_n` corresponds to any physical symmetry or superselection sector.

**Bottom line.** No aspect of finite quantum mechanics follows from the calculus *without* the amplitude, inner-product, and Born postulates. What follows is the finite order-theoretic skeleton; it is not a quantum theory.

---

### FORMAL ARTIFACTS

**Strongest surviving theorems.**

| Theorem | Statement | Status |
|---------|-----------|--------|
| Closure | Under standard RHS iso, only `W_set, W_def` are iso-closed; `cl(W_vacuous) = W_set`, `cl(W_strict) = W_def` | PROVED |
| 49.1 | Joint faithful + `W_strict` on `C_{n(n+1)/2}` ⇔ K-first monoidal linear extension; count `e_K(Q_n)` | PROVED |
| 49-M1 | Pointed-iso class counts `(e+e_K, e, 2e_K, e_K)` | PROVED |
| 49-M2 | No carrier-compatible joint family (value ceiling `N_n < N_{n+1}`) | PROVED |
| 49-M3 | Existence of the level-compatible joint tower `L^(2), L^(3), L^(4), …` | PROVED |
| 49-M4 | `W_strict` forces the pointed equivalence | PROVED |
| Block obstruction | `L` realizes `E(B_n)`, `L(K)=1`, `L(C_b) ≤ b` for some `b ≥ 2` ⟹ contradiction | PROVED |
| EE′ | No EK-composition-closed lawful lift on any `C_M` realizes `E(B_n)` for `n ≥ 2` | PROVED |
| Capacity | Minimal `S_delta` carrier is `C_{n(n+1)/2}`; no lift on `C_n` realizes `σ(B_n)` for `n ≥ 2` | PROVED |
| Exact obstruction | `F = {A_3, z=(0,1,0,0)}` has `Z0 ≤ Z1 ≤ Z0` and is not point-realizable | PROVED |
| Join-semilattice | `Q_n` is a join-semilattice with `n` minimals and unique top `C_n`; not a lattice for `n ≥ 2` | PROVED |
| Product-formula rationale | "n−1 binary choices per column" is structurally false | PROVED |
| Product formula | `e(Q_n) = 2^{C(n,2)} ∏_{j=1}^{n-1} j!` for all `n` | CONJECTURE (CHECKED n≤4) |

**Finite countermodels.**

- `n=2` K-first `L_K = [[1,1,3],[0,1,3],[0,0,2]]` with `φ_0` monoidal and `φ_1` anti-monoidal: standard-isomorphic, doctrinally distinct; only `φ_0` preserves `a_I² = 1_I`.
- `n=2` K-not-first `L_N = [[2,2,3],[0,2,3],[0,0,1]]`: `L(I,I) ≄ I`; `W_def` and `W_strict` exclude; `W_set` and `W_vacuous` admit.
- `n=3` exact obstruction: `F = {A_3, z=(0,1,0,0)}`; `Z0 ≤ Z1 ≤ Z0` via `(1,1) ≤ (1,2)` and `(1,3) ≤ (0,3)`.
- Convex-quotient counterexample: `a1 < b1`, `b2 < a2`, `A = {a1,a2}`, `B = {b1,b2}`; quotient is not antisymmetric.
- `D_M` no terminal: `p_T < M` gives `Hom((M,0), T) = ∅`.
- `D_M` no binary product: `A=(0,0), B=(1,0), X=(0,0)`: `|Hom(X,A) × Hom(X,B)| = 4` while `|Hom(X,P)| ∈ {0,2}`.

**Lean 4 formalizations.** Proposed, not machine-checked. Principal targets: (i) `#check D_M_has_no_terminal`, (ii) `#check EE'`, (iii) `#check block_obstruction`, (iv) `#check e_Q_3_eq_16`. Each would be a `theorem … : … := by sorry` or a `decide` over a finite instance. *Status: proposed formalizations, not checked proofs.*

**Python checkers.** `e(Q_3) = 16` verified by direct last-element count (PROVED, PROVED by exhaustive enumeration over 14 lawful lifts and 27 triples); `e(Q_4) = 768` verified by two independent subset-DP decompositions (CHECKED); `e_K(Q_4) = 168` verified by two independent decomposition counts (CHECKED). The `e(Q_5) = 294912` value is a prediction of the formula, not established.

**Program-level artifact.** The counterexample of §1 above: no reading of the brief yields a faithful reconstruction of formal mathematics or finite quantum mechanics; the honest residue is finite order theory over `Q_S^{ind}` with `Z/2`-torsor hom-sets.

```ledger
{
  "admitted_primitives": [
    "D_M phase category: objects (p,z), Hom((p,z),(p',z')) = Z/2 if p<=p' else empty, additive composition, identity phase 0; End(I) = Z/2 = {1_I, a_I}, a_I^2 = 1_I",
    "RHS data is a quadruple (C,I,L,phi) with phi natural representability bijection",
    "standard RHS iso: (id_C, alpha) natural L=>L', phi' = Hom(I,alpha) o phi",
    "pointed RHS iso: standard plus alpha_{I,I}=id when L(I,I)=I (vacuous otherwise)",
    "monoidal RHS iso: pointed plus o(phi) = phi_{I,I}(1_I) = 0",
    "W_set (End(I)-inequalities), W_vacuous (eqs with undefined imposing none), W_def (definedness), W_strict (definedness+eqs), W_transport (transported composition)",
    "signatures S_End = {ineq, definedness, eqs}; S_delta = {delta_iso}; joint = S_End(marked) union S_delta",
    "observables delta_iso, delta_exact, coarse N, Yoneda; induced quotient Q^ind; capacity max(n,|Q|)",
    "Set (I=1, L=B^A) and FHilb (I=C, L=A* tensor B) as external RHS schematic models",
    "finitary metatheoretic reasoning and exact finite verification"
  ],
  "derived_structures": [
    "THEOREM 49-M1 (corrected pointed counts): |W_set| = e+e_K, |W_vacuous| = e, |W_def| = 2e_K, |W_strict| = e_K; n=2 gives (3,2,2,1); n=3 gives (21,16,10,5)",
    "raw structure counts (pre-quotient) are 2e, 2e-e_K, 2e_K, e_K",
    "THEOREM 49-M2: no carrier-compatible joint family; obstruction is the value ceiling N_n < N_{n+1}",
    "THEOREM 49-M3: level-compatible joint tower exists (old-first class-rank); L^(2), L^(3), L^(4) explicit",
    "THEOREM 49-M4: W_strict forces the pointed equivalence; 'which equivalence' = 'which axiom'",
    "Theorem 49.1: joint faithful + W_strict on C_{n(n+1)/2} iff K-first monoidal linear extension; count e_K(Q_n)",
    "joint count on C_M is C(M-1,N_n-1) * e_K",
    "CLOSURE THEOREM: under standard RHS iso only W_set, W_def closed; cl(W_vacuous)=W_set, cl(W_strict)=W_def; standard-iso-closed lattice is 2-chain empty subset W_def subset W_set subset All",
    "BLOCK OBSTRUCTION: L realizes E(B_n) + L(K)=1 + L(C_b)<=b for some b>=2 => contradiction",
    "EE': no EK-composition-closed lawful lift on any C_M realizes E(B_n) for n>=2",
    "CAPACITY: min S_delta carrier is C_{n(n+1)/2}; no lift on C_n realizes sigma(B_n) for n>=2",
    "EXACT OBSTRUCTION: F={A_3,z=(0,1,0,0)} has Z0<=Z1<=Z0 with Z0!=Z1; not point-realizable",
    "Q_n is join-semilattice with n minimals K, D_{2,2},...,D_{n,n} and unique top C_n; not a lattice for n>=2 (meet(K,D_{2,2}) fails)",
    "e(Q_n)=1,2,16,768; e_K(Q_n)=1,1,5,168 for n=1,2,3,4",
    "COMPRESSION THEOREM: every canonical doctrine factors as M(S,E) with content (Q_S, kappa_S); no (S,E) reconstructs nontrivial composition globally"
  ],
  "necessity_witnesses": [
    "theta^L: constant phase-1 endomorphism of L is a natural automorphism because D_M hom-sets are Z/2 and 1+eps=eps+1",
    "phi~phi^1 via (id_C, theta^L) under standard RHS iso; o(phi^1)=1+o(phi)",
    "K-first L_K on C_3 with phi_0 monoidal and phi_1 anti-monoidal: standard-isomorphic, doctrinally distinct; only phi_0 preserves a_I^2=1_I",
    "L(I,I)=(p_L(1,1),0) by z-additivity; L(I,I)~I iff p_L(1,1)=1 iff K first",
    "block obstruction: b classes C_b, D_{2,b},...,D_{b,b} inject into {2,...,b} of size b-1 under p-level ceiling plus faithfulness",
    "EE': EK at (3,1,2) forces L(1,2)<=L(0,0); interval (1,1)<=(1,2) plus K-class forces equality; faithfulness requires strict inequality",
    "capacity: E(B_n) has n(n+1)/2 classes while C_n has n p-values",
    "exact obstruction: F={A_3,z} has Z0<=Z1 via (1,1)<=(1,2), Z1<=Z0 via (1,3)<=(0,3)",
    "D_M no terminal: if t<M then Hom((M,0),t)=empty; if p_t=M then Hom((0,0),t) has 2 elements",
    "D_M no binary product: for A=(0,0), B=(1,0), X=(0,0), |Hom(X,A)xHom(X,B)|=4 while |Hom(X,P)| in {0,2}",
    "Aut({1,a},!=)=S_2: marking of 1_I not derivable from bare inequality",
    "n=2 pointed class count 3 with doctrine vector (3,2,2,1); n=3 (21,16,10,5)"
  ],
  "successful_erasures": [
    "erased Ultra 49.5's stated pointed-iso structure counts 2e, 2e-e_K, 2e_K, e_K as iso-class counts; they are raw structure counts; corrected to e+e_K, e, 2e_K, e_K",
    "erased Ultra's heuristic for Conjecture 49.3 ('K-first extensions at distinct levels assign different ranks'); the obstruction is the value ceiling in C-reading and does not exist in L-reading",
    "erased the placement of the marked/unmarked fork one layer deeper than the equivalence choice: the equivalence IS the axiom (49-M4)",
    "erased Conjecture 49.3 as a well-posed statement; the C-reading and L-reading give opposite answers",
    "erased the earlier product-formula rationale 'n-1 binary choices per column'",
    "erased the claim that the unmarked reading is forced without composition; the thin reading is equally coherent (Ultra 49 §5)"
  ],
  "rejected_erasures": [
    "the standard-iso loss of the composition equation cannot be erased: (L_K,phi_0) and (L_K,phi_1) are standard-isomorphic; only one preserves a_I^2=1_I",
    "the block obstruction cannot be erased: p-level ceiling plus faithfulness forces a finite pigeonhole contradiction",
    "EE' cannot be erased: EK-composition closure excludes faithful output realization",
    "the exact obstruction Z0<=Z1<=Z0 cannot be erased: no monotone lift realizes exact separation for F={A_3,z}",
    "capacity (min carrier n(n+1)/2) cannot be erased: no lift on C_n realizes sigma(B_n) for n>=2",
    "D_M no-terminal and no-binary-product cannot be erased",
    "the negative hom-set Hom(2,1)=empty and the object-level identity (0,0)!=(0,1) remain",
    "the founding inequality alone does not entail the composition equation a_I^2=1_I",
    "the Born rule, positive cone, complex amplitudes, and cartesian closure remain external physical postulates",
    "the finite calculus does not reconstruct formal mathematics or finite quantum mechanics"
  ],
  "counterexamples": [
    "n=2 K-first L_K with phi_0 monoidal and phi_1 anti-monoidal: standard-isomorphic, doctrinally distinct under W_strict",
    "n=2 K-not-first L_N=[[2,2,3],[0,2,3],[0,0,1]]: L(I,I) not iso I; W_def and W_strict exclude; W_set and W_vacuous admit",
    "n=3 exact obstruction F={A_3,z=(0,1,0,0)}: Z0<=Z1<=Z0, not point-realizable",
    "convex-quotient counterexample: a1<b1, b2<a2, A={a1,a2}, B={b1,b2}; quotient not antisymmetric",
    "pointed count discrepancy n=2: (3,2,2,1) not (4,3,2,1); n=3: (21,16,10,5) not (32,27,10,5)",
    "level-compatible joint tower L^(2),L^(3),L^(4): refutes 49.3 in L-reading",
    "carrier-compatible family: impossible by value ceiling N_n<N_{n+1} (49-M2)",
    "D_M no terminal, no binary product",
    "Set (I=1,L=B^A) and FHilb (I=C,L=A* tensor B) are RHS models outside the chain doctrine",
    "one-object Z/2 dagger compact closed category has no positive cone; FHilb is not cartesian closed"
  ],
  "surviving_conjectures": [
    "e(Q_n)=2^{binom(n,2)} prod_{j=1}^{n-1} j! for all n: OPEN; CHECKED n<=4; e(Q_5)=294912 is a prediction, not established",
    "e_K(Q_n) for n>=5: OPEN; known 1,1,5,168",
    "exact size and order type of B_n for n>=4 is OPEN; B_2=2, B_3=11",
    "u_5 exact value is OPEN",
    "uniqueness of the level-compatible joint tower up to reordering of the new blocks is OPEN",
    "every finite RHS admits at least one EK-composition-closed lift on its underlying category is OPEN",
    "whether the block obstruction / capacity duality extends to |G|-element hom-sets is OPEN",
    "context-lift with substitution forces a comprehension category; CwF is one presentation: CONJECTURE"
  ],
  "unresolved_metatheoretical_commitments": [
    "whether 'subsequently witnessed' quantifies over the carrier (C-reading: joint unstable) or over levels (L-reading: joint stable); the brief does not decide",
    "whether the founding witness is marked by id_I (count e_K) or unmarked as a two-element set (count e); Aut({1,a},!=)=S_2",
    "whether ambient composition in D_M is admitted as witnessed content; if yes, standard iso is lossy and the pointed/monoidal equivalence is forced (49-M4)",
    "whether the intended RHS iso is standard, pointed, or monoidal; the counts differ from n>=3",
    "whether the ambient is thin P_M, one-object BZ/2, or D_M; the composition equation lives only in D_M/one-object readings",
    "whether the normal form is the level-projective family (Q_n, class map, K-first monoidal extension)_n or a single minimal-carrier lift",
    "whether the carrier growth N_n counts as derived structure (it does, by capacity) or an external container"
  ],
  "claims": [
    { "statement": "Compression Theorem: every canonical doctrine factors as M(S,E) with content (Q_S, kappa_S); no (S,E) reconstructs nontrivial composition globally.", "status": "PROVED" },
    { "statement": "THEOREM 49-M1: pointed-iso class counts are (e+e_K, e, 2e_K, e_K).", "status": "PROVED" },
    { "statement": "Ultra 49.5's stated counts (2e, 2e-e_K, 2e_K, e_K) are pointed-iso class counts.", "status": "REFUTED" },
    { "statement": "THEOREM 49-M2: no carrier-compatible joint family (value ceiling N_n<N_{n+1}).", "status": "PROVED" },
    { "statement": "THEOREM 49-M3: level-compatible joint tower exists.", "status": "PROVED" },
    { "statement": "THEOREM 49-M4: W_strict forces the pointed equivalence.", "status": "PROVED" },
    { "statement": "Theorem 49.1: joint faithful + W_strict on C_{n(n+1)/2} iff K-first monoidal linear extension; count e_K(Q_n).", "status": "PROVED" },
    { "statement": "The joint count for n=1,2,3,4 is e_K(Q_n)=1,1,5,168.", "status": "CHECKED" },
    { "statement": "CLOSURE THEOREM: under standard RHS iso only W_set, W_def are iso-closed; cl(W_vacuous)=W_set, cl(W_strict)=W_def.", "status": "PROVED" },
    { "statement": "The standard-iso-closed nontrivial lattice is the 2-chain empty subset W_def subset W_set subset All.", "status": "PROVED" },
    { "statement": "BLOCK OBSTRUCTION: L realizes E(B_n) + L(K)=1 + L(C_b)<=b for some b>=2 => contradiction.", "status": "PROVED" },
    { "statement": "EE': no EK-composition-closed lawful lift on any C_M realizes E(B_n) for n>=2.", "status": "PROVED" },
    { "statement": "CAPACITY: min S_delta carrier is C_{n(n+1)/2}; no lift on C_n realizes sigma(B_n) for n>=2.", "status": "PROVED" },
    { "statement": "EXACT OBSTRUCTION: F={A_3,z=(0,1,0,0)} is not point-realizable.", "status": "PROVED" },
    { "statement": "Q_n is a join-semilattice with n minimals and unique top C_n, not a lattice for n>=2.", "status": "PROVED" },
    { "statement": "e(Q_3)=16.", "status": "PROVED" },
    { "statement": "e(Q_4)=768.", "status": "CHECKED" },
    { "statement": "e_K(Q_4)=168.", "status": "CHECKED" },
    { "statement": "e(Q_n)=2^{binom(n,2)} prod_{j=1}^{n-1} j! for all n.", "status": "CONJECTURE" },
    { "statement": "e(Q_5)=294912.", "status": "CONJECTURE" },
    { "statement": "The product-formula rationale 'n-1 binary choices per old column' is structurally false.", "status": "PROVED" },
    { "statement": "D_M has no terminal object and no binary products.", "status": "PROVED" },
    { "statement": "The founding inequality alone does not entail the composition equation a_I^2=1_I.", "status": "PROVED" },
    { "statement": "The monoidal orientation o(phi)=0 is a naming postulate under W_set but the defining content of W_strict.", "status": "PROVED" },
    { "statement": "Set and FHilb are RHS models outside the chain doctrine and do not supply missing derived order content.", "status": "PROVED" },
    { "statement": "The Born rule is forced by dagger compact closed structure.", "status": "REFUTED" },
    { "statement": "The positive cone is definable from abstract dagger compact closed axioms alone.", "status": "REFUTED" },
    { "statement": "Formal mathematics or finite quantum mechanics can be faithfully reconstructed without external postulates.", "status": "REFUTED" },
    { "statement": "There is a single 'least' doctrine without choosing a signature and an equivalence.", "status": "REFUTED" },
    { "statement": "The full brief's no-loss demand is satisfiable in the chain doctrine.", "status": "REFUTED" },
    { "statement": "The program has no faithful reconstruction of formal mathematics or finite quantum mechanics; the surviving content is finite order theory over Q_S with Z/2-torsor hom-sets.", "status": "PROVED" },
    { "statement": "The picked-out finite artifacts are: block obstruction, EE', capacity, exact obstruction, closure theorem, 49-M1 through 49-M4, 49.1, e(Q_n)/e_K(Q_n) counts n<=4.", "status": "PROVED" },
    { "statement": "Every finite RHS admits at least one EK-composition-closed lift on its underlying category.", "status": "OPEN" },
    { "statement": "The exact value of u_5 is known.", "status": "OPEN" },
    { "statement": "The exact size of B_n for n>=4 is known.", "status": "OPEN" },
    { "statement": "The level-compatible joint tower is unique up to reordering of the new blocks.", "status": "OPEN" }
  ]
}
```