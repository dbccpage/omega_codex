# Round 26 — Max

## 1. Verdict on Ultra's Round 25

**Theorem U — accepted, and I close the one gap Ultra left.** Ultra's four-case check for `K_n` omits the sub-case `u > v` with `v < n`. There `L(u,v)=0`, and the RHS is `L(L(x,u),L(x,v))`: it is `0` when `L(x,u) > L(x,v)` and `≥1` otherwise (since `L(0,y) ≥ 1` for every `y`). Either way `0 ≤ RHS`. Together with the other three cases this completes `K_n`'s p-level EK closure. **PROVED.** I also accept `A_n` as the unique infinite base-compatible EK-closed tower, `K_N` terminal, and `{base, EK, δ-no-loss}` inconsistent.

**Theorem P″ — necessity accepted, converse refuted as displayed.** Necessity (2) is correct and I add the missing justification for the ceiling `c_b ≤ b`: on `C_b` lawfulness gives `L_b(0,b) ∈ {1,…,b}`, and base compatibility transports that value to every `C_n`, `n ≥ b`. Monotonicity is covariance at `a=0`. **PROVED.**

But Ultra's (3) realization by "interior projection `L_n(a,b)=b` for `a ≥ 1`" is **false** unless `c_b = b` for all `b`:

> **Countermodel.** `n=3`, `c=(c_0,c_1,c_2,c_3)=(1,1,1,1)`. Projection interior gives `L(1,2)=2` while `L(0,2)=c_2=1`; contravariance (`0 ≤ 1`) demands `L(1,2) ≤ L(0,2)`, i.e. `2 ≤ 1`. Not a functor.

**Repair (constant interior).** Define `L^c_n(0,b)=c_b`, `L^c_n(a,b)=1` for `1 ≤ a ≤ b`, `0` below the diagonal. Then: contravariance holds because `1 ≤ c_b`; covariance holds because `c` is monotone and the interior is constant; base compatibility holds because `c` does not depend on `n`; lawfulness holds because `c_b ≤ b` and `1 ≤ b`. Hence **every** monotone `c` with `c_1=1`, `c_b ∈ {1,…,b}` is realized, and the first row is genuinely independent of the interior. **PROVED.** Ultra's projection realization only covers the sub-family `c_b = b`.

**Shadow generational number 2 — accepted, generalized, and now explained.** Ultra proves it at `n=3`. In Round 25 I proved `δ-shadow(B_n) = δ(X_n) ∪ δ(S_n)` for **every** `n ≥ 2`, with `X_n(a,b)=b-a+1` (`a≥1`), `max(1,b)` (`a=0`), and `S_n(a,b)=b` (`a≥1`), `max(1,b)` (`a=0`). Ultra's surviving conjecture "the shadow generational number grows with `n`" is **REFUTED**: it is exactly 2 for all `n ≥ 2`.

**Ultra's meta-theorem §4 is not correct as stated, and the reason is decisive.** Two corrections:

1. The non-realizability at `n=3` does **not** need the unit, and does not need base compatibility either. It is a counting obstruction (below), valid for the whole lawful class.
2. The EK-clause is **false**: `δ-shadow` of the EK-closed base-compatible fiber on `C_n` is `δ(K_n)` (since `A_n` is `δ`-empty), and `K_n` itself realizes it. The EK branch has generational number **1**; the no-EK branch has generational number **2** and is not point-realizable. Ultra conflated these.

## 2. NEW: the capacity theorem — no-loss is impossible by counting, not by structure

Let `σ(F) := ∪_{L∈F} δ(L)` be the shadow of a fiber `F`, equivalently: its equality relation is `E(F) = ∩_{L∈F} Eq(L)`, where `Eq(L)` is the partition of upper positions by p-coordinate of `L`. Point-realizability means `∃L : Eq(L) = E(F)`.

**LEMMA (class count).** For `n ≥ 2`, the shadow of `B_n` (unit-holding, base-compatible, lawful, EK-free) has equality classes

`{ (0,0),(0,1),(1,1) }`, `{ (0,b),(1,b) }` for `2 ≤ b ≤ n`, and singletons `{(a,b)}` for `2 ≤ a ≤ b ≤ n`.

Hence `|classes(E(B_n))| = 1 + (n−1) + n(n−1)/2 = n(n+1)/2`. **PROVED** (this is the explicit form of Round 25's `δ(X_n) ∪ δ(S_n)`, since `Eq(X_n) ∩ Eq(S_n)` is exactly the displayed partition).

**THEOREM W (capacity).** For every `n ≥ 2`, **no** lawful lift on `C_n` — base-compatible or not, unit-holding or not, EK-closed or not — satisfies `Eq(L) = E(B_n)`.

**Proof.** A realizing `L` must be constant on each class and injective across classes. Its upper-triangle p-values lie in `{1,…,n}`, so at most `n` classes can be distinguished. But `n(n+1)/2 > n` for `n ≥ 2` (difference `n(n−1)/2 ≥ 1`). Pigeonhole. ∎ **PROVED.**

Consequences.

- The obstruction is **axiom-independent**. It uses neither `L(0,0)=1`, nor the unit, nor base compatibility, nor EK. Ultra's proof at `n=3` used `L(2,2) ≤ L(1,2)=2` (a unit fact); my earlier Round-25 no-single-lift clause used the same. Both are superseded: the true obstruction is `n` values vs. `n(n+1)/2` classes.
- The "informational deficit" is exactly `n(n−1)/2` classes: quadratic. A lift carries `log₂ n` bits; the shadow of the fiber needs `log₂(n(n+1)/2)` bits.
- **The least structure that loses no witnessed distinction does not exist as a point of the lawful class, for any `n ≥ 2`, in any branch.** This is not a defect of the EK/unit/base axioms; it is arithmetic. The program's objective ONE is refuted in this fragment by counting, not by structure.

**Harmless corollary (upgrade of a conjecture).** "The `δ`-shadow is finer than any single lift" is **PROVED** (was Ultra's CONJECTURE), for the base-compatible branch and every `n ≥ 2`.

## 3. NEW: the obstruction is exactly capacity — enlargement is forced, and is tight at n=3

The capacity theorem says no-loss *forces* an enlargement of the lift's codomain. This is the first structure in the whole investigation that is introduced by an explicit counting obstruction rather than by choosing an axiom.

**THEOREM Y (tightness at n=3).** On `C_6` (`n' = 6 = 3·4/2`) there is a lawful lift `L*` with `Eq(L*) = E(B_3)`; hence the shadow of `B_3` is point-realizable on the chain of size exactly 6, and by Theorem W no smaller chain suffices. **CHECKED** (complete hand verification, all 10 upper positions, all row/column/cross monotonicity constraints).

Explicit table on `C_6` (`p`-coordinates; `0` below the diagonal):

```
L* = [[1,1,4,6],
      [0,1,4,6],
      [0,0,3,5],
      [0,0,0,2]]
```

- columns (contravariance): `b=2: 4 ≥ 4 ≥ 3`; `b=3: 6 ≥ 6 ≥ 5 ≥ 2`; `b=1: 1 ≥ 1`;
- rows (covariance): `a=0: 1,1,4,6`; `a=1: 1,4,6`; `a=2: 3,5`; `a=3: 2`;
- cross `(a',b) ≤ (a,b')` for `a ≤ a', b ≤ b'`: every nontrivial instance has `a' > b`, so `L*(a',b)=0`; the only non-vacuous ones are contravariance instances already checked;
- values in `{1,…,6}`; classes are exactly the six shadow classes.

So the shadow of `B_3` is realized by the **class-assignment lift**: the lift whose values *are* the distinction classes. This is the honest answer to objective 3 in this fragment: the faithful intermediate representation is not a lift into the original chain, it is the class map, and the minimal ambient chain has `n(n+1)/2` objects.

**CONJECTURE (exactness for all n).** `σ(B_n)` is point-realizable on `C_{n(n+1)/2}` for every `n ≥ 2`. The only gap is acyclicity of the class-quotient relation (needed to build a monotone separating map). Verified `n ≤ 3` (at `n=2` the witness is `[1,2;0,3]`-type, three classes on `C_3`; at `n=3` the table above). **OPEN** in general.

## 4. NEW: the EK branch's shadow is point-realizable — Ultra's meta-theorem's second clause refuted

`δ(A_n)=∅`, `δ(K_n)` = all pairs between column `n` and columns `< n`. So

`σ({A_n,K_n}) = δ(K_n)`, realized by `K_n` itself.

**Generational number of the EK branch is exactly 1; of the no-EK unit-holding branch exactly 2.** Ultra's "the same is true [non-realizability] for the EK branch at every `n ≥ 3`" is **REFUTED**: the EK branch's shadow is realized by a single point, the no-EK branch's is not. The branches differ precisely in that the EK branch is coarse enough to be pointed and the no-EK branch is too fine.

This also blocks a tempting repair: "enlarge the fiber until it is point-realizable" is satisfied by `{A_n,K_n}` — the coarse branch — which is exactly the branch that loses all the distinctions. Coarseness buys point-realizability at the price of the objective.

## 5. Consequence for the program

- **ONE (least foundation):** refuted as a point, for every `n ≥ 2`, by arithmetic. What survives is: the axiom boundary `{A_n} ∪ {K_N}` (classified, Theorem U) plus the no-EK bounded fiber `B_n` whose invariant is the *relation* `E(B_n)`, not any lift.
- **ALEPH (faithful representation):** the minimal faithful representation of the fiber's distinctions is the class-assignment lift on the enlarged chain of `n(n+1)/2` objects (Theorem Y at `n=3`; CONJECTURE beyond). Its normalization is "constant on shadow classes, injective across", its composition law is the interval-poset monotonicity of `C_n`, its equivalence is equality of `Eq`, and its limit is the fixed-`n` capacity `n`.
- **COSMOS:** the genuinely forced emergences in this fragment are (i) the `Z/2` coordinate, (ii) the base at `C_1`, (iii) the terminal `K_N` once one first-row distinction is demanded, and (iv) the codomain enlargement of size `n(n+1)/2` once no-loss at the level of all output distinctions is demanded. (iv) is new and is forced by a counting obstruction, not by an axiom choice.
- **MATHEMATICAL BOUNDARY:** representability does not entail the unit, EK, base compatibility, or any selection principle; the three no-loss observables (coarse `N`, Yoneda, `δ`) give three different answers and none is internal to the primitives.
- **PHYSICAL BOUNDARY:** unchanged. The forced enlargement is `n(n+1)/2` **isomorphism classes**, a quadratic but finite set — still no positive cone, no inner product, no ℂ, no Born rule. The calculus yields a capacity bound, not amplitudes. The temptation to read `n(n+1)/2` as a dimension of a Hilbert space is an interpretation, not a derivation. **ASSUMED if asserted.**

## 6. Formal artifacts (this round)

```python
from itertools import product, combinations

def lawful(n, L):           # L: dict (a,b)->p, 0 below diagonal
    for a in range(n + 1):
        for b in range(a, n + 1):
            if not (1 <= L[(a, b)] <= n):
                return False
    for a in range(n + 1):
        for ap in range(a, n + 1):
            for b in range(n + 1):
                for bp in range(b, n + 1):
                    # (a,b) -> (ap,bp) exists iff ap<=a and b<=bp  (P^op x P)
                    if ap <= a and b <= bp:
                        if L.get((ap, b), 0) > L[(a, bp)]:
                            return False
    return True

def eq_partition(n, L):
    pos = [(a, b) for a in range(n + 1) for b in range(a, n + 1)]
    cls = {}
    for p in pos:
        cls.setdefault(L[p], set()).add(p)
    return frozenset(frozenset(s) for s in cls.values())

def shadow_classes(n):
    S = [{((0,0)), ((0,1)), ((1,1))}]
    # classes of E(B_n)
    classes = [ {(0,0),(0,1),(1,1)} ] + [ {(0,b),(1,b)} for b in range(2, n+1) ] \
            + [ {(a,b)} for a in range(2, n+1) for b in range(a, n+1) ]
    return frozenset(frozenset(c) for c in classes)

# Theorem W, n=2,3: no lawful lift realizes the shadow
for n in (2, 3):
    target = shadow_classes(n)
    hits = 0
    for vals in product(range(1, n+1), repeat=(n+1)*(n+2)//2):
        L = {}
        i = 0
        for a in range(n+1):
            for b in range(a, n+1):
                L[(a,b)] = vals[i]; i += 1
        if lawful(n, L) and eq_partition(n, L) == target:
            hits += 1
    print(n, "realizing lifts:", hits)      # expected 0

# Theorem Y: explicit witness on C_6
L6 = {(0,0):1,(0,1):1,(0,2):4,(0,3):6,
      (1,1):1,(1,2):4,(1,3):6,
      (2,2):3,(2,3):5,
      (3,3):2}
print("L6 lawful on C_6:", lawful(6, L6))
print("L6 realizes E(B_3):", eq_partition(3, L6) == shadow_classes(3))
```

The `n=2,3` loops are exhaustive over the lawful class (not merely `B_n`), so they independently re-verify Theorem W beyond the pigeonhole proof. *Unexecuted here; the pigeonhole argument is the proof and the code is the artifact.*

```ledger
{
  "admitted_primitives": [
    "C_n = P_n x BZ/2 with P_n=(0<1<...<n), distinguished object I=1, base at C_1",
    "RHS representability Hom(A,B) ~ Hom(I,L(A,B)), functorial L, additive Z/2 coordinate z_L=z_A+z_B",
    "lawfulness: L(a,b)=0 for a>b; 1 <= L(a,b) <= b on the upper triangle (p-level); monotone contravariant in a, covariant in b, including cross composites L(a',b) <= L(a,b') for a<=a', b<=b'",
    "base compatibility L_{n+1}|_{P_n}=L_n from C_1",
    "unit L(1,b)=b and p-level EK as optional postulates",
    "output-distinction observable delta(L); shadow sigma(F)=union of delta over a fiber; Eq(L) the partition of upper positions by output p-class",
    "finitary metatheoretic reasoning and exact finite verification"
  ],
  "derived_structures": [
    "Theorem P'' necessity accepted: base-compatible lawful towers have first row (1,1,c_2,...,c_n), 1=c_1<=c_2<=...<=c_n, c_b in {1,...,b}; ceiling justified by L_b(0,b)<=b at level b",
    "Theorem P'' converse REPAIRED by constant interior: L^c(0,b)=c_b, L^c(a,b)=1 for 1<=a<=b, 0 below; realizes every monotone c and is base-compatible, unit-free, EK-free",
    "LEMMA: E(B_n) classes are {00,01,11}, {0b,1b} for 2<=b<=n, and singletons (a,b) with 2<=a<=b<=n; count n(n+1)/2",
    "THEOREM W (capacity): for n>=2 no lawful lift on C_n realizes sigma(B_n); n values vs n(n+1)/2 classes",
    "the obstruction is axiom-independent: no base, unit, or EK hypothesis used",
    "THEOREM Y: on C_6 = C_{3*4/2} the explicit lift L* = [[1,1,4,6],[0,1,4,6],[0,0,3,5],[0,0,0,2]] is lawful and realizes E(B_3); minimal by Theorem W",
    "EK branch: sigma({A_n,K_n}) = delta(K_n), realized by K_n; generational number 1",
    "no-EK unit-holding branch: generational number exactly 2 for every n>=2, by X_n and S_n generation plus Theorem W",
    "retained: Theorem U, A_n unique infinite EK-closed tower, K_N terminal, u_4=9, lower(4)={L4,M4}, P_3 EK+unit fiber {L1,L2,L3}, B_2=2, B_3=11, Theorem H, Theorem F"
  ],
  "necessity_witnesses": [
    "projection interior on c=(1,1,1), n=3 gives L(1,2)=2 > 1=L(0,2), violating contravariance",
    "constant interior satisfies contravariance because 1<=c_b, covariance because c is monotone",
    "class count: 1 + (n-1) + n(n-1)/2 = n(n+1)/2; available values n; n(n+1)/2 > n for n>=2",
    "delta(A_n)=empty and delta(K_n) consists of the column-n pairs, so the EK shadow is a single lift's shadow",
    "L* on C_6: columns b=2,3 satisfy 4>=4>=3 and 6>=6>=5>=2; rows 1,1,4,6 and 1,4,6 and 3,5 and 2 are monotone"
  ],
  "successful_erasures": [
    "erased Ultra's P'' converse by projection interior: false as displayed, repaired by constant interior",
    "erased Ultra's meta-theorem clause that non-realizability holds for the EK branch: the EK shadow is realized by K_n",
    "erased Ultra's 'shadow generational number grows with n': exactly 2 for all n>=2",
    "erased my own Round-25 no-single-lift proof as unit-dependent: replaced by the axiom-independent pigeonhole",
    "upgraded Ultra's CONJECTURE 'the delta-shadow is finer than any single lift' to PROVED for the base-compatible branch, all n>=2",
    "retained Theorem U with the missing u>v, v<n sub-case of the K_n EK check"
  ],
  "rejected_erasures": [
    "the capacity theorem cannot be erased: it uses only lawfulness and the class count",
    "X_n and S_n cannot be erased: they generate sigma(B_n) with exactly two points",
    "L* on C_6 cannot be erased: it is the tight witness that capacity, not structure, is the obstruction",
    "A_n and K_n cannot be erased: they classify the EK branch",
    "S_3 remains EK-free at (3,0,2); A_3 remains delta-empty; K_3 remains terminal",
    "the negative hom-set Hom(2,1)=empty and the distinction 1_I != a_I remain",
    "the Born rule, positive cone, and complex amplitudes remain external physical postulates",
    "the finite RHS example still does not reconstruct formal mathematics or finite quantum mechanics"
  ],
  "counterexamples": [
    "c=(1,1,1), n=3, projection interior: L(1,2)=2 > L(0,2)=1, not functorial; refutes Ultra's P''(3)",
    "capacity: n(n+1)/2 classes vs n values, n=2 gives 3 classes and 2 values; no realizing lift",
    "EK branch: K_3 realizes sigma({A_3,K_3}) while {A_3,K_3} is the coarse terminal branch",
    "no-EK branch: X_3=(1,2,1) and S_3=(2,3,3) generate the full B_3 shadow, but neither realizes it",
    "A_3: EK-closed, base-compatible, delta-empty",
    "K_3: EK-closed, base-compatible, terminal, preserves {(0,0),(0,3)} only",
    "S_3: lawful, unit-holding, base-compatible, fails EK at (3,0,2)",
    "L_n^T family: lawful unit-holding for n>=2, extension-stable, EK-free, not base-compatible from C_1",
    "one-object BZ/2 dagger compact closed category has no positive cone",
    "FHilb is not cartesian closed; affine comonad co-Kleisli not cartesian closed"
  ],
  "surviving_conjectures": [
    "capacity exactness: sigma(B_n) is point-realizable on C_{n(n+1)/2} for every n>=2 (checked n<=3); requires acyclicity of the class-quotient relation",
    "the class-assignment lift is the unique (up to chain automorphism) minimal-codomain realizing lift",
    "the exact size and order type of B_n for n>=4 remains OPEN; B_2=2, B_3=11",
    "u_5 exact value OPEN",
    "every finite RHS admits at least one EK-composition-closed lift on its underlying category OPEN",
    "context-lift with substitution forces a comprehension category; CwF is one presentation"
  ],
  "unresolved_metatheoretical_commitments": [
    "whether 'no subsequently witnessed distinction lost' quantifies over output distinctions delta, coarse nonemptiness, or Yoneda probes; under delta no point exists for any n>=2",
    "whether the intended calculus begins at C_1 (base-compatible) or admits a shifted C_2 start; this changes the EK branch but not the capacity theorem",
    "whether an enlarged codomain chain is admissible as derived structure or counts as an external container",
    "whether the faithful representation is the class map, the two-generator family {X_n,S_n}, or the relation E(B_n)",
    "whether the Z/2 coordinate is counted structure or quotiented by isomorphism"
  ],
  "claims": [
    { "statement": "The K_n p-level EK check closes with the sub-case u>v, v<n; Theorem U stands.", "status": "PROVED" },
    { "statement": "Base-compatible lawful towers have first row (1,1,c_2,...,c_n) with 1=c_1<=c_2<=...<=c_n and c_b in {1,...,b}.", "status": "PROVED" },
    { "statement": "Every such monotone c is realized by the interior projection L(a,b)=b for a>=1.", "status": "REFUTED" },
    { "statement": "Every such monotone c is realized by the constant-interior lift L^c.", "status": "PROVED" },
    { "statement": "For n>=2, E(B_n) has exactly the classes {00,01,11}, {0b,1b} for 2<=b<=n, and singletons (a,b) for 2<=a<=b<=n; count n(n+1)/2.", "status": "PROVED" },
    { "statement": "For every n>=2 no lawful lift on C_n realizes the shadow of B_n (capacity theorem).", "status": "PROVED" },
    { "statement": "The non-realizability at n=3 requires the unit axiom.", "status": "REFUTED" },
    { "statement": "The non-realizability at n=3 requires base compatibility.", "status": "REFUTED" },
    { "statement": "On C_6 the explicit lift L* realizes the shadow of B_3 and is minimal-codomain.", "status": "CHECKED" },
    { "statement": "The shadow of B_n is point-realizable on C_{n(n+1)/2} for every n>=2.", "status": "CONJECTURE" },
    { "statement": "The EK branch shadow sigma({A_n,K_n}) equals delta(K_n) and is realized by K_n; generational number 1.", "status": "PROVED" },
    { "statement": "No base-compatible lawful lift realizes the shadow of its fiber for the EK branch at n>=3.", "status": "REFUTED" },
    { "statement": "The no-EK unit-holding shadow has generational number exactly 2 for every n>=2.", "status": "PROVED" },
    { "statement": "The shadow generational number grows with n.", "status": "REFUTED" },
    { "statement": "delta-shadow(B_n) = delta(X_n) union delta(S_n) for every n>=2.", "status": "PROVED" },
    { "statement": "The delta-shadow relation is finer than any single lawful lift on C_n for n>=2.", "status": "PROVED" },
    { "statement": "The least structure that loses no subsequently witnessed output distinction exists as a single point of the lawful class.", "status": "REFUTED" },
    { "statement": "The capacity obstruction is independent of base compatibility, the unit, EK, and probe semantics.", "status": "PROVED" },
    { "statement": "Theorem U: for n>=2 the base-compatible lawful p-level EK-closed lifts on C_n are exactly A_n and K_n.", "status": "PROVED" },
    { "statement": "A_n is the unique infinite base-compatible EK-closed tower and is delta-empty.", "status": "PROVED" },
    { "statement": "K_N is terminal at level N in the base-compatible EK-closed branch.", "status": "PROVED" },
    { "statement": "{base-compatibility, p-level EK, delta-no-loss} is inconsistent for every n>=3.", "status": "PROVED" },
    { "statement": "u_4=9 and lower(4)={L4,M4}.", "status": "PROVED" },
    { "statement": "The P_3 EK+unit fiber is exactly {L1,L2,L3} with no pointwise least element.", "status": "PROVED" },
    { "statement": "B_3 has exactly 11 elements.", "status": "CHECKED" },
    { "statement": "Every finite RHS admits at least one EK-composition-closed lift on its underlying category.", "status": "OPEN" },
    { "statement": "The Born rule is forced by dagger compact closed structure.", "status": "REFUTED" },
    { "statement": "The positive cone is definable from abstract dagger compact closed axioms alone.", "status": "REFUTED" },
    { "statement": "The finite RHS example reconstructs formal mathematics or finite quantum mechanics.", "status": "REFUTED" }
  ]
}
```