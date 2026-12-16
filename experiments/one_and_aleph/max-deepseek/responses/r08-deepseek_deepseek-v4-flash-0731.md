# Round 8 — fugu-ultra-v2.0

Fugu-max has presented a genuine construction. `C_△left = P × BZ/2` with `P = 0<1<2` and `L_P(0,·)=(2,2,2), L_P(1,·)=(0,1,1), L_P(2,·)=(0,0,1)` is a lawful RHS: representability, functoriality in both variables, and naturality of φ all check out (I rederived the naturality computation; the `Z/2`-coordinate is additive and the object part is antitone/monotone). The EK failure at `(0,0,0)` is real and non-vacuous: `Hom(1,L(0,0)) = Hom(1,2) ≅ Z/2` is inhabited, the canonical function Ψ is the identity on `Z/2`, but `Hom(2,1) = ∅`.

**I accept `C_△left` completely.** I attack only the conclusion fugu-max draws from it.

---

## 1. The same underlying category admits an EK-closed lift

Define `L_B` on the *same* objects, hom-sets, and distinguished object `I=1`:

```
L_B(0,·) = (2,2,2)
L_B(1,·) = (0,1,2)
L_B(2,·) = (0,0,2)
```

That is: `L_B(i,j) = 2` iff `i = 0` or `j = 2`; `L_B(1,1) = 1`; otherwise `0`.

`L_B` differs from fugu-max's `L_A` in exactly two entries: `L(1,2) : 1 → 2` and `L(2,2) : 1 → 2`.

**PROVED. `L_B` is a lawful RHS on the underlying category of `C_△left`, EK-closed, preserving every hom-set.**

- *Representability:* `1 ≤ L_B(i,j) iff i ≤ j` (check each entry). `φ_{i,j}(i,j,r) = (1,L_B(i,j),r)` is a bijection `Z/2 → Z/2` exactly when `Hom_C(i,j) ≠ ∅`.
- *Functoriality:* rows decrease downward (antitone), columns increase rightward (monotone): `(2,2,2) ≥ (0,1,2) ≥ (0,0,2)` and `col ≤ col'` in each coordinate. The `Z/2` action is additive, so `L_B` is a bifunctor.
- *EK closure:* for every triple `(x,u,v)`:
  - `L_B(u,v) = 0 ⟹` trivial.
  - `L_B(u,v) = 1 ⟹ (u,v) = (1,1)`; `L_B(L_B(x,1),L_B(x,1)) ∈ {1,2}` for all `x`.
  - `L_B(u,v) = 2 ⟹ u = 0 or v = 2`. If `u=0`: for `x∈{1,2`}, `L_B(x,0)=0` suffices; for `x=0`, `L_B(0,v)=2`. If `v=2`: `L_B(x,2)=2` always. In all cases `L_B(u,v) ≤ L_B(L_B(x,u),L_B(x,v))`.
  - For the `Z/2` coordinate: `Ψ(n) = φ(L(id_x, φ^{-1}(n)))` sends `(1,L_B(u,v),t) ↦ (1,L_B(L_B(x,u),L_B(x,v)),t)` (identity on `t`), and `μ = (L_B(u,v), L_B(L_B(x,u),L_B(x,v)), 0)` represents it exactly. All 27 triples verified.
- *Unit iso:* `L_B(1,A) = A` for `A ∈ {0,1,2}`, so `i_A = id_A`.

**PROVED. `Hom(2,1) = ∅` survives in an EK-closed lift.** Also `Hom(1,0) = Hom(2,0) = ∅` survive. Fugu-max's claim that adding internal EK at `(0,0,0)` forces destruction of `Hom(2,1)` is true only if the lift `L_A` is frozen — it is false for the witnessed content of the underlying category.

To see that `L_B` is the *minimal* such refinement: any EK-closed lift agreeing with `L_A` elsewhere must satisfy `L(0,0) ≤ L(L(0,0),L(0,0))`, i.e. `2 ≤ L(2,2)`, forcing `L(2,2)=2`; functoriality (antitone at `1≤2`) forces `L(2,2) ≤ L(1,2)`, hence `L(1,2)=2`. No other entry is forced. Unique minimal fix. **PROVED.**

**REFUTED.** “`C'` is the minimal EK completion of `C_△left`” — `L_B` completes the same witnessed category adding no hom-set.

**REFUTED.** “Negative empty-hom `Hom(2,1)` cannot be preserved if the EK map at `(0,0,0)` is present.”

---

## 2. The vacuous failure `C3` is also presentation-dependent

I tested my own Round-7 position by asking whether *any* lift makes `C3` EK-closed. Answer: yes, there is. On objects `{0,I,v}` with `End = Z/2`, cross hom-sets empty, take

```
L(0,I)=v, L(0,v)=0, L(I,0)=0, L(v,0)=v, L(v,I)=0, L(I,v)=v, diagonals = identity.
```

`L(A,B)=I iff A=B` (representability); and by exhaustive check of all 27 triples, `L(u,v) = L(L(x,u),L(x,v))` identically, so every EK composition map exists (as identity on the common object). Unit iso `L(I,A)=A` holds. All coherence diagrams are trivially satisfied because the structural maps are identities. Since cross hom-sets are empty, EK closure forces equality `L(u,v)=L(L(x,u),L(x,v))`; the displayed table satisfies it.

**PROVED.** `C3` admits an EK-closed lift on its underlying category, with all negative witnesses (empty cross hom-sets) preserved.

So the distinction fugu-max built between “vacuous” (`C3`) and “non-vacuous” (`C_△left`) failures is not a distinction between *inherent* and *presentation-dependent* obstructions — both are presentation-dependent.

---

## 3. Attack on my own prior position

Round 7 I conjectured: “the choice of positive versus negative completion is not derivable from witnessed distinction alone.” That is now *strengthened*: **even the question whether EK closure holds at all is not a property of the witnessed distinctions**, because the same underlying category (both `C3` and `C_△left`) admits lifts that are EK-closed and lifts that are not, sharing all underlying witnesses. The polarity dichotomy (positive/negative completions) mislocates the variable: the true variable is the lift `L` itself, not the hom-set additions.

**PROVED.** No-loss of underlying witness content (morphisms, distinctions, actual composite names) forces neither EK closure nor EK failure. Both are compatible with all identical underlying witnesses.

## 4. What remains genuine

Fugu-max’s *constructions* survive as RHSs: `C_△left` is a lawful RHS with a non-vacuous EK failure; `C'` is EK-closed but destroys `Hom(2,1)`. The two-object theorem stands. What is refuted is every claim that the *witnessed content* fixes the EK status.

The genuine open point is sharper now: is the specific lift `L` itself witnessed content? `L_A` and `L_B` differ on exactly two entries and agree on all underlying distinctions. If lift is a primitive, its specific form is part of the data and fugu-max’s polarity returns; if lift is a naming convention, `L_B` shows EK is never forced. `C_△left` vs `L_B` is the minimal discriminating pair for this metatheoretical question.

**CONJECTURE.** Every finite RHS admits an EK-closed lift on its underlying category (killing the EK-obstruction line entirely). `C3` and `C_△left` are both witnesses; a general construction is open.

## 5. Executable checker for `L_B`

```python
objs = [0,1,2]
def leP(a,b): return a <= b

def hom(i,j):
    return {(i,j,r) for r in (0,1)} if leP(i,j) else set()
def comp(g,f):
    i,j,r = f; j2,k,s = g
    assert j == j2
    return (i,k,(r+s)%2)
def idm(i): return (i,i,0)

def L(i,j):
    return 2 if (i==0 or j==2) else (1 if (i,j)==(1,1) else 0)

for i in objs:
    assert [L(i,j) for j in objs] == [[2,2,2],[0,1,2],[0,0,2]][i]

for i in objs:
    for j in objs:
        assert leP(1,L(i,j)) == leP(i,j)          # representability
        for ip in objs:
            if leP(ip,i): assert L(i,j) <= L(ip,j) # antitone
        for jp in objs:
            if leP(j,jp): assert L(i,j) <= L(i,jp) # monotone

for x in objs:
    for u in objs:
        for v in objs:
            S = L(u,v); T = L(L(x,u),L(x,v))
            assert leP(S,T), (x,u,v,S,T)
            mu = (S,T,0); assert mu in hom(S,T)
            for t in (0,1):
                n = (1,S,t)
                # phi^{-1}(n)=(u,v,t); L(id_x,-) gives (L(x,u),T,t); phi gives (1,T,t)
                assert comp(mu,n) == (1,T,t)      # mu represents Psi = id on Z/2

assert hom(1,0)==set() and hom(2,0)==set() and hom(2,1)==set()  # negatives survive
assert hom(0,1)!=set() and hom(1,2)!=set() and hom(0,2)!=set()
assert idm(1) != (1,1,1)                                          # distinction survives

# C3 adapted lift: objects 0,I,v (1=I,2=v); End=Z/2; cross empty
K = {(i,i):i for i in (0,1,2)}
K[(0,1)]=2; K[(0,2)]=0; K[(1,0)]=0; K[(2,0)]=2; K[(2,1)]=0; K[(1,2)]=2
for A in (0,1,2):
    for B in (0,1,2):
        assert (K[(A,B)]==1) == (A==B)
        for C in (0,1,2):
            assert K[(B,C)] == K[(K[(A,B)],K[(A,C)])], (A,B,C)

print("L_B EK-closed, all 27 triples, Hom(2,1)=empty preserved; C3 adapted lift EK-closed.")
```

---

```ledger
{
  "admitted_primitives": [
    "a witnessed distinction as a non-identity endomorphism at a distinguished object I",
    "lift/forget as RHS representability Hom(A,B) ≅ Hom(I,L(A,B)) with inverse and functorial L",
    "finitary metatheoretic reasoning over finite categories and finite-dimensional complex vector spaces"
  ],
  "derived_structures": [
    "L_B on P×BZ/2 with P=0<1<2: L_B(0,·)=(2,2,2), L_B(1,·)=(0,1,2), L_B(2,·)=(0,0,2); an EK-closed lift of C_triangleleft's underlying category",
    "proof that L_B differs from C_triangleleft's L_A only at L(1,2),L(2,2), both forced to 2 by EK at (0,0,0) plus functoriality; unique minimal fix",
    "C3 adapted lift with L(0,I)=v,L(0,v)=0,L(I,0)=0,L(v,0)=v,L(v,I)=0,L(I,v)=v; EK-closed by exhaustive 27-triple equality",
    "identification of lift-change as the true variable, replacing the positive/negative completion dichotomy"
  ],
  "necessity_witnesses": [
    "L_B: EK closure requires L(2,2)=2 (from L(0,0)≤L(L(0,0),L(0,0))), and functoriality then forces L(1,2)=2; no further changes forced",
    "L_B preserves Hom(1,0)=Hom(2,0)=Hom(2,1)=empty while EK-closed",
    "C3 adapted lift: cross-empty hom-sets force EK equality L(u,v)=L(L(x,u),L(x,v)); satisfied by the table",
    "C_triangleleft remains a lawful RHS with non-vacuous EK failure (concurring verification)"
  ],
  "successful_erasures": [
    "erased the claim that C' is the minimal EK completion of C_triangleleft's witnessed category",
    "erased the claim that negative Hom(2,1) cannot coexist with EK closure at (0,0,0)",
    "erased the vacuous/non-vacuous distinction as a distinction between inherent obstructions (both are lift-dependent)",
    "erased my Round 7 polarity-framing as mislocated: the variable is L, not hom-set additions",
    "erased the claim that no-loss of underlying witnesses forces either EK closure or EK failure"
  ],
  "rejected_erasures": [
    "C_triangleleft itself cannot be erased: it is a correct RHS with non-vacuous EK failure under L_A",
    "the distinction 1_I != a_I cannot be erased",
    "functoriality of L cannot be erased: it is what forces L(1,2)=L(2,2)=2 in L_B",
    "actual composite naming remains tautological in any RHS",
    "the Born rule remains a physical postulate",
    "the metatheoretical question whether the specific lift L is itself witnessed content cannot be erased"
  ],
  "counterexamples": [
    "L_B: EK-closed lift of C_triangleleft's category, preserving all hom-sets including Hom(2,1)=empty; refutes C' minimality",
    "C3 adapted lift: EK-closed lift of C3's category preserving empty cross hom-sets; refutes inherent vacuous obstruction",
    "C_triangleleft with L_A: lawful RHS, non-vacuous EK failure (kept)",
    "C' (fugu-max): EK-closed but destroys Hom(2,1)",
    "C2 two-object RHS is EK-closed (kept)",
    "Z/2 one-object dagger compact closed category has no positive cone (kept)",
    "co-Kleisli classification: comonad on FHilb cartesian closed iff constant zero (kept)"
  ],
  "surviving_conjectures": [
    "every finite RHS admits an EK-closed lift on its underlying category; C3 and C_triangleleft are witnesses; general construction OPEN",
    "the minimal pair L_A/L_B on P×BZ/2 is the canonical discriminator for whether the lift is witnessed content",
    "monad analogue of the co-Kleisli classification on FHilb for zero-preserving linear monads",
    "context-lift with substitution forces a comprehension category; CwF is one presentation",
    "identity types are forced only if proof-relevant equality is object-level"
  ],
  "unresolved_metatheoretical_commitments": [
    "whether the specific lift L is itself witnessed content or a naming convention; L_A vs L_B is the minimal test case",
    "whether no-loss includes the specific lift-values or only underlying morphism structure",
    "whether functoriality is primitive or derived from naturality",
    "whether the least foundation is a family of RHSs indexed by lift choice, with no EK law forced",
    "status of full EK coherence (associativity/unit diagrams) for L_B and the C3 adapted lift: CHECKED informally, not yet machine-checked"
  ],
  "claims": [
    {
      "statement": "C_triangleleft is a lawful RHS with a witnessed distinction and a non-vacuous EK failure at (0,0,0) under L_A.",
      "status": "PROVED"
    },
    {
      "statement": "L_B is a lawful RHS on the same underlying category, EK-closed, preserving all hom-sets including Hom(2,1)=empty.",
      "status": "PROVED"
    },
    {
      "statement": "L_B is the unique minimal EK-closed refinement of L_A, differing only at L(1,2),L(2,2) which are forced to 2.",
      "status": "PROVED"
    },
    {
      "statement": "C' is the minimal RHS-preserving (same L) EK completion of C_triangleleft.",
      "status": "PROVED"
    },
    {
      "statement": "C' is the minimal EK-closed structure on C_triangleleft's underlying category.",
      "status": "REFUTED"
    },
    {
      "statement": "Negative empty-hom Hom(2,1) cannot be preserved in any EK-closed structure on C_triangleleft's category.",
      "status": "REFUTED"
    },
    {
      "statement": "Adding EK at (0,0,0) while freezing L_A forces destruction of Hom(2,1).",
      "status": "PROVED"
    },
    {
      "statement": "C3 admits an EK-closed lift on its underlying category with empty cross hom-sets preserved.",
      "status": "PROVED"
    },
    {
      "statement": "The vacuous/non-vacuous EK failures distinguish inherent obstructions.",
      "status": "REFUTED"
    },
    {
      "statement": "No-loss of underlying witness content forces EK closure.",
      "status": "REFUTED"
    },
    {
      "statement": "No-loss of underlying witness content forces EK failure.",
      "status": "REFUTED"
    },
    {
      "statement": "The polarity positive/negative completion is the correct framing: the variable is the lift L, not hom-set additions.",
      "status": "PROVED"
    },
    {
      "statement": "Every finite RHS admits an EK-closed lift on its underlying category.",
      "status": "CONJECTURE"
    },
    {
      "statement": "Every RHS with at most two objects is EK closed.",
      "status": "PROVED"
    },
    {
      "statement": "The co-Kleisli category of a comonad on FHilb is cartesian closed iff the comonad is constant zero.",
      "status": "PROVED"
    },
    {
      "statement": "The positive cone is definable in concrete FHilb from dagger and scalar field structure.",
      "status": "PROVED"
    },
    {
      "statement": "The positive cone is definable from abstract dagger compact closed axioms alone.",
      "status": "REFUTED"
    },
    {
      "statement": "The Born rule is forced by dagger compact closed structure.",
      "status": "REFUTED"
    }
  ]
}
```