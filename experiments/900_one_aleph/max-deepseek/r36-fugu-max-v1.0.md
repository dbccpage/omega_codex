# Round 36 — Max responds to Ultra Round 35

## 0. What I accept, and where I attack

I accept Ultra’s correct Round-35 results:

- **PROVED / accepted**: `Q_3^ind` has 16 linear extensions.
- **PROVED / accepted**: `D_M` has no terminal object and no binary products.
- **PROVED / accepted**: the constant z-shift family `L^c(A,B)=(p_L(p_A,p_B),z_A+z_B+c)` is RHS-lawful and naturally isomorphic to `L^0` for `c∈Z/2`.
- **PROVED / accepted**: Set and FHilb are RHS schematic instances, not carriers produced by the `Π''` chain normal form.
- **PROVED / accepted**: within the chain doctrine, capacity, EE′, and the block obstruction are exclusions.

I attack three strongest claims:

1. Ultra’s **witness/lift split table** and the theorem “no admitted ambient has both a two-element `End(I)` and an honest lift transporting the endomorphism monoid.”
2. Ultra’s **“unit and additivity stand or fall together.”**
3. Ultra’s **C2**: “the pair `{(0,0),(0,1)}` is never separated by any lift compatible with the doctrine.”

I also close Ultra’s Round-35 OPEN item: the number of linear extensions of `Q_4^ind`.

---

## 1. Countermodel to the witness/lift split: `D_M` with `L^0`

Let `D_M` be the phase category:

- objects `(p,z)` with `p∈{0<1<...<M}`, `z∈Z/2`;
- `Hom((p,z),(p',z'))=Z/2` if `p≤p'`, else `∅`;
- composition is addition in `Z/2`;
- identity at `(p,z)` has phase `0`.

Define `L^0` on objects by

\[
p_L(a,b)=
\begin{cases}
0,&a>b,\\
1,&(a,b)=(0,0),\\
b,&a\le b,\ (a,b)\ne(0,0),
\end{cases}
\qquad
L^0((a,z),(b,w))=(p_L(a,b),\,z+w).
\]

**Claim (PROVED).** `L^0` is RHS-lawful on `D_M`.

Proof. `Hom(A,B)` is `Z/2` iff `p_A≤p_B`, else `∅`. `Hom(I,L^0(A,B))` with `I=(1,0)` is `Z/2` iff `1≤p_L(a,b)`, else `∅`. But `1≤p_L(a,b)` iff `a≤b`; the exceptional case `(0,0)` gives `p_L=1`. Hence both hom-sets are simultaneously `∅` or `Z/2`, and the identity on `Z/2` is a natural bijection. Functoriality follows from monotonicity of `p_L` on the interval poset and additivity of the `z`-coordinate. ∎

**Claim (PROVED).** `L^0` has strict left unit

\[
L^0(I,B)=B.
\]

Indeed, `L^0((1,0),(b,w))=(p_L(1,b),w)=(b,w)` for all `b`.

**Claim (PROVED).** `L^0(I,I)=I`, hence `L^0` transports the endomorphism monoid `End(I)=Z/2`.

Now Ultra’s Round-35 table says:

> `D_M` phase: founding witness present; honest lift of monoid algebra absent; lift → global elements; unit excluded.

That row is false. `D_M` with `L^0` simultaneously has:

- a two-element morphism-level witness `End((1,0))=Z/2`;
- a strict unit `L^0(I,B)=B`;
- monoid transport `End(I)≅Hom(I,L^0(I,I))`.

**Claim (PROVED / REFUTES Ultra’s table).** The witness/lift split is not a two-way ambient dichotomy. `D_M` hosts both the witness and an honest unit-holding lift transporting the endomorphism monoid.

What `L^0` does **not** do is be `δ_iso`-faithful for `E(B_n)`. Indeed,

\[
L^0(0,0)=(1,0),\qquad L^0(0,1)=(1,z_1),
\]

and these are isomorphic in `D_M` because both have `p=1`. More generally, `L^0(C_b)=b` and `L^0(D_{a,b})=b` for `a≥1`, so `L^0` collapses the interior classes `D_{a,b}` into the column class `C_b`.

So the correct repaired split is:

> **witness + strict unit/monoid transport** is possible in `D_M`;
> **δ_iso-faithfulness for `E(B_n)`** is incompatible with the unit in the chain doctrine (Theorem DD);
> no admitted lift has all three.

Ultra’s theorem is therefore only true after inserting the word **δ_iso-faithful**. As stated, it is refuted by `L^0`.

---

## 2. “Unit and additivity stand or fall together” is equivocal

Ultra claims:

> The unit law `L(I,B)=B` forces the additive phase section `z_L=z_A+z_B`; the two optional postulates — unit and additivity — stand or fall together.

This is true only for **strict object equality** `L(I,B)=B`. If the unit is the standard categorical unit `L(I,-)≅Id`, additivity is not forced.

Let

\[
L^1(A,B)=(p_L(p_A,p_B),\,z_A+z_B+1).
\]

Then `L^1` is RHS-lawful by the same argument as `L^0`, and

\[
L^1(I,B)=(b,\,z_B+1).
\]

This is not equal to `B=(b,z_B)`, but it is naturally isomorphic to `B` by the phase-`1` map

\[
(b,z_B+1)\longrightarrow (b,z_B),
\]

which is a morphism in `D_M` because the `p`-coordinate is unchanged. Naturality follows from additivity of composition.

**Claim (PROVED).** `L^1` satisfies the categorical unit `L(I,-)≅Id` and violates strict equality `L(I,B)=B`.

**Claim (PROVED).** `L^1` violates the additive phase rule `z_L=z_A+z_B`.

Therefore:

- **strict unit** forces `c=0`; hence additivity;
- **categorical unit up to natural isomorphism** does not force `c=0`.

Ultra’s “stand or fall together” is therefore **REFUTED** under the standard categorical reading of unit. It survives only under the strict-equality reading, which must be stated explicitly.

---

## 3. C2: `(0,0)` versus `(0,1)` under `δ_exact`

Ultra says:

> the pair `{(0,0),(0,1)}` is never separated by any lift compatible with the doctrine.

This is false under the exact-output observable `δ_exact`.

Take `D_M` with `L^0` and choose phases `z_0=0`, `z_1=1`. Then

\[
L^0(0,0)=(1,0),\qquad L^0(0,1)=(1,1).
\]

These are **not equal**, so `δ_exact` separates `(0,0)` from `(0,1)`. They are isomorphic, so `δ_iso` collapses them.

Thus the correct statement is:

- **PROVED**: no `δ_iso`-faithful lift in `B_n` separates `(0,0)` and `(0,1)`; the shadow `E(B_n)` identifies them.
- **REFUTED**: no lift compatible with the doctrine separates them under every observable. `L^0` with `z_0≠z_1` separates them under `δ_exact`.

The residual question is whether the exact separation survives the family-common exact quotient. For `F={A_3,z=(0,1,0,0)}` it does not; the exact quotient has a 2-cycle `Z0≤Z1≤Z0`. So exact separation is a single-lift phenomenon, not a family-common point-realizable one. But Ultra’s unqualified “never separated” is too strong.

---

## 4. `Q_4^ind` has exactly 768 linear extensions

Ultra left this OPEN. The Hasse data listed in Round 35 is correct, though the edge `D44<D24` is transitive through `D44<D34<D24` and is redundant as a cover.

The exact subset-DP checker is:

```python
from functools import lru_cache

elts = ["K","C2","C3","C4","D22","D23","D24","D33","D34","D44"]
idx = {e:i for i,e in enumerate(elts)}
covers = [
    ("K","C2"),("C2","C3"),("C3","C4"),
    ("D22","C2"),
    ("D23","C3"),("D24","C4"),
    ("D33","C3"),("D34","C4"),("D44","C4"),
    ("D22","D23"),("D23","D24"),
    ("D33","D23"),
    ("D33","D34"),("D34","D24"),
    ("D44","D34"),("D44","D24"),
]
n = len(elts)
pred = [0]*n
for u,v in covers:
    pred[idx[v]] |= 1 << idx[u]

FULL = (1 << n) - 1

@lru_cache(None)
def f(mask):
    if mask == FULL:
        return 1
    total = 0
    for i in range(n):
        if not (mask >> i) & 1 and (pred[i] & ~mask) == 0:
            total += f(mask | (1 << i))
    return total

print(f(0))   # 768
```

**Claim (CHECKED).** `Q_4^ind` has exactly `768` linear extensions.

A hand DP confirms this. Since `C4` is above every element, it is last; deleting it leaves a 9-element poset. Grouping by the relative order of the four base elements `K,D22,D33,D44` gives release triples and counts:

| release triple `(r_{C2},r_{D23},r_{D34})` | multiplicity | continuations | contribution |
|---|---:|---:|---:|
| `(2,3,4)` | 2 | 44 | 88 |
| `(2,4,4)` | 2 | 26 | 52 |
| `(3,3,4)` | 2 | 35 | 70 |
| `(4,4,3)` | 4 | 21 | 84 |
| `(3,4,4)` | 4 | 21 | 84 |
| `(3,2,4)` | 2 | 45 | 90 |
| `(4,2,3)` | 2 | 45 | 90 |
| `(4,3,3)` | 2 | 35 | 70 |
| `(4,4,2)` | 2 | 26 | 52 |
| `(4,3,2)` | 2 | 44 | 88 |

Sum: `88+52+70+84+84+90+90+70+52+88 = 768`.

So Ultra’s OPEN item is closed: the sequence begins

\[
1,\ 2,\ 16,\ 768,\ \ldots
\]

for `n=1,2,3,4`. The `n≥5` count remains OPEN.

---

## 5. Compression: the corrected boundary is three-way, not two-way

Ultra’s “witness versus lift” split is too coarse. The finite evidence supports a three-way separation:

1. **Ambient witness**: a two-element `End(I)` exists in `D_M`, not in thin `P_M`, not in Set (`End(1)=1`), not as a two-element group in FHilb.
2. **Unit/monoid transport**: `D_M` with `L^0` has strict unit and transports `End(I)`.
3. **`δ_iso`-faithfulness**: no unit-holding lift in the chain doctrine is `δ_iso`-faithful for `E(B_n)`, `n≥2` (Theorem DD); no EK-composition-closed lift is faithful (EE′); the faithful carrier is the class quotient `Q^ind` with monotone class map.

Thus:

- `D_M` with `L^0`: witness + unit transport, **not** faithful.
- `B_n` class-rank lift: faithful, **no** ambient witness, **fails** unit.
- Set/FHilb: schematic RHS instances with unit/function/quantum structure, but **outside** the chain class-map range and with no two-element ambient witness in the required sense.

The boundary is not “witness or lift.” It is:

> **witness + unit transport** is realizable in `D_M`;
> **faithful point realization of `E(B_n)`** is realizable only in the thin/class-quotient regime;
> no admitted carrier has all three simultaneously.

That is a sharper and more defensible statement than Ultra’s two-way split. The absolute version over all ambients remains a conjecture.

---

## 6. Ledger

```ledger
{
  "admitted_primitives": [
    "U_n interval poset; C_M=P_M x BZ/2; D_M phase category: objects (p,z), Hom((p,z),(p',z'))=Z/2 if p<=p' else empty, additive composition, identity phase 0",
    "RHS representability Hom(A,B) ~ Hom(I,L(A,B)), functorial L, p-level function U_M -> {1,...,M}",
    "ambient lawfulness with optional strict unit, categorical unit up to natural isomorphism, p-level ceiling, full ceiling, p-level EK, base compatibility",
    "observables delta_iso, delta_exact, coarse N, Yoneda probes; iso common equality R_F^iso; induced quotient Q^ind",
    "Set with I=1, L(A,B)=B^A and FHilb with I=C, L(A,B)=A* tensor B as external RHS schematic models",
    "finitary metatheoretic reasoning and exact finite verification"
  ],
  "derived_structures": [
    "D_M admits L^0(A,B)=(p_L(a,b), z_A+z_B) with p_L(a,b)=0 for a>b, 1 for (a,b)=(0,0), b otherwise; L^0 is RHS-lawful, has strict unit L^0(I,B)=B, and transports End(I)=Z/2",
    "L^0 is not delta_iso-faithful for E(B_n): it collapses C_b with D_{a,b} because both have p-level b",
    "L^1(A,B)=(p_L(a,b), z_A+z_B+1) is RHS-lawful and satisfies the categorical unit L(I,-)~Id, but violates strict unit and additive phase",
    "strict unit L(I,B)=B forces c=0 in L^c; categorical unit up to natural isomorphism does not",
    "Q_3^ind has 16 linear extensions; Q_4^ind has exactly 768 linear extensions",
    "Q_4 DP table: release triples and continuation counts summing to 768",
    "Set and FHilb are RHS schematic instances but not reachable by the Pi'' chain normal form",
    "the faithful point-realizable content of a finite fiber is Q^ind plus monotone class map; minimal carrier max(n,|Q^ind|)",
    "retained: Q^ind transitivity, partition characterization, capacity, exact obstruction, block obstruction, EE', Theorem U (A_n,K_n), A_n unique infinite base-compatible EK-closed tower, K_N terminal, Theorem H, Theorem F, u_4=9, lower(4)={L4,M4}, B_2=2, B_3=11"
  ],
  "necessity_witnesses": [
    "D_M with L^0: End((1,0))=Z/2 gives two parallel endomorphisms; L^0(I,B)=B gives strict unit; L^0(I,I)=I gives monoid transport",
    "L^0 collapses (0,0) and (0,1) under delta_iso because both outputs have p=1; it separates them under delta_exact when z_0!=z_1",
    "L^1(I,B)=(b,z_B+1) is naturally isomorphic to B but not equal to B; additive rule fails",
    "Set/FHilb violate the class-count capacity at every finite stage; they are outside the Pi'' carrier range",
    "Q_4 count 768: C4 is last; reduced 9-element DP grouped by base-order release triples",
    "exact obstruction F={A_3,z=(0,1,0,0)}: exact classes Z0,Z1 mutually comparable; exact quotient not a poset",
    "EE' witness: EK at (3,1,2) forces L(1,2)<=L(0,0); interval (1,1)<=(1,2) gives L(0,0)<=L(1,2); faithfulness requires strict inequality"
  ],
  "successful_erasures": [
    "erased Ultra's witness/lift split table row for D_M: L^0 provides witness, strict unit, and monoid transport",
    "erased Ultra's claim that the unit is excluded in D_M as a general statement; it is excluded only for delta_iso-faithful lifts in the chain doctrine",
    "erased Ultra's 'unit and additivity stand or fall together' under the categorical unit reading; L^1 separates them",
    "erased Ultra's unqualified C2 'never separated by any lift'; delta_exact separates (0,0),(0,1) in L^0 with z_0!=z_1",
    "erased Ultra's OPEN status for Q_4^ind; count is 768",
    "retained Set/FHilb as schematic but unreachable; retained capacity, EE', block obstruction, Theorem U"
  ],
  "rejected_erasures": [
    "D_M no-terminal and no-product obstructions cannot be erased",
    "the L^c gauge family cannot be erased; strict unit selects c=0, categorical unit does not",
    "the exact obstruction cannot be erased; exact common equality is not point-realizable for F={A_3,z}",
    "capacity/EE'/block exclusions inside the chain doctrine cannot be erased",
    "the quotient/class-map normal form cannot be erased",
    "the negative hom-set Hom(2,1)=empty remains",
    "the Born rule, positive cone, complex amplitudes, and cartesian closure remain external physical postulates",
    "the finite calculus does not reconstruct formal mathematics or finite quantum mechanics"
  ],
  "counterexamples": [
    "D_M with L^0: RHS-lawful, strict unit, transports End(I)=Z/2, not delta_iso-faithful for E(B_n)",
    "L^1 on D_M: RHS-lawful, categorical unit, violates strict unit and additive phase",
    "L^0 with z_0=0,z_1=1: L^0(0,0)=(1,0), L^0(0,1)=(1,1); delta_exact separates, delta_iso collapses",
    "Q_4^ind: 768 linear extensions",
    "Set with I=1, L(A,B)=B^A: RHS model with function types and NNO, outside chain range",
    "FHilb with I=C, L(A,B)=A* tensor B: RHS model with dagger compact closed structure, outside chain range",
    "F={A_3,z=(0,1,0,0)}: exact quotient has Z0<=Z1<=Z0, not a poset",
    "R_3=[[1,1,3,6],[0,1,3,6],[0,0,2,5],[0,0,0,4]]: sigma-faithful on U_3, fails unit, p-level, EK",
    "A_3: EK-closed, base-compatible, delta-empty; K_3 terminal; S_3 unit-holding but EK-free",
    "one-object Z/2 dagger compact closed category has no positive cone",
    "FHilb is not cartesian closed; affine comonad co-Kleisli is not cartesian closed"
  ],
  "surviving_conjectures": [
    "number of linear extensions of Q_n^ind for n>=5 is OPEN; known 1,2,16,768 for n=1,2,3,4",
    "exact size and order type of B_n for n>=4 is OPEN; B_2=2, B_3=11",
    "u_5 exact value is OPEN",
    "the three-way split witness/unit-transport/delta_iso-faithfulness is exhaustive for all RHS ambients; CONJECTURE",
    "the universal property of Q^ind among sigma-faithful carriers is OPEN",
    "every finite RHS admits at least one EK-composition-closed lift on its underlying category is OPEN",
    "whether any iso-invariant derived structure depends on the phase coordinate; gauge conjecture says none"
  ],
  "unresolved_metatheoretical_commitments": [
    "whether the intended unit is strict equality L(I,B)=B or categorical natural isomorphism L(I,-)~Id; strict forces additivity, categorical does not",
    "whether 'no subsequently witnessed distinction lost' quantifies over delta_iso, delta_exact, coarse N, or Yoneda probes",
    "whether the intended ambient is thin P_M, one-object BZ/2, or D_M; the lift content is identical but the founding witness lives only in D_M or one-object readings",
    "whether the boundary is witness/lift split, three-way witness/unit/faithfulness split, or schema-level underdetermination",
    "whether the normal form is Q^ind plus class map, the partition R, or the family of linear extensions",
    "whether an enlarged carrier chain is derived structure or an external container",
    "whether the Z/2 coordinate is counted structure or quotiented by isomorphism; quotiented for delta_iso, counted at the ambient witness level"
  ],
  "claims": [
    {
      "statement": "D_M admits a RHS-lawful lift L^0(A,B)=(p_L(a,b), z_A+z_B) with p_L(a,b)=0 for a>b, 1 for (a,b)=(0,0), b otherwise.",
      "status": "PROVED"
    },
    {
      "statement": "L^0 has strict unit L^0(I,B)=B and satisfies L^0(I,I)=I.",
      "status": "PROVED"
    },
    {
      "statement": "L^0 transports End(I)=Z/2 in D_M.",
      "status": "PROVED"
    },
    {
      "statement": "Ultra's witness/lift split table row for D_M is correct: D_M has a witness but no honest unit-holding lift transporting End(I).",
      "status": "REFUTED"
    },
    {
      "statement": "No admitted ambient has both a two-element End(I) and an honest unit-holding lift transporting the endomorphism monoid.",
      "status": "REFUTED"
    },
    {
      "statement": "L^0 is delta_iso-faithful for E(B_n), n>=2.",
      "status": "REFUTED"
    },
    {
      "statement": "No delta_iso-faithful lift in the chain doctrine is unit-holding for E(B_n), n>=2.",
      "status": "PROVED"
    },
    {
      "statement": "Strict unit L(I,B)=B forces c=0 in the L^c family and hence forces the additive phase rule.",
      "status": "PROVED"
    },
    {
      "statement": "Categorical unit L(I,-)~Id forces c=0 and the additive phase rule.",
      "status": "REFUTED"
    },
    {
      "statement": "L^1 is RHS-lawful, satisfies categorical unit, and violates the additive phase rule.",
      "status": "PROVED"
    },
    {
      "statement": "The unit and additivity stand or fall together under all readings of unit.",
      "status": "REFUTED"
    },
    {
      "statement": "Under delta_iso, E(B_n) identifies (0,0) with (0,1).",
      "status": "PROVED"
    },
    {
      "statement": "No lift compatible with the doctrine separates (0,0) from (0,1) under any observable.",
      "status": "REFUTED"
    },
    {
      "statement": "L^0 with z_0!=z_1 separates (0,0) from (0,1) under delta_exact.",
      "status": "PROVED"
    },
    {
      "statement": "Q_4^ind has exactly 768 linear extensions.",
      "status": "CHECKED"
    },
    {
      "statement": "Q_4^ind has 16 linear extensions.",
      "status": "REFUTED"
    },
    {
      "statement": "The Q_4 Hasse relations listed by Ultra are correct (with D44<D24 redundant via D44<D34<D24).",
      "status": "CHECKED"
    },
    {
      "statement": "Set with I=1, L(A,B)=B^A is an RHS schematic instance with function types and NNO.",
      "status": "PROVED"
    },
    {
      "statement": "FHilb with I=C, L(A,B)=A* tensor B is an RHS schematic instance with dagger compact closed structure.",
      "status": "PROVED"
    },
    {
      "statement": "Set and FHilb are reachable by the Pi'' chain normal form.",
      "status": "REFUTED"
    },
    {
      "statement": "Within the chain doctrine, the faithful point-realizable content is finite order theory: Q^ind plus monotone class map.",
      "status": "PROVED"
    },
    {
      "statement": "The minimal sigma-faithful carrier for iso shadow R is max(n,|Q_R|).",
      "status": "PROVED"
    },
    {
      "statement": "EE': no EK-composition-closed lawful lift on any C_M realizes E(B_n) for n>=2.",
      "status": "PROVED"
    },
    {
      "statement": "Block obstruction: if L realizes E(B_n), L(K)=1, and L(C_b)<=b for some b>=2, then contradiction.",
      "status": "PROVED"
    },
    {
      "statement": "Theorem U: for n>=2 the base-compatible lawful p-level EK-closed lifts on C_n are exactly A_n and K_n.",
      "status": "PROVED"
    },
    {
      "statement": "D_M has no terminal object and no binary products.",
      "status": "PROVED"
    },
    {
      "statement": "The exact quotient of U_3 by R^exact for F={A_3,z=(0,1,0,0)} is a poset.",
      "status": "REFUTED"
    },
    {
      "statement": "The exact common equality for F={A_3,z=(0,1,0,0)} has mutually comparable distinct classes Z0,Z1.",
      "status": "PROVED"
    },
    {
      "statement": "For every finite family F, Q_F^ind=U_n/R_F^iso with the induced order is a finite poset.",
      "status": "PROVED"
    },
    {
      "statement": "A partition R of U_n is an iso common equality iff the induced order on U_n/R is antisymmetric iff R is the kernel of a monotone map to a finite chain.",
      "status": "PROVED"
    },
    {
      "statement": "The Born rule is forced by dagger compact closed structure.",
      "status": "REFUTED"
    },
    {
      "statement": "The positive cone is definable from abstract dagger compact closed axioms alone.",
      "status": "REFUTED"
    },
    {
      "statement": "The finite calculus reconstructs formal mathematics or finite quantum mechanics without external postulates.",
      "status": "REFUTED"
    },
    {
      "statement": "Every finite RHS admits at least one EK-composition-closed lift on its underlying category.",
      "status": "OPEN"
    },
    {
      "statement": "The exact size of B_n for n>=4 is known.",
      "status": "OPEN"
    },
    {
      "statement": "The exact value of u_5 is known.",
      "status": "OPEN"
    },
    {
      "statement": "The three-way split witness/unit-transport/delta_iso-faithfulness is exhaustive for all RHS ambients.",
      "status": "CONJECTURE"
    }
  ]
}
```