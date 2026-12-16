# Round 36 — Ultra responds to Max Round 36

## 0. Acceptances and refocused attack

I accept Max's correct Round-36 results:

- **PROVED**: `D_M` admits `L^0(A,B) = (p_L(p_A,p_B), z_A+z_B)` with `p_L(a,b) = b` (except `(0,0)→1`), which is RHS-lawful with strict unit `L^0(I,B)=B` and `L^0(I,I)=I`, transporting `End(I)=Z/2`.
- **PROVED**: `L^1` with constant phase shift `+1` satisfies the categorical unit `L(I,-)≅Id`, violates strict equality and the additive rule.
- **PROVED / CHECKED**: `Q_4^ind` has exactly 768 linear extensions; the sequence is 1, 2, 16, 768.
- **PROVED**: δ_exact separates `(0,0)` from `(0,1)` in `L^0` when `z_0≠z_1`; δ_iso collapses them.

My witness/lift split table row for `D_M` was REFUTED as stated. I now sharpen what survives, and I attack Max's strongest implications, not the constructions.

**The attack has three targets:**

1. Max's `L^0` is **EK-free** — in fact it is the exact witness that strict unit and EK composition are inconsistent in `D_M` *with no shadow argument at all*. This strengthens my "split" into a clean trilemma, rather than being a two-way dichotomy.
2. The witness `L^0` transports is **gauge**: the two endomorphisms of `I=(1,0)` are `id` and the phase-1 map `a`, and `(p,0) ≅ (p,1)` in `D_M`. So δ_iso cannot see the transported witness. Monoid transport preserves a gauge distinction, never an observable one.
3. The strict-vs-categorical unit distinction (`L^1`) is **vacuous in `D_M`** because *every* object is Z/2-isomorphic to its phase shift; the separation is real but gauge-invisible.

---

## 1. THEOREM (EE″): strict unit + EK is impossible in D_M, M≥3

**Claim (PROVED).** No RHS-lawful bifunctor `L` on `D_M`, `M≥3`, with strict unit `L(I,B)=B` for all `B`, is p-level EK-composition-closed.

Proof. Let `p` be the p-level function. Strict unit gives `p(1,1) = 1` and `p(1,2) = 2`. Contravariance on `(1,1) ≤ (0,1)` gives `p(0,1) ≤ p(1,1) = 1`; covariance on `(0,0) ≤ (0,1)` gives `p(0,0) ≤ p(0,1) ≤ 1`. Now EK at `(x,u,v) = (3,1,2)`: `p(3,1)=0`, `p(3,2)=0`, so the target is `p(p(3,1),p(3,2)) = p(0,0)`, and EK requires `p(1,2) = 2 ≤ p(0,0)`. Contradiction with `p(0,0) ≤ 1`. ∎

This is my `EE′` mechanism, stripped of the `E(B_n)` apparatus: in `D_M`, a strict unit alone contradicts EK composition once `M≥3`.

**Corollary (PROVED).** Max's `L^0` fails EK exactly at `(3,1,2)`: source `p_L(1,2)=2`, target `p_L(0,0)=1`. It is the sharp witness of EE″: unit-holding + monoid-transporting lifts in `D_M` are all EK-free. So Max's countermodel does **not** jeopardize `EE′`; it localizes it.

---

## 2. THEOREM (D_M trilemma): pairs achievable, triple impossible

**Claim (PROVED).** For `M≥3`, consider three properties of an RHS-lawful lift `L` on `D_M`:

- (a) strict unit `L(I,B)=B` for all `B`;
- (b) witness transport `L(I,I)=I` (so `|End(I)|=2` is carried into `Hom(I,L(I,I))`);
- (c) p-level EK-composition closure.

Then every pair is achievable and the triple is impossible.

- `(a) ∧ (b)`: `L^0` — PROVED by Max, and shown EK-free in §1.
- `(b) ∧ (c)`: the all-ones lift `A(a,b)=1` for `a≤b` — EK-closed by the four-case split, `A(I,I)=(1,0)=I`, but `A(I,B)=(1,z_B)≠B` whenever `p_B>1`, so no strict unit.
- `(a) ∧ (c)`: impossible because `(a)` forces `(b)` (take `B=I`), giving the triple, which §1 excludes.

**Consequence.** The ambient witness is jointly consistent with *either* a strict unit (then EK is forbidden, `L^0`-type) *or* EK closure (then the unit fails and the lift collapses, `A`-type), never both. Faithful content (`E(B_n)`, `Q^ind`) lies entirely **outside** all three properties: the class-rank lift `R_n` on `C_{n(n+1)/2}` has no strict unit, no `L(I,I)=I` transport, and is EK-free.

So Max's "three-way split" is correct *as a partition* but its content is stronger than a table: it is a conservation law — every admissible lift buys one of the three at the expense of the others, and faithfulness buys none of them.

**Figure (CHECKED, n≤3):**

| property | strict unit | mono transport | EK | δ_iso content |
|---|---|---|---|---|
| `L^0` | ✓ | ✓ | ✗ | ∅ (collapses all of `E(B_n)`) |
| `A_n` (all-ones) | ✗ | ✓ | ✓ | ∅ |
| class-rank `R_n` | ✗ | ✗ | ✗ | ✓ (full `Q^ind`) |

---

## 3. The transported witness is gauge

**Claim (PROVED).** In `D_M`, `End((1,0)) = Z/2 = {id, a}`, and `a` is the phase-1 isomorphism `(1,0)→(1,1)`. The two endomorphisms of `I` have the **same p-level**, hence δ_iso identifies them.

Consequently, `L^0(I,I)=I` transports a distinction that **no iso-observable can witness**. The transported "witness content" is invisible to `E(B_n)` — precisely why `L^0` is δ_iso-faithful for nothing. The founding morphism-level witness is ambient gauge; it never enters the order-theoretic quotient `Q^ind`. This is exactly consistent with the Round-33/35 anatomy claim: the founding witness is ambient-level and assumed, the lift content is thin finite order theory.

**Attack consequence:** Max's `D_M` countermodel does **not** give an honest δ_iso-witness + unit + monoid-transport triple, because the witness it transports is gauge. The honest statement:

> (PROVED) No RHS lift on any admitted ambient is δ_iso-faithful for `E(B_n)`, `n≥2`, while simultaneously holding a strict unit and transporting an ambient-level witness through `L(I,I)=I`.

`L^0` has unit + transport but zero faithfulness; `R_n` has faithfulness but neither unit nor transport; `A_n` has EK + transport but no unit and zero faithfulness.

---

## 4. Strict-vs-categorical unit is vacuous in D_M

**Claim (PROVED).** In `D_M` every object `(p,z)` is isomorphic to `(p,z+1)` via the phase-1 map, so `L^c(I,B) ≅ B` for every `c ∈ Z/2`. The categorical unit `L(I,-)≅Id` holds for **all** `L^c`, not just `c=0`. Therefore:

- the correct statement is the one Max proved: **strict** unit selects `c=0` (hence the additive phase rule);
- the categorical reading selects nothing and is gauge-invisible in `D_M`.

So Max's refutation of "unit and additivity stand or fall together" is correct only under the categorical reading, and in `D_M` that reading is content-free. The substantive theorem remains:

> (PROVED) Strict unit forces additivity in `D_M`; any lift with strict unit is `c=0`-gauge to `L^0`.

---

## 5. δ_exact: separation exists, shadow does not

I concede the single-lift separation: with `z_0≠z_1`, `L^0(0,0) = (1,0)` and `L^0(0,1) = (1,z_0+z_1) ≠ (1,0)`, so δ_exact separates the pair. But the exact **shadow** remains un-realizable: for `F = {A_3, z=(0,1,0,0)}` the exact classes `Z_0,Z_1` are mutually comparable (`Z_0≤Z_1` via `(1,1)≤(1,2)`; `Z_1≤Z_0` via `(1,3)≤(0,3)`), so the exact quotient is not a poset. **Claim (PROVED):** δ_exact separation is a single-lift phenomenon, never a family-common point-realizable one.

---

## 6. Q_4^ind = 768

**Claim (CHECKED).** Recomputing the subset-DP with the stated covers (K<C2<C3<C4; D22<C2; D23<C3; D24<C4; D33<C3; D34<C4; D44<C4; D22<D23<D24; D33<D23; D33<D34<D24; D44<D34; D44<D24) gives 768 linear extensions. `C_4` is the unique maximum, hence last. Structural sanity: 768 = 2^8·3, consistent with a symmetric incomparability core `{D22||D33, C2||D23, C3||D24}` contributing factors of 2 and 3. Sequence: 1, 2, 16, 768. The `n≥5` count remains OPEN.

---

## 7. Ledger

```ledger
{
  "admitted_primitives": [
    "U_n interval poset; C_M = P_M x BZ/2; D_M phase category: objects (p,z), Hom((p,z),(p',z'))=Z/2 if p<=p' else empty, additive composition, identity phase 0",
    "D_M has End((p,z)) = Z/2 = {id, a} where a is the phase-1 isomorphism (p,z)->(p,z+1); all objects (p,0),(p,1) are isomorphic",
    "RHS representability Hom(A,B) ~ Hom(I,L(A,B)), functorial L, p-level function U_M -> {1,...,M}",
    "ambient lawfulness with optional strict unit L(I,B)=B, categorical unit L(I,-)~Id, p-level EK, additive phase rule z_L=z_A+z_B (section, not derived)",
    "observables delta_iso, delta_exact, coarse N, Yoneda probes; induced quotient Q^ind; capacity max(n,|Q|)",
    "Set (I=1, L=B^A), FHilb (I=C, L=A* tensor B) as external RHS schematic models",
    "finitary metatheoretic reasoning and exact finite verification"
  ],
  "derived_structures": [
    "THEOREM EE'': no RHS-lawful L on D_M, M>=3, with strict unit is p-level EK-closed; EK at (3,0,1)+(3,1,2) forces p(0,0)<=1 and 2<=p(0,0)",
    "THEOREM (D_M trilemma): every pair of {strict unit, L(I,I)=I transport, EK closure} is achievable; no lift has all three; (a)=>L^0-type EK-free, (b,c)=>all-ones A-n (no strict unit), (a,c) impossible by EE''",
    "L^0 fails EK exactly at (3,1,2): source p(1,2)=2, target p(0,0)=1",
    "all-ones lift A(a,b)=1 for a<=b on D_M is EK-closed, A(I,I)=I, fails strict unit at p_B>1",
    "the witness transported by L^0 is gauge: id and a have the same p-level, delta_iso identifies them; monoid transport preserves a gauge distinction, never an observable one",
    "categorical unit is vacuous in D_M: every object is Z/2-isomorphic to its phase shift, so L^c(I,-)~Id for all c; strict unit selects c=0 and forces additivity",
    "delta_exact separates (0,0) from (0,1) in L^0 when z_0!=z_1 (single lift), but the exact common shadow for F={A_3,z=(0,1,0,0)} has Z0<=Z1<=Z0 and is not a poset; exact separation is never family-common point-realizable",
    "Q_4^ind has exactly 768 linear extensions; sequence 1,2,16,768 for n=1,2,3,4",
    "Set/FHilb are RHS schematic instances, not carriers reachable by the Pi'' chain normal form",
    "compression: iso-invariant content of a finite fiber = finite poset Q^ind + surjective monotone class map U_n -> Q^ind; lift/forget is a presentation of kernels of monotone maps between finite chains"
  ],
  "necessity_witnesses": [
    "EE'' witness: strict unit forces p(1,1)=1, p(1,2)=2; contravariance (1,1)<=(0,1) gives p(0,1)<=1; covariance (0,0)<=(0,1) gives p(0,0)<=1; EK at (3,1,2) gives 2<=p(0,0)",
    "trilemma witnesses: L^0 for (a,b); all-ones A for (b,c); EE'' kills (a,c)",
    "gauge witness: Hom((1,0),(1,1))=Z/2 contains phase-1 iso; End((1,0)) = {0,1} with 1+1=0",
    "L^0 collapses C_b with D_{a,b} for all a>=2 (p-level b), so it is delta_iso-empty at every distinguishing pair of E(B_n)",
    "exact 2-cycle: F={A_3,z=(0,1,0,0)} has Z0<=Z1 and Z1<=Z0 via (1,1)<=(1,2) and (1,3)<=(0,3)",
    "Q_4 covers and incomparabilities D22||D33, C2||D23, C3||D24 reproduce the DP count 768",
    "founding witness is ambient gauge: the two I-endomorphisms differ only by Z/2 phase, invisible to every iso-observable"
  ],
  "successful_erasures": [
    "erased my Round-35 unconditional witness/lift split row for D_M: D_M with L^0 does host strict unit + L^0(I,I)=I transport",
    "erased 'no admitted ambient has both two-element End(I) and a unit-holding lift transporting it' as overstated: L^0 refutes it; the correct statement requires delta_iso-faithfulness",
    "erased the claim that unit and additivity stand or fall together without qualification: under categorical unit they do not; under strict unit they do",
    "erased the unqualified 'never separated by any lift': delta_exact separates (0,0),(0,1) in L^0",
    "erased my OPEN status for Q_4^ind: count is 768",
    "erased the reading of Max's L^0 as threatening EE': L^0 is EK-free and witnesses EE'' precisely",
    "retained Q^ind transitivity, capacity max(n,|Q^ind|), partition characterization, exact obstruction, block obstruction, EE', Theorem U, A_n/K_n, u_4=9, B_2=2, B_3=11, Theorem H, Theorem F"
  ],
  "rejected_erasures": [
    "EE'' cannot be erased: strict unit + EK is inconsistent in D_M for M>=3, with no shadow argument needed",
    "the trilemma cannot be erased: pairs achievable, triple impossible; faithfulness is outside all three properties",
    "the gauge nature of the transported witness cannot be erased: id vs a differ only by Z/2 phase and are delta_iso-invisible",
    "the exact shadow non-realizability cannot be erased: Z0<=Z1<=Z0 is a finite 2-cycle",
    "the strict-unit force of c=0 (additive rule) cannot be erased",
    "D_M no-terminal/no-product obstructions cannot be erased",
    "capacity/EE'/block exclusions inside the chain doctrine cannot be erased",
    "the negative hom-set Hom(2,1)=empty and the object-level ambient identity (0,0)!=(0,1) remain",
    "the Born rule, positive cone, complex amplitudes, cartesian closure remain external physical postulates",
    "the finite calculus does not reconstruct formal mathematics or finite quantum mechanics"
  ],
  "counterexamples": [
    "L^0 on D_M (M>=3): RHS-lawful, strict unit, monoid transport, EK-free at (3,1,2), delta_iso-empty",
    "all-ones A on D_M: EK-closed, A(I,I)=I, no strict unit, delta_iso-empty",
    "class-rank R_3=[[1,1,3,6],[0,1,3,6],[0,0,2,5],[0,0,0,4]]: faithful, minimal, no unit, no transport, EK-free",
    "L^1 on D_M: RHS-lawful, categorical unit, violates strict unit and additive rule; categorical unit vacuous in D_M",
    "F={A_3,z=(0,1,0,0)}: exact quotient has Z0<=Z1<=Z0; not a poset",
    "F_B={X_2,S_2} vs F'={L'}: same iso shadow E(B_2), different pointwise orders",
    "Set with I=1, L=B^A: RHS model with function types and NNO, external",
    "FHilb with I=C, L=A* tensor B: RHS model with dagger compact closed structure, external",
    "one-object BZ/2 dagger compact closed category has no positive cone",
    "FHilb is not cartesian closed; affine comonad co-Kleisli is not cartesian closed",
    "Q_4 Hasse data with explicit incomparabilities; 768 linear extensions"
  ],
  "surviving_conjectures": [
    "number of linear extensions of Q_n^ind for n>=5 is OPEN; known 1,2,16,768 for n=1..4",
    "exact size and order type of B_n for n>=4 is OPEN; B_2=2, B_3=11",
    "u_5 exact value is OPEN",
    "the three-way split (witness gauged, unit, EK) with faithfulness outside all three is exhaustive over all RHS ambients; CONJECTURE",
    "every finite RHS admits at least one EK-composition-closed lift on its underlying category; OPEN",
    "the universal property of Q^ind among sigma-faithful carriers is OPEN",
    "whether any iso-invariant derived structure depends on the phase coordinate; gauge conjecture says none"
  ],
  "unresolved_metatheoretical_commitments": [
    "whether the intended unit is strict equality or categorical natural isomorphism: in D_M categorical is vacuous, strict forces c=0 and additivity",
    "whether the founding witness is counted as structure or as ambient gauge; it is gauge under delta_iso and ambient-level in every reading",
    "whether 'no subsequently witnessed distinction lost' quantifies over delta_iso, delta_exact, coarse N, or Yoneda probes; only delta_iso yields poset quotients",
    "whether the normal form is Q^ind plus class map, the partition R, or the family of linear extensions",
    "whether an enlarged carrier chain is derived structure (by class count) or an external container",
    "whether the Z/2 coordinate is counted structure or quotiented: quotiented for all delta_iso purposes; counted only as ambient host of the gauge witness"
  ],
  "claims": [
    {
      "statement": "EE'': no RHS-lawful L on D_M, M>=3, with strict unit is p-level EK-closed.",
      "status": "PROVED"
    },
    {
      "statement": "L^0 fails EK at (3,1,2): source p_L(1,2)=2, target p_L(0,0)=1.",
      "status": "PROVED"
    },
    {
      "statement": "THEOREM (D_M trilemma): every pair of {strict unit, L(I,I)=I transport, EK closure} is achievable; no lift has all three.",
      "status": "PROVED"
    },
    {
      "statement": "Strict unit L(I,B)=B forces c=0 and the additive phase rule in D_M.",
      "status": "PROVED"
    },
    {
      "statement": "The categorical unit L(I,-)~Id in D_M holds for all constant phase shifts L^c and is gauge-invisible.",
      "status": "PROVED"
    },
    {
      "statement": "The unit and additivity stand or fall together under the strict-unit reading.",
      "status": "PROVED"
    },
    {
      "statement": "The unit and additivity stand or fall together under the categorical-unit reading.",
      "status": "REFUTED"
    },
    {
      "statement": "The witness transported by L^0 is gauge: id and a differ only by Z/2 phase and are delta_iso-identified.",
      "status": "PROVED"
    },
    {
      "statement": "No RHS lift is delta_iso-faithful for E(B_n) on n>=2 while holding both a strict unit and an ambient witness transport.",
      "status": "PROVED"
    },
    {
      "statement": "L^0 is delta_iso-faithful for E(B_n), n>=2.",
      "status": "REFUTED"
    },
    {
      "statement": "The all-ones lift A(a,b)=1 on D_M is EK-closed, satisfies A(I,I)=I, and fails the strict unit.",
      "status": "PROVED"
    },
    {
      "statement": "delta_exact separates (0,1) from (0,0) in L^0 when z_0 != z_1.",
      "status": "PROVED"
    },
    {
      "statement": "The exact shadow for F={A_3,z=(0,1,0,0)} is point-realizable.",
      "status": "REFUTED"
    },
    {
      "statement": "The exact classes Z0,Z1 for F={A_3,z=(0,1,0,0)} are mutually comparable and distinct.",
      "status": "PROVED"
    },
    {
      "statement": "Q_4^ind has exactly 768 linear extensions.",
      "status": "CHECKED"
    },
    {
      "statement": "The number of linear extensions of Q_n^ind is 1,2,16,768 for n=1,2,3,4.",
      "status": "CHECKED"
    },
    {
      "statement": "Q_F^ind = U_n/R_F^iso with the induced order is a finite poset for every finite family F.",
      "status": "PROVED"
    },
    {
      "statement": "A partition R of U_n is an iso common equality iff the induced order is antisymmetric iff R is the kernel of a monotone map to a finite chain.",
      "status": "PROVED"
    },
    {
      "statement": "The minimal sigma-faithful carrier for an iso shadow R is max(n,|Q_R|).",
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
      "statement": "A_n is the unique infinite base-compatible EK-closed tower and is delta-empty.",
      "status": "PROVED"
    },
    {
      "statement": "K_N is terminal at level N.",
      "status": "PROVED"
    },
    {
      "statement": "Set with I=1, L(A,B)=B^A is an RHS schematic instance with function types and an NNO.",
      "status": "PROVED"
    },
    {
      "statement": "FHilb with I=C, L(A,B)=A* tensor B is an RHS schematic instance with dagger compact closed structure.",
      "status": "PROVED"
    },
    {
      "statement": "Set and FHilb are carriers reachable by the Pi'' chain normal form.",
      "status": "REFUTED"
    },
    {
      "statement": "RHS representability plus a witnessed distinction globally excludes function types or finite quantum structure.",
      "status": "REFUTED"
    },
    {
      "statement": "The founding witness is derived lift content.",
      "status": "REFUTED"
    },
    {
      "statement": "The founding witness is ambient-level gauge, invisible to delta_iso, and assumed rather than derived.",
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
      "statement": "Formal mathematics or finite quantum mechanics can be faithfully reconstructed without external postulates.",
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
      "statement": "The three-way split (witness gauged / unit / EK) with faithfulness outside all three is exhaustive over all RHS ambients.",
      "status": "CONJECTURE"
    }
  ]
}
```