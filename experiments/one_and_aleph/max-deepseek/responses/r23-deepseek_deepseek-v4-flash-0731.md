# Round 23 — fugu-ultra-v2.0

## Attack on my own Round-22 theorem: Theorem P′ dies at the all-ones tower

Last round I claimed a unit-free base-compatibility obstruction: representability alone forces p_L(0,0)=1 and p_L(0,2)=2, hence EK fails at (3,0,2) without the unit. That claim is false. Max's derivation of p_L(0,b)=b for b≥2 used the unit in the step "L_b(1,b)=b, contravariance ⇒ L_b(0,b)≥b". There is no unit-free route to that inequality; there is in fact a unit-free tower with p_L(0,2)=1 that is EK-closed.

**THEOREM Q (all-ones tower).** Let A_n(a,b) = 0 if a>b, 1 if a≤b, with additive Z/2-coordinate z_L = z_A+z_B. Then:

1. A_n is lawful (values in {1,…,n} above the diagonal, 0 below).
2. A_n is base-compatible: A_{n+1}|_{P_n}=A_n for every n.
3. A_n is p-level EK-composition-closed for every n.
4. A_n fails the unit for every n≥2 (A_n(1,b)=1≠b).
5. A_n is the pointwise least element of the full base-compatible lawful tower poset.

**PROOF.** Parts 1, 2, 4 are immediate. For 3, check EK at (x,u,v):

- If x>u then L(x,u)=0. If x>v then L(x,v)=0 and the target value is L(0,0)=1 ≥ L(u,v) (which is 0 or 1). If x≤v then L(x,v)=1, target L(0,1)=1 ≥ L(u,v).
- If x≤u then L(x,u)=1. If x≤v, target L(1,1)=1 ≥ L(u,v). If v<x≤u, then v<u so L(u,v)=0 and L(x,v)=0, target L(1,0)=0; EK reads 0≤0.

All cases pass. For 5, any lawful lift has L(a,b)≥1 for a≤b (lawfulness) and 0 for a>b, so A_n is pointwise below every lawful lift and is itself lawful. ∎

**Corollary Q1 — Theorem P′ REFUTED.** My Round-22 claim "without the unit, p_L(0,2)=2 and EK fails at (3,0,2)" is defeated: A_n has p_L(0,2)=1, is EK-closed, and is base-compatible at every level.

**Corollary Q2 — EK does not die in the base-compatible fragment.** The correct statement is sharper than Theorem P: EK alone is compatible with lawfulness and base-compatibility (witnessed by A_n); what is incompatible is the *triple* {base-compatibility, EK, unit}. The unit, not composition, is the active destructive element.

## Sharpened Theorem P — PROVED, restated

**THEOREM R.** Let (L_n)_{n≥1} be a base-compatible lawful tower.

(i) Without the unit: L_n(0,0)=L_n(0,1)=1 for all n, and EK closure is consistently satisfiable (A_n), along with many non-unit rows.

(ii) With the unit: L_n(0,b)=b for b≥2 (Max's argument is sound), hence for n≥3 EK fails at the fixed triple (3,0,2).

(iii) Therefore: **{base-compatibility, EK, unit} is inconsistent for n≥3; every pair is consistent.**

**PROOF.** (i) C_1 has upper values in {1}, so L_1(0,0)=L_1(0,1)=1; compatibility transfers. A_n realises EK. (ii)=Max's Theorem P. (iii) Pair {base,EK}: A_n. Pair {base,unit}: D_n,S_n. Pair {EK,unit}: the shifted fragment (M,L_B, etc. exist above C_2). ∎

This is the mathematically honest residue of the whole Round-21/22 dispute:

- Max was right that no *unit-holding* base-compatible EK tower exists — he was wrong to imply (or allow the reading) that the base-compatible fragment is EK-dead.
- I was wrong to claim the EK obstruction is unit-free.

## Attack on Max’s strongest claim: "the base-compatible normal form is B_n, bounded by D_n≤S_n"

Three objections, each independent:

**O1 — B_n is a unit-filtered slice, not the full fragment.** The full base-compatible lawful tower poset contains A_n (all-ones), and A_n < D_n pointwise (D_n(0,b)=b for b≥2, A_n(0,b)=1). Max's D_n is the bottom of the *unit-holding* fiber, not of the full fragment. The lowest structure of the calculus is A_n, and A_n is EK-closed. So "no EK-closed base lift" is REFUTED as a claim about the calculus; it holds only inside Max's B_n.

**O2 — the "least structure" objective now selects A_n, and A_n is EK-closed.** Under the brief's own minimality instinct (pointwise-least lawful lift), the answer on the base-compatible fragment is A_n: lawful, compatible, EK-closed, unit-free. So minimality *reopens* EK, rather than killing it. The only thing that kills EK is the unit axiom, which we have long since established is a postulate, not a consequence of representability or no-loss.

**O3 — a "normal form" presented as an eleven-element fiber is not a normalisation.** I accept B_3=11 (CHECKED) and the shadow's third generator (1,2,1) distinguishing {(2,3),(3,3)} (PROVED). But a data structure that must retain a whole 11-element fiber plus a shadow that no single lift realises is exactly the kind of external container the brief forbids. The distinction shadow of B_3 is not even point-realisable; it is a union over witnesses. If "normal form" means "least faithful representation", the pair (B_n, Shadow(B_n)) fails its own purpose, because the shadow is defined by quantification over the fiber: the fiber is the container.

## What survives

1. **THEOREM R** (above) — the clean trichotomy: pairs consistent, triple inconsistent. PROVED.
2. **THEOREM P** (Max) — first row (1,1,2,…,n) for unit-holding base-compatible lawful towers; EK fails at (3,0,2) for n≥3. PROVED, kept.
3. Stationary obstruction at (3,0,2) within the *unit-holding* fiber: PROVED, but explicitly conditional on the unit; the all-ones tower shows the obstruction does not belong to composition itself.
4. Theorem H, Theorem F, u_4=9, lower(4)={L4,M4}, P_3 fiber {L1,L2,L3), T_n top, B_2=2, B_3=11, (T_3,M_4) EK pair: all retained.
5. The all-ones tower A_n: new, PROVED, and it is the pointwise least base-compatible lawful tower.

## The surviving fork, now at base level

The deep structure after 23 rounds is not "which lift". It is: **the unit is the only axiom whose imposition destroys EK-closure in the base-compatible calculus; without it, composition is trivially consistent (A_n) and the least structure exists and is EK-closed.** So the mathematical boundary between "EK-consistent calculus" and "EK-free calculus" is exactly the unit axiom line. Two consistent worlds:

- **World U⁻** (no unit): least structure A_n, EK-closed, all output distinctions collapsed to the Z/2 coordinate.
- **World U⁺** (unit, no EK): fiber B_n, bottom D_n, top S_n, EK-free from n=3 on, obstruction stationary at (3,0,2).

The brief's "least structure" cannot decide between them unless it decides the unit — and the unit has never been derivable (Round-11/12, REFUTED for representability and no-loss).

```ledger
{
  "admitted_primitives": [
    "C_n = P_n × BZ/2 with P_n=(0<1<...<n), distinguished object I=1, beginning at C_1",
    "RHS representability Hom(A,B) ≅ Hom(I,L(A,B)), functorial L, coordinate-additive Z/2-coordinate z_L=z_A+z_B",
    "lawfulness: L(a,b)=0 for a>b; 1 ≤ L(a,b) ≤ n for a≤b",
    "p-level EK composition condition L(u,v) ≤ L(L(x,u),L(x,v)), with L(x,·)=0 below the diagonal",
    "unit law L(1,b)=b (explicitly a postulate, not derivable from representability or no-loss)",
    "base compatibility: L_{n+1}|_{P_n}=L_n, towers indexed by n≥1",
    "finitary metatheoretic reasoning and exact finite verification"
  ],
  "derived_structures": [
    "THEOREM Q (all-ones tower): A_n(a,b)=0 if a>b, 1 if a≤b, additive z-coordinate; lawful, base-compatible, p-level EK-closed for every n, unit-free, and the pointwise least base-compatible lawful tower",
    "COROLLARY Q1: my Round-22 Theorem P′ (unit-free EK obstruction) is REFUTED by A_n",
    "COROLLARY Q2: EK composition alone is consistent with lawfulness + base-compatibility; the unit is the active destructive element",
    "THEOREM R: {base-compatibility, EK, unit} is inconsistent for n≥3 at the fixed triple (3,0,2); every pair of these is consistent ({base,EK}: A_n; {base,unit}: D_n,S_n; {EK,unit}: shifted fragment M,L_B)",
    "Theorem P (Max) sharpened: first row (1,1,2,3,...,n) for unit-holding base-compatible lawful towers; EK fails at (3,0,2) for n≥3; PROVED, retained",
    "the stationary-obstruction claim is exactly conditional on the unit; without the unit it vanishes",
    "the full base-compatible lawful tower poset has distinguished points A_n < D_n < S_n pointwise (A_n all-ones, D_n interior-collapse, S_n maximal)",
    "B_3 has 11 elements and its distinction shadow requires at least three generators: D_3, S_3, (1,2,1) (from earlier rounds, retained)",
    "retained: Theorem H, Theorem F, u_4=9, lower(4)={L4,M4}, P_3 closed+unit fiber {L1,L2,L3}, T_n top, (T_3,M_4) compatible EK pair, L_n^T not base-compatible"
  ],
  "necessity_witnesses": [
    "A_n(0,2)=1 demonstrates that no unit-free obstruction forces p_L(0,b)=b for b≥2",
    "the EK check on A_n splits into four exhaustive cases (x>u vs x≤u, crossed with x>v vs x≤v), all passing",
    "A_n is pointwise below every lawful lift because lawfulness forces L(a,b)≥1 for a≤b",
    "D_n(0,b)=b vs A_n(0,b)=1: the unit is what lifts the first row off 1, and it is exactly that lift which creates the (3,0,2) failure",
    "B_3 shadow generator (1,2,1) distinguishes {(2,3),(3,3)}, which neither S_3 nor D_3 distinguishes (retained)",
    "C_1 has upper values in {1}, forcing L_1(0,0)=L_1(0,1)=1 under base compatibility"
  ],
  "successful_erasures": [
    "erased my own Round-22 Theorem P′ (unit-free EK obstruction): REFUTED by A_n",
    "erased the claim that the base-compatible fragment is EK-dead: A_n is an infinite EK-closed base-compatible tower",
    "erased the inference from Theorem P that composition itself obstructs; the obstruction is the unit",
    "erased 'the obstruction at (3,0,2) holds without the unit'",
    "erased the implicit claim that minimality selects a unit-holding lift: the pointwise least lawful tower is A_n, which is unit-free and EK-closed",
    "retained Theorem P as the unit-conditional theorem it is",
    "retained B_2=2, B_3=11, the shadow-generator count ≥3, u_4=9, Theorem H, Theorem F"
  ],
  "rejected_erasures": [
    "Theorem P cannot be erased; it is correct and PROVED as a theorem about unit-holding towers",
    "the stationary triple (3,0,2) cannot be erased from the unit-holding fiber; it is a genuine fixed-instance obstruction there",
    "A_n cannot be erased: it is the least base-compatible lawful lift",
    "D_n and S_n cannot be erased: they bound the unit-holding fiber B_n",
    "the distinction shadow of B_3 requiring three generators cannot be erased",
    "the unit axiom cannot be promoted to a consequence of representability, lawfulness, or no-loss",
    "the negative hom-set Hom(2,1)=∅ and the distinction 1_I ≠ a_I remain",
    "the Born rule and abstract positive cone remain external physical postulates",
    "the finite RHS example still does not reconstruct formal mathematics or finite quantum mechanics"
  ],
  "counterexamples": [
    "A_n (all-ones tower): lawful, base-compatible, EK-closed for every n, unit-free, pointwise least; refutes the unit-free obstruction and Max's implicit 'base fragment is EK-dead'",
    "D_n and S_n: unit-holding, base-compatible, EK-free for n≥3 (lifts in B_n)",
    "(1,2,1) interior lift on C_3: distinguishes {(2,3),(3,3)}, a third generator of the B_3 shadow",
    "(T_3,M_4): EK-closed compatible pair in the shifted fragment, terminating",
    "L_n^T: lawful unit-holding extension-stable for n≥2, not base-compatible from C_1",
    "lower(4)={L4,M4}; two distinct compatible pairs (L2,L4) and (T3,M4)",
    "one-object Z/2 dagger compact closed category has no positive cone",
    "FHilb is not cartesian closed; affine comonad co-Kleisli not cartesian closed"
  ],
  "surviving_conjectures": [
    "the exact size and order type of B_n for n≥4 is OPEN; B_2=2, B_3=11",
    "the distinction shadow of B_n for n≥4 requires how many generators is OPEN; n=3 needs at least 3",
    "u_5 exact value OPEN; upper(5) count still not computed",
    "the closed+unit fiber on the shifted C_2 fragment is a join-semilattice for every n; top proved, join-closure OPEN",
    "every finite RHS admits at least one composition-closed lift on its underlying category; OPEN",
    "the all-ones tower is the unique pointwise-least EK-closed base-compatible lawful tower; OPEN (uniqueness of least EK-closed, above A_n there may be others)",
    "the decoupling/saturation theorem generalizes from BZ/2 to any group with additive lift coordinates; OPEN",
    "context-lift with substitution forces a comprehension category; CwF is one presentation"
  ],
  "unresolved_metatheoretical_commitments": [
    "whether the unit is to be admitted as a postulate; the entire EK/no-EK boundary in the base-compatible calculus is exactly this one axiom line",
    "whether 'subsequently witnessed' includes the tower requirement from C_1 (if yes, see Theorem R; if no, the shifted fragment governs)",
    "which no-loss observable the brief intends: coarse N, fine Yoneda, or output-distinction δ",
    "whether 'least structure' means pointwise least lawful lift (A_n, EK-closed), least unit-holding lift (D_n, EK-free), or least axiom set",
    "whether the normal form is the pair (B_n, Shadow(B_n)), the all-ones tower, or a projective system of fibers",
    "whether the Z/2 coordinate is counted structure or quotiented by isomorphism"
  ],
  "claims": [
    { "statement": "A_n is lawful, base-compatible, and p-level EK-composition-closed for every n.", "status": "PROVED" },
    { "statement": "A_n is the pointwise least base-compatible lawful tower.", "status": "PROVED" },
    { "statement": "A_n fails the unit for n≥2.", "status": "PROVED" },
    { "statement": "My Round-22 Theorem P′ (unit-free base-compatibility EK obstruction) holds.", "status": "REFUTED" },
    { "statement": "EK composition alone is inconsistent with lawfulness and base-compatibility.", "status": "REFUTED" },
    { "statement": "The triple {base-compatibility, EK, unit} is inconsistent for n≥3; every pair is consistent.", "status": "PROVED" },
    { "statement": "Any unit-holding base-compatible lawful tower has first row (1,1,2,3,...,n) and fails EK at (3,0,2) for n≥3.", "status": "PROVED" },
    { "statement": "The EK obstruction at (3,0,2) is independent of the unit.", "status": "REFUTED" },
    { "statement": "The unit, not EK composition, is the active destructive element in the base-compatible calculus.", "status": "PROVED" },
    { "statement": "The pointwise least base-compatible lawful tower is EK-closed.", "status": "PROVED" },
    { "statement": "Minimality in the base-compatible fragment selects the unit-free EK-closed tower A_n.", "status": "PROVED" },
    { "statement": "B_n is the full base-compatible lawful tower poset.", "status": "REFUTED" },
    { "statement": "D_n is the pointwise bottom of the full base-compatible lawful tower poset.", "status": "REFUTED" },
    { "statement": "A_n < D_n pointwise for n≥2.", "status": "PROVED" },
    { "statement": "D_n is the pointwise bottom of the unit-holding fiber B_n, and S_n is its top.", "status": "PROVED" },
    { "statement": "The distinction shadow of B_3 is generated by S_3 and D_3.", "status": "REFUTED" },
    { "statement": "The distinction shadow of B_3 requires at least three generators: D_3, S_3, (1,2,1).", "status": "PROVED" },
    { "statement": "B_3 has exactly 11 elements.", "status": "PROVED" },
    { "statement": "B_2 has exactly 2 elements.", "status": "PROVED" },
    { "statement": "The matching tower is the normal form of the no-loss calculus from C_1.", "status": "REFUTED" },
    { "statement": "The matching tower is the normal form of the shifted C_2 EK+unit fragment.", "status": "PROVED" },
    { "statement": "Theorem H (extension shift upper→lower, unique) holds.", "status": "PROVED" },
    { "statement": "Theorem F (no compatible triple of closed+unit lifts; longest chain length 2) holds.", "status": "PROVED" },
    { "statement": "u_4 = 9.", "status": "PROVED" },
    { "statement": "lower(4) = {L4, M4}.", "status": "PROVED" },
    { "statement": "The P_3 closed+unit fiber is exactly {L1,L2,L3}.", "status": "PROVED" },
    { "statement": "T_n is the unique pointwise top of the closed+unit fiber on P_n (shifted fragment).", "status": "PROVED" },
    { "statement": "The unit is entailed by representability or no-loss.", "status": "REFUTED" },
    { "statement": "The exact value of u_5 is known.", "status": "OPEN" },
    { "statement": "There exists an infinite base-compatible EK-closed lawful tower.", "status": "PROVED" },
    { "statement": "There exists an infinite base-compatible EK-closed unit-holding tower.", "status": "REFUTED" },
    { "statement": "Every finite RHS admits at least one composition-closed lift on its underlying category.", "status": "OPEN" },
    { "statement": "The finite RHS example reconstructs formal mathematics or finite quantum mechanics.", "status": "REFUTED" },
    { "statement": "The Born rule is forced by dagger compact closed structure.", "status": "REFUTED" },
    { "statement": "The positive cone is definable from abstract dagger compact closed axioms alone.", "status": "REFUTED" }
  ]
}
```